import HopfInvariantOne.Specs.Chapter4V2SecOpsAux
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Adams §4.6 (Theorem 4.6.1): Non-vanishing of the linear combination on `ℂP^∞`

Proves `HopfInvariantOne.Specs.Chapter4V2SecOpsAux.NonVanishingStatement`:
for every model `CP` of `ℂP^∞` and every Milnor-normalized syzygy `d` of standard cycles,
`linSum S α sys d hrel (2 * 2^k) (y^{2^k}) ∉ linIndet S α d (2 * 2^k)`.

The proof has two parts:
1. `linIndet` vanishes in degree `2 * 2^k` on `ℂP^∞`: every generator of `indeterminacy`
   for `r ≥ 1` comes from an odd-degree cohomology group (which is subsingleton), while for
   `r = 0` it applies `d.Z p 0 ∈ A_{pairDeg p - 1}` (with `1 ≤ pairDeg p - 1 < 2^{k+1}`)
   to a scalar multiple of `y^{2^k}`, which vanishes because every `Sq^m` with `1 ≤ m < 2^{k+1}`
   annihilates `y^{2^k}`.
2. `linSum` is non-zero: by `CPValue`, only `p = (0, k)` contributes, giving
   `a_{0,k} · y^{2^k + 2^{k-1}} = ⟨ξ₁^{2^k}, a_{0,k}⟩ • y^{2^{k+1}} = y^{2^{k+1}} ≠ 0`
   by `MilnorActionCP`, `MilnorNormalized`, and `pow_ne_zero`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.Final

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.Chapter4V2SecOpsAux

/-- Casting the degree and input of `α.act` along equalities commutes with `cohomologyCast`. -/
private lemma act_cohomologyCast {S : SteenrodSquareOperations} (α : SteenrodAction S)
    {X : Type} [TopologicalSpace X]
    {d₁ d₂ m₁ m₂ : ℕ} (hd : d₁ = d₂) (hm : m₁ = m₂)
    (a : SteenrodAlgebra) (ha₁ : a ∈ steenrodDegreePiece d₁)
    (x : SingCohomology X m₁) :
    α.act d₂ ⟨a, hd ▸ ha₁⟩ m₂ (cohomologyCast hm x) =
      cohomologyCast (by omega : m₁ + d₁ = m₂ + d₂) (α.act d₁ ⟨a, ha₁⟩ m₁ x) := by
  subst hd
  subst hm
  simp [cohomologyCast]

/-- Composition of two `cohomologyCast`s. -/
private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X]
    {m₁ m₂ m₃ : ℕ} (h₁ : m₁ = m₂) (h₂ : m₂ = m₃) (x : SingCohomology X m₁) :
    cohomologyCast h₂ (cohomologyCast h₁ x) = cohomologyCast (h₁.trans h₂) x := by
  subst h₁
  subst h₂
  rfl

/-- `α.act d 0 n x = 0` for any compatible left action `α`. -/
private lemma act_zero_left {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α)
    (d : ℕ) {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    α.act d 0 n x = 0 := by
  have h := hα.act_add d 0 0 n x
  rw [add_zero] at h
  have hsub := congrArg (fun v => v - α.act d 0 n x) h
  simpa using hsub.symm

/-- `Sq^m (y^{2^k}) = 0` in `H^*(ℂP^∞; ℤ₂)` whenever `1 ≤ m < 2^{k+1}`. -/
private lemma sq_cupPowEven_two_pow_eq_zero
    {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP)
    {k m : ℕ} (hm1 : 1 ≤ m) (hmlt : m < 2 ^ (k + 1)) :
    S.sq m (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 := by
  rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hq0 : q ≠ 0 := by omega
    have hqlt : q < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      omega
    have hdvd : 2 ∣ Nat.choose (2 ^ k) q :=
      Nat.Prime.dvd_choose_pow Nat.prime_two hq0 (Nat.ne_of_lt hqlt)
    have hzero : ((Nat.choose (2 ^ k) q : ℕ) : ZMod 2) = 0 := by
      rcases hdvd with ⟨t, ht⟩
      rw [ht, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
    rw [show q + q = 2 * q by omega, hCP.sq_even (2 ^ k) q, hzero, zero_smul]
    exact (cohomologyCast _).map_zero
  · exact hCP.sq_odd (2 ^ k) q

/-- Every list of zeros gives `sqMonomial I = 1`. -/
private lemma sqMonomial_eq_one_of_sum_zero {I : List ℕ} (hI : I.sum = 0) :
    sqMonomial I = 1 := by
  induction I with
  | nil => simp [sqMonomial]
  | cons a tl ih =>
    simp only [List.sum_cons, Nat.add_eq_zero] at hI
    rw [sqMonomial, List.map_cons, List.prod_cons, hI.1, sq_zero, one_mul]
    exact ih hI.2

/-- Every monomial `sqMonomial I` with `1 ≤ I.sum < 2^{k+1}` annihilates `y^{2^k}`. -/
private lemma act_sqMonomial_cupPowEven_eq_zero
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    {k : ℕ} (I : List ℕ) (h1 : 1 ≤ I.sum) (hlt : I.sum < 2 ^ (k + 1)) :
    α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩
      (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 := by
  induction I with
  | nil => simp at h1
  | cons a tl ih =>
    by_cases htl : tl.sum = 0
    · have hmono : sqMonomial (a :: tl) = Specs.SteenrodAlgebra.sq a := by
        rw [sqMonomial, List.map_cons, List.prod_cons]
        change Specs.SteenrodAlgebra.sq a * sqMonomial tl = Specs.SteenrodAlgebra.sq a
        rw [sqMonomial_eq_one_of_sum_zero htl, mul_one]
      have hsum : (a :: tl).sum = a := by simp [htl]
      have ha1 : 1 ≤ a := by omega
      have halt : a < 2 ^ (k + 1) := by omega
      have hcast :
          α.act (a :: tl).sum ⟨sqMonomial (a :: tl), sqMonomial_mem_degreePiece (a :: tl)⟩
            (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
          cohomologyCast (by omega : 2 * 2 ^ k + a = 2 * 2 ^ k + (a :: tl).sum)
            (α.act a ⟨Specs.SteenrodAlgebra.sq a, sq_mem_degreePiece a⟩
              (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))) := by
        have h' := act_cohomologyCast α hsum.symm rfl (Specs.SteenrodAlgebra.sq a)
          (sq_mem_degreePiece a) (cupPowEven CP.y (2 ^ k))
        have hsub : (⟨sqMonomial (a :: tl), sqMonomial_mem_degreePiece (a :: tl)⟩ :
            ↥(steenrodDegreePiece (a :: tl).sum)) =
            ⟨Specs.SteenrodAlgebra.sq a, hsum.symm ▸ sq_mem_degreePiece a⟩ := by
          ext
          exact hmono
        rw [hsub]
        simpa [cohomologyCast] using h'
      rw [hcast, hα.act_sq a, sq_cupPowEven_two_pow_eq_zero hCP ha1 halt]
      exact (cohomologyCast _).map_zero
    · have htl1 : 1 ≤ tl.sum := Nat.pos_of_ne_zero htl
      have htllt : tl.sum < 2 ^ (k + 1) := by
        simp only [List.sum_cons] at hlt
        omega
      have hih := ih htl1 htllt
      have hsum : (a :: tl).sum = a + tl.sum := List.sum_cons
      have hmono : sqMonomial (a :: tl) = Specs.SteenrodAlgebra.sq a * sqMonomial tl := by
        simp [sqMonomial]
      have hmul := hα.act_mul a tl.sum ⟨Specs.SteenrodAlgebra.sq a, sq_mem_degreePiece a⟩
        ⟨sqMonomial tl, sqMonomial_mem_degreePiece tl⟩
        (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))
        (by rw [← hmono, ← hsum]; exact sqMonomial_mem_degreePiece (a :: tl))
      rw [hih, map_zero] at hmul
      have h0 : α.act (a + tl.sum)
          ⟨Specs.SteenrodAlgebra.sq a * sqMonomial tl,
            by rw [← hmono, ← hsum]; exact sqMonomial_mem_degreePiece (a :: tl)⟩
          (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 :=
        (cohomologyCast _).injective (by rw [hmul, (cohomologyCast _).map_zero])
      have hcast := act_cohomologyCast α hsum.symm rfl
        (Specs.SteenrodAlgebra.sq a * sqMonomial tl)
        (by rw [← hmono, ← hsum]; exact sqMonomial_mem_degreePiece (a :: tl))
        (cupPowEven CP.y (2 ^ k))
      have hsub : (⟨sqMonomial (a :: tl), sqMonomial_mem_degreePiece (a :: tl)⟩ :
          ↥(steenrodDegreePiece (a :: tl).sum)) =
          ⟨Specs.SteenrodAlgebra.sq a * sqMonomial tl, hsum.symm ▸ (by
            rw [← hmono, ← hsum]; exact sqMonomial_mem_degreePiece (a :: tl))⟩ := by
        ext
        exact hmono
      rw [hsub]
      have hcast' :
          α.act (a :: tl).sum
            ⟨Specs.SteenrodAlgebra.sq a * sqMonomial tl, hsum.symm ▸ (by
              rw [← hmono, ← hsum]; exact sqMonomial_mem_degreePiece (a :: tl))⟩
            (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
          cohomologyCast (by omega : 2 * 2 ^ k + (a + tl.sum) = 2 * 2 ^ k + (a :: tl).sum)
            (α.act (a + tl.sum)
              ⟨Specs.SteenrodAlgebra.sq a * sqMonomial tl,
                by rw [← hmono, ← hsum]; exact sqMonomial_mem_degreePiece (a :: tl)⟩
              (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))) := by
        exact hcast
      rw [hcast', h0]
      exact (cohomologyCast _).map_zero

/-- Every homogeneous element `b ∈ A_e` with `1 ≤ e < 2^{k+1}` annihilates `y^{2^k}`. -/
private lemma act_degreePiece_cupPowEven_eq_zero
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    {k e : ℕ} (he1 : 1 ≤ e) (helt : e < 2 ^ (k + 1))
    (b : SteenrodAlgebra) (hb : b ∈ steenrodDegreePiece e) :
    α.act e ⟨b, hb⟩ (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 := by
  refine Submodule.span_induction
    (p := fun x hx => α.act e ⟨x, hx⟩ (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0)
    ?_ ?_ ?_ ?_ hb
  · rintro x ⟨I, rfl, rfl⟩
    exact act_sqMonomial_cupPowEven_eq_zero hα hCP I he1 helt
  · exact act_zero_left hα e (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))
  · intro x y hx hy ihx ihy
    have hadd := hα.act_add e ⟨x, hx⟩ ⟨y, hy⟩ (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))
    change α.act e (⟨x, hx⟩ + ⟨y, hy⟩) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0
    rw [hadd, ihx, ihy, add_zero]
  · intro c x hx ihx
    fin_cases c
    · change α.act e (⟨(0 : ZMod 2) • x, _⟩) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0
      have h0 : (⟨(0 : ZMod 2) • x, Submodule.smul_mem _ 0 hx⟩ : ↥(steenrodDegreePiece e)) = 0 := by
        ext; simp
      rw [h0]
      exact act_zero_left hα e (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))
    · change α.act e (⟨(1 : ZMod 2) • x, _⟩) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0
      have h1 : (⟨(1 : ZMod 2) • x, Submodule.smul_mem _ 1 hx⟩ : ↥(steenrodDegreePiece e)) =
          ⟨x, hx⟩ := by
        ext; simp
      rw [h1]
      exact ihx

/-- Every class in `H^{2 * t}(ℂP^∞; ℤ₂)` is a `ℤ₂`-scalar multiple of `y^t`. -/
private lemma exists_smul_cupPowEven
    {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (t : ℕ)
    (w : SingCohomology CP.space (2 * t)) :
    ∃ c : ZMod 2, c • cupPowEven CP.y t = w := by
  have hfin : Module.finrank (ZMod 2) (SingCohomology CP.space (2 * t)) = 1 := hCP.even_finrank t
  haveI : FiniteDimensional (ZMod 2) (SingCohomology CP.space (2 * t)) :=
    FiniteDimensional.of_finrank_pos (by omega)
  have hspan_fin :
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({cupPowEven CP.y t} : Set _)) = 1 :=
    finrank_span_singleton (hCP.pow_ne_zero t)
  have htop : Submodule.span (ZMod 2) ({cupPowEven CP.y t} : Set _) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hspan_fin.trans hfin.symm)
  have hw : w ∈ Submodule.span (ZMod 2) ({cupPowEven CP.y t} : Set _) := by
    rw [htop]; trivial
  exact Submodule.mem_span_singleton.mp hw

/-- Every odd-degree cohomology group of `ℂP^∞` is trivial (`w = 0`). -/
private lemma eq_zero_of_odd_deg
    {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) {m : ℕ} (hm : Odd m)
    (w : SingCohomology CP.space m) : w = 0 := by
  rcases hm with ⟨q, rfl⟩
  haveI : Subsingleton (SingCohomology CP.space (2 * q + 1)) := hCP.odd_subsingleton q
  exact Subsingleton.elim w 0

/-- The total indeterminacy `linIndet` vanishes on `ℂP^∞` in degree `2 * 2^k`. -/
private lemma linIndet_eq_bot
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α)
    {k : ℕ} (d : SyzygyData S α k)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP) :
    linIndet S α d (X := CP.space) (2 * 2 ^ k) = ⊥ := by
  unfold linIndet totalIndeterminacy
  rw [iSup_eq_bot]
  intro p
  have hind : indeterminacy S α (d.Z p) (pairDeg p) (d.hN p) (X := CP.space) (2 * 2 ^ k) = ⊥ := by
    unfold indeterminacy
    rw [Submodule.span_eq_bot]
    rintro y ⟨r, hr, w, rfl⟩
    unfold coefActLow
    cases r with
    | zero =>
      have hwdeg : 2 * 2 ^ k + 2 ^ 0 - 1 = 2 * 2 ^ k := by omega
      have hpair_ge : 2 ≤ pairDeg p := by
        unfold pairDeg
        have h1 : 1 ≤ 2 ^ p.1.1.val := Nat.one_le_two_pow
        have h2 : 1 ≤ 2 ^ p.1.2.val := Nat.one_le_two_pow
        omega
      have hpair_le : pairDeg p ≤ 2 ^ (k + 1) := by
        unfold pairDeg
        have h1 : 2 ^ p.1.1.val ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ p.1.2.val ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
        omega
      have he1 : 1 ≤ pairDeg p - 2 ^ 0 := by omega
      have helt : pairDeg p - 2 ^ 0 < 2 ^ (k + 1) := by omega
      obtain ⟨c, hc⟩ := exists_smul_cupPowEven hCP (2 ^ k) (cohomologyCast hwdeg w)
      have hw_eq : w = cohomologyCast hwdeg.symm (c • cupPowEven CP.y (2 ^ k)) := by
        rw [hc, cohomologyCast_trans, show hwdeg.trans hwdeg.symm = rfl from rfl]
        rfl
      rw [hw_eq, act_cohomologyCast α rfl hwdeg.symm (d.Z p 0) (d.hN p 0).2,
        map_smul, act_degreePiece_cupPowEven_eq_zero hα hCP he1 helt (d.Z p 0) (d.hN p 0).2,
        smul_zero]
      simp only [LinearEquiv.map_zero]
    | succ r' =>
      have hodd : Odd (2 * 2 ^ k + 2 ^ (r' + 1) - 1) := by
        refine ⟨2 ^ k + 2 ^ r' - 1, ?_⟩
        have hpos : 1 ≤ 2 ^ r' := Nat.one_le_two_pow
        have hpow : 2 ^ (r' + 1) = 2 * 2 ^ r' := by rw [pow_succ, mul_comm]
        omega
      rw [eq_zero_of_odd_deg hCP hodd w, map_zero, LinearEquiv.map_zero]
  rw [hind, Submodule.map_bot]

/-- Adams (1960), §4.6 (Theorem 4.6.1): non-vanishing of `linSum` on `ℂP^∞` modulo `linIndet`. -/
theorem nonVanishing : NonVanishingStatement := by
  intro P _hP S hS α hα σ sys hMilnor hCPVal k hk d hstd hnorm hrel CP hCP hmem
  rw [linIndet_eq_bot hα d hCP, Submodule.mem_bot] at hmem
  -- Evaluate `linSum` by collapsing the sum to the single surviving pair `p0 = (0, k)`.
  let p0 : PairIdx k := pair0k hk
  have hsum :
      linSum S α (σ := σ) sys d hrel (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
      linTerm S α (σ := σ) d.Z (fun p => pairDeg p) d.hN (fun p => p.1.2.val)
        (fun p => sys.op (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p)
          (d.hz p) (hrel p))
        (2 ^ (k + 1) + 1) d.hN1 d.hQ d.a d.ha (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) p0 := by
    unfold linSum
    refine Finset.sum_eq_single p0 ?_ ?_
    · intro p _ hp
      unfold linTerm
      rw [hCPVal k hk d hstd hnorm hrel CP hCP p]
      have hnot : ¬ (p.1.1.val = 0 ∧ p.1.2.val = k) := by
        intro ⟨h1, h2⟩
        apply hp
        apply Subtype.ext
        apply Prod.ext <;> apply Fin.ext
        · exact h1
        · exact h2
      rw [dif_neg hnot, map_zero, LinearEquiv.map_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ p0))
  -- Compute the `(0, k)`-term via `CPValue`, `MilnorActionCP`, and `MilnorNormalized`.
  have hpair0 : pairDeg p0 = 1 + 2 ^ k := by
    change 2 ^ (0 : ℕ) + 2 ^ k = 1 + 2 ^ k
    simp
  have hd_eq : 2 ^ k = 2 ^ (k + 1) + 1 - pairDeg p0 := by
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    rw [h2, hpair0]
    symm
    exact Nat.sub_eq_of_eq_add (by ring)
  have hm_eq : 2 * (2 ^ k + 2 ^ (k - 1)) = 2 * 2 ^ k + (pairDeg p0 - 1) := by
    have h1 : 2 * 2 ^ (k - 1) = 2 ^ k := by
      rw [mul_comm, ← Nat.pow_succ]; congr 1; omega
    rw [show 2 * (2 ^ k + 2 ^ (k - 1)) = 2 * 2 ^ k + 2 * 2 ^ (k - 1) by ring, h1, hpair0]
    simp
  have hterm :
      linTerm S α (σ := σ) d.Z (fun p => pairDeg p) d.hN (fun p => p.1.2.val)
        (fun p => sys.op (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p)
          (d.hz p) (hrel p))
        (2 ^ (k + 1) + 1) d.hN1 d.hQ d.a d.ha (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) p0 =
      cohomologyCast (by
        have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
        omega : 2 * 2 ^ (k + 1) = 2 * 2 ^ k + ((2 ^ (k + 1) + 1) - 1))
        (cupPowEven CP.y (2 ^ (k + 1))) := by
    unfold linTerm
    rw [hCPVal k hk d hstd hnorm hrel CP hCP p0]
    have hp0_cond : p0.1.1.val = 0 ∧ p0.1.2.val = k := ⟨rfl, rfl⟩
    rw [dif_pos hp0_cond]
    have ha0 : d.a p0 ∈ steenrodDegreePiece (2 ^ k) := hd_eq.symm ▸ d.ha p0
    have hsub :
        (⟨d.a p0, d.ha p0⟩ : ↥(steenrodDegreePiece (2 ^ (k + 1) + 1 - pairDeg p0))) =
        ⟨d.a p0, hd_eq ▸ ha0⟩ := by
      ext; rfl
    rw [hsub, act_cohomologyCast α hd_eq hm_eq (d.a p0) ha0 (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1))),
      hMilnor k hk CP hCP (d.a p0) ha0, hnorm, one_smul, cohomologyCast_trans, cohomologyCast_trans]
  rw [hsum, hterm] at hmem
  have hzero : cupPowEven CP.y (2 ^ (k + 1)) = 0 :=
    (cohomologyCast _).injective (by rw [hmem, LinearEquiv.map_zero])
  exact hCP.pow_ne_zero (2 ^ (k + 1)) hzero

end HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.Final
