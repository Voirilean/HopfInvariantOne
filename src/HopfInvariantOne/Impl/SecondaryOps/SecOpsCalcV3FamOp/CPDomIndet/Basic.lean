import HopfInvariantOne.Specs.SecOpsCanonicalModel
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Domain membership and vanishing indeterminacy on `ℂP^∞` at degrees `2 * (2^k * t)`

Proves `HopfInvariantOne.Specs.SecOpsCanonicalModel.CPDomainAndIndetBot`:
for any `SteenrodSquaresAxioms S`, `SteenrodActionProps S α`, `k ≥ 3`,
standard cycle `d : StdCycle S α k`, `ℂP^∞` model `CP` with
`ComplexProjectiveSpaceAxioms S CP`, and `t ≥ 1`:

1. `y^{2^k t} ∈ InDomain S d.J (2 * (2^k * t))` via Lucas's theorem mod 2
   on `Nat.choose (2^k * t) (2^(r-1))` and `sq_odd`;
2. `indeterminacy S α d.z d.N d.hN (X := CP.space) (2 * (2^k * t)) = ⊥`,
   since odd cohomology degrees of `ℂP^∞` are subsingletons (`r ≥ 1`) and
   every `a ∈ steenrodDegreePiece (2^k)` annihilates `H^{2 * 2^k * t}(ℂP^∞)` (`r = 0`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CPDomIndet.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel

/-- By Lucas's theorem mod 2, `C(2^k * t, b)` is even whenever `0 < b < 2^k`. -/
private lemma two_dvd_choose_two_pow_mul :
    ∀ (k t b : ℕ), 0 < b → b < 2 ^ k → 2 ∣ Nat.choose (2 ^ k * t) b
  | 0, _, _, hb0, hblt => by omega
  | k + 1, t, b, hb0, hblt => by
    have hL :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (n := 2 ^ (k + 1) * t) (k := b) (p := 2)
    have hmul2 : 2 ^ (k + 1) * t = 2 * (2 ^ k * t) := by ring
    have hmod : (2 ^ (k + 1) * t) % 2 = 0 := by
      rw [hmul2]
      exact Nat.mul_mod_right 2 _
    have hdiv : (2 ^ (k + 1) * t) / 2 = 2 ^ k * t := by
      rw [hmul2]
      exact Nat.mul_div_right _ (by omega)
    rw [hmod, hdiv] at hL
    have hb_mod : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
    rcases hb_mod with h0 | h1
    · rw [h0, Nat.choose_zero_right, one_mul] at hL
      have hbdiv0 : 0 < b / 2 := by omega
      have hbdivlt : b / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hblt
        omega
      have ih : 2 ∣ Nat.choose (2 ^ k * t) (b / 2) :=
        two_dvd_choose_two_pow_mul k t (b / 2) hbdiv0 hbdivlt
      exact Nat.dvd_of_mod_eq_zero (by rw [hL, Nat.mod_eq_zero_of_dvd ih])
    · rw [h1, Nat.choose_zero_succ, zero_mul] at hL
      exact Nat.dvd_of_mod_eq_zero hL

/-- Any positive Steenrod square `Sq^a` with `0 < a < 2 * 2^k` annihilates `y^{2^k * t}`
on `ℂP^∞`. -/
private lemma sq_cupPowEven_eq_zero
    {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k t a : ℕ) (ha0 : 0 < a) (halt : a < 2 * 2 ^ k) :
    S.sq a (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) = 0 := by
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
  · obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b := ⟨a / 2, by omega⟩
    have hb0 : 0 < b := by omega
    have hblt : b < 2 ^ k := by omega
    rcases two_dvd_choose_two_pow_mul k t b hb0 hblt with ⟨q, hq⟩
    have hcast : ((Nat.choose (2 ^ k * t) b : ℕ) : ZMod 2) = 0 := by
      rw [hq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hsq := hCP.sq_even (2 ^ k * t) b
    rw [hcast, zero_smul, map_zero] at hsq
    exact hsq
  · obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b + 1 := ⟨a / 2, by omega⟩
    exact hCP.sq_odd (2 ^ k * t) b

/-- `α.act d 0 n x = 0` follows directly from additivity of `α.act`. -/
private lemma act_zero_elem {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) {X : Type} [TopologicalSpace X]
    (n : ℕ) (x : SingCohomology X n) :
    α.act d 0 n x = 0 := by
  have h := hα.act_add d 0 0 n x
  simp only [add_zero] at h
  exact add_left_eq_self.mp h.symm

/-- Casting a degree equality inside `α.act` preserves vanishing. -/
private lemma act_eq_zero_of_eq {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (a : SteenrodAlgebra)
    (ha₁ : a ∈ steenrodDegreePiece d₁) (ha₂ : a ∈ steenrodDegreePiece d₂)
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n)
    (h : α.act d₁ ⟨a, ha₁⟩ n x = 0) :
    α.act d₂ ⟨a, ha₂⟩ n x = 0 := by
  subst hd
  exact h

/-- Every Steenrod monomial `Sq^I` of total degree `0 < I.sum < 2 * 2^k` annihilates
`y^{2^k * t}` on `ℂP^∞`. -/
private lemma act_sqMonomial_cupPowEven_eq_zero
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k t : ℕ) :
    ∀ (I : List ℕ), 0 < I.sum → I.sum < 2 * 2 ^ k →
      α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩
        (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) = 0 := by
  intro I
  induction I using List.reverseRecOn with
  | nil =>
    intro hpos _
    simp at hpos
  | append_singleton L a ih =>
    intro hpos hlt
    have hsum : (L ++ [a]).sum = L.sum + a := by simp
    have hmon : sqMonomial (L ++ [a]) = sqMonomial L * Specs.SteenrodAlgebra.sq a := by
      simp [sqMonomial]
    by_cases ha : a = 0
    · subst ha
      have hsum0 : L.sum = (L ++ [0]).sum := by simp
      have hmon0 : sqMonomial (L ++ [0]) = sqMonomial L := by
        simp [sqMonomial, Specs.SteenrodAlgebra.sq_zero]
      have hLpos : 0 < L.sum := by omega
      have hLlt : L.sum < 2 * 2 ^ k := by omega
      have hih := ih hLpos hLlt
      have h1 : α.act (L ++ [0]).sum ⟨sqMonomial L, hsum0 ▸ sqMonomial_mem_degreePiece L⟩
          (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) = 0 :=
        act_eq_zero_of_eq hsum0 (sqMonomial L) (sqMonomial_mem_degreePiece L) _ _ _ hih
      simpa [hmon0] using h1
    · have ha0 : 0 < a := Nat.pos_of_ne_zero ha
      have halt : a < 2 * 2 ^ k := by omega
      have hmul := hα.act_mul L.sum a
        ⟨sqMonomial L, sqMonomial_mem_degreePiece L⟩
        ⟨Specs.SteenrodAlgebra.sq a, sq_mem_degreePiece a⟩
        (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t))
        (by
          rw [← hmon, ← hsum]
          exact sqMonomial_mem_degreePiece (L ++ [a]))
      rw [hα.act_sq a (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)),
        sq_cupPowEven_eq_zero hCP k t a ha0 halt, map_zero] at hmul
      have hzero : α.act (L.sum + a)
          ⟨sqMonomial L * Specs.SteenrodAlgebra.sq a,
            by rw [← hmon, ← hsum]; exact sqMonomial_mem_degreePiece (L ++ [a])⟩
          (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) = 0 :=
        (cohomologyCast _).injective (by rw [hmul, map_zero])
      have hzero' : α.act (L ++ [a]).sum
          ⟨sqMonomial L * Specs.SteenrodAlgebra.sq a,
            by rw [← hmon]; exact sqMonomial_mem_degreePiece (L ++ [a])⟩
          (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) = 0 :=
        act_eq_zero_of_eq hsum.symm (sqMonomial L * Specs.SteenrodAlgebra.sq a) _ _ _ _ hzero
      simpa [hmon] using hzero'

/-- Every homogeneous element `a ∈ A_{2^k}` (`k ≥ 1`) annihilates `y^{2^k * t}` on `ℂP^∞`. -/
private lemma act_degreePiece_cupPowEven_eq_zero
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k t : ℕ) (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece (2 ^ k)) :
    α.act (2 ^ k) ⟨a, ha⟩ (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro x ⟨I, hIsum, rfl⟩
    have hpos : 0 < I.sum := by rw [hIsum]; exact Nat.two_pow_pos k
    have hlt : I.sum < 2 * 2 ^ k := by rw [hIsum]; have := Nat.two_pow_pos k; omega
    exact act_eq_zero_of_eq hIsum (sqMonomial I) (sqMonomial_mem_degreePiece I) _ _ _
      (act_sqMonomial_cupPowEven_eq_zero hα hCP k t I hpos hlt)
  · exact act_zero_elem hα (2 ^ k) _ _
  · intro x y hx hy ihx ihy
    have hadd := hα.act_add (2 ^ k) ⟨x, hx⟩ ⟨y, hy⟩
      (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t))
    simpa [ihx, ihy] using hadd
  · intro c x hx ihx
    fin_cases c
    · change α.act (2 ^ k) ⟨(0 : ZMod 2) • x, _⟩ _ _ = 0
      simpa using act_zero_elem hα (2 ^ k) (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t))
    · change α.act (2 ^ k) ⟨(1 : ZMod 2) • x, _⟩ _ _ = 0
      simpa using ihx

/-- Every class in `H^{2m}(ℂP^∞; ℤ₂)` is a `ℤ₂`-scalar multiple of `y^m`. -/
private lemma exists_smul_cupPowEven
    {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (m : ℕ)
    (w : SingCohomology CP.space (2 * m)) :
    ∃ c : ZMod 2, c • cupPowEven CP.y m = w :=
  (finrank_eq_one_iff_of_nonzero' (cupPowEven CP.y m) (hCP.pow_ne_zero m)).mp
    (hCP.even_finrank m) w

/-- Main theorem for `M10M_SQFAM_CP_DOM_INDET`: domain membership of `y^{2^k t}` and
vanishing indeterminacy on `ℂP^∞` at degrees `2 * (2^k * t)` for all standard cycles
of degree `2^k + 1` (`k ≥ 3`, `t ≥ 1`). -/
theorem cpDomainAndIndetBot : CPDomainAndIndetBot := by
  intro S α _hS hα k _hk d CP hCP t _ht
  constructor
  · intro r hr
    rw [d.hJk] at hr
    have h2r_pos : 0 < 2 ^ r := Nat.two_pow_pos r
    have h2r_lt : 2 ^ r < 2 * 2 ^ k := by
      have hle : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hr
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      omega
    exact sq_cupPowEven_eq_zero hCP k t (2 ^ r) h2r_pos h2r_lt
  · rw [indeterminacy, Submodule.span_eq_bot]
    rintro y ⟨r, hr, w, rfl⟩
    unfold coefActLow
    suffices hzero :
        α.act (d.N - 2 ^ r) ⟨d.z r, (d.hN r).2⟩ (2 * (2 ^ k * t) + 2 ^ r - 1) w = 0 by
      rw [hzero, map_zero]
    by_cases hr0 : r = 0
    · subst hr0
      have hdeg_m : 2 * (2 ^ k * t) + 2 ^ 0 - 1 = 2 * (2 ^ k * t) := by omega
      have hdeg_N : d.N - 2 ^ 0 = 2 ^ k := by rw [d.hNk]; simp
      have hw_cast : ∀ {n : ℕ} (hn : n = 2 * (2 ^ k * t)) (u : SingCohomology CP.space n)
          (dN : ℕ) (hdN : dN = 2 ^ k) (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece dN),
          α.act dN ⟨a, ha⟩ n u = 0 := by
        intro n hn u dN hdN a ha
        subst hn
        subst hdN
        rcases exists_smul_cupPowEven hCP (2 ^ k * t) u with ⟨c, rfl⟩
        rw [map_smul, act_degreePiece_cupPowEven_eq_zero hα hCP k t a ha, smul_zero]
      exact hw_cast hdeg_m w (d.N - 2 ^ 0) hdeg_N (d.z 0) (d.hN 0).2
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have h2r_even : 2 ∣ 2 ^ r := by
        have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
          rw [← Nat.pow_succ']
          congr 1
          omega
        exact ⟨2 ^ (r - 1), hpow⟩
      rcases h2r_even with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        have h2r_pos : 0 < 2 ^ r := Nat.two_pow_pos r
        omega
      have hodd : 2 * (2 ^ k * t) + 2 ^ r - 1 = 2 * (2 ^ k * t + q - 1) + 1 := by omega
      have hsub : Subsingleton (SingCohomology CP.space (2 * (2 ^ k * t) + 2 ^ r - 1)) := by
        rw [hodd]
        exact hCP.odd_subsingleton (2 ^ k * t + q - 1)
      have hw0 : w = 0 := Subsingleton.elim w 0
      rw [hw0, map_zero]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CPDomIndet.Basic
