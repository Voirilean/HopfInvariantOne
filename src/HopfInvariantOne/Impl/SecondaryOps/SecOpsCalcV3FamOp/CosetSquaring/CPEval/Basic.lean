import HopfInvariantOne.Specs.SecOpsCosetSquaringSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CPDomIndet.Basic
import Mathlib.Data.Nat.Choose.Lucas

/-!
# `ℂP^∞` Steenrod-action and indeterminacy reduction for `M10M_SQFAM_COSET_SQUARING_CP_EVAL`

Proves `HopfInvariantOne.Specs.SecOpsCosetSquaringSplit.CPCosetSquaringEval`:
for any `SteenrodSquaresAxioms S`, `SteenrodActionProps S α`, `k ≥ 3`, and any model `CP`
of `ℂP^∞` with `ComplexProjectiveSpaceAxioms S CP`:

1. `cupPowEven CP.y (2 ^ (k + 1)) = cohomologyCast _ (S.sq (2 ^ (k + 1)) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)))`;
2. Every homogeneous `c ∈ A_{2^{k+2}}` annihilates `y^{2^k}` on `ℂP^∞`;
3. `indeterminacy S α d₂.z d₂.N d₂.hN (2 * 2 ^ (k + 1)) = ⊥` (from `CPDomIndet.Basic`);
4. Any `a ∈ A_{3·2^k}` normalized on `y^{3·2^{k-1}}` acts as `w ↦ w ⌣ w` on
   `H^{3·2^k}(ℂP^∞; ℤ₂)`, reducing the Adams §4.3/§4.5 congruence to `w₂ = w₁ ⌣ w₁`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.CPEval.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCosetSquaringSplit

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
    rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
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

/-- Any positive Steenrod square `Sq^b` with `0 < b < 2 * 2^k` annihilates `y^{2^k}` on `ℂP^∞`. -/
private lemma sq_cupPowEven_two_pow_eq_zero
    {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k b : ℕ) (hb0 : 0 < b) (hblt : b < 2 * 2 ^ k) :
    S.sq b (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 := by
  rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
  · obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q := ⟨b / 2, by omega⟩
    have hq0 : 0 < q := by omega
    have hqlt : q < 2 ^ k := by omega
    have hdvd : 2 ∣ Nat.choose (2 ^ k) q := by
      simpa using two_dvd_choose_two_pow_mul k 1 q hq0 hqlt
    rcases hdvd with ⟨r, hr⟩
    have hcast : ((Nat.choose (2 ^ k) q : ℕ) : ZMod 2) = 0 := by
      rw [hr, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hsq := hCP.sq_even (2 ^ k) q
    rw [hcast, zero_smul, map_zero] at hsq
    exact hsq
  · obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q + 1 := ⟨b / 2, by omega⟩
    exact hCP.sq_odd (2 ^ k) q

/-- `α.act d 0 n x = 0` from additivity of `α.act`. -/
private lemma act_zero_elem {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) {X : Type} [TopologicalSpace X]
    (n : ℕ) (x : SingCohomology X n) :
    α.act d 0 n x = 0 := by
  have h := hα.act_add d 0 0 n x
  simp only [add_zero] at h
  exact add_left_eq_self.mp h.symm

/-- Degree cast helper for `α.act ... = 0`. -/
private lemma act_eq_zero_of_eq {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (a : SteenrodAlgebra)
    (ha₁ : a ∈ steenrodDegreePiece d₁) (ha₂ : a ∈ steenrodDegreePiece d₂)
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n)
    (h : α.act d₁ ⟨a, ha₁⟩ n x = 0) :
    α.act d₂ ⟨a, ha₂⟩ n x = 0 := by
  subst hd
  exact h

/-- `cohomologyCast` composition lemma. -/
private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1
  subst h2
  rfl

/-- `Sq^{2^{k+1}}(y^{2^k}) = y^{2^{k+1}}` on `ℂP^∞`. -/
private lemma cupPowEven_two_pow_succ_eq_sq
    {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (k : ℕ) :
    cupPowEven CP.y (2 ^ (k + 1)) =
      cohomologyCast
        (by rw [Nat.pow_succ]; ring : 2 * 2 ^ k + 2 ^ (k + 1) = 2 * 2 ^ (k + 1))
        (S.sq (2 ^ (k + 1)) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))) := by
  have hsq : S.sq (2 * 2 ^ k) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
      cohomologyCast (by omega : 2 * (2 ^ k + 2 ^ k) = 2 * 2 ^ k + 2 * 2 ^ k)
        (cupPowEven CP.y (2 ^ k + 2 ^ k)) := by
    have h := hCP.sq_even (2 ^ k) (2 ^ k)
    rw [Nat.choose_self, Nat.cast_one, one_smul] at h
    exact h
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
  have hadd : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
  have hcast : ∀ (d : ℕ) (hd : d = 2 * 2 ^ k)
      (h1 : 2 * 2 ^ k + d = 2 * 2 ^ (k + 1)),
      cupPowEven CP.y (2 ^ (k + 1)) =
        cohomologyCast h1 (S.sq d (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))) := by
    intro d hd h1
    subst hd
    rw [hsq, cohomologyCast_trans]
    revert h1
    rw [← hadd]
    intro h1
    rfl
  exact hcast (2 ^ (k + 1)) hpow _

/-- Every Steenrod monomial `Sq^I` with `0 < I.sum < 2 * 2^k` annihilates `y^{2^k}` on `ℂP^∞`. -/
private lemma act_sqMonomial_lt_eq_zero
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k : ℕ) :
    ∀ (I : List ℕ), 0 < I.sum → I.sum < 2 * 2 ^ k →
      α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩
        (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 := by
  intro I
  induction I using List.reverseRecOn with
  | nil =>
    intro hpos _
    simp at hpos
  | append_singleton L b ih =>
    intro hpos hlt
    have hsum : (L ++ [b]).sum = L.sum + b := by simp
    have hmon : sqMonomial (L ++ [b]) = sqMonomial L * Specs.SteenrodAlgebra.sq b := by
      simp [sqMonomial]
    by_cases hb : b = 0
    · subst hb
      have hsum0 : L.sum = (L ++ [0]).sum := by simp
      have hmon0 : sqMonomial (L ++ [0]) = sqMonomial L := by
        simp [sqMonomial, Specs.SteenrodAlgebra.sq_zero]
      have hLpos : 0 < L.sum := by omega
      have hLlt : L.sum < 2 * 2 ^ k := by omega
      have hih := ih hLpos hLlt
      have h1 : α.act (L ++ [0]).sum ⟨sqMonomial L, hsum0 ▸ sqMonomial_mem_degreePiece L⟩
          (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 :=
        act_eq_zero_of_eq hsum0 (sqMonomial L) (sqMonomial_mem_degreePiece L) _ _ _ hih
      simpa [hmon0] using h1
    · have hb0 : 0 < b := Nat.pos_of_ne_zero hb
      have hblt : b < 2 * 2 ^ k := by omega
      have hmul := hα.act_mul L.sum b
        ⟨sqMonomial L, sqMonomial_mem_degreePiece L⟩
        ⟨Specs.SteenrodAlgebra.sq b, sq_mem_degreePiece b⟩
        (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))
        (by rw [← hmon, ← hsum]; exact sqMonomial_mem_degreePiece (L ++ [b]))
      rw [hα.act_sq b (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)),
        sq_cupPowEven_two_pow_eq_zero hCP k b hb0 hblt, map_zero] at hmul
      have hzero : α.act (L.sum + b)
          ⟨sqMonomial L * Specs.SteenrodAlgebra.sq b,
            by rw [← hmon, ← hsum]; exact sqMonomial_mem_degreePiece (L ++ [b])⟩
          (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 :=
        (cohomologyCast _).injective (by rw [hmul, map_zero])
      have hzero' : α.act (L ++ [b]).sum
          ⟨sqMonomial L * Specs.SteenrodAlgebra.sq b,
            by rw [← hmon]; exact sqMonomial_mem_degreePiece (L ++ [b])⟩
          (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 :=
        act_eq_zero_of_eq hsum.symm (sqMonomial L * Specs.SteenrodAlgebra.sq b) _ _ _ _ hzero
      simpa [hmon] using hzero'

/-- Helper: applying `α.act d a` after a degree cast from `n₁` to `n₂` preserves vanishing. -/
private lemma act_cast_eq_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (d : ℕ) (a : ↥(steenrodDegreePiece d)) {X : Type} [TopologicalSpace X]
    {n₁ n₂ : ℕ} (hn : n₁ = n₂) (x : SingCohomology X n₁)
    (hx : α.act d a n₁ x = 0) :
    α.act d a n₂ (cohomologyCast hn x) = 0 := by
  subst hn
  exact hx

/-- Every Steenrod monomial `Sq^I` of total degree `2^{k+2}` annihilates `y^{2^k}` on `ℂP^∞`. -/
private lemma act_sqMonomial_two_pow_succ_succ_eq_zero
    {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k : ℕ) :
    ∀ (I : List ℕ), I.sum = 2 ^ (k + 2) →
      α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩
        (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 := by
  intro I
  induction I using List.reverseRecOn with
  | nil =>
    intro hsum
    have hpos : 0 < 2 ^ (k + 2) := Nat.two_pow_pos (k + 2)
    simp at hsum
    omega
  | append_singleton L b ih =>
    intro hsum
    have hsum' : (L ++ [b]).sum = L.sum + b := by simp
    have hmon : sqMonomial (L ++ [b]) = sqMonomial L * Specs.SteenrodAlgebra.sq b := by
      simp [sqMonomial]
    by_cases hb0 : b = 0
    · subst hb0
      have hsumL : L.sum = 2 ^ (k + 2) := by simpa using hsum
      have hsum0 : L.sum = (L ++ [0]).sum := by simp
      have hmon0 : sqMonomial (L ++ [0]) = sqMonomial L := by
        simp [sqMonomial, Specs.SteenrodAlgebra.sq_zero]
      have h1 : α.act (L ++ [0]).sum ⟨sqMonomial L, hsum0 ▸ sqMonomial_mem_degreePiece L⟩
          (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 :=
        act_eq_zero_of_eq hsum0 (sqMonomial L) (sqMonomial_mem_degreePiece L) _ _ _ (ih hsumL)
      simpa [hmon0] using h1
    · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
      have hmul := hα.act_mul L.sum b
        ⟨sqMonomial L, sqMonomial_mem_degreePiece L⟩
        ⟨Specs.SteenrodAlgebra.sq b, sq_mem_degreePiece b⟩
        (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))
        (by rw [← hmon, ← hsum']; exact sqMonomial_mem_degreePiece (L ++ [b]))
      rw [hα.act_sq b (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))] at hmul
      have hstep : α.act L.sum ⟨sqMonomial L, sqMonomial_mem_degreePiece L⟩
          (2 * 2 ^ k + b) (S.sq b (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))) = 0 := by
        rcases lt_trichotomy b (2 ^ (k + 1)) with hlt | heq | hgt
        · have hblt : b < 2 * 2 ^ k := by rw [Nat.pow_succ] at hlt; omega
          rw [sq_cupPowEven_two_pow_eq_zero hCP k b hb_pos hblt, map_zero]
        · subst heq
          have hLsum : L.sum = 2 ^ (k + 1) := by
            have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
            omega
          have hLpos : 0 < L.sum := by rw [hLsum]; exact Nat.two_pow_pos (k + 1)
          have hLlt : L.sum < 2 * 2 ^ (k + 1) := by
            rw [hLsum]
            have := Nat.two_pow_pos (k + 1)
            omega
          have hvan := act_sqMonomial_lt_eq_zero hα hCP (k + 1) L hLpos hLlt
          have hdeg : 2 * 2 ^ (k + 1) = 2 * 2 ^ k + 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
          have hsqy : S.sq (2 ^ (k + 1)) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
              cohomologyCast hdeg (cupPowEven CP.y (2 ^ (k + 1))) := by
            have h := cupPowEven_two_pow_succ_eq_sq hCP k
            rw [h, cohomologyCast_trans]
            rfl
          rw [hsqy]
          exact act_cast_eq_zero L.sum ⟨sqMonomial L, sqMonomial_mem_degreePiece L⟩ hdeg
            (cupPowEven CP.y (2 ^ (k + 1))) hvan
        · have hgt' : 2 * 2 ^ k < b := by rw [Nat.pow_succ] at hgt; omega
          rw [hS.sq_instability b (cupPowEven CP.y (2 ^ k)) hgt', map_zero]
      rw [hstep] at hmul
      have hzero : α.act (L.sum + b)
          ⟨sqMonomial L * Specs.SteenrodAlgebra.sq b,
            by rw [← hmon, ← hsum']; exact sqMonomial_mem_degreePiece (L ++ [b])⟩
          (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 :=
        (cohomologyCast _).injective (by rw [hmul, map_zero])
      have hzero' : α.act (L ++ [b]).sum
          ⟨sqMonomial L * Specs.SteenrodAlgebra.sq b,
            by rw [← hmon]; exact sqMonomial_mem_degreePiece (L ++ [b])⟩
          (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 :=
        act_eq_zero_of_eq hsum'.symm (sqMonomial L * Specs.SteenrodAlgebra.sq b) _ _ _ _ hzero
      simpa [hmon] using hzero'

/-- Every homogeneous element `c ∈ A_{2^{k+2}}` annihilates `y^{2^k}` on `ℂP^∞`. -/
private lemma act_degreePiece_two_pow_succ_succ_eq_zero
    {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k : ℕ) (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece (2 ^ (k + 2))) :
    α.act (2 ^ (k + 2)) ⟨c, hc⟩ (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
  · rintro x ⟨I, hIsum, rfl⟩
    exact act_eq_zero_of_eq hIsum (sqMonomial I) (sqMonomial_mem_degreePiece I) _ _ _
      (act_sqMonomial_two_pow_succ_succ_eq_zero hS hα hCP k I hIsum)
  · exact act_zero_elem hα (2 ^ (k + 2)) _ _
  · intro x y hx hy ihx ihy
    have hadd := hα.act_add (2 ^ (k + 2)) ⟨x, hx⟩ ⟨y, hy⟩
      (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))
    simpa [ihx, ihy] using hadd
  · intro r x hx ihx
    fin_cases r
    · change α.act (2 ^ (k + 2)) ⟨(0 : ZMod 2) • x, _⟩ _ _ = 0
      simpa using act_zero_elem hα (2 ^ (k + 2)) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))
    · change α.act (2 ^ (k + 2)) ⟨(1 : ZMod 2) • x, _⟩ _ _ = 0
      simpa using ihx

/-- Every class in `H^{2m}(ℂP^∞; ℤ₂)` is a `ℤ₂`-scalar multiple of `y^m`. -/
private lemma exists_smul_cupPowEven
    {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (m : ℕ)
    (w : SingCohomology CP.space (2 * m)) :
    ∃ r : ZMod 2, r • cupPowEven CP.y m = w :=
  (finrank_eq_one_iff_of_nonzero' (cupPowEven CP.y m) (hCP.pow_ne_zero m)).mp
    (hCP.even_finrank m) w

private lemma cohomologyCast_cupPowEven_eq {CP : ComplexProjectiveSpaceData}
    {t₁ t₂ m : ℕ} (ht : t₁ = t₂) (h1 : 2 * t₁ = m) (h2 : 2 * t₂ = m) :
    cohomologyCast h1 (cupPowEven CP.y t₁) = cohomologyCast h2 (cupPowEven CP.y t₂) := by
  subst ht
  rfl

/-- On `H^{3·2^k}(ℂP^∞; ℤ₂)`, any normalized degree-`3·2^k` operation `a` agrees with
cup-squaring `w ↦ w ⌣ w`. -/
private lemma act_eq_cupSquare_on_cp
    {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {α : SteenrodAction S}
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k : ℕ) (hk : 3 ≤ k)
    (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece (3 * 2 ^ k))
    (ha_norm :
      α.act (3 * 2 ^ k) ⟨a, ha⟩ (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1))) =
        cohomologyCast
          (by
            have hk1 : 2 ^ (k - 1) * 2 = 2 ^ k := by
              rw [← Nat.pow_succ]; congr 1; omega
            linarith
            : 2 * (3 * 2 ^ k) = 2 * (3 * 2 ^ (k - 1)) + 3 * 2 ^ k)
          (cupPowEven CP.y (3 * 2 ^ k)))
    {n m : ℕ} (hn : n = 2 * (3 * 2 ^ (k - 1)))
    (h1 : n + 3 * 2 ^ k = m) (h2 : n + n = m)
    (w : SingCohomology CP.space n) :
    cohomologyCast h1 (α.act (3 * 2 ^ k) ⟨a, ha⟩ n w) =
      cohomologyCast h2 (cupProduct n n w w) := by
  subst hn
  rcases exists_smul_cupPowEven hCP (3 * 2 ^ (k - 1)) w with ⟨r, rfl⟩
  fin_cases r
  · simp only [Fin.zero_eta, Fin.isValue, zero_smul, map_zero]
  · simp only [Fin.mk_one, Fin.isValue, one_smul]
    rw [ha_norm, cohomologyCast_trans]
    rw [← hS.sq_degree_eq_cup]
    have hsq := hCP.sq_even (3 * 2 ^ (k - 1)) (3 * 2 ^ (k - 1))
    rw [Nat.choose_self, Nat.cast_one, one_smul] at hsq
    rw [hsq, cohomologyCast_trans]
    have hadd : 3 * 2 ^ k = 3 * 2 ^ (k - 1) + 3 * 2 ^ (k - 1) := by
      have hk1 : 2 ^ (k - 1) * 2 = 2 ^ k := by
        rw [← Nat.pow_succ]; congr 1; omega
      linarith
    exact cohomologyCast_cupPowEven_eq hadd _ _

/-- Main theorem for `M10M_SQFAM_COSET_SQUARING_CP_EVAL`. -/
theorem cpCosetSquaringEval : CPCosetSquaringEval := by
  intro S α hS hα k hk
  refine ⟨fun CP hCP => cupPowEven_two_pow_succ_eq_sq hCP k, ?_⟩
  intro d₁ d₂ CP hCP a ha c hc ha_norm w₁ w₂ hcong
  have hind : indeterminacy S α d₂.z d₂.N d₂.hN (X := CP.space) (2 * 2 ^ (k + 1)) = ⊥ := by
    have h :=
      (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CPDomIndet.Basic.cpDomainAndIndetBot
        S α hS hα (k + 1) (by omega) d₂ CP hCP 1 (le_refl 1)).2
    rw [mul_one] at h
    exact h
  rw [hind, Submodule.mem_bot] at hcong
  have hc0 : α.act (2 ^ (k + 2)) ⟨c, hc⟩ (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 :=
    act_degreePiece_two_pow_succ_succ_eq_zero hS hα hCP k c hc
  rw [hc0, map_zero, sub_zero, sub_eq_zero] at hcong
  rw [hcong]
  have hn : 2 * 2 ^ k + (d₁.N - 1) = 2 * (3 * 2 ^ (k - 1)) := by
    have h1 : d₁.N - 1 = 2 ^ k := by rw [d₁.hNk]; simp
    have hk1 : 2 ^ (k - 1) * 2 = 2 ^ k := by
      rw [← Nat.pow_succ]; congr 1; omega
    linarith
  exact act_eq_cupSquare_on_cp hS hCP k hk a ha ha_norm hn _ _ w₁

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.CPEval.Basic
