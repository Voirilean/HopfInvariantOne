import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Eval.MilnorPairing
import Mathlib.Data.Nat.Choose.Lucas

/-!
# `ℂP^∞` action formula in degree `3·2^k` on `y^{3·2^{k-1}}`

Proves that for any `k ≥ 3`, `a ∈ A_{3·2^k}`, and `ℂP^∞` model `CP`,
`α.act (3·2^k) a (2·(3·2^{k-1})) (y^{3·2^{k-1}}) = cast (P(η_k, a) • y^{3·2^k})`,
where `η_k = ξ₁^{3·2^k} + ξ₂^{2^k}`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Eval.CPAction

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Eval.MilnorPairing

private lemma two_pow_pred (k : ℕ) (hk : 1 ≤ k) : 2 * 2 ^ (k - 1) = 2 ^ k := by
  rw [mul_comm, ← Nat.pow_succ]; congr 1; omega

/-- By Lucas's theorem mod 2, `C(2^m * t, s)` is even whenever `0 < s < 2^m`. -/
private lemma two_dvd_choose_two_pow_mul :
    ∀ (m t s : ℕ), 0 < s → s < 2 ^ m → 2 ∣ Nat.choose (2 ^ m * t) s
  | 0, _, _, hs0, hslt => by omega
  | m + 1, t, s, hs0, hslt => by
    have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 2 ^ (m + 1) * t) (k := s) (p := 2)
    have hmul2 : 2 ^ (m + 1) * t = 2 * (2 ^ m * t) := by ring
    have hmod : (2 ^ (m + 1) * t) % 2 = 0 := by rw [hmul2]; exact Nat.mul_mod_right 2 _
    have hdiv : (2 ^ (m + 1) * t) / 2 = 2 ^ m * t := by
      rw [hmul2]; exact Nat.mul_div_right _ (by omega)
    rw [hmod, hdiv] at hL
    rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
    · rw [h0, Nat.choose_zero_right, one_mul] at hL
      have ih := two_dvd_choose_two_pow_mul m t (s / 2) (by omega) (by rw [Nat.pow_succ] at hslt; omega)
      exact Nat.dvd_of_mod_eq_zero (by rw [hL, Nat.mod_eq_zero_of_dvd ih])
    · rw [h1, Nat.choose_zero_succ, zero_mul] at hL
      exact Nat.dvd_of_mod_eq_zero hL

/-- By Lucas's theorem mod 2, `C(2^m * t, 2^m * r) ≡ C(t, r) (mod 2)`. -/
private lemma choose_two_pow_mul_zmod2 :
    ∀ (m t r : ℕ), ((Nat.choose (2 ^ m * t) (2 ^ m * r) : ℕ) : ZMod 2) =
      ((Nat.choose t r : ℕ) : ZMod 2)
  | 0, t, r => by simp
  | m + 1, t, r => by
    have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 2 ^ (m + 1) * t) (k := 2 ^ (m + 1) * r) (p := 2)
    have hmul1 : 2 ^ (m + 1) * t = 2 * (2 ^ m * t) := by ring
    have hmul2 : 2 ^ (m + 1) * r = 2 * (2 ^ m * r) := by ring
    rw [hmul1, hmul2, Nat.mul_mod_right, Nat.mul_mod_right,
      Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega),
      Nat.choose_zero_right, one_mul] at hL
    have hcast : ((Nat.choose (2 ^ (m + 1) * t) (2 ^ (m + 1) * r) : ℕ) : ZMod 2) =
        ((Nat.choose (2 ^ m * t) (2 ^ m * r) : ℕ) : ZMod 2) := by
      rw [← hmul1, ← hmul2] at hL
      exact (ZMod.natCast_eq_natCast_iff _ _ 2).mpr hL
    exact hcast.trans (choose_two_pow_mul_zmod2 m t r)

/-- If `s` is not a multiple of `2^m`, then `2 ∣ C(2^m * t, s)`. -/
private lemma two_dvd_choose_of_not_dvd :
    ∀ (m t s : ℕ), ¬ (2 ^ m ∣ s) → 2 ∣ Nat.choose (2 ^ m * t) s
  | 0, _, s, hndvd => absurd (one_dvd s) hndvd
  | m + 1, t, s, hndvd => by
    have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 2 ^ (m + 1) * t) (k := s) (p := 2)
    have hmul2 : 2 ^ (m + 1) * t = 2 * (2 ^ m * t) := by ring
    rw [hmul2, Nat.mul_mod_right, Nat.mul_div_right _ (by omega)] at hL
    rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
    · rw [h0, Nat.choose_zero_right, one_mul] at hL
      have hndvd' : ¬ (2 ^ m ∣ s / 2) := by
        intro ⟨q, hq⟩
        apply hndvd
        refine ⟨q, ?_⟩
        rw [Nat.pow_succ]
        calc s = 2 * (s / 2) := by omega
          _ = 2 * (2 ^ m * q) := by rw [hq]
          _ = 2 ^ m * 2 * q := by ring
      have ih := two_dvd_choose_of_not_dvd m t (s / 2) hndvd'
      rw [← hmul2] at hL
      exact Nat.dvd_of_mod_eq_zero (by rw [hL, Nat.mod_eq_zero_of_dvd ih])
    · rw [h1, Nat.choose_zero_succ, zero_mul] at hL
      rw [← hmul2] at hL
      exact Nat.dvd_of_mod_eq_zero hL

private lemma sq_cupPowEven_eq_zero_of_two_dvd
    {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP)
    {t b : ℕ} (h : ∀ q, b = 2 * q → 2 ∣ Nat.choose t q) :
    S.sq b (2 * t) (cupPowEven CP.y t) = 0 := by
  rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
  · obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q := ⟨b / 2, by omega⟩
    obtain ⟨r, hr⟩ := h q rfl
    have hcast : ((Nat.choose t q : ℕ) : ZMod 2) = 0 := by
      rw [hr, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [hCP.sq_even t q, hcast, zero_smul, map_zero]
  · obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q + 1 := ⟨b / 2, by omega⟩
    exact hCP.sq_odd t q

private lemma sq_y_3pow_eq_zero {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) {k : ℕ} (hk : 3 ≤ k)
    {b : ℕ} (hb0 : b ≠ 0) (hb1 : b ≠ 2 ^ k) (hb2 : b ≠ 2 ^ (k + 1)) (hblt : b < 3 * 2 ^ k) :
    S.sq b (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1))) = 0 := by
  have hk1 := two_pow_pred k (by omega)
  refine sq_cupPowEven_eq_zero_of_two_dvd hCP fun q hq => ?_
  rw [show 3 * 2 ^ (k - 1) = 2 ^ (k - 1) * 3 by ring]
  by_cases hdvd : 2 ^ (k - 1) ∣ q
  · rcases hdvd with ⟨r, rfl⟩
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r ≥ 3 := by omega
    have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    rcases hr with rfl | rfl | rfl | hge
    · exfalso; exact hb0 (by omega)
    · exfalso; exact hb1 (by omega)
    · exfalso; exact hb2 (by omega)
    · exfalso
      have : 3 * 2 ^ (k - 1) ≤ 2 ^ (k - 1) * r := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ hge
      omega
  · exact two_dvd_choose_of_not_dvd (k - 1) 3 q hdvd

private lemma sq_y_2pow_eq_zero {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) {k b : ℕ} (hb0 : 0 < b) (hblt : b < 2 ^ (k + 2)) :
    S.sq b (2 * 2 ^ (k + 1)) (cupPowEven CP.y (2 ^ (k + 1))) = 0 := by
  refine sq_cupPowEven_eq_zero_of_two_dvd hCP fun q hq => ?_
  have h2k2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
  simpa using two_dvd_choose_two_pow_mul (k + 1) 1 q (by omega) (by omega)

private lemma sq_y_5pow_eq_zero {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) {k : ℕ} (hk : 3 ≤ k)
    {b : ℕ} (hb0 : 0 < b) (hblt : b < 2 ^ k) :
    S.sq b (2 * (5 * 2 ^ (k - 1))) (cupPowEven CP.y (5 * 2 ^ (k - 1))) = 0 := by
  have hk1 := two_pow_pred k (by omega)
  refine sq_cupPowEven_eq_zero_of_two_dvd hCP fun q hq => ?_
  rw [show 5 * 2 ^ (k - 1) = 2 ^ (k - 1) * 5 by ring]
  exact two_dvd_choose_two_pow_mul (k - 1) 5 q (by omega) (by omega)

private lemma cupPowEven_cast {X : Type} [TopologicalSpace X] (y : SingCohomology X 2)
    {a b : ℕ} (h : a = b) :
    cohomologyCast (congrArg (2 * ·) h) (cupPowEven y a) = cupPowEven y b := by
  cases h; rfl

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  cases h1; cases h2; rfl

private lemma sq_cast_arg {S : SteenrodSquareOperations} {X : Type} [TopologicalSpace X]
    {a b : ℕ} (hab : a = b) (n : ℕ) (x : SingCohomology X n) :
    cohomologyCast (by rw [hab] : n + a = n + b) (S.sq a n x) = S.sq b n x := by
  cases hab; rfl

private lemma sq_cohomologyCast {S : SteenrodSquareOperations} {X : Type} [TopologicalSpace X]
    {a n m : ℕ} (h : n = m) (x : SingCohomology X n) :
    S.sq a m (cohomologyCast h x) =
      cohomologyCast (by rw [h] : n + a = m + a) (S.sq a n x) := by
  cases h; rfl

private lemma evalTensorPairing_tmul
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (a b : SteenrodAlgebra) (x y : MilnorDual) :
    evalTensorPairing P a b (x ⊗ₜ[ZMod 2] y) = P x a * P y b := by
  simp [evalTensorPairing]

private lemma sq_y_3pow_2k_succ {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) {k : ℕ} (hk : 3 ≤ k) :
    S.sq (2 ^ (k + 1)) (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1))) =
      cohomologyCast (by
        have hk1 := two_pow_pred k (by omega)
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        omega : 2 * (5 * 2 ^ (k - 1)) = 2 * (3 * 2 ^ (k - 1)) + 2 ^ (k + 1))
        (cupPowEven CP.y (5 * 2 ^ (k - 1))) := by
  have hk1 := two_pow_pred k (by omega)
  have h2k1 : 2 ^ (k + 1) = 2 * (2 * 2 ^ (k - 1)) := by rw [pow_succ]; omega
  have hsq := hCP.sq_even (3 * 2 ^ (k - 1)) (2 * 2 ^ (k - 1))
  have hch : ((Nat.choose (3 * 2 ^ (k - 1)) (2 * 2 ^ (k - 1)) : ℕ) : ZMod 2) = 1 := by
    rw [show 3 * 2 ^ (k - 1) = 2 ^ (k - 1) * 3 by ring,
      show 2 * 2 ^ (k - 1) = 2 ^ (k - 1) * 2 by ring,
      choose_two_pow_mul_zmod2 (k - 1) 3 2]
    decide
  rw [hch, one_smul] at hsq
  have ht : 3 * 2 ^ (k - 1) + 2 * 2 ^ (k - 1) = 5 * 2 ^ (k - 1) := by ring
  have hcast := sq_cast_arg (S := S) h2k1.symm (2 * (3 * 2 ^ (k - 1)))
    (cupPowEven CP.y (3 * 2 ^ (k - 1)))
  rw [← hcast, hsq, cohomologyCast_trans, ← cupPowEven_cast CP.y ht.symm, cohomologyCast_trans]

private lemma sq_y_5pow_2k {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) {k : ℕ} (hk : 3 ≤ k) :
    S.sq (2 ^ k) (2 * (5 * 2 ^ (k - 1))) (cupPowEven CP.y (5 * 2 ^ (k - 1))) =
      cohomologyCast (by
        have hk1 := two_pow_pred k (by omega)
        omega : 2 * (3 * 2 ^ k) = 2 * (5 * 2 ^ (k - 1)) + 2 ^ k)
        (cupPowEven CP.y (3 * 2 ^ k)) := by
  have hk1 := two_pow_pred k (by omega)
  have hsq := hCP.sq_even (5 * 2 ^ (k - 1)) (2 ^ (k - 1))
  have hch : ((Nat.choose (5 * 2 ^ (k - 1)) (2 ^ (k - 1)) : ℕ) : ZMod 2) = 1 := by
    have heq : Nat.choose (5 * 2 ^ (k - 1)) (2 ^ (k - 1)) =
        Nat.choose (2 ^ (k - 1) * 5) (2 ^ (k - 1) * 1) := by
      congr 1 <;> ring
    rw [heq, choose_two_pow_mul_zmod2 (k - 1) 5 1]
    decide
  rw [hch, one_smul] at hsq
  have ht : 5 * 2 ^ (k - 1) + 2 ^ (k - 1) = 3 * 2 ^ k := by omega
  have hcast := sq_cast_arg (S := S) hk1 (2 * (5 * 2 ^ (k - 1)))
    (cupPowEven CP.y (5 * 2 ^ (k - 1)))
  rw [← hcast, hsq, cohomologyCast_trans, ← cupPowEven_cast CP.y ht.symm, cohomologyCast_trans]

private lemma sq_y_3pow_3k {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) {k : ℕ} (hk : 3 ≤ k) :
    S.sq (3 * 2 ^ k) (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1))) =
      cohomologyCast (by
        have hk1 := two_pow_pred k (by omega)
        omega : 2 * (3 * 2 ^ k) = 2 * (3 * 2 ^ (k - 1)) + 3 * 2 ^ k)
        (cupPowEven CP.y (3 * 2 ^ k)) := by
  have hk1 := two_pow_pred k (by omega)
  have h3 : 3 * 2 ^ k = 2 * (3 * 2 ^ (k - 1)) := by omega
  have hsq := hCP.sq_even (3 * 2 ^ (k - 1)) (3 * 2 ^ (k - 1))
  rw [Nat.choose_self, Nat.cast_one, one_smul] at hsq
  have ht : 3 * 2 ^ (k - 1) + 3 * 2 ^ (k - 1) = 3 * 2 ^ k := by omega
  have hcast := sq_cast_arg (S := S) h3.symm (2 * (3 * 2 ^ (k - 1)))
    (cupPowEven CP.y (3 * 2 ^ (k - 1)))
  rw [← hcast, hsq, cohomologyCast_trans, ← cupPowEven_cast CP.y ht.symm, cohomologyCast_trans]

private lemma exists_smul_cupPowEven {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (t : ℕ) (w : SingCohomology CP.space (2 * t)) :
    ∃ c : ZMod 2, c • cupPowEven CP.y t = w := by
  haveI : FiniteDimensional (ZMod 2) (SingCohomology CP.space (2 * t)) :=
    FiniteDimensional.of_finrank_pos (by rw [hCP.even_finrank t]; omega)
  have htop : Submodule.span (ZMod 2) ({cupPowEven CP.y t} : Set _) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_singleton (hCP.pow_ne_zero t), hCP.even_finrank t])
  have hmem : w ∈ Submodule.span (ZMod 2) ({cupPowEven CP.y t} : Set _) := by
    rw [htop]; trivial
  rw [Submodule.mem_span_singleton] at hmem
  exact hmem

private lemma sqMonomial_eq_one_of_sum_zero {I : List ℕ} (h : I.sum = 0) :
    sqMonomial I = 1 := by
  induction I with
  | nil => simp [sqMonomial]
  | cons a rest ih =>
    simp only [List.sum_cons] at h
    have ha : a = 0 := by omega
    have hr : rest.sum = 0 := by omega
    simp only [sqMonomial, List.map_cons, List.prod_cons, ha, sq_zero, one_mul]
    exact ih hr

private lemma act_eq_of_val_eq {S : SteenrodSquareOperations} (α : SteenrodAction S)
    {d : ℕ} {x y : SteenrodAlgebra} {hx : x ∈ steenrodDegreePiece d}
    {hy : y ∈ steenrodDegreePiece d} (hxy : x = y)
    {X : Type} [TopologicalSpace X] (n : ℕ) (u : SingCohomology X n) :
    α.act d ⟨x, hx⟩ n u = α.act d ⟨y, hy⟩ n u := by
  subst hxy; rfl

private lemma act_eq_of_deg_eq {S : SteenrodSquareOperations} (α : SteenrodAction S)
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) {x : SteenrodAlgebra}
    (hx₁ : x ∈ steenrodDegreePiece d₁) (hx₂ : x ∈ steenrodDegreePiece d₂)
    {X : Type} [TopologicalSpace X] (n : ℕ) (u : SingCohomology X n) :
    cohomologyCast (by rw [hd] : n + d₁ = n + d₂) (α.act d₁ ⟨x, hx₁⟩ n u) =
      α.act d₂ ⟨x, hx₂⟩ n u := by
  subst hd; rfl

private lemma act_zero_left {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) {X : Type} [TopologicalSpace X]
    (n : ℕ) (u : SingCohomology X n) :
    α.act d 0 n u = 0 := by
  have h := hα.act_add d 0 0 n u
  simp only [add_zero] at h
  exact add_left_eq_self.mp h.symm

private lemma act_smul_left {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) (c : ZMod 2) (a : ↥(steenrodDegreePiece d))
    {X : Type} [TopologicalSpace X] (n : ℕ) (u : SingCohomology X n) :
    α.act d (c • a) n u = c • α.act d a n u := by
  fin_cases c
  · simp [act_zero_left hα]
  · simp

private lemma act_sq_mul_eq_zero_of_cast {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {a d : ℕ} {x : SteenrodAlgebra}
    (hx : x ∈ steenrodDegreePiece d)
    (hax : Specs.SteenrodAlgebra.sq a * x ∈ steenrodDegreePiece (a + d))
    {X : Type} [TopologicalSpace X] (n : ℕ) (u : SingCohomology X n)
    (h : S.sq a (n + d) (α.act d ⟨x, hx⟩ n u) = 0) :
    α.act (a + d) ⟨Specs.SteenrodAlgebra.sq a * x, hax⟩ n u = 0 := by
  have hmul := hα.act_mul a d ⟨Specs.SteenrodAlgebra.sq a, sq_mem_degreePiece a⟩ ⟨x, hx⟩ n u hax
  rw [hα.act_sq, h] at hmul
  exact (cohomologyCast (by omega : n + (a + d) = n + d + a)).injective (by simpa using hmul)

/-- Action of `sqMonomial I` with `I.sum < 3 * 2^k` on `y^{3·2^{k-1}}`. -/
private lemma act_sqMonomial_y_3pow_lt
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    {S : SteenrodSquareOperations} {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    {k : ℕ} (hk : 3 ≤ k) :
    ∀ (I : List ℕ), I.sum < 3 * 2 ^ k →
      (I.sum ≠ 0 → I.sum ≠ 2 ^ k → I.sum ≠ 2 ^ (k + 1) →
        α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩
          (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1))) = 0) ∧
      (∀ hsum : I.sum = 2 ^ (k + 1),
        α.act (2 ^ (k + 1)) ⟨sqMonomial I, hsum ▸ sqMonomial_mem_degreePiece I⟩
          (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1))) =
          cohomologyCast (by
            have hk1 := two_pow_pred k (by omega)
            have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
            omega : 2 * (5 * 2 ^ (k - 1)) = 2 * (3 * 2 ^ (k - 1)) + 2 ^ (k + 1))
            (P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) (sqMonomial I) •
              cupPowEven CP.y (5 * 2 ^ (k - 1)))) := by
  have hk1 := two_pow_pred k (by omega)
  have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have h2k2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_succ, pow_succ]; ring
  intro I
  induction I with
  | nil =>
    intro _
    exact ⟨fun h0 _ _ => absurd rfl h0, fun hsum => by
      have := Nat.two_pow_pos (k + 1); simp at hsum; omega⟩
  | cons a rest ih =>
    intro hlt
    simp only [List.sum_cons] at hlt
    have hrest_lt : rest.sum < 3 * 2 ^ k := by omega
    obtain ⟨ih_zero, ih_2k1⟩ := ih hrest_lt
    by_cases ha0 : a = 0
    · subst ha0
      have heq : sqMonomial (0 :: rest) = sqMonomial rest := by simp [sqMonomial, sq_zero]
      have hsum_eq : (0 :: rest).sum = rest.sum := by simp
      refine ⟨fun h0 h1 h2 => ?_, fun hsum => ?_⟩
      · have hcast := act_eq_of_deg_eq α hsum_eq (sqMonomial_mem_degreePiece (0 :: rest))
          (by rw [← hsum_eq]; exact sqMonomial_mem_degreePiece (0 :: rest))
          (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1)))
        rw [act_eq_of_val_eq α (hy := sqMonomial_mem_degreePiece rest) heq] at hcast
        rw [ih_zero (by simpa using h0) (by simpa using h1) (by simpa using h2)] at hcast
        exact (cohomologyCast (by rw [hsum_eq] :
          2 * (3 * 2 ^ (k - 1)) + (0 :: rest).sum = 2 * (3 * 2 ^ (k - 1)) + rest.sum)).injective
          (by simpa using hcast)
      · rw [act_eq_of_val_eq α (hy := (by simpa using hsum) ▸ sqMonomial_mem_degreePiece rest) heq,
          heq]
        exact ih_2k1 (by simpa using hsum)
    · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
      by_cases hr0 : rest.sum = 0
      · have heq : sqMonomial (a :: rest) = Specs.SteenrodAlgebra.sq a := by
          simp only [sqMonomial, List.map_cons, List.prod_cons]
          rw [show (rest.map Specs.SteenrodAlgebra.sq).prod = sqMonomial rest from rfl,
            sqMonomial_eq_one_of_sum_zero hr0, mul_one]
        have hsum_eq : (a :: rest).sum = a := by simp [hr0]
        refine ⟨fun _ h1 h2 => ?_, fun hsum => ?_⟩
        · have ha_ne1 : a ≠ 2 ^ k := by simpa [hsum_eq] using h1
          have ha_ne2 : a ≠ 2 ^ (k + 1) := by simpa [hsum_eq] using h2
          have hcast := act_eq_of_deg_eq α hsum_eq (sqMonomial_mem_degreePiece (a :: rest))
            (by simpa [hsum_eq] using sqMonomial_mem_degreePiece (a :: rest))
            (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1)))
          rw [act_eq_of_val_eq α (hy := sq_mem_degreePiece a) heq, hα.act_sq,
            sq_y_3pow_eq_zero hCP hk ha0 ha_ne1 ha_ne2 (by omega)] at hcast
          exact (cohomologyCast (by rw [hsum_eq] :
            2 * (3 * 2 ^ (k - 1)) + (a :: rest).sum = 2 * (3 * 2 ^ (k - 1)) + a)).injective
            (by simpa using hcast)
        · have ha_eq : a = 2 ^ (k + 1) := by simp [hr0] at hsum; exact hsum
          subst ha_eq
          rw [act_eq_of_val_eq α (hy := sq_mem_degreePiece (2 ^ (k + 1))) heq, heq,
            P_xi1_pow_sq P hP, if_pos rfl, one_smul, hα.act_sq]
          exact sq_y_3pow_2k_succ hCP hk
      · have hrpos : 0 < rest.sum := Nat.pos_of_ne_zero hr0
        have heq_mul : sqMonomial (a :: rest) = Specs.SteenrodAlgebra.sq a * sqMonomial rest := by
          simp [sqMonomial]
        have hact_zero : α.act (a + rest.sum)
            ⟨Specs.SteenrodAlgebra.sq a * sqMonomial rest, by simpa [sqMonomial] using sqMonomial_mem_degreePiece (a :: rest)⟩
            (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1))) = 0 := by
          refine act_sq_mul_eq_zero_of_cast hα (sqMonomial_mem_degreePiece rest) _ _ _ ?_
          by_cases hr1 : rest.sum = 2 ^ k
          · have hdeg : 2 * (3 * 2 ^ (k - 1)) + rest.sum = 2 * 2 ^ (k + 1) := by omega
            obtain ⟨c, hc⟩ := exists_smul_cupPowEven hCP (2 ^ (k + 1))
              (cohomologyCast hdeg (α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩
                (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1)))))
            have hact_eq : α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩
                (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1))) =
                cohomologyCast hdeg.symm (c • cupPowEven CP.y (2 ^ (k + 1))) := by
              rw [hc, cohomologyCast_trans]; rfl
            rw [hact_eq, map_smul, map_smul, sq_cohomologyCast,
              sq_y_2pow_eq_zero hCP (k := k) (b := a) hapos (by omega), map_zero, smul_zero]
          · by_cases hr2 : rest.sum = 2 ^ (k + 1)
            · have hcast_rest := act_eq_of_deg_eq α hr2 (sqMonomial_mem_degreePiece rest)
                (hr2 ▸ sqMonomial_mem_degreePiece rest)
                (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1)))
              rw [ih_2k1 hr2] at hcast_rest
              have hdeg : 2 * (5 * 2 ^ (k - 1)) = 2 * (3 * 2 ^ (k - 1)) + rest.sum := by omega
              have hact_eq : α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩
                  (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1))) =
                  cohomologyCast hdeg
                    (P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) (sqMonomial rest) •
                      cupPowEven CP.y (5 * 2 ^ (k - 1))) := by
                have h := congrArg (cohomologyCast (by rw [hr2] :
                  2 * (3 * 2 ^ (k - 1)) + 2 ^ (k + 1) = 2 * (3 * 2 ^ (k - 1)) + rest.sum)) hcast_rest
                simpa [cohomologyCast_trans] using h
              rw [hact_eq, map_smul, map_smul, sq_cohomologyCast,
                sq_y_5pow_eq_zero hCP hk hapos (by omega : a < 2 ^ k), map_zero, smul_zero]
            · rw [ih_zero hr0 hr1 hr2, map_zero]
        refine ⟨fun _ _ _ => by simpa [sqMonomial, List.sum_cons] using hact_zero, fun hsum => ?_⟩
        have hP0 : P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) (sqMonomial (a :: rest)) = 0 := by
          rw [heq_mul, hP.coprod, milnorComul_xi1_two_pow (k + 1)]
          simp only [map_add, evalTensorPairing_tmul]
          have halt : a ≠ 2 ^ (k + 1) := by simp at hsum; omega
          rw [P_xi1_pow_sq P hP, if_neg halt.symm, zero_mul, zero_add,
            hP.graded 0 a (by omega) 1 one_mem_milnorDegreePiece (Specs.SteenrodAlgebra.sq a) (sq_mem_degreePiece a),
            zero_mul]
        rw [hP0, zero_smul, map_zero]
        have hcast := act_eq_of_deg_eq α (show a + rest.sum = 2 ^ (k + 1) by simpa using hsum)
          (by simpa [List.sum_cons] using sqMonomial_mem_degreePiece (a :: rest))
          (hsum ▸ sqMonomial_mem_degreePiece (a :: rest))
          (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1)))
        rw [act_eq_of_val_eq α (hy := by simpa [sqMonomial] using sqMonomial_mem_degreePiece (a :: rest)) heq_mul,
          hact_zero, map_zero] at hcast
        exact hcast.symm

/-- Action of `sqMonomial I` with `I.sum = 3 * 2^k` on `y^{3·2^{k-1}}`. -/
private lemma act_sqMonomial_y_3pow_eq
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    {S : SteenrodSquareOperations} {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    {k : ℕ} (hk : 3 ≤ k) :
    ∀ (I : List ℕ) (hsum : I.sum = 3 * 2 ^ k),
      α.act (3 * 2 ^ k) ⟨sqMonomial I, hsum ▸ sqMonomial_mem_degreePiece I⟩
        (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1))) =
        cohomologyCast (by
          have hk1 := two_pow_pred k (by omega)
          omega : 2 * (3 * 2 ^ k) = 2 * (3 * 2 ^ (k - 1)) + 3 * 2 ^ k)
          (P (eta k) (sqMonomial I) • cupPowEven CP.y (3 * 2 ^ k)) := by
  have hk1 := two_pow_pred k (by omega)
  have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have h2k2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_succ, pow_succ]; ring
  intro I
  induction I with
  | nil => intro hsum; simp at hsum
  | cons a rest ih =>
    intro hsum
    simp only [List.sum_cons] at hsum
    by_cases ha0 : a = 0
    · subst ha0
      have heq : sqMonomial (0 :: rest) = sqMonomial rest := by simp [sqMonomial, sq_zero]
      rw [act_eq_of_val_eq α (hy := (by omega : rest.sum = 3 * 2 ^ k) ▸ sqMonomial_mem_degreePiece rest) heq,
        heq]
      exact ih (by omega)
    · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
      by_cases hr0 : rest.sum = 0
      · have ha3 : a = 3 * 2 ^ k := by omega
        subst ha3
        have heq : sqMonomial (3 * 2 ^ k :: rest) = Specs.SteenrodAlgebra.sq (3 * 2 ^ k) := by
          simp only [sqMonomial, List.map_cons, List.prod_cons]
          rw [show (rest.map Specs.SteenrodAlgebra.sq).prod = sqMonomial rest from rfl,
            sqMonomial_eq_one_of_sum_zero hr0, mul_one]
        rw [act_eq_of_val_eq α (hy := sq_mem_degreePiece (3 * 2 ^ k)) heq, heq,
          P_eta_sq P hP k, one_smul, hα.act_sq]
        exact sq_y_3pow_3k hCP hk
      · have hrpos : 0 < rest.sum := Nat.pos_of_ne_zero hr0
        have hrlt : rest.sum < 3 * 2 ^ k := by omega
        have heq_mul : sqMonomial (a :: rest) = Specs.SteenrodAlgebra.sq a * sqMonomial rest := by simp [sqMonomial]
        have hP_mul : P (eta k) (sqMonomial (a :: rest)) =
            P ((xi 1 : MilnorDual) ^ (2 ^ k)) (Specs.SteenrodAlgebra.sq a) *
              P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) (sqMonomial rest) := by
          rw [heq_mul, hP.coprod, milnorComul_eta k]
          simp only [map_add, evalTensorPairing_tmul]
          rw [hP.graded (3 * 2 ^ k) a (by omega) _ (eta_mem_milnorDegreePiece k) _ (sq_mem_degreePiece a),
            hP.graded 0 a (by omega) _ one_mem_milnorDegreePiece _ (sq_mem_degreePiece a)]
          simp
        obtain ⟨ih_zero, ih_2k1⟩ := act_sqMonomial_y_3pow_lt P hP hα hCP hk rest hrlt
        by_cases hr2 : rest.sum = 2 ^ (k + 1)
        · have ha_eq : a = 2 ^ k := by omega
          subst ha_eq
          have hP_val : P (eta k) (sqMonomial (2 ^ k :: rest)) =
              P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) (sqMonomial rest) := by
            rw [hP_mul, P_xi1_pow_sq P hP, if_pos rfl, one_mul]
          rw [hP_val]
          have hmem3 : sqMonomial (2 ^ k :: rest) ∈ steenrodDegreePiece (3 * 2 ^ k) := by
            simpa [List.sum_cons, hsum] using sqMonomial_mem_degreePiece (2 ^ k :: rest)
          have hmul := hα.act_mul (2 ^ k) (2 ^ (k + 1)) ⟨Specs.SteenrodAlgebra.sq (2 ^ k), sq_mem_degreePiece _⟩
            ⟨sqMonomial rest, hr2 ▸ sqMonomial_mem_degreePiece rest⟩
            (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1)))
            (by
              have h3 : 2 ^ k + 2 ^ (k + 1) = 3 * 2 ^ k := by omega
              rw [h3, ← heq_mul]; exact hmem3)
          rw [hα.act_sq, ih_2k1 hr2, map_smul, map_smul, sq_cohomologyCast,
            sq_y_5pow_2k hCP hk, cohomologyCast_trans, ← map_smul] at hmul
          have hcast_eq := act_eq_of_deg_eq α (show 2 ^ k + 2 ^ (k + 1) = 3 * 2 ^ k by omega)
            (x := sqMonomial (2 ^ k :: rest))
            (by
              have h3 : 2 ^ k + 2 ^ (k + 1) = 3 * 2 ^ k := by omega
              rw [h3]; exact hmem3)
            hmem3
            (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1)))
          have hfin := congrArg (cohomologyCast (by omega :
            (2 * (3 * 2 ^ (k - 1)) + 2 ^ (k + 1)) + 2 ^ k =
              2 * (3 * 2 ^ (k - 1)) + 3 * 2 ^ k)) hmul
          rw [cohomologyCast_trans, cohomologyCast_trans] at hfin
          rw [← hcast_eq, act_eq_of_val_eq α (hy := by
              have h3 : 2 ^ k + 2 ^ (k + 1) = 3 * 2 ^ k := by omega
              rw [h3, ← heq_mul]; exact hmem3) heq_mul]
          exact hfin
        · -- `rest.sum ≠ 2^{k+1}`, so both sides are 0
          have hP0 : P (eta k) (sqMonomial (a :: rest)) = 0 := by
            rw [hP_mul, P_xi1_pow_sq P hP, if_neg (by omega : 2 ^ k ≠ a), zero_mul]
          rw [hP0, zero_smul, map_zero]
          have hact0 : α.act (a + rest.sum)
              ⟨Specs.SteenrodAlgebra.sq a * sqMonomial rest, by simpa [sqMonomial] using sqMonomial_mem_degreePiece (a :: rest)⟩
              (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1))) = 0 := by
            refine act_sq_mul_eq_zero_of_cast hα (sqMonomial_mem_degreePiece rest) _ _ _ ?_
            by_cases hr1 : rest.sum = 2 ^ k
            · have hdeg : 2 * (3 * 2 ^ (k - 1)) + rest.sum = 2 * 2 ^ (k + 1) := by omega
              obtain ⟨c, hc⟩ := exists_smul_cupPowEven hCP (2 ^ (k + 1))
                (cohomologyCast hdeg (α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩
                  (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1)))))
              have hact_eq : α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩
                  (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1))) =
                  cohomologyCast hdeg.symm (c • cupPowEven CP.y (2 ^ (k + 1))) := by
                rw [hc, cohomologyCast_trans]; rfl
              rw [hact_eq, map_smul, map_smul, sq_cohomologyCast,
                sq_y_2pow_eq_zero hCP (k := k) (b := a) hapos (by omega), map_zero, smul_zero]
            · rw [ih_zero hr0 hr1 hr2, map_zero]
          have hcast := act_eq_of_deg_eq α hsum
            (x := sqMonomial (a :: rest))
            (by simpa [List.sum_cons] using sqMonomial_mem_degreePiece (a :: rest))
            (by simpa [List.sum_cons, hsum] using sqMonomial_mem_degreePiece (a :: rest))
            (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1)))
          rw [act_eq_of_val_eq α (hy := by simpa [sqMonomial] using sqMonomial_mem_degreePiece (a :: rest)) heq_mul,
            hact0, map_zero] at hcast
          exact hcast.symm

/-- For every `a ∈ A_{3·2^k}`, its action on `y^{3·2^{k-1}}` is `P(η_k, a) • y^{3·2^k}`. -/
theorem act_y_3pow_eq_milnor
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    {S : SteenrodSquareOperations} {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    {k : ℕ} (hk : 3 ≤ k)
    (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece (3 * 2 ^ k)) :
    α.act (3 * 2 ^ k) ⟨a, ha⟩ (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1))) =
      cohomologyCast (by
        have hk1 : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← Nat.pow_succ]; congr 1; omega
        linarith : 2 * (3 * 2 ^ k) = 2 * (3 * 2 ^ (k - 1)) + 3 * 2 ^ k)
        (P (eta k) a • cupPowEven CP.y (3 * 2 ^ k)) := by
  refine Submodule.span_induction
    (p := fun a ha =>
      α.act (3 * 2 ^ k) ⟨a, ha⟩ (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1))) =
        cohomologyCast _ (P (eta k) a • cupPowEven CP.y (3 * 2 ^ k)))
    ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨I, hIsum, rfl⟩
    exact act_sqMonomial_y_3pow_eq P hP hα hCP hk I hIsum
  · simp only [map_zero, zero_smul]
    exact act_zero_left hα (3 * 2 ^ k) _ _
  · intro x y hx hy ihx ihy
    have hval : (⟨x + y, Submodule.add_mem _ hx hy⟩ : ↥(steenrodDegreePiece (3 * 2 ^ k))) =
        ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [hval, hα.act_add, ihx, ihy, map_add, add_smul, map_add]
  · intro c x hx ihx
    have hval : (⟨c • x, Submodule.smul_mem _ c hx⟩ : ↥(steenrodDegreePiece (3 * 2 ^ k))) =
        c • ⟨x, hx⟩ := rfl
    rw [hval, act_smul_left hα, ihx, ← map_smul, smul_smul]
    simp [map_smul, smul_eq_mul]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Eval.CPAction
