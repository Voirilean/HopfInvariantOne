import HopfInvariantOne.Specs.ProjectiveSpaces
import HopfInvariantOne.Specs.SecondaryOpsV2
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Pure `ℂP^∞` Steenrod-action vanishing lemmas for `CosetSquaringStableAuxVanish`

Provides the purely algebraic `ℂP^∞` vanishing facts needed for the auxiliary terms in Adams
Theorem 3.7.2 (`k ≥ 3`):
1. `cp_odd_eq_zero`: `H^{2m+1}(ℂP^∞; ℤ₂) = 0`.
2. `cp_act_two_pow_eq_zero`: for `0 < d < 2 · 2^m` and `a ∈ A_d`,
   `α.act d a (2 · 2^m) x = 0` for all `x ∈ H^{2 · 2^m}(ℂP^∞; ℤ₂)`.
3. `cp_act_two_pow_ne_eq_zero`: for `0 < d < 2^{k+2}` with `d ≠ 2^{k+1}` and `a ∈ A_d`,
   `α.act d a (2 · 2^k) (y^{2^k}) = 0`.
4. `cp_act_3pow_ne_eq_zero`: for `k ≥ 3`, `0 < d < 2^{k+1}` with `d ≠ 2^k`, and `a ∈ A_d`,
   `α.act d a (2 · (3 · 2^{k-1})) x = 0` for all `x ∈ H^{2 · (3 · 2^{k-1})}(ℂP^∞; ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.CPAlg

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2

private lemma two_pow_pred (k : ℕ) (hk : 1 ≤ k) : 2 * 2 ^ (k - 1) = 2 ^ k := by
  rw [mul_comm, ← Nat.pow_succ]; congr 1; omega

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

lemma cp_odd_eq_zero {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) {m : ℕ} (hm : Odd m)
    (w : SingCohomology CP.space m) : w = 0 := by
  rcases hm with ⟨t, rfl⟩
  haveI := hCP.odd_subsingleton t
  exact Subsingleton.elim w 0

lemma exists_smul_cupPowEven {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (t : ℕ)
    (w : SingCohomology CP.space (2 * t)) :
    ∃ c : ZMod 2, c • cupPowEven CP.y t = w := by
  haveI : FiniteDimensional (ZMod 2) (SingCohomology CP.space (2 * t)) :=
    Module.finite_of_finrank_pos (by rw [hCP.even_finrank t]; omega)
  have htop : Submodule.span (ZMod 2) {cupPowEven CP.y t} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton (hCP.pow_ne_zero t), hCP.even_finrank t]
  have hw : w ∈ Submodule.span (ZMod 2) {cupPowEven CP.y t} := by
    rw [htop]; exact Submodule.mem_top
  exact Submodule.mem_span_singleton.mp hw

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

private lemma sq_y_two_pow_eq_zero {S : SteenrodSquareOperations}
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    {m b : ℕ} (hb0 : 0 < b) (hblt : b < 2 * 2 ^ m) :
    S.sq b (2 * 2 ^ m) (cupPowEven CP.y (2 ^ m)) = 0 := by
  refine sq_cupPowEven_eq_zero_of_two_dvd hCP fun q hq => ?_
  simpa using two_dvd_choose_two_pow_mul m 1 q (by omega) (by omega)

private lemma sq_y_two_pow_ne_eq_zero {S : SteenrodSquareOperations}
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    {m b : ℕ} (hb0 : 0 < b) (hbne : b ≠ 2 * 2 ^ m) :
    S.sq b (2 * 2 ^ m) (cupPowEven CP.y (2 ^ m)) = 0 := by
  by_cases hlt : b < 2 * 2 ^ m
  · exact sq_y_two_pow_eq_zero hCP hb0 hlt
  · refine sq_cupPowEven_eq_zero_of_two_dvd hCP fun q hq => ?_
    have hgt : 2 ^ m < q := by omega
    rw [Nat.choose_eq_zero_of_lt hgt]
    exact dvd_zero 2

private lemma sq_y_3pow_eq_zero {S : SteenrodSquareOperations}
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    {k : ℕ} (hk : 3 ≤ k) {b : ℕ} (hb0 : 0 < b) (hb1 : b ≠ 2 ^ k) (hblt : b < 2 ^ (k + 1)) :
    S.sq b (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1))) = 0 := by
  have hk1 := two_pow_pred k (by omega)
  refine sq_cupPowEven_eq_zero_of_two_dvd hCP fun q hq => ?_
  rw [show 3 * 2 ^ (k - 1) = 2 ^ (k - 1) * 3 by ring]
  by_cases hdvd : 2 ^ (k - 1) ∣ q
  · rcases hdvd with ⟨r, rfl⟩
    have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hr : r = 0 ∨ r = 1 ∨ r ≥ 2 := by omega
    rcases hr with rfl | rfl | hge
    · exfalso; omega
    · exfalso; omega
    · exfalso
      have : 2 ^ (k - 1) * 2 ≤ 2 ^ (k - 1) * r := Nat.mul_le_mul_left _ hge
      omega
  · exact two_dvd_choose_of_not_dvd (k - 1) 3 q hdvd

private lemma sq_cohomologyCast_eq_zero {S : SteenrodSquareOperations}
    {X : Type} [TopologicalSpace X] {n₁ n₂ a : ℕ} (h : n₁ = n₂)
    (x : SingCohomology X n₁) (hx : S.sq a n₁ x = 0) :
    S.sq a n₂ (cohomologyCast h x) = 0 := by
  subst h; exact hx

private lemma act_zero_elem {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X] (d n : ℕ)
    (x : SingCohomology X n) : α.act d 0 n x = 0 := by
  have h := hα.act_add d 0 0 n x
  rw [add_zero] at h
  have h' : α.act d 0 n x + 0 = α.act d 0 n x + α.act d 0 n x := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

private lemma sqMonomial_eq_one_of_sum_zero :
    ∀ {I : List ℕ}, I.sum = 0 → sqMonomial I = 1
  | [], _ => rfl
  | a :: rest, h => by
    simp only [List.sum_cons, Nat.add_eq_zero] at h
    simp only [sqMonomial, List.map_cons, List.prod_cons, h.1, sq_zero, one_mul]
    exact sqMonomial_eq_one_of_sum_zero h.2

private lemma act_cast_deg {S : SteenrodSquareOperations} (α : SteenrodAction S)
    {X : Type} [TopologicalSpace X] {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    {a₁ a₂ : SteenrodAlgebra} (ha : a₁ = a₂)
    (h1 : a₁ ∈ steenrodDegreePiece d₁) (h2 : a₂ ∈ steenrodDegreePiece d₂)
    (n : ℕ) (x : SingCohomology X n) :
    α.act d₂ ⟨a₂, h2⟩ n x =
      cohomologyCast (by omega : n + d₁ = n + d₂) (α.act d₁ ⟨a₁, h1⟩ n x) := by
  subst hd; subst ha; rfl

private lemma act_sqMonomial_sum_zero_cp {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (t : ℕ) {rest : List ℕ} (hrest : rest.sum = 0) :
    α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩
      (2 * t) (cupPowEven CP.y t) =
    cohomologyCast (by omega : 2 * t = 2 * t + rest.sum) (cupPowEven CP.y t) := by
  have h1 := sqMonomial_eq_one_of_sum_zero hrest
  rw [act_cast_deg α hrest.symm (by rw [h1, sq_zero] : Specs.SteenrodAlgebra.sq 0 = sqMonomial rest)
    (sq_mem_degreePiece 0) (sqMonomial_mem_degreePiece rest) (2 * t) (cupPowEven CP.y t),
    hα.act_sq, hCP.sq_even t 0]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_smul]
  have hcomp : ∀ {a b c : ℕ} (p : a = b) (q : b = c) (r : a = c) (z : SingCohomology CP.space a),
      cohomologyCast q (cohomologyCast p z) = cohomologyCast r z := by
    intro a b c p q r z; subst p; subst q; rfl
  exact hcomp _ _ _ _

private lemma act_sqMonomial_cons_eq_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X] (n a : ℕ) (rest : List ℕ)
    (x : SingCohomology X n)
    (h : S.sq a (n + rest.sum)
      (α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ n x) = 0) :
    α.act (a :: rest).sum ⟨sqMonomial (a :: rest), sqMonomial_mem_degreePiece (a :: rest)⟩ n x = 0 := by
  have hsum : a + rest.sum = (a :: rest).sum := List.sum_cons.symm
  have hmon : Specs.SteenrodAlgebra.sq a * sqMonomial rest = sqMonomial (a :: rest) := by
    simp [sqMonomial]
  have hmem : Specs.SteenrodAlgebra.sq a * sqMonomial rest ∈ steenrodDegreePiece (a + rest.sum) := by
    rw [hmon, hsum]; exact sqMonomial_mem_degreePiece (a :: rest)
  rw [act_cast_deg α hsum hmon hmem (sqMonomial_mem_degreePiece (a :: rest)) n x]
  suffices h0 : α.act (a + rest.sum) ⟨Specs.SteenrodAlgebra.sq a * sqMonomial rest, hmem⟩ n x = 0 by
    rw [h0, map_zero]
  have hmul := hα.act_mul a rest.sum ⟨Specs.SteenrodAlgebra.sq a, sq_mem_degreePiece a⟩
    ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ n x hmem
  apply (cohomologyCast (by omega : n + (a + rest.sum) = (n + rest.sum) + a)).injective
  rw [map_zero, hmul, hα.act_sq, h]

private lemma act_degreePiece_of_monomials {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X] (d n : ℕ)
    (x : SingCohomology X n)
    (hmon : ∀ (I : List ℕ) (hI : I.sum = d),
      α.act d ⟨sqMonomial I, hI ▸ sqMonomial_mem_degreePiece I⟩ n x = 0)
    (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece d) :
    α.act d ⟨a, ha⟩ n x = 0 := by
  refine Submodule.span_induction
    (p := fun y hy => α.act d ⟨y, hy⟩ n x = 0) ?_ ?_ ?_ ?_ ha
  · rintro y ⟨I, hI, rfl⟩
    exact hmon I hI
  · exact act_zero_elem hα d n x
  · intro y z hy hz h1 h2
    have hadd := hα.act_add d ⟨y, hy⟩ ⟨z, hz⟩ n x
    change α.act d ⟨y + z, Submodule.add_mem _ hy hz⟩ n x = 0
    rw [show (⟨y + z, Submodule.add_mem _ hy hz⟩ : ↥(steenrodDegreePiece d)) =
      ⟨y, hy⟩ + ⟨z, hz⟩ from rfl, hadd, h1, h2, add_zero]
  · intro c y hy h1
    rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
    · have h0 : (⟨(0 : ZMod 2) • y, Submodule.smul_mem _ 0 hy⟩ : ↥(steenrodDegreePiece d)) = 0 := by
        ext; simp
      rw [h0]
      exact act_zero_elem hα d n x
    · have h1' : (⟨(1 : ZMod 2) • y, Submodule.smul_mem _ 1 hy⟩ : ↥(steenrodDegreePiece d)) = ⟨y, hy⟩ := by
        ext; simp
      rw [h1']
      exact h1

private lemma act_sqMonomial_two_pow_eq_zero {S : SteenrodSquareOperations}
    {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP) (m : ℕ) :
    ∀ (I : List ℕ), 0 < I.sum → I.sum < 2 * 2 ^ m →
      α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩ (2 * 2 ^ m)
        (cupPowEven CP.y (2 ^ m)) = 0
  | [], hpos, _ => by simp at hpos
  | a :: rest, hpos, hlt => by
    refine act_sqMonomial_cons_eq_zero hα (2 * 2 ^ m) a rest (cupPowEven CP.y (2 ^ m)) ?_
    simp only [List.sum_cons] at hpos hlt
    by_cases hrest : rest.sum = 0
    · rw [act_sqMonomial_sum_zero_cp hα hCP (2 ^ m) hrest]
      exact sq_cohomologyCast_eq_zero (by omega) _ (sq_y_two_pow_eq_zero hCP (by omega) (by omega))
    · rw [act_sqMonomial_two_pow_eq_zero hα hCP m rest (by omega) (by omega), map_zero]

/-- For `0 < d < 2 * 2^m`, every `a ∈ A_d` annihilates `H^{2 * 2^m}(ℂP^∞; ℤ₂)`. -/
lemma cp_act_two_pow_eq_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) {m d : ℕ} (hd0 : 0 < d) (hdlt : d < 2 * 2 ^ m)
    (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece d)
    (x : SingCohomology CP.space (2 * 2 ^ m)) :
    α.act d ⟨a, ha⟩ (2 * 2 ^ m) x = 0 := by
  obtain ⟨c, rfl⟩ := exists_smul_cupPowEven hCP (2 ^ m) x
  rw [map_smul]
  suffices h0 : α.act d ⟨a, ha⟩ (2 * 2 ^ m) (cupPowEven CP.y (2 ^ m)) = 0 by
    rw [h0, smul_zero]
  refine act_degreePiece_of_monomials hα d (2 * 2 ^ m) (cupPowEven CP.y (2 ^ m)) ?_ a ha
  intro I hI
  subst hI
  exact act_sqMonomial_two_pow_eq_zero hα hCP m I hd0 hdlt

private lemma sq_zero_on_deg_eq_two_pow {S : SteenrodSquareOperations}
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    {m n a : ℕ} (hdeg : n = 2 * 2 ^ m) (ha0 : 0 < a) (halt : a < 2 * 2 ^ m)
    (w : SingCohomology CP.space n) : S.sq a n w = 0 := by
  subst hdeg
  obtain ⟨c, rfl⟩ := exists_smul_cupPowEven hCP (2 ^ m) w
  rw [map_smul, sq_y_two_pow_eq_zero hCP ha0 halt, smul_zero]

private lemma act_sqMonomial_two_pow_ne_eq_zero {S : SteenrodSquareOperations}
    {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP) (k : ℕ) :
    ∀ (I : List ℕ), 0 < I.sum → I.sum < 2 ^ (k + 2) → I.sum ≠ 2 ^ (k + 1) →
      α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩ (2 * 2 ^ k)
        (cupPowEven CP.y (2 ^ k)) = 0
  | [], hpos, _, _ => by simp at hpos
  | a :: rest, hpos, hlt, hne => by
    refine act_sqMonomial_cons_eq_zero hα (2 * 2 ^ k) a rest (cupPowEven CP.y (2 ^ k)) ?_
    simp only [List.sum_cons] at hpos hlt hne
    have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hp2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
    by_cases hrest0 : rest.sum = 0
    · rw [act_sqMonomial_sum_zero_cp hα hCP (2 ^ k) hrest0]
      exact sq_cohomologyCast_eq_zero (by omega) _
        (sq_y_two_pow_ne_eq_zero hCP (by omega) (by omega))
    · by_cases hrest1 : rest.sum = 2 ^ (k + 1)
      · exact sq_zero_on_deg_eq_two_pow hCP (m := k + 1) (by omega) (by omega) (by omega) _
      · rw [act_sqMonomial_two_pow_ne_eq_zero hα hCP k rest (by omega) (by omega) hrest1, map_zero]

/-- For `0 < d < 2^{k+2}` with `d ≠ 2^{k+1}`, every `a ∈ A_d` annihilates `y^{2^k}`. -/
lemma cp_act_two_pow_ne_eq_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) {k d : ℕ}
    (hd0 : 0 < d) (hdlt : d < 2 ^ (k + 2)) (hdne : d ≠ 2 ^ (k + 1))
    (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece d) :
    α.act d ⟨a, ha⟩ (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 := by
  refine act_degreePiece_of_monomials hα d (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) ?_ a ha
  intro I hI
  subst hI
  exact act_sqMonomial_two_pow_ne_eq_zero hα hCP k I hd0 hdlt hdne

private lemma act_sqMonomial_3pow_ne_eq_zero {S : SteenrodSquareOperations}
    {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    {k : ℕ} (hk : 3 ≤ k) :
    ∀ (I : List ℕ), 0 < I.sum → I.sum < 2 ^ (k + 1) → I.sum ≠ 2 ^ k →
      α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩
        (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1))) = 0
  | [], hpos, _, _ => by simp at hpos
  | a :: rest, hpos, hlt, hne => by
    refine act_sqMonomial_cons_eq_zero hα (2 * (3 * 2 ^ (k - 1))) a rest
      (cupPowEven CP.y (3 * 2 ^ (k - 1))) ?_
    simp only [List.sum_cons] at hpos hlt hne
    have hk1 := two_pow_pred k (by omega)
    have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    by_cases hrest0 : rest.sum = 0
    · rw [act_sqMonomial_sum_zero_cp hα hCP (3 * 2 ^ (k - 1)) hrest0]
      exact sq_cohomologyCast_eq_zero (by omega) _
        (sq_y_3pow_eq_zero hCP hk (by omega) (by omega) (by omega))
    · by_cases hrest1 : rest.sum = 2 ^ k
      · exact sq_zero_on_deg_eq_two_pow hCP (m := k + 1) (by omega) (by omega) (by omega) _
      · rw [act_sqMonomial_3pow_ne_eq_zero hα hCP hk rest (by omega) (by omega) hrest1, map_zero]

/-- For `k ≥ 3` and `0 < d < 2^{k+1}` with `d ≠ 2^k`, every `a ∈ A_d` annihilates
`H^{2 · (3 · 2^{k-1})}(ℂP^∞; ℤ₂)`. -/
lemma cp_act_3pow_ne_eq_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) {k d : ℕ} (hk : 3 ≤ k)
    (hd0 : 0 < d) (hdlt : d < 2 ^ (k + 1)) (hdne : d ≠ 2 ^ k)
    (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece d)
    (x : SingCohomology CP.space (2 * (3 * 2 ^ (k - 1)))) :
    α.act d ⟨a, ha⟩ (2 * (3 * 2 ^ (k - 1))) x = 0 := by
  obtain ⟨c, rfl⟩ := exists_smul_cupPowEven hCP (3 * 2 ^ (k - 1)) x
  rw [map_smul]
  suffices h0 : α.act d ⟨a, ha⟩ (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1))) = 0 by
    rw [h0, smul_zero]
  refine act_degreePiece_of_monomials hα d (2 * (3 * 2 ^ (k - 1)))
    (cupPowEven CP.y (3 * 2 ^ (k - 1))) ?_ a ha
  intro I hI
  subst hI
  exact act_sqMonomial_3pow_ne_eq_zero hα hCP hk I hd0 hdlt hdne

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.CPAlg
