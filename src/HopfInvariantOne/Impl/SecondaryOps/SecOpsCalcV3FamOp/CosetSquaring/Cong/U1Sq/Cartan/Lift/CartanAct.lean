import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SteenrodSquares
import HopfInvariantOne.Specs.SecondaryOpsV2
import HopfInvariantOne.Impl.SteenrodMilnor.AdemDecomposable
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

/-!
# Steenrod Algebra Action on Cup Products under Vanishing `Sq^{2^r}`

Two small algebraic helpers for `CartanProdFiberLift`:
1. `sq_eq_zero_of_pow_two_zero`: if `Sq^{2^r} y = 0` for all `r ≤ k`, then `Sq^j y = 0` for all
   `0 < j ≤ 2^k`.
2. `act_cupProduct_of_sq_zero`: if `Sq^j y = 0` for all `0 < j ≤ d`, then for any `a ∈ A_d`,
   `a · (x ⌣ y) = (a · x) ⌣ y` (up to `cohomologyCast`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.CartanAct

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Impl.SteenrodMilnor.AdemDecomposable
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

noncomputable section

private lemma cohomologyCast_rfl {X : Type} [TopologicalSpace X] {a : ℕ}
    (x : SingCohomology X a) : cohomologyCast (rfl : a = a) x = x := rfl

private lemma cohomologyCast_cupProduct_left {X : Type} [TopologicalSpace X]
    {a b c : ℕ} (h : a = b) (x : SingCohomology X a) (y : SingCohomology X c) :
    cupProduct b c (cohomologyCast h x) y =
      cohomologyCast (by omega : a + c = b + c) (cupProduct a c x y) := by
  subst h; rfl

private lemma cohomologyCast_cupProduct_right {X : Type} [TopologicalSpace X]
    {a b c : ℕ} (h : b = c) (x : SingCohomology X a) (y : SingCohomology X b) :
    cupProduct a c x (cohomologyCast h y) =
      cohomologyCast (by omega : a + b = a + c) (cupProduct a b x y) := by
  subst h; rfl

lemma mul_mem_degreePiece {a b : ℕ} {x y : SteenrodAlgebra}
    (hx : x ∈ steenrodDegreePiece a) (hy : y ∈ steenrodDegreePiece b) :
    x * y ∈ steenrodDegreePiece (a + b) := by
  refine Submodule.span_induction
    (p := fun u _ => u * y ∈ steenrodDegreePiece (a + b)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨I, rfl, rfl⟩
    refine Submodule.span_induction
      (p := fun v _ => sqMonomial I * v ∈ steenrodDegreePiece (I.sum + b)) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨J, rfl, rfl⟩
      have hmul : sqMonomial I * sqMonomial J = sqMonomial (I ++ J) := by
        simp [sqMonomial, List.map_append, List.prod_append]
      rw [hmul, ← List.sum_append]
      exact sqMonomial_mem_degreePiece (I ++ J)
    · dsimp only; rw [mul_zero]; exact Submodule.zero_mem _
    · intro v₁ v₂ _ _ h₁ h₂; dsimp only at h₁ h₂ ⊢; rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
    · intro c v _ hv; dsimp only at hv ⊢; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hv
  · dsimp only; rw [zero_mul]; exact Submodule.zero_mem _
  · intro u₁ u₂ _ _ h₁ h₂; dsimp only at h₁ h₂ ⊢; rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  · intro c u _ hu; dsimp only at hu ⊢; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu

lemma steenrodDecomposable_le_degreePiece (n : ℕ) :
    steenrodDecomposable n ≤ steenrodDegreePiece n := by
  rw [steenrodDecomposable, Submodule.span_le]
  rintro x ⟨a, b, _, _, hab, y, hy, rfl⟩
  rw [← hab]
  exact mul_mem_degreePiece hy (sq_mem_degreePiece b)

lemma act_smul_elem {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) (c : ZMod 2) (a : ↥(steenrodDegreePiece d))
    {X : Type} [TopologicalSpace X] (m : ℕ) (x : SingCohomology X m) :
    α.act d (c • a) m x = c • α.act d a m x := by
  fin_cases c
  · simp [act_zero_elem hα]
  · simp

lemma act_one_elem {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {X : Type} [TopologicalSpace X] (m : ℕ) (x : SingCohomology X m)
    (h1 : (1 : SteenrodAlgebra) ∈ steenrodDegreePiece 0) :
    α.act 0 ⟨1, h1⟩ m x = cohomologyCast (Nat.add_zero m) x := by
  have heq : (⟨1, h1⟩ : ↥(steenrodDegreePiece 0)) = ⟨sq 0, sq_mem_degreePiece 0⟩ :=
    Subtype.ext sq_zero.symm
  rw [heq, hα.act_sq, hS.sq_zero]

/-- If `Sq^{2^r} y = 0` for all `r ≤ k`, then `Sq^j y = 0` for all `0 < j ≤ 2^k`. -/
theorem sq_eq_zero_of_pow_two_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α)
    {X : Type} [TopologicalSpace X] {k m : ℕ} {y : SingCohomology X m}
    (hy : ∀ r : ℕ, r ≤ k → S.sq (2 ^ r) m y = 0) :
    ∀ j : ℕ, 0 < j → j ≤ 2 ^ k → S.sq j m y = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj_pos hj_le
    by_cases hpow : ∃ r : ℕ, j = 2 ^ r
    · rcases hpow with ⟨r, rfl⟩
      have hr : r ≤ k := by
        by_contra hlt; push_neg at hlt
        have := Nat.pow_lt_pow_right (by omega : 1 < 2) hlt; omega
      exact hy r hr
    · push_neg at hpow
      have hdec := sq_mem_decomposable_of_not_pow_two j hj_pos hpow
      rw [← hα.act_sq]
      have hsub := steenrodDecomposable_le_degreePiece j
      refine Submodule.span_induction
        (p := fun a _ => ∀ hd' : a ∈ steenrodDegreePiece j, α.act j ⟨a, hd'⟩ m y = 0)
        ?_ ?_ ?_ ?_ hdec (sq_mem_degreePiece j)
      · rintro _ ⟨a, b, ha, hb, hab, u, hu, rfl⟩ hd'
        subst hab
        have hmul := hα.act_mul a b ⟨u, hu⟩ ⟨sq b, sq_mem_degreePiece b⟩ m y hd'
        have hsqb : α.act b ⟨sq b, sq_mem_degreePiece b⟩ m y = 0 := by
          rw [hα.act_sq]; exact ih b (by omega) hb (by omega)
        rw [hsqb, map_zero] at hmul
        exact (cohomologyCast (by omega : m + (a + b) = m + b + a)).injective (by
          rw [hmul, map_zero])
      · intro hd'
        have h0 : (⟨0, hd'⟩ : ↥(steenrodDegreePiece j)) = 0 := rfl
        rw [h0]; exact act_zero_elem hα j m y
      · intro u v hu hv ihu ihv hd'
        have hu' : u ∈ steenrodDegreePiece j := hsub hu
        have hv' : v ∈ steenrodDegreePiece j := hsub hv
        have hadd : (⟨u + v, hd'⟩ : ↥(steenrodDegreePiece j)) = ⟨u, hu'⟩ + ⟨v, hv'⟩ := rfl
        rw [hadd, hα.act_add, ihu hu', ihv hv', add_zero]
      · intro c u hu ihu hd'
        have hu' : u ∈ steenrodDegreePiece j := hsub hu
        have hsm : (⟨c • u, hd'⟩ : ↥(steenrodDegreePiece j)) = c • ⟨u, hu'⟩ := rfl
        rw [hsm, act_smul_elem hα, ihu hu', smul_zero]

/-- Cartan formula for any Steenrod algebra element `a ∈ A_d` when `Sq^j y = 0` for `0 < j ≤ d`. -/
theorem act_cupProduct_of_sq_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {X : Type} [TopologicalSpace X] {d m n : ℕ}
    {x : SingCohomology X m} {y : SingCohomology X n}
    (hy : ∀ j : ℕ, 0 < j → j ≤ d → S.sq j n y = 0)
    (a : ↥(steenrodDegreePiece d)) :
    α.act d a (m + n) (cupProduct m n x y) =
      cohomologyCast (by omega : (m + d) + n = (m + n) + d)
        (cupProduct (m + d) n (α.act d a m x) y) := by
  have hsq_cup : ∀ (k : ℕ) (hk : k ≤ d) {p : ℕ} (z : SingCohomology X p),
      S.sq k (p + n) (cupProduct p n z y) =
        cohomologyCast (by omega : (p + k) + n = (p + n) + k)
          (cupProduct (p + k) n (S.sq k p z) y) := by
    intro k hk p z
    rw [hS.sq_cartan k p n z y]
    rw [Finset.sum_eq_single k]
    · simp only [le_refl, ↓reduceDIte]
      have h0 : k - k = 0 := Nat.sub_self k
      have hcast_k : ∀ {t : ℕ} (ht : t = 0),
          cohomologyCast (by omega : (p + k) + (n + t) = (p + n) + k)
            (cupProduct (p + k) (n + t) (S.sq k p z) (S.sq t n y)) =
          cohomologyCast (by omega : (p + k) + n = (p + n) + k)
            (cupProduct (p + k) n (S.sq k p z) y) := by
        intro t ht; subst ht
        rw [hS.sq_zero]; rfl
      exact hcast_k h0
    · intro i hi hik
      rw [Finset.mem_range] at hi
      have hle : i ≤ k := by omega
      simp only [hle, ↓reduceDIte]
      rw [hy (k - i) (by omega) (by omega), map_zero, map_zero]
    · intro hk'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk'
  have hmon : ∀ I : List ℕ, I.sum ≤ d →
      α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩ (m + n) (cupProduct m n x y) =
        cohomologyCast (by omega : (m + I.sum) + n = (m + n) + I.sum)
          (cupProduct (m + I.sum) n
            (α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩ m x) y) := by
    intro I
    induction I with
    | nil =>
      intro _
      simp only [List.sum_nil, sqMonomial, List.map_nil, List.prod_nil]
      rw [act_one_elem hS hα, act_one_elem hS hα]; rfl
    | cons c rest ih =>
      intro hsum
      have hsum_c : c ≤ d := by simp only [List.sum_cons] at hsum; omega
      have hsum_r : rest.sum ≤ d := by simp only [List.sum_cons] at hsum; omega
      have hL := hα.act_mul c rest.sum ⟨sq c, sq_mem_degreePiece c⟩
        ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ (m + n) (cupProduct m n x y)
        (sqMonomial_mem_degreePiece (c :: rest))
      have hR := hα.act_mul c rest.sum ⟨sq c, sq_mem_degreePiece c⟩
        ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ m x
        (sqMonomial_mem_degreePiece (c :: rest))
      rw [hα.act_sq] at hL hR
      rw [ih hsum_r] at hL
      have hsq_cast : ∀ {a b : ℕ} (hab : a = b) (z : SingCohomology X a),
          S.sq c b (cohomologyCast hab z) =
            cohomologyCast (by omega : a + c = b + c) (S.sq c a z) := by
        intro a b hab z; subst hab; rfl
      rw [hsq_cast, hsq_cup c hsum_c] at hL
      have hL' := congrArg (cohomologyCast (by omega : ((m + n) + rest.sum) + c = (m + n) + (c + rest.sum))) hL
      rw [cohomologyCast_comp, cohomologyCast_rfl, cohomologyCast_comp, cohomologyCast_comp] at hL'
      have hR' : α.act (c + rest.sum) ⟨Specs.SteenrodAlgebra.sq c * sqMonomial rest, sqMonomial_mem_degreePiece (c :: rest)⟩ m x =
          cohomologyCast (by omega : (m + rest.sum) + c = m + (c + rest.sum))
            (S.sq c (m + rest.sum) (α.act rest.sum ⟨sqMonomial rest, sqMonomial_mem_degreePiece rest⟩ m x)) := by
        rw [← hR, cohomologyCast_comp, cohomologyCast_rfl]
      change α.act (c + rest.sum) ⟨Specs.SteenrodAlgebra.sq c * sqMonomial rest, sqMonomial_mem_degreePiece (c :: rest)⟩
          (m + n) (cupProduct m n x y) =
        cohomologyCast (by omega : (m + (c + rest.sum)) + n = (m + n) + (c + rest.sum))
          (cupProduct (m + (c + rest.sum)) n
            (α.act (c + rest.sum) ⟨Specs.SteenrodAlgebra.sq c * sqMonomial rest, sqMonomial_mem_degreePiece (c :: rest)⟩ m x) y)
      rw [hL', hR', cohomologyCast_cupProduct_left (by omega), cohomologyCast_comp]
  rcases a with ⟨a, ha⟩
  refine Submodule.span_induction
    (p := fun u _ => ∀ hd' : u ∈ steenrodDegreePiece d,
      α.act d ⟨u, hd'⟩ (m + n) (cupProduct m n x y) =
        cohomologyCast (by omega : (m + d) + n = (m + n) + d)
          (cupProduct (m + d) n (α.act d ⟨u, hd'⟩ m x) y))
    ?_ ?_ ?_ ?_ ha ha
  · rintro _ ⟨I, rfl, rfl⟩ hd'
    exact hmon I le_rfl
  · intro hd'
    have h0 : (⟨0, hd'⟩ : ↥(steenrodDegreePiece d)) = 0 := rfl
    rw [h0, act_zero_elem hα, act_zero_elem hα, LinearMap.map_zero, LinearMap.zero_apply, map_zero]
  · intro u v hu hv ihu ihv hd'
    have hadd : (⟨u + v, hd'⟩ : ↥(steenrodDegreePiece d)) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
    rw [hadd, hα.act_add, hα.act_add, ihu hu, ihv hv, LinearMap.map_add, LinearMap.add_apply, map_add]
  · intro c u hu ihu hd'
    have hsm : (⟨c • u, hd'⟩ : ↥(steenrodDegreePiece d)) = c • ⟨u, hu⟩ := rfl
    rw [hsm, act_smul_elem hα, act_smul_elem hα, ihu hu]
    fin_cases c <;> simp

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.CartanAct
