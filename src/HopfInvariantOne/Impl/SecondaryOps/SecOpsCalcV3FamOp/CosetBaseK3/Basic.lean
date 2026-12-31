import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Basic

/-!
# Reduction of `M10M_SQFAM_COSET_BASE_K3` from the three `k = 2 → k = 3` subcards

Combines:
1. `UniversalCosetPsiExists` (`M10M_SQFAM_COSET_BASE_K3_PSI_EXIST`),
2. `UniversalCosetPsiEval` (`M10M_SQFAM_COSET_BASE_K3_PSI_EVAL`),
3. `UniversalCosetStep23` (`M10M_SQFAM_COSET_BASE_K3_STEP23`),
together with the cup-power multiplication law `y^6 ⌣ y^6 = y^{12}` to deduce
`UniversalCosetBaseK3` (`Φ_{0,3}(y^8) = y^{12}` on every model of `ℂP^∞`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Impl.Cohomology.Main

private lemma cohomologyCast_rfl {X : Type} [TopologicalSpace X] {n : ℕ}
    (x : SingCohomology X n) : cohomologyCast rfl x = x := rfl

private lemma cohomologyCast_self {X : Type} [TopologicalSpace X] {a : ℕ}
    (h : a = a) (x : SingCohomology X a) : cohomologyCast h x = x := by
  rw [show h = rfl from Subsingleton.elim h (rfl : a = a)]
  rfl

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (x : SingCohomology X a) :
    cohomologyCast h₂ (cohomologyCast h₁ x) = cohomologyCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

private lemma cohomologyCast_congr {X : Type} [TopologicalSpace X] {a b : ℕ}
    (h₁ h₂ : a = b) (x : SingCohomology X a) :
    cohomologyCast h₁ x = cohomologyCast h₂ x := by
  rw [Subsingleton.elim h₁ h₂]

private lemma cupProduct_cohomologyCast_left {X : Type} [TopologicalSpace X]
    {p p' q : ℕ} (h : p = p') (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p' q (cohomologyCast h x) y =
      cohomologyCast (congrArg (· + q) h) (cupProduct p q x y) := by
  subst h; rfl

private lemma cupProduct_cohomologyCast_right {X : Type} [TopologicalSpace X]
    {p q q' : ℕ} (h : q = q') (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p q' x (cohomologyCast h y) =
      cohomologyCast (congrArg (p + ·) h) (cupProduct p q x y) := by
  subst h; rfl

private lemma cupPowEven_zero {X : Type} [TopologicalSpace X] (y : SingCohomology X 2) :
    cupPowEven y 0 = cohomologyOne X := by
  unfold cupPowEven
  exact cohomologyCast_self _ _

private lemma cupPowEven_cast {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) {a b : ℕ} (h : a = b) :
    cohomologyCast (congrArg (2 * ·) h) (cupPowEven y a) = cupPowEven y b := by
  subst h; rfl

private lemma cupPowEven_succ_eq {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) (a : ℕ) :
    cupPowEven y (a + 1) =
      cohomologyCast (by omega : 2 + 2 * a = 2 * (a + 1))
        (cupProduct 2 (2 * a) y (cupPowEven y a)) := rfl

private lemma cupProduct_two_cupPowEven {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) (a : ℕ) :
    cupProduct 2 (2 * a) y (cupPowEven y a) =
      cohomologyCast (by omega : 2 * (a + 1) = 2 + 2 * a) (cupPowEven y (a + 1)) := by
  change cupProduct 2 (2 * a) y (cupPowEven y a) =
    cohomologyCast (by omega : 2 * (a + 1) = 2 + 2 * a)
      (cohomologyCast (by omega : 2 + 2 * a = 2 * (a + 1))
        (cupProduct 2 (2 * a) y (cupPowEven y a)))
  rw [cohomologyCast_trans, cohomologyCast_rfl]

private lemma cupPowEven_add {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) :
    ∀ a b : ℕ,
      cupProduct (2 * a) (2 * b) (cupPowEven y a) (cupPowEven y b) =
        cohomologyCast (by omega : 2 * (a + b) = 2 * a + 2 * b)
          (cupPowEven y (a + b)) := by
  intro a
  induction a with
  | zero =>
      intro b
      rw [cupPowEven_zero y, (cupProduct_one X (2 * b) (cupPowEven y b)).1,
        ← cupPowEven_cast y (Nat.zero_add b)]
      rw [cohomologyCast_trans]
  | succ a ih =>
      intro b
      have hpow : 2 + 2 * a = 2 * (a + 1) := by omega
      rw [cupPowEven_succ_eq y a]
      rw [cupProduct_cohomologyCast_left (h := hpow)]
      rw [cupProduct_assoc X 2 (2 * a) (2 * b) y (cupPowEven y a) (cupPowEven y b)]
      rw [cohomologyCast_trans]
      rw [ih b]
      rw [cupProduct_cohomologyCast_right]
      rw [cupProduct_two_cupPowEven y (a + b)]
      rw [cohomologyCast_trans, cohomologyCast_trans]
      rw [← cupPowEven_cast y (by omega : (a + b) + 1 = (a + 1) + b)]
      rw [cohomologyCast_trans]

private lemma cast_cupPowEven_congr {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) {a b m : ℕ} (hab : a = b)
    (h₁ : 2 * a = m) (h₂ : 2 * b = m) :
    cohomologyCast h₁ (cupPowEven y a) = cohomologyCast h₂ (cupPowEven y b) := by
  subst hab
  exact cohomologyCast_congr h₁ h₂ (cupPowEven y a)

theorem universalCosetBaseK3 : UniversalCosetBaseK3 := by
  intro S α σ hS hα hσ ι d₃ u₃ CP hCP
  obtain ⟨d₂, ⟨u₂⟩⟩ :=
    PsiExist.Basic.universalCosetPsiExists S α σ hS hα hσ ι
  have hstep :=
    Step23.Basic.universalCosetStep23 S α σ hS hα hσ ι d₂ d₃ u₂ u₃ CP hCP
  have hpsi :=
    PsiEval.Basic.universalCosetPsiEval S α σ hS hα hσ ι d₂ u₂ CP hCP
  refine hstep.trans ?_
  rw [hpsi]
  rw [cupProduct_cohomologyCast_left, cupProduct_cohomologyCast_right]
  rw [cupPowEven_add CP.y (2 ^ 2 + 2 ^ 1) (2 ^ 2 + 2 ^ 1)]
  rw [cohomologyCast_trans, cohomologyCast_trans, cohomologyCast_trans]
  exact cast_cupPowEven_congr CP.y (by norm_num) _ _

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Basic
