import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit

private lemma cohomologyCast_rfl {X : Type} [TopologicalSpace X] {n : ℕ}
    (x : SingCohomology X n) : cohomologyCast rfl x = x := rfl

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1
  subst h2
  rfl

/-- Proof-carrying reduction of `M10M_SQFAM_COSET_BASE_K3_PSI_EVAL` (`Φ_{0,2}(y^4) = y^6` on
`ℂP^∞`) to the three flat child obligations:
1. `UniversalPsiOpExists` (`Ψ` for `Sq^4 Sq^1 + Sq^2 Sq^3 + Sq^1 Sq^4 = 0`),
2. `UniversalPsiThm441` (`Ψ(y) = y^3` on `ℂP^∞`),
3. `UniversalPsiLemma431CP` (`Φ_{0,2}(y^4) = Sq^6(Ψ(y))` on `ℂP^∞`). -/
theorem universalCosetPsiEval : UniversalCosetPsiEval := by
  intro S α σ hS hα hσ ι d₂ u₂ CP hCP
  obtain ⟨ψ⟩ :=
    PsiOpExist.Basic.universalPsiOpExists S σ hS hσ ι
  have h441 :=
    Thm441.Basic.universalPsiThm441 S σ hS hσ ι ψ CP hCP
  have h431 :=
    Lemma431.Basic.universalPsiLemma431CP S α σ hS hα hσ ι d₂ u₂ ψ CP hCP
  have hsq : S.sq (2 * 3) (2 * 3) (cupPowEven CP.y 3) =
      cohomologyCast (by omega : 2 * (3 + 3) = 2 * 3 + 2 * 3)
        (((Nat.choose 3 3 : ℕ) : ZMod 2) • cupPowEven CP.y (3 + 3)) :=
    hCP.sq_even 3 3
  rw [Nat.choose_self, Nat.cast_one, one_smul] at hsq
  rw [h431, h441, cohomologyCast_rfl, hsq, cohomologyCast_trans]
  rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Basic
