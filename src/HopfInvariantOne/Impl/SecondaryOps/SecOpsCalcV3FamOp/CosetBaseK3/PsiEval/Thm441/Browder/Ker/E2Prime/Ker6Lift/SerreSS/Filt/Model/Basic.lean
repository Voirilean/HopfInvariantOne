import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltModelSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Hofib.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.EMAlgebra

/-!
# Reduction Proof for `M10M_BROWDER_KER_E2PRIME_KER6_FILT_MODEL`

Combines the homotopy-fiber comparison (`PsiLoopE2PrimeHofibComp`) with the simplicial
path-pullback comparison (`EMPathPullbackHofibComp`) along the explicit simplicial Bockstein
map `emBocksteinSimp23 : emSimpSet 2 → emSimpSet 3` to prove `PsiLoopE2PrimeSimpModel`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6SerreSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltModelSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.EMAlgebra

theorem psiLoopE2PrimeSimpModel : PsiLoopE2PrimeSimpModel := by
  intro S σ hS hσ ι ψ
  obtain ⟨eB, eF₁, eE₁, heB_cup, heF₁_cup, heE₁_proj, heF₁_incl, heF₁_ne0, heF₁_sq1,
    heB_sq1, heB_sq21⟩ :=
    Hofib.Basic.psiLoopE2PrimeHofibComp S σ hS hσ ι ψ
  obtain ⟨eF₂, eE₂, heF₂_cup, heE₂_proj, heF₂_incl, heF₂_sq1⟩ :=
    SimpPB.Basic.emPathPullbackHofibComp emBocksteinSimp23 emBocksteinSimp23_zero
  let eF := fun n => (eF₁ n).trans (eF₂ n)
  let eE := fun n => (eE₁ n).trans (eE₂ n)
  have heF_class2 : eF 2 (psiLoopF2PrimeClass2 S σ ι ψ) = ι.ι 2 := by
    have hne : eF 2 (psiLoopF2PrimeClass2 S σ ι ψ) ≠ 0 := by
      intro h0
      exact heF₁_ne0 ((eF₂ 2).map_eq_zero_iff.mp h0)
    rcases emSpace_cohomology_eq_zero_or_fund ι 2 (by omega)
      (eF 2 (psiLoopF2PrimeClass2 S σ ι ψ)) with h0 | hfund
    · exact absurd h0 hne
    · exact hfund
  refine ⟨emBocksteinSimp23, emBocksteinSimp23_zero, eB, eF, eE,
    heB_cup, ?_, ?_, ?_, heF_class2, ?_, heB_sq1, heB_sq21⟩
  · intro n₁ n₂ f₁ f₂
    change eF₂ (n₁ + n₂) (eF₁ (n₁ + n₂) (cupProduct n₁ n₂ f₁ f₂)) =
      cupProduct n₁ n₂ (eF₂ n₁ (eF₁ n₁ f₁)) (eF₂ n₂ (eF₁ n₂ f₂))
    rw [heF₁_cup, heF₂_cup]
  · intro n b
    change eE₂ n (eE₁ n (cohomologyMap (psiLoopE2PrimeProj S σ ι ψ) n b)) =
      cohomologyMap (geomRealMap (emPathPullbackProj emBocksteinSimp23)) n (eB n b)
    rw [heE₁_proj, heE₂_proj]
  · intro n c
    change eF₂ n (eF₁ n (cohomologyMap (psiLoopE2PrimeIncl S σ ι ψ) n c)) =
      cohomologyMap (geomRealMap (emPathPullbackFiberIncl emBocksteinSimp23 emBocksteinSimp23_zero)) n
        (eE₂ n (eE₁ n c))
    rw [heF₁_incl, heF₂_incl]
  · change eF₂ 3 (eF₁ 3 (S.sq 1 2 (psiLoopF2PrimeClass2 S σ ι ψ))) = S.sq 1 2 (ι.ι 2)
    rw [heF₁_sq1, heF₂_sq1 S hS, ← heF_class2]
    rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Basic
