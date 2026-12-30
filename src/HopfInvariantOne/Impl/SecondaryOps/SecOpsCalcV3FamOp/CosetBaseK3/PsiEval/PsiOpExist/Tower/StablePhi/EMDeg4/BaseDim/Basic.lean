import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiEMDeg4Split
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.BaseDim.Basic

/-!
# Forwarding `EMSpaceDeg4BaseDimBound`

Re-exports `emSpaceDeg4BaseDimBound` from the completed dependency
`M10M_SQFAM_COSET_BASE_K3_PSI_OP_STABLE_PHI_EMDEG4_BASE_DIM`
(`HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.BaseDim.Basic`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StablePhi.EMDeg4.BaseDim.Basic

open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiEMDeg4Split

/-- Re-export of the Serre (1953) base-degree bound `dim_{ℤ₂} H^8(K(ℤ₂, 4); ℤ₂) ≤ 2`. -/
theorem emSpaceDeg4BaseDimBound : EMSpaceDeg4BaseDimBound :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.BaseDim.Basic.emSpaceDeg4BaseDimBound

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StablePhi.EMDeg4.BaseDim.Basic
