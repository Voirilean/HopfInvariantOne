import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.FundClass
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep

/-!
# Entry Point for `M10M_SQFAM_SQ_UNIQUE_EM_COHO_REP`

Combines `FundClass.emFundSimpClass_spec` and `NormRep.rep_by_simpMap` to prove
`EMSimpCohoAndNormStatement`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic

open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

theorem emSimpCohoAndNorm : EMSimpCohoAndNormStatement :=
  ⟨FundClass.emFundSimpClass_spec, fun n hn _ _ x => NormRep.rep_by_simpMap n hn x⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
