import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Assemble
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Compact.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SkelExc.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel.Basic

/-!
# Entry Point for `M10M_SQFAM_SQ_UNIQUE_EM_SIMP_COHO`

Assembles `GeomRealCohomIsoStatement` from the four independent sub-obligations:
- `Norm.Basic.normSimpCohomIso`
- `Compact.Basic.skelCompactSupport`
- `SkelExc.Basic.skelRelProdIso`
- `SimplexRel.Basic.stdSimplexRelCohom`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic

theorem geomRealCohomIso :
    HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit.GeomRealCohomIsoStatement :=
  Assemble.geomRealCohomIso_of_split
    Norm.Basic.normSimpCohomIso
    Compact.Basic.skelCompactSupport
    SkelExc.Basic.skelRelProdIso
    SimplexRel.Basic.stdSimplexRelCohom

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
