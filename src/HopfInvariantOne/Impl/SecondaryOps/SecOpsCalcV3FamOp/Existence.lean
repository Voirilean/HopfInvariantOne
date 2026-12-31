import HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSquaring
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ExistenceSqFam.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ExistenceSqInd.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.Existence

theorem existence :
    HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux.ExistenceStatement :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ExistenceSqInd.Basic.squaringInduction
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ExistenceSqFam.Basic.squaringFamily

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.Existence
