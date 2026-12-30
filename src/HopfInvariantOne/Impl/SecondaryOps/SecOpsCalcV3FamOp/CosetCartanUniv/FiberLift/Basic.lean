import HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.Basic

/-!
# Re-export of `CartanProdFiberLift` (`M10M_SQFAM_COSET_CARTAN_UNIV_FIBER_LIFT`)

Directly re-exports `cartanProdFiberLift` proved in `M10M_SQFAM_COSET_SQUARING_CONG_U1SQ_CARTAN_LIFT`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanUniv.FiberLift.Basic

theorem cartanProdFiberLift :
    HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanSplit.CartanProdFiberLift :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.Basic.cartanProdFiberLift

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanUniv.FiberLift.Basic
