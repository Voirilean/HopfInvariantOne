import HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Basic

/-!
# Adams Theorem 3.9.4 Künneth fiber-kernel elimination on `E₁ × E₂`

Re-exports `CartanProdKunnethKill` from the completed `U1Sq.Cartan.Kunneth` module.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanUniv.KunnethKill.Basic

theorem cartanProdKunnethKill :
    HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanSplit.CartanProdKunnethKill :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Basic.cartanProdKunnethKill

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanUniv.KunnethKill.Basic
