import HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSquaring
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ExistenceSqInd.Basic

theorem verify_m10m_sys_val_famop_exist_sqind
    (h : HopfInvariantOne.Specs.SecOpsCalcV3FamOpSquaring.AdamsSquaringFamilyStatement) :
    HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux.ExistenceStatement :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ExistenceSqInd.Basic.squaringInduction h
