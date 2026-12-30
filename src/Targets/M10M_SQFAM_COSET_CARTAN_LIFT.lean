import HopfInvariantOne.Specs.SecOpsCosetCartanSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Basic

theorem verify_m10m_sqfam_coset_cartan_lift :
    HopfInvariantOne.Specs.SecOpsCosetCartanSplit.TwoStageLiftExists :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Basic.twoStageLiftExists
