import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqFamSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ActUnique.Basic

theorem verify_m10m_sqfam_act_unique :
    HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqFamSplit.SteenrodActionUnique :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ActUnique.Basic.steenrodActionUnique
