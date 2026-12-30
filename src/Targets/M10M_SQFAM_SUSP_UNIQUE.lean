import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqSuspSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.Basic

theorem verify_m10m_sqfam_susp_unique :
    HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqSuspSplit.SuspensionUnique :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.Basic.suspensionUnique
