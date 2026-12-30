import HopfInvariantOne.Specs.SecOpsCalcV3FamAux
import HopfInvariantOne.Specs.SecOpsCalcV3FamTransferAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamStepCur.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamTransferAux

theorem verify_m10m_sys_val_famstep_cur
    (h : ∀ (S : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquareOperations)
      (α : HopfInvariantOne.Specs.SecondaryOpsV2.SteenrodAction S)
      (σ : HopfInvariantOne.Specs.SecondaryOpsV2.SuspensionStructure S),
      HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquaresAxioms S →
      HopfInvariantOne.Specs.SecondaryOpsV2.SteenrodActionProps S α →
      HopfInvariantOne.Specs.SecondaryOpsV3.SuspensionPropsV3 S σ →
      ∀ (k : ℕ) (hk : 3 ≤ k)
        (d : HopfInvariantOne.Specs.SecOpsCalcV3FamAux.StdCycle S α k),
        ∃ op : HopfInvariantOne.Specs.SecondaryOpsV2.SecondaryOp S α σ
            d.z d.N d.hN d.J,
          HopfInvariantOne.Specs.SecOpsCalcV3FamAux.OpEvalStd S α σ k hk
            d.z d.N d.hN d.J op) :
    ∀ (S : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquareOperations)
      (α : HopfInvariantOne.Specs.SecondaryOpsV2.SteenrodAction S)
      (σ : HopfInvariantOne.Specs.SecondaryOpsV2.SuspensionStructure S),
      HopfInvariantOne.Specs.SecOpsCalcV3FamTransferAux.StdCycleDiffDecompStatement S α →
      HopfInvariantOne.Specs.SecOpsCalcV3FamAux.TransferStatement S α σ :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamStepCur.transferOfExist h
