import HopfInvariantOne.Specs.SecOpsCalcV3FamAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamCycle.Basic

theorem verify_m10m_sys_val_famcyc :
    ∀ (S : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquareOperations),
      HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquaresAxioms S →
      ∀ (α : HopfInvariantOne.Specs.SecondaryOpsV2.SteenrodAction S),
        HopfInvariantOne.Specs.SecondaryOpsV2.SteenrodActionProps S α →
        ∀ (k : ℕ), 3 ≤ k →
          Nonempty (HopfInvariantOne.Specs.SecOpsCalcV3FamAux.StdCycle S α k) :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamCycle.stdCycleExists
