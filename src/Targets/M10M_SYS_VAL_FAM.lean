import HopfInvariantOne.Specs.SecOpsCalcV3Std
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3Fam.Basic

theorem verify_m10m_sys_val_fam :
    ∀ (S : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquareOperations),
      HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquaresAxioms S →
      ∀ (α : HopfInvariantOne.Specs.SecondaryOpsV2.SteenrodAction S),
        HopfInvariantOne.Specs.SecondaryOpsV2.SteenrodActionProps S α →
        ∀ (σ : HopfInvariantOne.Specs.SecondaryOpsV2.SuspensionStructure S),
          HopfInvariantOne.Specs.SecondaryOpsV3.SuspensionPropsV3 S σ →
          ∃ f : HopfInvariantOne.Specs.SecOpsCalcV3Aux.PhiFamily S α σ,
            HopfInvariantOne.Specs.SecOpsCalcV3Std.FamilyEvalStd S α σ
              (HopfInvariantOne.Specs.SecOpsCalcV3Aux.assembleSystem S α σ f) :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3Fam.famStatement
