import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SteenrodSquares
import HopfInvariantOne.Specs.SecondaryOpsV2
import HopfInvariantOne.Specs.SecondaryOpsV3
import HopfInvariantOne.Specs.SecOpsCalcV3FamAux
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOpExistPowK3.Pack

theorem verify_m10m_sys_val_famop_exist_pow_k3_pack :
    ∀ (S : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquareOperations)
      (α : HopfInvariantOne.Specs.SecondaryOpsV2.SteenrodAction S)
      (σ : HopfInvariantOne.Specs.SecondaryOpsV2.SuspensionStructure S),
      HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquaresAxioms S →
      HopfInvariantOne.Specs.SecondaryOpsV2.SteenrodActionProps S α →
      HopfInvariantOne.Specs.SecondaryOpsV3.SuspensionPropsV3 S σ →
      ∀ (k : ℕ) (hk : 3 ≤ k) (d : HopfInvariantOne.Specs.SecOpsCalcV3FamAux.StdCycle S α k)
        (op : HopfInvariantOne.Specs.SecondaryOpsV2.SecondaryOp S α σ d.z d.N d.hN d.J),
        HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux.PowFormula S α σ k hk d op →
          HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux.BaseValue S α σ k hk d op ∧
            HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux.CartanPow S α σ k hk d op :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOpExistPowK3.Pack.k3PowToBaseCartan
