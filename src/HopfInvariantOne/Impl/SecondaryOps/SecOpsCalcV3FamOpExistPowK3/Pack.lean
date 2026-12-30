import HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ExistenceCartan.Basic

/-!
# Adams §4.5 (Theorem 4.5.1): Packaging `PowFormula` into `BaseValue ∧ CartanPow`

Re-exports the mainline theorem
`HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ExistenceCartan.Basic.powFormulaImply`
as an independent contract `k3PowToBaseCartan` for card `M10M_SYS_VAL_FAMOP_EXIST_POW_K3_PACK`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOpExistPowK3.Pack

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux

/-- Adams 1960, §4.5 (Theorem 4.5.1): the full power formula `PowFormula` on `ℂP^∞` implies
the base value `BaseValue` (the `t = 1` instance) and the Cartan-power formula `CartanPow`
(Theorem 3.9.4). -/
theorem k3PowToBaseCartan :
    ∀ (S : SteenrodSquareOperations)
      (α : SteenrodAction S)
      (σ : SuspensionStructure S),
      SteenrodSquaresAxioms S →
      SteenrodActionProps S α →
      SuspensionPropsV3 S σ →
      ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
        (op : SecondaryOp S α σ d.z d.N d.hN d.J),
        PowFormula S α σ k hk d op →
          BaseValue S α σ k hk d op ∧ CartanPow S α σ k hk d op :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ExistenceCartan.Basic.powFormulaImply

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOpExistPowK3.Pack
