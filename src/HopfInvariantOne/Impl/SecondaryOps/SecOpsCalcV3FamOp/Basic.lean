import HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.Existence
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CartanInduction
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.PowEval

/-!
# Adams §§3.3–3.6, 4.3–4.5: particular stable secondary operation `Φ_{0,k}` on a
standard cycle with the Theorem 4.5.1 evaluations on `ℂP^∞` (`M10M_SYS_VAL_FAMOP`)

This is the reduction file of card `M10M_SYS_VAL_FAMOP`.  It assembles the three flat
children:

* `M10M_SYS_VAL_FAMOP_EXIST` (`ExistenceStatement`): existence of a particular operation
  `op : SecondaryOp S α σ d.z d.N d.hN d.J` satisfying the Adams Theorem 4.5.1 base value
  `op(y^{2^k}) = y^{2^k + 2^{k-1}}` and the Cartan-power formula
  `op(y^{2^k(t+1)}) = op(y^{2^k t}) · y^{2^k} + y^{2^k t} · op(y^{2^k})` on `ℂP^∞`;
* `M10M_SYS_VAL_FAMOP_CARTAN` (`CartanInductionStatement`): the base value and the
  Cartan-power formula imply the full Theorem 4.5.1 power formula
  `op(y^{2^k t}) = t · y^{2^k t + 2^{k-1}}` for all `t ≥ 1` on `ℂP^∞`;
* `M10M_SYS_VAL_FAMOP_EVAL` (`PowEvalStatement`): the full power formula implies
  `OpEvalStd` (the value clause at `t = 1` and the vanishing clause at
  `t = 2^{k' - k}`, which is even for `k' > k`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux

/-- **Adams 1960, §§3.3–3.6 and 4.3–4.5 (`M10M_SYS_VAL_FAMOP`)**: for every family `S` of
mod 2 Steenrod squares satisfying `SteenrodSquaresAxioms S`, every compatible graded left
action `α` (`SteenrodActionProps S α`), every natural suspension structure `σ`
(`SuspensionPropsV3 S σ`), every `k ≥ 3` and every standard cycle datum
`d : StdCycle S α k`, there exists a particular stable secondary operation
`op : SecondaryOp S α σ d.z d.N d.hN d.J` satisfying the Adams Theorem 4.5.1 evaluations
`OpEvalStd`: `op(y^{2^k}) = y^{2^k + 2^{k-1}}` and `op(y^{2^{k'}}) = 0` for all `k' ≥ 3`
with `k' > k`, on every model of `ℂP^∞`. -/
theorem opEvalStd :
    ∀ (S : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquareOperations)
      (α : HopfInvariantOne.Specs.SecondaryOpsV2.SteenrodAction S)
      (σ : HopfInvariantOne.Specs.SecondaryOpsV2.SuspensionStructure S),
      HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquaresAxioms S →
      HopfInvariantOne.Specs.SecondaryOpsV2.SteenrodActionProps S α →
      HopfInvariantOne.Specs.SecondaryOpsV3.SuspensionPropsV3 S σ →
      ∀ (k : ℕ) (hk : 3 ≤ k),
      ∀ (d : HopfInvariantOne.Specs.SecOpsCalcV3FamAux.StdCycle S α k),
        ∃ op : HopfInvariantOne.Specs.SecondaryOpsV2.SecondaryOp S α σ
            d.z d.N d.hN d.J,
          HopfInvariantOne.Specs.SecOpsCalcV3FamAux.OpEvalStd S α σ k hk
            d.z d.N d.hN d.J op := by
  intro S α σ hS hα hσ k hk d
  obtain ⟨op, hbase, hcartan⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.Existence.existence
      S α σ hS hα hσ k hk d
  have hpow : PowFormula S α σ k hk d op :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CartanInduction.cartanInduction
      S α σ hS hα hσ k hk d op hbase hcartan
  exact ⟨op,
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.PowEval.powEval
      S α σ hS hα hσ k hk d op hpow⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp
