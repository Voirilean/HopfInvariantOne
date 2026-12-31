import HopfInvariantOne.Specs.SecOpsCalcV3FamAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamCycle.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.Basic

/-!
# Reduction of `M10M_SYS_VAL_FAMBASE` to the flat children
`M10M_SYS_VAL_FAMCYC` and `M10M_SYS_VAL_FAMOP`

The parent statement `SecOpsCalcV3FamAux.BaseEvalStatement S α σ` asks, for every
`k ≥ 3`, for a standard cycle `d : StdCycle S α k` together with a particular stable
secondary operation `op : SecondaryOp S α σ d.z d.N d.hN d.J` satisfying `OpEvalStd`
(Adams 1960, Theorem 4.5.1 on every model of `ℂP^∞`).

It splits into two independent paper lemmas:

* `Impl.SecondaryOps.SecOpsCalcV3FamCycle.stdCycleExists`
  (card `M10M_SYS_VAL_FAMCYC`, Adams §4.2): the standard cycle `z_{0,k}` of internal
  degree `2^k + 1`, cutoff `J = k`, top coefficient `z k = Sq^1` exists
  (`Nonempty (StdCycle S α k)`);
* `Impl.SecondaryOps.SecOpsCalcV3FamOp.opEvalStd`
  (card `M10M_SYS_VAL_FAMOP`, Adams §3.6 Theorem 3.6.1 and §4.5 Theorem 4.5.1):
  every such standard cycle carries a particular operation with the Theorem 4.5.1
  evaluations on every model of `ℂP^∞`.

Their conjunction gives `StdOpData` and hence `BaseEvalStatement`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamBase

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux

/-- `BaseEvalStatement S α σ` assembled from the two flat children `stdCycleExists`
and `opEvalStd`. -/
theorem baseEval :
    ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S)
      (σ : SuspensionStructure S),
      BaseEvalStatement S α σ := by
  intro S α σ hS hα hσ k hk
  obtain ⟨d⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamCycle.stdCycleExists S hS α hα k hk
  obtain ⟨op, hop⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.opEvalStd S α σ hS hα hσ k hk d
  exact ⟨⟨d, op, hop⟩⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamBase
