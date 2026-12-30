import HopfInvariantOne.Specs.SecOpsCalcV3FamAux
import HopfInvariantOne.Specs.SecOpsCalcV3FamTransferAux

/-!
# Adams Theorem 4.5.1 / §4.2 p.89: curried transfer step (`M10M_SYS_VAL_FAMSTEP_CUR`)

We prove `transferOfExist`: if every standard cycle `d : StdCycle S α k` (internal degree
`N = 2^k + 1`, cutoff `J = k`, top coefficient `z k = Sq^1`) admits a particular stable
secondary operation `op : SecondaryOp S α σ d.z d.N d.hN d.J` satisfying the Adams (1960)
Theorem 4.5.1 `ℂP^∞` evaluations `OpEvalStd S α σ k hk d.z d.N d.hN d.J op`, then the
transfer statement `TransferStatement S α σ` holds: for every `d₁ : StdOpData S α σ k hk`
and every standard cycle `d₂ : StdCycle S α k` there exists
`op₂ : SecondaryOp S α σ d₂.z d₂.N d₂.hN d₂.J` with `OpEvalStd` for `d₂`.

The proof is the currying (quantifier-reordering) step: the existence hypothesis is applied
directly to `d₂`. Neither the algebraic difference decomposition
`StdCycleDiffDecompStatement S α` nor the datum `d₁ : StdOpData S α σ k hk` is needed.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamStepCur

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamTransferAux

/-- Adams (1960), Theorem 4.5.1 and §4.2 p. 89 (curried transfer step): if every standard
cycle carries a particular stable secondary operation with the Theorem 4.5.1 `ℂP^∞`
evaluations, then the Theorem 4.5.1 evaluations transfer from any given standard-cycle
datum `d₁ : StdOpData S α σ k hk` to an arbitrary standard cycle `d₂ : StdCycle S α k`. -/
theorem transferOfExist
    (h : ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S)
      (σ : SuspensionStructure S),
      SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
      ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k),
        ∃ op : SecondaryOp S α σ d.z d.N d.hN d.J,
          OpEvalStd S α σ k hk d.z d.N d.hN d.J op) :
    ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S)
      (σ : SuspensionStructure S),
      StdCycleDiffDecompStatement S α → TransferStatement S α σ :=
  fun S α σ _hdecomp _hS _hα _hσ k hk _d₁ d₂ =>
    h S α σ _hS _hα _hσ k hk d₂

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamStepCur
