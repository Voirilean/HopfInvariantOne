import HopfInvariantOne.Specs.SecOpsCalcV3Std

namespace HopfInvariantOne.Specs.SecOpsCalcV3FamAux

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.Chapter4V2SecOpsAux
open HopfInvariantOne.Specs.SecOpsCalcV3Aux
open HopfInvariantOne.Specs.SecOpsCalcV3Std

/-- Adams 1960, Theorem 4.5.1: CP evaluation conditions for a single particular operation
associated with a standard cycle of internal degree `2^k + 1` cut off at `J = k`. -/
def OpEvalStd (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (k : ℕ) (_hk : 3 ≤ k)
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) (J : ℕ)
    (op : SecondaryOp S α σ z N hN J) : Prop :=
  (∀ (hNk : N = 2 ^ k + 1) (hJk : J = k) (CP : ComplexProjectiveSpaceData),
      ComplexProjectiveSpaceAxioms S CP →
      op.val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
        cohomologyCast (by
          have h1 : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← Nat.pow_succ]; congr 1; omega
          rw [hNk]
          have h2 : 2 ^ k + 1 - 1 = 2 ^ k := by omega
          rw [h2]
          omega) (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1))))
  ∧ (∀ (hNk : N = 2 ^ k + 1) (hJk : J = k) (k' : ℕ) (_hk0 : k ≠ 1) (hk' : 3 ≤ k')
      (_hkk' : k < k') (CP : ComplexProjectiveSpaceData),
      ComplexProjectiveSpaceAxioms S CP →
      op.val (2 * 2 ^ k') (cupPowEven CP.y (2 ^ k')) = 0)

/-- A standard cycle of internal degree `2^k + 1` cut off at `J = k` with top coefficient
`Sq^1` (Adams 1960, §4.2). -/
structure StdCycle (S : SteenrodSquareOperations) (α : SteenrodAction S) (k : ℕ) where
  z : ℕ →₀ SteenrodAlgebra
  N : ℕ
  hN : FreeHomogDeg z N
  J : ℕ
  hcut : ∀ r : ℕ, J < r → z r = 0
  hz : IsMinimalCycle z
  hrel : RelHolds S α z N hN
  hNk : N = 2 ^ k + 1
  hJk : J = k
  hstd : z k = SteenrodAlgebra.sq 1

/-- A standard cycle together with a particular secondary operation satisfying the
Theorem 4.5.1 CP evaluations. -/
structure StdOpData (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (k : ℕ) (hk : 3 ≤ k) : Type 1 where
  d : StdCycle S α k
  op : SecondaryOp S α σ d.z d.N d.hN d.J
  hop : OpEvalStd S α σ k hk d.z d.N d.hN d.J op

/-- Existence of at least one standard cycle with a particular operation realising the
Adams Theorem 4.5.1 CP evaluations. -/
def BaseEvalStatement (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) : Prop :=
  ∀ (_hS : SteenrodSquaresAxioms S) (_hα : SteenrodActionProps S α)
    (_hσ : SuspensionPropsV3 S σ) (k : ℕ) (hk : 3 ≤ k),
    Nonempty (StdOpData S α σ k hk)

/-- Independence of the choice of standard cycle: from one standard cycle carrying a
particular operation with the Theorem 4.5.1 CP evaluations, every standard cycle of the
same degree and cutoff carries such an operation. -/
def TransferStatement (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) : Prop :=
  ∀ (_hS : SteenrodSquaresAxioms S) (_hα : SteenrodActionProps S α)
    (_hσ : SuspensionPropsV3 S σ) (k : ℕ) (hk : 3 ≤ k)
    (_d₁ : StdOpData S α σ k hk) (d₂ : StdCycle S α k),
    ∃ op₂ : SecondaryOp S α σ d₂.z d₂.N d₂.hN d₂.J,
      OpEvalStd S α σ k hk d₂.z d₂.N d₂.hN d₂.J op₂

end HopfInvariantOne.Specs.SecOpsCalcV3FamAux
