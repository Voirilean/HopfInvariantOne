import HopfInvariantOne.Specs.SecOpsCalcV3FamAux

namespace HopfInvariantOne.Specs.SecOpsCalcV3FamTransferAux

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.Chapter4V2SecOpsAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux

/-- Algebraic decomposition of the difference of two standard cycles into the lower
standard cycles of a single syzygy datum (Adams 1960, §4.2, Lemma 2.2.1). -/
def CycleDiffDecomp (S : SteenrodSquareOperations) (α : SteenrodAction S) (k : ℕ) : Prop :=
  ∃ D : SyzygyData S α k, StandardCycles D ∧
    ∀ (z₁ z₂ : StdCycle S α k),
      ∃ coeff : {p : PairIdx k // p.1.2.val < k} → SteenrodAlgebra,
        (∀ p, coeff p ∈ steenrodDegreePiece ((2 ^ k + 1) - pairDeg p.1)) ∧
        (∀ r : ℕ, z₂.z r = z₁.z r +
          ∑ p : {p : PairIdx k // p.1.2.val < k}, coeff p * D.Z p.1 r)

/-- All standard-cycle differences of level `k ≥ 3` admit such a decomposition. -/
def StdCycleDiffDecompStatement (S : SteenrodSquareOperations) (α : SteenrodAction S) : Prop :=
  ∀ (k : ℕ), 3 ≤ k → CycleDiffDecomp S α k

end HopfInvariantOne.Specs.SecOpsCalcV3FamTransferAux
