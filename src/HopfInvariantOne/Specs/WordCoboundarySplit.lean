import HopfInvariantOne.Specs.CartanWordChains
import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitness

namespace HopfInvariantOne.Specs.WordCoboundarySplit

open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open scoped BigOperators

/-- Zero-dimensional boundary case of the word-action coboundary identity. -/
def WordCoboundaryZeroStatement : Prop :=
  ∀ (s : List (Fin 4)) (p q : ℕ)
    (a b : Finset (Fin 1) → ZMod 2),
    IsCocycleData p 1 a → IsCocycleData q 1 b →
      (∑ v : Fin 1, wordAction s p q 0 (restrictData v a) (restrictData v b)) =
        boundaryAction s p q 1 a b

/-- Positive-dimensional case of the word-action coboundary identity. -/
def WordCoboundaryPositiveStatement : Prop :=
  ∀ (s : List (Fin 4)) (p q N : ℕ), 0 < N →
    ∀ (a b : Finset (Fin (N + 1)) → ZMod 2),
    IsCocycleData p (N + 1) a → IsCocycleData q (N + 1) b →
      (∑ v : Fin (N + 1),
        wordAction s p q N (restrictData v a) (restrictData v b)) =
        boundaryAction s p q (N + 1) a b

end HopfInvariantOne.Specs.WordCoboundarySplit
