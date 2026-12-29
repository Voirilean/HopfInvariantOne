import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitnessAux
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.BoundaryDecomp

open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux

theorem verify_m4c1a2a :
    ∀ (p q K : ℕ) (hK : K ≤ p + q) (hpos : 0 < p + q + K)
      (a b : Finset (Fin (p + q + K + 1)) → ZMod 2),
      IsCocycleData p (p + q + K + 1) a →
      IsCocycleData q (p + q + K + 1) b →
      ((zWords (p + q - K)).map
          (fun s => boundaryAction s p q (p + q + K + 1) a b)).sum
        = trFSum p q K a b + concatSum p q K a b :=
  HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.boundary_decomp
