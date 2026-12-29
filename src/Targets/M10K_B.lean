import HopfInvariantOne.Specs.SecondaryOpsV2
import HopfInvariantOne.Impl.SteenrodSquares.Adem.Reduction
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.SteenrodSquares.Adem

theorem verify_m10k_b :
    ∀ (S : SteenrodSquareOperations), SteenrodSquaresAxioms S →
      ∀ {X : Type} [TopologicalSpace X] (k n : ℕ) (hn : 1 ≤ n)
        (x : SingCohomology X n),
        cohomologyCast (by omega : n + k + 1 = n + 1 + k)
            (suspCohomMap (X := X) (n + k) (S.sq k n x))
          = S.sq k (n + 1) (suspCohomMap (X := X) n x) :=
  HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab.suspCohomMap_sq
