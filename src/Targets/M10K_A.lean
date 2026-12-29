import HopfInvariantOne.Impl.SteenrodSquares.Adem.Reduction
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.Basic

open HopfInvariantOne.Impl.SteenrodSquares.Adem

theorem verify_m10k_a :
    ∀ {X : Type} [TopologicalSpace X] (n : ℕ), 1 ≤ n →
      Function.Bijective (suspCohomMap (X := X) n) :=
  HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.suspCohomMap_bijective
