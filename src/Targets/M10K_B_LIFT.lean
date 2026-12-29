import HopfInvariantOne.Specs.SuspensionV2StabAux
import HopfInvariantOne.Impl.SteenrodSquares.Adem.Reduction
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab.CrossLift
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SuspensionV2StabAux
open HopfInvariantOne.Impl.SteenrodSquares.Adem
theorem verify_m10k_b_lift :
    ∃ e : SingCohomology PinchedCircle 1,
      ∀ {X : Type} [TopologicalSpace X], Nonempty X →
        ∀ (n : ℕ), 1 ≤ n → ∀ (x : SingCohomology X n),
          ∃ y : SingCohomology (PinchedSusp X) (n + 1),
            cohomologyMap (pinchedFromSusp X) (n + 1) y = suspCohomMap (X := X) n x ∧
            cohomologyMap (pinchedFromProd X) (n + 1) y =
              cupProduct n 1 (cohomologyMap ContinuousMap.fst n x)
                (cohomologyMap ContinuousMap.snd 1 e) :=
  HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab.susp_cross_lift
