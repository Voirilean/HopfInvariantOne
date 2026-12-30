import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableMapsSplit

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit

/-- H-space addition on Eilenberg-MacLane spaces `K(ℤ/2, q)` (`q ≥ 1`) inducing addition on the
fundamental class. -/
def EMSpaceAddExists : Prop :=
  ∀ (ι : EMFundClasses) (q : ℕ), 1 ≤ q →
    ∃ add : C(emSpace q × emSpace q, emSpace q),
      cohomologyMap add q (ι.ι q) =
        cohomologyMap ContinuousMap.fst q (ι.ι q) +
          cohomologyMap ContinuousMap.snd q (ι.ι q)

/-- Homotopy classification of maps between Eilenberg-MacLane spaces `K(ℤ/2, m) → K(ℤ/2, q)`
(`m, q ≥ 1`) by the pullback of the fundamental class. -/
def EMSpaceHomotopicOfCohomEq : Prop :=
  ∀ (ι : EMFundClasses) (m q : ℕ), 1 ≤ m → 1 ≤ q →
    ∀ (g₁ g₂ : C(emSpace m, emSpace q)),
      cohomologyMap g₁ q (ι.ι q) = cohomologyMap g₂ q (ι.ι q) →
      ContinuousMap.Homotopic g₁ g₂

end HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableMapsSplit
