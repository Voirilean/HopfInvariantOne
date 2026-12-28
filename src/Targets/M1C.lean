import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SteenrodMilnorFacts
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorPairing

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts

/-- Card `M1C` (Adams 1960, Theorem 2.4.1(ii)–(iii), p. 43): there is a ℤ₂-bilinear pairing
`P : A* × A → ℤ₂` compatible with the Milnor coproduct `φ*` and with
`ξ₁^k(Sq^k) = 1`, every other monomial in the `ξ_i` vanishing on `Sq^k`. -/
theorem verify_m1c_milnor_pairing_exists (hG : SteenrodGrading) :
    ∃ P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2, MilnorPairingProps P :=
  HopfInvariantOne.Impl.SteenrodMilnor.MilnorPairing.exists_milnor_pairing hG
