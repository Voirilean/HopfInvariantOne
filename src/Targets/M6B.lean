import HopfInvariantOne.Specs.ProjectiveSpacesSplit
import HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Main

theorem verify_m6b :
    ∃ CP : HopfInvariantOne.Specs.ProjectiveSpaces.ComplexProjectiveSpaceData,
      HopfInvariantOne.Specs.ProjectiveSpacesSplit.ComplexProjectiveRingAxioms CP :=
  HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Main.cpInfRing
