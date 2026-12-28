import HopfInvariantOne.Specs.ProjectiveSpacesSplit
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Main

theorem verify_m6c :
    ∃ RP : HopfInvariantOne.Specs.ProjectiveSpaces.RealProjectiveSpaceData,
      HopfInvariantOne.Specs.ProjectiveSpacesSplit.RealProjectiveRingAxioms RP :=
  HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Main.rpInfRing
