import HopfInvariantOne.Specs.ProjectiveSpaces
import HopfInvariantOne.Specs.ProjectiveSpacesSplit
import HopfInvariantOne.Impl.ProjectiveSpaces.SteenrodFormulas.Main
import HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Main
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Main

namespace HopfInvariantOne.Impl.ProjectiveSpaces.Main

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.ProjectiveSpacesSplit

theorem projectiveSpacesStatement : ProjectiveSpacesStatement := by
  intro S hS
  have ⟨hCP_sq, hRP_sq⟩ :=
    HopfInvariantOne.Impl.ProjectiveSpaces.SteenrodFormulas.Main.steenrodFormulas S hS
  have ⟨CP, hCP⟩ :=
    HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Main.cpInfRing
  have ⟨RP, hRP⟩ :=
    HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Main.rpInfRing
  exact ⟨⟨CP, hCP_sq CP hCP⟩, ⟨RP, hRP_sq RP hRP⟩⟩

end HopfInvariantOne.Impl.ProjectiveSpaces.Main
