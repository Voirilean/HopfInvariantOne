import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.HopfConstructionAux
import HopfInvariantOne.Specs.HopfCupSquareAux
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.BottomCollapse.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.DiskModel.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.Main

/-!
# Cup square of the Hopf construction (card `M3H3`)

Reduction of `u ⌣ u ≠ 0` to the three literature steps isolated in
`HopfCupSquareAux`: bottom-cell collapse on `H^{n+n}`, the disk model of the
Hopf construction, and the unital-slice computation of the relative cup class
(Haynes notes, Lecture 15, Lemma 15.6; Kirsche, Claim 2.6).
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.HopfCupSquareAux

theorem cupSquare_ne_zero
    (hHI : HomotopyInvarianceBundle)
    (hLES : PairExactnessBundle)
    (hEXC : ExcisionBundle)
    (hCUPS : CupStructBundle)
    (hCUPC : CupCommBundle)
    (hSPH : SphereCohomologyBundle)
    (hCELL : TwoCellCohomologyBundle)
    (n : ℕ) (hn : 2 ≤ n)
    (μ : ContinuousProductWithUnit (Sphere (n - 1)))
    (f : C(Sphere (2 * n - 1), Sphere n))
    (hf : IsHopfConstruction n μ f)
    (u : SingCohomology (MappingCone f) n)
    (hu : RestrictsToBottomCell n f u) :
    cupProduct n n u u ≠ 0 := by
  let _ := hCUPS
  let _ := hCUPC
  let hBot := BottomCollapse.bundle
  let hDisk := DiskModel.bundle
  let hSlice := UnitalSlice.bundle hDisk
  have hbij :=
    hBot.bijective_relToAbs hHI hLES hEXC hSPH hCELL n hn f
  obtain ⟨v, hv, hv0⟩ :=
    hSlice.relative_cup_ne_zero hHI hLES hEXC hSPH hCELL hDisk n hn μ f hf u hu
  intro hcup
  apply hv0
  apply hbij.1
  rw [hv, hcup, LinearMap.map_zero]

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare
