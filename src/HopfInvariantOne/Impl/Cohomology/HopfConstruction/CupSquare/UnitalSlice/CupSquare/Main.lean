import HopfInvariantOne.Specs.CupSquareFromSlicesAux
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.OpenTriad.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad.Main

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.UnitalSliceAux
open HopfInvariantOne.Specs.CupSquareFromSlicesAux

theorem cupNonzero : CupSquareFromSlicesBundle where
  cup_nonzero := by
    intro n hn μ f hHopf model u hu
    cases n with
    | zero => omega
    | succ m =>
      have hm : 1 ≤ m := by omega
      rcases HopfTriad.hopfTriadLift.exists_triad m hm μ f hHopf model u hu with
        ⟨B₁, B₂, Φ, h₁, h₂, u₁, u₂, hB₁, hB₂, hu₁, hu₂, hinj, hΦ₁, hΦ₂⟩
      intro hzero
      have habs :
          relSumToAbsMap (MappingCone f) B₁ B₂ ((m + 1) + (m + 1))
            (relCupToSumSucc m m u₁ u₂) = 0 :=
        (relSumToAbsMap_relCupToSumSucc m m u₁ u₂).trans (by rw [hu₁, hu₂, hzero])
      have hsurj : Function.Surjective
          (relSumToRelMap (MappingCone f) B₁ B₂ ((m + 1) + (m + 1))) :=
        (OpenTriad.openTriadSmall.bijective_relSumToRel
          (MappingCone f) B₁ B₂ hB₁ hB₂ ((m + 1) + (m + 1))).2
      rcases hsurj (relCupToSumSucc m m u₁ u₂) with ⟨w, hw⟩
      have hw_abs :
          relToAbsMap (MappingCone f) (B₁ ∪ B₂) ((m + 1) + (m + 1)) w = 0 :=
        (relSumToAbsMap_comp_relSumToRelMap (MappingCone f) B₁ B₂ ((m + 1) + (m + 1)) w).symm.trans
          (by rw [hw, habs])
      have hw0 : w = 0 := hinj (hw_abs.trans (map_zero _).symm)
      have hcup0 : relCupToSumSucc m m u₁ u₂ = 0 :=
        hw.symm.trans (by rw [hw0, map_zero])
      have hpull0 :
          relCupToSumSucc m m (relCohomologyMap Φ h₁ (m + 1) u₁)
            (relCohomologyMap Φ h₂ (m + 1) u₂) = 0 :=
        (relSumCohomologyMap_relCupToSumSucc Φ h₁ h₂ m m u₁ u₂).symm.trans
          (by rw [hcup0, map_zero])
      exact DiskCup.diskProdCupNonzero.cup_nonzero m hm _ _ hΦ₁ hΦ₂ hpull0

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare
