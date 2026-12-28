import HopfInvariantOne.Specs.CupSquareFromSlicesAux
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad.SuspOpen
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad.ConeTriad
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad.TriadMap

/-!
# Open Triad Neighborhoods, Relative Lifts, and Axial-Slice Detection (`M3H3C2C`)

Proves `HopfInvariantOne.Specs.CupSquareFromSlicesAux.HopfTriadLiftBundle`:
given `m ≥ 1`, a two-sided unital multiplication `μ` on `S^m`, a Hopf construction
`f : S^{2(m+1)-1} → S^{m+1}` of `μ`, a `UnitalSliceModel`, and a class
`u ∈ H^{m+1}(M_f; ℤ₂)` restricting nontrivially to the bottom cell `S^{m+1}`,
we construct:
* open contractible neighborhoods `B₁ = coneOpenLower f e₂` and `B₂ = coneOpenUpper f e₂`
  of the lower and upper hemispheres of `S^{m+1}` inside `M_f`;
* relative lifts `u₁ ∈ H^{m+1}(M_f, B₁; ℤ₂)` and `u₂ ∈ H^{m+1}(M_f, B₂; ℤ₂)` of `u`;
* a continuous triad map `Φ = triadCharMap f e₁ : (D^{m+1} × D^{m+1}; D^{m+1} × ∂D^{m+1},
  ∂D^{m+1} × D^{m+1}) → (M_f; B₁, B₂)`;
such that `relToAbsMap (MappingCone f) (B₁ ∪ B₂) ((m+1)+(m+1))` is injective and both
`Φ*(u₁) ≠ 0` and `Φ*(u₂) ≠ 0` (Kirsche Claim 2.6; Haynes Lemma 15.6).
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.HopfCupSquareAux
open HopfInvariantOne.Specs.UnitalSliceAux
open HopfInvariantOne.Specs.CupSquareFromSlicesAux
open HopfInvariantOne.Impl.Cohomology.SphereCoho

private lemma relToAbsMap_relCohomologyMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (g : C(X, Y)) (hg : Set.MapsTo g A B) (k : ℕ)
    (x : RelSingCohomology Y B k) :
    relToAbsMap X A k (relCohomologyMap g hg k x) =
      cohomologyMap g k (relToAbsMap Y B k x) := by
  cases k with
  | zero => rfl
  | succ k =>
    induction x using Submodule.Quotient.induction_on with
    | _ φ => rfl

private lemma lift_of_subsingleton {X : Type} [TopologicalSpace X] (B : Set X) (k : ℕ)
    [Subsingleton (SingCohomology (↥B) k)] (u : SingCohomology X k) :
    ∃ v : RelSingCohomology X B k, relToAbsMap X B k v = u := by
  rcases HopfInvariantOne.Impl.Cohomology.PairLES.bundle.long_exact_sequence_pair with ⟨δ, hδ⟩
  have hpair := hδ X B
  have hu_ker : u ∈ LinearMap.ker (cohomologyMap (subtypeIncl B) k) := by
    rw [LinearMap.mem_ker]
    exact Subsingleton.elim _ 0
  rw [← (hpair.2 k).1] at hu_ker
  exact hu_ker

/-- Main theorem for card `M3H3C2C`: open triad neighborhoods, relative lifts, and
axial-slice detection on the Hopf mapping cone. -/
theorem hopfTriadLift : HopfTriadLiftBundle where
  exists_triad m hm μ f _hf_hopf model u hu := by
    let e₁ := model.e₁
    let e₂ := model.e₂
    have hf := model.hf
    let B₁ : Set (MappingCone f) := coneOpenLower f e₂
    let B₂ : Set (MappingCone f) := coneOpenUpper f e₂
    let Φ : C(ClosedBall (m + 1) × ClosedBall (m + 1), MappingCone f) := triadCharMap f e₁
    have h₁ : Set.MapsTo Φ (diskProdRightBdry (m + 1)) B₁ :=
      mapsTo_triadCharMap_right μ f e₁ e₂ hf
    have h₂ : Set.MapsTo Φ (diskProdLeftBdry (m + 1)) B₂ :=
      mapsTo_triadCharMap_left μ f e₁ e₂ hf
    haveI : Subsingleton (SingCohomology (↥B₁) (m + 1)) :=
      subsingleton_coho_coneOpenLower f e₂ m
    haveI : Subsingleton (SingCohomology (↥B₂) (m + 1)) :=
      subsingleton_coho_coneOpenUpper f e₂ m
    obtain ⟨u₁, hu₁⟩ := lift_of_subsingleton B₁ (m + 1) u
    obtain ⟨u₂, hu₂⟩ := lift_of_subsingleton B₂ (m + 1) u
    -- Pullback of `u` to `Suspension (Sphere m)` is nonzero because `e₂` is a homeomorphism
    let ι : C(Suspension (Sphere m), MappingCone f) :=
      (mappingConeInr f).comp (e₂ : C(Suspension (Sphere m), Sphere (m + 1)))
    have hιu_ne : cohomologyMap ι (m + 1) u ≠ 0 := by
      intro h0
      apply hu
      have h1 : cohomologyMap (e₂.symm : C(Sphere (m + 1), Suspension (Sphere m))) (m + 1)
          (cohomologyMap ι (m + 1) u) = 0 := by
        rw [h0, map_zero]
      have hcomp : ι.comp (e₂.symm : C(Sphere (m + 1), Suspension (Sphere m))) =
          mappingConeInr f := by
        apply ContinuousMap.ext
        intro y
        change mappingConeInr f (e₂ (e₂.symm y)) = mappingConeInr f y
        rw [e₂.apply_symm_apply]
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hcomp] at h1
      exact h1
    -- Detection of `Φ*(u₁) ≠ 0` via the second axial slice `y ↦ (e, y)`
    have hΦu₁_ne : relCohomologyMap Φ h₁ (m + 1) u₁ ≠ 0 := by
      intro h0
      have hι1 : Set.MapsTo ι (suspOpenLower (Sphere m)) B₁ :=
        fun z hz => Or.inr ⟨e₂ z, ⟨z, hz, rfl⟩, rfl⟩
      have hw1_ne : relCohomologyMap ι hι1 (m + 1) u₁ ≠ 0 := by
        intro hw0
        apply hιu_ne
        have h := congrArg (relToAbsMap (Suspension (Sphere m)) (suspOpenLower (Sphere m)) (m + 1)) hw0
        rw [relToAbsMap_relCohomologyMap, hu₁, map_zero] at h
        exact h
      have hcomp1 : Φ.comp (axialInclSecond μ) = ι.comp (diskToSuspUpper m) :=
        triadCharMap_comp_axialInclSecond μ f e₁ e₂ hf
      have hpull0 : relCohomologyMap (diskToSuspUpper m) (mapsTo_diskToSuspUpper_bdry m) (m + 1)
          (relCohomologyMap ι hι1 (m + 1) u₁) = 0 := by
        calc
          relCohomologyMap (diskToSuspUpper m) (mapsTo_diskToSuspUpper_bdry m) (m + 1)
              (relCohomologyMap ι hι1 (m + 1) u₁)
            = relCohomologyMap (ι.comp (diskToSuspUpper m))
                (hι1.comp (mapsTo_diskToSuspUpper_bdry m)) (m + 1) u₁ :=
              congrArg (fun L => L u₁)
                (relCohomologyMap_comp ι hι1 (diskToSuspUpper m)
                  (mapsTo_diskToSuspUpper_bdry m) (m + 1)).symm
          _ = relCohomologyMap (Φ.comp (axialInclSecond μ))
                (h₁.comp (mapsTo_axialInclSecond μ)) (m + 1) u₁ :=
              congrArg (fun L => L u₁)
                (relCohomologyMap_congr hcomp1.symm
                  (hι1.comp (mapsTo_diskToSuspUpper_bdry m))
                  (h₁.comp (mapsTo_axialInclSecond μ)) (m + 1))
          _ = relCohomologyMap (axialInclSecond μ) (mapsTo_axialInclSecond μ) (m + 1)
                (relCohomologyMap Φ h₁ (m + 1) u₁) :=
              congrArg (fun L => L u₁)
                (relCohomologyMap_comp Φ h₁ (axialInclSecond μ)
                  (mapsTo_axialInclSecond μ) (m + 1))
          _ = 0 := by rw [h0, map_zero]
      have hzero : relCohomologyMap (diskToSuspUpper m) (mapsTo_diskToSuspUpper_bdry m) (m + 1) 0 = 0 :=
        map_zero _
      exact hw1_ne (relCohomologyMap_diskToSuspUpper_injective m (m + 1) (hpull0.trans hzero.symm))
    -- Detection of `Φ*(u₂) ≠ 0` via the first axial slice `x ↦ (x, e)`
    have hΦu₂_ne : relCohomologyMap Φ h₂ (m + 1) u₂ ≠ 0 := by
      intro h0
      have hι2 : Set.MapsTo ι (suspOpenUpper (Sphere m)) B₂ :=
        fun z hz => Or.inr ⟨e₂ z, ⟨z, hz, rfl⟩, rfl⟩
      have hw2_ne : relCohomologyMap ι hι2 (m + 1) u₂ ≠ 0 := by
        intro hw0
        apply hιu_ne
        have h := congrArg (relToAbsMap (Suspension (Sphere m)) (suspOpenUpper (Sphere m)) (m + 1)) hw0
        rw [relToAbsMap_relCohomologyMap, hu₂, map_zero] at h
        exact h
      have hcomp2 : Φ.comp (axialInclFirst μ) = ι.comp (diskToSuspLower m) :=
        triadCharMap_comp_axialInclFirst μ f e₁ e₂ hf
      have hpull0 : relCohomologyMap (diskToSuspLower m) (mapsTo_diskToSuspLower_bdry m) (m + 1)
          (relCohomologyMap ι hι2 (m + 1) u₂) = 0 := by
        calc
          relCohomologyMap (diskToSuspLower m) (mapsTo_diskToSuspLower_bdry m) (m + 1)
              (relCohomologyMap ι hι2 (m + 1) u₂)
            = relCohomologyMap (ι.comp (diskToSuspLower m))
                (hι2.comp (mapsTo_diskToSuspLower_bdry m)) (m + 1) u₂ :=
              congrArg (fun L => L u₂)
                (relCohomologyMap_comp ι hι2 (diskToSuspLower m)
                  (mapsTo_diskToSuspLower_bdry m) (m + 1)).symm
          _ = relCohomologyMap (Φ.comp (axialInclFirst μ))
                (h₂.comp (mapsTo_axialInclFirst μ)) (m + 1) u₂ :=
              congrArg (fun L => L u₂)
                (relCohomologyMap_congr hcomp2.symm
                  (hι2.comp (mapsTo_diskToSuspLower_bdry m))
                  (h₂.comp (mapsTo_axialInclFirst μ)) (m + 1))
          _ = relCohomologyMap (axialInclFirst μ) (mapsTo_axialInclFirst μ) (m + 1)
                (relCohomologyMap Φ h₂ (m + 1) u₂) :=
              congrArg (fun L => L u₂)
                (relCohomologyMap_comp Φ h₂ (axialInclFirst μ)
                  (mapsTo_axialInclFirst μ) (m + 1))
          _ = 0 := by rw [h0, map_zero]
      have hzero : relCohomologyMap (diskToSuspLower m) (mapsTo_diskToSuspLower_bdry m) (m + 1) 0 = 0 :=
        map_zero _
      exact hw2_ne (relCohomologyMap_diskToSuspLower_injective m (m + 1) (hpull0.trans hzero.symm))
    exact ⟨B₁, B₂, Φ, h₁, h₂, u₁, u₂,
      isOpen_coneOpenLower f e₂,
      isOpen_coneOpenUpper f e₂,
      hu₁, hu₂,
      relToAbsMap_union_injective hm f e₂,
      hΦu₁_ne, hΦu₂_ne⟩

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad
