import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import HopfInvariantOne.Specs.HopfConstructionAux
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.Excision.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken.Main

/-!
# Open Hemispheres of the Suspension and Disk-Slice Detection

Constructs the open hemispheres `suspOpenLower` (`t < 2/3`) and `suspOpenUpper` (`t > 1/3`)
of `Suspension X`, proves their contractibility, constructs the continuous disk-to-hemisphere
maps `diskToSuspUpper` and `diskToSuspLower` together with their global inverse `suspToDisk`,
and proves that both induce injective maps on relative mod 2 cohomology in degree `m + 1`.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken

lemma relCohomologyMap_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : C(X, Y)} (hfg : f = g)
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (k : ℕ) :
    relCohomologyMap f hf k = relCohomologyMap g hg k := by
  subst hfg; rfl

/-! ### Suspension height coordinate and open hemispheres -/

/-- Continuous height coordinate `Σ X → ℝ` sending `[x, t] ↦ t`. -/
noncomputable def suspHeight {X : Type*} [TopologicalSpace X] : C(Suspension X, ℝ) where
  toFun := Quot.lift (fun p : X × unitInterval => (p.2 : ℝ)) (by
    intro a b h
    cases h with
    | zero _ _ => rfl
    | one _ _ => rfl)
  continuous_toFun := continuous_quot_lift _ (continuous_subtype_val.comp continuous_snd)

@[simp] lemma suspHeight_mk {X : Type*} [TopologicalSpace X] (x : X) (t : unitInterval) :
    suspHeight (Quot.mk (SuspRel (X := X)) (x, t)) = (t : ℝ) := rfl

/-- Open lower hemisphere `{[x, t] ∈ Σ X | t < 2/3}`. -/
def suspOpenLower (X : Type*) [TopologicalSpace X] : Set (Suspension X) :=
  { z | suspHeight z < 2 / 3 }

/-- Open upper hemisphere `{[x, t] ∈ Σ X | 1/3 < t}`. -/
def suspOpenUpper (X : Type*) [TopologicalSpace X] : Set (Suspension X) :=
  { z | 1 / 3 < suspHeight z }

lemma isOpen_suspOpenLower (X : Type*) [TopologicalSpace X] : IsOpen (suspOpenLower X) :=
  isOpen_lt suspHeight.continuous continuous_const

lemma isOpen_suspOpenUpper (X : Type*) [TopologicalSpace X] : IsOpen (suspOpenUpper X) :=
  isOpen_lt continuous_const suspHeight.continuous

lemma suspOpenLower_union_suspOpenUpper (X : Type*) [TopologicalSpace X] :
    suspOpenLower X ∪ suspOpenUpper X = Set.univ := by
  ext z
  simp only [Set.mem_union, Set.mem_univ, iff_true, suspOpenLower, suspOpenUpper, Set.mem_setOf_eq]
  rcases lt_or_ge (suspHeight z) (2 / 3 : ℝ) with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- South pole `[x₀, 0] ∈ Σ X`. -/
def suspSouthPole {X : Type*} [TopologicalSpace X] (x₀ : X) : Suspension X :=
  Quot.mk (SuspRel (X := X)) (x₀, 0)

/-- North pole `[x₀, 1] ∈ Σ X`. -/
def suspNorthPole {X : Type*} [TopologicalSpace X] (x₀ : X) : Suspension X :=
  Quot.mk (SuspRel (X := X)) (x₀, 1)

lemma suspSouthPole_mem_suspOpenLower {X : Type*} [TopologicalSpace X] (x₀ : X) :
    suspSouthPole x₀ ∈ suspOpenLower X := by
  change (0 : ℝ) < 2 / 3
  norm_num

lemma suspNorthPole_mem_suspOpenUpper {X : Type*} [TopologicalSpace X] (x₀ : X) :
    suspNorthPole x₀ ∈ suspOpenUpper X := by
  change (1 / 3 : ℝ) < 1
  norm_num

/-! ### Contractibility of `suspOpenLower` and `suspOpenUpper` -/

private noncomputable def lowerTau (s t : unitInterval) : unitInterval :=
  ⟨(s : ℝ) * (t : ℝ) + (1 - (s : ℝ)) * max 0 (3 * (t : ℝ) - 2), by
    have hs0 := s.2.1; have hs1 := s.2.2; have ht0 := t.2.1; have ht1 := t.2.2
    constructor
    · exact add_nonneg (mul_nonneg hs0 ht0) (mul_nonneg (sub_nonneg.mpr hs1) (le_max_left _ _))
    · have hm : max (0 : ℝ) (3 * (t : ℝ) - 2) ≤ 1 := max_le (by norm_num) (by linarith)
      nlinarith⟩

private lemma continuous_lowerTau :
    Continuous (fun p : unitInterval × unitInterval => lowerTau p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  have hs : Continuous (fun p : unitInterval × unitInterval => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun p : unitInterval × unitInterval => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact (hs.mul ht).add ((continuous_const.sub hs).mul
    (continuous_const.max ((continuous_const.mul ht).sub continuous_const)))

private lemma lowerTau_zero_right (s : unitInterval) : lowerTau s 0 = 0 := by
  apply Subtype.ext
  change (s : ℝ) * 0 + (1 - (s : ℝ)) * max (0 : ℝ) (3 * 0 - 2) = 0
  have h : max (0 : ℝ) (3 * (0 : ℝ) - 2) = 0 := max_eq_left (by norm_num)
  rw [h]; ring

private lemma lowerTau_one_right (s : unitInterval) : lowerTau s 1 = 1 := by
  apply Subtype.ext
  change (s : ℝ) * 1 + (1 - (s : ℝ)) * max (0 : ℝ) (3 * 1 - 2) = 1
  have h : max (0 : ℝ) (3 * (1 : ℝ) - 2) = 1 := by norm_num
  rw [h]; ring

private lemma lowerTau_one_left (t : unitInterval) : lowerTau 1 t = t := by
  apply Subtype.ext
  change 1 * (t : ℝ) + (1 - 1) * max (0 : ℝ) (3 * (t : ℝ) - 2) = (t : ℝ)
  ring

private lemma lowerTau_of_lt {s t : unitInterval} (ht : (t : ℝ) < 2 / 3) :
    (lowerTau s t : ℝ) = (s : ℝ) * (t : ℝ) := by
  change (s : ℝ) * (t : ℝ) + (1 - (s : ℝ)) * max (0 : ℝ) (3 * (t : ℝ) - 2) = (s : ℝ) * (t : ℝ)
  have h : max (0 : ℝ) (3 * (t : ℝ) - 2) = 0 := max_eq_left (by linarith)
  rw [h]; ring

private noncomputable def suspLowerCurried (X : Type*) [TopologicalSpace X] :
    C(Suspension X, C(unitInterval, Suspension X)) where
  toFun := Quot.lift
    (fun p : X × unitInterval =>
      ⟨fun s => Quot.mk (SuspRel (X := X)) (p.1, lowerTau s p.2),
        continuous_quot_mk.comp
          (continuous_const.prod_mk
            (continuous_lowerTau.comp (continuous_id.prod_mk continuous_const)))⟩)
    (by
      intro a b h
      cases h with
      | zero x x' =>
        ext s
        change Quot.mk _ (x, lowerTau s 0) = Quot.mk _ (x', lowerTau s 0)
        rw [lowerTau_zero_right]
        exact Quot.sound (SuspRel.zero x x')
      | one x x' =>
        ext s
        change Quot.mk _ (x, lowerTau s 1) = Quot.mk _ (x', lowerTau s 1)
        rw [lowerTau_one_right]
        exact Quot.sound (SuspRel.one x x'))
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine continuous_quot_mk.comp ?_
    exact (continuous_fst.comp continuous_fst).prod_mk
      (continuous_lowerTau.comp (continuous_snd.prod_mk (continuous_snd.comp continuous_fst)))

private noncomputable def suspLowerHomotopyFun (X : Type*) [TopologicalSpace X]
    (q : unitInterval × Suspension X) : Suspension X :=
  suspLowerCurried X q.2 q.1

private lemma continuous_suspLowerHomotopyFun (X : Type*) [TopologicalSpace X] :
    Continuous (suspLowerHomotopyFun X) :=
  ContinuousEval.continuous_eval.comp
    (((suspLowerCurried X).continuous.comp continuous_snd).prod_mk continuous_fst)

/-- `suspOpenLower X` contracts to the south pole `[x₀, 0]`. -/
noncomputable def suspOpenLower_contracting {X : Type*} [TopologicalSpace X] (x₀ : X) :
    ContinuousMap.Homotopy
      (ContinuousMap.const (↥(suspOpenLower X))
        ⟨suspSouthPole x₀, suspSouthPole_mem_suspOpenLower x₀⟩)
      (ContinuousMap.id ↥(suspOpenLower X)) where
  toFun q := ⟨suspLowerHomotopyFun X (q.1, q.2.1), by
    rcases q with ⟨s, ⟨z, hz⟩⟩
    refine Quot.inductionOn z (fun p hp => ?_) hz
    dsimp only [suspLowerHomotopyFun, suspLowerCurried, suspOpenLower, Set.mem_setOf_eq,
      ContinuousMap.coe_mk]
    rw [suspHeight_mk]
    have hlt : (p.2 : ℝ) < 2 / 3 := hp
    rw [lowerTau_of_lt hlt]
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have ht0 : 0 ≤ (p.2 : ℝ) := p.2.2.1
    nlinarith⟩
  continuous_toFun := by
    exact Continuous.subtype_mk
      ((continuous_suspLowerHomotopyFun X).comp
        (continuous_fst.prod_mk (continuous_subtype_val.comp continuous_snd))) _
  map_zero_left := fun ⟨z, hz⟩ => by
    apply Subtype.ext
    change suspLowerHomotopyFun X (0, z) = suspSouthPole x₀
    revert hz
    refine Quot.inductionOn z fun p hp => ?_
    dsimp only [suspLowerHomotopyFun, suspLowerCurried, ContinuousMap.coe_mk]
    have h0 : lowerTau 0 p.2 = 0 := by
      apply Subtype.ext
      rw [lowerTau_of_lt hp]
      simp
    rw [h0]
    exact Quot.sound (SuspRel.zero p.1 x₀)
  map_one_left := fun ⟨z, hz⟩ => by
    apply Subtype.ext
    change suspLowerHomotopyFun X (1, z) = z
    revert hz
    refine Quot.inductionOn z fun p _ => ?_
    dsimp only [suspLowerHomotopyFun, suspLowerCurried, ContinuousMap.coe_mk]
    rw [lowerTau_one_left]

/-- Vertical reflection `[x, t] ↦ [x, 1 - t]` on `Suspension X`. -/
noncomputable def suspReflect (X : Type*) [TopologicalSpace X] : Suspension X ≃ₜ Suspension X where
  toFun := Quot.lift (fun p : X × unitInterval => Quot.mk (SuspRel (X := X)) (p.1, unitInterval.symm p.2))
    (by
      intro a b h
      cases h with
      | zero x x' =>
        simp only [unitInterval.symm_zero]
        exact Quot.sound (SuspRel.one x x')
      | one x x' =>
        simp only [unitInterval.symm_one]
        exact Quot.sound (SuspRel.zero x x'))
  invFun := Quot.lift (fun p : X × unitInterval => Quot.mk (SuspRel (X := X)) (p.1, unitInterval.symm p.2))
    (by
      intro a b h
      cases h with
      | zero x x' =>
        simp only [unitInterval.symm_zero]
        exact Quot.sound (SuspRel.one x x')
      | one x x' =>
        simp only [unitInterval.symm_one]
        exact Quot.sound (SuspRel.zero x x'))
  left_inv z := by
    refine Quot.inductionOn z ?_
    intro ⟨x, t⟩
    change Quot.mk _ (x, unitInterval.symm (unitInterval.symm t)) = Quot.mk _ (x, t)
    simp
  right_inv z := by
    refine Quot.inductionOn z ?_
    intro ⟨x, t⟩
    change Quot.mk _ (x, unitInterval.symm (unitInterval.symm t)) = Quot.mk _ (x, t)
    simp
  continuous_toFun := continuous_quot_lift _
    (continuous_quot_mk.comp (continuous_fst.prod_mk (unitInterval.continuous_symm.comp continuous_snd)))
  continuous_invFun := continuous_quot_lift _
    (continuous_quot_mk.comp (continuous_fst.prod_mk (unitInterval.continuous_symm.comp continuous_snd)))

@[simp] lemma suspHeight_suspReflect {X : Type*} [TopologicalSpace X] (z : Suspension X) :
    suspHeight (suspReflect X z) = 1 - suspHeight z := by
  refine Quot.inductionOn z ?_
  intro ⟨x, t⟩
  simp [suspReflect, unitInterval.symm]

/-- `suspOpenLower X ≃ₜ suspOpenUpper X` via vertical reflection. -/
noncomputable def suspOpenLowerEquivUpper (X : Type*) [TopologicalSpace X] :
    ↥(suspOpenLower X) ≃ₜ ↥(suspOpenUpper X) where
  toFun z := ⟨suspReflect X z.1, by
    change 1 / 3 < suspHeight (suspReflect X z.1)
    rw [suspHeight_suspReflect]
    have hz : suspHeight z.1 < 2 / 3 := z.2
    linarith⟩
  invFun z := ⟨suspReflect X z.1, by
    change suspHeight (suspReflect X z.1) < 2 / 3
    rw [suspHeight_suspReflect]
    have hz : 1 / 3 < suspHeight z.1 := z.2
    linarith⟩
  left_inv z := Subtype.ext ((suspReflect X).symm_apply_apply z.1)
  right_inv z := Subtype.ext ((suspReflect X).apply_symm_apply z.1)
  continuous_toFun := by
    exact Continuous.subtype_mk ((suspReflect X).continuous.comp continuous_subtype_val) _
  continuous_invFun := by
    exact Continuous.subtype_mk ((suspReflect X).continuous.comp continuous_subtype_val) _

/-- `suspOpenLower X` has trivial mod 2 cohomology in positive degrees. -/
theorem subsingleton_coho_suspOpenLower {X : Type} [TopologicalSpace X] (x₀ : X) (k : ℕ) :
    Subsingleton (SingCohomology (↥(suspOpenLower X)) (k + 1)) :=
  (contractible_cohomology HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
    ⟨suspSouthPole x₀, suspSouthPole_mem_suspOpenLower x₀⟩
    (suspOpenLower_contracting x₀)).2 k

/-- `suspOpenUpper X` has trivial mod 2 cohomology in positive degrees. -/
theorem subsingleton_coho_suspOpenUpper {X : Type} [TopologicalSpace X] (x₀ : X) (k : ℕ) :
    Subsingleton (SingCohomology (↥(suspOpenUpper X)) (k + 1)) := by
  haveI := subsingleton_coho_suspOpenLower x₀ k
  let e := suspOpenLowerEquivUpper X
  have eCoho := cohomologyEquivOfHomotopyEquiv
    HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
    e.toContinuousMap
    e.symm.toContinuousMap
    (by
      have h : e.toContinuousMap.comp e.symm.toContinuousMap = ContinuousMap.id _ := by
        ext z; exact congrArg Subtype.val (e.apply_symm_apply z)
      rw [h]; exact ContinuousMap.Homotopy.refl _)
    (by
      have h : e.symm.toContinuousMap.comp e.toContinuousMap = ContinuousMap.id _ := by
        ext z; exact congrArg Subtype.val (e.symm_apply_apply z)
      rw [h]; exact ContinuousMap.Homotopy.refl _)
    (k + 1)
  exact eCoho.injective.subsingleton

/-! ### Disk-to-hemisphere maps `diskToSuspLower`, `diskToSuspUpper`, and inverse `suspToDisk` -/

/-- Canonical basepoint of `Sphere m` (`(1, 0, ..., 0)`). -/
noncomputable def sphereBase (m : ℕ) : Sphere m :=
  ⟨(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (fun i => if i = 0 then 1 else 0), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin (m + 1), ‖(if i = (0 : Fin (m + 1)) then (1 : ℝ) else 0)‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp [hsum]⟩

private lemma closedBall_norm_le_one {d : ℕ} (y : ClosedBall d) :
    ‖(y : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
  have h := y.2
  rwa [Metric.mem_closedBall, dist_zero_right] at h

/-- Tube lemma for the south pole of `Suspension (Sphere m)`: every open neighborhood of the
south pole contains `{[x, t] | t < ε}` for some `ε > 0`. -/
lemma susp_southPole_tube (m : ℕ) {W : Set (Suspension (Sphere m))}
    (hW : IsOpen W) (h0 : suspSouthPole (sphereBase m) ∈ W) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x : Sphere m) (t : unitInterval), (t : ℝ) < ε →
      Quot.mk (SuspRel (X := Sphere m)) (x, t) ∈ W := by
  have hpre : IsOpen (Quot.mk (SuspRel (X := Sphere m)) ⁻¹' W) :=
    hW.preimage continuous_quot_mk
  have hslice : Set.univ ×ˢ ({(0 : unitInterval)} : Set unitInterval) ⊆
      Quot.mk (SuspRel (X := Sphere m)) ⁻¹' W := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    rw [Set.mem_singleton_iff] at ht
    subst ht
    change Quot.mk (SuspRel (X := Sphere m)) (x, 0) ∈ W
    rw [Quot.sound (SuspRel.zero x (sphereBase m))]
    exact h0
  haveI : CompactSpace (Sphere m) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
  obtain ⟨U, V, _, hVopen, hU, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hpre hslice
  have h0V : (0 : unitInterval) ∈ V := hV rfl
  rw [Metric.isOpen_iff] at hVopen
  obtain ⟨ε, hε, hball⟩ := hVopen 0 h0V
  refine ⟨ε, hε, fun x t ht => ?_⟩
  have htV : t ∈ V := hball (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    simpa [abs_of_nonneg ht0] using ht)
  exact hUV ⟨hU (Set.mem_univ x), htV⟩

/-- Raw disk-to-lower-hemisphere map `D^{m+1} → Σ S^m`, `y ↦ [y/‖y‖, ‖y‖/2]`. -/
noncomputable def diskToSuspLowerFun (m : ℕ) (y : ClosedBall (m + 1)) : Suspension (Sphere m) :=
  if hy : ‖y.1‖ = 0 then
    suspSouthPole (sphereBase m)
  else
    Quot.mk (SuspRel (X := Sphere m))
      (⟨‖y.1‖⁻¹ • y.1, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hy]⟩,
       ⟨‖y.1‖ / 2, by
        have hle := closedBall_norm_le_one y
        have hnn := norm_nonneg y.1
        constructor <;> linarith⟩)

lemma continuous_diskToSuspLowerFun (m : ℕ) : Continuous (diskToSuspLowerFun m) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : ‖y.1‖ = 0
  · rw [ContinuousAt, diskToSuspLowerFun, dif_pos hy]
    rw [Filter.tendsto_iff_forall_eventually_mem]
    intro W hW
    rw [mem_nhds_iff] at hW
    obtain ⟨U, hUW, hUopen, hU0⟩ := hW
    obtain ⟨ε, hε, htube⟩ := susp_southPole_tube m hUopen hU0
    have hball : { z : ClosedBall (m + 1) | ‖z.1‖ < 2 * ε } ∈ nhds y := by
      have hopen : IsOpen { z : ClosedBall (m + 1) | ‖z.1‖ < 2 * ε } :=
        isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
      exact hopen.mem_nhds (by change ‖y.1‖ < 2 * ε; rw [hy]; linarith)
    filter_upwards [hball] with z hz
    apply hUW
    by_cases hz0 : ‖z.1‖ = 0
    · rw [diskToSuspLowerFun, dif_pos hz0]; exact hU0
    · rw [diskToSuspLowerFun, dif_neg hz0]
      exact htube _ _ (by change ‖z.1‖ / 2 < ε; linarith)
  · have hopen : IsOpen { z : ClosedBall (m + 1) | ‖z.1‖ ≠ 0 } :=
      isOpen_ne.preimage (continuous_norm.comp continuous_subtype_val)
    have hmem : { z : ClosedBall (m + 1) | ‖z.1‖ ≠ 0 } ∈ nhds y := hopen.mem_nhds hy
    let dirFun : ClosedBall (m + 1) → Sphere m := fun z =>
      if h : ‖z.1‖ = 0 then sphereBase m else
        ⟨‖z.1‖⁻¹ • z.1, by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ h]⟩
    have h1 : ContinuousAt (fun z : ClosedBall (m + 1) => ‖z.1‖⁻¹ • z.1) y :=
      ((continuous_norm.comp continuous_subtype_val).continuousAt.inv₀ hy).smul
        continuous_subtype_val.continuousAt
    have h1' : ContinuousAt (fun z : ClosedBall (m + 1) => (dirFun z).1) y := by
      refine h1.congr ?_
      filter_upwards [hmem] with z hz
      simp [dirFun, hz]
    have hdir : ContinuousAt dirFun y := tendsto_subtype_rng.mpr h1'
    have h2 : ContinuousAt (fun z : ClosedBall (m + 1) =>
        (⟨‖z.1‖ / 2, by
          have hle := closedBall_norm_le_one z
          have hnn := norm_nonneg z.1
          constructor <;> linarith⟩ : unitInterval)) y :=
      (((continuous_norm.comp continuous_subtype_val).div_const 2).subtype_mk _).continuousAt
    have hcont : ContinuousAt
        (fun z : ClosedBall (m + 1) =>
          Quot.mk (SuspRel (X := Sphere m)) (dirFun z,
            ⟨‖z.1‖ / 2, by
              have hle := closedBall_norm_le_one z
              have hnn := norm_nonneg z.1
              constructor <;> linarith⟩)) y :=
      continuous_quot_mk.continuousAt.comp (hdir.prod_mk_nhds h2)
    refine hcont.congr ?_
    filter_upwards [hmem] with z hz
    simp [diskToSuspLowerFun, dirFun, hz]

/-- Continuous disk-to-lower-hemisphere map `D^{m+1} → Σ S^m`. -/
noncomputable def diskToSuspLower (m : ℕ) : C(ClosedBall (m + 1), Suspension (Sphere m)) :=
  ⟨diskToSuspLowerFun m, continuous_diskToSuspLowerFun m⟩

/-- Continuous disk-to-upper-hemisphere map `D^{m+1} → Σ S^m`, `y ↦ [y/‖y‖, 1 - ‖y‖/2]`. -/
noncomputable def diskToSuspUpper (m : ℕ) : C(ClosedBall (m + 1), Suspension (Sphere m)) :=
  (suspReflect (Sphere m) : C(_, _)).comp (diskToSuspLower m)

lemma suspHeight_diskToSuspLower (m : ℕ) (y : ClosedBall (m + 1)) :
    suspHeight (diskToSuspLower m y) = ‖y.1‖ / 2 := by
  change suspHeight (diskToSuspLowerFun m y) = ‖y.1‖ / 2
  unfold diskToSuspLowerFun
  split_ifs with hy
  · rw [hy]; simp [suspSouthPole]
  · rfl

lemma suspHeight_diskToSuspUpper (m : ℕ) (y : ClosedBall (m + 1)) :
    suspHeight (diskToSuspUpper m y) = 1 - ‖y.1‖ / 2 := by
  change suspHeight (suspReflect (Sphere m) (diskToSuspLower m y)) = _
  rw [suspHeight_suspReflect, suspHeight_diskToSuspLower]

/-- Global continuous map `Σ S^m → D^{m+1}` sending `[x, t] ↦ min(2t, 2 - 2t) • x`,
which is inverse to `diskToSuspLower` on `t ≤ 1/2` and inverse to `diskToSuspUpper` on `t ≥ 1/2`. -/
noncomputable def suspToDisk (m : ℕ) : C(Suspension (Sphere m), ClosedBall (m + 1)) where
  toFun := Quot.lift
    (fun p : Sphere m × unitInterval =>
      ⟨min (2 * (p.2 : ℝ)) (2 - 2 * (p.2 : ℝ)) • p.1.1, by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
        have hx : ‖p.1.1‖ = 1 := by
          have h := p.1.2
          rwa [Metric.mem_sphere, dist_zero_right] at h
        have ht0 : 0 ≤ (p.2 : ℝ) := p.2.2.1
        have ht1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
        have hnn : 0 ≤ min (2 * (p.2 : ℝ)) (2 - 2 * (p.2 : ℝ)) :=
          le_min (by linarith) (by linarith)
        have hle : min (2 * (p.2 : ℝ)) (2 - 2 * (p.2 : ℝ)) ≤ 1 := by
          rcases le_total (p.2 : ℝ) (1 / 2) with h | h
          · exact (min_le_left _ _).trans (by linarith)
          · exact (min_le_right _ _).trans (by linarith)
        rw [abs_of_nonneg hnn, hx, mul_one]
        exact hle⟩)
    (by
      intro a b h
      cases h with
      | zero x x' =>
        apply Subtype.ext
        have h0 : min (2 * (0 : ℝ)) (2 - 2 * 0) = 0 := by norm_num
        simp [h0]
      | one x x' =>
        apply Subtype.ext
        have h1 : min (2 * (1 : ℝ)) (2 - 2 * 1) = 0 := by norm_num
        simp [h1])
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    refine Continuous.subtype_mk ?_ _
    have ht : Continuous (fun p : Sphere m × unitInterval => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hcoeff : Continuous (fun p : Sphere m × unitInterval =>
        min (2 * (p.2 : ℝ)) (2 - 2 * (p.2 : ℝ))) :=
      (continuous_const.mul ht).min (continuous_const.sub (continuous_const.mul ht))
    exact hcoeff.smul (continuous_subtype_val.comp continuous_fst)

lemma suspToDisk_mk_val (m : ℕ) (x : Sphere m) (t : unitInterval) :
    (suspToDisk m (Quot.mk (SuspRel (X := Sphere m)) (x, t))).1 =
      min (2 * (t : ℝ)) (2 - 2 * (t : ℝ)) • x.1 := by
  simp [suspToDisk]

lemma suspToDisk_diskToSuspLower (m : ℕ) (y : ClosedBall (m + 1)) :
    suspToDisk m (diskToSuspLower m y) = y := by
  change suspToDisk m (diskToSuspLowerFun m y) = y
  unfold diskToSuspLowerFun
  split_ifs with hy
  · apply Subtype.ext
    have hy0 : y.1 = 0 := norm_eq_zero.mp hy
    rw [hy0]
    have h0 : min (2 * (0 : ℝ)) (2 - 2 * 0) = 0 := by norm_num
    simp [suspToDisk, suspSouthPole, h0]
  · apply Subtype.ext
    rw [suspToDisk_mk_val]
    have hle := closedBall_norm_le_one y
    have hmin : min (2 * (‖y.1‖ / 2)) (2 - 2 * (‖y.1‖ / 2)) = ‖y.1‖ := by
      rw [min_eq_left (by linarith)]
      ring
    dsimp only
    rw [hmin, smul_smul, mul_inv_cancel₀ hy, one_smul]

lemma diskToSuspLower_suspToDisk (m : ℕ) {z : Suspension (Sphere m)}
    (hz : suspHeight z ≤ 1 / 2) :
    diskToSuspLower m (suspToDisk m z) = z := by
  refine Quot.inductionOn z (fun p hp => ?_) hz
  rcases p with ⟨x, t⟩
  have hp' : (t : ℝ) ≤ 1 / 2 := hp
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have hmin : min (2 * (t : ℝ)) (2 - 2 * (t : ℝ)) = 2 * (t : ℝ) :=
    min_eq_left (by linarith)
  have hx : ‖x.1‖ = 1 := by
    have h := x.2
    rwa [Metric.mem_sphere, dist_zero_right] at h
  have hnorm : ‖(suspToDisk m (Quot.mk _ (x, t))).1‖ = 2 * (t : ℝ) := by
    rw [suspToDisk_mk_val, hmin, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hx,
      mul_one]
  change diskToSuspLowerFun m (suspToDisk m (Quot.mk _ (x, t))) = Quot.mk _ (x, t)
  unfold diskToSuspLowerFun
  split_ifs with h0
  · have htzero : t = 0 := by
      apply Subtype.ext
      change (t : ℝ) = 0
      linarith
    rw [htzero]
    exact Quot.sound (SuspRel.zero (sphereBase m) x)
  · have hpos : (2 * (t : ℝ)) ≠ 0 := by rw [← hnorm]; exact h0
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [hnorm, suspToDisk_mk_val, hmin, smul_smul, inv_mul_cancel₀ hpos, one_smul]
    · apply Subtype.ext
      dsimp only
      rw [hnorm]; ring

/-! ### Relative cohomology injectivity for `diskToSuspLower` and `diskToSuspUpper` -/

/-- Boundary sphere `∂D^{m+1}` inside `D^{m+1}`. -/
def ballBoundary (m : ℕ) : Set (ClosedBall (m + 1)) :=
  { y | y.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 }

/-- Open outer collar `{y ∈ D^{m+1} | 2/3 < ‖y‖}` inside `D^{m+1}`. -/
def ballOuterCollar (m : ℕ) : Set (ClosedBall (m + 1)) :=
  { y | 2 / 3 < ‖y.1‖ }

private lemma ballBoundary_subset_ballOuterCollar (m : ℕ) :
    ballBoundary m ⊆ ballOuterCollar m := by
  intro y hy
  change 2 / 3 < ‖y.1‖
  have hy' : ‖y.1‖ = 1 := by
    have h : y.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := hy
    rwa [Metric.mem_sphere, dist_zero_right] at h
  linarith

private noncomputable def collarRadialFactor (s : ℝ) : ℝ :=
  1 / max s (1 / 2)

private lemma collarRadialFactor_pos (s : ℝ) : 0 < collarRadialFactor s :=
  div_pos one_pos (lt_of_lt_of_le (by norm_num) (le_max_right s _))

private lemma collarRadialFactor_mul_eq_one {s : ℝ} (hs : (1 / 2 : ℝ) ≤ s) :
    collarRadialFactor s * s = 1 := by
  unfold collarRadialFactor
  rw [max_eq_left hs, one_div_mul_cancel (by linarith)]

private lemma continuous_collarRadialFactor : Continuous collarRadialFactor :=
  continuous_const.div (continuous_id.max continuous_const) fun s =>
    ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right s _))

private lemma ballOuterCollar_isDeformRetract (m : ℕ) :
    IsDeformRetract (ballBoundary m) (ballOuterCollar m) := by
  have hAB := ballBoundary_subset_ballOuterCollar m
  let r : C(↥(ballOuterCollar m), ↥(ballBoundary m)) :=
    { toFun := fun y => ⟨⟨collarRadialFactor ‖y.1.1‖ • y.1.1, by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (le_of_lt (collarRadialFactor_pos _)),
          collarRadialFactor_mul_eq_one (by have hy : 2 / 3 < ‖y.1.1‖ := y.2; linarith)]⟩, by
        change collarRadialFactor ‖y.1.1‖ • y.1.1 ∈ Metric.sphere 0 1
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (le_of_lt (collarRadialFactor_pos _)),
          collarRadialFactor_mul_eq_one (by have hy : 2 / 3 < ‖y.1.1‖ := y.2; linarith)]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact (continuous_collarRadialFactor.comp
          (continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val))).smul
            (continuous_subtype_val.comp continuous_subtype_val) }
  refine ⟨hAB, r, ?_, ⟨?_⟩⟩
  · intro y
    apply Subtype.ext; apply Subtype.ext
    have hy : ‖y.1.1‖ = 1 := by
      have h : y.1.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := y.2
      rwa [Metric.mem_sphere, dist_zero_right] at h
    change collarRadialFactor ‖y.1.1‖ • y.1.1 = y.1.1
    rw [hy]
    have h1 : collarRadialFactor 1 = 1 := by unfold collarRadialFactor; norm_num
    rw [h1, one_smul]
  · refine
      { toFun := fun q =>
          let s : ℝ := (1 - (q.1 : ℝ)) * collarRadialFactor ‖q.2.1.1‖ + (q.1 : ℝ)
          ⟨⟨s • q.2.1.1, by
            have hy : 2 / 3 < ‖q.2.1.1‖ := q.2.2
            have hy1 := closedBall_norm_le_one q.2.1
            have ht0 := q.1.2.1; have ht1 := q.1.2.2
            have hs0 : 0 ≤ s := add_nonneg
              (mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt (collarRadialFactor_pos _))) ht0
            have hrf := collarRadialFactor_mul_eq_one (show (1 / 2 : ℝ) ≤ ‖q.2.1.1‖ by linarith)
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg hs0]
            have heq : s * ‖q.2.1.1‖ = (1 - (q.1 : ℝ)) * (collarRadialFactor ‖q.2.1.1‖ * ‖q.2.1.1‖) +
                (q.1 : ℝ) * ‖q.2.1.1‖ := by dsimp [s]; ring
            rw [heq, hrf, mul_one]; nlinarith⟩, by
            have hy : 2 / 3 < ‖q.2.1.1‖ := q.2.2
            have ht0 := q.1.2.1; have ht1 := q.1.2.2
            have hs0 : 0 ≤ s := add_nonneg
              (mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt (collarRadialFactor_pos _))) ht0
            have hrf := collarRadialFactor_mul_eq_one (show (1 / 2 : ℝ) ≤ ‖q.2.1.1‖ by linarith)
            change 2 / 3 < ‖s • q.2.1.1‖
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
            have heq : s * ‖q.2.1.1‖ = (1 - (q.1 : ℝ)) * (collarRadialFactor ‖q.2.1.1‖ * ‖q.2.1.1‖) +
                (q.1 : ℝ) * ‖q.2.1.1‖ := by dsimp [s]; ring
            rw [heq, hrf, mul_one]
            rcases eq_or_lt_of_le ht0 with h0 | h0
            · rw [← h0]; norm_num
            · nlinarith⟩
        continuous_toFun := by
          have ht : Continuous (fun q : unitInterval × ↥(ballOuterCollar m) => (q.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have hx : Continuous (fun q : unitInterval × ↥(ballOuterCollar m) => q.2.1.1) :=
            continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
          have hs : Continuous (fun q : unitInterval × ↥(ballOuterCollar m) =>
              (1 - (q.1 : ℝ)) * collarRadialFactor ‖q.2.1.1‖ + (q.1 : ℝ)) :=
            ((continuous_const.sub ht).mul (continuous_collarRadialFactor.comp hx.norm)).add ht
          exact (hs.smul hx).subtype_mk _ |>.subtype_mk _
        map_zero_left := fun y => by
          apply Subtype.ext; apply Subtype.ext
          change ((1 - (0 : ℝ)) * collarRadialFactor ‖y.1.1‖ + 0) • y.1.1 =
            collarRadialFactor ‖y.1.1‖ • y.1.1
          simp
        map_one_left := fun y => by
          apply Subtype.ext; apply Subtype.ext
          change ((1 - (1 : ℝ)) * collarRadialFactor ‖y.1.1‖ + 1) • y.1.1 = y.1.1
          simp }

lemma thickenMap_eq_relCohomologyMap {X : Type} [TopologicalSpace X] {A B : Set X}
    (hAB : A ⊆ B) (k : ℕ) :
    thickenMap hAB k = relCohomologyMap (ContinuousMap.id X) hAB k := by
  cases k with
  | zero =>
    apply LinearMap.ext; intro φ; apply Subtype.ext; apply Subtype.ext; ext σ; rfl
  | succ k =>
    apply Submodule.linearMap_qext
    apply LinearMap.ext; intro φ
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1

lemma mapsTo_diskToSuspLower_bdry (m : ℕ) :
    Set.MapsTo (diskToSuspLower m) (ballBoundary m) (suspOpenUpper (Sphere m)) := by
  intro y hy
  change 1 / 3 < suspHeight (diskToSuspLower m y)
  rw [suspHeight_diskToSuspLower]
  have hy' : ‖y.1‖ = 1 := by
    have h : y.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := hy
    rwa [Metric.mem_sphere, dist_zero_right] at h
  rw [hy']; norm_num

lemma mapsTo_diskToSuspUpper_bdry (m : ℕ) :
    Set.MapsTo (diskToSuspUpper m) (ballBoundary m) (suspOpenLower (Sphere m)) := by
  intro y hy
  change suspHeight (diskToSuspUpper m y) < 2 / 3
  rw [suspHeight_diskToSuspUpper]
  have hy' : ‖y.1‖ = 1 := by
    have h : y.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := hy
    rwa [Metric.mem_sphere, dist_zero_right] at h
  rw [hy']; norm_num

/-- `diskToSuspLower : (D^{m+1}, ∂D^{m+1}) → (Σ S^m, suspOpenUpper)` induces an injective map
on relative cohomology in every degree `k`. -/
theorem relCohomologyMap_diskToSuspLower_injective (m k : ℕ) :
    Function.Injective
      (relCohomologyMap (diskToSuspLower m) (mapsTo_diskToSuspLower_bdry m) k) := by
  let U : Set (Suspension (Sphere m)) := { z | 1 / 2 < suspHeight z }
  let A : Set (Suspension (Sphere m)) := suspOpenUpper (Sphere m)
  have hcl : closure U ⊆ interior A := by
    have hclosed : IsClosed { z : Suspension (Sphere m) | 1 / 2 ≤ suspHeight z } :=
      isClosed_le continuous_const suspHeight.continuous
    have hsub : U ⊆ { z : Suspension (Sphere m) | 1 / 2 ≤ suspHeight z } :=
      fun _ hz => show (1 / 2 : ℝ) ≤ suspHeight _ from le_of_lt hz
    calc closure U ⊆ { z : Suspension (Sphere m) | 1 / 2 ≤ suspHeight z } :=
          closure_minimal hsub hclosed
      _ ⊆ A := fun _ hz => by change 1 / 3 < suspHeight _; linarith [show (1 / 2 : ℝ) ≤ suspHeight _ from hz]
      _ = interior A := (isOpen_suspOpenUpper _).interior_eq.symm
  -- Step 1: Excision H^k(Σ, A) ≃ H^k(Σ \ U, A \ U)
  have hexc := HopfInvariantOne.Impl.Cohomology.Excision.bundle.excision U A hcl k
  -- Step 2: Homeomorphism of pairs (D^{m+1}, ballOuterCollar) ≃ (Σ \ U, A \ U)
  let g : C(ClosedBall (m + 1), ↥(Uᶜ : Set (Suspension (Sphere m)))) :=
    ⟨fun y => ⟨diskToSuspLower m y, by
      change ¬ (1 / 2 < suspHeight (diskToSuspLower m y))
      rw [suspHeight_diskToSuspLower]
      have hle := closedBall_norm_le_one y
      linarith⟩, by
      exact Continuous.subtype_mk (diskToSuspLower m).continuous _⟩
  let ginv : C(↥(Uᶜ : Set (Suspension (Sphere m))), ClosedBall (m + 1)) :=
    (suspToDisk m).comp (subtypeIncl (Uᶜ : Set (Suspension (Sphere m))))
  have hg_maps : Set.MapsTo g (ballOuterCollar m)
      { x : ↥(Uᶜ : Set (Suspension (Sphere m))) | (x : Suspension (Sphere m)) ∈ A } := by
    intro y hy
    change 1 / 3 < suspHeight (diskToSuspLower m y)
    rw [suspHeight_diskToSuspLower]
    have hy' : 2 / 3 < ‖y.1‖ := hy
    linarith
  have hginv_maps : Set.MapsTo ginv
      { x : ↥(Uᶜ : Set (Suspension (Sphere m))) | (x : Suspension (Sphere m)) ∈ A }
      (ballOuterCollar m) := by
    intro x hx
    change 2 / 3 < ‖(suspToDisk m x.1).1‖
    have hxU : suspHeight x.1 ≤ 1 / 2 := not_lt.mp x.2
    have hback := diskToSuspLower_suspToDisk m hxU
    have hht : suspHeight (diskToSuspLower m (suspToDisk m x.1)) = suspHeight x.1 :=
      congrArg suspHeight hback
    rw [suspHeight_diskToSuspLower] at hht
    have hxA : 1 / 3 < suspHeight x.1 := hx
    linarith
  have hgginv : g.comp ginv = ContinuousMap.id _ := by
    ext x
    change diskToSuspLower m (suspToDisk m x.1) = x.1
    exact diskToSuspLower_suspToDisk m (not_lt.mp x.2)
  have hg_inj : Function.Injective (relCohomologyMap g hg_maps k) := by
    intro α β hαβ
    have h1 := congrArg (relCohomologyMap ginv hginv_maps k) hαβ
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relCohomologyMap_comp,
      relCohomologyMap_congr hgginv _ (fun _ hx => hx) k, relCohomologyMap_id] at h1
    exact h1
  -- Step 3: Thickening H^k(D^{m+1}, ballOuterCollar) → H^k(D^{m+1}, ballBoundary) is injective
  have hCB : CohoInclBijective (ballBoundary m) (ballOuterCollar m) :=
    CohoInclBijective.of_deformRetract (ballOuterCollar_isDeformRetract m)
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
  have hsub0 : ∀ a b : RelSingCohomology ↥(ballOuterCollar m)
      (subOf (ballBoundary m) (ballOuterCollar m)) 0, a = b :=
    relCohomology_subOf_eq hCB HopfInvariantOne.Impl.Cohomology.PairLES.bundle 0
  have hsubS : ∀ j : ℕ, ∀ a b : RelSingCohomology ↥(ballOuterCollar m)
      (subOf (ballBoundary m) (ballOuterCollar m)) (j + 1), a = b :=
    fun j => relCohomology_subOf_eq hCB HopfInvariantOne.Impl.Cohomology.PairLES.bundle (j + 1)
  have hthick_inj : Function.Injective
      (relCohomologyMap (ContinuousMap.id (ClosedBall (m + 1)))
        (ballBoundary_subset_ballOuterCollar m) k) := by
    rw [← thickenMap_eq_relCohomologyMap]
    exact thickenMap_injective (ballBoundary_subset_ballOuterCollar m) hsub0 hsubS k
  -- Combine Steps 1, 2, 3
  have hcomp_eq :
      relCohomologyMap (diskToSuspLower m) (mapsTo_diskToSuspLower_bdry m) k =
        (relCohomologyMap (ContinuousMap.id (ClosedBall (m + 1)))
            (ballBoundary_subset_ballOuterCollar m) k).comp
          ((relCohomologyMap g hg_maps k).comp
            (relCohomologyMap (subtypeIncl (Uᶜ : Set (Suspension (Sphere m))))
              (fun _ hx => hx) k)) := by
    rw [← relCohomologyMap_comp, ← relCohomologyMap_comp]
    rfl
  rw [hcomp_eq]
  exact hthick_inj.comp (hg_inj.comp hexc.1)

/-- `diskToSuspUpper : (D^{m+1}, ∂D^{m+1}) → (Σ S^m, suspOpenLower)` induces an injective map
on relative cohomology in every degree `k`. -/
theorem relCohomologyMap_diskToSuspUpper_injective (m k : ℕ) :
    Function.Injective
      (relCohomologyMap (diskToSuspUpper m) (mapsTo_diskToSuspUpper_bdry m) k) := by
  let r : C(Suspension (Sphere m), Suspension (Sphere m)) := suspReflect (Sphere m)
  have hr1 : Set.MapsTo r (suspOpenUpper (Sphere m)) (suspOpenLower (Sphere m)) := by
    intro z hz
    change suspHeight (suspReflect (Sphere m) z) < 2 / 3
    rw [suspHeight_suspReflect]
    have hz' : 1 / 3 < suspHeight z := hz
    linarith
  have hr2 : Set.MapsTo r (suspOpenLower (Sphere m)) (suspOpenUpper (Sphere m)) := by
    intro z hz
    change 1 / 3 < suspHeight (suspReflect (Sphere m) z)
    rw [suspHeight_suspReflect]
    have hz' : suspHeight z < 2 / 3 := hz
    linarith
  have hrr : r.comp r = ContinuousMap.id _ := by
    ext z; exact (suspReflect (Sphere m)).apply_symm_apply z
  have hr_inj : Function.Injective (relCohomologyMap r hr1 k) := by
    intro α β hαβ
    have h1 := congrArg (relCohomologyMap r hr2 k) hαβ
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relCohomologyMap_comp,
      relCohomologyMap_congr hrr _ (fun _ hx => hx) k, relCohomologyMap_id] at h1
    exact h1
  have hcomp :
      relCohomologyMap (diskToSuspUpper m) (mapsTo_diskToSuspUpper_bdry m) k =
        (relCohomologyMap (diskToSuspLower m) (mapsTo_diskToSuspLower_bdry m) k).comp
          (relCohomologyMap r hr1 k) := by
    rw [← relCohomologyMap_comp]
    rfl
  rw [hcomp]
  exact (relCohomologyMap_diskToSuspLower_injective m k).comp hr_inj

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad
