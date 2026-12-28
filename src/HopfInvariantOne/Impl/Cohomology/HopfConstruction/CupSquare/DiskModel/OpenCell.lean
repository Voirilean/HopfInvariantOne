import Mathlib.Topology.Homeomorph
import HopfInvariantOne.Specs.HopfConstructionAux
import HopfInvariantOne.Specs.HopfCupSquareAux

/-!
# The open cell of a mapping cone

For an attaching map `f : S^p → Y` let `M_f = Y ∪_f D^{p+1}` be its mapping cone
(`MappingCone f`, a quotient of `D^{p+1} ⊕ Y`).  The *open cell*
`int(D^{p+1}) ⊂ M_f` is the complement of the bottom cell `Y ⊂ M_f`
(the image of `mappingConeInr f`), and the characteristic map `mappingConeInl f`
restricts to a homeomorphism `int(D^{p+1}) ≅ M_f \ Y`.

We record this through a continuous section `openCellSection f` of `mappingConeInl f`
over the complement of the bottom cell:

* `openCellSection f y ∈ int(D^{p+1})` for `y ∉ bottomCell f`;
* `Quot.mk _ (Sum.inl (openCellSection f y)) = y` (a right inverse);
* `openCellSection f (Quot.mk _ (Sum.inl z)) = z` for `‖z‖ < 1` (a left inverse).

The construction is purely topological: it does not use any property of `f` except that
`M_f` is the quotient of `D^{p+1} ⊕ Y` by the gluing relation.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.DiskModel.OpenCell

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfCupSquareAux

variable {p : ℕ} {Y : Type*} [TopologicalSpace Y] (f : C(Sphere p, Y))

/-! ### The open cell as a subset of the disk and of the cone -/

/-- The interior of the closed disk `D^{p+1}`. -/
def openDisk (p : ℕ) : Set (ClosedBall (p + 1)) :=
  {z | (z : EuclideanSpace ℝ (Fin (p + 1))) ∈ Metric.ball 0 1}

lemma mem_openDisk_iff {p : ℕ} {z : ClosedBall (p + 1)} :
    z ∈ openDisk p ↔ ‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖ < 1 := by
  simp [openDisk, Metric.mem_ball, dist_zero_right]

lemma isOpen_openDisk (p : ℕ) : IsOpen (openDisk p) :=
  (Metric.isOpen_ball : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin (p + 1))) 1)).preimage
    continuous_subtype_val

/-- The open cell of `M_f`: image of `int(D^{p+1})` under the quotient map. -/
def openCell : Set (MappingCone f) :=
  Quot.mk (MappingConeRel f) '' (Sum.inl '' openDisk p)

lemma mem_openCell_iff {y : MappingCone f} :
    y ∈ openCell f ↔ ∃ z ∈ openDisk p, Quot.mk (MappingConeRel f) (Sum.inl z) = y := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hw
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Sum.inl z, ⟨z, hz, rfl⟩, rfl⟩

/-! ### A test function distinguishing the open cell -/

/-- `coneRep` records the interior disk point represented by a point of `D^{p+1} ⊕ Y`. -/
noncomputable def coneRep {p : ℕ} {Y : Type*} :
    ClosedBall (p + 1) ⊕ Y → Option (EuclideanSpace ℝ (Fin (p + 1)))
  | Sum.inl z =>
      if ‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖ < 1 then
        some (z : EuclideanSpace ℝ (Fin (p + 1))) else none
  | Sum.inr _ => none

lemma norm_sphereToClosedBall (x : Sphere p) :
    ‖((sphereToClosedBall p x : ClosedBall (p + 1)) : EuclideanSpace ℝ (Fin (p + 1)))‖ = 1 := by
  have h := x.2
  rw [Metric.mem_sphere, dist_zero_right] at h
  exact h

lemma coneRep_rel : ∀ a b, MappingConeRel f a b → coneRep a = coneRep b := by
  intro a b h
  cases h with
  | glue x =>
    have h1 : ¬ ‖((sphereToClosedBall p x : ClosedBall (p + 1)) :
        EuclideanSpace ℝ (Fin (p + 1)))‖ < 1 := by
      rw [norm_sphereToClosedBall]
      norm_num
    simp only [coneRep, if_neg h1]

/-- The lift of `coneRep` to the mapping cone. -/
noncomputable def coneLift : MappingCone f → Option (EuclideanSpace ℝ (Fin (p + 1))) :=
  Quot.lift coneRep (coneRep_rel f)

@[simp] lemma coneLift_mk (w : ClosedBall (p + 1) ⊕ Y) :
    coneLift f (Quot.mk (MappingConeRel f) w) = coneRep w := rfl

lemma coneLift_mk_inl {z : ClosedBall (p + 1)} (hz : z ∈ openDisk p) :
    coneLift f (Quot.mk (MappingConeRel f) (Sum.inl z)) =
      some (z : EuclideanSpace ℝ (Fin (p + 1))) := by
  rw [coneLift_mk]
  simp only [coneRep, if_pos (mem_openDisk_iff.mp hz)]

/-- Points of the open disk are alone in their equivalence class. -/
lemma eq_inl_of_mk_eq {z : ClosedBall (p + 1)} (hz : z ∈ openDisk p) {w : ClosedBall (p + 1) ⊕ Y}
    (h : Quot.mk (MappingConeRel f) (Sum.inl z) = Quot.mk (MappingConeRel f) w) :
    w = Sum.inl z := by
  have hlift : coneLift f (Quot.mk (MappingConeRel f) (Sum.inl z)) =
      coneLift f (Quot.mk (MappingConeRel f) w) := by rw [h]
  rw [coneLift_mk_inl f hz, coneLift_mk] at hlift
  cases w with
  | inl z' =>
    by_cases hz' : z' ∈ openDisk p
    · have hz'lt : ‖(z' : EuclideanSpace ℝ (Fin (p + 1)))‖ < 1 := mem_openDisk_iff.mp hz'
      simp only [coneRep, if_pos hz'lt] at hlift
      exact congrArg Sum.inl (Subtype.ext (Option.some.inj hlift).symm)
    · have hz'ge : ¬ ‖(z' : EuclideanSpace ℝ (Fin (p + 1)))‖ < 1 :=
        fun hc => hz' (mem_openDisk_iff.mpr hc)
      simp only [coneRep, if_neg hz'ge] at hlift
      exact absurd hlift (by simp)
  | inr y =>
    simp only [coneRep] at hlift
    exact absurd hlift (by simp)

/-- Interior disk points are not identified with bottom-cell points. -/
lemma mk_inl_ne_mk_inr {z : ClosedBall (p + 1)} (hz : z ∈ openDisk p) (y : Y) :
    Quot.mk (MappingConeRel f) (Sum.inl z) ≠ Quot.mk (MappingConeRel f) (Sum.inr y) := by
  intro h
  have := eq_inl_of_mk_eq f hz h
  exact absurd this (by simp)

lemma mk_inl_ne_inr {z : ClosedBall (p + 1)} (hz : z ∈ openDisk p) {y : MappingCone f}
    (hy : y ∈ Set.range (mappingConeInr f)) : Quot.mk (MappingConeRel f) (Sum.inl z) ≠ y := by
  obtain ⟨y₀, hy₀⟩ := hy
  intro h
  exact mk_inl_ne_mk_inr f hz y₀ (h.trans hy₀.symm)

/-! ### Openness of the images of open subsets of the open disk -/

lemma preimage_mk_inl_image {W : Set (ClosedBall (p + 1))} (hWsub : W ⊆ openDisk p) :
    Quot.mk (MappingConeRel f) ⁻¹' (Quot.mk (MappingConeRel f) '' (Sum.inl '' W)) =
      Sum.inl '' W := by
  ext w
  constructor
  · intro hw
    obtain ⟨w', ⟨z, hz, rfl⟩, hw'⟩ := hw
    have : w = Sum.inl z := eq_inl_of_mk_eq f (hWsub hz) hw' 
    exact ⟨z, hz, this.symm⟩
  · intro hw
    obtain ⟨z, hz, rfl⟩ := hw
    exact ⟨Sum.inl z, ⟨z, hz, rfl⟩, rfl⟩

/-- Images of open subsets of the open disk under the quotient map are open. -/
lemma isOpen_mk_inl_image {W : Set (ClosedBall (p + 1))} (hW : IsOpen W) (hWsub : W ⊆ openDisk p) :
    IsOpen (Quot.mk (MappingConeRel f) '' (Sum.inl '' W)) := by
  rw [isOpen_coinduced (f := Quot.mk (MappingConeRel f)), preimage_mk_inl_image f hWsub]
  exact isOpenMap_inl W hW

lemma isOpen_openCell : IsOpen (openCell f) :=
  isOpen_mk_inl_image f (isOpen_openDisk p) (fun _ h => h)

/-- Every point of `M_f` outside the bottom cell comes from the open disk. -/
lemma exists_mk_inl_of_not_mem_bottomCell {y : MappingCone f}
    (hy : y ∉ Set.range (mappingConeInr f)) :
    ∃ z ∈ openDisk p, Quot.mk (MappingConeRel f) (Sum.inl z) = y := by
  obtain ⟨w, hw⟩ := Quot.exists_rep y
  cases w with
  | inr y₀ =>
    exact absurd (Set.mem_range.mpr ⟨y₀, hw⟩) hy
  | inl z =>
    by_cases hz : z ∈ openDisk p
    · exact ⟨z, hz, hw⟩
    · have hnorm : ‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖ = 1 := by
        have hle : ‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖ ≤ 1 := by
          have h := z.2
          rw [Metric.mem_closedBall] at h
          simpa [dist_zero_right] using h
        have hlt : ¬ ‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖ < 1 :=
          fun hc => hz (mem_openDisk_iff.mpr hc)
        linarith
      have hmem : (z : EuclideanSpace ℝ (Fin (p + 1))) ∈ Metric.sphere 0 1 := by
        rw [Metric.mem_sphere, dist_zero_right, hnorm]
      have hzs : sphereToClosedBall p ⟨(z : EuclideanSpace ℝ (Fin (p + 1))), hmem⟩ = z :=
        Subtype.ext rfl
      have hglue : Quot.mk (MappingConeRel f) (Sum.inl z) = mappingConeInr f (f ⟨_, hmem⟩) := by
        have := Quot.sound (MappingConeRel.glue (f := f) ⟨_, hmem⟩)
        rw [hzs] at this
        exact this
      exact absurd (Set.mem_range.mpr ⟨f ⟨_, hmem⟩, hglue.symm.trans hw⟩) hy

/-- The open cell is exactly the complement of the bottom cell. -/
lemma compl_bottomCell : (Set.range (mappingConeInr f))ᶜ = openCell f := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, hzy⟩ := exists_mk_inl_of_not_mem_bottomCell f hy
    exact (mem_openCell_iff f).mpr ⟨z, hz, hzy⟩
  · intro hy
    obtain ⟨z, hz, hzy⟩ := (mem_openCell_iff f).mp hy
    rintro ⟨y₀, hy₀⟩
    exact mk_inl_ne_mk_inr f hz y₀ (hzy.trans hy₀.symm)

lemma mem_openCell_of_not_mem {y : MappingCone f} (hy : y ∉ Set.range (mappingConeInr f)) :
    y ∈ openCell f := by
  rw [← compl_bottomCell f]
  exact hy

/-! ### The continuous section over the open cell -/

/-- The representative of a point of `M_f` in the open disk (`0` as junk value elsewhere). -/
noncomputable def coneSec : MappingCone f → EuclideanSpace ℝ (Fin (p + 1)) :=
  fun y => (coneLift f y).getD 0

lemma coneSec_mk_inl {z : ClosedBall (p + 1)} (hz : z ∈ openDisk p) :
    coneSec f (Quot.mk (MappingConeRel f) (Sum.inl z)) = z := by
  unfold coneSec
  rw [coneLift_mk_inl f hz]
  rfl

lemma preimage_coneSec_inter_openCell (V : Set (EuclideanSpace ℝ (Fin (p + 1)))) :
    openCell f ∩ coneSec f ⁻¹' V =
      Quot.mk (MappingConeRel f) '' (Sum.inl '' (openDisk p ∩ Subtype.val ⁻¹' V)) := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, hzy⟩ := (mem_openCell_iff f).mp hy.1
    have hzV : (z : EuclideanSpace ℝ (Fin (p + 1))) ∈ V := by
      have : coneSec f y ∈ V := hy.2
      rwa [← hzy, coneSec_mk_inl f hz] at this
    exact ⟨Sum.inl z, ⟨z, ⟨hz, hzV⟩, rfl⟩, hzy⟩
  · intro hy
    obtain ⟨w, ⟨z, ⟨hz, hzV⟩, rfl⟩, hwy⟩ := hy
    have hzy : Quot.mk (MappingConeRel f) (Sum.inl z) = y := hwy
    refine ⟨(mem_openCell_iff f).mpr ⟨z, hz, hzy⟩, ?_⟩
    show coneSec f y ∈ V
    rw [← hzy, coneSec_mk_inl f hz]
    exact hzV

lemma continuousOn_coneSec : ContinuousOn (coneSec f) (openCell f) := by
  rw [continuousOn_open_iff (isOpen_openCell f)]
  intro V hV
  rw [preimage_coneSec_inter_openCell f V]
  refine isOpen_mk_inl_image f ?_ ?_
  · exact (isOpen_openDisk p).inter (hV.preimage continuous_subtype_val)
  · exact fun _ h => h.1

/-- The continuous section of the characteristic map over the complement of the bottom cell. -/
noncomputable def openCellSection :
    C({ y : MappingCone f // y ∉ Set.range (mappingConeInr f) }, ClosedBall (p + 1)) where
  toFun y := ⟨coneSec f y, by
    obtain ⟨z, hz, hzy⟩ := (mem_openCell_iff f).mp (mem_openCell_of_not_mem f y.2)
    have h1 : coneSec f (y : MappingCone f) = z := by rw [← hzy]; exact coneSec_mk_inl f hz
    show coneSec f (y : MappingCone f) ∈ Metric.closedBall 0 1
    rw [h1, Metric.mem_closedBall, dist_zero_right]
    exact le_of_lt (mem_openDisk_iff.mp hz)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hcont : ContinuousOn (coneSec f ∘ Subtype.val :
        { y : MappingCone f // y ∉ Set.range (mappingConeInr f) } → _) Set.univ :=
      continuousOn_coneSec f |>.comp continuous_subtype_val.continuousOn
        (fun y _ => mem_openCell_of_not_mem f y.2)
    rwa [← continuous_iff_continuousOn_univ] at hcont

lemma openCellSection_coe (y : { y : MappingCone f // y ∉ Set.range (mappingConeInr f) }) :
    (openCellSection f y : EuclideanSpace ℝ (Fin (p + 1))) = coneSec f (y : MappingCone f) := rfl

lemma openCellSection_mem (y : { y : MappingCone f // y ∉ Set.range (mappingConeInr f) }) :
    openCellSection f y ∈ openDisk p := by
  rw [mem_openDisk_iff, openCellSection_coe]
  obtain ⟨z, hz, hzy⟩ := (mem_openCell_iff f).mp (mem_openCell_of_not_mem f y.2)
  have h1 : coneSec f (y : MappingCone f) = z := by rw [← hzy]; exact coneSec_mk_inl f hz
  rw [h1]
  exact mem_openDisk_iff.mp hz

/-- `openCellSection` is a right inverse of the characteristic map. -/
lemma mk_inl_openCellSection (y : { y : MappingCone f // y ∉ Set.range (mappingConeInr f) }) :
    Quot.mk (MappingConeRel f) (Sum.inl (openCellSection f y)) = (y : MappingCone f) := by
  obtain ⟨z, hz, hzy⟩ := (mem_openCell_iff f).mp (mem_openCell_of_not_mem f y.2)
  have h1 : coneSec f (y : MappingCone f) = z := by rw [← hzy]; exact coneSec_mk_inl f hz
  have h2 : openCellSection f y = z := Subtype.ext (by rw [openCellSection_coe, h1])
  rw [h2, hzy]

/-- `openCellSection` is a left inverse of the characteristic map on the open disk. -/
lemma openCellSection_mk_inl {z : ClosedBall (p + 1)} (hz : z ∈ openDisk p) :
    openCellSection f ⟨Quot.mk (MappingConeRel f) (Sum.inl z), fun hy => mk_inl_ne_inr f hz hy rfl⟩ = z := by
  apply Subtype.ext
  rw [openCellSection_coe]
  exact coneSec_mk_inl f hz

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.DiskModel.OpenCell
