import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import HopfInvariantOne.Specs.HopfCupSquareAux
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.Excision.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad.SuspOpen

/-!
# Open Triad Neighborhoods `B₁, B₂ ⊆ MappingCone f`

Thickens any open subset `V ⊆ Sphere (m + 1)` into an open radial collar neighborhood
`coneOpenThicken f V ⊆ MappingCone f` that strong-deformation-retracts onto
`mappingConeInr f '' V`. Applying this to the two open suspension hemispheres
`V₁ = e₂ '' suspOpenLower` and `V₂ = e₂ '' suspOpenUpper` produces open contractible
neighborhoods `B₁, B₂` whose union `B₁ ∪ B₂` strong-deformation-retracts onto
`bottomCell f ≃ₜ Sphere (m + 1)`, making `relToAbsMap (MappingCone f) (B₁ ∪ B₂) ((m+1)+(m+1))`
injective.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.HopfCupSquareAux
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Impl.Cohomology.SphereCoho

/-! ### Equivalence relation characterization of `MappingCone f` -/

private def mcEquivRel {p : ℕ} {Y : Type*} [TopologicalSpace Y] (f : C(Sphere p, Y)) :
    ClosedBall (p + 1) ⊕ Y → ClosedBall (p + 1) ⊕ Y → Prop
  | Sum.inr y₁, Sum.inr y₂ => y₁ = y₂
  | Sum.inl x, Sum.inr y => ∃ s : Sphere p, sphereToClosedBall p s = x ∧ f s = y
  | Sum.inr y, Sum.inl x => ∃ s : Sphere p, sphereToClosedBall p s = x ∧ f s = y
  | Sum.inl x₁, Sum.inl x₂ =>
      x₁ = x₂ ∨ ∃ s₁ s₂ : Sphere p,
        sphereToClosedBall p s₁ = x₁ ∧ sphereToClosedBall p s₂ = x₂ ∧ f s₁ = f s₂

private lemma sphereToClosedBall_inj (p : ℕ) : Function.Injective (sphereToClosedBall p) :=
  fun _ _ h => Subtype.ext (congrArg (fun x : ClosedBall (p + 1) => x.1) h)

private lemma mcEquivRel_equiv {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) : Equivalence (mcEquivRel f) where
  refl a := by cases a <;> simp [mcEquivRel]
  symm := by
    intro a b h
    cases a <;> cases b
    · rcases h with rfl | ⟨s₁, s₂, h₁, h₂, hf⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨s₂, s₁, h₂, h₁, hf.symm⟩
    · exact h
    · exact h
    · exact h.symm
  trans := by
    intro a b c hab hbc
    cases a <;> cases b <;> cases c
    · rcases hab with rfl | ⟨s₁, s₂, h₁, h₂, hf₁₂⟩
      · exact hbc
      · rcases hbc with rfl | ⟨s₂', s₃, h₂', h₃, hf₂₃⟩
        · exact Or.inr ⟨s₁, s₂, h₁, h₂, hf₁₂⟩
        · have hs : s₂ = s₂' := sphereToClosedBall_inj p (h₂.trans h₂'.symm)
          exact Or.inr ⟨s₁, s₃, h₁, h₃, hf₁₂.trans (hs ▸ hf₂₃)⟩
    · rcases hab with rfl | ⟨s₁, s₂, h₁, h₂, hf₁₂⟩
      · exact hbc
      · rcases hbc with ⟨s₂', h₂', hf₂'⟩
        have hs : s₂ = s₂' := sphereToClosedBall_inj p (h₂.trans h₂'.symm)
        exact ⟨s₁, h₁, hf₁₂.trans (hs ▸ hf₂')⟩
    · rcases hab with ⟨s₁, h₁, hf₁⟩
      rcases hbc with ⟨s₂, h₂, hf₂⟩
      exact Or.inr ⟨s₁, s₂, h₁, h₂, hf₁.trans hf₂.symm⟩
    · rcases hab with ⟨s₁, h₁, hf₁⟩
      rw [← hbc]
      exact ⟨s₁, h₁, hf₁⟩
    · rcases hab with ⟨s₁, h₁, hf₁⟩
      rcases hbc with rfl | ⟨s₁', s₂, h₁', h₂, hf₁₂⟩
      · exact ⟨s₁, h₁, hf₁⟩
      · have hs : s₁ = s₁' := sphereToClosedBall_inj p (h₁.trans h₁'.symm)
        exact ⟨s₂, h₂, (hf₁.symm.trans (hs ▸ hf₁₂)).symm⟩
    · rcases hab with ⟨s₁, h₁, hf₁⟩
      rcases hbc with ⟨s₂, h₂, hf₂⟩
      have hs : s₁ = s₂ := sphereToClosedBall_inj p (h₁.trans h₂.symm)
      exact hf₁.symm.trans (hs ▸ hf₂)
    · rw [hab]; exact hbc
    · exact hab.trans hbc

private lemma quot_mk_eq_iff_mcEquivRel {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) (a b : ClosedBall (p + 1) ⊕ Y) :
    Quot.mk (MappingConeRel f) a = Quot.mk (MappingConeRel f) b ↔ mcEquivRel f a b := by
  constructor
  · intro h
    let S : Setoid (ClosedBall (p + 1) ⊕ Y) := ⟨mcEquivRel f, mcEquivRel_equiv f⟩
    let q : MappingCone f → Quotient S := Quot.lift (Quotient.mk S) (by
      intro x y hrel
      cases hrel with
      | glue s => exact Quotient.sound ⟨s, rfl, rfl⟩)
    exact Quotient.exact (congrArg q h)
  · intro h
    cases a <;> cases b
    · rcases h with rfl | ⟨s₁, s₂, h₁, h₂, hf⟩
      · rfl
      · rw [← h₁, ← h₂]
        exact (Quot.sound (MappingConeRel.glue s₁)).trans
          (hf ▸ (Quot.sound (MappingConeRel.glue s₂)).symm)
    · rcases h with ⟨s, hs, hf⟩
      rw [← hs, ← hf]
      exact Quot.sound (MappingConeRel.glue s)
    · rcases h with ⟨s, hs, hf⟩
      rw [← hs, ← hf]
      exact (Quot.sound (MappingConeRel.glue s)).symm
    · rw [h]

lemma mappingConeInr_inj {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) : Function.Injective (mappingConeInr f) :=
  fun y₁ y₂ h => (quot_mk_eq_iff_mcEquivRel f (Sum.inr y₁) (Sum.inr y₂)).mp h

/-- `mappingConeInr f` is a homeomorphism from any subspace `V ⊆ Y` onto `mappingConeInr f '' V`. -/
noncomputable def mappingConeInrImageHomeo {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) (V : Set Y) : ↥V ≃ₜ ↥(mappingConeInr f '' V) := by
  let e : ↥V ≃ ↥(mappingConeInr f '' V) :=
    Equiv.ofBijective (fun y => ⟨mappingConeInr f y.1, ⟨y.1, y.2, rfl⟩⟩)
      ⟨fun y₁ y₂ h => Subtype.ext (mappingConeInr_inj f (congrArg Subtype.val h)),
       fun ⟨_, y, hyV, hy⟩ => ⟨⟨y, hyV⟩, Subtype.ext hy⟩⟩
  refine
    { toEquiv := e
      continuous_toFun := ((mappingConeInr f).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ?_ }
  rw [continuous_iff_isClosed]
  intro K hK
  -- Express `K` as `Subtype.val ⁻¹' K'` for a closed `K' ⊆ Y`
  rw [isClosed_induced_iff] at hK
  obtain ⟨K', hK'closed, hK'eq⟩ := hK
  have hclosed_img : IsClosed (mappingConeInr f '' K') := by
    rw [← isOpen_compl_iff]
    change IsOpen (Quot.mk (MappingConeRel f) ⁻¹' (mappingConeInr f '' K')ᶜ)
    rw [Set.preimage_compl, isOpen_compl_iff, isClosed_sum_iff]
    constructor
    · have hpre : Sum.inl ⁻¹' (Quot.mk (MappingConeRel f) ⁻¹' (mappingConeInr f '' K')) =
          (sphereToClosedBall p) '' (f ⁻¹' K') := by
        ext x
        simp only [Set.mem_preimage, Set.mem_image, mappingConeInr, ContinuousMap.coe_mk]
        constructor
        · rintro ⟨y, hyK, hyx⟩
          rcases (quot_mk_eq_iff_mcEquivRel f (Sum.inr y) (Sum.inl x)).mp hyx with ⟨s, hs, hfs⟩
          exact ⟨s, hfs.symm ▸ hyK, hs⟩
        · rintro ⟨s, hsK, rfl⟩
          exact ⟨f s, hsK, (Quot.sound (MappingConeRel.glue s)).symm⟩
      rw [hpre]
      have hcomp : CompactSpace (Sphere p) :=
        isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1)
      exact ((hK'closed.preimage f.continuous).isCompact.image
        (sphereToClosedBall p).continuous).isClosed
    · have hpre : Sum.inr ⁻¹' (Quot.mk (MappingConeRel f) ⁻¹' (mappingConeInr f '' K')) = K' := by
        ext y
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨y', hy', h⟩; exact (mappingConeInr_inj f h) ▸ hy'
        · intro hy; exact ⟨y, hy, rfl⟩
      rw [hpre]
      exact hK'closed
  have hpre : e.symm ⁻¹' K = Subtype.val ⁻¹' (mappingConeInr f '' K') := by
    ext ⟨z, y, hyV, rfl⟩
    have hsymm : e.symm ⟨mappingConeInr f y, ⟨y, hyV, rfl⟩⟩ = ⟨y, hyV⟩ :=
      e.symm_apply_apply ⟨y, hyV⟩
    simp only [Set.mem_preimage, hsymm, ← hK'eq, Set.mem_image]
    constructor
    · intro hyK'; exact ⟨y, hyK', rfl⟩
    · rintro ⟨y', hy', h⟩; exact (mappingConeInr_inj f h) ▸ hy'
  change IsClosed (e.symm ⁻¹' K)
  rw [hpre]
  exact hclosed_img.preimage continuous_subtype_val

/-! ### Open radial thickening `coneOpenThicken f V` -/

/-- Total radial projection `D^{p+1} → S^p` (sending `0` to `sphereBase p`). -/
noncomputable def radialProj (p : ℕ) (x : ClosedBall (p + 1)) : Sphere p :=
  if hx : ‖x.1‖ = 0 then
    sphereBase p
  else
    ⟨‖x.1‖⁻¹ • x.1, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hx]⟩

lemma radialProj_sphere (p : ℕ) (s : Sphere p) :
    radialProj p (sphereToClosedBall p s) = s := by
  have hs : ‖(sphereToClosedBall p s).1‖ = 1 := by
    have h := s.2; rwa [Metric.mem_sphere, dist_zero_right] at h
  unfold radialProj
  rw [dif_neg (by rw [hs]; norm_num)]
  apply Subtype.ext
  change ‖(sphereToClosedBall p s).1‖⁻¹ • s.1 = s.1
  rw [hs, inv_one, one_smul]

lemma radialProj_smul_pos (p : ℕ) {c : ℝ} (hc : 0 < c) {x : ClosedBall (p + 1)}
    (hx : ‖x.1‖ ≠ 0) (hmem : c • x.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1) :
    radialProj p ⟨c • x.1, hmem⟩ = radialProj p x := by
  have hcx : ‖c • x.1‖ ≠ 0 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact mul_ne_zero (ne_of_gt hc) hx
  unfold radialProj
  rw [dif_neg hcx, dif_neg hx]
  apply Subtype.ext
  change ‖c • x.1‖⁻¹ • (c • x.1) = ‖x.1‖⁻¹ • x.1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv, smul_smul]
  have hmul : c⁻¹ * ‖x.1‖⁻¹ * c = ‖x.1‖⁻¹ := by
    rw [mul_comm c⁻¹ _, mul_assoc, inv_mul_cancel₀ (ne_of_gt hc), mul_one]
  rw [hmul]

/-- Open radial preimage of `V ⊆ Y` in the collar `{x ∈ D^{p+1} | 1/2 < ‖x‖}`. -/
def diskOpenThicken {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) (V : Set Y) : Set (ClosedBall (p + 1)) :=
  { x | 1 / 2 < ‖x.1‖ ∧ f (radialProj p x) ∈ V }

/-- Open radial thickening of `V ⊆ Y` inside `MappingCone f`. -/
def coneOpenThicken {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) (V : Set Y) : Set (MappingCone f) :=
  mappingConeInl f '' diskOpenThicken f V ∪ mappingConeInr f '' V

lemma isOpen_diskOpenThicken {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) {V : Set Y} (hV : IsOpen V) :
    IsOpen (diskOpenThicken f V) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hgt : 1 / 2 < ‖x.1‖ := hx.1
  have hne : ‖x.1‖ ≠ 0 := by linarith
  have hopen1 : IsOpen { z : ClosedBall (p + 1) | 1 / 2 < ‖z.1‖ } :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
  have hmem1 : { z : ClosedBall (p + 1) | 1 / 2 < ‖z.1‖ } ∈ nhds x := hopen1.mem_nhds hgt
  have hproj_cont : ContinuousAt (radialProj p) x := by
    have h1 : ContinuousAt (fun z : ClosedBall (p + 1) => ‖z.1‖⁻¹ • z.1) x :=
      ((continuous_norm.comp continuous_subtype_val).continuousAt.inv₀ hne).smul
        continuous_subtype_val.continuousAt
    have h2 : ContinuousAt
        (fun z : ClosedBall (p + 1) => (radialProj p z).1) x := by
      refine h1.congr ?_
      filter_upwards [hmem1] with z hz
      have hzne : ‖z.1‖ ≠ 0 := by linarith [show 1 / 2 < ‖z.1‖ from hz]
      simp [radialProj, hzne]
    exact tendsto_subtype_rng.mpr h2
  have hf_cont : ContinuousAt (fun z => f (radialProj p z)) x :=
    f.continuous.continuousAt.comp hproj_cont
  have hmem2 : (fun z => f (radialProj p z)) ⁻¹' V ∈ nhds x :=
    hf_cont.preimage_mem_nhds (hV.mem_nhds hx.2)
  filter_upwards [hmem1, hmem2] with z hz1 hz2
  exact ⟨hz1, hz2⟩

lemma isOpen_coneOpenThicken {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) {V : Set Y} (hV : IsOpen V) :
    IsOpen (coneOpenThicken f V) := by
  change IsOpen (Quot.mk (MappingConeRel f) ⁻¹' coneOpenThicken f V)
  rw [isOpen_sum_iff]
  constructor
  · have hpre : Sum.inl ⁻¹' (Quot.mk (MappingConeRel f) ⁻¹' coneOpenThicken f V) =
        diskOpenThicken f V := by
      ext x
      simp only [Set.mem_preimage, coneOpenThicken, Set.mem_union, Set.mem_image,
        mappingConeInl, mappingConeInr, ContinuousMap.coe_mk]
      constructor
      · rintro (⟨x', hx', hxx'⟩ | ⟨y, hy, hyx⟩)
        · rcases (quot_mk_eq_iff_mcEquivRel f (Sum.inl x') (Sum.inl x)).mp hxx' with
            rfl | ⟨s₁, s₂, hs₁, hs₂, hf⟩
          · exact hx'
          · have hxnorm : ‖x.1‖ = 1 := by
              rw [← hs₂]; have h := s₂.2; rwa [Metric.mem_sphere, dist_zero_right] at h
            refine ⟨by linarith, ?_⟩
            rw [← hs₂, radialProj_sphere, ← hf, ← radialProj_sphere p s₁, hs₁]
            exact hx'.2
        · rcases (quot_mk_eq_iff_mcEquivRel f (Sum.inr y) (Sum.inl x)).mp hyx with ⟨s, hs, hfs⟩
          have hxnorm : ‖x.1‖ = 1 := by
            rw [← hs]; have h := s.2; rwa [Metric.mem_sphere, dist_zero_right] at h
          refine ⟨by linarith, ?_⟩
          rw [← hs, radialProj_sphere, hfs]
          exact hy
      · intro hx
        exact Or.inl ⟨x, hx, rfl⟩
    rw [hpre]
    exact isOpen_diskOpenThicken f hV
  · have hpre : Sum.inr ⁻¹' (Quot.mk (MappingConeRel f) ⁻¹' coneOpenThicken f V) = V := by
      ext y
      simp only [Set.mem_preimage, coneOpenThicken, Set.mem_union, Set.mem_image,
        mappingConeInl, mappingConeInr, ContinuousMap.coe_mk]
      constructor
      · rintro (⟨x, hx, hxy⟩ | ⟨y', hy', hyy'⟩)
        · rcases (quot_mk_eq_iff_mcEquivRel f (Sum.inl x) (Sum.inr y)).mp hxy with ⟨s, hs, hfs⟩
          rw [← hfs, ← radialProj_sphere p s, hs]
          exact hx.2
        · exact (mappingConeInr_inj f hyy') ▸ hy'
      · intro hy
        exact Or.inr ⟨y, hy, rfl⟩
    rw [hpre]
    exact hV

lemma coneOpenThicken_union {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) (V₁ V₂ : Set Y) :
    coneOpenThicken f V₁ ∪ coneOpenThicken f V₂ = coneOpenThicken f (V₁ ∪ V₂) := by
  ext z
  constructor
  · rintro ((⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) | (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩))
    · exact Or.inl ⟨x, ⟨hx.1, Or.inl hx.2⟩, rfl⟩
    · exact Or.inr ⟨y, Or.inl hy, rfl⟩
    · exact Or.inl ⟨x, ⟨hx.1, Or.inr hx.2⟩, rfl⟩
    · exact Or.inr ⟨y, Or.inr hy, rfl⟩
  · rintro (⟨x, ⟨hx1, hx2 | hx2⟩, rfl⟩ | ⟨y, hy | hy, rfl⟩)
    · exact Or.inl (Or.inl ⟨x, ⟨hx1, hx2⟩, rfl⟩)
    · exact Or.inr (Or.inl ⟨x, ⟨hx1, hx2⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨y, hy, rfl⟩)
    · exact Or.inr (Or.inr ⟨y, hy, rfl⟩)

/-! ### Strong deformation retraction `mappingConeInr f '' V ↪ coneOpenThicken f V` -/

private noncomputable def mcRadialFactor (s : ℝ) : ℝ :=
  1 / max s (1 / 2)

private lemma mcRadialFactor_pos (s : ℝ) : 0 < mcRadialFactor s :=
  div_pos one_pos (lt_of_lt_of_le (by norm_num) (le_max_right s _))

private lemma mcRadialFactor_one : mcRadialFactor 1 = 1 := by
  unfold mcRadialFactor; norm_num

private lemma mcRadialFactor_mul_le_one (s : ℝ) : mcRadialFactor s * s ≤ 1 := by
  unfold mcRadialFactor
  have hpos : (0 : ℝ) < max s (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right s _)
  rw [one_div, inv_mul_le_iff₀ hpos, mul_one]
  exact le_max_left s _

private lemma mcRadialFactor_mul_eq_one {s : ℝ} (hs : (1 / 2 : ℝ) ≤ s) :
    mcRadialFactor s * s = 1 := by
  unfold mcRadialFactor
  rw [max_eq_left hs, one_div_mul_cancel (by linarith)]

private lemma continuous_mcRadialFactor : Continuous mcRadialFactor :=
  continuous_const.div (continuous_id.max continuous_const) fun s =>
    ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right s _))

private noncomputable def mcRadialScale (t : unitInterval) (s : ℝ) : ℝ :=
  (1 - (t : ℝ)) * mcRadialFactor s + (t : ℝ)

private lemma mcRadialScale_pos (t : unitInterval) (s : ℝ) : 0 < mcRadialScale t s := by
  unfold mcRadialScale
  have ht0 := t.2.1; have ht1 := t.2.2
  have hf := mcRadialFactor_pos s
  rcases eq_or_lt_of_le ht0 with h0 | h0
  · rw [← h0]; linarith
  · linarith [mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt hf)]

private lemma mcRadialScale_zero (s : ℝ) : mcRadialScale 0 s = mcRadialFactor s := by
  simp [mcRadialScale]

private lemma mcRadialScale_one (s : ℝ) : mcRadialScale 1 s = 1 := by
  simp [mcRadialScale]

private lemma mcRadialScale_at_one (t : unitInterval) : mcRadialScale t 1 = 1 := by
  unfold mcRadialScale; rw [mcRadialFactor_one]; ring

private lemma continuous_mcRadialScale :
    Continuous (fun p : unitInterval × ℝ => mcRadialScale p.1 p.2) :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_mcRadialFactor.comp continuous_snd)).add
    (continuous_subtype_val.comp continuous_fst)

private noncomputable def mcRadialBallMap (d : ℕ) (t : unitInterval) (x : ClosedBall d) :
    ClosedBall d :=
  ⟨mcRadialScale t ‖x.1‖ • x.1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mcRadialScale_pos t ‖x.1‖)]
    have hx : ‖x.1‖ ≤ 1 := by
      have h := x.2; rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hrf := mcRadialFactor_mul_le_one ‖x.1‖
    have ht0 := t.2.1; have ht1 := t.2.2
    have hEq : mcRadialScale t ‖x.1‖ * ‖x.1‖ =
        (1 - (t : ℝ)) * (mcRadialFactor ‖x.1‖ * ‖x.1‖) + (t : ℝ) * ‖x.1‖ := by
      unfold mcRadialScale; ring
    rw [hEq]; nlinarith⟩

private lemma continuous_mcRadialBallMap (d : ℕ) :
    Continuous (fun p : ClosedBall d × unitInterval => mcRadialBallMap d p.2 p.1) := by
  refine Continuous.subtype_mk ?_ _
  have hscale : Continuous (fun p : ClosedBall d × unitInterval => mcRadialScale p.2 ‖p.1.1‖) :=
    continuous_mcRadialScale.comp
      (continuous_snd.prod_mk (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)))
  exact hscale.smul (continuous_subtype_val.comp continuous_fst)

private noncomputable def mcPreHomotopy {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) :
    ClosedBall (p + 1) ⊕ Y → C(unitInterval, MappingCone f)
  | Sum.inl x =>
      ⟨fun t => mappingConeInl f (mcRadialBallMap (p + 1) t x),
        (mappingConeInl f).continuous.comp
          ((continuous_mcRadialBallMap (p + 1)).comp (continuous_const.prod_mk continuous_id))⟩
  | Sum.inr y => ContinuousMap.const unitInterval (mappingConeInr f y)

private noncomputable def mcHomotopyCurried {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) : C(MappingCone f, C(unitInterval, MappingCone f)) where
  toFun := Quot.lift (mcPreHomotopy f) (by
    intro a b hrel
    cases hrel with
    | glue s =>
      ext t
      have hs : ‖(sphereToClosedBall p s).1‖ = 1 := by
        have h := s.2; rwa [Metric.mem_sphere, dist_zero_right] at h
      have hball : mcRadialBallMap (p + 1) t (sphereToClosedBall p s) =
          sphereToClosedBall p s := by
        apply Subtype.ext
        change mcRadialScale t ‖(sphereToClosedBall p s).1‖ • (sphereToClosedBall p s).1 = _
        rw [hs, mcRadialScale_at_one, one_smul]
      change mappingConeInl f (mcRadialBallMap (p + 1) t (sphereToClosedBall p s)) =
        mappingConeInr f (f s)
      rw [hball]
      exact Quot.sound (MappingConeRel.glue s))
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    rw [continuous_sum_dom]
    constructor
    · exact ContinuousMap.continuous_of_continuous_uncurry _
        ((mappingConeInl f).continuous.comp (continuous_mcRadialBallMap (p + 1)))
    · exact ContinuousMap.continuous_of_continuous_uncurry _
        ((mappingConeInr f).continuous.comp continuous_fst)

private noncomputable def mcHomotopyFun {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) (q : unitInterval × MappingCone f) : MappingCone f :=
  mcHomotopyCurried f q.2 q.1

private lemma continuous_mcHomotopyFun {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) : Continuous (mcHomotopyFun f) :=
  ContinuousEval.continuous_eval.comp
    (((mcHomotopyCurried f).continuous.comp continuous_snd).prod_mk continuous_fst)

private lemma mcHomotopyFun_inl {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) (t : unitInterval) (x : ClosedBall (p + 1)) :
    mcHomotopyFun f (t, mappingConeInl f x) =
      mappingConeInl f (mcRadialBallMap (p + 1) t x) := by
  simp [mcHomotopyFun, mcHomotopyCurried, mcPreHomotopy, mappingConeInl]

private lemma mcHomotopyFun_inr {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) (t : unitInterval) (y : Y) :
    mcHomotopyFun f (t, mappingConeInr f y) = mappingConeInr f y := by
  simp [mcHomotopyFun, mcHomotopyCurried, mcPreHomotopy, mappingConeInr]

private lemma mcHomotopyFun_one {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) (z : MappingCone f) :
    mcHomotopyFun f (1, z) = z := by
  refine Quot.inductionOn z ?_
  intro u
  cases u with
  | inl x =>
    have h := mcHomotopyFun_inl f 1 x
    have h1 : mcRadialBallMap (p + 1) 1 x = x := by
      apply Subtype.ext
      change mcRadialScale 1 ‖x.1‖ • x.1 = x.1
      rw [mcRadialScale_one, one_smul]
    rw [h1] at h
    exact h
  | inr y => exact mcHomotopyFun_inr f 1 y

/-- For every `V ⊆ Y`, `mappingConeInr f '' V` is a strong deformation retract of
`coneOpenThicken f V`. -/
theorem coneOpenThicken_isDeformRetract {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) (V : Set Y) :
    IsDeformRetract (mappingConeInr f '' V) (coneOpenThicken f V) := by
  have hAB : mappingConeInr f '' V ⊆ coneOpenThicken f V := Set.subset_union_right
  have hzero : ∀ z ∈ coneOpenThicken f V, mcHomotopyFun f (0, z) ∈ mappingConeInr f '' V := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · have hgt : 1 / 2 < ‖x.1‖ := hx.1
      have hne : ‖x.1‖ ≠ 0 := by linarith
      have hrf := mcRadialFactor_mul_eq_one (show (1 / 2 : ℝ) ≤ ‖x.1‖ by linarith)
      have hnorm : ‖(mcRadialBallMap (p + 1) 0 x).1‖ = 1 := by
        change ‖mcRadialScale 0 ‖x.1‖ • x.1‖ = 1
        rw [mcRadialScale_zero, norm_smul, Real.norm_eq_abs,
          abs_of_pos (mcRadialFactor_pos _), hrf]
      let s : Sphere p := ⟨(mcRadialBallMap (p + 1) 0 x).1, by
        rwa [Metric.mem_sphere, dist_zero_right]⟩
      have hs_eq : sphereToClosedBall p s = mcRadialBallMap (p + 1) 0 x := Subtype.ext rfl
      have hproj : s = radialProj p x := by
        rw [← radialProj_sphere p s, hs_eq]
        exact radialProj_smul_pos p (mcRadialScale_pos 0 ‖x.1‖) hne _
      refine ⟨f s, hproj ▸ hx.2, ?_⟩
      rw [mcHomotopyFun_inl, ← hs_eq]
      exact (Quot.sound (MappingConeRel.glue s)).symm
    · exact ⟨y, hy, (mcHomotopyFun_inr f 0 y).symm⟩
  have hpres : ∀ (t : unitInterval) (z : MappingCone f),
      z ∈ coneOpenThicken f V → mcHomotopyFun f (t, z) ∈ coneOpenThicken f V := by
    intro t _ hz
    rcases hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · have hgt : 1 / 2 < ‖x.1‖ := hx.1
      have hne : ‖x.1‖ ≠ 0 := by linarith
      have hrf := mcRadialFactor_mul_eq_one (show (1 / 2 : ℝ) ≤ ‖x.1‖ by linarith)
      have hnorm_gt : 1 / 2 < ‖(mcRadialBallMap (p + 1) t x).1‖ := by
        change 1 / 2 < ‖mcRadialScale t ‖x.1‖ • x.1‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mcRadialScale_pos t ‖x.1‖)]
        have ht0 := t.2.1; have ht1 := t.2.2
        have hEq : mcRadialScale t ‖x.1‖ * ‖x.1‖ =
            (1 - (t : ℝ)) * (mcRadialFactor ‖x.1‖ * ‖x.1‖) + (t : ℝ) * ‖x.1‖ := by
          unfold mcRadialScale; ring
        rw [hEq, hrf, mul_one]
        rcases eq_or_lt_of_le ht0 with h0 | h0
        · rw [← h0]; norm_num
        · nlinarith
      have hproj : radialProj p (mcRadialBallMap (p + 1) t x) = radialProj p x :=
        radialProj_smul_pos p (mcRadialScale_pos t ‖x.1‖) hne _
      exact Or.inl ⟨mcRadialBallMap (p + 1) t x, ⟨hnorm_gt, hproj ▸ hx.2⟩,
        (mcHomotopyFun_inl f t x).symm⟩
    · exact Or.inr ⟨y, hy, (mcHomotopyFun_inr f t y).symm⟩
  let r : C(↥(coneOpenThicken f V), ↥(mappingConeInr f '' V)) :=
    { toFun := fun z => ⟨mcHomotopyFun f (0, z.1), hzero z.1 z.2⟩
      continuous_toFun := by
        exact Continuous.subtype_mk
          ((continuous_mcHomotopyFun f).comp
            (continuous_const.prod_mk continuous_subtype_val)) _ }
  refine ⟨hAB, r, ?_, ⟨?_⟩⟩
  · rintro ⟨_, y, hy, rfl⟩
    apply Subtype.ext
    exact mcHomotopyFun_inr f 0 y
  · exact
      { toFun := fun q => ⟨mcHomotopyFun f (q.1, q.2.1), hpres q.1 q.2.1 q.2.2⟩
        continuous_toFun := by
          exact Continuous.subtype_mk
            ((continuous_mcHomotopyFun f).comp
              (continuous_fst.prod_mk (continuous_subtype_val.comp continuous_snd))) _
        map_zero_left := fun z => Subtype.ext rfl
        map_one_left := fun z => by
          apply Subtype.ext
          exact mcHomotopyFun_one f z.1 }

/-! ### Cohomological consequences for `B₁`, `B₂`, and `B₁ ∪ B₂` -/

private lemma subsingleton_of_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (k : ℕ) [Subsingleton (SingCohomology X k)] :
    Subsingleton (SingCohomology Y k) := by
  have hHI := HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
  have eCoho := cohomologyEquivOfHomotopyEquiv hHI
    (e : C(X, Y)) (e.symm : C(Y, X))
    (by
      have h : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y := by
        ext y; exact e.apply_symm_apply y
      rw [h]; exact ContinuousMap.Homotopy.refl _)
    (by
      have h : (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X := by
        ext x; exact e.symm_apply_apply x
      rw [h]; exact ContinuousMap.Homotopy.refl _)
    k
  exact eCoho.injective.subsingleton

private lemma subsingleton_of_deformRetract {X : Type} [TopologicalSpace X]
    {A B : Set X} (hDR : IsDeformRetract A B) (k : ℕ)
    [Subsingleton (SingCohomology ↥A k)] :
    Subsingleton (SingCohomology ↥B k) := by
  obtain ⟨hAB, hbij⟩ :=
    CohoInclBijective.of_deformRetract hDR
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
  exact (hbij k).1.subsingleton

/-- Open thickening of the lower hemisphere `e₂ '' suspOpenLower` in `MappingCone f`. -/
def coneOpenLower {m : ℕ} (f : C(Sphere (2 * (m + 1) - 1), Sphere (m + 1)))
    (e₂ : Suspension (Sphere m) ≃ₜ Sphere (m + 1)) : Set (MappingCone f) :=
  coneOpenThicken f (e₂ '' suspOpenLower (Sphere m))

/-- Open thickening of the upper hemisphere `e₂ '' suspOpenUpper` in `MappingCone f`. -/
def coneOpenUpper {m : ℕ} (f : C(Sphere (2 * (m + 1) - 1), Sphere (m + 1)))
    (e₂ : Suspension (Sphere m) ≃ₜ Sphere (m + 1)) : Set (MappingCone f) :=
  coneOpenThicken f (e₂ '' suspOpenUpper (Sphere m))

theorem isOpen_coneOpenLower {m : ℕ} (f : C(Sphere (2 * (m + 1) - 1), Sphere (m + 1)))
    (e₂ : Suspension (Sphere m) ≃ₜ Sphere (m + 1)) :
    IsOpen (coneOpenLower f e₂) :=
  isOpen_coneOpenThicken f (e₂.isOpen_image.mpr (isOpen_suspOpenLower _))

theorem isOpen_coneOpenUpper {m : ℕ} (f : C(Sphere (2 * (m + 1) - 1), Sphere (m + 1)))
    (e₂ : Suspension (Sphere m) ≃ₜ Sphere (m + 1)) :
    IsOpen (coneOpenUpper f e₂) :=
  isOpen_coneOpenThicken f (e₂.isOpen_image.mpr (isOpen_suspOpenUpper _))

theorem subsingleton_coho_coneOpenLower {m : ℕ}
    (f : C(Sphere (2 * (m + 1) - 1), Sphere (m + 1)))
    (e₂ : Suspension (Sphere m) ≃ₜ Sphere (m + 1)) (k : ℕ) :
    Subsingleton (SingCohomology (↥(coneOpenLower f e₂)) (k + 1)) := by
  haveI : Subsingleton (SingCohomology (↥(suspOpenLower (Sphere m))) (k + 1)) :=
    subsingleton_coho_suspOpenLower (sphereBase m) k
  let eV : ↥(suspOpenLower (Sphere m)) ≃ₜ ↥(e₂ '' suspOpenLower (Sphere m)) :=
    e₂.image (suspOpenLower (Sphere m))
  haveI : Subsingleton (SingCohomology (↥(e₂ '' suspOpenLower (Sphere m))) (k + 1)) :=
    subsingleton_of_homeo eV (k + 1)
  haveI : Subsingleton (SingCohomology
      (↥(mappingConeInr f '' (e₂ '' suspOpenLower (Sphere m)))) (k + 1)) :=
    subsingleton_of_homeo (mappingConeInrImageHomeo f _) (k + 1)
  exact subsingleton_of_deformRetract (coneOpenThicken_isDeformRetract f _) (k + 1)

theorem subsingleton_coho_coneOpenUpper {m : ℕ}
    (f : C(Sphere (2 * (m + 1) - 1), Sphere (m + 1)))
    (e₂ : Suspension (Sphere m) ≃ₜ Sphere (m + 1)) (k : ℕ) :
    Subsingleton (SingCohomology (↥(coneOpenUpper f e₂)) (k + 1)) := by
  haveI : Subsingleton (SingCohomology (↥(suspOpenUpper (Sphere m))) (k + 1)) :=
    subsingleton_coho_suspOpenUpper (sphereBase m) k
  let eV : ↥(suspOpenUpper (Sphere m)) ≃ₜ ↥(e₂ '' suspOpenUpper (Sphere m)) :=
    e₂.image (suspOpenUpper (Sphere m))
  haveI : Subsingleton (SingCohomology (↥(e₂ '' suspOpenUpper (Sphere m))) (k + 1)) :=
    subsingleton_of_homeo eV (k + 1)
  haveI : Subsingleton (SingCohomology
      (↥(mappingConeInr f '' (e₂ '' suspOpenUpper (Sphere m)))) (k + 1)) :=
    subsingleton_of_homeo (mappingConeInrImageHomeo f _) (k + 1)
  exact subsingleton_of_deformRetract (coneOpenThicken_isDeformRetract f _) (k + 1)

/-- `relToAbsMap (MappingCone f) (B₁ ∪ B₂) ((m+1)+(m+1))` is injective for `m ≥ 1`. -/
theorem relToAbsMap_union_injective {m : ℕ} (hm : 1 ≤ m)
    (f : C(Sphere (2 * (m + 1) - 1), Sphere (m + 1)))
    (e₂ : Suspension (Sphere m) ≃ₜ Sphere (m + 1)) :
    Function.Injective
      (relToAbsMap (MappingCone f) (coneOpenLower f e₂ ∪ coneOpenUpper f e₂) ((m + 1) + (m + 1))) := by
  have hunion : coneOpenLower f e₂ ∪ coneOpenUpper f e₂ = coneOpenThicken f Set.univ := by
    rw [coneOpenLower, coneOpenUpper, coneOpenThicken_union, ← Set.image_union,
      suspOpenLower_union_suspOpenUpper, Set.image_univ_of_surjective e₂.surjective]
  rw [hunion]
  have hSPH := HopfInvariantOne.Impl.Cohomology.SphereCoho.bundle
    HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
    HopfInvariantOne.Impl.Cohomology.PairLES.bundle
    HopfInvariantOne.Impl.Cohomology.Excision.bundle
  have hsucc : ((m + 1) + (m + 1) - 1) + 1 = (m + 1) + (m + 1) := by omega
  haveI : Subsingleton (SingCohomology (Sphere (m + 1)) ((m + 1) + (m + 1) - 1)) :=
    (hSPH.sphere (m + 1) (by omega) ((m + 1) + (m + 1) - 1)).2 (by omega) (by omega)
  let eUniv : Sphere (m + 1) ≃ₜ ↥(Set.univ : Set (Sphere (m + 1))) :=
    (Homeomorph.Set.univ (Sphere (m + 1))).symm
  haveI : Subsingleton (SingCohomology (↥(Set.univ : Set (Sphere (m + 1))))
      ((m + 1) + (m + 1) - 1)) :=
    subsingleton_of_homeo eUniv _
  haveI : Subsingleton (SingCohomology
      (↥(mappingConeInr f '' (Set.univ : Set (Sphere (m + 1))))) ((m + 1) + (m + 1) - 1)) :=
    subsingleton_of_homeo (mappingConeInrImageHomeo f Set.univ) _
  haveI : Subsingleton (SingCohomology
      (↥(coneOpenThicken f Set.univ)) ((m + 1) + (m + 1) - 1)) :=
    subsingleton_of_deformRetract (coneOpenThicken_isDeformRetract f Set.univ) _
  rcases HopfInvariantOne.Impl.Cohomology.PairLES.bundle.long_exact_sequence_pair with ⟨δ, hδ⟩
  have hpair := hδ (MappingCone f) (coneOpenThicken f Set.univ)
  rw [← hsucc]
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [← (hpair.2 ((m + 1) + (m + 1) - 1)).2.2] at hx
  rcases hx with ⟨a, rfl⟩
  rw [Subsingleton.elim a 0, map_zero]

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad
