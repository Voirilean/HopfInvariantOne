import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.CWConn
import HopfInvariantOne.Impl.Cohomology.TwoCell.Topology
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Hemispheres

/-!
# Geometric Cell Operations on `MappingCone`

1. `compactSpace_finReducedCW` & `t2Space_finReducedCW`: every finite reduced CW complex is compact Hausdorff.
2. `mappingCone_extend`: extending `f : Y → B` over `MappingCone g` given a nullhomotopy of `f ∘ g`.
3. `diskToSphere3`, `mappingCone_wedge_sphere`, `mappingCone_collapseS3`, `mappingCone_nullhomotopy_sphere`:
   wedging `S³` as a 3-cell and detecting the new 3-cell of `MappingCone g` when `g : S² → Y` is nullhomotopic.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.CellOps

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.CWConn

noncomputable section

/-! ### Compactness and Hausdorffness of `MappingCone` and `IsFinReducedCW` -/

lemma compactSpace_mappingCone {p : ℕ} {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (g : C(Sphere p, Y)) : CompactSpace (MappingCone g) := by
  haveI : CompactSpace (ClosedBall (p + 1)) := compactSpace_closedBall p
  refine ⟨?_⟩
  rw [← Set.range_iff_surjective.mpr Quot.exists_rep]
  exact isCompact_range continuous_quot_mk

lemma t2Space_mappingCone {p : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (g : C(Sphere p, Y)) : T2Space (MappingCone g) := by
  have hq : Topology.IsQuotientMap (Quot.mk (MappingConeRel g)) := isQuotientMap_quot_mk
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨wa, rfl⟩ := Quot.exists_rep a
  obtain ⟨wb, rfl⟩ := Quot.exists_rep b
  -- Helper: open ball around an interior point of `ClosedBall (p + 1)` gives a saturated open set
  have h_open_int : ∀ (x : ClosedBall (p + 1)), ‖x.1‖ < 1 →
      ∀ (r : ℝ), 0 < r → r < 1 - ‖x.1‖ →
        IsOpen (Quot.mk (MappingConeRel g) '' (Sum.inl '' Metric.ball x r)) ∧
        IsOpen (Quot.mk (MappingConeRel g) '' (Sum.inl '' (Metric.closedBall x r)ᶜ ∪ Set.range Sum.inr)) := by
    intro x hx r hr hrx
    have hball_sub : ∀ z ∈ Metric.ball x r, ‖z.1‖ < 1 := by
      intro z hz
      have hdist : ‖z.1 - x.1‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have htri : ‖z.1‖ ≤ ‖z.1 - x.1‖ + ‖x.1‖ := by
        simpa [sub_add_cancel] using norm_add_le (z.1 - x.1) x.1
      linarith
    have hcl_sub : ∀ z ∈ Metric.closedBall x r, ‖z.1‖ < 1 := by
      intro z hz
      have hdist : ‖z.1 - x.1‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have htri : ‖z.1‖ ≤ ‖z.1 - x.1‖ + ‖x.1‖ := by
        simpa [sub_add_cancel] using norm_add_le (z.1 - x.1) x.1
      linarith
    constructor
    · rw [← hq.isOpen_preimage]
      have hpre : Quot.mk (MappingConeRel g) ⁻¹'
          (Quot.mk (MappingConeRel g) '' (Sum.inl '' Metric.ball x r)) =
          Sum.inl '' Metric.ball x r := by
        ext w; constructor
        · rintro ⟨w', ⟨z, hz, rfl⟩, heq⟩
          cases w with
          | inl z' =>
            rcases (inl_eq_inl_iff g z z').mp heq with rfl | ⟨s, s', hs, _, _⟩
            · exact ⟨z, hz, rfl⟩
            · have h1 := hball_sub z hz; rw [hs, norm_sb_eq_one] at h1; linarith
          | inr y =>
            rcases (inl_eq_inr_iff g z y).mp heq with ⟨s, hs, _⟩
            have h1 := hball_sub z hz; rw [hs, norm_sb_eq_one] at h1; linarith
        · intro hw; exact ⟨w, hw, rfl⟩
      rw [hpre]
      exact isOpenMap_inl _ Metric.isOpen_ball
    · rw [← hq.isOpen_preimage]
      have hpre : Quot.mk (MappingConeRel g) ⁻¹'
          (Quot.mk (MappingConeRel g) '' (Sum.inl '' (Metric.closedBall x r)ᶜ ∪ Set.range Sum.inr)) =
          Sum.inl '' (Metric.closedBall x r)ᶜ ∪ Set.range Sum.inr := by
        ext w; constructor
        · rintro ⟨w', hw', heq⟩
          cases w with
          | inl z' =>
            left; refine ⟨z', ?_, rfl⟩
            intro hz'cl
            have h1 := hcl_sub z' hz'cl
            rcases hw' with ⟨z, hz, rfl⟩ | ⟨y, rfl⟩
            · rcases (inl_eq_inl_iff g z z').mp heq with rfl | ⟨s, s', _, hs', _⟩
              · exact hz hz'cl
              · rw [hs', norm_sb_eq_one] at h1; linarith
            · rcases (inl_eq_inr_iff g z' y).mp heq.symm with ⟨s, hs', _⟩
              rw [hs', norm_sb_eq_one] at h1; linarith
          | inr y => exact Or.inr ⟨y, rfl⟩
        · intro hw; exact ⟨w, hw, rfl⟩
      rw [hpre]
      exact (isOpenMap_inl _ Metric.isClosed_ball.isOpen_compl).union isOpen_range_inr
  -- Separate cases based on whether `wa` or `wb` is an interior point of `ClosedBall (p + 1)`
  by_cases hwa : ∃ x : ClosedBall (p + 1), wa = Sum.inl x ∧ ‖x.1‖ < 1
  · rcases hwa with ⟨x, rfl, hx⟩
    by_cases hwb : ∃ x' : ClosedBall (p + 1), wb = Sum.inl x' ∧ ‖x'.1‖ < 1
    · rcases hwb with ⟨x', rfl, hx'⟩
      have hxx' : x ≠ x' := fun h => hab (by rw [h])
      let r : ℝ := min ((1 - ‖x.1‖) / 2) (dist x x' / 2)
      have hr : 0 < r := lt_min (by linarith) (half_pos (dist_pos.mpr hxx'))
      have hrx : r < 1 - ‖x.1‖ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      obtain ⟨hU, hV⟩ := h_open_int x hx r hr hrx
      refine ⟨_, _, hU, hV, ⟨Sum.inl x, ⟨x, Metric.mem_ball_self hr, rfl⟩, rfl⟩,
        ⟨Sum.inl x', Or.inl ⟨x', ?_, rfl⟩, rfl⟩, ?_⟩
      · simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le]
        rw [dist_comm]
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith [dist_pos.mpr hxx'])
      · rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨w', hw', heq⟩
        have h1 : ‖z.1‖ < 1 := by
          have hd : ‖z.1 - x.1‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          have ht : ‖z.1‖ ≤ ‖z.1 - x.1‖ + ‖x.1‖ := by
            simpa [sub_add_cancel] using norm_add_le (z.1 - x.1) x.1
          linarith
        rcases hw' with ⟨z', hz', rfl⟩ | ⟨y, rfl⟩
        · rcases (inl_eq_inl_iff g z' z).mp heq with rfl | ⟨s, s', _, hs', _⟩
          · exact hz' (Metric.ball_subset_closedBall hz)
          · rw [hs', norm_sb_eq_one] at h1; linarith
        · rcases (inl_eq_inr_iff g z y).mp heq.symm with ⟨s, hs, _⟩
          rw [hs, norm_sb_eq_one] at h1; linarith
    · let r : ℝ := (1 - ‖x.1‖) / 2
      have hr : 0 < r := by dsimp [r]; linarith
      have hrx : r < 1 - ‖x.1‖ := by dsimp [r]; linarith
      obtain ⟨hU, hV⟩ := h_open_int x hx r hr hrx
      refine ⟨_, _, hU, hV, ⟨Sum.inl x, ⟨x, Metric.mem_ball_self hr, rfl⟩, rfl⟩, ?_, ?_⟩
      · cases wb with
        | inl x' =>
          have hx'1 : 1 ≤ ‖x'.1‖ := not_lt.mp (fun hlt => hwb ⟨x', rfl, hlt⟩)
          refine ⟨Sum.inl x', Or.inl ⟨x', ?_, rfl⟩, rfl⟩
          intro hcl
          have hd : ‖x'.1 - x.1‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hcl
          have ht : ‖x'.1‖ ≤ ‖x'.1 - x.1‖ + ‖x.1‖ := by
            simpa [sub_add_cancel] using norm_add_le (x'.1 - x.1) x.1
          linarith
        | inr y => exact ⟨Sum.inr y, Or.inr ⟨y, rfl⟩, rfl⟩
      · rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨w', hw', heq⟩
        have h1 : ‖z.1‖ < 1 := by
          have hd : ‖z.1 - x.1‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          have ht : ‖z.1‖ ≤ ‖z.1 - x.1‖ + ‖x.1‖ := by
            simpa [sub_add_cancel] using norm_add_le (z.1 - x.1) x.1
          linarith
        rcases hw' with ⟨z', hz', rfl⟩ | ⟨y, rfl⟩
        · rcases (inl_eq_inl_iff g z' z).mp heq with rfl | ⟨s, s', _, hs', _⟩
          · exact hz' (Metric.ball_subset_closedBall hz)
          · rw [hs', norm_sb_eq_one] at h1; linarith
        · rcases (inl_eq_inr_iff g z y).mp heq.symm with ⟨s, hs, _⟩
          rw [hs, norm_sb_eq_one] at h1; linarith
  · by_cases hwb : ∃ x' : ClosedBall (p + 1), wb = Sum.inl x' ∧ ‖x'.1‖ < 1
    · rcases hwb with ⟨x', rfl, hx'⟩
      let r : ℝ := (1 - ‖x'.1‖) / 2
      have hr : 0 < r := by dsimp [r]; linarith
      have hrx : r < 1 - ‖x'.1‖ := by dsimp [r]; linarith
      obtain ⟨hU, hV⟩ := h_open_int x' hx' r hr hrx
      refine ⟨_, _, hV, hU, ?_, ⟨Sum.inl x', ⟨x', Metric.mem_ball_self hr, rfl⟩, rfl⟩, ?_⟩
      · cases wa with
        | inl x =>
          have hx1 : 1 ≤ ‖x.1‖ := not_lt.mp (fun hlt => hwa ⟨x, rfl, hlt⟩)
          refine ⟨Sum.inl x, Or.inl ⟨x, ?_, rfl⟩, rfl⟩
          intro hcl
          have hd : ‖x.1 - x'.1‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hcl
          have ht : ‖x.1‖ ≤ ‖x.1 - x'.1‖ + ‖x'.1‖ := by
            simpa [sub_add_cancel] using norm_add_le (x.1 - x'.1) x'.1
          linarith
        | inr y => exact ⟨Sum.inr y, Or.inr ⟨y, rfl⟩, rfl⟩
      · rw [Set.disjoint_right]
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨w', hw', heq⟩
        have h1 : ‖z.1‖ < 1 := by
          have hd : ‖z.1 - x'.1‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          have ht : ‖z.1‖ ≤ ‖z.1 - x'.1‖ + ‖x'.1‖ := by
            simpa [sub_add_cancel] using norm_add_le (z.1 - x'.1) x'.1
          linarith
        rcases hw' with ⟨z', hz', rfl⟩ | ⟨y, rfl⟩
        · rcases (inl_eq_inl_iff g z' z).mp heq with rfl | ⟨s, s', _, hs', _⟩
          · exact hz' (Metric.ball_subset_closedBall hz)
          · rw [hs', norm_sb_eq_one] at h1; linarith
        · rcases (inl_eq_inr_iff g z y).mp heq.symm with ⟨s, hs, _⟩
          rw [hs, norm_sb_eq_one] at h1; linarith
    · -- Both `wa` and `wb` represent points in `Yset g`
      have hrep : ∀ w : ClosedBall (p + 1) ⊕ Y,
          (¬ ∃ x : ClosedBall (p + 1), w = Sum.inl x ∧ ‖x.1‖ < 1) →
          ∃ y : Y, Quot.mk (MappingConeRel g) w = mappingConeInr g y := by
        intro w hw
        cases w with
        | inr y => exact ⟨y, rfl⟩
        | inl x =>
          have hxle : ‖x.1‖ ≤ 1 := by
            have h := x.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
          have hxge : 1 ≤ ‖x.1‖ := not_lt.mp (fun hlt => hw ⟨x, rfl, hlt⟩)
          have hx1 : ‖x.1‖ = 1 := le_antisymm hxle hxge
          let s : Sphere p := ⟨x.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hx1⟩
          exact ⟨g s, Quot.sound (MappingConeRel.glue s)⟩
      obtain ⟨ya, hya⟩ := hrep wa hwa
      obtain ⟨yb, hyb⟩ := hrep wb hwb
      have hyne : ya ≠ yb := fun h => hab (by rw [hya, hyb, h])
      obtain ⟨Ua, Ub, hUa, hUb, hyaU, hybU, hdisj⟩ := t2_separation hyne
      let mkOpen : Set Y → Set (MappingCone g) := fun U =>
        Quot.mk (MappingConeRel g) ''
          (Sum.inl '' { x : ClosedBall (p + 1) | ∃ hx : (1 / 2 : ℝ) < ‖x.1‖,
            g ⟨(‖x.1‖)⁻¹ • x.1, by
              rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]⟩ ∈ U } ∪
          Sum.inr '' U)
      have hmkOpen_pre : ∀ U : Set Y,
          Quot.mk (MappingConeRel g) ⁻¹' mkOpen U =
          Sum.inl '' { x : ClosedBall (p + 1) | ∃ hx : (1 / 2 : ℝ) < ‖x.1‖,
            g ⟨(‖x.1‖)⁻¹ • x.1, by
              rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]⟩ ∈ U } ∪
          Sum.inr '' U := by
        intro U; ext w; constructor
        · rintro ⟨w', hw', heq⟩
          cases w with
          | inl x =>
            left; refine ⟨x, ?_, rfl⟩
            rcases hw' with ⟨x', ⟨hx', hgx'⟩, rfl⟩ | ⟨y, hyU, rfl⟩
            · rcases (inl_eq_inl_iff g x' x).mp heq with rfl | ⟨s, s', hs, hs', hgss'⟩
              · exact ⟨hx', hgx'⟩
              · have hx1 : ‖x.1‖ = 1 := by rw [hs', norm_sb_eq_one]
                have hx'1 : ‖x'.1‖ = 1 := by rw [hs, norm_sb_eq_one]
                refine ⟨by linarith, ?_⟩
                have h1 : ∀ h, (⟨(‖x'.1‖)⁻¹ • x'.1, h⟩ : Sphere p) = s := fun _ => by
                  apply Subtype.ext; simp [hx'1, hs, sb, sphereToClosedBall]
                have h2 : ∀ h, (⟨(‖x.1‖)⁻¹ • x.1, h⟩ : Sphere p) = s' := fun _ => by
                  apply Subtype.ext; simp [hx1, hs', sb, sphereToClosedBall]
                rw [h2, ← hgss', ← h1]; exact hgx'
            · rcases (inl_eq_inr_iff g x y).mp heq.symm with ⟨s, hs, hgs⟩
              have hx1 : ‖x.1‖ = 1 := by rw [hs, norm_sb_eq_one]
              refine ⟨by linarith, ?_⟩
              have h2 : ∀ h, (⟨(‖x.1‖)⁻¹ • x.1, h⟩ : Sphere p) = s := fun _ => by
                apply Subtype.ext; simp [hx1, hs, sb, sphereToClosedBall]
              rw [h2, hgs]; exact hyU
          | inr y =>
            right; refine ⟨y, ?_, rfl⟩
            rcases hw' with ⟨x', ⟨hx', hgx'⟩, rfl⟩ | ⟨y', hy'U, rfl⟩
            · rcases (inl_eq_inr_iff g x' y).mp heq with ⟨s, hs, hgs⟩
              have hx'1 : ‖x'.1‖ = 1 := by rw [hs, norm_sb_eq_one]
              have h1 : ∀ h, (⟨(‖x'.1‖)⁻¹ • x'.1, h⟩ : Sphere p) = s := fun _ => by
                apply Subtype.ext; simp [hx'1, hs, sb, sphereToClosedBall]
              rw [← hgs, ← h1]; exact hgx'
            · have hy : y' = y := (inr_eq_inr_iff g y' y).mp heq
              rwa [← hy]
        · intro hw; exact ⟨w, hw, rfl⟩
      have hmkOpen_open : ∀ U : Set Y, IsOpen U → IsOpen (mkOpen U) := by
        intro U hU
        rw [← hq.isOpen_preimage, hmkOpen_pre]
        refine (isOpenMap_inl _ ?_).union (isOpenMap_inr _ hU)
        have hopen_ann : IsOpen { x : ClosedBall (p + 1) | (1 / 2 : ℝ) < ‖x.1‖ } :=
          isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
        let rad : { x : ClosedBall (p + 1) // (1 / 2 : ℝ) < ‖x.1‖ } → Sphere p := fun x =>
          ⟨(‖x.1.1‖)⁻¹ • x.1.1, by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr (by linarith [x.2])), inv_mul_cancel₀ (by linarith [x.2])]⟩
        have hrad_cont : Continuous rad := by
          refine Continuous.subtype_mk ?_ _
          exact ((continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
            (fun x => by change ‖x.1.1‖ ≠ 0; linarith [x.2])).smul
            (continuous_subtype_val.comp continuous_subtype_val)
        have hsub : { x : ClosedBall (p + 1) | ∃ hx : (1 / 2 : ℝ) < ‖x.1‖,
            g (rad ⟨x, hx⟩) ∈ U } = Subtype.val '' ((g ∘ rad) ⁻¹' U) := by
          ext x; constructor
          · rintro ⟨hx, hgx⟩; exact ⟨⟨x, hx⟩, hgx, rfl⟩
          · rintro ⟨⟨x', hx'⟩, hgx', rfl⟩; exact ⟨hx', hgx'⟩
        rw [hsub]
        exact hopen_ann.isOpenMap_subtype_val _ ((g.continuous.comp hrad_cont).isOpen_preimage _ hU)
      refine ⟨mkOpen Ua, mkOpen Ub, hmkOpen_open Ua hUa, hmkOpen_open Ub hUb,
        by rw [hya]; exact ⟨Sum.inr ya, Or.inr ⟨ya, hyaU, rfl⟩, rfl⟩,
        by rw [hyb]; exact ⟨Sum.inr yb, Or.inr ⟨yb, hybU, rfl⟩, rfl⟩, ?_⟩
      rw [Set.disjoint_left]
      intro z hza hzb
      obtain ⟨w, rfl⟩ := Quot.exists_rep z
      have hwa' : w ∈ Quot.mk (MappingConeRel g) ⁻¹' mkOpen Ua := hza
      have hwb' : w ∈ Quot.mk (MappingConeRel g) ⁻¹' mkOpen Ub := hzb
      rw [hmkOpen_pre] at hwa' hwb'
      rcases hwa' with ⟨x, ⟨hx, hgx⟩, rfl⟩ | ⟨y, hy, rfl⟩
      · rcases hwb' with ⟨x', ⟨hx', hgx'⟩, heq⟩ | ⟨y, _, heq⟩
        · injection heq with hxx'; subst hxx'
          exact Set.disjoint_left.mp hdisj hgx hgx'
        · cases heq
      · rcases hwb' with ⟨x', _, heq⟩ | ⟨y', hy', heq⟩
        · cases heq
        · injection heq with hyy'; subst hyy'
          exact Set.disjoint_left.mp hdisj hy hy'

lemma compactSpace_finReducedCW {n : ℕ} {W : PointedSpace} (hW : IsFinReducedCW n W) :
    CompactSpace W.space := by
  induction hW with
  | pt X => exact Finite.compactSpace
  | attach hX _ _ g ih => exact @compactSpace_mappingCone _ _ _ ih g

lemma t2Space_finReducedCW {n : ℕ} {W : PointedSpace} (hW : IsFinReducedCW n W) :
    T2Space W.space := by
  induction hW with
  | pt X => exact ⟨fun a b hab => absurd (Subsingleton.elim a b) hab⟩
  | attach hX _ _ g ih => exact @t2Space_mappingCone _ _ _ ih g

/-! ### Extending a map over `MappingCone g` from a nullhomotopy -/

lemma mappingCone_extend {p : ℕ} {Y B : Type} [TopologicalSpace Y] [TopologicalSpace B]
    (g : C(Sphere p, Y)) (f : C(Y, B)) (b₀ : B)
    (H : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.const (Sphere p) b₀)) :
    ∃ F : C(MappingCone g, B), F.comp (mappingConeInr g) = f := by
  let fDisk : ClosedBall (p + 1) → B := fun z =>
    if h : ‖z.1‖ = 0 then b₀
    else H (⟨1 - ‖z.1‖, by
      have hz := z.2; rw [Metric.mem_closedBall, dist_zero_right] at hz
      exact ⟨by linarith, by linarith [norm_nonneg z.1]⟩⟩,
      ⟨(‖z.1‖)⁻¹ • z.1, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))),
          inv_mul_cancel₀ h]⟩)
  have hfDisk_cont : Continuous fDisk := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : ‖z.1‖ = 0
    · -- Continuity at `z = 0` via compactness of `Sphere p` (tube lemma)
      rw [ContinuousAt, show fDisk z = b₀ by simp [fDisk, hz]]
      rw [tendsto_nhds]
      intro V hV hb₀V
      haveI : CompactSpace (Sphere p) := compactSpace_sphere p
      have htube : ∀ s : Sphere p, ((1 : unitInterval), s) ∈ H ⁻¹' V := fun s => by
        change H (1, s) ∈ V; rw [H.apply_one]; exact hb₀V
      have hopen : IsOpen (H ⁻¹' V) := H.continuous.isOpen_preimage _ hV
      obtain ⟨U, hUopen, h1U, hUV⟩ : ∃ U : Set unitInterval, IsOpen U ∧ (1 : unitInterval) ∈ U ∧
          U ×ˢ (Set.univ : Set (Sphere p)) ⊆ H ⁻¹' V := by
        obtain ⟨U, W, hUo, hWo, h1U, hWuniv, hsub⟩ :=
          generalized_tube_lemma (s := ({(1 : unitInterval)} : Set unitInterval))
            isCompact_singleton isCompact_univ hopen
            (by rintro ⟨t, s⟩ ⟨ht, _⟩; have ht1 : t = 1 := Set.mem_singleton_iff.mp ht; subst ht1; exact htube s)
        exact ⟨U, hUo, h1U (Set.mem_singleton _), fun p hp => hsub ⟨hp.1, hWuniv hp.2⟩⟩
      obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp hUopen (1 : unitInterval) h1U
      filter_upwards [Metric.ball_mem_nhds z hδpos] with w hw
      change fDisk w ∈ V
      by_cases hw0 : ‖w.1‖ = 0
      · dsimp only [fDisk]; rw [dif_pos hw0]; exact hb₀V
      · dsimp only [fDisk]; rw [dif_neg hw0]
        have hdw : ‖w.1‖ < δ := by
          have hz0 : z.1 = 0 := norm_eq_zero.mp hz
          simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, hz0] using hw
        have htU : (⟨1 - ‖w.1‖, by
          have h := w.2; rw [Metric.mem_closedBall, dist_zero_right] at h
          exact ⟨by linarith, by linarith [norm_nonneg w.1]⟩⟩ : unitInterval) ∈ U := by
          apply hδsub
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
          change |1 - ‖w.1‖ - 1| < δ
          rw [show 1 - ‖w.1‖ - 1 = -‖w.1‖ by ring, abs_neg, abs_of_nonneg (norm_nonneg _)]
          exact hdw
        exact hUV (Set.mk_mem_prod htU (Set.mem_univ _))
    · -- Continuity away from `0`
      have hopen : IsOpen { w : ClosedBall (p + 1) | ‖w.1‖ ≠ 0 } :=
        isOpen_ne.preimage (continuous_norm.comp continuous_subtype_val)
      let gNz : { w : ClosedBall (p + 1) // ‖w.1‖ ≠ 0 } → B := fun w =>
        H (⟨1 - ‖w.1.1‖, by
          have h := w.1.2; rw [Metric.mem_closedBall, dist_zero_right] at h
          exact ⟨by linarith, by linarith [norm_nonneg w.1.1]⟩⟩,
          ⟨(‖w.1.1‖)⁻¹ • w.1.1, by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm w.2))),
              inv_mul_cancel₀ w.2]⟩)
      have hgNz_cont : Continuous gNz := by
        refine H.continuous.comp (Continuous.prod_mk ?_ ?_)
        · exact Continuous.subtype_mk
            (continuous_const.sub (continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val))) _
        · exact Continuous.subtype_mk
            (((continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
              (fun w => w.2)).smul (continuous_subtype_val.comp continuous_subtype_val)) _
      have hev : ∀ᶠ w in nhds z, fDisk w =
          if hw : ‖w.1‖ ≠ 0 then gNz ⟨w, hw⟩ else b₀ := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        simp [fDisk, hw, gNz]
      have hcont_at : ContinuousAt (fun w : ClosedBall (p + 1) =>
          if hw : ‖w.1‖ ≠ 0 then gNz ⟨w, hw⟩ else b₀) z := by
        have h1 := hgNz_cont.continuousAt (x := ⟨z, hz⟩)
        rw [ContinuousAt] at h1 ⊢
        rw [show (if hw : ‖z.1‖ ≠ 0 then gNz ⟨z, hw⟩ else b₀) = gNz ⟨z, hz⟩ by simp [hz]]
        rw [tendsto_nhds] at h1 ⊢
        intro V hV hmem
        have hpre := (hopen.isOpenMap_subtype_val _ (hgNz_cont.isOpen_preimage _ hV)).mem_nhds
          ⟨⟨z, hz⟩, hmem, rfl⟩
        filter_upwards [hpre] with w hw
        rcases hw with ⟨⟨w', hw'⟩, hV', rfl⟩
        simpa [hw'] using hV'
      exact hcont_at.congr (hev.mono fun _ h => h.symm)
  let rawF : ClosedBall (p + 1) ⊕ Y → B := Sum.elim fDisk f
  have hrawF_cont : Continuous rawF := continuous_sumElim hfDisk_cont f.continuous
  have hrespect : ∀ a b, MappingConeRel g a b → rawF a = rawF b := by
    rintro _ _ (⟨s⟩)
    change fDisk (sb p s) = f (g s)
    have h1 : ‖(sb p s).1‖ = 1 := norm_sb_eq_one p s
    have hne : ‖(sb p s).1‖ ≠ 0 := by linarith
    simp only [fDisk, hne, ↓reduceDIte]
    have ht : ∀ h, (⟨1 - ‖(sb p s).1‖, h⟩ : unitInterval) = 0 := fun _ => by apply Subtype.ext; simp [h1]
    have hs : ∀ h, (⟨(‖(sb p s).1‖)⁻¹ • (sb p s).1, h⟩ : Sphere p) = s := fun _ => by
      apply Subtype.ext; simp [h1, sb, sphereToClosedBall]
    rw [ht, hs, H.apply_zero]; rfl
  refine ⟨⟨Quot.lift rawF hrespect, continuous_quot_lift _ hrawF_cont⟩, ?_⟩
  ext y; rfl

/-! ### `diskToSphere3`, wedging `S³`, and collapsing `MappingCone g` onto `S³` -/

def diskToSphere3Fun (z : ClosedBall 3) : Sphere 3 :=
  ⟨(EuclideanSpace.equiv (Fin 4) ℝ).symm
    (Fin.snoc (fun j : Fin 3 => 2 * Real.sqrt (1 - ‖z.1‖ ^ 2) * z.1 j)
      (2 * ‖z.1‖ ^ 2 - 1)), by
    have hz : ‖z.1‖ ≤ 1 := by
      have h := z.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
    have hr2 : 0 ≤ 1 - ‖z.1‖ ^ 2 := by nlinarith [norm_nonneg z.1]
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 4,
        ‖((EuclideanSpace.equiv (Fin 4) ℝ).symm
          (Fin.snoc (fun j : Fin 3 => 2 * Real.sqrt (1 - ‖z.1‖ ^ 2) * z.1 j)
            (2 * ‖z.1‖ ^ 2 - 1))) i‖ ^ 2 = 1 := by
      change ∑ i : Fin 4,
        ‖Fin.snoc (α := fun _ => ℝ) (fun j : Fin 3 => 2 * Real.sqrt (1 - ‖z.1‖ ^ 2) * z.1 j)
          (2 * ‖z.1‖ ^ 2 - 1) i‖ ^ 2 = 1
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs]
      have hfac : ∑ j : Fin 3, (2 * Real.sqrt (1 - ‖z.1‖ ^ 2) * z.1 j) ^ 2 =
          4 * (1 - ‖z.1‖ ^ 2) * ∑ j : Fin 3, (z.1 j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsq : Real.sqrt (1 - ‖z.1‖ ^ 2) ^ 2 = 1 - ‖z.1‖ ^ 2 := Real.sq_sqrt hr2
        calc (2 * Real.sqrt (1 - ‖z.1‖ ^ 2) * z.1 j) ^ 2
            = 4 * (Real.sqrt (1 - ‖z.1‖ ^ 2) ^ 2) * (z.1 j) ^ 2 := by ring
          _ = 4 * (1 - ‖z.1‖ ^ 2) * (z.1 j) ^ 2 := by rw [hsq]
      have hzn : ∑ j : Fin 3, (z.1 j) ^ 2 = ‖z.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
      rw [hfac, hzn]; ring
    rw [hsum, Real.sqrt_one]⟩

def diskToSphere3 : C(ClosedBall 3, Sphere 3) where
  toFun := diskToSphere3Fun
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Continuous (fun z : ClosedBall 3 =>
        Fin.snoc (α := fun _ => ℝ)
          (fun j : Fin 3 => 2 * Real.sqrt (1 - ‖z.1‖ ^ 2) * z.1 j)
          (2 * ‖z.1‖ ^ 2 - 1) (Fin.last 3))
      simp only [Fin.snoc_last]
      exact (continuous_const.mul ((continuous_norm.comp continuous_subtype_val).pow 2)).sub
        continuous_const
    · change Continuous (fun z : ClosedBall 3 =>
        Fin.snoc (α := fun _ => ℝ)
          (fun j : Fin 3 => 2 * Real.sqrt (1 - ‖z.1‖ ^ 2) * z.1 j)
          (2 * ‖z.1‖ ^ 2 - 1) j.castSucc)
      simp only [Fin.snoc_castSucc]
      exact (continuous_const.mul
        ((continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2)).sqrt)).mul
        ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val)

lemma diskToSphere3_of_norm_eq_one (z : ClosedBall 3) (hz : ‖z.1‖ = 1) :
    diskToSphere3 z = northPole 3 := by
  apply Subtype.ext; ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · dsimp only [diskToSphere3, diskToSphere3Fun]
    change Fin.snoc (α := fun _ => ℝ)
      (fun j : Fin 3 => 2 * Real.sqrt (1 - ‖z.1‖ ^ 2) * z.1 j)
      (2 * ‖z.1‖ ^ 2 - 1) (Fin.last 3) = (northPole 3).1 (Fin.last 3)
    rw [Fin.snoc_last, hz]; norm_num [northPole]
  · dsimp only [diskToSphere3, diskToSphere3Fun]
    change Fin.snoc (α := fun _ => ℝ)
      (fun j : Fin 3 => 2 * Real.sqrt (1 - ‖z.1‖ ^ 2) * z.1 j)
      (2 * ‖z.1‖ ^ 2 - 1) j.castSucc = (northPole 3).1 j.castSucc
    rw [Fin.snoc_castSucc, hz]
    fin_cases j <;> simp [northPole]

def mappingCone_collapseS3 {Y : Type} [TopologicalSpace Y] (g : C(Sphere 2, Y)) :
    C(MappingCone g, Sphere 3) where
  toFun := Quot.lift (Sum.elim diskToSphere3 (fun _ => northPole 3)) (by
    rintro _ _ (⟨s⟩)
    exact diskToSphere3_of_norm_eq_one (sb 2 s) (norm_sb_eq_one 2 s))
  continuous_toFun :=
    continuous_quot_lift _ (continuous_sumElim diskToSphere3.continuous continuous_const)

lemma mappingCone_wedge_sphere {X : PointedSpace} {B : Type} [TopologicalSpace B] {b₀ : B}
    (f : C(X.space, B)) (hf : f X.base = b₀)
    (g₀ : C(Sphere 3, B)) (hg₀ : g₀ (northPole 3) = b₀) :
    ∃ (f₁ : C(MappingCone (ContinuousMap.const (Sphere 2) X.base), B))
      (inclS3 : C(Sphere 3, MappingCone (ContinuousMap.const (Sphere 2) X.base))),
      f₁.comp (mappingConeInr (ContinuousMap.const (Sphere 2) X.base)) = f ∧
      inclS3 (northPole 3) = mappingConeInr (ContinuousMap.const (Sphere 2) X.base) X.base ∧
      f₁.comp inclS3 = g₀ := by
  let c : C(Sphere 2, X.space) := ContinuousMap.const (Sphere 2) X.base
  let f₁ : C(MappingCone c, B) :=
    ⟨Quot.lift (Sum.elim (g₀ ∘ diskToSphere3) f) (by
      rintro _ _ (⟨s⟩)
      change g₀ (diskToSphere3 (sb 2 s)) = f X.base
      rw [diskToSphere3_of_norm_eq_one (sb 2 s) (norm_sb_eq_one 2 s), hg₀, hf]),
     continuous_quot_lift _ (continuous_sumElim (g₀.continuous.comp diskToSphere3.continuous) f.continuous)⟩
  let invDisk : { w : Sphere 3 // w.1 (Fin.last 3) < 1 } → ClosedBall 3 := fun w =>
    ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm
      (fun j => w.1.1 j.castSucc / Real.sqrt (2 * (1 - w.1.1 (Fin.last 3)))), by
      have hden : 0 < 2 * (1 - w.1.1 (Fin.last 3)) := by linarith [w.2]
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      have hsum : ∑ j : Fin 3,
          ‖w.1.1 j.castSucc / Real.sqrt (2 * (1 - w.1.1 (Fin.last 3)))‖ ^ 2 =
          (1 + w.1.1 (Fin.last 3)) / 2 := by
        have hS := sphere_sum_sq_eq_one w.1
        rw [Fin.sum_univ_castSucc] at hS
        have hu : ∑ j : Fin 3, (w.1.1 j.castSucc) ^ 2 = 1 - (w.1.1 (Fin.last 3)) ^ 2 := by linarith
        have hsq : Real.sqrt (2 * (1 - w.1.1 (Fin.last 3))) ^ 2 = 2 * (1 - w.1.1 (Fin.last 3)) :=
          Real.sq_sqrt hden.le
        calc ∑ j : Fin 3, ‖w.1.1 j.castSucc / Real.sqrt (2 * (1 - w.1.1 (Fin.last 3)))‖ ^ 2
            = ∑ j : Fin 3, (w.1.1 j.castSucc) ^ 2 / (2 * (1 - w.1.1 (Fin.last 3))) := by
              refine Finset.sum_congr rfl fun j _ => by
                rw [Real.norm_eq_abs, sq_abs, div_pow, hsq]
          _ = (∑ j : Fin 3, (w.1.1 j.castSucc) ^ 2) / (2 * (1 - w.1.1 (Fin.last 3))) := by
              rw [← Finset.sum_div]
          _ = (1 - (w.1.1 (Fin.last 3)) ^ 2) / (2 * (1 - w.1.1 (Fin.last 3))) := by rw [hu]
          _ = (1 + w.1.1 (Fin.last 3)) / 2 := by
              have hne : 1 - w.1.1 (Fin.last 3) ≠ 0 := by linarith [w.2]
              field_simp [hne]; ring
      change Real.sqrt (∑ j : Fin 3, ‖w.1.1 j.castSucc / Real.sqrt (2 * (1 - w.1.1 (Fin.last 3)))‖ ^ 2) ≤ 1
      rw [hsum]
      exact Real.sqrt_le_one.mpr (by linarith [w.2])⟩
  have hinv_cont : Continuous invDisk := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
    exact ((EuclideanSpace.proj j.castSucc).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).div
      ((continuous_const.mul (continuous_const.sub
        ((EuclideanSpace.proj (Fin.last 3)).continuous.comp
          (continuous_subtype_val.comp continuous_subtype_val)))).sqrt)
      (fun w => ne_of_gt (Real.sqrt_pos.mpr (by linarith [w.2])))
  have hinv_norm_sq : ∀ w : { w : Sphere 3 // w.1 (Fin.last 3) < 1 },
      ‖(invDisk w).1‖ ^ 2 = (1 + w.1.1 (Fin.last 3)) / 2 := by
    intro w
    have hden : 0 < 2 * (1 - w.1.1 (Fin.last 3)) := by linarith [w.2]
    have hS := sphere_sum_sq_eq_one w.1
    rw [Fin.sum_univ_castSucc] at hS
    have hu : ∑ j : Fin 3, (w.1.1 j.castSucc) ^ 2 = 1 - (w.1.1 (Fin.last 3)) ^ 2 := by linarith
    have hsq : Real.sqrt (2 * (1 - w.1.1 (Fin.last 3))) ^ 2 = 2 * (1 - w.1.1 (Fin.last 3)) :=
      Real.sq_sqrt hden.le
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc ∑ j : Fin 3, ‖w.1.1 j.castSucc / Real.sqrt (2 * (1 - w.1.1 (Fin.last 3)))‖ ^ 2
        = (∑ j : Fin 3, (w.1.1 j.castSucc) ^ 2) / (2 * (1 - w.1.1 (Fin.last 3))) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs, div_pow, hsq]
      _ = (1 - (w.1.1 (Fin.last 3)) ^ 2) / (2 * (1 - w.1.1 (Fin.last 3))) := by rw [hu]
      _ = (1 + w.1.1 (Fin.last 3)) / 2 := by
          have hne : 1 - w.1.1 (Fin.last 3) ≠ 0 := by linarith [w.2]
          field_simp [hne]; ring
  let inclFun : Sphere 3 → MappingCone c := fun w =>
    if hw : w.1 (Fin.last 3) < 1 then Quot.mk (MappingConeRel c) (Sum.inl (invDisk ⟨w, hw⟩))
    else mappingConeInr c X.base
  have hincl_cont : Continuous inclFun := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w.1 (Fin.last 3) < 1
    · have hopen : IsOpen { u : Sphere 3 | u.1 (Fin.last 3) < 1 } :=
        isOpen_lt ((EuclideanSpace.proj (Fin.last 3)).continuous.comp continuous_subtype_val) continuous_const
      let gLt : { u : Sphere 3 // u.1 (Fin.last 3) < 1 } → MappingCone c :=
        fun u => Quot.mk (MappingConeRel c) (Sum.inl (invDisk u))
      have hgLt : Continuous gLt := (continuous_quot_mk.comp continuous_inl).comp hinv_cont
      rw [ContinuousAt, show inclFun w = gLt ⟨w, hw⟩ by dsimp only [inclFun]; rw [dif_pos hw]]
      rw [tendsto_nhds]
      intro V hV hmem
      have hpre := (hopen.isOpenMap_subtype_val _ (hgLt.isOpen_preimage _ hV)).mem_nhds
        ⟨⟨w, hw⟩, hmem, rfl⟩
      filter_upwards [hpre] with u hu
      rcases hu with ⟨⟨u', hu'⟩, hV', rfl⟩
      change inclFun u' ∈ V
      dsimp only [inclFun]; rw [dif_pos hu']; exact hV'
    · -- At `w = northPole 3` (`w.1 (Fin.last 3) = 1`), use compactness of `∂D³`
      rw [ContinuousAt, show inclFun w = mappingConeInr c X.base by dsimp only [inclFun]; rw [dif_neg hw]]
      rw [tendsto_nhds]
      intro V hV hmem
      let VD : Set (ClosedBall 3) := (fun z : ClosedBall 3 => Quot.mk (MappingConeRel c) (Sum.inl z)) ⁻¹' V
      have hVD_open : IsOpen VD := (continuous_quot_mk.comp continuous_inl).isOpen_preimage _ hV
      have hbd_sub : { z : ClosedBall 3 | ‖z.1‖ = 1 } ⊆ VD := by
        intro z hz
        change Quot.mk (MappingConeRel c) (Sum.inl z) ∈ V
        let s : Sphere 2 := ⟨z.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hz⟩
        have hEq : Quot.mk (MappingConeRel c) (Sum.inl z) = mappingConeInr c X.base :=
          Quot.sound (MappingConeRel.glue s)
        rw [hEq]; exact hmem
      haveI : CompactSpace (ClosedBall 3) := compactSpace_closedBall 2
      have hcomp : IsCompact (VDᶜ : Set (ClosedBall 3)) := hVD_open.isClosed_compl.isCompact
      have hlt1 : ∀ z ∈ VDᶜ, ‖z.1‖ < 1 := by
        intro z hz
        have hle : ‖z.1‖ ≤ 1 := by
          have h := z.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
        exact lt_of_le_of_ne hle (fun heq => hz (hbd_sub heq))
      obtain ⟨r, hr1, hrbound⟩ : ∃ r : ℝ, r < 1 ∧ ∀ z ∈ VDᶜ, ‖z.1‖ ≤ r := by
        by_cases hne : (VDᶜ : Set (ClosedBall 3)).Nonempty
        · obtain ⟨z₀, hz₀, hmax⟩ := hcomp.exists_isMaxOn hne
            (continuous_norm.comp continuous_subtype_val).continuousOn
          exact ⟨‖z₀.1‖, hlt1 z₀ hz₀, fun z hz => hmax hz⟩
        · exact ⟨0, by norm_num, fun z hz => absurd ⟨z, hz⟩ hne⟩
      let r' : ℝ := max r 0
      have hr'1 : r' < 1 := max_lt hr1 (by norm_num)
      have hUopen : IsOpen { u : Sphere 3 | 2 * r' ^ 2 - 1 < u.1 (Fin.last 3) } :=
        isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last 3)).continuous.comp continuous_subtype_val)
      have hwU : w ∈ { u : Sphere 3 | 2 * r' ^ 2 - 1 < u.1 (Fin.last 3) } := by
        have hw1 : 1 ≤ w.1 (Fin.last 3) := not_lt.mp hw
        change 2 * r' ^ 2 - 1 < w.1 (Fin.last 3)
        nlinarith [le_max_right r 0]
      filter_upwards [hUopen.mem_nhds hwU] with u hu
      change inclFun u ∈ V
      by_cases hu1 : u.1 (Fin.last 3) < 1
      · dsimp only [inclFun]; rw [dif_pos hu1]
        by_contra hnotV
        have hle : ‖(invDisk ⟨u, hu1⟩).1‖ ≤ r' := le_trans (hrbound _ hnotV) (le_max_left r 0)
        have hsq : ‖(invDisk ⟨u, hu1⟩).1‖ ^ 2 ≤ r' ^ 2 := by nlinarith [norm_nonneg (invDisk ⟨u, hu1⟩).1, le_max_right r 0]
        rw [hinv_norm_sq] at hsq
        change 2 * r' ^ 2 - 1 < u.1 (Fin.last 3) at hu
        linarith
      · dsimp only [inclFun]; rw [dif_neg hu1]; exact hmem
  let inclS3 : C(Sphere 3, MappingCone c) := ⟨inclFun, hincl_cont⟩
  refine ⟨f₁, inclS3, ?_, ?_, ?_⟩
  · ext x; rfl
  · change inclFun (northPole 3) = _
    dsimp only [inclFun]; rw [dif_neg (by simp [northPole])]
  · ext w
    change f₁ (inclFun w) = g₀ w
    by_cases hw : w.1 (Fin.last 3) < 1
    · dsimp only [inclFun]; rw [dif_pos hw]
      change g₀ (diskToSphere3 (invDisk ⟨w, hw⟩)) = g₀ w
      congr 1
      apply Subtype.ext; ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · dsimp only [diskToSphere3, diskToSphere3Fun]
        change Fin.snoc (α := fun _ => ℝ)
          (fun j : Fin 3 => 2 * Real.sqrt (1 - ‖(invDisk ⟨w, hw⟩).1‖ ^ 2) * (invDisk ⟨w, hw⟩).1 j)
          (2 * ‖(invDisk ⟨w, hw⟩).1‖ ^ 2 - 1) (Fin.last 3) = w.1 (Fin.last 3)
        rw [Fin.snoc_last, hinv_norm_sq]; ring
      · dsimp only [diskToSphere3, diskToSphere3Fun]
        change Fin.snoc (α := fun _ => ℝ)
          (fun j : Fin 3 => 2 * Real.sqrt (1 - ‖(invDisk ⟨w, hw⟩).1‖ ^ 2) * (invDisk ⟨w, hw⟩).1 j)
          (2 * ‖(invDisk ⟨w, hw⟩).1‖ ^ 2 - 1) j.castSucc = w.1 j.castSucc
        rw [Fin.snoc_castSucc, hinv_norm_sq]
        have hpos : 0 < 1 - w.1 (Fin.last 3) := by linarith
        have hsq1 : 1 - (1 + w.1 (Fin.last 3)) / 2 = (1 - w.1 (Fin.last 3)) / 2 := by ring
        rw [hsq1]
        change 2 * Real.sqrt ((1 - w.1 (Fin.last 3)) / 2) *
          (w.1 j.castSucc / Real.sqrt (2 * (1 - w.1 (Fin.last 3)))) = w.1 j.castSucc
        have hrat : 2 * Real.sqrt ((1 - w.1 (Fin.last 3)) / 2) =
            Real.sqrt (2 * (1 - w.1 (Fin.last 3))) := by
          have h2 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          calc 2 * Real.sqrt ((1 - w.1 (Fin.last 3)) / 2)
              = Real.sqrt (2 ^ 2) * Real.sqrt ((1 - w.1 (Fin.last 3)) / 2) := by rw [← h2]
            _ = Real.sqrt (2 ^ 2 * ((1 - w.1 (Fin.last 3)) / 2)) := (Real.sqrt_mul (by norm_num) _).symm
            _ = Real.sqrt (2 * (1 - w.1 (Fin.last 3))) := by congr 1; ring
        rw [mul_div_assoc', hrat, mul_div_cancel_left₀ _ (ne_of_gt (Real.sqrt_pos.mpr (by linarith)))]
    · have hw1 : w = northPole 3 := by
        have hS := sphere_sum_sq_eq_one w
        rw [Fin.sum_univ_castSucc] at hS
        have hge : 1 ≤ w.1 (Fin.last 3) := not_lt.mp hw
        have hle : w.1 (Fin.last 3) ≤ 1 := by
          have : (w.1 (Fin.last 3)) ^ 2 ≤ 1 := by
            nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 3)))
              (f := fun j => (w.1 j.castSucc) ^ 2) (fun j _ => sq_nonneg _)]
          nlinarith
        have heq1 : w.1 (Fin.last 3) = 1 := le_antisymm hle hge
        have hsum0 : ∑ j : Fin 3, (w.1 j.castSucc) ^ 2 = 0 := by nlinarith
        apply Subtype.ext; ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [northPole]; exact heq1
        · have hj0 : (w.1 j.castSucc) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hsum0 j (Finset.mem_univ j)
          have hval : w.1 j.castSucc = 0 := sq_eq_zero_iff.mp hj0
          rw [hval]; fin_cases j <;> simp [northPole]
      dsimp only [inclFun]; rw [dif_neg hw, hw1, hg₀]; exact hf

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.CellOps
