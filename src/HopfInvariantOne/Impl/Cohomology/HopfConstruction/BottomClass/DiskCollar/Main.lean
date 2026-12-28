import Mathlib.Topology.Homotopy.Basic
import HopfInvariantOne.Specs.BottomClassAux
import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.HopfInvariantOneGoal

/-!
# Disk Collar Deformation Retraction (`M3H2C2`)

Proves that the boundary sphere `diskBoundary n = S^{2n-1}` is a strong
deformation retract of the closed disk collar
`diskCollar n = {x ∈ D^{2n} | 1/2 ≤ ‖x‖}`, and hence by homotopy invariance
(`hHI : HomotopyInvarianceBundle`) the inclusion `diskBoundary n ↪ diskCollar n`
induces bijections on mod 2 singular cohomology in every degree.

This is the disk-collar step of the excision isomorphism
`H^*(M_f, S^n; ℤ₂) ≃ H^*(D^{2n}, S^{2n-1}; ℤ₂)` (Hatcher, *Algebraic Topology*,
Prop. 2.22; Eilenberg–Steenrod [15]; Adams 1960, §1.1, p. 21).
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.DiskCollar

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.BottomClassAux
open HopfInvariantOne.Specs.ConeRelAux

private lemma diskBoundary_subset_diskCollar (n : ℕ) :
    diskBoundary n ⊆ diskCollar n := by
  rintro y ⟨x, rfl⟩
  have hx : ‖(x : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖ = 1 := by
    have hx' := x.2
    rw [Metric.mem_sphere, dist_zero_right] at hx'
    exact hx'
  change (1 / 2 : ℝ) ≤ ‖(x : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖
  rw [hx]
  norm_num

private lemma diskCollar_norm_pos {n : ℕ} (x : ↥(diskCollar n)) :
    0 < ‖(x.1 : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖ := by
  have hx : (1 / 2 : ℝ) ≤ ‖(x.1 : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖ := x.2
  linarith

private lemma diskCollar_norm_le_one {n : ℕ} (x : ↥(diskCollar n)) :
    ‖(x.1 : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖ ≤ 1 := by
  have hx := x.1.2
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact hx

/-- Radial projection from the closed disk collar `{x ∈ D^{2n} | 1/2 ≤ ‖x‖}`
onto the boundary sphere `diskBoundary n = S^{2n-1}`. -/
private noncomputable def diskCollarRetraction (n : ℕ) :
    C(↥(diskCollar n), ↥(diskBoundary n)) where
  toFun x :=
    let v : EuclideanSpace ℝ (Fin (coneDiskDim n)) := x.1.1
    let s : Sphere (2 * n - 1) :=
      ⟨‖v‖⁻¹ • v, by
        have hpos : 0 < ‖v‖ := diskCollar_norm_pos x
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']⟩
    ⟨sphereToClosedBall (2 * n - 1) s, Set.mem_range_self s⟩
  continuous_toFun := by
    have hval : Continuous (fun x : ↥(diskCollar n) =>
        (x.1 : EuclideanSpace ℝ (Fin (coneDiskDim n)))) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hinv : Continuous (fun x : ↥(diskCollar n) =>
        ‖(x.1 : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖⁻¹) :=
      hval.norm.inv₀ (fun x => (diskCollar_norm_pos x).ne')
    refine Continuous.subtype_mk ?_ _
    refine Continuous.subtype_mk ?_ _
    exact hinv.smul hval

private lemma diskCollarRetraction_comp_incl (n : ℕ) (x : ↥(diskBoundary n)) :
    diskCollarRetraction n (subIncl (diskBoundary_subset_diskCollar n) x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  rcases x.2 with ⟨s, hs⟩
  have hnorm : ‖(x.1 : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖ = 1 := by
    have h1 : (x.1 : EuclideanSpace ℝ (Fin (coneDiskDim n))) = s.1 := by
      rw [← hs]
      rfl
    rw [h1]
    have hs' := s.2
    rw [Metric.mem_sphere, dist_zero_right] at hs'
    exact hs'
  change ‖(x.1 : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖⁻¹ •
      (x.1 : EuclideanSpace ℝ (Fin (coneDiskDim n))) =
    (x.1 : EuclideanSpace ℝ (Fin (coneDiskDim n)))
  rw [hnorm, inv_one, one_smul]

/-- Straight-line radial homotopy from `i ∘ r` (at `t = 0`) to `id` (at `t = 1`)
inside the closed disk collar `diskCollar n`. -/
private noncomputable def diskCollarHomotopy (n : ℕ) :
    ContinuousMap.Homotopy
      ((subIncl (diskBoundary_subset_diskCollar n)).comp (diskCollarRetraction n))
      (ContinuousMap.id ↥(diskCollar n)) where
  toFun p :=
    let t : ℝ := p.1
    let v : EuclideanSpace ℝ (Fin (coneDiskDim n)) := p.2.1.1
    let c : ℝ := (1 - t) * ‖v‖⁻¹ + t
    have ht0 : 0 ≤ t := p.1.2.1
    have ht1 : t ≤ 1 := p.1.2.2
    have hpos : 0 < ‖v‖ := diskCollar_norm_pos p.2
    have hge : (1 / 2 : ℝ) ≤ ‖v‖ := p.2.2
    have hle : ‖v‖ ≤ 1 := diskCollar_norm_le_one p.2
    have hc_nonneg : 0 ≤ c :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (inv_nonneg.mpr hpos.le)) ht0
    have hnorm_w : ‖c • v‖ = (1 - t) + t * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nonneg]
      change ((1 - t) * ‖v‖⁻¹ + t) * ‖v‖ = (1 - t) + t * ‖v‖
      rw [add_mul, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
    ⟨⟨c • v, by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm_w]
        nlinarith⟩,
      by
        change (1 / 2 : ℝ) ≤ ‖c • v‖
        rw [hnorm_w]
        nlinarith⟩
  continuous_toFun := by
    have ht : Continuous (fun p : unitInterval × ↥(diskCollar n) => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hv : Continuous (fun p : unitInterval × ↥(diskCollar n) =>
        (p.2.1 : EuclideanSpace ℝ (Fin (coneDiskDim n)))) :=
      (continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd
    have hinv : Continuous (fun p : unitInterval × ↥(diskCollar n) =>
        ‖(p.2.1 : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖⁻¹) :=
      hv.norm.inv₀ (fun p => (diskCollar_norm_pos p.2).ne')
    have hc : Continuous (fun p : unitInterval × ↥(diskCollar n) =>
        (1 - (p.1 : ℝ)) * ‖(p.2.1 : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖⁻¹ + (p.1 : ℝ)) :=
      ((continuous_const.sub ht).mul hinv).add ht
    refine Continuous.subtype_mk ?_ _
    refine Continuous.subtype_mk ?_ _
    exact hc.smul hv
  map_zero_left x := by
    apply Subtype.ext
    apply Subtype.ext
    change ((1 - (0 : ℝ)) * ‖(x.1 : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖⁻¹ + 0) •
        (x.1 : EuclideanSpace ℝ (Fin (coneDiskDim n))) =
      ‖(x.1 : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖⁻¹ •
        (x.1 : EuclideanSpace ℝ (Fin (coneDiskDim n)))
    simp
  map_one_left x := by
    apply Subtype.ext
    apply Subtype.ext
    change ((1 - (1 : ℝ)) * ‖(x.1 : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖⁻¹ + 1) •
        (x.1 : EuclideanSpace ℝ (Fin (coneDiskDim n))) =
      (x.1 : EuclideanSpace ℝ (Fin (coneDiskDim n)))
    simp

/-- The boundary sphere `diskBoundary n` is a strong deformation retract of the
closed disk collar `diskCollar n`. -/
theorem diskCollar_isDeformRetract (n : ℕ) :
    IsDeformRetract (diskBoundary n) (diskCollar n) :=
  ⟨diskBoundary_subset_diskCollar n,
    diskCollarRetraction n,
    diskCollarRetraction_comp_incl n,
    ⟨diskCollarHomotopy n⟩⟩

/-- Main theorem for `M3H2C2`: the inclusion `diskBoundary n ↪ diskCollar n`
induces bijections on mod 2 singular cohomology in every degree. -/
theorem diskCollarCohoInclBijective (n : ℕ) (hHI : HomotopyInvarianceBundle) :
    CohoInclBijective (diskBoundary n) (diskCollar n) :=
  CohoInclBijective.of_deformRetract (diskCollar_isDeformRetract n) hHI

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.DiskCollar
