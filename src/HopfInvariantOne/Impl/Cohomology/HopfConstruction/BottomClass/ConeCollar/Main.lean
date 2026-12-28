import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Basic
import HopfInvariantOne.Specs.BottomClassAux
import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.HopfInvariantOneGoal

/-!
# Strong Deformation Retraction of the Mapping-Cylinder Collar onto the Bottom Cell (`M3H2C3`)

Proves that for every `n : ℕ` and continuous attaching map `f : S^{2n-1} → S^n`, the bottom
cell `bottomSet n f = Set.range (mappingConeInr f)` is a strong deformation retract of the
closed mapping-cylinder collar `coneCollar n f = (mappingConeInl f) '' (diskCollar n) ∪ bottomSet n f`
inside `MappingCone f`, and hence the inclusion induces bijections on mod 2 singular cohomology
in every degree (Hatcher, *Algebraic Topology*, Prop. 2.22; Adams 1960, §1.1, p. 21).

## Proof Strategy

1. Define the continuous radial scaling factor `radialFactor s = 1 / max s (1 / 2)` and the
   straight-line radial homotopy `radialScale t s = (1 - t) * radialFactor s + t` on `[0, 1]`.
   For every `x ∈ ClosedBall (p + 1)` and `t ∈ [0, 1]`, `radialScale t ‖x‖ • x` stays inside
   `ClosedBall (p + 1)`, fixes the boundary sphere `‖x‖ = 1` pointwise, preserves `diskCollar n`,
   maps `diskCollar n` onto the boundary sphere at `t = 0`, and equals `x` at `t = 1`.
2. Curry this family into a continuous map `(ClosedBall (p + 1) ⊕ Y) → C(unitInterval, MappingCone f)`
   that respects `MappingConeRel f`, lift it via `Quot.lift` and `continuous_quot_lift` to
   `C(MappingCone f, C(unitInterval, MappingCone f))`, and uncurry using `ContinuousEval.continuous_eval`
   (as `unitInterval` is locally compact) to obtain a global continuous homotopy on `MappingCone f`.
3. Restricting to `coneCollar n f` yields `IsDeformRetract (bottomSet n f) (coneCollar n f)`,
   and `ConeRelAux.CohoInclBijective.of_deformRetract` concludes the proof.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ConeCollar

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.BottomClassAux
open HopfInvariantOne.Specs.ConeRelAux

/-! ### Radial scaling and homotopy on the closed ball -/

private noncomputable def radialFactor (s : ℝ) : ℝ :=
  1 / max s (1 / 2)

private lemma radialFactor_pos (s : ℝ) : 0 < radialFactor s := by
  unfold radialFactor
  exact div_pos one_pos (lt_of_lt_of_le (by norm_num) (le_max_right s _))

private lemma radialFactor_one : radialFactor 1 = 1 := by
  unfold radialFactor
  norm_num

private lemma radialFactor_mul_le_one (s : ℝ) : radialFactor s * s ≤ 1 := by
  unfold radialFactor
  have hpos : (0 : ℝ) < max s (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right s _)
  rw [one_div, inv_mul_le_iff₀ hpos, mul_one]
  exact le_max_left s (1 / 2)

private lemma radialFactor_mul_eq_one {s : ℝ} (hs : (1 / 2 : ℝ) ≤ s) :
    radialFactor s * s = 1 := by
  unfold radialFactor
  rw [max_eq_left hs, one_div_mul_cancel (by linarith)]

private lemma continuous_radialFactor : Continuous radialFactor :=
  continuous_const.div (continuous_id.max continuous_const) fun s =>
    ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right s (1 / 2)))

private noncomputable def radialScale (t : unitInterval) (s : ℝ) : ℝ :=
  (1 - (t : ℝ)) * radialFactor s + (t : ℝ)

private lemma radialScale_nonneg (t : unitInterval) (s : ℝ) : 0 ≤ radialScale t s := by
  unfold radialScale
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr t.2.2) (le_of_lt (radialFactor_pos s)))
    t.2.1

private lemma radialScale_zero (s : ℝ) : radialScale 0 s = radialFactor s := by
  simp [radialScale]

private lemma radialScale_one (s : ℝ) : radialScale 1 s = 1 := by
  simp [radialScale]

private lemma radialScale_at_one (t : unitInterval) : radialScale t 1 = 1 := by
  unfold radialScale
  rw [radialFactor_one]
  ring

private lemma continuous_radialScale :
    Continuous (fun p : unitInterval × ℝ => radialScale p.1 p.2) :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_radialFactor.comp continuous_snd)).add
    (continuous_subtype_val.comp continuous_fst)

private noncomputable def radialBallMap (d : ℕ) (t : unitInterval) (x : ClosedBall d) :
    ClosedBall d :=
  ⟨radialScale t ‖x.1‖ • x.1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (radialScale_nonneg t ‖x.1‖)]
    have hx : ‖x.1‖ ≤ 1 := by
      have h := x.2
      rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hrf : radialFactor ‖x.1‖ * ‖x.1‖ ≤ 1 := radialFactor_mul_le_one ‖x.1‖
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hEq : radialScale t ‖x.1‖ * ‖x.1‖ =
        (1 - (t : ℝ)) * (radialFactor ‖x.1‖ * ‖x.1‖) + (t : ℝ) * ‖x.1‖ := by
      unfold radialScale
      ring
    rw [hEq]
    nlinarith⟩

private lemma continuous_radialBallMap (d : ℕ) :
    Continuous (fun p : ClosedBall d × unitInterval => radialBallMap d p.2 p.1) := by
  refine Continuous.subtype_mk ?_ _
  have hscale : Continuous (fun p : ClosedBall d × unitInterval => radialScale p.2 ‖p.1.1‖) :=
    continuous_radialScale.comp
      (continuous_snd.prod_mk (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)))
  exact hscale.smul (continuous_subtype_val.comp continuous_fst)

private lemma radialBallMap_sphere (p : ℕ) (t : unitInterval) (s : Sphere p) :
    radialBallMap (p + 1) t (sphereToClosedBall p s) = sphereToClosedBall p s := by
  apply Subtype.ext
  have hs : ‖(sphereToClosedBall p s).1‖ = 1 := by
    have h := s.2
    rwa [Metric.mem_sphere, dist_zero_right] at h
  show radialScale t ‖(sphereToClosedBall p s).1‖ • (sphereToClosedBall p s).1 =
    (sphereToClosedBall p s).1
  rw [hs, radialScale_at_one, one_smul]

private lemma radialBallMap_one (d : ℕ) (x : ClosedBall d) :
    radialBallMap d 1 x = x := by
  apply Subtype.ext
  show radialScale 1 ‖x.1‖ • x.1 = x.1
  rw [radialScale_one, one_smul]

private lemma radialBallMap_zero_norm_eq_one (n : ℕ) {x : ClosedBall (coneDiskDim n)}
    (hx : x ∈ diskCollar n) :
    ‖(radialBallMap (coneDiskDim n) 0 x).1‖ = 1 := by
  show ‖radialScale 0 ‖x.1‖ • x.1‖ = 1
  rw [radialScale_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_of_lt (radialFactor_pos _))]
  exact radialFactor_mul_eq_one hx

private lemma radialBallMap_mem_diskCollar (n : ℕ) (t : unitInterval)
    {x : ClosedBall (coneDiskDim n)} (hx : x ∈ diskCollar n) :
    radialBallMap (coneDiskDim n) t x ∈ diskCollar n := by
  show (1 / 2 : ℝ) ≤ ‖radialScale t ‖x.1‖ • x.1‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (radialScale_nonneg t ‖x.1‖)]
  have hrf : radialFactor ‖x.1‖ * ‖x.1‖ = 1 := radialFactor_mul_eq_one hx
  have hEq : radialScale t ‖x.1‖ * ‖x.1‖ =
      (1 - (t : ℝ)) * (radialFactor ‖x.1‖ * ‖x.1‖) + (t : ℝ) * ‖x.1‖ := by
    unfold radialScale
    ring
  rw [hEq, hrf, mul_one]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hx' : (1 / 2 : ℝ) ≤ ‖x.1‖ := hx
  nlinarith

/-! ### Induced continuous homotopy on `MappingCone f` via compact-open adjunction -/

private noncomputable def preHomotopy {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) :
    ClosedBall (p + 1) ⊕ Y → C(unitInterval, MappingCone f)
  | Sum.inl x =>
      ⟨fun t => mappingConeInl f (radialBallMap (p + 1) t x),
        (mappingConeInl f).continuous.comp
          ((continuous_radialBallMap (p + 1)).comp (continuous_const.prod_mk continuous_id))⟩
  | Sum.inr y => ContinuousMap.const unitInterval (mappingConeInr f y)

private lemma continuous_preHomotopy {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) : Continuous (preHomotopy f) := by
  rw [continuous_sum_dom]
  constructor
  · exact ContinuousMap.continuous_of_continuous_uncurry _
      ((mappingConeInl f).continuous.comp (continuous_radialBallMap (p + 1)))
  · exact ContinuousMap.continuous_of_continuous_uncurry _
      ((mappingConeInr f).continuous.comp continuous_fst)

private noncomputable def coneHomotopyCurried {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) : C(MappingCone f, C(unitInterval, MappingCone f)) where
  toFun := Quot.lift (preHomotopy f) (by
    intro a b hrel
    cases hrel with
    | glue s =>
      ext t
      change mappingConeInl f (radialBallMap (p + 1) t (sphereToClosedBall p s)) =
        mappingConeInr f (f s)
      rw [radialBallMap_sphere]
      exact Quot.sound (MappingConeRel.glue s))
  continuous_toFun := continuous_quot_lift _ (continuous_preHomotopy f)

private noncomputable def coneHomotopyFun {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) (q : unitInterval × MappingCone f) : MappingCone f :=
  coneHomotopyCurried f q.2 q.1

private lemma continuous_coneHomotopyFun {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) : Continuous (coneHomotopyFun f) :=
  ContinuousEval.continuous_eval.comp
    (((coneHomotopyCurried f).continuous.comp continuous_snd).prod_mk continuous_fst)

private lemma coneHomotopyFun_inl {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) (t : unitInterval) (x : ClosedBall (p + 1)) :
    coneHomotopyFun f (t, mappingConeInl f x) =
      mappingConeInl f (radialBallMap (p + 1) t x) := by
  simp [coneHomotopyFun, coneHomotopyCurried, preHomotopy, mappingConeInl]

private lemma coneHomotopyFun_inr {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) (t : unitInterval) (y : Y) :
    coneHomotopyFun f (t, mappingConeInr f y) = mappingConeInr f y := by
  simp [coneHomotopyFun, coneHomotopyCurried, preHomotopy, mappingConeInr]

private lemma coneHomotopyFun_one {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) (z : MappingCone f) :
    coneHomotopyFun f (1, z) = z := by
  refine Quot.inductionOn z ?_
  intro u
  cases u with
  | inl x =>
    have h := coneHomotopyFun_inl f 1 x
    rw [radialBallMap_one] at h
    exact h
  | inr y =>
    exact coneHomotopyFun_inr f 1 y

private lemma coneHomotopyFun_zero_mem_bottomSet (n : ℕ)
    (f : C(Sphere (2 * n - 1), Sphere n)) {z : MappingCone f}
    (hz : z ∈ coneCollar n f) :
    coneHomotopyFun f (0, z) ∈ bottomSet n f := by
  rcases hz with ⟨x, hx, rfl⟩ | ⟨y, rfl⟩
  · let s : Sphere (2 * n - 1) :=
      ⟨(radialBallMap (coneDiskDim n) 0 x).1, by
        rw [Metric.mem_sphere, dist_zero_right]
        exact radialBallMap_zero_norm_eq_one n hx⟩
    have hEq : radialBallMap (coneDiskDim n) 0 x = sphereToClosedBall (2 * n - 1) s := by
      apply Subtype.ext
      rfl
    refine ⟨f s, ?_⟩
    rw [coneHomotopyFun_inl, hEq]
    exact (Quot.sound (MappingConeRel.glue s)).symm
  · exact ⟨y, (coneHomotopyFun_inr f 0 y).symm⟩

private lemma coneHomotopyFun_mem_coneCollar (n : ℕ)
    (f : C(Sphere (2 * n - 1), Sphere n)) (t : unitInterval) {z : MappingCone f}
    (hz : z ∈ coneCollar n f) :
    coneHomotopyFun f (t, z) ∈ coneCollar n f := by
  rcases hz with ⟨x, hx, rfl⟩ | ⟨y, rfl⟩
  · exact Or.inl ⟨radialBallMap (coneDiskDim n) t x, radialBallMap_mem_diskCollar n t hx,
      (coneHomotopyFun_inl f t x).symm⟩
  · exact Or.inr ⟨y, (coneHomotopyFun_inr f t y).symm⟩

/-! ### Strong deformation retraction and main theorem (`M3H2C3`) -/

private lemma coneCollar_isDeformRetract (n : ℕ)
    (f : C(Sphere (2 * n - 1), Sphere n)) :
    IsDeformRetract (bottomSet n f) (coneCollar n f) := by
  have hAB : bottomSet n f ⊆ coneCollar n f := Set.subset_union_right
  let r : C(↥(coneCollar n f), ↥(bottomSet n f)) :=
    { toFun := fun z => ⟨coneHomotopyFun f (0, z.1), coneHomotopyFun_zero_mem_bottomSet n f z.2⟩
      continuous_toFun :=
        ((continuous_coneHomotopyFun f).comp
          (continuous_const.prod_mk continuous_subtype_val)).subtype_mk _ }
  refine ⟨hAB, r, ?_, ⟨?_⟩⟩
  · rintro ⟨_, y, rfl⟩
    apply Subtype.ext
    exact coneHomotopyFun_inr f 0 y
  · exact
      { toFun := fun q =>
          ⟨coneHomotopyFun f (q.1, q.2.1), coneHomotopyFun_mem_coneCollar n f q.1 q.2.2⟩
        continuous_toFun :=
          ((continuous_coneHomotopyFun f).comp
            (continuous_fst.prod_mk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun z => by
          apply Subtype.ext
          rfl
        map_one_left := fun z => by
          apply Subtype.ext
          exact coneHomotopyFun_one f z.1 }

/-- The inclusion `bottomSet n f ↪ coneCollar n f` induces bijections on mod 2 singular
cohomology in every degree (Hatcher, *Algebraic Topology*, Prop. 2.22). -/
theorem coneCollarCohoInclBijective (n : ℕ)
    (f : C(Sphere (2 * n - 1), Sphere n))
    (hHI : HomotopyInvarianceBundle) :
    CohoInclBijective (bottomSet n f) (coneCollar n f) :=
  CohoInclBijective.of_deformRetract (coneCollar_isDeformRetract n f) hHI

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ConeCollar
