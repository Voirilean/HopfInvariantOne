import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic

/-!
# Hemisphere Decomposition Geometry for `S^n` (`n ≥ 1`)

Constructs the thickened northern hemisphere `upperBand n = {x ∈ S^n | x_n ≥ -1/2}`,
the open northern hemisphere `openNorth n = {x ∈ S^n | x_n > 0}`, the closed southern
hemisphere `southHemi n = (openNorth n)ᶜ`, and the equatorial collar
`equatorBand n = {x ∈ southHemi n | x ∈ upperBand n}`, proving:
1. `PathConnectedSpace (Sphere n)` for `n ≥ 1`;
2. `closure (openNorth n) ⊆ interior (upperBand n)` (excision hypothesis);
3. `upperBand n` and `southHemi n` are contractible (hence also path-connected);
4. `equatorBand (m + 1)` is homotopy equivalent to `Sphere m`.
-/

namespace HopfInvariantOne.Impl.Cohomology.SphereCoho

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles

/-! ### Euclidean Space Norm & Pole Helpers -/

lemma euclideanSpace_norm_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ i : Fin d, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

lemma sphere_norm_eq_one {n : ℕ} (x : Sphere n) : ‖x.1‖ = 1 := by
  have hx := x.2
  rw [Metric.mem_sphere, dist_zero_right] at hx
  exact hx

lemma sphere_sum_sq_eq_one {n : ℕ} (x : Sphere n) :
    ∑ i : Fin (n + 1), (x.1 i) ^ 2 = 1 := by
  rw [← euclideanSpace_norm_sq, sphere_norm_eq_one, one_pow]

/-- Normalize a nonzero vector in `ℝ^{n+1}` onto `Sphere n`. -/
noncomputable def normalizeVec {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1))) (hv : v ≠ 0) :
    Sphere n :=
  ⟨‖v‖⁻¹ • v, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

/-- North pole `(0, ..., 0, 1) ∈ S^n`. -/
noncomputable def northPole (n : ℕ) : Sphere n :=
  ⟨(EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (fun i => if i = Fin.last n then 1 else 0), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have h : ∑ i : Fin (n + 1),
        ‖((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
          (fun j => if j = Fin.last n then (1 : ℝ) else 0)) i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h, Real.sqrt_one]⟩

/-- South pole `(0, ..., 0, -1) ∈ S^n`. -/
noncomputable def southPole (n : ℕ) : Sphere n :=
  ⟨(EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (fun i => if i = Fin.last n then -1 else 0), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have h : ∑ i : Fin (n + 1),
        ‖((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
          (fun j => if j = Fin.last n then (-1 : ℝ) else 0)) i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h, Real.sqrt_one]⟩

/-- Equatorial point `(1, 0, ..., 0) ∈ S^n` (for `n ≥ 1`, its last coordinate is `0`). -/
noncomputable def eqPt (n : ℕ) : Sphere n :=
  ⟨(EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (fun i => if i = 0 then 1 else 0), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have h : ∑ i : Fin (n + 1),
        ‖((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
          (fun j => if j = 0 then (1 : ℝ) else 0)) i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h, Real.sqrt_one]⟩

lemma northPole_apply (n : ℕ) (i : Fin (n + 1)) :
    (northPole n).1 i = if i = Fin.last n then 1 else 0 := rfl

lemma southPole_apply (n : ℕ) (i : Fin (n + 1)) :
    (southPole n).1 i = if i = Fin.last n then -1 else 0 := rfl

lemma eqPt_apply (n : ℕ) (i : Fin (n + 1)) :
    (eqPt n).1 i = if i = 0 then 1 else 0 := rfl

/-! ### Path-Connectedness of `S^n` (`n ≥ 1`) -/

/-- If `x.1 + y.1 ≠ 0` on `S^n`, then `(1 - t) • x.1 + t • y.1 ≠ 0` for all `t ∈ [0, 1]`. -/
lemma convex_combo_ne_zero {n : ℕ} {x y : Sphere n} (hxy : x.1 + y.1 ≠ 0)
    (t : unitInterval) : (1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1 ≠ 0 := by
  intro h0
  have heq : (1 - (t : ℝ)) • x.1 = -((t : ℝ) • y.1) := eq_neg_of_add_eq_zero_left h0
  have hnorm := congrArg norm heq
  rw [norm_neg, norm_smul, norm_smul, sphere_norm_eq_one, sphere_norm_eq_one, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr t.2.2), abs_of_nonneg t.2.1] at hnorm
  have ht : (t : ℝ) = 1 / 2 := by linarith
  rw [ht] at h0
  have hhalf : ((1 / 2 : ℝ) • (x.1 + y.1)) = 0 := by
    rw [smul_add]
    convert h0 using 2
    norm_num
  rcases smul_eq_zero.mp hhalf with h1 | h2
  · norm_num at h1
  · exact hxy h2

/-- Normalized straight-line path between non-antipodal points on `S^n`. -/
noncomputable def sphereArc {n : ℕ} {x y : Sphere n} (hxy : x.1 + y.1 ≠ 0) : Path x y where
  toFun t := normalizeVec ((1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1) (convex_combo_ne_zero hxy t)
  continuous_toFun := by
    let v : unitInterval → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun t => (1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1
    have hv_cont : Continuous v :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    have hv_ne : ∀ t, ‖v t‖ ≠ 0 := fun t => norm_ne_zero_iff.mpr (convex_combo_ne_zero hxy t)
    exact Continuous.subtype_mk ((hv_cont.norm.inv₀ hv_ne).smul hv_cont) _
  source' := by
    apply Subtype.ext
    simp [normalizeVec, sphere_norm_eq_one]
  target' := by
    apply Subtype.ext
    simp [normalizeVec, sphere_norm_eq_one]

/-- `S^n` is path-connected for every `n ≥ 1`. -/
theorem sphere_pathConnected (n : ℕ) (hn : 1 ≤ n) : PathConnectedSpace (Sphere n) := by
  refine ⟨⟨northPole n⟩, fun x y => ?_⟩
  suffices h : ∀ z : Sphere n, Joined z (northPole n) by
    exact (h x).trans (h y).symm
  intro z
  by_cases hz : z.1 + (northPole n).1 ≠ 0
  · exact ⟨sphereArc hz⟩
  · push_neg at hz
    have h0ne : (0 : Fin (n + 1)) ≠ Fin.last n := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    have hzeq : z.1 + (eqPt n).1 ≠ 0 := by
      intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0) h
      have hz0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0) hz
      simp [northPole_apply, eqPt_apply, h0ne] at h0 hz0
      linarith
    have heqnp : (eqPt n).1 + (northPole n).1 ≠ 0 := by
      intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0) h
      simp [northPole_apply, eqPt_apply, h0ne] at h0
    exact (Joined.trans ⟨sphereArc hzeq⟩ ⟨sphereArc heqnp⟩)

/-! ### Hemisphere Sets and Excision Condition -/

/-- Thickened closed northern hemisphere `A = {x ∈ S^n | x_n ≥ -1/2}`. -/
def upperBand (n : ℕ) : Set (Sphere n) :=
  { x | (-1 / 2 : ℝ) ≤ x.1 (Fin.last n) }

/-- Open northern hemisphere `U = {x ∈ S^n | x_n > 0}`. -/
def openNorth (n : ℕ) : Set (Sphere n) :=
  { x | (0 : ℝ) < x.1 (Fin.last n) }

/-- Closed southern hemisphere `H_- = S^n \ U = {x ∈ S^n | x_n ≤ 0}`. -/
abbrev southHemi (n : ℕ) : Set (Sphere n) := (openNorth n)ᶜ

/-- Equatorial collar `B = A \ U` inside `southHemi n`. -/
abbrev equatorBand (n : ℕ) : Set (southHemi n) :=
  { x : southHemi n | (x : Sphere n) ∈ upperBand n }

lemma continuous_lastCoord (n : ℕ) : Continuous (fun x : Sphere n => x.1 (Fin.last n)) :=
  (EuclideanSpace.proj (Fin.last n)).continuous.comp continuous_subtype_val

/-- Excision hypothesis: `closure (openNorth n) ⊆ interior (upperBand n)`. -/
theorem closure_openNorth_subset_interior_upperBand (n : ℕ) :
    closure (openNorth n) ⊆ interior (upperBand n) := by
  have hcl : closure (openNorth n) ⊆ { x : Sphere n | (0 : ℝ) ≤ x.1 (Fin.last n) } :=
    closure_minimal (fun x (hx : (0 : ℝ) < x.1 (Fin.last n)) => le_of_lt hx)
      (isClosed_le continuous_const (continuous_lastCoord n))
  have hint : { x : Sphere n | (-1 / 2 : ℝ) < x.1 (Fin.last n) } ⊆ interior (upperBand n) :=
    interior_maximal (fun x (hx : (-1 / 2 : ℝ) < x.1 (Fin.last n)) => le_of_lt hx)
      (isOpen_lt continuous_const (continuous_lastCoord n))
  intro x hx
  have h0 : (0 : ℝ) ≤ x.1 (Fin.last n) := hcl hx
  exact hint (by show (-1 / 2 : ℝ) < x.1 (Fin.last n); linarith)

/-! ### Contractibility of `upperBand n` and `southHemi n` -/

lemma norm_sq_combo_northPole {n : ℕ} (t : ℝ) (x : Sphere n) :
    ‖(1 - t) • (northPole n).1 + t • x.1‖ ^ 2 =
      (1 - t) ^ 2 + 2 * t * (1 - t) * x.1 (Fin.last n) + t ^ 2 := by
  rw [euclideanSpace_norm_sq]
  have hsum :
      (∑ i : Fin (n + 1), (((1 - t) • (northPole n).1 + t • x.1) i) ^ 2) =
      (1 - t) ^ 2 * (∑ i : Fin (n + 1), ((northPole n).1 i) ^ 2) +
      2 * t * (1 - t) * (∑ i : Fin (n + 1), (northPole n).1 i * x.1 i) +
      t ^ 2 * (∑ i : Fin (n + 1), (x.1 i) ^ 2) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum, sphere_sum_sq_eq_one, sphere_sum_sq_eq_one, mul_one, mul_one]
  have hdot : ∑ i : Fin (n + 1), (northPole n).1 i * x.1 i = x.1 (Fin.last n) := by
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp [northPole_apply]
    · intro b _ hb; simp [northPole_apply, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdot]

lemma norm_sq_combo_southPole {n : ℕ} (t : ℝ) (x : Sphere n) :
    ‖(1 - t) • (southPole n).1 + t • x.1‖ ^ 2 =
      (1 - t) ^ 2 - 2 * t * (1 - t) * x.1 (Fin.last n) + t ^ 2 := by
  rw [euclideanSpace_norm_sq]
  have hsum :
      (∑ i : Fin (n + 1), (((1 - t) • (southPole n).1 + t • x.1) i) ^ 2) =
      (1 - t) ^ 2 * (∑ i : Fin (n + 1), ((southPole n).1 i) ^ 2) +
      2 * t * (1 - t) * (∑ i : Fin (n + 1), (southPole n).1 i * x.1 i) +
      t ^ 2 * (∑ i : Fin (n + 1), (x.1 i) ^ 2) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum, sphere_sum_sq_eq_one, sphere_sum_sq_eq_one, mul_one, mul_one]
  have hdot : ∑ i : Fin (n + 1), (southPole n).1 i * x.1 i = -x.1 (Fin.last n) := by
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp [southPole_apply]
    · intro b _ hb; simp [southPole_apply, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdot]
  ring

/-- The north pole lies in `upperBand n`. -/
noncomputable def upperBandNorth (n : ℕ) : upperBand n :=
  ⟨northPole n, by show (-1 / 2 : ℝ) ≤ (northPole n).1 (Fin.last n); simp [northPole_apply]; norm_num⟩

/-- `upperBand n` is contractible to `northPole n`. -/
noncomputable def upperBandContractible (n : ℕ) :
    ContinuousMap.Homotopy
      (ContinuousMap.const (upperBand n) (upperBandNorth n))
      (ContinuousMap.id (upperBand n)) where
  toFun tx :=
    let t := tx.1
    let x := tx.2
    have hne : (northPole n).1 + x.1.1 ≠ 0 := by
      intro h
      have hlast := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v (Fin.last n)) h
      simp [northPole_apply] at hlast
      have hx : (-1 / 2 : ℝ) ≤ x.1.1 (Fin.last n) := x.2
      linarith
    let p := normalizeVec ((1 - (t : ℝ)) • (northPole n).1 + (t : ℝ) • x.1.1)
      (convex_combo_ne_zero hne t)
    ⟨p, by
      show (-1 / 2 : ℝ) ≤ p.1 (Fin.last n)
      have hv_pos : 0 < ‖(1 - (t : ℝ)) • (northPole n).1 + (t : ℝ) • x.1.1‖ :=
        norm_pos_iff.mpr (convex_combo_ne_zero hne t)
      have hp_last : p.1 (Fin.last n) =
          ‖(1 - (t : ℝ)) • (northPole n).1 + (t : ℝ) • x.1.1‖⁻¹ *
            ((1 - (t : ℝ)) + (t : ℝ) * x.1.1 (Fin.last n)) := by
        simp [p, normalizeVec, northPole_apply]
        ring
      rw [hp_last]
      set s : ℝ := (t : ℝ)
      set c : ℝ := x.1.1 (Fin.last n)
      set r : ℝ := ‖(1 - s) • (northPole n).1 + s • x.1.1‖
      have hs0 : 0 ≤ s := t.2.1
      have hs1 : s ≤ 1 := t.2.2
      have hc : -1 / 2 ≤ c := x.2
      by_cases hnum : 0 ≤ (1 - s) + s * c
      · have : 0 ≤ r⁻¹ * ((1 - s) + s * c) := mul_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)) hnum
        linarith
      · push_neg at hnum
        have hr_sq : r ^ 2 = (1 - s) ^ 2 + 2 * s * (1 - s) * c + s ^ 2 :=
          norm_sq_combo_northPole s x.1
        have hsq : 4 * ((1 - s) + s * c) ^ 2 ≤ r ^ 2 := by
          rw [hr_sq]
          nlinarith [sq_nonneg (1 - s), sq_nonneg s, sq_nonneg (2 * c + 1)]
        have hle : -2 * ((1 - s) + s * c) ≤ r := by
          nlinarith [sq_nonneg (r + 2 * ((1 - s) + s * c))]
        rw [← mul_le_mul_iff_of_pos_left hv_pos, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hv_pos),
          one_mul]
        linarith⟩
  continuous_toFun := by
    let v : unitInterval × upperBand n → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun tx => (1 - (tx.1 : ℝ)) • (northPole n).1 + (tx.1 : ℝ) • tx.2.1.1
    have hv_cont : Continuous v :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
    have hv_ne : ∀ tx, ‖v tx‖ ≠ 0 := by
      intro tx
      apply norm_ne_zero_iff.mpr
      refine convex_combo_ne_zero ?_ tx.1
      intro h
      have hlast := congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) => w (Fin.last n)) h
      simp [northPole_apply] at hlast
      have hx : (-1 / 2 : ℝ) ≤ tx.2.1.1 (Fin.last n) := tx.2.2
      linarith
    exact Continuous.subtype_mk (Continuous.subtype_mk ((hv_cont.norm.inv₀ hv_ne).smul hv_cont) _) _
  map_zero_left x := by
    apply Subtype.ext; apply Subtype.ext
    simp [normalizeVec, upperBandNorth, sphere_norm_eq_one]
  map_one_left x := by
    apply Subtype.ext; apply Subtype.ext
    simp [normalizeVec, sphere_norm_eq_one]

/-- `upperBand n` is path-connected (being contractible). -/
theorem upperBand_pathConnected (n : ℕ) : PathConnectedSpace (upperBand n) := by
  refine ⟨⟨upperBandNorth n⟩, fun x y => ?_⟩
  suffices h : ∀ z : upperBand n, Joined (upperBandNorth n) z by
    exact (h x).symm.trans (h y)
  intro z
  exact ⟨{
    toFun := fun t => upperBandContractible n (t, z)
    continuous_toFun := (upperBandContractible n).continuous.comp (continuous_id.prod_mk continuous_const)
    source' := (upperBandContractible n).map_zero_left z
    target' := (upperBandContractible n).map_one_left z }⟩

/-- The south pole lies in `southHemi n`. -/
noncomputable def southHemiSouth (n : ℕ) : southHemi n :=
  ⟨southPole n, by
    show ¬ (0 : ℝ) < (southPole n).1 (Fin.last n)
    simp [southPole_apply]⟩

/-- `southHemi n` is contractible to `southPole n`. -/
noncomputable def southHemiContractible (n : ℕ) :
    ContinuousMap.Homotopy
      (ContinuousMap.const (southHemi n) (southHemiSouth n))
      (ContinuousMap.id (southHemi n)) where
  toFun tx :=
    let t := tx.1
    let x := tx.2
    have hne : (southPole n).1 + x.1.1 ≠ 0 := by
      intro h
      have hlast := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v (Fin.last n)) h
      simp [southPole_apply] at hlast
      have hx : x.1.1 (Fin.last n) ≤ 0 := not_lt.mp x.2
      linarith
    let p := normalizeVec ((1 - (t : ℝ)) • (southPole n).1 + (t : ℝ) • x.1.1)
      (convex_combo_ne_zero hne t)
    ⟨p, by
      show ¬ (0 : ℝ) < p.1 (Fin.last n)
      rw [not_lt]
      have hv_pos : 0 < ‖(1 - (t : ℝ)) • (southPole n).1 + (t : ℝ) • x.1.1‖ :=
        norm_pos_iff.mpr (convex_combo_ne_zero hne t)
      have hp_last : p.1 (Fin.last n) =
          ‖(1 - (t : ℝ)) • (southPole n).1 + (t : ℝ) • x.1.1‖⁻¹ *
            (-(1 - (t : ℝ)) + (t : ℝ) * x.1.1 (Fin.last n)) := by
        simp [p, normalizeVec, southPole_apply]
        ring
      rw [hp_last]
      have hx : x.1.1 (Fin.last n) ≤ 0 := not_lt.mp x.2
      have hnum : -(1 - (t : ℝ)) + (t : ℝ) * x.1.1 (Fin.last n) ≤ 0 := by
        nlinarith [t.2.1, t.2.2]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hv_pos)) hnum⟩
  continuous_toFun := by
    let v : unitInterval × southHemi n → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun tx => (1 - (tx.1 : ℝ)) • (southPole n).1 + (tx.1 : ℝ) • tx.2.1.1
    have hv_cont : Continuous v :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
    have hv_ne : ∀ tx, ‖v tx‖ ≠ 0 := by
      intro tx
      apply norm_ne_zero_iff.mpr
      refine convex_combo_ne_zero ?_ tx.1
      intro h
      have hlast := congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) => w (Fin.last n)) h
      simp [southPole_apply] at hlast
      have hx : tx.2.1.1 (Fin.last n) ≤ 0 := not_lt.mp tx.2.2
      linarith
    exact Continuous.subtype_mk (Continuous.subtype_mk ((hv_cont.norm.inv₀ hv_ne).smul hv_cont) _) _
  map_zero_left x := by
    apply Subtype.ext; apply Subtype.ext
    simp [normalizeVec, southHemiSouth, sphere_norm_eq_one]
  map_one_left x := by
    apply Subtype.ext; apply Subtype.ext
    simp [normalizeVec, sphere_norm_eq_one]

/-- `southHemi n` is path-connected (being contractible). -/
theorem southHemi_pathConnected (n : ℕ) : PathConnectedSpace (southHemi n) := by
  refine ⟨⟨southHemiSouth n⟩, fun x y => ?_⟩
  suffices h : ∀ z : southHemi n, Joined (southHemiSouth n) z by
    exact (h x).symm.trans (h y)
  intro z
  exact ⟨{
    toFun := fun t => southHemiContractible n (t, z)
    continuous_toFun := (southHemiContractible n).continuous.comp (continuous_id.prod_mk continuous_const)
    source' := (southHemiContractible n).map_zero_left z
    target' := (southHemiContractible n).map_one_left z }⟩

/-! ### Homotopy Equivalence `equatorBand (m + 1) ≃ₕ Sphere m` -/

/-- Drop the last coordinate `ℝ^{m+2} → ℝ^{m+1}`. -/
noncomputable def dropLastVec (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 2))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (fun i => v i.castSucc)

lemma continuous_dropLastVec (m : ℕ) : Continuous (dropLastVec m) := by
  rw [← (EuclideanSpace.equiv (Fin (m + 1)) ℝ).comp_continuous_iff]
  refine continuous_pi fun i => ?_
  exact (EuclideanSpace.proj i.castSucc).continuous

lemma norm_sq_dropLastVec (m : ℕ) (x : Sphere (m + 1)) :
    ‖dropLastVec m x.1‖ ^ 2 + (x.1 (Fin.last (m + 1))) ^ 2 = 1 := by
  have h := sphere_sum_sq_eq_one x
  rw [Fin.sum_univ_castSucc] at h
  rw [euclideanSpace_norm_sq]
  exact h

lemma dropLastVec_ne_zero_of_equatorBand (m : ℕ) (x : equatorBand (m + 1)) :
    dropLastVec m x.1.1.1 ≠ 0 := by
  intro h0
  have hsq := norm_sq_dropLastVec m x.1.1
  rw [h0, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
  have h1 : (-1 / 2 : ℝ) ≤ x.1.1.1 (Fin.last (m + 1)) := x.2
  have h2 : x.1.1.1 (Fin.last (m + 1)) ≤ 0 := not_lt.mp x.1.2
  nlinarith

/-- Retraction `equatorBand (m + 1) → Sphere m`. -/
noncomputable def equatorRetract (m : ℕ) : C(equatorBand (m + 1), Sphere m) where
  toFun x := normalizeVec (dropLastVec m x.1.1.1) (dropLastVec_ne_zero_of_equatorBand m x)
  continuous_toFun := by
    let v : equatorBand (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun x => dropLastVec m x.1.1.1
    have hv_cont : Continuous v :=
      (continuous_dropLastVec m).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
    have hv_ne : ∀ x, ‖v x‖ ≠ 0 :=
      fun x => norm_ne_zero_iff.mpr (dropLastVec_ne_zero_of_equatorBand m x)
    exact Continuous.subtype_mk ((hv_cont.norm.inv₀ hv_ne).smul hv_cont) _

/-- Append a real coordinate `c` to a vector in `ℝ^{m+1}` to get a vector in `ℝ^{m+2}`. -/
noncomputable def snocVec (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) (c : ℝ) :
    EuclideanSpace ℝ (Fin (m + 2)) :=
  (EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm (Fin.snoc (fun i => v i) c)

@[simp]
lemma snocVec_last (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) (c : ℝ) :
    snocVec m v c (Fin.last (m + 1)) = c := by
  simp [snocVec]

@[simp]
lemma snocVec_castSucc (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) (c : ℝ) (j : Fin (m + 1)) :
    snocVec m v c j.castSucc = v j := by
  simp [snocVec]

lemma continuous_snocVec (m : ℕ) : Continuous (fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ =>
    snocVec m p.1 p.2) := by
  rw [← (EuclideanSpace.equiv (Fin (m + 2)) ℝ).comp_continuous_iff]
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · convert continuous_snd using 1
    ext p
    simp [snocVec]
  · convert (EuclideanSpace.proj j).continuous.comp continuous_fst using 1
    ext p
    simp [snocVec]

lemma norm_sq_snocVec (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) (c : ℝ) :
    ‖snocVec m v c‖ ^ 2 = ‖v‖ ^ 2 + c ^ 2 := by
  rw [euclideanSpace_norm_sq, euclideanSpace_norm_sq, Fin.sum_univ_castSucc]
  simp

/-- Equatorial inclusion `Sphere m → equatorBand (m + 1)` given by `y ↦ (y, 0)`. -/
noncomputable def equatorIncl (m : ℕ) : C(Sphere m, equatorBand (m + 1)) where
  toFun y :=
    ⟨⟨⟨snocVec m y.1 0, by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖snocVec m y.1 0‖ ^ 2 = 1 := by
        rw [norm_sq_snocVec, sphere_norm_eq_one, one_pow, zero_pow two_ne_zero, add_zero]
      nlinarith [norm_nonneg (snocVec m y.1 0)]⟩, by
      show ¬ (0 : ℝ) < (snocVec m y.1 0) (Fin.last (m + 1))
      simp⟩, by
      show (-1 / 2 : ℝ) ≤ (snocVec m y.1 0) (Fin.last (m + 1))
      simp; norm_num⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
    exact (continuous_snocVec m).comp (continuous_subtype_val.prod_mk continuous_const)

lemma equatorRetract_comp_equatorIncl (m : ℕ) :
    (equatorRetract m).comp (equatorIncl m) = ContinuousMap.id (Sphere m) := by
  ext y i
  have hdrop : dropLastVec m (snocVec m y.1 0) = y.1 := by
    ext j
    simp [dropLastVec]
  simp [equatorRetract, equatorIncl, normalizeVec, hdrop, sphere_norm_eq_one]

/-- Deformation retraction homotopy `equatorIncl ∘ equatorRetract ≃ id` on `equatorBand (m + 1)`. -/
noncomputable def equatorHomotopy (m : ℕ) :
    ContinuousMap.Homotopy
      ((equatorIncl m).comp (equatorRetract m))
      (ContinuousMap.id (equatorBand (m + 1))) where
  toFun tx :=
    let t : ℝ := tx.1
    let x := tx.2
    let c : ℝ := x.1.1.1 (Fin.last (m + 1))
    let v : EuclideanSpace ℝ (Fin (m + 1)) := dropLastVec m x.1.1.1
    let s : ℝ := Real.sqrt (1 - (t * c) ^ 2) / ‖v‖
    ⟨⟨⟨snocVec m (s • v) (t * c), by
      rw [Metric.mem_sphere, dist_zero_right]
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (dropLastVec_ne_zero_of_equatorBand m x)
      have hc1 : (-1 / 2 : ℝ) ≤ c := x.2
      have hc2 : c ≤ 0 := not_lt.mp x.1.2
      have ht0 : 0 ≤ t := tx.1.2.1
      have ht1 : t ≤ 1 := tx.1.2.2
      have htc1 : -1 / 2 ≤ t * c := by nlinarith
      have htc2 : t * c ≤ 0 := by nlinarith
      have h1sub : 0 ≤ 1 - (t * c) ^ 2 := by nlinarith [sq_nonneg (t * c)]
      have hsq : ‖snocVec m (s • v) (t * c)‖ ^ 2 = 1 := by
        rw [norm_sq_snocVec, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        have hs_sq : s ^ 2 * ‖v‖ ^ 2 = 1 - (t * c) ^ 2 := by
          dsimp only [s]
          rw [div_pow, Real.sq_sqrt h1sub, div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hv_pos))]
        linarith
      nlinarith [norm_nonneg (snocVec m (s • v) (t * c))]⟩, by
      show ¬ (0 : ℝ) < (snocVec m (s • v) (t * c)) (Fin.last (m + 1))
      rw [snocVec_last, not_lt]
      have hc2 : c ≤ 0 := not_lt.mp x.1.2
      exact mul_nonpos_of_nonneg_of_nonpos tx.1.2.1 hc2⟩, by
      show (-1 / 2 : ℝ) ≤ (snocVec m (s • v) (t * c)) (Fin.last (m + 1))
      rw [snocVec_last]
      have hc1 : (-1 / 2 : ℝ) ≤ c := x.2
      have hc2 : c ≤ 0 := not_lt.mp x.1.2
      nlinarith [tx.1.2.1, tx.1.2.2]⟩
  continuous_toFun := by
    let cfun : unitInterval × equatorBand (m + 1) → ℝ :=
      fun tx => tx.2.1.1.1 (Fin.last (m + 1))
    let vfun : unitInterval × equatorBand (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun tx => dropLastVec m tx.2.1.1.1
    have hc_cont : Continuous cfun :=
      (continuous_lastCoord (m + 1)).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have hv_cont : Continuous vfun :=
      (continuous_dropLastVec m).comp
        (continuous_subtype_val.comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
    have hv_ne : ∀ tx, ‖vfun tx‖ ≠ 0 :=
      fun tx => norm_ne_zero_iff.mpr (dropLastVec_ne_zero_of_equatorBand m tx.2)
    have htc_cont : Continuous (fun tx : unitInterval × equatorBand (m + 1) =>
        (tx.1 : ℝ) * cfun tx) :=
      (continuous_subtype_val.comp continuous_fst).mul hc_cont
    have hs_cont : Continuous (fun tx : unitInterval × equatorBand (m + 1) =>
        Real.sqrt (1 - ((tx.1 : ℝ) * cfun tx) ^ 2) / ‖vfun tx‖) :=
      (Real.continuous_sqrt.comp (continuous_const.sub (htc_cont.pow 2))).div hv_cont.norm hv_ne
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
    exact (continuous_snocVec m).comp ((hs_cont.smul hv_cont).prod_mk htc_cont)
  map_zero_left x := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext i
    simp only [ContinuousMap.comp_apply, equatorIncl, equatorRetract, normalizeVec,
      ContinuousMap.coe_mk, Set.Icc.coe_zero, zero_mul, sq, mul_zero, sub_zero, Real.sqrt_one,
      one_div]
  map_one_left x := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext i
    have hv_pos : 0 < ‖dropLastVec m x.1.1.1‖ :=
      norm_pos_iff.mpr (dropLastVec_ne_zero_of_equatorBand m x)
    have hsq := norm_sq_dropLastVec m x.1.1
    have hsqrt : Real.sqrt (1 - (1 * x.1.1.1 (Fin.last (m + 1))) ^ 2) =
        ‖dropLastVec m x.1.1.1‖ := by
      have : 1 - (1 * x.1.1.1 (Fin.last (m + 1))) ^ 2 = ‖dropLastVec m x.1.1.1‖ ^ 2 := by linarith
      rw [this, Real.sqrt_sq (le_of_lt hv_pos)]
    have hs1 : Real.sqrt (1 - (1 * x.1.1.1 (Fin.last (m + 1))) ^ 2) /
        ‖dropLastVec m x.1.1.1‖ = 1 := by
      rw [hsqrt, div_self (ne_of_gt hv_pos)]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · change snocVec m _ _ j.castSucc = x.1.1.1 j.castSucc
      rw [snocVec_castSucc]
      simp only [Set.Icc.coe_one]
      rw [hs1, one_smul]
      rfl

/-- `equatorBand (m + 1)` is nonempty (contains the image of `northPole m`). -/
noncomputable def equatorBandPt (m : ℕ) : equatorBand (m + 1) :=
  equatorIncl m (northPole m)

/-- `H^k(equatorBand (m + 1); ℤ₂) ≃ₗ H^k(Sphere m; ℤ₂)` via `hHI`. -/
noncomputable def equatorBandCohomologyEquiv (hHI : HomotopyInvarianceBundle) (m k : ℕ) :
    SingCohomology (equatorBand (m + 1)) k ≃ₗ[ZMod 2] SingCohomology (Sphere m) k :=
  cohomologyEquivOfHomotopyEquiv hHI (equatorIncl m) (equatorRetract m)
    (equatorHomotopy m)
    (by
      rw [equatorRetract_comp_equatorIncl]
      exact ContinuousMap.Homotopy.refl _)
    k

end HopfInvariantOne.Impl.Cohomology.SphereCoho
