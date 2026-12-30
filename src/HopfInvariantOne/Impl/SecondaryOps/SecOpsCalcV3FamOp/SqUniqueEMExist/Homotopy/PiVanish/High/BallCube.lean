import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SerreLift

/-!
# Closed Ball Lifting & Algebraic Collapse `D^{k+1} → S^{k+1}`

Provides:
1. `lift_ball_sk`: lifting a continuous map `ClosedBall m → skSet (emSimpSet (n + 1)) K` across
   `|pathProj n|` via the elementary retraction `Cube m → ClosedBall m`.
2. `sphereCollapse k : C(ClosedBall (k + 1), Sphere (k + 1))`, the algebraic quotient map
   `w ↦ (2 √(1 - ‖w‖²) • w, 1 - 2 ‖w‖²)` collapsing `∂D^{k+1} = S^k` to `southPole k`.
3. `exists_reparamMap_homotopic_id k`: the radial reparameterization `Sphere (k + 1) → Sphere (k + 1)`
   induced by `radialClamp 2`, together with its homotopy to `id`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.BallCube

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SerreLift

private lemma euclid_norm_sq_eq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ i : Fin d, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  congr 1; funext i; rw [Real.norm_eq_abs, sq_abs]

lemma closedBall_norm_le {d : ℕ} (w : ClosedBall d) : ‖w.1‖ ≤ 1 := by
  have h := Metric.mem_closedBall.mp w.2
  rwa [dist_zero_right] at h

private lemma abs_apply_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |v i| ≤ ‖v‖ := by
  have hsq : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [sq_abs, euclid_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  nlinarith [abs_nonneg (v i), norm_nonneg v]

private lemma continuous_euclid_apply {d : ℕ} (i : Fin d) :
    Continuous (fun v : EuclideanSpace ℝ (Fin d) => v i) :=
  (continuous_apply i).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous

private lemma euclid_symm_apply {d : ℕ} (f : Fin d → ℝ) (i : Fin d) :
    (EuclideanSpace.equiv (Fin d) ℝ).symm f i = f i := rfl

/-! ### Part 1: Lifting from `ClosedBall m` via Retraction from `Cube m` -/

/-- Canonical inclusion `ClosedBall m → Cube m` given by `w_i ↦ (w_i + 1) / 2`. -/
noncomputable def ballToCube (m : ℕ) : C(ClosedBall m, Cube m) where
  toFun w i :=
    ⟨(w.1 i + 1) / 2, by
      have hi : |w.1 i| ≤ 1 := le_trans (abs_apply_le_norm w.1 i) (closedBall_norm_le w)
      have hlo : -1 ≤ w.1 i := (abs_le.mp hi).1
      linarith, by
      have hi : |w.1 i| ≤ 1 := le_trans (abs_apply_le_norm w.1 i) (closedBall_norm_le w)
      have hhi : w.1 i ≤ 1 := (abs_le.mp hi).2
      linarith⟩
  continuous_toFun := continuous_pi fun i =>
    Continuous.subtype_mk
      ((((continuous_euclid_apply i).comp continuous_subtype_val).add continuous_const).div_const 2) _

/-- Continuous retraction `Cube m → ClosedBall m` given by `x ↦ (1 / max 1 ‖2x - 1‖) • (2x - 1)`. -/
noncomputable def cubeToBall (m : ℕ) : C(Cube m, ClosedBall m) where
  toFun x :=
    let v : EuclideanSpace ℝ (Fin m) :=
      (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i => 2 * (x i : ℝ) - 1)
    ⟨(1 / max 1 ‖v‖) • v, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
      have hpos : (0 : ℝ) < max 1 ‖v‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖v‖)
      rw [abs_of_pos (one_div_pos.mpr hpos), one_div_mul_eq_div, div_le_one hpos]
      exact le_max_right 1 ‖v‖⟩
  continuous_toFun := by
    let vFun : Cube m → EuclideanSpace ℝ (Fin m) := fun x =>
      (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i => 2 * (x i : ℝ) - 1)
    have hv : Continuous vFun :=
      (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
        (continuous_pi fun i => (continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const)
    have hden : Continuous (fun x => max (1 : ℝ) ‖vFun x‖) :=
      continuous_const.max hv.norm
    have hne : ∀ x, max (1 : ℝ) ‖vFun x‖ ≠ 0 := fun x =>
      ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
    exact Continuous.subtype_mk ((continuous_const.div hden hne).smul hv) _

lemma cubeToBall_ballToCube (m : ℕ) (w : ClosedBall m) :
    cubeToBall m (ballToCube m w) = w := by
  apply Subtype.ext
  have hw : ‖w.1‖ ≤ 1 := closedBall_norm_le w
  have hv : ((EuclideanSpace.equiv (Fin m) ℝ).symm
      (fun i => 2 * ((ballToCube m w i : unitInterval) : ℝ) - 1)) = w.1 := by
    ext i
    change 2 * ((w.1 i + 1) / 2) - 1 = w.1 i
    ring
  change (1 / max 1 ‖(EuclideanSpace.equiv (Fin m) ℝ).symm
      (fun i => 2 * ((ballToCube m w i : unitInterval) : ℝ) - 1)‖) •
    ((EuclideanSpace.equiv (Fin m) ℝ).symm
      (fun i => 2 * ((ballToCube m w i : unitInterval) : ℝ) - 1)) = w.1
  rw [hv, max_eq_left hw, div_one, one_smul]

/-- Every continuous map from `ClosedBall m` into `skSet (emSimpSet (n + 1)) K` lifts continuously
across `geomRealMap (pathProj n)`. -/
theorem lift_ball_sk (n K m : ℕ) (f : C(ClosedBall m, skSet (emSimpSet (n + 1)) K)) :
    ∃ g : C(ClosedBall m, GeomReal (pathEM n)),
      ∀ w : ClosedBall m, geomRealMap (pathProj n) (g w) = (f w).1 := by
  obtain ⟨gCube, hgCube⟩ := lift_cube_sk n K m (f.comp (cubeToBall m))
  refine ⟨gCube.comp (ballToCube m), fun w => ?_⟩
  change geomRealMap (pathProj n) (gCube (ballToCube m w)) = (f w).1
  rw [hgCube (ballToCube m w)]
  change (f (cubeToBall m (ballToCube m w))).1 = (f w).1
  rw [cubeToBall_ballToCube]

/-! ### Part 2: Algebraic Collapse `sphereCollapse k : ClosedBall (k + 1) → Sphere (k + 1)` -/

/-- The south pole `(0, ..., 0, -1)` of `Sphere (k + 1) ⊆ ℝ^{k+2}`. -/
noncomputable def southPole (k : ℕ) : Sphere (k + 1) :=
  ⟨(EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm (Fin.snoc (fun _ : Fin (k + 1) => (0 : ℝ)) (-1)), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin (k + 2),
        ‖((EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm
          (Fin.snoc (fun _ : Fin (k + 1) => (0 : ℝ)) (-1))) i‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_castSucc]
      simp [euclid_symm_apply, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hsum, Real.sqrt_one]⟩

private lemma southPole_last (k : ℕ) : (southPole k).1 (Fin.last (k + 1)) = -1 := by
  simp [southPole, euclid_symm_apply, Fin.snoc_last]

private lemma southPole_castSucc (k : ℕ) (j : Fin (k + 1)) :
    (southPole k).1 j.castSucc = 0 := by
  simp [southPole, euclid_symm_apply, Fin.snoc_castSucc]

/-- Algebraic collapse map `ClosedBall (k + 1) → Sphere (k + 1)`:
`w ↦ (2 √(1 - ‖w‖²) • w, 1 - 2 ‖w‖²)`. -/
noncomputable def sphereCollapse (k : ℕ) : C(ClosedBall (k + 1), Sphere (k + 1)) where
  toFun w :=
    let r2 : ℝ := ‖w.1‖ ^ 2
    let c : ℝ := 2 * Real.sqrt (1 - r2)
    ⟨(EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm
      (Fin.snoc (fun i : Fin (k + 1) => c * w.1 i) (1 - 2 * r2)), by
      have hw : ‖w.1‖ ≤ 1 := closedBall_norm_le w
      have hr2_le : r2 ≤ 1 := by dsimp only [r2]; nlinarith [norm_nonneg w.1]
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin (k + 2),
          ‖((EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm
            (Fin.snoc (fun j : Fin (k + 1) => c * w.1 j) (1 - 2 * r2))) i‖ ^ 2 = 1 := by
        rw [Fin.sum_univ_castSucc]
        simp only [euclid_symm_apply, Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs]
        have h1 : ∑ i : Fin (k + 1), (c * w.1 i) ^ 2 = c ^ 2 * r2 := by
          simp_rw [mul_pow, ← Finset.mul_sum, ← euclid_norm_sq_eq]; rfl
        rw [h1]
        have hc2 : c ^ 2 = 4 * (1 - r2) := by
          dsimp only [c]; rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hr2_le)]; norm_num
        rw [hc2]; ring
      rw [hsum, Real.sqrt_one]⟩
  continuous_toFun := by
    let r2Fun : ClosedBall (k + 1) → ℝ := fun w => ‖w.1‖ ^ 2
    have hr2 : Continuous r2Fun := (continuous_subtype_val.norm).pow 2
    have hc : Continuous (fun w => 2 * Real.sqrt (1 - r2Fun w)) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub hr2))
    refine Continuous.subtype_mk
      ((EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)) _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [Fin.snoc_last] using continuous_const.sub (continuous_const.mul hr2)
    · simpa [Fin.snoc_castSucc] using
        hc.mul ((continuous_euclid_apply j).comp continuous_subtype_val)

private lemma sphereCollapse_last (k : ℕ) (w : ClosedBall (k + 1)) :
    (sphereCollapse k w).1 (Fin.last (k + 1)) = 1 - 2 * ‖w.1‖ ^ 2 := by
  simp [sphereCollapse, euclid_symm_apply, Fin.snoc_last]

private lemma sphereCollapse_castSucc (k : ℕ) (w : ClosedBall (k + 1)) (j : Fin (k + 1)) :
    (sphereCollapse k w).1 j.castSucc = 2 * Real.sqrt (1 - ‖w.1‖ ^ 2) * w.1 j := by
  simp [sphereCollapse, euclid_symm_apply, Fin.snoc_castSucc]

lemma sphereCollapse_of_norm_eq_one (k : ℕ) (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1) :
    sphereCollapse k w = southPole k := by
  apply Subtype.ext; ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [sphereCollapse_last, southPole_last, hw]; norm_num
  · rw [sphereCollapse_castSucc, southPole_castSucc, hw]; simp

lemma sphereCollapse_surjective (k : ℕ) : Function.Surjective (sphereCollapse k) := by
  intro y
  have hy : ‖y.1‖ = 1 := by
    have h := Metric.mem_sphere.mp y.2; rwa [dist_zero_right] at h
  have hsum : (∑ j : Fin (k + 1), (y.1 j.castSucc) ^ 2) + (y.1 (Fin.last (k + 1))) ^ 2 = 1 := by
    have := euclid_norm_sq_eq y.1
    rw [hy, one_pow, Fin.sum_univ_castSucc] at this
    exact this.symm
  set z : ℝ := y.1 (Fin.last (k + 1))
  set S : ℝ := ∑ j : Fin (k + 1), (y.1 j.castSucc) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hz : z = -1
  · let w0 : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single (0 : Fin (k + 1)) 1
    have hw0_norm : ‖w0‖ = 1 := by simp [w0]
    let w0Ball : ClosedBall (k + 1) := ⟨w0, by rw [Metric.mem_closedBall, dist_zero_right, hw0_norm]⟩
    refine ⟨w0Ball, ?_⟩
    rw [sphereCollapse_of_norm_eq_one k w0Ball hw0_norm]
    apply Subtype.ext; ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [southPole_last]; exact hz.symm
    · rw [southPole_castSucc]
      have h0 : S = 0 := by rw [hz] at hsum; linarith
      have hle : (y.1 j.castSucc) ^ 2 ≤ S :=
        Finset.single_le_sum (fun l _ => sq_nonneg (y.1 l.castSucc)) (Finset.mem_univ j)
      rw [h0] at hle
      have hj0 : (y.1 j.castSucc) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      exact (sq_eq_zero_iff.mp hj0).symm
  · have hz_ge : -1 < z := by
      have hsq : z ^ 2 ≤ 1 := by linarith
      by_contra hle
      push_neg at hle
      have hlt : z < -1 := lt_of_le_of_ne hle hz
      nlinarith
    have h1pz : 0 < 2 * (1 + z) := by linarith
    let s : ℝ := 1 / Real.sqrt (2 * (1 + z))
    let w : EuclideanSpace ℝ (Fin (k + 1)) :=
      (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm (fun j => s * y.1 j.castSucc)
    have hw_sq : ‖w‖ ^ 2 = (1 - z) / 2 := by
      rw [euclid_norm_sq_eq]
      simp only [w, euclid_symm_apply, mul_pow, ← Finset.mul_sum]
      have hsum_u : S = 1 - z ^ 2 := by linarith
      change s ^ 2 * S = (1 - z) / 2
      rw [hsum_u]
      have hs2 : s ^ 2 = 1 / (2 * (1 + z)) := by
        dsimp only [s]; rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt h1pz)]
      rw [hs2]
      have hne : 1 + z ≠ 0 := by linarith
      field_simp; ring
    have hw_le : ‖w‖ ≤ 1 := by
      have hsq_le : ‖w‖ ^ 2 ≤ 1 := by rw [hw_sq]; linarith
      nlinarith [norm_nonneg w]
    refine ⟨⟨w, by rw [Metric.mem_closedBall, dist_zero_right]; exact hw_le⟩, ?_⟩
    apply Subtype.ext; ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [sphereCollapse_last]; dsimp only; rw [hw_sq]; ring
    · rw [sphereCollapse_castSucc]; dsimp only
      have hwj : w j = s * y.1 j.castSucc := rfl
      rw [hwj]
      have h1mw : 1 - ‖w‖ ^ 2 = (1 + z) / 2 := by rw [hw_sq]; ring
      rw [h1mw]
      have hprod : 2 * Real.sqrt ((1 + z) / 2) * s = 1 := by
        dsimp only [s]
        have hsqrt_pos : 0 < Real.sqrt (2 * (1 + z)) := Real.sqrt_pos.mpr h1pz
        rw [mul_one_div, div_eq_one_iff_eq (ne_of_gt hsqrt_pos)]
        have hsq : (2 * Real.sqrt ((1 + z) / 2)) ^ 2 = (Real.sqrt (2 * (1 + z))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (le_of_lt h1pz)]; ring
        nlinarith [Real.sqrt_nonneg ((1 + z) / 2), Real.sqrt_nonneg (2 * (1 + z))]
      calc 2 * Real.sqrt ((1 + z) / 2) * (s * y.1 j.castSucc)
          = (2 * Real.sqrt ((1 + z) / 2) * s) * y.1 j.castSucc := by ring
        _ = y.1 j.castSucc := by rw [hprod, one_mul]

lemma sphereCollapse_eq_iff (k : ℕ) (w₁ w₂ : ClosedBall (k + 1)) :
    sphereCollapse k w₁ = sphereCollapse k w₂ ↔
      w₁ = w₂ ∨ (‖w₁.1‖ = 1 ∧ ‖w₂.1‖ = 1) := by
  constructor
  · intro h
    have hlast : 1 - 2 * ‖w₁.1‖ ^ 2 = 1 - 2 * ‖w₂.1‖ ^ 2 := by
      have h' := congrArg (fun y : Sphere (k + 1) => y.1 (Fin.last (k + 1))) h
      dsimp only at h'
      rwa [sphereCollapse_last, sphereCollapse_last] at h'
    have hnorm_sq : ‖w₁.1‖ ^ 2 = ‖w₂.1‖ ^ 2 := by linarith
    have hnorm_eq : ‖w₁.1‖ = ‖w₂.1‖ := by nlinarith [norm_nonneg w₁.1, norm_nonneg w₂.1]
    have hw1_le : ‖w₁.1‖ ≤ 1 := closedBall_norm_le w₁
    by_cases h1 : ‖w₁.1‖ = 1
    · exact Or.inr ⟨h1, hnorm_eq ▸ h1⟩
    · left
      apply Subtype.ext; ext j
      have hc_pos : 0 < 2 * Real.sqrt (1 - ‖w₁.1‖ ^ 2) := by
        have hlt : ‖w₁.1‖ < 1 := lt_of_le_of_ne hw1_le h1
        have hsub : 0 < 1 - ‖w₁.1‖ ^ 2 := by nlinarith [norm_nonneg w₁.1]
        exact mul_pos two_pos (Real.sqrt_pos.mpr hsub)
      have hj : 2 * Real.sqrt (1 - ‖w₁.1‖ ^ 2) * w₁.1 j =
          2 * Real.sqrt (1 - ‖w₂.1‖ ^ 2) * w₂.1 j := by
        have h' := congrArg (fun y : Sphere (k + 1) => y.1 j.castSucc) h
        dsimp only at h'
        rwa [sphereCollapse_castSucc, sphereCollapse_castSucc] at h'
      rw [← hnorm_sq] at hj
      exact mul_left_cancel₀ (ne_of_gt hc_pos) hj
  · rintro (rfl | ⟨h1, h2⟩)
    · rfl
    · rw [sphereCollapse_of_norm_eq_one k w₁ h1, sphereCollapse_of_norm_eq_one k w₂ h2]

lemma isQuotientMap_sphereCollapse (k : ℕ) :
    Topology.IsQuotientMap (sphereCollapse k) := by
  haveI : CompactSpace (ClosedBall (k + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
  exact (sphereCollapse k).continuous.isClosedMap.isQuotientMap
    (sphereCollapse k).continuous (sphereCollapse_surjective k)

/-! ### Part 3: Radial Clamp Homotopy and Induced Reparameterization `Sphere (k + 1) → Sphere (k + 1)` -/

/-- Radial scaling of `ClosedBall (k + 1)` by `c ≥ 1`, clamped at radius `1`. -/
noncomputable def radialClamp {k : ℕ} (c : ℝ) (hc : 1 ≤ c) (w : ClosedBall (k + 1)) :
    ClosedBall (k + 1) :=
  ⟨(c / max 1 (c * ‖w.1‖)) • w.1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have hpos : (0 : ℝ) < max 1 (c * ‖w.1‖) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hnn : 0 ≤ c / max 1 (c * ‖w.1‖) := div_nonneg (by linarith) (le_of_lt hpos)
    rw [abs_of_nonneg hnn, div_mul_eq_mul_div, div_le_one hpos]
    exact le_max_right 1 _⟩

lemma radialClamp_one {k : ℕ} (w : ClosedBall (k + 1)) :
    radialClamp 1 le_rfl w = w := by
  apply Subtype.ext
  have hw : ‖w.1‖ ≤ 1 := closedBall_norm_le w
  change (1 / max 1 (1 * ‖w.1‖)) • w.1 = w.1
  rw [one_mul, max_eq_left hw, div_one, one_smul]

lemma norm_radialClamp_eq_one {k : ℕ} {c : ℝ} (hc : 1 ≤ c) (w : ClosedBall (k + 1))
    (hge : 1 ≤ c * ‖w.1‖) : ‖(radialClamp c hc w).1‖ = 1 := by
  change ‖(c / max 1 (c * ‖w.1‖)) • w.1‖ = 1
  rw [norm_smul, Real.norm_eq_abs, max_eq_right hge]
  have hpos : 0 < c * ‖w.1‖ := lt_of_lt_of_le zero_lt_one hge
  rw [abs_of_nonneg (div_nonneg (by linarith) (le_of_lt hpos)), div_mul_eq_mul_div,
    div_self (ne_of_gt hpos)]

lemma radialClamp_eq_smul {k : ℕ} {c : ℝ} (hc : 1 ≤ c) (w : ClosedBall (k + 1))
    (hle : c * ‖w.1‖ ≤ 1) : (radialClamp c hc w).1 = c • w.1 := by
  change (c / max 1 (c * ‖w.1‖)) • w.1 = c • w.1
  rw [max_eq_left hle, div_one]

/-- The radial reparameterization `Sphere (k + 1) → Sphere (k + 1)` induced by `radialClamp 2`,
together with its homotopy to `id`. -/
theorem exists_reparamMap_homotopic_id (k : ℕ) :
    ∃ r : C(Sphere (k + 1), Sphere (k + 1)),
      (∀ w : ClosedBall (k + 1), r (sphereCollapse k w) = sphereCollapse k (radialClamp 2 (by norm_num) w)) ∧
      ContinuousMap.Homotopic r (ContinuousMap.id (Sphere (k + 1))) := by
  classical
  haveI : CompactSpace (ClosedBall (k + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
  let qProd : unitInterval × ClosedBall (k + 1) → unitInterval × Sphere (k + 1) :=
    Prod.map id (sphereCollapse k)
  have hqProd_cont : Continuous qProd := continuous_id.prodMap (sphereCollapse k).continuous
  have hqProd_surj : Function.Surjective qProd :=
    Function.Surjective.prodMap Function.surjective_id (sphereCollapse_surjective k)
  have hqProd : Topology.IsQuotientMap qProd :=
    hqProd_cont.isClosedMap.isQuotientMap hqProd_cont hqProd_surj
  let Hpre : unitInterval × ClosedBall (k + 1) → Sphere (k + 1) := fun p =>
    sphereCollapse k (radialClamp (2 - (p.1 : ℝ)) (by linarith [p.1.2.2]) p.2)
  have hHpre_cont : Continuous Hpre := by
    refine (sphereCollapse k).continuous.comp (Continuous.subtype_mk ?_ _)
    let cFun : unitInterval × ClosedBall (k + 1) → ℝ := fun p => 2 - (p.1 : ℝ)
    have hc : Continuous cFun := continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    have hden : Continuous (fun p : unitInterval × ClosedBall (k + 1) =>
        max (1 : ℝ) (cFun p * ‖p.2.1‖)) :=
      continuous_const.max (hc.mul (continuous_subtype_val.comp continuous_snd).norm)
    have hne : ∀ p : unitInterval × ClosedBall (k + 1), max (1 : ℝ) (cFun p * ‖p.2.1‖) ≠ 0 :=
      fun p => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
    exact (hc.div hden hne).smul (continuous_subtype_val.comp continuous_snd)
  have hHpre_resp : ∀ p₁ p₂, qProd p₁ = qProd p₂ → Hpre p₁ = Hpre p₂ := by
    rintro ⟨s₁, w₁⟩ ⟨s₂, w₂⟩ h
    have hs : s₁ = s₂ := congrArg Prod.fst h
    subst hs
    have hw : sphereCollapse k w₁ = sphereCollapse k w₂ := congrArg Prod.snd h
    rcases (sphereCollapse_eq_iff k w₁ w₂).mp hw with rfl | ⟨h1, h2⟩
    · rfl
    · have hc : 1 ≤ 2 - (s₁ : ℝ) := by linarith [s₁.2.2]
      dsimp only [Hpre]
      rw [sphereCollapse_of_norm_eq_one k _ (norm_radialClamp_eq_one hc w₁ (by rw [h1, mul_one]; exact hc)),
          sphereCollapse_of_norm_eq_one k _ (norm_radialClamp_eq_one hc w₂ (by rw [h2, mul_one]; exact hc))]
  let Hfun : unitInterval × Sphere (k + 1) → Sphere (k + 1) :=
    fun p => Hpre (Classical.choose (hqProd_surj p))
  have hH_comp : ∀ p, Hfun (qProd p) = Hpre p := fun p =>
    hHpre_resp _ p (Classical.choose_spec (hqProd_surj (qProd p)))
  have hH_cont : Continuous Hfun := by
    rw [hqProd.continuous_iff]
    exact hHpre_cont.congr fun p => (hH_comp p).symm
  let r : C(Sphere (k + 1), Sphere (k + 1)) :=
    ⟨fun y => Hfun (0, y), hH_cont.comp (continuous_const.prod_mk continuous_id)⟩
  refine ⟨r, fun w => ?_, ⟨⟨⟨Hfun, hH_cont⟩, fun y => rfl, fun y => ?_⟩⟩⟩
  · change Hfun (qProd (0, w)) = _
    rw [hH_comp (0, w)]
    dsimp only [Hpre]
    congr 1; apply Subtype.ext
    change ((2 - (0 : ℝ)) / max 1 ((2 - (0 : ℝ)) * ‖w.1‖)) • w.1 =
      (2 / max 1 (2 * ‖w.1‖)) • w.1
    norm_num
  · obtain ⟨w, rfl⟩ := sphereCollapse_surjective k y
    change Hfun (qProd (1, w)) = sphereCollapse k w
    rw [hH_comp (1, w)]
    dsimp only [Hpre]
    congr 1
    have h1 : radialClamp (2 - ((1 : unitInterval) : ℝ)) (by norm_num) w = radialClamp 1 le_rfl w := by
      apply Subtype.ext
      change ((2 - (1 : ℝ)) / max 1 ((2 - (1 : ℝ)) * ‖w.1‖)) • w.1 =
        (1 / max 1 (1 * ‖w.1‖)) • w.1
      norm_num
    rw [h1, radialClamp_one]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.BallCube
