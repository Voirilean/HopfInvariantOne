import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.Aux
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.Excision.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Main
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Homeomorph

/-!
# Cube–Ball Pair Homeomorphism and Rank-1 Relative Cohomology of Cube Products

Proves:
1. `cubeToBall m : UnitCube (m + 1) ≃ₜ ClosedBall (m + 1)` mapping `cubeBdry (m + 1)`
   onto `Metric.sphere 0 1`, inducing
   `cubeProdToBallProd m : (UnitCube (m + 1) × UnitCube (m + 1)) ≃ₜ (ClosedBall (m + 1) × ClosedBall (m + 1))`
   preserving `cubeProdRightBdry ↔ diskProdRightBdry` and `cubeProdLeftBdry ↔ diskProdLeftBdry`.
2. For `m ≥ 1`, both `RelSingCohomology (UnitCube (m + 1) × UnitCube (m + 1)) (cubeProdRightBdry (m + 1)) (m + 1)`
   and `RelSingCohomology (UnitCube (m + 1) × UnitCube (m + 1)) (cubeProdLeftBdry (m + 1)) (m + 1)`
   have `Module.finrank (ZMod 2) = 1`.
3. `eq_of_finrank_one_zmod2`: any two nonzero vectors in a 1-dimensional `ZMod 2`-vector space are equal.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.CubePair

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.CupSquareFromSlicesAux
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.Aux

/-! ### `L∞` norm and radial rescaling `[-1, 1]^{m+1} ≃ₜ D^{m+1}` -/

/-- The `L∞` norm on `EuclideanSpace ℝ (Fin (m + 1))`. -/
noncomputable def linfNorm {m : ℕ} (v : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  ‖(EuclideanSpace.equiv (Fin (m + 1)) ℝ) v‖

lemma linfNorm_nonneg {m : ℕ} (v : EuclideanSpace ℝ (Fin (m + 1))) : 0 ≤ linfNorm v :=
  norm_nonneg _

lemma linfNorm_eq_zero {m : ℕ} (v : EuclideanSpace ℝ (Fin (m + 1))) :
    linfNorm v = 0 ↔ v = 0 := by
  rw [linfNorm, norm_eq_zero]
  exact (EuclideanSpace.equiv (Fin (m + 1)) ℝ).map_eq_zero_iff

lemma linfNorm_smul {m : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    linfNorm (c • v) = |c| * linfNorm v := by
  simp [linfNorm, norm_smul, Real.norm_eq_abs]

lemma continuous_linfNorm (m : ℕ) : Continuous (linfNorm (m := m)) :=
  continuous_norm.comp (EuclideanSpace.equiv (Fin (m + 1)) ℝ).continuous

lemma abs_apply_le_linfNorm {m : ℕ} (v : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    |v i| ≤ linfNorm v := by
  simpa [linfNorm, Real.norm_eq_abs] using
    norm_le_pi_norm ((EuclideanSpace.equiv (Fin (m + 1)) ℝ) v) i

lemma linfNorm_le_iff {m : ℕ} {v : EuclideanSpace ℝ (Fin (m + 1))} {c : ℝ} (hc : 0 ≤ c) :
    linfNorm v ≤ c ↔ ∀ i : Fin (m + 1), |v i| ≤ c := by
  simpa [linfNorm, Real.norm_eq_abs] using
    pi_norm_le_iff_of_nonneg (x := (EuclideanSpace.equiv (Fin (m + 1)) ℝ) v) hc

lemma linfNorm_le_norm {m : ℕ} (v : EuclideanSpace ℝ (Fin (m + 1))) :
    linfNorm v ≤ ‖v‖ := by
  rw [linfNorm_le_iff (norm_nonneg v)]
  intro i
  have hsq : (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simpa [Real.norm_eq_abs] using
      Finset.single_le_sum (f := fun j : Fin (m + 1) => (v j) ^ 2)
        (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg v)] at h1

lemma norm_le_sqrt_mul_linfNorm {m : ℕ} (v : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖v‖ ≤ Real.sqrt (m + 1 : ℝ) * linfNorm v := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt (m + 1 : ℝ) * linfNorm v) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m + 1)]
    calc ∑ i : Fin (m + 1), ‖v i‖ ^ 2
        ≤ ∑ _ : Fin (m + 1), (linfNorm v) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_linfNorm v i) 2
      _ = (m + 1 : ℝ) * (linfNorm v) ^ 2 := by simp
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg v),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (linfNorm_nonneg v))] at h1

/-- Radial rescaling `[-1, 1]^{m+1} → D^{m+1}`: `v ↦ (‖v‖_∞ / ‖v‖_2) • v`. -/
noncomputable def radFwd {m : ℕ} (v : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (linfNorm v / ‖v‖) • v

/-- Inverse radial rescaling `D^{m+1} → [-1, 1]^{m+1}`: `w ↦ (‖w‖_2 / ‖w‖_∞) • w`. -/
noncomputable def radInv {m : ℕ} (w : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (‖w‖ / linfNorm w) • w

lemma norm_radFwd {m : ℕ} (v : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖radFwd v‖ = linfNorm v := by
  by_cases hv : v = 0
  · subst hv; simp [radFwd, linfNorm]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [radFwd, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (linfNorm_nonneg v) (le_of_lt hpos)),
      div_mul_cancel₀ _ (ne_of_gt hpos)]

lemma linfNorm_radInv {m : ℕ} (w : EuclideanSpace ℝ (Fin (m + 1))) :
    linfNorm (radInv w) = ‖w‖ := by
  by_cases hw : w = 0
  · subst hw; simp [radInv, linfNorm]
  · have hne : linfNorm w ≠ 0 := (linfNorm_eq_zero w).not.mpr hw
    have hpos : 0 < linfNorm w := lt_of_le_of_ne (linfNorm_nonneg w) hne.symm
    rw [radInv, linfNorm_smul,
      abs_of_nonneg (div_nonneg (norm_nonneg w) (le_of_lt hpos)),
      div_mul_cancel₀ _ hne]

lemma radInv_radFwd {m : ℕ} (v : EuclideanSpace ℝ (Fin (m + 1))) :
    radInv (radFwd v) = v := by
  by_cases hv : v = 0
  · subst hv; simp [radFwd, radInv]
  · have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hlinf : linfNorm v ≠ 0 := (linfNorm_eq_zero v).not.mpr hv
    have hcoeff : 0 < linfNorm v / ‖v‖ :=
      div_pos (lt_of_le_of_ne (linfNorm_nonneg v) hlinf.symm) (norm_pos_iff.mpr hv)
    unfold radInv
    rw [norm_radFwd, radFwd, linfNorm_smul, abs_of_pos hcoeff, smul_smul]
    have h1 : linfNorm v / (linfNorm v / ‖v‖ * linfNorm v) * (linfNorm v / ‖v‖) = 1 := by
      field_simp; ring
    rw [h1, one_smul]

lemma radFwd_radInv {m : ℕ} (w : EuclideanSpace ℝ (Fin (m + 1))) :
    radFwd (radInv w) = w := by
  by_cases hw : w = 0
  · subst hw; simp [radFwd, radInv]
  · have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hlinf : linfNorm w ≠ 0 := (linfNorm_eq_zero w).not.mpr hw
    have hcoeff : 0 < ‖w‖ / linfNorm w :=
      div_pos (norm_pos_iff.mpr hw) (lt_of_le_of_ne (linfNorm_nonneg w) hlinf.symm)
    unfold radFwd
    rw [linfNorm_radInv, radInv, norm_smul, Real.norm_eq_abs, abs_of_pos hcoeff, smul_smul]
    have h1 : ‖w‖ / (‖w‖ / linfNorm w * ‖w‖) * (‖w‖ / linfNorm w) = 1 := by
      field_simp; ring
    rw [h1, one_smul]

lemma continuous_radFwd (m : ℕ) : Continuous (radFwd (m := m)) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx => ?_⟩
    rw [dist_zero_right] at hx
    have h0 : radFwd (0 : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by simp [radFwd]
    rw [h0, dist_zero_right, norm_radFwd]
    exact lt_of_le_of_lt (linfNorm_le_norm x) hx
  · exact (((continuous_linfNorm m).continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.mpr hv)).smul continuousAt_id)

lemma continuous_radInv (m : ℕ) : Continuous (radInv (m := m)) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hs : 0 < Real.sqrt (m + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    refine ⟨ε / Real.sqrt (m + 1 : ℝ), div_pos hε hs, fun x hx => ?_⟩
    rw [dist_zero_right] at hx
    have h0 : radInv (0 : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by simp [radInv]
    rw [h0, dist_zero_right]
    calc ‖radInv x‖
        ≤ Real.sqrt (m + 1 : ℝ) * linfNorm (radInv x) := norm_le_sqrt_mul_linfNorm _
      _ = Real.sqrt (m + 1 : ℝ) * ‖x‖ := by rw [linfNorm_radInv]
      _ < Real.sqrt (m + 1 : ℝ) * (ε / Real.sqrt (m + 1 : ℝ)) := mul_lt_mul_of_pos_left hx hs
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hs)
  · exact ((continuous_norm.continuousAt.div (continuous_linfNorm m).continuousAt
      ((linfNorm_eq_zero w).not.mpr hw)).smul continuousAt_id)

/-! ### Homeomorphism `UnitCube (m + 1) ≃ₜ ClosedBall (m + 1)` -/

noncomputable def cubeToEuclid {m : ℕ} (x : UnitCube (m + 1)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (fun i => 2 * (x i : ℝ) - 1)

lemma cubeToEuclid_apply {m : ℕ} (x : UnitCube (m + 1)) (i : Fin (m + 1)) :
    cubeToEuclid x i = 2 * (x i : ℝ) - 1 := rfl

lemma continuous_cubeToEuclid (m : ℕ) : Continuous (cubeToEuclid (m := m)) :=
  (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.comp
    (continuous_pi fun i =>
      (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const)

lemma linfNorm_cubeToEuclid_le_one {m : ℕ} (x : UnitCube (m + 1)) :
    linfNorm (cubeToEuclid x) ≤ 1 := by
  rw [linfNorm_le_iff zero_le_one]
  intro i
  rw [cubeToEuclid_apply, abs_le]
  have h0 : 0 ≤ (x i : ℝ) := (x i).2.1
  have h1 : (x i : ℝ) ≤ 1 := (x i).2.2
  constructor <;> linarith

lemma linfNorm_cubeToEuclid_eq_one_iff {m : ℕ} (x : UnitCube (m + 1)) :
    linfNorm (cubeToEuclid x) = 1 ↔ x ∈ cubeBdry (m + 1) := by
  constructor
  · intro h
    by_contra hnot
    have hlt : ∀ i : Fin (m + 1), |cubeToEuclid x i| < 1 := by
      intro i
      rw [cubeToEuclid_apply, abs_lt]
      have h0 : 0 ≤ (x i : ℝ) := (x i).2.1
      have h1 : (x i : ℝ) ≤ 1 := (x i).2.2
      have hne0 : (x i : ℝ) ≠ 0 := fun hz => hnot (Set.mem_iUnion.mpr ⟨i, Or.inl hz⟩)
      have hne1 : (x i : ℝ) ≠ 1 := fun ho => hnot (Set.mem_iUnion.mpr ⟨i, Or.inr ho⟩)
      have hpos : 0 < (x i : ℝ) := lt_of_le_of_ne h0 hne0.symm
      have hlt1 : (x i : ℝ) < 1 := lt_of_le_of_ne h1 hne1
      constructor <;> linarith
    let c : ℝ := Finset.univ.sup' ⟨(0 : Fin (m + 1)), Finset.mem_univ _⟩
      (fun i => |cubeToEuclid x i|)
    have hc_nn : 0 ≤ c := le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun i => |cubeToEuclid x i|) (Finset.mem_univ (0 : Fin (m + 1))))
    have hc_lt : c < 1 := (Finset.sup'_lt_iff _).mpr fun i _ => hlt i
    have hle : linfNorm (cubeToEuclid x) ≤ c := by
      rw [linfNorm_le_iff hc_nn]
      intro i
      exact Finset.le_sup' (f := fun j => |cubeToEuclid x j|) (Finset.mem_univ i)
    linarith
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    have hge : 1 ≤ linfNorm (cubeToEuclid x) := by
      have habs : |cubeToEuclid x i| = 1 := by
        rw [cubeToEuclid_apply]
        rcases hi with h0 | h1
        · rw [h0]; norm_num
        · rw [h1]; norm_num
      rw [← habs]
      exact abs_apply_le_linfNorm (cubeToEuclid x) i
    exact le_antisymm (linfNorm_cubeToEuclid_le_one x) hge

private lemma closedBall_norm_le_one {m : ℕ} (w : ClosedBall (m + 1)) : ‖w.1‖ ≤ 1 := by
  have hw : w.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := w.2
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  exact hw

private noncomputable def ballToCube (m : ℕ) (w : ClosedBall (m + 1)) : UnitCube (m + 1) :=
  fun i =>
    ⟨(radInv w.1 i + 1) / 2, by
      have habs : |radInv w.1 i| ≤ 1 := by
        calc |radInv w.1 i|
            ≤ linfNorm (radInv w.1) := abs_apply_le_linfNorm (radInv w.1) i
          _ = ‖w.1‖ := linfNorm_radInv w.1
          _ ≤ 1 := closedBall_norm_le_one w
      rw [abs_le] at habs
      constructor <;> linarith⟩

/-- Homeomorphism `UnitCube (m + 1) ≃ₜ ClosedBall (m + 1)` via radial rescaling. -/
noncomputable def cubeToBall (m : ℕ) : UnitCube (m + 1) ≃ₜ ClosedBall (m + 1) where
  toFun x :=
    ⟨radFwd (cubeToEuclid x), by
      rw [Metric.mem_closedBall, dist_zero_right, norm_radFwd]
      exact linfNorm_cubeToEuclid_le_one x⟩
  invFun := ballToCube m
  left_inv x := by
    funext i
    apply Subtype.ext
    change (radInv (radFwd (cubeToEuclid x)) i + 1) / 2 = (x i : ℝ)
    rw [radInv_radFwd, cubeToEuclid_apply]
    ring
  right_inv w := by
    apply Subtype.ext
    have heq : cubeToEuclid (ballToCube m w) = radInv w.1 := by
      funext i
      rw [cubeToEuclid_apply]
      change 2 * ((radInv w.1 i + 1) / 2) - 1 = radInv w.1 i
      ring
    change radFwd (cubeToEuclid (ballToCube m w)) = w.1
    rw [heq, radFwd_radInv]
  continuous_toFun :=
    ((continuous_radFwd m).comp (continuous_cubeToEuclid m)).subtype_mk (fun x => by
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖radFwd (cubeToEuclid x)‖ ≤ 1
      rw [norm_radFwd]
      exact linfNorm_cubeToEuclid_le_one x)
  continuous_invFun := by
    apply continuous_pi; intro i
    apply Continuous.subtype_mk
    have h1 : Continuous (fun w : ClosedBall (m + 1) => radInv w.1 i) :=
      (continuous_apply i).comp
        ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).continuous.comp
          ((continuous_radInv m).comp continuous_subtype_val))
    exact (h1.add continuous_const).div_const 2

theorem cubeToBall_mem_sphere_iff (m : ℕ) (x : UnitCube (m + 1)) :
    (cubeToBall m x).1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↔
      x ∈ cubeBdry (m + 1) := by
  rw [Metric.mem_sphere, dist_zero_right]
  change ‖radFwd (cubeToEuclid x)‖ = 1 ↔ x ∈ cubeBdry (m + 1)
  rw [norm_radFwd]
  exact linfNorm_cubeToEuclid_eq_one_iff x

/-- Product homeomorphism `(I^{m+1} × I^{m+1}) ≃ₜ (D^{m+1} × D^{m+1})`. -/
noncomputable def cubeProdToBallProd (m : ℕ) :
    (UnitCube (m + 1) × UnitCube (m + 1)) ≃ₜ (ClosedBall (m + 1) × ClosedBall (m + 1)) :=
  Homeomorph.prodCongr (cubeToBall m) (cubeToBall m)

theorem cubeProdToBallProd_mem_rightBdry_iff (m : ℕ) (p : UnitCube (m + 1) × UnitCube (m + 1)) :
    cubeProdToBallProd m p ∈ diskProdRightBdry (m + 1) ↔ p ∈ cubeProdRightBdry (m + 1) :=
  cubeToBall_mem_sphere_iff m p.2

theorem cubeProdToBallProd_mem_leftBdry_iff (m : ℕ) (p : UnitCube (m + 1) × UnitCube (m + 1)) :
    cubeProdToBallProd m p ∈ diskProdLeftBdry (m + 1) ↔ p ∈ cubeProdLeftBdry (m + 1) :=
  cubeToBall_mem_sphere_iff m p.1

/-! ### Contractibility and `finrank = 1` for cube-product relative cohomology -/

private lemma cohomologyMap_id_eq {X : Type} [TopologicalSpace X] (k : ℕ) :
    cohomologyMap (ContinuousMap.id X) k = LinearMap.id := by
  apply LinearMap.ext; intro x
  cases k with
  | zero =>
      apply Subtype.ext; rfl
  | succ n =>
      induction x using Submodule.Quotient.induction_on with
      | _ φ =>
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk φ
          congr 1

private lemma cohomologyMap_comp_eq {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (k : ℕ) :
    cohomologyMap (g.comp f) k = (cohomologyMap f k).comp (cohomologyMap g k) := by
  apply LinearMap.ext; intro x
  cases k with
  | zero =>
      apply Subtype.ext; rfl
  | succ n =>
      induction x using Submodule.Quotient.induction_on with
      | _ φ =>
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
          congr 1

/-- `H^k(PUnit; ℤ₂)` is trivial for every `k ≥ 1`. -/
private lemma subsingleton_cohomology_punit_succ (k : ℕ) :
    Subsingleton (SingCohomology PUnit (k + 1)) := by
  let c : ∀ n : ℕ, SingSimplex PUnit n := fun _ => ContinuousMap.const _ PUnit.unit
  have huniq : ∀ {n : ℕ} (σ : SingSimplex PUnit n), σ = c n := fun σ => by ext t
  refine ⟨fun x y => ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | _ φ =>
    induction y using Submodule.Quotient.induction_on with
    | _ ψ =>
      change Submodule.Quotient.mk φ = Submodule.Quotient.mk ψ
      rw [Submodule.Quotient.eq]
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hker_zero : ∀ z : LinearMap.ker (coboundary PUnit (k + 1)), z.1 = 0 := by
          intro z
          ext σ
          rw [huniq σ]
          have hz := congrFun (LinearMap.mem_ker.mp z.2) (c (k + 2))
          change ∑ j : Fin (k + 3), z.1 ((c (k + 2)).comp (faceMap j)) = 0 at hz
          have hcomp : ∀ j : Fin (k + 3), (c (k + 2)).comp (faceMap j) = c (k + 1) :=
            fun j => huniq _
          simp_rw [hcomp, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hz
          have hodd : ((k + 3 : ℕ) : ZMod 2) = 1 := by
            have hk : k + 3 = 2 * (r + 1) + 1 := by omega
            rw [hk]; push_cast
            have h2 : (2 : ZMod 2) = 0 := rfl
            rw [h2]; simp
          rw [nsmul_eq_mul, hodd, one_mul] at hz
          exact hz
        refine ⟨0, ?_⟩
        apply Subtype.ext
        rw [map_zero]
        change (0 : SingCochain PUnit (k + 1)) = φ.1 - ψ.1
        rw [hker_zero φ, hker_zero ψ, sub_zero]
      · refine ⟨fun _ => (φ.1 - ψ.1) (c (k + 1)), ?_⟩
        apply Subtype.ext; ext σ
        rw [huniq σ]
        change ∑ _ : Fin (k + 2), (φ.1 - ψ.1) (c (k + 1)) = (φ.1 - ψ.1) (c (k + 1))
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hodd : ((k + 2 : ℕ) : ZMod 2) = 1 := by
          have hk : k + 2 = 2 * (r + 1) + 1 := by omega
          rw [hk]; push_cast
          have h2 : (2 : ZMod 2) = 0 := rfl
          rw [h2]; simp
        rw [hodd, one_mul]

/-- If `X` is contractible to a point `x₀`, then `H^{k+1}(X; ℤ₂)` is trivial. -/
private lemma subsingleton_cohomology_of_contractible {X : Type} [TopologicalSpace X]
    (x₀ : X) (H : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀))
    (k : ℕ) : Subsingleton (SingCohomology X (k + 1)) := by
  haveI : Subsingleton (SingCohomology PUnit (k + 1)) := subsingleton_cohomology_punit_succ k
  let toUnit : C(X, PUnit) := ContinuousMap.const X PUnit.unit
  let fromUnit : C(PUnit, X) := ContinuousMap.const PUnit x₀
  have hcomp : fromUnit.comp toUnit = ContinuousMap.const X x₀ := by ext x; rfl
  have hhi := HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance H (k + 1)
  refine ⟨fun a b => ?_⟩
  have ha : a = cohomologyMap (ContinuousMap.const X x₀) (k + 1) a := by
    rw [← hhi, cohomologyMap_id_eq]; rfl
  have hb : b = cohomologyMap (ContinuousMap.const X x₀) (k + 1) b := by
    rw [← hhi, cohomologyMap_id_eq]; rfl
  rw [ha, hb, ← hcomp, cohomologyMap_comp_eq]
  change cohomologyMap toUnit (k + 1) (cohomologyMap fromUnit (k + 1) a) =
    cohomologyMap toUnit (k + 1) (cohomologyMap fromUnit (k + 1) b)
  rw [Subsingleton.elim (cohomologyMap fromUnit (k + 1) a) (cohomologyMap fromUnit (k + 1) b)]

/-- Straight-line contraction of `UnitCube n` to `0`. -/
private def cubeZero (n : ℕ) : UnitCube n := fun _ => 0

private def cubeProdContraction (n : ℕ) :
    ContinuousMap.Homotopy
      (ContinuousMap.id (UnitCube n × UnitCube n))
      (ContinuousMap.const (UnitCube n × UnitCube n) (cubeZero n, cubeZero n)) where
  toFun p :=
    (fun i => ⟨(1 - (p.1 : ℝ)) * (p.2.1 i : ℝ),
        ⟨mul_nonneg (sub_nonneg.mpr p.1.2.2) (p.2.1 i).2.1,
         mul_le_one₀ (by linarith [p.1.2.1]) (p.2.1 i).2.1 (p.2.1 i).2.2⟩⟩,
     fun i => ⟨(1 - (p.1 : ℝ)) * (p.2.2 i : ℝ),
        ⟨mul_nonneg (sub_nonneg.mpr p.1.2.2) (p.2.2 i).2.1,
         mul_le_one₀ (by linarith [p.1.2.1]) (p.2.2 i).2.1 (p.2.2 i).2.2⟩⟩)
  continuous_toFun := by
    refine Continuous.prod_mk ?_ ?_
    · apply continuous_pi; intro i; apply Continuous.subtype_mk
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))
    · apply continuous_pi; intro i; apply Continuous.subtype_mk
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))
  map_zero_left p := by
    ext i <;> simp
  map_one_left p := by
    ext i <;> simp [cubeZero]

/-- Cohomology linear equivalence induced by a homotopy equivalence. -/
private noncomputable def cohomologyEquivOfHomotopyEquiv
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X))
    (hfg : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id Y))
    (hgf : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id X))
    (k : ℕ) : SingCohomology Y k ≃ₗ[ZMod 2] SingCohomology X k :=
  LinearEquiv.ofLinear (cohomologyMap f k) (cohomologyMap g k)
    (by
      rw [← cohomologyMap_comp_eq,
        HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance hgf k,
        cohomologyMap_id_eq])
    (by
      rw [← cohomologyMap_comp_eq,
        HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance hfg k,
        cohomologyMap_id_eq])

/-- Generic helper: if `X` is contractible and `A ≃ₕ Sphere m` (`m ≥ 1`), then
`finrank (ZMod 2) (RelSingCohomology X A (m + 1)) = 1`. -/
private lemma finrank_rel_of_contractible_sphere {X : Type} [TopologicalSpace X]
    (A : Set X) (m : ℕ) (hm : 1 ≤ m)
    (x₀ : X) (H : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀))
    (f : C(A, Sphere m)) (g : C(Sphere m, A))
    (hfg : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id (Sphere m)))
    (hgf : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id A)) :
    Module.finrank (ZMod 2) (RelSingCohomology X A (m + 1)) = 1 := by
  haveI : Subsingleton (SingCohomology X m) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact subsingleton_cohomology_of_contractible x₀ H m'
  haveI : Subsingleton (SingCohomology X (m + 1)) :=
    subsingleton_cohomology_of_contractible x₀ H m
  rcases HopfInvariantOne.Impl.Cohomology.PairLES.bundle.long_exact_sequence_pair with ⟨δ, hδ⟩
  have hpair := (hδ X A).2
  have eLES : SingCohomology A m ≃ₗ[ZMod 2] RelSingCohomology X A (m + 1) :=
    HopfInvariantOne.Impl.Cohomology.SphereCoho.equivOfExactZero
      (cohomologyMap (subtypeIncl A) m) (δ X A m) (relToAbsMap X A (m + 1))
      (hpair m).2.1 (hpair m).2.2
  have eSph : SingCohomology (Sphere m) m ≃ₗ[ZMod 2] SingCohomology A m :=
    cohomologyEquivOfHomotopyEquiv f g hfg hgf m
  have hSph := HopfInvariantOne.Impl.Cohomology.SphereCoho.bundle
    HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
    HopfInvariantOne.Impl.Cohomology.PairLES.bundle
    HopfInvariantOne.Impl.Cohomology.Excision.bundle
  rw [← eLES.finrank_eq, ← eSph.finrank_eq]
  exact (hSph.sphere m hm m).1 (Or.inr rfl)

theorem finrank_cubeProdRightBdry (m : ℕ) (hm : 1 ≤ m) :
    Module.finrank (ZMod 2)
      (RelSingCohomology (UnitCube (m + 1) × UnitCube (m + 1))
        (cubeProdRightBdry (m + 1)) (m + 1)) = 1 := by
  let f : C(cubeProdRightBdry (m + 1), Sphere m) :=
    ⟨fun p => ⟨(cubeToBall m p.1.2).1, (cubeToBall_mem_sphere_iff m p.1.2).mpr p.2⟩,
      (continuous_subtype_val.comp
        ((cubeToBall m).continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩
  let g : C(Sphere m, cubeProdRightBdry (m + 1)) :=
    ⟨fun s => ⟨(cubeZero (m + 1), (cubeToBall m).symm ⟨s.1, Metric.sphere_subset_closedBall s.2⟩),
      by
        change (cubeToBall m).symm ⟨s.1, Metric.sphere_subset_closedBall s.2⟩ ∈ cubeBdry (m + 1)
        rw [← cubeToBall_mem_sphere_iff, Homeomorph.apply_symm_apply]
        exact s.2⟩,
      by
        apply Continuous.subtype_mk
        exact continuous_const.prod_mk
          ((cubeToBall m).symm.continuous.comp
            (continuous_subtype_val.subtype_mk fun s => Metric.sphere_subset_closedBall s.2))⟩
  have hfg : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id (Sphere m)) :=
    (ContinuousMap.Homotopy.refl _).cast (by
      apply ContinuousMap.ext; intro s; apply Subtype.ext
      exact (congrArg Subtype.val ((cubeToBall m).apply_symm_apply
        ⟨s.1, Metric.sphere_subset_closedBall s.2⟩)).symm) rfl
  let hgf : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id (cubeProdRightBdry (m + 1))) :=
    { toFun := fun q =>
        ⟨(fun i => ⟨(q.1 : ℝ) * (q.2.1.1 i : ℝ),
            ⟨mul_nonneg q.1.2.1 (q.2.1.1 i).2.1,
             mul_le_one₀ q.1.2.2 (q.2.1.1 i).2.1 (q.2.1.1 i).2.2⟩⟩,
          q.2.1.2), q.2.2⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        refine Continuous.prod_mk ?_ (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
        apply continuous_pi; intro i; apply Continuous.subtype_mk
        exact (continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp ((continuous_apply i).comp
            (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))))
      map_zero_left := fun p => by
        apply Subtype.ext; apply Prod.ext
        · funext i; apply Subtype.ext; simp [cubeZero, g, f]
        · simp [g, f]
      map_one_left := fun p => by
        apply Subtype.ext; apply Prod.ext
        · funext i; apply Subtype.ext; simp
        · rfl }
  exact finrank_rel_of_contractible_sphere (cubeProdRightBdry (m + 1)) m hm
    (cubeZero (m + 1), cubeZero (m + 1)) (cubeProdContraction (m + 1)) f g hfg hgf

theorem finrank_cubeProdLeftBdry (m : ℕ) (hm : 1 ≤ m) :
    Module.finrank (ZMod 2)
      (RelSingCohomology (UnitCube (m + 1) × UnitCube (m + 1))
        (cubeProdLeftBdry (m + 1)) (m + 1)) = 1 := by
  let f : C(cubeProdLeftBdry (m + 1), Sphere m) :=
    ⟨fun p => ⟨(cubeToBall m p.1.1).1, (cubeToBall_mem_sphere_iff m p.1.1).mpr p.2⟩,
      (continuous_subtype_val.comp
        ((cubeToBall m).continuous.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk _⟩
  let g : C(Sphere m, cubeProdLeftBdry (m + 1)) :=
    ⟨fun s => ⟨((cubeToBall m).symm ⟨s.1, Metric.sphere_subset_closedBall s.2⟩, cubeZero (m + 1)),
      by
        change (cubeToBall m).symm ⟨s.1, Metric.sphere_subset_closedBall s.2⟩ ∈ cubeBdry (m + 1)
        rw [← cubeToBall_mem_sphere_iff, Homeomorph.apply_symm_apply]
        exact s.2⟩,
      by
        apply Continuous.subtype_mk
        exact ((cubeToBall m).symm.continuous.comp
            (continuous_subtype_val.subtype_mk fun s => Metric.sphere_subset_closedBall s.2)).prod_mk
          continuous_const⟩
  have hfg : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id (Sphere m)) :=
    (ContinuousMap.Homotopy.refl _).cast (by
      apply ContinuousMap.ext; intro s; apply Subtype.ext
      exact (congrArg Subtype.val ((cubeToBall m).apply_symm_apply
        ⟨s.1, Metric.sphere_subset_closedBall s.2⟩)).symm) rfl
  let hgf : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id (cubeProdLeftBdry (m + 1))) :=
    { toFun := fun q =>
        ⟨(q.2.1.1,
          fun i => ⟨(q.1 : ℝ) * (q.2.1.2 i : ℝ),
            ⟨mul_nonneg q.1.2.1 (q.2.1.2 i).2.1,
             mul_le_one₀ q.1.2.2 (q.2.1.2 i).2.1 (q.2.1.2 i).2.2⟩⟩), q.2.2⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        refine Continuous.prod_mk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)) ?_
        apply continuous_pi; intro i; apply Continuous.subtype_mk
        exact (continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp ((continuous_apply i).comp
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
      map_zero_left := fun p => by
        apply Subtype.ext; apply Prod.ext
        · simp [g, f]
        · funext i; apply Subtype.ext; simp [cubeZero, g, f]
      map_one_left := fun p => by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · funext i; apply Subtype.ext; simp }
  exact finrank_rel_of_contractible_sphere (cubeProdLeftBdry (m + 1)) m hm
    (cubeZero (m + 1), cubeZero (m + 1)) (cubeProdContraction (m + 1)) f g hfg hgf

/-- In a 1-dimensional `ZMod 2`-vector space, any two nonzero vectors are equal. -/
theorem eq_of_finrank_one_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (hdim : Module.finrank (ZMod 2) V = 1) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    x = y := by
  obtain ⟨b⟩ := (finrank_eq_one_iff Unit).mp hdim
  have hx' : x = b.repr x () • b () := by
    have h := b.sum_repr x; simpa using h.symm
  have hy' : y = b.repr y () • b () := by
    have h := b.sum_repr y; simpa using h.symm
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have ha : b.repr x () = 1 := by
    rcases hz2 (b.repr x ()) with h | h
    · exfalso; apply hx; rw [hx', h, zero_smul]
    · exact h
  have hb : b.repr y () = 1 := by
    rcases hz2 (b.repr y ()) with h | h
    · exfalso; apply hy; rw [hy', h, zero_smul]
    · exact h
  rw [hx', hy', ha, hb]

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.CubePair
