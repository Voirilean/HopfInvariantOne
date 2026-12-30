import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.SphereOps
import HopfInvariantOne.Impl.Cohomology.TwoCell.LES
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.Excision.Main

/-!
# Mod-2 Cohomology Additivity of the Pinch Sum on `S³`

Proves `sphereSum_cohomologyMap`:
`cohomologyMap (sphereSum x₀ α β hα hβ) 3 y = cohomologyMap α 3 y + cohomologyMap β 3 y`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.SphereOps

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.Cohomology.TwoCell
  (lesDelta les_range_relToAbs les_range_incl les_range_delta)

noncomputable section

private def setAN : Set (Sphere 3) := { x | -1 / 4 ≤ x.1 (Fin.last 3) }
private def setAS : Set (Sphere 3) := { x | x.1 (Fin.last 3) ≤ 1 / 4 }
private def setB : Set (Sphere 3) := setAN ∩ setAS

private lemma setAN_contractible_cohom (k : ℕ) (hk : 1 ≤ k) :
    Subsingleton (SingCohomology (↥setAN) k) := by
  have hne : ∀ x : ↥setAN, x.1.1 + (northPole 3).1 ≠ 0 := by
    intro x h0
    have hlast : x.1.1 (Fin.last 3) + (northPole 3).1 (Fin.last 3) = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v (Fin.last 3)) h0
    have hnp : (northPole 3).1 (Fin.last 3) = 1 := by rw [northPole_apply]; simp
    have hx : -1 / 4 ≤ x.1.1 (Fin.last 3) := x.2
    linarith
  have hmem : ∀ (t : unitInterval) (x : ↥setAN),
      normalizeVec ((1 - (t : ℝ)) • x.1.1 + (t : ℝ) • (northPole 3).1)
        (convex_combo_ne_zero (hne x) t) ∈ setAN := by
    intro t x
    set v := (1 - (t : ℝ)) • x.1.1 + (t : ℝ) • (northPole 3).1
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (convex_combo_ne_zero (hne x) t)
    have hnp : (northPole 3).1 (Fin.last 3) = 1 := by rw [northPole_apply]; simp
    have hx : -1 / 4 ≤ x.1.1 (Fin.last 3) := x.2
    have hcoord : v (Fin.last 3) = (1 - (t : ℝ)) * x.1.1 (Fin.last 3) + (t : ℝ) := by
      simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hnp, mul_one]
    change -1 / 4 ≤ ‖v‖⁻¹ * v (Fin.last 3)
    by_cases hv0 : 0 ≤ v (Fin.last 3)
    · have : 0 ≤ ‖v‖⁻¹ * v (Fin.last 3) := mul_nonneg (inv_nonneg.mpr hv_pos.le) hv0
      linarith
    · push_neg at hv0
      have hv_lo : 1 - 2 * (t : ℝ) ≤ ‖v‖ := by
        have htri := norm_sub_norm_le ((1 - (t : ℝ)) • x.1.1) (-((t : ℝ) • (northPole 3).1))
        have hv_eq : (1 - (t : ℝ)) • x.1.1 - -((t : ℝ) • (northPole 3).1) = v := by simp [v]
        rw [hv_eq, norm_neg, norm_smul, norm_smul, sphere_norm_eq_one, sphere_norm_eq_one,
          mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr t.2.2), abs_of_nonneg t.2.1] at htri
        linarith
      have hbound : -1 / 4 * ‖v‖ ≤ v (Fin.last 3) := by nlinarith [t.2.1, t.2.2]
      have hmul := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hv_pos.le)
      have hcancel : ‖v‖⁻¹ * (-1 / 4 * ‖v‖) = -1 / 4 := by field_simp [hv_pos.ne']
      linarith
  let np : ↥setAN := ⟨northPole 3, by show -1 / 4 ≤ (northPole 3).1 (Fin.last 3); rw [northPole_apply]; norm_num⟩
  have hhtpy : ContinuousMap.Homotopic (ContinuousMap.id (↥setAN)) (ContinuousMap.const (↥setAN) np) :=
    ⟨{ toFun := fun p =>
        ⟨normalizeVec ((1 - (p.1 : ℝ)) • p.2.1.1 + (p.1 : ℝ) • (northPole 3).1)
          (convex_combo_ne_zero (hne p.2) p.1), hmem p.1 p.2⟩
       continuous_toFun := by
        let v : unitInterval × ↥setAN → EuclideanSpace ℝ (Fin 4) := fun p =>
          (1 - (p.1 : ℝ)) • p.2.1.1 + (p.1 : ℝ) • (northPole 3).1
        have hv : Continuous v :=
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
            ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
        have hv_ne : ∀ p, v p ≠ 0 := fun p => convex_combo_ne_zero (hne p.2) p.1
        exact Continuous.subtype_mk (Continuous.subtype_mk
          ((continuous_norm.comp hv).inv₀ (fun p => norm_ne_zero_iff.mpr (hv_ne p)) |>.smul hv) _) _
       map_zero_left := fun x => by apply Subtype.ext; apply Subtype.ext; simp [normalizeVec, sphere_norm_eq_one]
       map_one_left := fun x => by apply Subtype.ext; apply Subtype.ext; simp [normalizeVec, sphere_norm_eq_one, np] }⟩
  rcases hhtpy with ⟨H⟩
  have hid := homotopy_invariance H k
  rw [cohomologyMap_id] at hid
  refine ⟨fun a b => ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  have hconst : ∀ c : SingCohomology (↥setAN) (m + 1), c = 0 := by
    intro c
    have h1 := LinearMap.congr_fun hid c
    simp only [LinearMap.id_apply] at h1
    rw [h1]
    let p : C(↥setAN, PUnit.{1}) := ContinuousMap.const _ PUnit.unit
    let q : C(PUnit.{1}, ↥setAN) := ContinuousMap.const _ np
    have hfac : ContinuousMap.const (↥setAN) np = q.comp p := ContinuousMap.ext fun _ => rfl
    rw [hfac, cohomologyMap_comp, LinearMap.comp_apply]
    haveI := subsingleton_singCohomology_punit_succ m
    rw [Subsingleton.elim (cohomologyMap q (m + 1) c) 0, map_zero]
  rw [hconst a, hconst b]

private lemma setAS_contractible_cohom (k : ℕ) (hk : 1 ≤ k) :
    Subsingleton (SingCohomology (↥setAS) k) := by
  let ef : C(↥setAS, ↥setAN) :=
    ⟨fun x => ⟨reflLast x.1, by
        have hx : x.1.1 (Fin.last 3) ≤ 1 / 4 := x.2
        change -1 / 4 ≤ -(x.1.1 (Fin.last 3)); linarith⟩,
      Continuous.subtype_mk (reflLast.continuous.comp continuous_subtype_val) (fun x => by
        have hx : x.1.1 (Fin.last 3) ≤ 1 / 4 := x.2
        change -1 / 4 ≤ -(x.1.1 (Fin.last 3)); linarith)⟩
  let eg : C(↥setAN, ↥setAS) :=
    ⟨fun x => ⟨reflLast x.1, by
        have hx : -1 / 4 ≤ x.1.1 (Fin.last 3) := x.2
        change -(x.1.1 (Fin.last 3)) ≤ 1 / 4; linarith⟩,
      Continuous.subtype_mk (reflLast.continuous.comp continuous_subtype_val) (fun x => by
        have hx : -1 / 4 ≤ x.1.1 (Fin.last 3) := x.2
        change -(x.1.1 (Fin.last 3)) ≤ 1 / 4; linarith)⟩
  have hsub : Subsingleton (SingCohomology (↥setAN) k) := setAN_contractible_cohom k hk
  refine ⟨fun a b => ?_⟩
  have h1 : eg.comp ef = ContinuousMap.id (↥setAS) :=
    ContinuousMap.ext fun x => Subtype.ext (reflLast.left_inv x.1)
  have ha : a = cohomologyMap ef k (cohomologyMap eg k a) := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, h1, cohomologyMap_id, LinearMap.id_apply]
  have hb : b = cohomologyMap ef k (cohomologyMap eg k b) := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, h1, cohomologyMap_id, LinearMap.id_apply]
  rw [ha, hb]
  exact congrArg (cohomologyMap ef k) (hsub.elim _ _)

private lemma setB_cohom_equiv (k : ℕ) :
    Nonempty (SingCohomology (↥setB) k ≃ₗ[ZMod 2] SingCohomology (Sphere 2) k) := by
  let proj : C(↥setB, Sphere 2) :=
    { toFun := fun x =>
        let r := Real.sqrt (1 - (x.1.1 (Fin.last 3)) ^ 2)
        ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i => x.1.1 i.castSucc / r), by
          have hr_pos : 0 < 1 - (x.1.1 (Fin.last 3)) ^ 2 := by
            have h1 : -1 / 4 ≤ x.1.1 (Fin.last 3) := x.2.1
            have h2 : x.1.1 (Fin.last 3) ≤ 1 / 4 := x.2.2
            nlinarith
          rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
          have hhoriz : ∑ i : Fin 3, (x.1.1 i.castSucc) ^ 2 = 1 - (x.1.1 (Fin.last 3)) ^ 2 := by
            have h := sphere_sum_sq_eq_one x.1
            rw [Fin.sum_univ_castSucc] at h; linarith
          have hr_sq : r ^ 2 = 1 - (x.1.1 (Fin.last 3)) ^ 2 := Real.sq_sqrt hr_pos.le
          have hsum : ∑ i : Fin 3,
              ‖((EuclideanSpace.equiv (Fin 3) ℝ).symm (fun j => x.1.1 j.castSucc / r)) i‖ ^ 2 = 1 := by
            have h1 : ∀ i : Fin 3,
                ‖((EuclideanSpace.equiv (Fin 3) ℝ).symm (fun j => x.1.1 j.castSucc / r)) i‖ ^ 2 =
                (x.1.1 i.castSucc) ^ 2 / r ^ 2 := by
              intro i; change ‖x.1.1 i.castSucc / r‖ ^ 2 = _; rw [Real.norm_eq_abs, sq_abs, div_pow]
            simp_rw [h1, ← Finset.sum_div, hhoriz, hr_sq, div_self hr_pos.ne']
          rw [hsum, Real.sqrt_one]⟩
      continuous_toFun := by
        have hz : Continuous (fun x : ↥setB => x.1.1 (Fin.last 3)) :=
          (EuclideanSpace.proj (Fin.last 3)).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
        have hr : Continuous (fun x : ↥setB => Real.sqrt (1 - (x.1.1 (Fin.last 3)) ^ 2)) :=
          Real.continuous_sqrt.comp (continuous_const.sub (hz.pow 2))
        have hr_ne : ∀ x : ↥setB, Real.sqrt (1 - (x.1.1 (Fin.last 3)) ^ 2) ≠ 0 := fun x => by
          apply (Real.sqrt_pos.mpr _).ne'
          have h1 : -1 / 4 ≤ x.1.1 (Fin.last 3) := x.2.1
          have h2 : x.1.1 (Fin.last 3) ≤ 1 / 4 := x.2.2
          nlinarith
        refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
          (continuous_pi fun i => ?_)) _
        exact (((EuclideanSpace.proj i.castSucc).continuous.comp
          (continuous_subtype_val.comp continuous_subtype_val)).div hr hr_ne) }
  let incl : C(Sphere 2, ↥setB) :=
    { toFun := fun y =>
        ⟨⟨(EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i =>
            if h : i.val < 3 then y.1 ⟨i.val, h⟩ else 0), by
          rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
          have h1 : (∑ i : Fin 3, ‖((EuclideanSpace.equiv (Fin 4) ℝ).symm (fun j =>
              if h : j.val < 3 then y.1 ⟨j.val, h⟩ else 0)) i.castSucc‖ ^ 2) = 1 := by
            have h2 : ∀ i : Fin 3, ‖((EuclideanSpace.equiv (Fin 4) ℝ).symm (fun j =>
                if h : j.val < 3 then y.1 ⟨j.val, h⟩ else 0)) i.castSucc‖ ^ 2 = (y.1 i) ^ 2 := by
              intro i
              change ‖if h : i.val < 3 then y.1 ⟨i.val, h⟩ else 0‖ ^ 2 = _
              rw [dif_pos i.isLt, Real.norm_eq_abs, sq_abs]
            simp_rw [h2]; exact sphere_sum_sq_eq_one y
          have h2 : ‖((EuclideanSpace.equiv (Fin 4) ℝ).symm (fun j =>
              if h : j.val < 3 then y.1 ⟨j.val, h⟩ else 0)) (Fin.last 3)‖ ^ 2 = 0 := by
            change ‖if h : (Fin.last 3).val < 3 then y.1 ⟨(Fin.last 3).val, h⟩ else 0‖ ^ 2 = 0
            rw [dif_neg (by decide)]; norm_num
          rw [h1, h2, add_zero, Real.sqrt_one]⟩,
        ⟨by change -1 / 4 ≤ if h : (Fin.last 3).val < 3 then y.1 ⟨(Fin.last 3).val, h⟩ else 0
            rw [dif_neg (by decide)]; norm_num,
         by change (if h : (Fin.last 3).val < 3 then y.1 ⟨(Fin.last 3).val, h⟩ else 0) ≤ 1 / 4
            rw [dif_neg (by decide)]; norm_num⟩⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk
          ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)) _) _
        by_cases h : i.val < 3
        · simp only [h, ↓reduceDIte]
          exact (EuclideanSpace.proj (⟨i.val, h⟩ : Fin 3)).continuous.comp continuous_subtype_val
        · simp only [h, ↓reduceDIte]
          exact continuous_const }
  have hpi : proj.comp incl = ContinuousMap.id (Sphere 2) := by
    apply ContinuousMap.ext; intro y; apply Subtype.ext; ext i
    change (if h : i.val < 3 then y.1 ⟨i.val, h⟩ else 0) /
      Real.sqrt (1 - (if h : (Fin.last 3).val < 3 then y.1 ⟨(Fin.last 3).val, h⟩ else 0) ^ 2) = y.1 i
    rw [dif_pos i.isLt, dif_neg (by decide)]
    norm_num
  have hip : ContinuousMap.Homotopic (incl.comp proj) (ContinuousMap.id (↥setB)) := by
    have hincl_last : ∀ x : ↥setB, (incl (proj x)).1.1 (Fin.last 3) = 0 := fun x => by
      change (if h : (Fin.last 3).val < 3 then (proj x).1 ⟨(Fin.last 3).val, h⟩ else 0) = 0
      rw [dif_neg (by decide)]
    have hne : ∀ x : ↥setB, (incl (proj x)).1.1 + x.1.1 ≠ 0 := by
      intro x h0
      have hlast : (incl (proj x)).1.1 (Fin.last 3) + x.1.1 (Fin.last 3) = 0 := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v (Fin.last 3)) h0
      rw [hincl_last x, zero_add] at hlast
      have hhoriz : ∀ i : Fin 3, x.1.1 i.castSucc = 0 := by
        intro i
        have hi : (incl (proj x)).1.1 i.castSucc + x.1.1 i.castSucc = 0 := by
          simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i.castSucc) h0
        have heq : (incl (proj x)).1.1 i.castSucc = x.1.1 i.castSucc := by
          change (if h : i.val < 3 then x.1.1 (⟨i.val, h⟩ : Fin 3).castSucc /
            Real.sqrt (1 - (x.1.1 (Fin.last 3)) ^ 2) else 0) = x.1.1 i.castSucc
          rw [dif_pos i.isLt, hlast]; norm_num
        linarith
      have hsq := sphere_sum_sq_eq_one x.1
      rw [Fin.sum_univ_castSucc] at hsq
      simp only [hhoriz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, zero_add, hlast] at hsq
      norm_num at hsq
    have hmem : ∀ (t : unitInterval) (x : ↥setB),
        normalizeVec ((1 - (t : ℝ)) • (incl (proj x)).1.1 + (t : ℝ) • x.1.1)
          (convex_combo_ne_zero (hne x) t) ∈ setB := by
      intro t x
      set v := (1 - (t : ℝ)) • (incl (proj x)).1.1 + (t : ℝ) • x.1.1
      have h1 : -1 / 4 ≤ x.1.1 (Fin.last 3) := x.2.1
      have h2 : x.1.1 (Fin.last 3) ≤ 1 / 4 := x.2.2
      have hcoord : v (Fin.last 3) = (t : ℝ) * x.1.1 (Fin.last 3) := by
        simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hincl_last x, mul_zero, zero_add]
      have hv_ge_t : (t : ℝ) ≤ ‖v‖ := by
        have hr_sq_pos : 0 < 1 - (x.1.1 (Fin.last 3)) ^ 2 := by nlinarith
        have hhoriz : ∑ i : Fin 3, (x.1.1 i.castSucc) ^ 2 = 1 - (x.1.1 (Fin.last 3)) ^ 2 := by
          have h := sphere_sum_sq_eq_one x.1
          rw [Fin.sum_univ_castSucc] at h; linarith
        set r := Real.sqrt (1 - (x.1.1 (Fin.last 3)) ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_sq_pos
        have hr_sq : r ^ 2 = 1 - (x.1.1 (Fin.last 3)) ^ 2 := Real.sq_sqrt hr_sq_pos.le
        have hv_sq : (t : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by
          rw [euclideanSpace_norm_sq, Fin.sum_univ_castSucc, hcoord]
          have hsum_h : (∑ i : Fin 3, (v i.castSucc) ^ 2) =
              ((1 - (t : ℝ)) + (t : ℝ) * r) ^ 2 := by
            have hterm : ∀ i : Fin 3, (v i.castSucc) ^ 2 =
                ((1 - (t : ℝ)) / r + (t : ℝ)) ^ 2 * (x.1.1 i.castSucc) ^ 2 := by
              intro i
              have hi : (incl (proj x)).1.1 i.castSucc = x.1.1 i.castSucc / r := by
                change (if h : i.val < 3 then x.1.1 (⟨i.val, h⟩ : Fin 3).castSucc / r else 0) = _
                rw [dif_pos i.isLt]
              have hvi : v i.castSucc = ((1 - (t : ℝ)) / r + (t : ℝ)) * x.1.1 i.castSucc := by
                simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hi]; ring
              rw [hvi, mul_pow]
            simp_rw [hterm, ← Finset.mul_sum, hhoriz, ← hr_sq]
            have hfac : ((1 - (t : ℝ)) / r + (t : ℝ)) * r = (1 - (t : ℝ)) + (t : ℝ) * r := by
              field_simp [hr_pos.ne']
            calc ((1 - (t : ℝ)) / r + (t : ℝ)) ^ 2 * r ^ 2
                = (((1 - (t : ℝ)) / r + (t : ℝ)) * r) ^ 2 := by ring
              _ = ((1 - (t : ℝ)) + (t : ℝ) * r) ^ 2 := by rw [hfac]
          rw [hsum_h]
          have hprod : 0 ≤ (1 - (t : ℝ)) * (t : ℝ) * r :=
            mul_nonneg (mul_nonneg (by linarith [t.2.2]) t.2.1) hr_pos.le
          nlinarith [hprod, hr_sq, sq_nonneg (1 - (t : ℝ))]
        nlinarith [norm_nonneg v, t.2.1]
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (convex_combo_ne_zero (hne x) t)
      constructor
      · show -1 / 4 ≤ ‖v‖⁻¹ * v (Fin.last 3)
        rw [hcoord]
        have hmul := mul_le_mul_of_nonneg_left
          (show -1 / 4 * ‖v‖ ≤ (t : ℝ) * x.1.1 (Fin.last 3) by nlinarith [t.2.1])
          (inv_nonneg.mpr hv_pos.le)
        have hcancel : ‖v‖⁻¹ * (-1 / 4 * ‖v‖) = -1 / 4 := by field_simp [hv_pos.ne']
        linarith
      · show ‖v‖⁻¹ * v (Fin.last 3) ≤ 1 / 4
        rw [hcoord]
        have hmul := mul_le_mul_of_nonneg_left
          (show (t : ℝ) * x.1.1 (Fin.last 3) ≤ 1 / 4 * ‖v‖ by nlinarith [t.2.1])
          (inv_nonneg.mpr hv_pos.le)
        have hcancel : ‖v‖⁻¹ * (1 / 4 * ‖v‖) = 1 / 4 := by field_simp [hv_pos.ne']
        linarith
    exact ⟨{
      toFun := fun p =>
        ⟨normalizeVec ((1 - (p.1 : ℝ)) • (incl (proj p.2)).1.1 + (p.1 : ℝ) • p.2.1.1)
          (convex_combo_ne_zero (hne p.2) p.1), hmem p.1 p.2⟩
      continuous_toFun := by
        let v : unitInterval × ↥setB → EuclideanSpace ℝ (Fin 4) := fun p =>
          (1 - (p.1 : ℝ)) • (incl (proj p.2)).1.1 + (p.1 : ℝ) • p.2.1.1
        have hv : Continuous v :=
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp (continuous_subtype_val.comp
              (incl.continuous.comp (proj.continuous.comp continuous_snd))))).add
            ((continuous_subtype_val.comp continuous_fst).smul
              (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
        have hv_ne : ∀ p, v p ≠ 0 := fun p => convex_combo_ne_zero (hne p.2) p.1
        exact Continuous.subtype_mk (Continuous.subtype_mk
          ((continuous_norm.comp hv).inv₀ (fun p => norm_ne_zero_iff.mpr (hv_ne p)) |>.smul hv) _) _
      map_zero_left := fun x => by apply Subtype.ext; apply Subtype.ext; simp [normalizeVec, sphere_norm_eq_one]
      map_one_left := fun x => by apply Subtype.ext; apply Subtype.ext; simp [normalizeVec, sphere_norm_eq_one]
    }⟩
  rcases hip with ⟨H⟩
  have h1 : (cohomologyMap proj k).comp (cohomologyMap incl k) = LinearMap.id := by
    rw [← cohomologyMap_comp, homotopy_invariance H k, cohomologyMap_id]
  have h2 : (cohomologyMap incl k).comp (cohomologyMap proj k) = LinearMap.id := by
    rw [← cohomologyMap_comp, hpi, cohomologyMap_id]
  exact ⟨LinearEquiv.ofLinear (cohomologyMap incl k) (cohomologyMap proj k) h2 h1⟩

private lemma excision_compl_bijective (hexc : ExcisionBundle)
    {X : Type} [TopologicalSpace X] (C A : Set X) (B : Set ↥C)
    (hcl : closure (Cᶜ) ⊆ interior A)
    (hB : B = { x : ↥C | x.1 ∈ A }) (k : ℕ) :
    Function.Bijective
      (relCohomologyMap (subtypeIncl C)
        (show Set.MapsTo (subtypeIncl C) B A from fun x hx => by rw [hB] at hx; exact hx) k) := by
  subst hB
  have hcc : (Cᶜ : Set X)ᶜ = C := compl_compl C
  have he := hexc.excision (Cᶜ) A hcl k
  revert he
  rw [hcc]
  exact id

theorem sphereSum_cohomologyMap {X : Type} [TopologicalSpace X] (x₀ : X)
    (α β : C(Sphere 3, X)) (hα : α (northPole 3) = x₀) (hβ : β (northPole 3) = x₀)
    (y : SingCohomology X 3) :
    cohomologyMap (sphereSum x₀ α β hα hβ) 3 y =
      cohomologyMap α 3 y + cohomologyMap β 3 y := by
  have hswap : cohomologyMap (sphereSum x₀ α β hα hβ) 3 y =
      cohomologyMap (sphereSumRaw x₀ α β hα hβ) 3 y := by
    unfold sphereSum
    rw [cohomologyMap_comp, LinearMap.comp_apply, cohomologyMap_homeo_sphere3_eq_id, LinearMap.id_apply]
  rw [hswap]
  have hles := HopfInvariantOne.Impl.Cohomology.PairLES.bundle
  have hexc := HopfInvariantOne.Impl.Cohomology.Excision.bundle
  have hsing3 : Subsingleton (SingCohomology (↥({x₀} : Set X)) 3) := by
    let e : ↥({x₀} : Set X) ≃ₜ PUnit.{1} :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => ⟨x₀, rfl⟩
        left_inv := fun ⟨a, ha⟩ => Subtype.ext ha.symm
        right_inv := fun _ => rfl
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
    haveI := subsingleton_singCohomology_punit_succ 2
    refine ⟨fun a b => ?_⟩
    have h1 : (e.symm : C(PUnit.{1}, ↥({x₀} : Set X))).comp (e : C(↥({x₀} : Set X), PUnit.{1})) =
        ContinuousMap.id (↥({x₀} : Set X)) := ContinuousMap.ext fun x => e.left_inv x
    have ha : a = cohomologyMap (e : C(↥({x₀} : Set X), PUnit.{1})) 3
        (cohomologyMap (e.symm : C(PUnit.{1}, ↥({x₀} : Set X))) 3 a) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, h1, cohomologyMap_id, LinearMap.id_apply]
    have hb : b = cohomologyMap (e : C(↥({x₀} : Set X), PUnit.{1})) 3
        (cohomologyMap (e.symm : C(PUnit.{1}, ↥({x₀} : Set X))) 3 b) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, h1, cohomologyMap_id, LinearMap.id_apply]
    rw [ha, hb, Subsingleton.elim (cohomologyMap (e.symm : C(PUnit.{1}, ↥({x₀} : Set X))) 3 a)
      (cohomologyMap (e.symm : C(PUnit.{1}, ↥({x₀} : Set X))) 3 b)]
  have hy_mem : y ∈ LinearMap.range (relToAbsMap X {x₀} 3) := by
    rw [les_range_relToAbs hles X {x₀} 3, LinearMap.mem_ker]
    exact Subsingleton.elim _ 0
  obtain ⟨y_rel, hy_rel⟩ := hy_mem
  let fS : C(Sphere 3, X) := α.comp collapseLower
  let fN : C(Sphere 3, X) := β.comp collapseUpper
  let f : C(Sphere 3, X) := sphereSumRaw x₀ α β hα hβ
  have hfS_maps : Set.MapsTo fS setAN {x₀} := fun x hx => by
    simp only [fS, ContinuousMap.comp_apply, Set.mem_singleton_iff]
    rw [collapseLower_of_ge hx, hα]
  have hfN_maps : Set.MapsTo fN setAS {x₀} := fun x hx => by
    simp only [fN, ContinuousMap.comp_apply, Set.mem_singleton_iff]
    rw [collapseUpper_of_le hx, hβ]
  have hf_maps : Set.MapsTo f setB {x₀} := fun x hx => by
    simp only [f, sphereSumRaw, ContinuousMap.coe_mk, Set.mem_singleton_iff]
    split_ifs
    · rw [collapseLower_of_ge hx.1, hα]
    · rw [collapseUpper_of_le hx.2, hβ]
  let jS := relCohomologyMap (ContinuousMap.id (Sphere 3))
    (show Set.MapsTo (ContinuousMap.id (Sphere 3)) setB setAN from fun _ h => h.1) 3
  let jN := relCohomologyMap (ContinuousMap.id (Sphere 3))
    (show Set.MapsTo (ContinuousMap.id (Sphere 3)) setB setAS from fun _ h => h.2) 3
  let incAS : C(↥setAS, Sphere 3) := subtypeIncl setAS
  let incAN : C(↥setAN, Sphere 3) := subtypeIncl setAN
  let B_in_AS : Set ↥setAS := { x | x.1 ∈ setB }
  let B_in_AN : Set ↥setAN := { x | x.1 ∈ setB }
  let eS := relCohomologyMap incAS (show Set.MapsTo incAS B_in_AS setB from fun _ h => h) 3
  let eN := relCohomologyMap incAN (show Set.MapsTo incAN B_in_AN setB from fun _ h => h) 3
  have heS_jS_bij : Function.Bijective (eS.comp jS) := by
    have hcomp : eS.comp jS =
        relCohomologyMap incAS (show Set.MapsTo incAS B_in_AS setAN from fun _ h => h.1) 3 := by
      rw [← relCohomologyMap_comp]; rfl
    rw [hcomp]
    have hcl : closure (setASᶜ : Set (Sphere 3)) ⊆ interior setAN := by
      have hopen : IsOpen { x : Sphere 3 | -1 / 4 < x.1 (Fin.last 3) } :=
        isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last 3)).continuous.comp continuous_subtype_val)
      have hsub1 : closure (setASᶜ : Set (Sphere 3)) ⊆ { x : Sphere 3 | 1 / 4 ≤ x.1 (Fin.last 3) } := by
        apply closure_minimal
        · intro x hx; simp only [Set.mem_compl_iff, setAS, Set.mem_setOf_eq, not_le] at hx; exact hx.le
        · exact isClosed_le continuous_const ((EuclideanSpace.proj (Fin.last 3)).continuous.comp continuous_subtype_val)
      intro x hx
      have hx' : 1 / 4 ≤ x.1 (Fin.last 3) := hsub1 hx
      exact interior_maximal (fun y hy => by show -1 / 4 ≤ y.1 (Fin.last 3); linarith [Set.mem_setOf_eq.mp hy])
        hopen (by show -1 / 4 < x.1 (Fin.last 3); linarith)
    exact excision_compl_bijective hexc setAS setAN B_in_AS hcl
      (by ext ⟨x, hx⟩; exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩) 3
  have heN_jN_bij : Function.Bijective (eN.comp jN) := by
    have hcomp : eN.comp jN =
        relCohomologyMap incAN (show Set.MapsTo incAN B_in_AN setAS from fun _ h => h.2) 3 := by
      rw [← relCohomologyMap_comp]; rfl
    rw [hcomp]
    have hcl : closure (setANᶜ : Set (Sphere 3)) ⊆ interior setAS := by
      have hopen : IsOpen { x : Sphere 3 | x.1 (Fin.last 3) < 1 / 4 } :=
        isOpen_lt ((EuclideanSpace.proj (Fin.last 3)).continuous.comp continuous_subtype_val) continuous_const
      have hsub1 : closure (setANᶜ : Set (Sphere 3)) ⊆ { x : Sphere 3 | x.1 (Fin.last 3) ≤ -1 / 4 } := by
        apply closure_minimal
        · intro x hx; simp only [Set.mem_compl_iff, setAN, Set.mem_setOf_eq, not_le] at hx; exact hx.le
        · exact isClosed_le ((EuclideanSpace.proj (Fin.last 3)).continuous.comp continuous_subtype_val) continuous_const
      intro x hx
      have hx' : x.1 (Fin.last 3) ≤ -1 / 4 := hsub1 hx
      exact interior_maximal (fun y hy => by show y.1 (Fin.last 3) ≤ 1 / 4; linarith [Set.mem_setOf_eq.mp hy])
        hopen (by show x.1 (Fin.last 3) < 1 / 4; linarith)
    exact excision_compl_bijective hexc setAN setAS B_in_AN hcl
      (by ext ⟨x, hx⟩; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩) 3
  have rel_self_zero : ∀ (Y : Type) [TopologicalSpace Y] (z : RelSingCohomology Y Set.univ 3), z = 0 := by
    intro Y _ z
    induction z using Submodule.Quotient.induction_on with
    | _ c =>
      have hc : c = 0 := by
        apply Subtype.ext; apply Subtype.ext; ext σ
        exact c.1.2 σ (Set.subset_univ _)
      rw [hc]; rfl
  have heS_jN_zero : ∀ u, eS (jN u) = 0 := fun u => by
    have hfac : eS (jN u) = relCohomologyMap (ContinuousMap.id ↥setAS)
        (show Set.MapsTo (ContinuousMap.id ↥setAS) B_in_AS Set.univ from fun _ _ => Set.mem_univ _) 3
        (relCohomologyMap incAS (show Set.MapsTo incAS Set.univ setAS from fun x _ => x.2) 3 u) := by
      rw [← LinearMap.comp_apply, ← relCohomologyMap_comp, ← LinearMap.comp_apply, ← relCohomologyMap_comp]
      rfl
    rw [hfac, rel_self_zero ↥setAS (relCohomologyMap incAS _ 3 u), map_zero]
  have heN_jS_zero : ∀ u, eN (jS u) = 0 := fun u => by
    have hfac : eN (jS u) = relCohomologyMap (ContinuousMap.id ↥setAN)
        (show Set.MapsTo (ContinuousMap.id ↥setAN) B_in_AN Set.univ from fun _ _ => Set.mem_univ _) 3
        (relCohomologyMap incAN (show Set.MapsTo incAN Set.univ setAN from fun x _ => x.2) 3 u) := by
      rw [← LinearMap.comp_apply, ← relCohomologyMap_comp, ← LinearMap.comp_apply, ← relCohomologyMap_comp]
      rfl
    rw [hfac, rel_self_zero ↥setAN (relCohomologyMap incAN _ 3 u), map_zero]
  have hfin_B : Module.finrank (ZMod 2) (RelSingCohomology (Sphere 3) setB 3) = 2 := by
    obtain ⟨eB2⟩ := setB_cohom_equiv 2
    obtain ⟨eB3⟩ := setB_cohom_equiv 3
    haveI hS3_2 : Subsingleton (SingCohomology (Sphere 3) 2) :=
      (sphere_cohomology 3 (by decide) 2).2 (by decide) (by decide)
    haveI hB3_sub : Subsingleton (SingCohomology (↥setB) 3) := by
      haveI := (sphere_cohomology 2 (by decide) 3).2 (by decide) (by decide)
      exact ⟨fun a b => eB3.injective (Subsingleton.elim _ _)⟩
    have hδ_inj : Function.Injective (lesDelta hles (Sphere 3) setB 2) := by
      rw [← LinearMap.ker_eq_bot, ← les_range_incl hles (Sphere 3) setB 2, Submodule.eq_bot_iff]
      rintro _ ⟨a, rfl⟩; rw [Subsingleton.elim a 0, map_zero]
    have hrel_surj : Function.Surjective (relToAbsMap (Sphere 3) setB 3) := fun z => by
      have hmem : z ∈ LinearMap.range (relToAbsMap (Sphere 3) setB 3) := by
        rw [les_range_relToAbs hles (Sphere 3) setB 3, LinearMap.mem_ker]; exact Subsingleton.elim _ 0
      exact hmem
    have hfin_dom : Module.finrank (ZMod 2) (SingCohomology (↥setB) 2) = 1 := by
      rw [LinearEquiv.finrank_eq eB2]; exact (sphere_cohomology 2 (by decide) 2).1 (Or.inr rfl)
    have hfin_cod : Module.finrank (ZMod 2) (SingCohomology (Sphere 3) 3) = 1 :=
      (sphere_cohomology 3 (by decide) 3).1 (Or.inr rfl)
    let K := LinearMap.ker (relToAbsMap (Sphere 3) setB 3)
    have hker : K = LinearMap.range (lesDelta hles (Sphere 3) setB 2) :=
      (les_range_delta hles (Sphere 3) setB 2).symm
    have hrange_fin : Module.finrank (ZMod 2) K = 1 := by
      rw [hker, LinearMap.finrank_range_of_inj hδ_inj, hfin_dom]
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl K
    let eSplit : (K × Q) ≃ₗ[ZMod 2] RelSingCohomology (Sphere 3) setB 3 :=
      Submodule.prodEquivOfIsCompl K Q hQ
    let eQ : Q ≃ₗ[ZMod 2] SingCohomology (Sphere 3) 3 :=
      (Submodule.quotientEquivOfIsCompl K Q hQ).symm.trans
        ((relToAbsMap (Sphere 3) setB 3).quotKerEquivOfSurjective hrel_surj)
    haveI : Module.Finite (ZMod 2) K := Module.finite_of_finrank_pos (by omega)
    haveI : Module.Finite (ZMod 2) (SingCohomology (Sphere 3) 3) := Module.finite_of_finrank_pos (by omega)
    haveI : Module.Finite (ZMod 2) Q := Module.Finite.equiv eQ.symm
    rw [← LinearEquiv.finrank_eq eSplit, Module.finrank_prod, hrange_fin,
      LinearEquiv.finrank_eq eQ, hfin_cod]
  have hfin_AN : Module.finrank (ZMod 2) (RelSingCohomology (Sphere 3) setAN 3) = 1 := by
    haveI := setAN_contractible_cohom 2 (by decide)
    haveI := setAN_contractible_cohom 3 (by decide)
    have hbij : Function.Bijective (relToAbsMap (Sphere 3) setAN 3) :=
      ⟨by rw [← LinearMap.ker_eq_bot, ← les_range_delta hles (Sphere 3) setAN 2, Submodule.eq_bot_iff]
          rintro _ ⟨a, rfl⟩; rw [Subsingleton.elim a 0, map_zero],
       fun z => by
         have : z ∈ LinearMap.range (relToAbsMap (Sphere 3) setAN 3) := by
           rw [les_range_relToAbs hles (Sphere 3) setAN 3, LinearMap.mem_ker]; exact Subsingleton.elim _ 0
         exact this⟩
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective _ hbij)]
    exact (sphere_cohomology 3 (by decide) 3).1 (Or.inr rfl)
  have hfin_AS : Module.finrank (ZMod 2) (RelSingCohomology (Sphere 3) setAS 3) = 1 := by
    haveI := setAS_contractible_cohom 2 (by decide)
    haveI := setAS_contractible_cohom 3 (by decide)
    have hbij : Function.Bijective (relToAbsMap (Sphere 3) setAS 3) :=
      ⟨by rw [← LinearMap.ker_eq_bot, ← les_range_delta hles (Sphere 3) setAS 2, Submodule.eq_bot_iff]
          rintro _ ⟨a, rfl⟩; rw [Subsingleton.elim a 0, map_zero],
       fun z => by
         have : z ∈ LinearMap.range (relToAbsMap (Sphere 3) setAS 3) := by
           rw [les_range_relToAbs hles (Sphere 3) setAS 3, LinearMap.mem_ker]; exact Subsingleton.elim _ 0
         exact this⟩
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective _ hbij)]
    exact (sphere_cohomology 3 (by decide) 3).1 (Or.inr rfl)
  have hprod_inj : ∀ w : RelSingCohomology (Sphere 3) setB 3, eS w = 0 → eN w = 0 → w = 0 := by
    let Φ : (RelSingCohomology (Sphere 3) setAN 3 × RelSingCohomology (Sphere 3) setAS 3) →ₗ[ZMod 2]
        RelSingCohomology (Sphere 3) setB 3 :=
      jS.comp (LinearMap.fst _ _ _) + jN.comp (LinearMap.snd _ _ _)
    let Ψ : RelSingCohomology (Sphere 3) setB 3 →ₗ[ZMod 2]
        (RelSingCohomology (↥setAS) B_in_AS 3 × RelSingCohomology (↥setAN) B_in_AN 3) :=
      LinearMap.prod eS eN
    have hΨΦ : Function.Bijective (Ψ.comp Φ) := by
      have hcomp_eq : ∀ p, (Ψ.comp Φ) p = ((eS.comp jS) p.1, (eN.comp jN) p.2) := by
        rintro ⟨u, v⟩
        change (eS (jS u + jN v), eN (jS u + jN v)) = (eS (jS u), eN (jN v))
        rw [map_add, map_add, heS_jN_zero v, heN_jS_zero u, add_zero, zero_add]
      refine ⟨fun p q hpq => ?_, fun ⟨a, b⟩ => ?_⟩
      · rw [hcomp_eq, hcomp_eq, Prod.mk.injEq] at hpq
        exact Prod.ext (heS_jS_bij.1 hpq.1) (heN_jN_bij.1 hpq.2)
      · obtain ⟨u, hu⟩ := heS_jS_bij.2 a; obtain ⟨v, hv⟩ := heN_jN_bij.2 b
        exact ⟨(u, v), by rw [hcomp_eq, hu, hv]⟩
    have hΦ_inj : Function.Injective Φ := fun p q hpq => hΨΦ.1 (by simp [hpq])
    haveI : Module.Finite (ZMod 2) (RelSingCohomology (Sphere 3) setAN 3) := Module.finite_of_finrank_pos (by omega)
    haveI : Module.Finite (ZMod 2) (RelSingCohomology (Sphere 3) setAS 3) := Module.finite_of_finrank_pos (by omega)
    haveI : Module.Finite (ZMod 2) (RelSingCohomology (Sphere 3) setB 3) := Module.finite_of_finrank_pos (by omega)
    have hΦ_surj : Function.Surjective Φ := by
      have hdim : Module.finrank (ZMod 2)
          (RelSingCohomology (Sphere 3) setAN 3 × RelSingCohomology (Sphere 3) setAS 3) =
          Module.finrank (ZMod 2) (RelSingCohomology (Sphere 3) setB 3) := by
        rw [Module.finrank_prod, hfin_AN, hfin_AS, hfin_B]
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hΦ_inj
    intro w hwS hwN
    obtain ⟨p, rfl⟩ := hΦ_surj w
    have hp : p = 0 := hΨΦ.1 ((Prod.ext hwS hwN).trans (map_zero _).symm)
    rw [hp, map_zero]
  let w : RelSingCohomology (Sphere 3) setB 3 :=
    relCohomologyMap f hf_maps 3 y_rel -
      (jS (relCohomologyMap fS hfS_maps 3 y_rel) + jN (relCohomologyMap fN hfN_maps 3 y_rel))
  have hf_eq_fS_on_AS : f.comp incAS = fS.comp incAS := by
    apply ContinuousMap.ext; rintro ⟨x, hx⟩
    have hx' : x.1 (Fin.last 3) ≤ 1 / 4 := hx
    simp only [f, fS, incAS, subtypeIncl, sphereSumRaw, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    split_ifs with h
    · rfl
    · push_neg at h; rw [collapseLower_of_ge (by linarith), collapseUpper_of_le hx', hα, hβ]
  have hf_eq_fN_on_AN : f.comp incAN = fN.comp incAN := by
    apply ContinuousMap.ext; rintro ⟨x, hx⟩
    have hx' : -1 / 4 ≤ x.1 (Fin.last 3) := hx
    simp only [f, fN, incAN, subtypeIncl, sphereSumRaw, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    split_ifs with h
    · rw [collapseLower_of_ge hx', collapseUpper_of_le (by linarith), hα, hβ]
    · rfl
  have hwS : eS w = 0 := by
    simp only [w, map_sub, map_add, heS_jN_zero, add_zero, sub_eq_zero]
    have hL : eS (relCohomologyMap f hf_maps 3 y_rel) =
        relCohomologyMap (f.comp incAS) (show Set.MapsTo (f.comp incAS) B_in_AS {x₀} from fun x hx => hf_maps hx) 3 y_rel := by
      rw [← LinearMap.comp_apply, ← relCohomologyMap_comp]
    have hR : eS (jS (relCohomologyMap fS hfS_maps 3 y_rel)) =
        relCohomologyMap (fS.comp incAS) (show Set.MapsTo (fS.comp incAS) B_in_AS {x₀} from fun x hx => hfS_maps hx.1) 3 y_rel := by
      rw [← LinearMap.comp_apply, ← relCohomologyMap_comp, ← LinearMap.comp_apply, ← relCohomologyMap_comp]
      generalize_proofs p1 p2; revert p1 p2; simp only [ContinuousMap.id_comp]; intro _ _; trivial
    rw [hL, hR]; generalize_proofs p1 p2; revert p1 p2; rw [hf_eq_fS_on_AS]; intro _ _; rfl
  have hwN : eN w = 0 := by
    simp only [w, map_sub, map_add, heN_jS_zero, zero_add, sub_eq_zero]
    have hL : eN (relCohomologyMap f hf_maps 3 y_rel) =
        relCohomologyMap (f.comp incAN) (show Set.MapsTo (f.comp incAN) B_in_AN {x₀} from fun x hx => hf_maps hx) 3 y_rel := by
      rw [← LinearMap.comp_apply, ← relCohomologyMap_comp]
    have hR : eN (jN (relCohomologyMap fN hfN_maps 3 y_rel)) =
        relCohomologyMap (fN.comp incAN) (show Set.MapsTo (fN.comp incAN) B_in_AN {x₀} from fun x hx => hfN_maps hx.2) 3 y_rel := by
      rw [← LinearMap.comp_apply, ← relCohomologyMap_comp, ← LinearMap.comp_apply, ← relCohomologyMap_comp]
      generalize_proofs p1 p2; revert p1 p2; simp only [ContinuousMap.id_comp]; intro _ _; trivial
    rw [hL, hR]; generalize_proofs p1 p2; revert p1 p2; rw [hf_eq_fN_on_AN]; intro _ _; rfl
  have hw0 : w = 0 := hprod_inj w hwS hwN
  have hrel_nat : ∀ {A : Set (Sphere 3)} (g : C(Sphere 3, X)) (hg : Set.MapsTo g A {x₀}),
      relToAbsMap (Sphere 3) A 3 (relCohomologyMap g hg 3 y_rel) = cohomologyMap g 3 y := by
    intro A g hg; rw [← hy_rel]
    induction y_rel using Submodule.Quotient.induction_on with | _ c => rfl
  have hrel_jS : relToAbsMap (Sphere 3) setB 3 (jS (relCohomologyMap fS hfS_maps 3 y_rel)) =
      cohomologyMap fS 3 y := by
    rw [← hrel_nat fS hfS_maps]
    induction relCohomologyMap fS hfS_maps 3 y_rel using Submodule.Quotient.induction_on with | _ c => rfl
  have hrel_jN : relToAbsMap (Sphere 3) setB 3 (jN (relCohomologyMap fN hfN_maps 3 y_rel)) =
      cohomologyMap fN 3 y := by
    rw [← hrel_nat fN hfN_maps]
    induction relCohomologyMap fN hfN_maps 3 y_rel using Submodule.Quotient.induction_on with | _ c => rfl
  have h0 := congrArg (relToAbsMap (Sphere 3) setB 3) hw0
  simp only [w, map_sub, map_add, map_zero, sub_eq_zero, hrel_nat f hf_maps, hrel_jS, hrel_jN] at h0
  have hfS_eq : cohomologyMap fS 3 y = cohomologyMap α 3 y := by
    rcases collapseLower_homotopic_id with ⟨H⟩
    simp only [fS, cohomologyMap_comp, LinearMap.comp_apply, homotopy_invariance H 3,
      cohomologyMap_id, LinearMap.id_apply]
  have hfN_eq : cohomologyMap fN 3 y = cohomologyMap β 3 y := by
    rcases collapseLower_homotopic_id with ⟨H⟩
    simp only [fN, collapseUpper, cohomologyMap_comp, LinearMap.comp_apply,
      cohomologyMap_homeo_sphere3_eq_id, homotopy_invariance H 3,
      cohomologyMap_id, LinearMap.id_apply]
  rw [h0, hfS_eq, hfN_eq]

end
end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.SphereOps
