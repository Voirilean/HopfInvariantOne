import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Hemispheres
import HopfInvariantOne.Impl.Cohomology.TwoCell.Toolkit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.FiveLemma
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleEval
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj.ConeSlant
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellStepAux

/-!
# Normalized Nonzero Relative 3-Cocycle on `(ClosedBall 3, closedBallBoundary 2)`

Constructs the boundary-collapsing map `diskCollapse3 : (ClosedBall 3, S^2) → (Sphere 3, {N})`,
proves it induces a bijection on `H^3(-; ℤ₂)` via thickening, excision, and the southern-hemisphere
homeomorphism, and pulls back a normalized generator of `H^3(S^3; ℤ₂)` to obtain a normalized
relative 3-cocycle representing a nonzero class in `H^3(ClosedBall 3, closedBallBoundary 2; ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj

open Classical CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellStepAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleEval

private lemma closedBall_norm_le_one {d : ℕ} (x : ClosedBall d) : ‖x.1‖ ≤ 1 := by
  have h := x.2
  rw [Metric.mem_closedBall, dist_zero_right] at h
  exact h

/-- Boundary-collapsing map `ClosedBall 3 → Sphere 3`:
`x ↦ (2 √(1 - ‖x‖²) · x, 2‖x‖² - 1)`. -/
noncomputable def diskCollapse3 : C(ClosedBall 3, Sphere 3) where
  toFun x :=
    ⟨snocVec 2 ((2 * Real.sqrt (1 - ‖x.1‖ ^ 2)) • x.1) (2 * ‖x.1‖ ^ 2 - 1), by
      rw [Metric.mem_sphere, dist_zero_right]
      have hx : ‖x.1‖ ≤ 1 := closedBall_norm_le_one x
      have h1 : 0 ≤ 1 - ‖x.1‖ ^ 2 := by nlinarith [norm_nonneg x.1]
      have hsq : ‖snocVec 2 ((2 * Real.sqrt (1 - ‖x.1‖ ^ 2)) • x.1) (2 * ‖x.1‖ ^ 2 - 1)‖ ^ 2 = 1 := by
        rw [norm_sq_snocVec, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)), mul_pow, mul_pow,
          Real.sq_sqrt h1]
        ring
      nlinarith [norm_nonneg (snocVec 2 ((2 * Real.sqrt (1 - ‖x.1‖ ^ 2)) • x.1) (2 * ‖x.1‖ ^ 2 - 1))]⟩
  continuous_toFun := by
    have hnorm : Continuous (fun x : ClosedBall 3 => ‖x.1‖) :=
      continuous_subtype_val.norm
    have hv : Continuous (fun x : ClosedBall 3 => (2 * Real.sqrt (1 - ‖x.1‖ ^ 2)) • x.1) :=
      (continuous_const.mul ((continuous_const.sub (hnorm.pow 2)).sqrt)).smul continuous_subtype_val
    have hc : Continuous (fun x : ClosedBall 3 => 2 * ‖x.1‖ ^ 2 - 1) :=
      (continuous_const.mul (hnorm.pow 2)).sub continuous_const
    exact ((continuous_snocVec 2).comp (hv.prod_mk hc)).subtype_mk _

lemma diskCollapse3_mapsTo_bdry :
    Set.MapsTo diskCollapse3 (closedBallBoundary 2) {northPole 3} := by
  rintro x ⟨s, rfl⟩
  apply Subtype.ext
  ext i
  change snocVec 2 ((2 * Real.sqrt (1 - ‖(sphereToClosedBall 2 s).1‖ ^ 2)) •
    (sphereToClosedBall 2 s).1) (2 * ‖(sphereToClosedBall 2 s).1‖ ^ 2 - 1) i = (northPole 3).1 i
  have hs : ‖(sphereToClosedBall 2 s).1‖ = 1 := sphere_norm_eq_one s
  rw [hs]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [snocVec_last]
    simp [northPole_apply]
    norm_num
  · have hne : j.castSucc ≠ (3 : Fin 4) := Fin.ne_of_lt j.is_lt
    simp [northPole_apply, snocVec_castSucc, hne]

private lemma diskCollapse3_last (x : ClosedBall 3) :
    (diskCollapse3 x).1 (Fin.last 3) = 2 * ‖x.1‖ ^ 2 - 1 :=
  snocVec_last 2 _ _

private noncomputable def southInvVec (y : ↥(southHemi 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / (2 * Real.sqrt ((1 - y.1.1 (Fin.last 3)) / 2))) • dropLastVec 2 y.1.1

private lemma southInvVec_norm_sq (y : ↥(southHemi 3)) :
    ‖southInvVec y‖ ^ 2 = (1 + y.1.1 (Fin.last 3)) / 2 := by
  have hy3 : y.1.1 (Fin.last 3) ≤ 0 := not_lt.mp y.2
  have ht_pos : 0 < (1 - y.1.1 (Fin.last 3)) / 2 := by linarith
  have hdrop : ‖dropLastVec 2 y.1.1‖ ^ 2 = 1 - (y.1.1 (Fin.last 3)) ^ 2 := by
    linarith [norm_sq_dropLastVec 2 y.1]
  unfold southInvVec
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr ht_pos))),
    mul_pow, one_div, inv_pow, mul_pow, Real.sq_sqrt ht_pos.le, hdrop]
  have hne : (1 - y.1.1 (Fin.last 3)) ≠ 0 := by linarith
  field_simp [hne]
  ring

private lemma southInvVec_mem_ball (y : ↥(southHemi 3)) :
    southInvVec y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hy3 : y.1.1 (Fin.last 3) ≤ 0 := not_lt.mp y.2
  have hle : ‖southInvVec y‖ ^ 2 ≤ 1 := by rw [southInvVec_norm_sq y]; linarith
  nlinarith [norm_nonneg (southInvVec y)]

private lemma southInvVec_not_north (y : ↥(southHemi 3)) :
    (⟨southInvVec y, southInvVec_mem_ball y⟩ : ClosedBall 3) ∈ (diskCollapse3 ⁻¹' openNorth 3)ᶜ := by
  show ¬ (0 : ℝ) < (diskCollapse3 ⟨southInvVec y, southInvVec_mem_ball y⟩).1 (Fin.last 3)
  rw [diskCollapse3_last, southInvVec_norm_sq y]
  have hy3 : y.1.1 (Fin.last 3) ≤ 0 := not_lt.mp y.2
  linarith

/-- Homeomorphism between the lower disk `{‖x‖ ≤ 1/√2}` and `southHemi 3`. -/
private noncomputable def diskCollapse3SouthHomeo :
    ↥((diskCollapse3 ⁻¹' openNorth 3)ᶜ : Set (ClosedBall 3)) ≃ₜ ↥(southHemi 3) where
  toFun x := ⟨diskCollapse3 x.1, x.2⟩
  invFun y := ⟨⟨southInvVec y, southInvVec_mem_ball y⟩, southInvVec_not_north y⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    have hx_le : 2 * ‖x.1.1‖ ^ 2 - 1 ≤ 0 := by
      have hx' : ¬ (0 : ℝ) < (diskCollapse3 x.1).1 (Fin.last 3) := x.2
      rw [diskCollapse3_last] at hx'
      exact not_lt.mp hx'
    have ht : (1 - (2 * ‖x.1.1‖ ^ 2 - 1)) / 2 = 1 - ‖x.1.1‖ ^ 2 := by ring
    have hpos : 0 < 1 - ‖x.1.1‖ ^ 2 := by linarith
    change southInvVec ⟨diskCollapse3 x.1, x.2⟩ = x.1.1
    unfold southInvVec
    rw [diskCollapse3_last x.1]
    have hdrop : dropLastVec 2 (diskCollapse3 x.1).1 =
        (2 * Real.sqrt (1 - ‖x.1.1‖ ^ 2)) • x.1.1 := by
      ext j
      change snocVec 2 ((2 * Real.sqrt (1 - ‖x.1.1‖ ^ 2)) • x.1.1)
        (2 * ‖x.1.1‖ ^ 2 - 1) j.castSucc = _
      rw [snocVec_castSucc]
    rw [ht, hdrop, smul_smul]
    have hne : 2 * Real.sqrt (1 - ‖x.1.1‖ ^ 2) ≠ 0 :=
      ne_of_gt (mul_pos (by norm_num) (Real.sqrt_pos.mpr hpos))
    rw [one_div_mul_cancel hne, one_smul]
  right_inv y := by
    apply Subtype.ext; apply Subtype.ext
    have hy3 : y.1.1 (Fin.last 3) ≤ 0 := not_lt.mp y.2
    have ht_pos : 0 < (1 - y.1.1 (Fin.last 3)) / 2 := by linarith
    ext i
    change snocVec 2 ((2 * Real.sqrt (1 - ‖southInvVec y‖ ^ 2)) • southInvVec y)
      (2 * ‖southInvVec y‖ ^ 2 - 1) i = y.1.1 i
    rw [southInvVec_norm_sq y]
    have hsub : 1 - (1 + y.1.1 (Fin.last 3)) / 2 = (1 - y.1.1 (Fin.last 3)) / 2 := by ring
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [snocVec_last]; ring
    · simp only [snocVec_castSucc, hsub]
      unfold southInvVec
      rw [smul_smul]
      have hne : 2 * Real.sqrt ((1 - y.1.1 (Fin.last 3)) / 2) ≠ 0 :=
        ne_of_gt (mul_pos (by norm_num) (Real.sqrt_pos.mpr ht_pos))
      rw [mul_one_div_cancel hne, one_smul]
      simp [dropLastVec]
  continuous_toFun := (diskCollapse3.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have hy3 : Continuous (fun y : ↥(southHemi 3) => y.1.1 (Fin.last 3)) :=
      (continuous_lastCoord 3).comp continuous_subtype_val
    have ht : Continuous (fun y : ↥(southHemi 3) => (1 - y.1.1 (Fin.last 3)) / 2) :=
      (continuous_const.sub hy3).div_const 2
    have hdenom : Continuous (fun y : ↥(southHemi 3) => 2 * Real.sqrt ((1 - y.1.1 (Fin.last 3)) / 2)) :=
      continuous_const.mul ht.sqrt
    have hne : ∀ y : ↥(southHemi 3), 2 * Real.sqrt ((1 - y.1.1 (Fin.last 3)) / 2) ≠ 0 := fun y => by
      have hy : y.1.1 (Fin.last 3) ≤ 0 := not_lt.mp y.2
      exact ne_of_gt (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith)))
    have hdrop : Continuous (fun y : ↥(southHemi 3) => dropLastVec 2 y.1.1) :=
      (continuous_dropLastVec 2).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (((continuous_const.div hdenom hne).smul hdrop).subtype_mk _).subtype_mk _

/-- `diskCollapse3` induces a bijection on `H^3(Sphere 3, {northPole 3}) → H^3(ClosedBall 3, S^2)`. -/
lemma diskCollapse3_relCohomologyMap_bijective :
    Function.Bijective (relCohomologyMap diskCollapse3 diskCollapse3_mapsTo_bdry 3) := by
  let A_S : Set (Sphere 3) := upperBand 3
  let U_S : Set (Sphere 3) := openNorth 3
  let A_D : Set (ClosedBall 3) := diskCollapse3 ⁻¹' A_S
  let U_D : Set (ClosedBall 3) := diskCollapse3 ⁻¹' U_S
  have hsub_S : ({northPole 3} : Set (Sphere 3)) ⊆ A_S := by
    rintro _ rfl; exact (upperBandNorth 3).2
  have hsub_D : closedBallBoundary 2 ⊆ A_D := fun x hx => hsub_S (diskCollapse3_mapsTo_bdry hx)
  -- Step 1: thickening on `S^3` via `upperBandContractible 3`
  have hth_S : Function.Bijective (relCohomologyMap (ContinuousMap.id (Sphere 3)) hsub_S 3) := by
    apply bijective_relCohomologyMap_of_abs_and_sub_bijective
    · intro k; rw [cohomologyMap_id]; exact Function.bijective_id
    · intro k
      let inc := restrictPairMap (ContinuousMap.id (Sphere 3)) hsub_S
      let ret : C(↥A_S, ↥({northPole 3} : Set (Sphere 3))) :=
        ContinuousMap.const ↥A_S ⟨northPole 3, rfl⟩
      have hleft : ContinuousMap.Homotopic (ret.comp inc) (ContinuousMap.id _) := by
        have h : ret.comp inc = ContinuousMap.id _ := by
          apply ContinuousMap.ext; intro x; apply Subtype.ext; exact x.2.symm
        rw [h]
      have hright : ContinuousMap.Homotopic (inc.comp ret) (ContinuousMap.id _) :=
        ⟨upperBandContractible 3⟩
      exact bijective_cohomologyMap_of_homotopyEquiv
        { toFun := inc, invFun := ret, left_inv := hleft, right_inv := hright } k
  -- Step 2: thickening on `D^3` via radial projection onto `S^2`
  have hnorm_ge : ∀ x : ↥A_D, (1 / 2 : ℝ) ≤ ‖x.1.1‖ := fun x => by
    have hx : (-1 / 2 : ℝ) ≤ (diskCollapse3 x.1).1 (Fin.last 3) := x.2
    rw [diskCollapse3_last] at hx
    nlinarith [norm_nonneg x.1.1]
  have hth_D : Function.Bijective (relCohomologyMap (ContinuousMap.id (ClosedBall 3)) hsub_D 3) := by
    apply bijective_relCohomologyMap_of_abs_and_sub_bijective
    · intro k; rw [cohomologyMap_id]; exact Function.bijective_id
    · intro k
      let inc := restrictPairMap (ContinuousMap.id (ClosedBall 3)) hsub_D
      let ret : C(↥A_D, ↥(closedBallBoundary 2)) :=
        ⟨fun x =>
          have hpos : 0 < ‖x.1.1‖ := lt_of_lt_of_le (by norm_num) (hnorm_ge x)
          let s : Sphere 2 := ⟨‖x.1.1‖⁻¹ • x.1.1, by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩
          ⟨sphereToClosedBall 2 s, ⟨s, rfl⟩⟩, by
          have hne : ∀ x : ↥A_D, ‖x.1.1‖ ≠ 0 := fun x =>
            ne_of_gt (lt_of_lt_of_le (by norm_num) (hnorm_ge x))
          have hv : Continuous (fun x : ↥A_D => ‖x.1.1‖⁻¹ • x.1.1) :=
            (((continuous_subtype_val.comp continuous_subtype_val).norm).inv₀ hne).smul
              (continuous_subtype_val.comp continuous_subtype_val)
          exact (hv.subtype_mk _).subtype_mk _⟩
      have hleft : ContinuousMap.Homotopic (ret.comp inc) (ContinuousMap.id _) := by
        have h : ret.comp inc = ContinuousMap.id _ := by
          apply ContinuousMap.ext; intro x; apply Subtype.ext; apply Subtype.ext
          rcases x.2 with ⟨s, hs⟩
          change ‖x.1.1‖⁻¹ • x.1.1 = x.1.1
          have h1 : ‖x.1.1‖ = 1 := by rw [← hs]; exact sphere_norm_eq_one s
          rw [h1, inv_one, one_smul]
        rw [h]
      have hright : ContinuousMap.Homotopic (inc.comp ret) (ContinuousMap.id _) := by
        refine ⟨{
          toFun := fun tx =>
            let t : ℝ := tx.1
            let x : ↥A_D := tx.2
            let c : ℝ := (1 - t) / ‖x.1.1‖ + t
            have hpos : 0 < ‖x.1.1‖ := lt_of_lt_of_le (by norm_num) (hnorm_ge x)
            have hx1 : ‖x.1.1‖ ≤ 1 := closedBall_norm_le_one x.1
            have hc_pos : 0 ≤ c := by
              dsimp only [c]
              exact add_nonneg (div_nonneg (sub_nonneg.mpr tx.1.2.2) hpos.le) tx.1.2.1
            have hcnorm : ‖c • x.1.1‖ = (1 - t) + t * ‖x.1.1‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_pos]
              dsimp only [c]; field_simp [hpos.ne']
            ⟨⟨c • x.1.1, by
              rw [Metric.mem_closedBall, dist_zero_right, hcnorm]
              nlinarith [tx.1.2.1, tx.1.2.2]⟩, by
              show (-1 / 2 : ℝ) ≤ (diskCollapse3 ⟨c • x.1.1, _⟩).1 (Fin.last 3)
              rw [diskCollapse3_last, hcnorm]
              have hge : (1 / 2 : ℝ) ≤ (1 - t) + t * ‖x.1.1‖ := by
                nlinarith [tx.1.2.1, tx.1.2.2, hnorm_ge x]
              nlinarith⟩
          continuous_toFun := by
            have hne : ∀ tx : unitInterval × ↥A_D, ‖tx.2.1.1‖ ≠ 0 := fun tx =>
              ne_of_gt (lt_of_lt_of_le (by norm_num) (hnorm_ge tx.2))
            have h1 : Continuous (fun tx : unitInterval × ↥A_D =>
                ((1 - (tx.1 : ℝ)) / ‖tx.2.1.1‖ + (tx.1 : ℝ)) • tx.2.1.1) :=
              (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
                ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).norm) hne).add
                (continuous_subtype_val.comp continuous_fst)).smul
                (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
            exact (h1.subtype_mk _).subtype_mk _
          map_zero_left := fun x => by
            apply Subtype.ext; apply Subtype.ext
            change (((1 - (0 : ℝ)) / ‖x.1.1‖ + 0) • x.1.1) = ‖x.1.1‖⁻¹ • x.1.1
            simp [one_div]
          map_one_left := fun x => by
            apply Subtype.ext; apply Subtype.ext
            change (((1 - (1 : ℝ)) / ‖x.1.1‖ + 1) • x.1.1) = x.1.1
            simp }⟩
      exact bijective_cohomologyMap_of_homotopyEquiv
        { toFun := inc, invFun := ret, left_inv := hleft, right_inv := hright } k
  -- Step 3: Excision on `S^3` and `D^3`
  have hcl_S : closure U_S ⊆ interior A_S := closure_openNorth_subset_interior_upperBand 3
  have hcl_D : closure U_D ⊆ interior A_D :=
    (diskCollapse3.continuous.closure_preimage_subset U_S).trans
      ((Set.preimage_mono hcl_S).trans (preimage_interior_subset_interior_preimage diskCollapse3.continuous))
  have hexc_S := HopfInvariantOne.Impl.Cohomology.Main.excision U_S A_S hcl_S 3
  have hexc_D := HopfInvariantOne.Impl.Cohomology.Main.excision U_D A_D hcl_D 3
  -- Step 4: Homeomorphism on excised pairs
  have hhomeo : Function.Bijective (relCohomologyMap (diskCollapse3SouthHomeo : C(_, _))
      (A := { x : ↥(U_Dᶜ) | (x : ClosedBall 3) ∈ A_D })
      (B := equatorBand 3) (fun _ hx => hx) 3) :=
    bijective_relCohomologyMap_of_homeomorph HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
      diskCollapse3SouthHomeo (fun _ hx => hx) (fun y hy => by
        change (diskCollapse3 (diskCollapse3SouthHomeo.symm y).1) ∈ A_S
        have h := congrArg Subtype.val (diskCollapse3SouthHomeo.apply_symm_apply y)
        change (diskCollapse3SouthHomeo (diskCollapse3SouthHomeo.symm y)).1 ∈ A_S
        rw [h]; exact hy) 3
  -- Combine the 3 commutative squares
  have h1 : (relCohomologyMap (diskCollapse3SouthHomeo : C(_, _))
      (A := { x : ↥(U_Dᶜ) | (x : ClosedBall 3) ∈ A_D }) (B := equatorBand 3) (fun _ hx => hx) 3).comp
      (relCohomologyMap (subtypeIncl (U_Sᶜ)) (fun _ hx => hx) 3) =
      (relCohomologyMap (subtypeIncl (U_Dᶜ)) (fun _ hx => hx) 3).comp
      (relCohomologyMap diskCollapse3 (Set.mapsTo_preimage diskCollapse3 A_S) 3) := by
    rw [← HopfInvariantOne.Impl.Cohomology.SphereCoho.relCohomologyMap_comp,
      ← HopfInvariantOne.Impl.Cohomology.SphereCoho.relCohomologyMap_comp]
    exact relCohomologyMap_congr (by ext x; rfl) _ _ 3
  have hmid : Function.Bijective
      (relCohomologyMap diskCollapse3 (Set.mapsTo_preimage diskCollapse3 A_S) 3) := by
    have hcomp : Function.Bijective
        ((relCohomologyMap (subtypeIncl (U_Dᶜ)) (fun _ hx => hx) 3).comp
          (relCohomologyMap diskCollapse3 (Set.mapsTo_preimage diskCollapse3 A_S) 3)) := by
      rw [← h1]; exact hhomeo.comp hexc_S
    exact ⟨Function.Injective.of_comp hcomp.1, fun y => by
      rcases hcomp.2 (relCohomologyMap (subtypeIncl (U_Dᶜ)) (fun _ hx => hx) 3 y) with ⟨x, hx⟩
      exact ⟨x, hexc_D.1 hx⟩⟩
  have h2 : (relCohomologyMap (ContinuousMap.id (ClosedBall 3)) hsub_D 3).comp
      (relCohomologyMap diskCollapse3 (Set.mapsTo_preimage diskCollapse3 A_S) 3) =
      (relCohomologyMap diskCollapse3 diskCollapse3_mapsTo_bdry 3).comp
      (relCohomologyMap (ContinuousMap.id (Sphere 3)) hsub_S 3) := by
    rw [← HopfInvariantOne.Impl.Cohomology.SphereCoho.relCohomologyMap_comp,
      ← HopfInvariantOne.Impl.Cohomology.SphereCoho.relCohomologyMap_comp]
    exact relCohomologyMap_congr (by ext x; rfl) _ _ 3
  have hcomp2 : Function.Bijective
      ((relCohomologyMap diskCollapse3 diskCollapse3_mapsTo_bdry 3).comp
        (relCohomologyMap (ContinuousMap.id (Sphere 3)) hsub_S 3)) := by
    rw [← h2]; exact hth_D.comp hmid
  refine ⟨fun a b hab => ?_, fun y => ?_⟩
  · rcases hth_S.2 a with ⟨a', rfl⟩
    rcases hth_S.2 b with ⟨b', rfl⟩
    exact congrArg _ (hcomp2.1 hab)
  · rcases hcomp2.2 y with ⟨x, hx⟩
    exact ⟨relCohomologyMap (ContinuousMap.id (Sphere 3)) hsub_S 3 x, hx⟩

/-- Every normalized cocycle of degree `m + 1 ≥ 1` vanishes on any singleton `{x₀}`. -/
lemma normalized_vanishes_on_singleton {X : Type} [TopologicalSpace X] (x₀ : X) (m : ℕ)
    (φ : SingCochain X (m + 1)) (hφ : IsNormalizedCochain φ) :
    φ ∈ RelSingCochain X {x₀} (m + 1) := by
  intro σ hσ
  let α : SimplexCategory.mk (m + 1) ⟶ SimplexCategory.mk 0 :=
    SimplexCategory.Hom.mk (OrderHom.const _ 0)
  have hnotinj : ¬ Function.Injective α.toOrderHom := by
    intro hinj
    have h01 := hinj (show α.toOrderHom 0 = α.toOrderHom 1 from rfl)
    exact Fin.zero_ne_one h01
  have hfac : σ = (ContinuousMap.const (StdSimplex 0) x₀).comp (SimplexCategory.toTop.map α) := by
    ext t; exact hσ ⟨t, rfl⟩
  rw [hfac]
  exact hφ (ContinuousMap.const (StdSimplex 0) x₀) α hnotinj

/-- Existence of a normalized relative 3-cocycle on `(ClosedBall 3, closedBallBoundary 2)`
whose relative cohomology class is nonzero. -/
theorem exists_normalized_relCocycle_disk3 :
    ∃ φ : LinearMap.ker (relCoboundary (ClosedBall 3) (closedBallBoundary 2) 3),
      IsNormalizedCochain φ.1.1 ∧
      (Submodule.Quotient.mk φ :
        RelSingCohomology (ClosedBall 3) (closedBallBoundary 2) 3) ≠ 0 := by
  have hS3 : Module.finrank (ZMod 2) (SingCohomology (Sphere 3) 3) = 1 :=
    (HopfInvariantOne.Impl.Cohomology.Main.sphere_cohomology 3 (by omega) 3).1 (Or.inr rfl)
  have hne_abs : ∃ u : SingCohomology (Sphere 3) 3, u ≠ 0 := by
    by_contra h
    push_neg at h
    haveI : Subsingleton (SingCohomology (Sphere 3) 3) := ⟨fun a b => by rw [h a, h b]⟩
    have := Module.finrank_zero_of_subsingleton (R := ZMod 2) (M := SingCohomology (Sphere 3) 3)
    omega
  rcases hne_abs with ⟨u, hu⟩
  obtain ⟨ψ_simp, hψ_simp⟩ := rep_by_simpMap 3 (by omega) u
  let ψ : LinearMap.ker (coboundary (Sphere 3) 3) :=
    ⟨fun σ => (ψ_simp.toFun 3 σ).1 (𝟙 (SimplexCategory.mk 3)), by
      ext σ
      change ∑ i : Fin 5, (ψ_simp.toFun 3 ((singSimpSet (Sphere 3)).map (SimplexCategory.δ i) σ)).1
        (𝟙 (SimplexCategory.mk 3)) = 0
      have hsum : (∑ i : Fin 5,
          (ψ_simp.toFun 3 ((singSimpSet (Sphere 3)).map (SimplexCategory.δ i) σ)).1
            (𝟙 (SimplexCategory.mk 3))) =
          ∑ i : Fin 5, (ψ_simp.toFun 4 σ).1 (SimplexCategory.δ i ≫ 𝟙 (SimplexCategory.mk 4)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ψ_simp.naturality (SimplexCategory.δ i) σ]
        change (ψ_simp.toFun 4 σ).1 (𝟙 _ ≫ SimplexCategory.δ i) = _
        rw [Category.id_comp, Category.comp_id]
      rw [hsum]
      exact (ψ_simp.toFun 4 σ).2.2 (𝟙 (SimplexCategory.mk 4))⟩
  have hψ_norm : IsNormalizedCochain ψ.1 := by
    intro k σ α hnotinj
    change (ψ_simp.toFun 3 ((singSimpSet (Sphere 3)).map α σ)).1 (𝟙 (SimplexCategory.mk 3)) = 0
    rw [ψ_simp.naturality α σ]
    change (ψ_simp.toFun k σ).1 (𝟙 _ ≫ α) = 0
    rw [Category.id_comp]
    exact (ψ_simp.toFun k σ).2.1 α hnotinj
  have hψ_rel : ψ.1 ∈ RelSingCochain (Sphere 3) {northPole 3} 3 :=
    normalized_vanishes_on_singleton (northPole 3) 2 ψ.1 hψ_norm
  let ψ_rel : LinearMap.ker (relCoboundary (Sphere 3) {northPole 3} 3) :=
    ⟨⟨ψ.1, hψ_rel⟩, Subtype.ext ψ.2⟩
  have hψ_rel_ne : (Submodule.Quotient.mk ψ_rel :
      RelSingCohomology (Sphere 3) {northPole 3} 3) ≠ 0 := by
    intro h0
    have habs : relToAbsMap (Sphere 3) {northPole 3} 3 (Submodule.Quotient.mk ψ_rel) = 0 := by
      rw [h0, map_zero]
    have heq : relToAbsMap (Sphere 3) {northPole 3} 3 (Submodule.Quotient.mk ψ_rel) = u := by
      exact hψ_simp
    exact hu (heq.symm.trans habs)
  let φ : LinearMap.ker (relCoboundary (ClosedBall 3) (closedBallBoundary 2) 3) :=
    ⟨relCochainPullback diskCollapse3 diskCollapse3_mapsTo_bdry 3 ψ_rel.1, by
      change relCoboundary (ClosedBall 3) (closedBallBoundary 2) 3
        (relCochainPullback diskCollapse3 diskCollapse3_mapsTo_bdry 3 ψ_rel.1) = 0
      rw [relCoboundary_relCochainPullback, ψ_rel.2, map_zero]⟩
  refine ⟨φ, ?_, ?_⟩
  · intro k σ α hnotinj
    change ψ.1 (diskCollapse3.comp (σ.comp (SimplexCategory.toTop.map α))) = 0
    have hcomp : diskCollapse3.comp (σ.comp (SimplexCategory.toTop.map α)) =
        (diskCollapse3.comp σ).comp (SimplexCategory.toTop.map α) := by ext t; rfl
    rw [hcomp]
    exact hψ_norm (diskCollapse3.comp σ) α hnotinj
  · intro h0
    apply hψ_rel_ne
    apply diskCollapse3_relCohomologyMap_bijective.1
    rw [map_zero]
    exact h0

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj
