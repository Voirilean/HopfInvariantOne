import Mathlib
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Embedding.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.DiskModel.OpenCell
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Avoid.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.RadialRetract

/-!
# Connectivity of finite reduced CW complexes

Proves `isNConnected_finReducedCW`: every finite reduced CW complex `W` with cells in
dimensions `≥ n + 1` (`IsFinReducedCW n W`) is `n`-connected (`IsNConnected n W.space`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.CWConn

open scoped BigOperators RealInnerProductSpace Classical
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Embedding
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.DiskModel.OpenCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Avoid.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop

private abbrev OpenBall (k : ℕ) : Type :=
  { z : ClosedBall k // ‖(z : EuclideanSpace ℝ (Fin k))‖ < 1 }

private abbrev SimplexInt (k : ℕ) : Type :=
  { t : StdSimplex k // ∀ i : Fin (k + 1), 0 < t.1 i }

/-! ### Homeomorphism `OpenBall k ≃ₜ SimplexInt k` via radial map and softmax -/

private noncomputable def diskToRn (k : ℕ) : OpenBall k ≃ₜ (Fin k → ℝ) where
  toFun z j := (z.1 : EuclideanSpace ℝ (Fin k)) j / (1 - ‖(z.1 : EuclideanSpace ℝ (Fin k))‖)
  invFun w :=
    let v : EuclideanSpace ℝ (Fin k) := (EuclideanSpace.equiv (Fin k) ℝ).symm w
    let u : EuclideanSpace ℝ (Fin k) := (1 + ‖v‖)⁻¹ • v
    have hu_lt : ‖u‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), inv_mul_lt_iff₀ (by positivity)]
      linarith [norm_nonneg v]
    ⟨⟨u, by rw [Metric.mem_closedBall, dist_zero_right]; exact hu_lt.le⟩, hu_lt⟩
  left_inv z := by
    apply Subtype.ext; apply Subtype.ext
    set x : EuclideanSpace ℝ (Fin k) := z.1.1
    have hx_lt : ‖x‖ < 1 := z.2
    have h1x : 0 < 1 - ‖x‖ := by linarith
    have hv_eq : (EuclideanSpace.equiv (Fin k) ℝ).symm (fun j => x j / (1 - ‖x‖)) = (1 - ‖x‖)⁻¹ • x := by
      ext j; simp [div_eq_inv_mul]
    show (1 + ‖(EuclideanSpace.equiv (Fin k) ℝ).symm (fun j => x j / (1 - ‖x‖))‖)⁻¹ •
        (EuclideanSpace.equiv (Fin k) ℝ).symm (fun j => x j / (1 - ‖x‖)) = x
    rw [hv_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1x.le), smul_smul]
    have hcoeff : (1 + (1 - ‖x‖)⁻¹ * ‖x‖)⁻¹ * (1 - ‖x‖)⁻¹ = 1 := by
      field_simp [h1x.ne']
    rw [hcoeff, one_smul]
  right_inv w := by
    set v : EuclideanSpace ℝ (Fin k) := (EuclideanSpace.equiv (Fin k) ℝ).symm w
    set u : EuclideanSpace ℝ (Fin k) := (1 + ‖v‖)⁻¹ • v
    have h1v : 0 < 1 + ‖v‖ := by positivity
    have hu_norm : ‖u‖ = ‖v‖ / (1 + ‖v‖) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1v.le), inv_mul_eq_div]
    ext j
    show u j / (1 - ‖u‖) = w j
    have huj : u j = (1 + ‖v‖)⁻¹ * w j := by simp [u, v]
    rw [huj, hu_norm]
    field_simp [h1v.ne']
  continuous_toFun := by
    apply continuous_pi; intro j
    have hval : Continuous (fun z : OpenBall k => (z.1 : EuclideanSpace ℝ (Fin k))) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((continuous_apply j).comp ((EuclideanSpace.equiv (Fin k) ℝ).continuous.comp hval)).div
      (continuous_const.sub (continuous_norm.comp hval)) (fun z => ne_of_gt (by linarith [z.2]))
  continuous_invFun := by
    have hv : Continuous (fun w : Fin k → ℝ => (EuclideanSpace.equiv (Fin k) ℝ).symm w) :=
      (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous
    have hu : Continuous (fun w : Fin k → ℝ =>
        (1 + ‖(EuclideanSpace.equiv (Fin k) ℝ).symm w‖)⁻¹ • (EuclideanSpace.equiv (Fin k) ℝ).symm w) :=
      ((continuous_const.add (continuous_norm.comp hv)).inv₀ (fun w => by
        change 1 + ‖(EuclideanSpace.equiv (Fin k) ℝ).symm w‖ ≠ 0
        linarith [norm_nonneg ((EuclideanSpace.equiv (Fin k) ℝ).symm w)])).smul hv
    exact Continuous.subtype_mk (Continuous.subtype_mk hu _) _

private noncomputable def softmaxDenom {k : ℕ} (w : Fin k → ℝ) : ℝ :=
  1 + ∑ j : Fin k, Real.exp (w j)

private lemma softmaxDenom_pos {k : ℕ} (w : Fin k → ℝ) : 0 < softmaxDenom w := by
  unfold softmaxDenom
  have : (0 : ℝ) ≤ ∑ j : Fin k, Real.exp (w j) :=
    Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)
  linarith

private noncomputable def rnToSimplexInt (k : ℕ) : (Fin k → ℝ) ≃ₜ SimplexInt k where
  toFun w :=
    have hS : 0 < softmaxDenom w := softmaxDenom_pos w
    ⟨⟨Fin.snoc (fun j => (⟨Real.exp (w j) / softmaxDenom w, (div_pos (Real.exp_pos _) hS).le⟩ : NNReal))
        (⟨1 / softmaxDenom w, (div_pos zero_lt_one hS).le⟩ : NNReal), by
      change ∑ i : Fin (k + 1), _ = (1 : NNReal)
      apply NNReal.coe_injective; push_cast
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, NNReal.coe_mk]
      rw [← Finset.sum_div]; field_simp [hS.ne']; simp [softmaxDenom]; ring⟩, fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [← NNReal.coe_lt_coe]
        change (0 : ℝ) < (Fin.snoc (α := fun _ => NNReal) _ _ (Fin.last k) : ℝ)
        rw [Fin.snoc_last]
        exact div_pos zero_lt_one hS
      · rw [← NNReal.coe_lt_coe]
        change (0 : ℝ) < (Fin.snoc (α := fun _ => NNReal) _ _ j.castSucc : ℝ)
        rw [Fin.snoc_castSucc]
        exact div_pos (Real.exp_pos _) hS⟩
  invFun t j := Real.log (((t.1.1 j.castSucc : NNReal) : ℝ) / ((t.1.1 (Fin.last k) : NNReal) : ℝ))
  left_inv w := by
    ext j
    have hS : 0 < softmaxDenom w := softmaxDenom_pos w
    dsimp only
    rw [Fin.snoc_castSucc (α := fun _ => NNReal)]
    erw [Fin.snoc_last]
    simp only [NNReal.coe_mk]
    have : (Real.exp (w j) / softmaxDenom w) / (1 / softmaxDenom w) = Real.exp (w j) := by
      field_simp [hS.ne']
    rw [this, Real.log_exp]
  right_inv t := by
    apply Subtype.ext; apply Subtype.ext; funext i; apply NNReal.coe_injective
    have hpos : ∀ r : Fin (k + 1), (0 : ℝ) < ((t.1.1 r : NNReal) : ℝ) :=
      fun r => NNReal.coe_lt_coe.mpr (t.2 r)
    have hlast : (0 : ℝ) < ((t.1.1 (Fin.last k) : NNReal) : ℝ) := hpos (Fin.last k)
    have hsum1 : ∑ r : Fin (k + 1), ((t.1.1 r : NNReal) : ℝ) = 1 := by exact_mod_cast t.1.2
    rw [Fin.sum_univ_castSucc] at hsum1
    have hS : softmaxDenom (fun j : Fin k => Real.log (((t.1.1 j.castSucc : NNReal) : ℝ) /
        ((t.1.1 (Fin.last k) : NNReal) : ℝ))) = 1 / ((t.1.1 (Fin.last k) : NNReal) : ℝ) := by
      unfold softmaxDenom
      have hterm : ∀ j : Fin k, Real.exp (Real.log (((t.1.1 j.castSucc : NNReal) : ℝ) /
          ((t.1.1 (Fin.last k) : NNReal) : ℝ))) =
          ((t.1.1 j.castSucc : NNReal) : ℝ) / ((t.1.1 (Fin.last k) : NNReal) : ℝ) := fun j =>
        Real.exp_log (div_pos (hpos j.castSucc) hlast)
      simp_rw [hterm, ← Finset.sum_div]
      field_simp [hlast.ne']; linarith
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, NNReal.coe_mk]
      rw [hS, one_div_one_div]; rfl
    · simp only [Fin.snoc_castSucc, NNReal.coe_mk]
      rw [hS, Real.exp_log (div_pos (hpos j.castSucc) hlast)]
      field_simp [hlast.ne']
  continuous_toFun := by
    apply Continuous.subtype_mk; apply Continuous.subtype_mk; apply continuous_pi; intro i
    have hS_cont : Continuous (softmaxDenom (k := k)) :=
      continuous_const.add (continuous_finset_sum _ (fun j _ => Real.continuous_exp.comp (continuous_apply j)))
    have hS_ne : ∀ w : Fin k → ℝ, softmaxDenom w ≠ 0 := fun w => (softmaxDenom_pos w).ne'
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using
        (Continuous.subtype_mk (continuous_const.div hS_cont hS_ne)
          (fun w => (div_pos zero_lt_one (softmaxDenom_pos w)).le) :
          Continuous (fun w : Fin k → ℝ =>
            (⟨1 / softmaxDenom w, (div_pos zero_lt_one (softmaxDenom_pos w)).le⟩ : NNReal)))
    · simpa only [Fin.snoc_castSucc] using
        (Continuous.subtype_mk ((Real.continuous_exp.comp (continuous_apply j)).div hS_cont hS_ne)
          (fun w => (div_pos (Real.exp_pos _) (softmaxDenom_pos w)).le) :
          Continuous (fun w : Fin k → ℝ =>
            (⟨Real.exp (w j) / softmaxDenom w, (div_pos (Real.exp_pos _) (softmaxDenom_pos w)).le⟩ : NNReal)))
  continuous_invFun := by
    apply continuous_pi; intro j
    have hcoord : ∀ r : Fin (k + 1), Continuous (fun t : SimplexInt k => ((t.1.1 r : NNReal) : ℝ)) :=
      fun r => NNReal.continuous_coe.comp ((continuous_apply r).comp (continuous_subtype_val.comp continuous_subtype_val))
    have hdiv : Continuous (fun t : SimplexInt k =>
        ((t.1.1 j.castSucc : NNReal) : ℝ) / ((t.1.1 (Fin.last k) : NNReal) : ℝ)) :=
      (hcoord j.castSucc).div (hcoord (Fin.last k)) (fun t => ne_of_gt (NNReal.coe_lt_coe.mpr (t.2 (Fin.last k))))
    exact ContinuousOn.comp_continuous Real.continuousOn_log hdiv
      (fun t => ne_of_gt (div_pos (NNReal.coe_lt_coe.mpr (t.2 j.castSucc)) (NNReal.coe_lt_coe.mpr (t.2 (Fin.last k)))))

private noncomputable def openBallHomeoSimplexInt (k : ℕ) : OpenBall k ≃ₜ SimplexInt k :=
  (diskToRn k).trans (rnToSimplexInt k)

/-! ### Radial deformation retraction of `ClosedBall (p + 1) \ {p₀}` onto `Sphere p` -/

private noncomputable def rayScale {k : ℕ} (p₀ : OpenBall k)
    (z : { z : ClosedBall k // z ≠ p₀.1 }) : ℝ :=
  let v₀ : EuclideanSpace ℝ (Fin k) := p₀.1
  let d : EuclideanSpace ℝ (Fin k) := (z.1 : EuclideanSpace ℝ (Fin k)) - v₀
  let b : ℝ := ⟪v₀, d⟫
  let disc : ℝ := b ^ 2 + ‖d‖ ^ 2 * (1 - ‖v₀‖ ^ 2)
  (-b + Real.sqrt disc) / ‖d‖ ^ 2

private lemma rayScale_ge_one {k : ℕ} (p₀ : OpenBall k) (z : { z : ClosedBall k // z ≠ p₀.1 }) :
    1 ≤ rayScale p₀ z := by
  set v₀ : EuclideanSpace ℝ (Fin k) := p₀.1.1
  set v : EuclideanSpace ℝ (Fin k) := z.1.1
  set d : EuclideanSpace ℝ (Fin k) := v - v₀
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (fun h => z.2 (Subtype.ext h))
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  have hv_le : ‖v‖ ≤ 1 := by
    have h := z.1.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
  have hv_eq : v = v₀ + d := (add_sub_cancel v₀ v).symm
  have hnorm_v : ‖v₀‖ ^ 2 + 2 * ⟪v₀, d⟫ + ‖d‖ ^ 2 ≤ 1 := by
    have h1 : ‖v₀ + d‖ ^ 2 = ‖v₀‖ ^ 2 + 2 * ⟪v₀, d⟫ + ‖d‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm d v₀]; ring
    rw [← hv_eq] at h1
    nlinarith [norm_nonneg v]
  have hdisc_ge : (‖d‖ ^ 2 + ⟪v₀, d⟫) ^ 2 ≤ ⟪v₀, d⟫ ^ 2 + ‖d‖ ^ 2 * (1 - ‖v₀‖ ^ 2) := by
    nlinarith [hd_pos]
  have hsqrt : ‖d‖ ^ 2 + ⟪v₀, d⟫ ≤ Real.sqrt (⟪v₀, d⟫ ^ 2 + ‖d‖ ^ 2 * (1 - ‖v₀‖ ^ 2)) :=
    (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hdisc_ge)
  rw [rayScale, one_le_div hd_pos]; linarith

private lemma rayScale_eq_one_of_norm {k : ℕ} (p₀ : OpenBall k) (z : { z : ClosedBall k // z ≠ p₀.1 })
    (hz : ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ = 1) :
    rayScale p₀ z = 1 := by
  set v₀ : EuclideanSpace ℝ (Fin k) := p₀.1.1
  set v : EuclideanSpace ℝ (Fin k) := z.1.1
  set d : EuclideanSpace ℝ (Fin k) := v - v₀
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (fun h => z.2 (Subtype.ext h))
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  have hv₀_lt : ‖v₀‖ ^ 2 < 1 := by nlinarith [p₀.2, norm_nonneg v₀]
  have hv_eq : v = v₀ + d := (add_sub_cancel v₀ v).symm
  have hnorm_v : ‖v₀‖ ^ 2 + 2 * ⟪v₀, d⟫ + ‖d‖ ^ 2 = 1 := by
    have h1 : ‖v₀ + d‖ ^ 2 = ‖v₀‖ ^ 2 + 2 * ⟪v₀, d⟫ + ‖d‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm d v₀]; ring
    rw [← hv_eq, hz] at h1; linarith
  have hdisc_eq : ⟪v₀, d⟫ ^ 2 + ‖d‖ ^ 2 * (1 - ‖v₀‖ ^ 2) = (‖d‖ ^ 2 + ⟪v₀, d⟫) ^ 2 := by
    nlinarith [hnorm_v]
  have hpos : 0 ≤ ‖d‖ ^ 2 + ⟪v₀, d⟫ := by linarith
  rw [rayScale]
  change (-⟪v₀, d⟫ + Real.sqrt (⟪v₀, d⟫ ^ 2 + ‖d‖ ^ 2 * (1 - ‖v₀‖ ^ 2))) / ‖d‖ ^ 2 = 1
  rw [hdisc_eq, Real.sqrt_sq hpos]
  field_simp [hd_pos.ne']

private lemma rayEnd_norm_eq_one {k : ℕ} (p₀ : OpenBall k) (z : { z : ClosedBall k // z ≠ p₀.1 }) :
    ‖(p₀.1 : EuclideanSpace ℝ (Fin k)) +
      rayScale p₀ z • ((z.1 : EuclideanSpace ℝ (Fin k)) - (p₀.1 : EuclideanSpace ℝ (Fin k)))‖ = 1 := by
  set v₀ : EuclideanSpace ℝ (Fin k) := p₀.1.1
  set d : EuclideanSpace ℝ (Fin k) := (z.1 : EuclideanSpace ℝ (Fin k)) - v₀
  set t : ℝ := rayScale p₀ z
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (fun h => z.2 (Subtype.ext h))
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  have hdisc_nn : 0 ≤ ⟪v₀, d⟫ ^ 2 + ‖d‖ ^ 2 * (1 - ‖v₀‖ ^ 2) := by
    have : 0 ≤ 1 - ‖v₀‖ ^ 2 := by nlinarith [p₀.2, norm_nonneg v₀]
    positivity
  have ht_eq : ‖d‖ ^ 2 * t + ⟪v₀, d⟫ = Real.sqrt (⟪v₀, d⟫ ^ 2 + ‖d‖ ^ 2 * (1 - ‖v₀‖ ^ 2)) := by
    change ‖d‖ ^ 2 * ((-⟪v₀, d⟫ + Real.sqrt (⟪v₀, d⟫ ^ 2 + ‖d‖ ^ 2 * (1 - ‖v₀‖ ^ 2))) / ‖d‖ ^ 2) + ⟪v₀, d⟫ = _
    field_simp [hd_pos.ne']
  have hsq : (‖d‖ ^ 2 * t + ⟪v₀, d⟫) ^ 2 = ⟪v₀, d⟫ ^ 2 + ‖d‖ ^ 2 * (1 - ‖v₀‖ ^ 2) := by
    rw [ht_eq, Real.sq_sqrt hdisc_nn]
  have hnorm_sq : ‖v₀ + t • d‖ ^ 2 = 1 := by
    have h1 : ‖v₀ + t • d‖ ^ 2 = ‖v₀‖ ^ 2 + 2 * t * ⟪v₀, d⟫ + t ^ 2 * ‖d‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm d v₀]; simp; ring
    rw [h1]
    have hmul : ‖d‖ ^ 2 * (‖v₀‖ ^ 2 + 2 * t * ⟪v₀, d⟫ + t ^ 2 * ‖d‖ ^ 2 - 1) = 0 := by
      linarith [hsq]
    have := (mul_eq_zero.mp hmul).resolve_left hd_pos.ne'
    linarith
  nlinarith [norm_nonneg (v₀ + t • d)]

private noncomputable def rayRetractDisk {k : ℕ} (p₀ : OpenBall k) :
    C(unitInterval × { z : ClosedBall k // z ≠ p₀.1 }, ClosedBall k) where
  toFun sz :=
    let v₀ : EuclideanSpace ℝ (Fin k) := p₀.1
    let d : EuclideanSpace ℝ (Fin k) := (sz.2.1 : EuclideanSpace ℝ (Fin k)) - v₀
    let t : ℝ := rayScale p₀ sz.2
    let u : EuclideanSpace ℝ (Fin k) := (1 - (sz.1 : ℝ)) • (sz.2.1 : EuclideanSpace ℝ (Fin k)) +
      (sz.1 : ℝ) • (v₀ + t • d)
    ⟨u, by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hz_le : ‖(sz.2.1 : EuclideanSpace ℝ (Fin k))‖ ≤ 1 := by
        have h := sz.2.1.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
      have hend : ‖v₀ + t • d‖ = 1 := rayEnd_norm_eq_one p₀ sz.2
      calc ‖u‖ ≤ ‖(1 - (sz.1 : ℝ)) • (sz.2.1 : EuclideanSpace ℝ (Fin k))‖ +
            ‖(sz.1 : ℝ) • (v₀ + t • d)‖ := norm_add_le _ _
        _ = (1 - (sz.1 : ℝ)) * ‖(sz.2.1 : EuclideanSpace ℝ (Fin k))‖ + (sz.1 : ℝ) * ‖v₀ + t • d‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [sz.1.2.2]),
              Real.norm_of_nonneg sz.1.2.1]
        _ ≤ (1 - (sz.1 : ℝ)) * 1 + (sz.1 : ℝ) * 1 := by nlinarith [sz.1.2.1, sz.1.2.2, hz_le, hend]
        _ = 1 := by ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hs : Continuous (fun sz : unitInterval × { z : ClosedBall k // z ≠ p₀.1 } => (sz.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hv : Continuous (fun sz : unitInterval × { z : ClosedBall k // z ≠ p₀.1 } =>
        (sz.2.1 : EuclideanSpace ℝ (Fin k))) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have hd : Continuous (fun sz : unitInterval × { z : ClosedBall k // z ≠ p₀.1 } =>
        (sz.2.1 : EuclideanSpace ℝ (Fin k)) - (p₀.1 : EuclideanSpace ℝ (Fin k))) :=
      hv.sub continuous_const
    have hray : Continuous (fun sz : unitInterval × { z : ClosedBall k // z ≠ p₀.1 } =>
        rayScale p₀ sz.2) := by
      unfold rayScale
      have hb : Continuous (fun sz : unitInterval × { z : ClosedBall k // z ≠ p₀.1 } =>
          ⟪(p₀.1 : EuclideanSpace ℝ (Fin k)),
            (sz.2.1 : EuclideanSpace ℝ (Fin k)) - (p₀.1 : EuclideanSpace ℝ (Fin k))⟫) :=
        continuous_const.inner hd
      have hdn : Continuous (fun sz : unitInterval × { z : ClosedBall k // z ≠ p₀.1 } =>
          ‖(sz.2.1 : EuclideanSpace ℝ (Fin k)) - (p₀.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) :=
        (continuous_norm.comp hd).pow 2
      exact (hb.neg.add (Real.continuous_sqrt.comp ((hb.pow 2).add (hdn.mul continuous_const)))).div
        hdn (fun sz => pow_ne_zero 2 (norm_ne_zero_iff.mpr
          (sub_ne_zero.mpr (fun h => sz.2.2 (Subtype.ext h)))))
    exact ((continuous_const.sub hs).smul hv).add
      (hs.smul (continuous_const.add (hray.smul hd)))

/-! ### Cellular approximation for a single attached cell -/

private lemma attachCell_sphere_homotopic_into_base {X : Type} [TopologicalSpace X]
    {p m : ℕ} (hm : 1 ≤ m) (hmp : m ≤ p) (g : C(Sphere p, X))
    (f : C(Sphere m, MappingCone g)) :
    ∃ h : C(Sphere m, X), ContinuousMap.Homotopic f ((mappingConeInr g).comp h) := by
  let U : Set (Sphere m) := f ⁻¹' openCell g
  have hU : IsOpen U := (isOpen_openCell g).preimage f.continuous
  let e := openBallHomeoSimplexInt (p + 1)
  let gMap : C(U, SimplexInt (p + 1)) :=
    { toFun := fun u =>
        have hnot : f u.1 ∉ Set.range (mappingConeInr g) := by
          have hmem : f u.1 ∈ openCell g := u.2
          rw [← compl_bottomCell g] at hmem; exact hmem
        e ⟨openCellSection g ⟨f u.1, hnot⟩,
          mem_openDisk_iff.mp (openCellSection_mem g ⟨f u.1, hnot⟩)⟩
      continuous_toFun := by
        have h1 : Continuous (fun u : U =>
            (⟨f u.1, by have hmem : f u.1 ∈ openCell g := u.2; rw [← compl_bottomCell g] at hmem; exact hmem⟩ :
              { y : MappingCone g // y ∉ Set.range (mappingConeInr g) })) :=
          Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _
        exact e.continuous.comp (Continuous.subtype_mk ((openCellSection g).continuous.comp h1) _) }
  have hproper : ∀ C : Set (SimplexInt (p + 1)), IsCompact C →
      IsClosed { z : Sphere m | ∃ hz : z ∈ U, gMap ⟨z, hz⟩ ∈ C } := by
    intro C hC
    let D : Set (ClosedBall (p + 1)) := Subtype.val '' (e.symm '' C)
    have hD_sub : D ⊆ openDisk p := by
      rintro z ⟨w, _, rfl⟩; exact mem_openDisk_iff.mpr w.2
    have hD_closed : IsClosed D :=
      ((hC.image e.symm.continuous).image continuous_subtype_val).isClosed
    let M : Set (MappingCone g) := Quot.mk (MappingConeRel g) '' (Sum.inl '' D)
    have hM_closed : IsClosed M := by
      rw [← isOpen_compl_iff, isOpen_coinduced, Set.preimage_compl, preimage_mk_inl_image g hD_sub,
        isOpen_compl_iff]
      exact Topology.IsClosedEmbedding.inl.isClosedMap D hD_closed
    have hEq : { z : Sphere m | ∃ hz : z ∈ U, gMap ⟨z, hz⟩ ∈ C } = f ⁻¹' M := by
      ext z; constructor
      · rintro ⟨hz, hgC⟩
        have hnot : f z ∉ Set.range (mappingConeInr g) := by
          have hmem : f z ∈ openCell g := hz; rw [← compl_bottomCell g] at hmem; exact hmem
        refine ⟨Sum.inl (openCellSection g ⟨f z, hnot⟩),
          ⟨openCellSection g ⟨f z, hnot⟩, ?_, rfl⟩,
          mk_inl_openCellSection g ⟨f z, hnot⟩⟩
        refine ⟨⟨openCellSection g ⟨f z, hnot⟩,
          mem_openDisk_iff.mp (openCellSection_mem g ⟨f z, hnot⟩)⟩, ?_, rfl⟩
        exact ⟨gMap ⟨z, hz⟩, hgC, e.left_inv _⟩
      · rintro ⟨w, ⟨d, ⟨w', ⟨c, hcC, rfl⟩, rfl⟩, rfl⟩, hfz⟩
        have hmem : f z ∈ openCell g := (mem_openCell_iff g).mpr ⟨(e.symm c).1, mem_openDisk_iff.mpr (e.symm c).2, hfz⟩
        refine ⟨hmem, ?_⟩
        have hnot : f z ∉ Set.range (mappingConeInr g) := by
          rw [← compl_bottomCell g] at hmem; exact hmem
        have hsec : openCellSection g ⟨f z, hnot⟩ = (e.symm c).1 := by
          have := openCellSection_mk_inl g (mem_openDisk_iff.mpr (e.symm c).2)
          convert this using 2; exact Subtype.ext hfz.symm
        show e ⟨openCellSection g ⟨f z, hnot⟩, _⟩ ∈ C
        have hsub : (⟨openCellSection g ⟨f z, hnot⟩,
            mem_openDisk_iff.mp (openCellSection_mem g ⟨f z, hnot⟩)⟩ : OpenBall (p + 1)) = e.symm c :=
          Subtype.ext hsec
        rw [hsub, e.apply_symm_apply]; exact hcC
    rw [hEq]; exact hM_closed.preimage f.continuous
  obtain ⟨p_simp, K, hK_closed, hK_sub_U, G, hG0, hG_off, hG_avoid⟩ :=
    sphereSimplexAvoid m (p + 1) hm (by omega) U hU gMap hproper
  let p₀ : OpenBall (p + 1) := e.symm p_simp
  let q₀ : MappingCone g := Quot.mk (MappingConeRel g) (Sum.inl p₀.1)
  -- Glue G with f on Sphere m using open cover {U, Kᶜ}
  let H₁Fun : unitInterval × Sphere m → MappingCone g := fun sx =>
    if hx : sx.2 ∈ U then Quot.mk (MappingConeRel g) (Sum.inl (e.symm (G (sx.1, ⟨sx.2, hx⟩))).1)
    else f sx.2
  have hH₁_cont : Continuous H₁Fun := by
    rw [continuous_iff_continuousAt]; rintro ⟨s, x⟩
    by_cases hxU : x ∈ U
    · have hcontU : Continuous (fun su : unitInterval × U =>
          Quot.mk (MappingConeRel g) (Sum.inl (e.symm (G su)).1)) :=
        (continuous_quot_mk.comp continuous_inl).comp
          (continuous_subtype_val.comp (e.symm.continuous.comp G.continuous))
      have hopen : IsOpen (Set.univ ×ˢ U : Set (unitInterval × Sphere m)) := isOpen_univ.prod hU
      have hmem : (s, x) ∈ (Set.univ ×ˢ U : Set (unitInterval × Sphere m)) := ⟨Set.mem_univ _, hxU⟩
      have hres : Continuous (Set.restrict (Set.univ ×ˢ U) H₁Fun) := by
        let φ : ↥(Set.univ ×ˢ U) → unitInterval × U := fun p => (p.1.1, ⟨p.1.2, p.2.2⟩)
        have hφ : Continuous φ :=
          (continuous_fst.comp continuous_subtype_val).prod_mk
            (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
        have heq : Set.restrict (Set.univ ×ˢ U) H₁Fun =
            (fun su : unitInterval × U => Quot.mk (MappingConeRel g) (Sum.inl (e.symm (G su)).1)) ∘ φ := by
          ext ⟨⟨s', x'⟩, ⟨_, hx'⟩⟩; simp [H₁Fun, φ, hx']
        rw [heq]; exact hcontU.comp hφ
      exact (continuousOn_iff_continuous_restrict.mpr hres).continuousAt (hopen.mem_nhds hmem)
    · have hxK : x ∈ Kᶜ := fun hk => hxU (hK_sub_U hk)
      have hopen : IsOpen (Set.univ ×ˢ Kᶜ : Set (unitInterval × Sphere m)) :=
        isOpen_univ.prod hK_closed.isOpen_compl
      have hmem : (s, x) ∈ (Set.univ ×ˢ Kᶜ : Set (unitInterval × Sphere m)) := ⟨Set.mem_univ _, hxK⟩
      have hcongr : H₁Fun =ᶠ[nhds (s, x)] (fun sx : unitInterval × Sphere m => f sx.2) := by
        filter_upwards [hopen.mem_nhds hmem] with ⟨s', x'⟩ ⟨_, hx'K⟩
        simp only [H₁Fun]
        split_ifs with hx'U
        · rw [hG_off s' ⟨x', hx'U⟩ hx'K]
          have hnot : f x' ∉ Set.range (mappingConeInr g) := by
            have hm' : f x' ∈ openCell g := hx'U; rw [← compl_bottomCell g] at hm'; exact hm'
          change Quot.mk (MappingConeRel g) (Sum.inl (e.symm (e ⟨openCellSection g ⟨f x', hnot⟩, _⟩)).1) = f x'
          rw [e.symm_apply_apply]; exact mk_inl_openCellSection g ⟨f x', hnot⟩
        · rfl
      exact ((f.continuous.comp continuous_snd).continuousAt).congr hcongr.symm
  let f₁ : C(Sphere m, MappingCone g) := ⟨fun x => H₁Fun (1, x), hH₁_cont.comp (continuous_const.prod_mk continuous_id)⟩
  have hhtpy1 : ContinuousMap.Homotopic f f₁ := ⟨{
    toFun := H₁Fun
    continuous_toFun := hH₁_cont
    map_zero_left := fun x => by
      simp only [H₁Fun]
      split_ifs with hxU
      · rw [hG0 ⟨x, hxU⟩]
        have hnot : f x ∉ Set.range (mappingConeInr g) := by
          have hm' : f x ∈ openCell g := hxU; rw [← compl_bottomCell g] at hm'; exact hm'
        change Quot.mk (MappingConeRel g) (Sum.inl (e.symm (e ⟨openCellSection g ⟨f x, hnot⟩, _⟩)).1) = f x
        rw [e.symm_apply_apply]; exact mk_inl_openCellSection g ⟨f x, hnot⟩
      · rfl
    map_one_left := fun _ => rfl }⟩
  have hf₁_avoid : ∀ x : Sphere m, f₁ x ≠ q₀ := by
    intro x hEq
    change H₁Fun (1, x) = q₀ at hEq
    simp only [H₁Fun] at hEq
    split_ifs at hEq with hxU
    · have h1 := eq_inl_of_mk_eq g (mem_openDisk_iff.mpr p₀.2) hEq.symm
      have h2 : (e.symm (G (1, ⟨x, hxU⟩))).1 = p₀.1 := Sum.inl.inj h1
      have h3 : e.symm (G (1, ⟨x, hxU⟩)) = e.symm p_simp := Subtype.ext h2
      exact hG_avoid ⟨x, hxU⟩ (e.symm.injective h3)
    · have hmem : f x ∈ openCell g := (mem_openCell_iff g).mpr ⟨p₀.1, mem_openDisk_iff.mpr p₀.2, hEq.symm⟩
      exact hxU hmem
  -- Radial deformation retraction of MappingCone g \ {q₀} onto range (mappingConeInr g)
  let Punc : Type := { y : MappingCone g // y ≠ q₀ }
  let Wq : Type := { w : ClosedBall (p + 1) ⊕ X // Quot.mk (MappingConeRel g) w ≠ q₀ }
  have hq₀_open : IsOpen ({q₀}ᶜ : Set (MappingCone g)) := by
    rw [isOpen_coinduced, Set.preimage_compl]
    have hpre : Quot.mk (MappingConeRel g) ⁻¹' {q₀} = Sum.inl '' {p₀.1} := by
      have := preimage_mk_inl_image g (W := {p₀.1}) (by rintro z rfl; exact mem_openDisk_iff.mpr p₀.2)
      simpa [q₀] using this
    rw [hpre, isOpen_compl_iff]
    exact Topology.IsClosedEmbedding.inl.isClosedMap {p₀.1} isClosed_singleton
  have hq_sub : Topology.IsQuotientMap (fun w : Wq => (⟨Quot.mk (MappingConeRel g) w.1, w.2⟩ : Punc)) := by
    rw [Topology.isQuotientMap_iff]
    refine ⟨?_, fun s => ⟨fun hs => hs.preimage (Continuous.subtype_mk (continuous_quot_mk.comp continuous_subtype_val) _), fun hs => ?_⟩⟩
    · rintro ⟨y, hy⟩; obtain ⟨w, rfl⟩ := Quot.exists_rep y; exact ⟨⟨w, hy⟩, rfl⟩
    · rw [isOpen_induced_iff] at hs ⊢
      obtain ⟨U_w, hU_w, hEq_w⟩ := hs
      let V : Set (MappingCone g) := Subtype.val '' s
      refine ⟨V, ?_, by ext ⟨y, hy⟩; simp [V]⟩
      rw [isOpen_coinduced]
      have hpreV : Quot.mk (MappingConeRel g) ⁻¹' V = U_w ∩ Quot.mk (MappingConeRel g) ⁻¹' ({q₀}ᶜ) := by
        ext w; constructor
        · intro hw
          rcases hw with ⟨⟨y, hy⟩, hys, hwy⟩
          have hwne : Quot.mk (MappingConeRel g) w ≠ q₀ := by rw [← hwy]; exact hy
          have hmem : (⟨w, hwne⟩ : Wq) ∈ (fun w : Wq => (⟨Quot.mk (MappingConeRel g) w.1, w.2⟩ : Punc)) ⁻¹' s := by
            show (⟨Quot.mk (MappingConeRel g) w, hwne⟩ : Punc) ∈ s
            convert hys using 1; exact Subtype.ext hwy.symm
          rw [← hEq_w] at hmem
          exact ⟨hmem, hwne⟩
        · rintro ⟨hwU, hwne⟩
          have hmem : (⟨w, hwne⟩ : Wq) ∈ Subtype.val ⁻¹' U_w := hwU
          rw [hEq_w] at hmem
          exact ⟨⟨Quot.mk (MappingConeRel g) w, hwne⟩, hmem, rfl⟩
      rw [hpreV]
      exact hU_w.inter (hq₀_open.preimage continuous_quot_mk)
  let rawRetract : unitInterval × Wq → MappingCone g := fun sw =>
    match h : sw.2.1 with
    | Sum.inl z =>
      have hzne : z ≠ p₀.1 := fun heq => sw.2.2 (by rw [h, heq])
      Quot.mk (MappingConeRel g) (Sum.inl (rayRetractDisk p₀ (sw.1, ⟨z, hzne⟩)))
    | Sum.inr x => mappingConeInr g x
  have hraw_respect : ∀ (s : unitInterval) (w₁ w₂ : Wq),
      Quot.mk (MappingConeRel g) w₁.1 = Quot.mk (MappingConeRel g) w₂.1 →
      rawRetract (s, w₁) = rawRetract (s, w₂) := by
    intro s ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hEq
    cases w₁ with
    | inr x₁ =>
      cases w₂ with
      | inr x₂ => exact hEq
      | inl z₂ =>
        have hz₂_norm : ‖(z₂ : EuclideanSpace ℝ (Fin (p + 1)))‖ = 1 := by
          by_contra hlt
          have hle : ‖(z₂ : EuclideanSpace ℝ (Fin (p + 1)))‖ ≤ 1 := by
            have h := z₂.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
          have hopen : z₂ ∈ openDisk p := mem_openDisk_iff.mpr (lt_of_le_of_ne hle hlt)
          exact mk_inl_ne_mk_inr g hopen x₁ hEq.symm
        have hzne : z₂ ≠ p₀.1 := fun heq => hw₂ (by rw [heq])
        have hray1 : rayRetractDisk p₀ (s, ⟨z₂, hzne⟩) = z₂ := by
          apply Subtype.ext
          change (1 - (s : ℝ)) • (z₂ : EuclideanSpace ℝ (Fin (p + 1))) +
            (s : ℝ) • ((p₀.1 : EuclideanSpace ℝ (Fin (p + 1))) +
              rayScale p₀ ⟨z₂, hzne⟩ • ((z₂ : EuclideanSpace ℝ (Fin (p + 1))) - (p₀.1 : EuclideanSpace ℝ (Fin (p + 1))))) = z₂
          rw [rayScale_eq_one_of_norm p₀ ⟨z₂, hzne⟩ hz₂_norm, one_smul, add_sub_cancel, ← add_smul]
          simp
        simp only [rawRetract, hray1]; exact hEq
    | inl z₁ =>
      cases w₂ with
      | inr x₂ =>
        have hz₁_norm : ‖(z₁ : EuclideanSpace ℝ (Fin (p + 1)))‖ = 1 := by
          by_contra hlt
          have hle : ‖(z₁ : EuclideanSpace ℝ (Fin (p + 1)))‖ ≤ 1 := by
            have h := z₁.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
          have hopen : z₁ ∈ openDisk p := mem_openDisk_iff.mpr (lt_of_le_of_ne hle hlt)
          exact mk_inl_ne_mk_inr g hopen x₂ hEq
        have hzne : z₁ ≠ p₀.1 := fun heq => hw₁ (by rw [heq])
        have hray1 : rayRetractDisk p₀ (s, ⟨z₁, hzne⟩) = z₁ := by
          apply Subtype.ext
          change (1 - (s : ℝ)) • (z₁ : EuclideanSpace ℝ (Fin (p + 1))) +
            (s : ℝ) • ((p₀.1 : EuclideanSpace ℝ (Fin (p + 1))) +
              rayScale p₀ ⟨z₁, hzne⟩ • ((z₁ : EuclideanSpace ℝ (Fin (p + 1))) - (p₀.1 : EuclideanSpace ℝ (Fin (p + 1))))) = z₁
          rw [rayScale_eq_one_of_norm p₀ ⟨z₁, hzne⟩ hz₁_norm, one_smul, add_sub_cancel, ← add_smul]
          simp
        simp only [rawRetract, hray1]; exact hEq
      | inl z₂ =>
        by_cases h1 : z₁ ∈ openDisk p
        · have hz12 : z₁ = z₂ := Sum.inl.inj (eq_inl_of_mk_eq g h1 hEq).symm
          subst hz12; rfl
        · have hz₁_norm : ‖(z₁ : EuclideanSpace ℝ (Fin (p + 1)))‖ = 1 := by
            have hle : ‖(z₁ : EuclideanSpace ℝ (Fin (p + 1)))‖ ≤ 1 := by
              have h := z₁.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
            have hge : ¬ ‖(z₁ : EuclideanSpace ℝ (Fin (p + 1)))‖ < 1 := fun hc => h1 (mem_openDisk_iff.mpr hc)
            linarith
          have hz₂_norm : ‖(z₂ : EuclideanSpace ℝ (Fin (p + 1)))‖ = 1 := by
            by_contra hlt
            have hle : ‖(z₂ : EuclideanSpace ℝ (Fin (p + 1)))‖ ≤ 1 := by
              have h := z₂.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
            have h2 : z₂ ∈ openDisk p := mem_openDisk_iff.mpr (lt_of_le_of_ne hle hlt)
            have hz12 : z₁ = z₂ := Sum.inl.inj (eq_inl_of_mk_eq g h2 hEq.symm)
            rw [hz12] at h1; exact h1 h2
          have hzne₁ : z₁ ≠ p₀.1 := fun heq => hw₁ (by rw [heq])
          have hzne₂ : z₂ ≠ p₀.1 := fun heq => hw₂ (by rw [heq])
          have hr1 : rayRetractDisk p₀ (s, ⟨z₁, hzne₁⟩) = z₁ := by
            apply Subtype.ext
            change (1 - (s : ℝ)) • (z₁ : EuclideanSpace ℝ (Fin (p + 1))) +
              (s : ℝ) • ((p₀.1 : EuclideanSpace ℝ (Fin (p + 1))) +
                rayScale p₀ ⟨z₁, hzne₁⟩ • ((z₁ : EuclideanSpace ℝ (Fin (p + 1))) - (p₀.1 : EuclideanSpace ℝ (Fin (p + 1))))) = z₁
            rw [rayScale_eq_one_of_norm p₀ ⟨z₁, hzne₁⟩ hz₁_norm, one_smul, add_sub_cancel, ← add_smul]; simp
          have hr2 : rayRetractDisk p₀ (s, ⟨z₂, hzne₂⟩) = z₂ := by
            apply Subtype.ext
            change (1 - (s : ℝ)) • (z₂ : EuclideanSpace ℝ (Fin (p + 1))) +
              (s : ℝ) • ((p₀.1 : EuclideanSpace ℝ (Fin (p + 1))) +
                rayScale p₀ ⟨z₂, hzne₂⟩ • ((z₂ : EuclideanSpace ℝ (Fin (p + 1))) - (p₀.1 : EuclideanSpace ℝ (Fin (p + 1))))) = z₂
            rw [rayScale_eq_one_of_norm p₀ ⟨z₂, hzne₂⟩ hz₂_norm, one_smul, add_sub_cancel, ← add_smul]; simp
          simp only [rawRetract, hr1, hr2]; exact hEq
  have hraw_cont : Continuous rawRetract := by
    let eSum : Wq ≃ₜ { z : ClosedBall (p + 1) // z ≠ p₀.1 } ⊕ X :=
      { toFun := fun w => match h : w.1 with
          | Sum.inl z => Sum.inl ⟨z, fun heq => w.2 (by rw [h, heq])⟩
          | Sum.inr x => Sum.inr x
        invFun := fun
          | Sum.inl z => ⟨Sum.inl z.1, fun hEq => z.2 (Sum.inl.inj (eq_inl_of_mk_eq g (mem_openDisk_iff.mpr p₀.2) hEq.symm))⟩
          | Sum.inr x => ⟨Sum.inr x, fun hEq => mk_inl_ne_mk_inr g (mem_openDisk_iff.mpr p₀.2) x hEq.symm⟩
        left_inv := fun ⟨w, hw⟩ => by cases w <;> rfl
        right_inv := fun s => by cases s <;> rfl
        continuous_toFun := by
          rw [continuous_iff_isClosed]; intro C hC
          have hC_inl : IsClosed (Sum.inl ⁻¹' C) := hC.preimage continuous_inl
          have hC_inr : IsClosed (Sum.inr ⁻¹' C) := hC.preimage continuous_inr
          rw [isClosed_induced_iff] at hC_inl
          obtain ⟨D, hD, hDEq⟩ := hC_inl
          rw [isClosed_induced_iff]
          refine ⟨(Sum.inl '' D) ∪ (Sum.inr '' (Sum.inr ⁻¹' C)),
            (Topology.IsClosedEmbedding.inl.isClosedMap D hD).union
              (Topology.IsClosedEmbedding.inr.isClosedMap _ hC_inr), ?_⟩
          ext ⟨w, hw⟩; cases w with
          | inl z =>
            simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Sum.inl.injEq,
              reduceCtorEq, and_false, exists_false, or_false, exists_eq_right]
            have : (⟨z, fun heq => hw (by rw [heq])⟩ : { z : ClosedBall (p + 1) // z ≠ p₀.1 }) ∈ Subtype.val ⁻¹' D ↔ z ∈ D := Iff.rfl
            rw [hDEq] at this; exact this.symm
          | inr x => simp
        continuous_invFun := continuous_sum_dom.mpr
          ⟨Continuous.subtype_mk (continuous_inl.comp continuous_subtype_val) _,
           Continuous.subtype_mk continuous_inr _⟩ }
    let rawSum : unitInterval × ({ z : ClosedBall (p + 1) // z ≠ p₀.1 } ⊕ X) → MappingCone g := fun sp =>
      match sp.2 with
      | Sum.inl z => Quot.mk (MappingConeRel g) (Sum.inl (rayRetractDisk p₀ (sp.1, z)))
      | Sum.inr x => mappingConeInr g x
    have hrawSum_cont : Continuous rawSum := by
      let f1 : unitInterval × { z : ClosedBall (p + 1) // z ≠ p₀.1 } → MappingCone g :=
        fun sz => Quot.mk (MappingConeRel g) (Sum.inl (rayRetractDisk p₀ sz))
      let f2 : unitInterval × X → MappingCone g := fun sx => mappingConeInr g sx.2
      have hf1 : Continuous f1 := (continuous_quot_mk.comp continuous_inl).comp (rayRetractDisk p₀).continuous
      have hf2 : Continuous f2 := (mappingConeInr g).continuous.comp continuous_snd
      refine continuous_def.mpr (fun O hO => ?_)
      have heqO : rawSum ⁻¹' O =
          Prod.map id Sum.inl '' (f1 ⁻¹' O) ∪ Prod.map id Sum.inr '' (f2 ⁻¹' O) := by
        ext ⟨s, w⟩
        cases w with
        | inl z =>
          constructor
          · intro h; exact Or.inl ⟨(s, z), h, rfl⟩
          · rintro (⟨⟨s', z'⟩, h, heq⟩ | ⟨⟨s', x'⟩, -, heq⟩)
            · injection heq with hs hz; subst hs; injection hz with hz'; subst hz'; exact h
            · injection heq with _ hz; cases hz
        | inr x =>
          constructor
          · intro h; exact Or.inr ⟨(s, x), h, rfl⟩
          · rintro (⟨⟨s', z'⟩, -, heq⟩ | ⟨⟨s', x'⟩, h, heq⟩)
            · injection heq with _ hz; cases hz
            · injection heq with hs hx; subst hs; injection hx with hx'; subst hx'; exact h
      rw [heqO]
      exact (IsOpenMap.id.prodMap isOpenMap_inl _ (hf1.isOpen_preimage _ hO)).union
        (IsOpenMap.id.prodMap isOpenMap_inr _ (hf2.isOpen_preimage _ hO))
    have heq : rawRetract = rawSum ∘ Prod.map id eSum := by
      ext ⟨s, ⟨w, hw⟩⟩; cases w <;> rfl
    rw [heq]; exact hrawSum_cont.comp (continuous_id.prodMap eSum.continuous)
  let R : unitInterval × Punc → MappingCone g := fun sy =>
    rawRetract (sy.1, ⟨(Quot.exists_rep sy.2.1).choose, by rw [(Quot.exists_rep sy.2.1).choose_spec]; exact sy.2.2⟩)
  have hR_spec : ∀ (s : unitInterval) (w : Wq),
      R (s, ⟨Quot.mk (MappingConeRel g) w.1, w.2⟩) = rawRetract (s, w) := fun s w =>
    hraw_respect s _ w (Quot.exists_rep (Quot.mk (MappingConeRel g) w.1)).choose_spec
  have hR_cont : Continuous R := by
    have hq_prod := isQuotientMap_id_prod_unitInterval hq_sub
    rw [hq_prod.continuous_iff]
    have heq : R ∘ Prod.map id (fun w : Wq => (⟨Quot.mk (MappingConeRel g) w.1, w.2⟩ : Punc)) = rawRetract := by
      ext ⟨s, w⟩; exact hR_spec s w
    rw [heq]; exact hraw_cont
  let H₂Fun : unitInterval × Sphere m → MappingCone g := fun sx => R (sx.1, ⟨f₁ sx.2, hf₁_avoid sx.2⟩)
  have hH₂_cont : Continuous H₂Fun :=
    hR_cont.comp (continuous_fst.prod_mk (Continuous.subtype_mk (f₁.continuous.comp continuous_snd) _))
  let f₂ : C(Sphere m, MappingCone g) := ⟨fun x => H₂Fun (1, x), hH₂_cont.comp (continuous_const.prod_mk continuous_id)⟩
  have hhtpy2 : ContinuousMap.Homotopic f₁ f₂ := ⟨{
    toFun := H₂Fun
    continuous_toFun := hH₂_cont
    map_zero_left := fun x => by
      obtain ⟨w, hw⟩ := Quot.exists_rep (f₁ x)
      have hwne : Quot.mk (MappingConeRel g) w ≠ q₀ := by rw [hw]; exact hf₁_avoid x
      have h1 := hR_spec 0 ⟨w, hwne⟩
      have h2 : H₂Fun (0, x) = rawRetract (0, ⟨w, hwne⟩) := by
        simpa [H₂Fun, hw] using h1
      change H₂Fun (0, x) = f₁ x
      rw [h2]
      cases w with
      | inr y => exact hw
      | inl z =>
        simp only [rawRetract]
        have h0 : rayRetractDisk p₀ (0, ⟨z, fun heq => hwne (by rw [heq])⟩) = z := by
          apply Subtype.ext; simp [rayRetractDisk]
        rw [h0]; exact hw
    map_one_left := fun _ => rfl }⟩
  have hf₂_range : ∀ x : Sphere m, f₂ x ∈ Set.range (mappingConeInr g) := by
    intro x
    obtain ⟨w, hw⟩ := Quot.exists_rep (f₁ x)
    have hwne : Quot.mk (MappingConeRel g) w ≠ q₀ := by rw [hw]; exact hf₁_avoid x
    have h1 := hR_spec 1 ⟨w, hwne⟩
    have h2 : f₂ x = rawRetract (1, ⟨w, hwne⟩) := by simpa [f₂, H₂Fun, hw] using h1
    rw [h2]
    cases w with
    | inr y => exact ⟨y, rfl⟩
    | inl z =>
      simp only [rawRetract]
      set z' := rayRetractDisk p₀ (1, ⟨z, fun heq => hwne (by rw [heq])⟩)
      have hz'_norm : ‖(z' : EuclideanSpace ℝ (Fin (p + 1)))‖ = 1 := by
        change ‖(1 - (1 : ℝ)) • _ + (1 : ℝ) • _‖ = 1
        simpa using rayEnd_norm_eq_one p₀ ⟨z, fun heq => hwne (by rw [heq])⟩
      have hz'_mem : (z' : EuclideanSpace ℝ (Fin (p + 1))) ∈ Metric.sphere 0 1 := by
        rw [Metric.mem_sphere, dist_zero_right, hz'_norm]
      have hglue := Quot.sound (MappingConeRel.glue (f := g) ⟨(z' : EuclideanSpace ℝ (Fin (p + 1))), hz'_mem⟩)
      exact ⟨g ⟨(z' : EuclideanSpace ℝ (Fin (p + 1))), hz'_mem⟩, hglue.symm⟩
  let hFun : Sphere m → X := fun x => (hf₂_range x).choose
  have hh_eq : ∀ x, mappingConeInr g (hFun x) = f₂ x := fun x => (hf₂_range x).choose_spec
  have hh_cont : Continuous hFun := by
    rw [continuous_iff_isClosed]; intro C hC
    have hpre : hFun ⁻¹' C = f₂ ⁻¹' (mappingConeInr g '' C) := by
      ext x; simp only [Set.mem_preimage, Set.mem_image, ← hh_eq x]
      exact ⟨fun hx => ⟨hFun x, hx, rfl⟩, fun ⟨y, hy, heq⟩ => by rw [← mappingConeInr_injective g heq]; exact hy⟩
    rw [hpre]; exact (mappingConeInr_isClosedMap g C hC).preimage f₂.continuous
  refine ⟨⟨hFun, hh_cont⟩, hhtpy1.trans ?_⟩
  have hf₂_eq : f₂ = (mappingConeInr g).comp ⟨hFun, hh_cont⟩ :=
    ContinuousMap.ext fun x => (hh_eq x).symm
  rw [← hf₂_eq]; exact hhtpy2

/-- Every finite reduced CW complex with cells in dimensions `≥ n + 1` is `n`-connected. -/
theorem isNConnected_finReducedCW {n : ℕ} {W : PointedSpace} (hW : IsFinReducedCW n W) :
    IsNConnected n W.space := by
  induction hW with
  | @pt X hU =>
    refine ⟨⟨⟨X.base⟩, fun x y => ?_⟩, fun m _ _ f g => ?_⟩
    · rw [Subsingleton.elim x y]
    · have : f = g := ContinuousMap.ext fun _ => Subsingleton.elim _ _
      rw [this]
  | @attach X hX p hp g ih =>
    haveI : PathConnectedSpace X.space := ih.1
    have hpc : PathConnectedSpace (MappingCone g) := by
      refine ⟨⟨mappingConeInr g X.base⟩, fun a b => ?_⟩
      suffices ∀ y : MappingCone g, Joined y (mappingConeInr g X.base) from
        (this a).trans (this b).symm
      intro y; obtain ⟨w, rfl⟩ := Quot.exists_rep y
      cases w with
      | inr x =>
        exact (PathConnectedSpace.joined x X.base).map (fun γ => γ.map (mappingConeInr g).continuous)
      | inl z =>
        let np : Sphere p := ⟨(EuclideanSpace.equiv (Fin (p + 1)) ℝ).symm (fun i => if i = 0 then 1 else 0), by
          rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
          have : ∑ i : Fin (p + 1), ‖(if i = (0 : Fin (p + 1)) then (1 : ℝ) else 0)‖ ^ 2 = 1 := by
            rw [Finset.sum_eq_single (0 : Fin (p + 1))]
            · simp
            · intro i _ hi; simp [hi]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp [this]⟩
        let z₁ : ClosedBall (p + 1) := sphereToClosedBall p np
        have hjoin_disk : Joined z z₁ := by
          refine ⟨{
            toFun := fun t => ⟨(1 - (t : ℝ)) • (z : EuclideanSpace ℝ (Fin (p + 1))) +
              (t : ℝ) • (z₁ : EuclideanSpace ℝ (Fin (p + 1))), by
              rw [Metric.mem_closedBall, dist_zero_right]
              have hz : ‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖ ≤ 1 := by
                have h := z.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
              have hz1 : ‖(z₁ : EuclideanSpace ℝ (Fin (p + 1)))‖ ≤ 1 := by
                have h := z₁.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
              calc ‖(1 - (t : ℝ)) • (z : EuclideanSpace ℝ (Fin (p + 1))) +
                    (t : ℝ) • (z₁ : EuclideanSpace ℝ (Fin (p + 1)))‖
                  ≤ (1 - (t : ℝ)) * ‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖ +
                    (t : ℝ) * ‖(z₁ : EuclideanSpace ℝ (Fin (p + 1)))‖ := by
                    refine (norm_add_le _ _).trans_eq ?_
                    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [t.2.2]),
                      Real.norm_of_nonneg t.2.1]
                _ ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 := by nlinarith [t.2.1, t.2.2]
                _ = 1 := by ring⟩
            continuous_toFun := by
              apply Continuous.subtype_mk
              exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
                (continuous_subtype_val.smul continuous_const)
            source' := by apply Subtype.ext; simp
            target' := by apply Subtype.ext; simp }⟩
        have h1 : Joined (Quot.mk (MappingConeRel g) (Sum.inl z))
            (Quot.mk (MappingConeRel g) (Sum.inl z₁)) :=
          hjoin_disk.map (fun γ => γ.map (continuous_quot_mk.comp continuous_inl))
        have hglue : Quot.mk (MappingConeRel g) (Sum.inl z₁) = mappingConeInr g (g np) :=
          Quot.sound (MappingConeRel.glue np)
        rw [hglue] at h1
        exact h1.trans ((PathConnectedSpace.joined (g np) X.base).map (fun γ => γ.map (mappingConeInr g).continuous))
    refine ⟨hpc, fun m hm1 hmn f₁ f₂ => ?_⟩
    obtain ⟨h₁, hh₁⟩ := attachCell_sphere_homotopic_into_base hm1 (hmn.trans hp) g f₁
    obtain ⟨h₂, hh₂⟩ := attachCell_sphere_homotopic_into_base hm1 (hmn.trans hp) g f₂
    have hh12 : ContinuousMap.Homotopic h₁ h₂ := ih.2 m hm1 hmn h₁ h₂
    exact hh₁.trans ((hh12.hcomp (ContinuousMap.Homotopic.refl (mappingConeInr g))).trans hh₂.symm)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.CWConn
