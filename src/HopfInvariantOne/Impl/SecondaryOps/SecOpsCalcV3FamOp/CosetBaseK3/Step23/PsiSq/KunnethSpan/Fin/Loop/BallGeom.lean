import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.SuspDiff
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.PathFiberConn
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.Basic
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV3Nat.Basic
import HopfInvariantOne.Impl.Cohomology.Main

/-!
# Ball and Sphere Geometry Helpers for Coordinatewise Adjoint Lifting

Public versions of the elementary closed-ball/sphere extension, half-disk modification,
and path-fiber nullhomotopy lemmas used to lift `(D₁, g)` coordinatewise across products.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop

open scoped Classical
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Impl.Cohomology.HomotopyInvariance
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber
open HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq
open HopfInvariantOne.Impl.SecondaryOps.SuspensionV3Nat

noncomputable section

lemma cohomologyMap_const_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (c : Y) (q : ℕ) (hq : 1 ≤ q) (x : SingCohomology Y q) :
    cohomologyMap (ContinuousMap.const X c) q x = 0 := by
  have hfac : ContinuousMap.const X c =
      (ContinuousMap.const Unit c).comp (ContinuousMap.const X ()) := by ext _; rfl
  rw [hfac, cohomologyMap_comp, LinearMap.comp_apply]
  haveI : Subsingleton (SingCohomology Unit q) :=
    subsingleton_cohomology_of_contractible bundle Unit q hq
  rw [Subsingleton.elim (cohomologyMap (ContinuousMap.const Unit c) q x) 0, map_zero]

lemma cohomologyMap_eq_zero_of_nullhomotopic {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} {q : ℕ} (hq : 1 ≤ q) (x : SingCohomology Y q)
    (hnull : ∃ c : Y, ContinuousMap.Homotopic f (ContinuousMap.const X c)) :
    cohomologyMap f q x = 0 := by
  obtain ⟨c, ⟨H⟩⟩ := hnull
  rw [bundle.homotopy_invariance H q]
  exact cohomologyMap_const_eq_zero c q hq x

lemma cohomologyMap_homeo_injective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (q : ℕ) :
    Function.Injective (cohomologyMap (⟨e, e.continuous⟩ : C(X, Y)) q) := by
  intro a b hab
  have h1 := congrArg (cohomologyMap (⟨e.symm, e.symm.continuous⟩ : C(Y, X)) q) hab
  simp only [← LinearMap.comp_apply, ← cohomologyMap_comp] at h1
  have hcomp : (⟨e, e.continuous⟩ : C(X, Y)).comp ⟨e.symm, e.symm.continuous⟩ =
      ContinuousMap.id Y := ContinuousMap.ext fun y => e.apply_symm_apply y
  simpa [hcomp, cohomologyMap_id] using h1

lemma eq_zero_or_eq_zero_of_finrank_zmod2_eq_one {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (hdim : Module.finrank (ZMod 2) V = 1) {a b : V} (hab : a ≠ b) :
    a = 0 ∨ b = 0 := by
  obtain ⟨B⟩ := (finrank_eq_one_iff (Fin 1)).mp hdim
  have ha : a = B.repr a 0 • B 0 := by
    have h := (B.sum_repr a).symm; simp only [Fin.sum_univ_one] at h; exact h
  have hb : b = B.repr b 0 • B 0 := by
    have h := (B.sum_repr b).symm; simp only [Fin.sum_univ_one] at h; exact h
  rcases eq_or_ne (B.repr a 0) 0 with h0 | h1
  · exact Or.inl (by rw [ha, h0, zero_smul])
  · rcases eq_or_ne (B.repr b 0) 0 with h0' | h1'
    · exact Or.inr (by rw [hb, h0', zero_smul])
    · exfalso; apply hab
      have h1a : B.repr a 0 = 1 := by revert h1; generalize B.repr a 0 = c; fin_cases c <;> simp
      have h1b : B.repr b 0 = 1 := by revert h1'; generalize B.repr b 0 = c; fin_cases c <;> simp
      rw [ha, hb, h1a, h1b]

lemma sphere_extend_ball_of_nullhomotopic {k : ℕ} {X : Type} [TopologicalSpace X]
    (g : C(Sphere k, X))
    (hnull : ∃ c : X, ContinuousMap.Homotopic g (ContinuousMap.const (Sphere k) c)) :
    ∃ β : C(ClosedBall (k + 1), X),
      ∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
        β w = g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩ := by
  obtain ⟨c, ⟨H⟩⟩ := hnull
  let radialSphere : ClosedBall (k + 1) → Sphere k := fun w =>
    if hw : ‖w.1‖ = 0 then northPole k
    else ⟨(1 / ‖w.1‖) • w.1, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr (lt_of_le_of_ne (norm_nonneg w.1) (Ne.symm hw))),
        one_div_mul_cancel hw]⟩
  let F : ClosedBall (k + 1) → X := fun w =>
    if ‖w.1‖ ≤ (1 : ℝ) / 2 then c
    else H (clamp01 (2 - 2 * ‖w.1‖), radialSphere w)
  have hF_cont : Continuous F := by
    refine continuous_piecewise_le (continuous_norm.comp continuous_subtype_val) continuous_const
      continuous_const.continuousOn ?_ ?_
    · have hrad : ContinuousOn radialSphere {w : ClosedBall (k + 1) | (1 : ℝ) / 2 ≤ ‖w.1‖} := by
        rw [continuousOn_iff_continuous_restrict]
        refine Continuous.subtype_mk ?_ _
        change Continuous (fun p : {w : ClosedBall (k + 1) // (1 : ℝ) / 2 ≤ ‖w.1‖} => (radialSphere p.1).1)
        have heq : (fun p : {w : ClosedBall (k + 1) // (1 : ℝ) / 2 ≤ ‖w.1‖} => (radialSphere p.1).1) =
            (fun p => (1 / ‖p.1.1‖) • p.1.1) := by
          ext p; dsimp only [radialSphere]
          rw [dif_neg (by have := p.2; change (1 : ℝ) / 2 ≤ ‖p.1.1‖ at this; linarith)]
        rw [heq]
        exact (continuous_const.div (continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val))
          fun p => by
            change ‖p.1.1‖ ≠ 0
            have := p.2; change (1 : ℝ) / 2 ≤ ‖p.1.1‖ at this; linarith).smul
          (continuous_subtype_val.comp continuous_subtype_val)
      have harg : ContinuousOn (fun w : ClosedBall (k + 1) =>
          (clamp01 (2 - 2 * ‖w.1‖), radialSphere w)) {w | (1 : ℝ) / 2 ≤ ‖w.1‖} :=
        (continuous_clamp01.comp (continuous_const.sub
          (continuous_const.mul (continuous_norm.comp continuous_subtype_val)))).continuousOn.prod hrad
      exact H.continuous.comp_continuousOn harg
    · intro w hw; dsimp only [Function.comp_apply] at hw
      rw [show 2 - 2 * ‖w.1‖ = 1 by linarith, clamp01_one le_rfl, H.apply_one]; rfl
  refine ⟨⟨F, hF_cont⟩, fun w hw => ?_⟩
  change F w = _
  dsimp only [F]
  rw [if_neg (by linarith), show 2 - 2 * ‖w.1‖ = 0 by linarith, clamp01_zero le_rfl, H.apply_zero]
  congr 1; apply Subtype.ext; dsimp only [radialSphere]
  rw [dif_neg (by linarith)]; simp [hw]

lemma sphere0_extend_ball_of_pathConnected {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (g : C(Sphere 0, X)) :
    ∃ β : C(ClosedBall 1, X),
      ∀ (w : ClosedBall 1) (hw : ‖w.1‖ = 1),
        β w = g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩ := by
  let pNeg : Sphere 0 := ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => -1), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp⟩
  let pPos : Sphere 0 := ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => 1), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined (g pNeg) (g pPos)
  refine ⟨⟨fun w => γ (clamp01 ((w.1 0 + 1) / 2)),
    γ.continuous.comp (continuous_clamp01.comp
      ((((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val).add continuous_const).div_const 2))⟩,
    fun w hw => ?_⟩
  have hsq : (w.1 0) ^ 2 = 1 := by
    have h := sum_sq_eq_norm_sq w.1; simp only [Fin.sum_univ_one] at h; rw [hw] at h; linarith
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · change γ (clamp01 ((w.1 0 + 1) / 2)) = _
    rw [h1, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, clamp01_one le_rfl, γ.target]
    congr 1; apply Subtype.ext; ext i; rw [Fin.eq_zero i, h1]; simp [pPos]
  · change γ (clamp01 ((w.1 0 + 1) / 2)) = _
    rw [hm1, show ((-1 : ℝ) + 1) / 2 = 0 by norm_num, clamp01_zero le_rfl, γ.source]
    congr 1; apply Subtype.ext; ext i; rw [Fin.eq_zero i, hm1]; simp [pNeg]

private def scaleTwoBall {m : ℕ} (w : ClosedBall (m + 1)) : ClosedBall (m + 1) :=
  ⟨(2 / max 1 (2 * ‖w.1‖)) • w.1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
    have hd : 0 < max (1 : ℝ) (2 * ‖w.1‖) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    rw [Real.norm_of_nonneg (div_nonneg (by norm_num) hd.le), div_mul_eq_mul_div, div_le_one hd]
    exact le_max_right _ _⟩

private lemma continuous_scaleTwoBall (m : ℕ) : Continuous (@scaleTwoBall m) := by
  refine Continuous.subtype_mk ?_ _
  have hd : Continuous (fun w : ClosedBall (m + 1) => max (1 : ℝ) (2 * ‖w.1‖)) :=
    continuous_const.max (continuous_const.mul (continuous_norm.comp continuous_subtype_val))
  exact (continuous_const.div hd fun w => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))).smul
    continuous_subtype_val

private def stretchOuterBall {m : ℕ} (w : ClosedBall (m + 1)) : ClosedBall (m + 1) :=
  ⟨(max 0 (4 * ‖w.1‖ - 3) / max (3 / 4) ‖w.1‖) • w.1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
    have hd : 0 < max ((3 : ℝ) / 4) ‖w.1‖ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hnum : 0 ≤ max (0 : ℝ) (4 * ‖w.1‖ - 3) := le_max_left _ _
    rw [Real.norm_of_nonneg (div_nonneg hnum hd.le), div_mul_eq_mul_div, div_le_one hd]
    have hw1 : ‖w.1‖ ≤ 1 := SqUniqueSuspInjAdj.norm_le_one_closedBall w
    have hle : max (0 : ℝ) (4 * ‖w.1‖ - 3) ≤ 1 := max_le (by norm_num) (by linarith)
    calc max (0 : ℝ) (4 * ‖w.1‖ - 3) * ‖w.1‖ ≤ 1 * ‖w.1‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg w.1)
      _ = ‖w.1‖ := one_mul _
      _ ≤ max (3 / 4) ‖w.1‖ := le_max_right _ _⟩

private lemma continuous_stretchOuterBall (m : ℕ) : Continuous (@stretchOuterBall m) := by
  refine Continuous.subtype_mk ?_ _
  have hnum : Continuous (fun w : ClosedBall (m + 1) => max (0 : ℝ) (4 * ‖w.1‖ - 3)) :=
    continuous_const.max ((continuous_const.mul (continuous_norm.comp continuous_subtype_val)).sub continuous_const)
  have hden : Continuous (fun w : ClosedBall (m + 1) => max ((3 : ℝ) / 4) ‖w.1‖) :=
    continuous_const.max (continuous_norm.comp continuous_subtype_val)
  exact (hnum.div hden fun w => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))).smul
    continuous_subtype_val

lemma modify_ball_on_half_disk {m : ℕ} {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (β₀ : C(ClosedBall (m + 1), X)) (ψ : C(Sphere (m + 1), X)) :
    ∃ β₁ β₂ : C(ClosedBall (m + 1), X),
      (∀ w, ‖w.1‖ = 1 → β₁ w = β₀ w) ∧
      (∀ w, ‖w.1‖ = 1 → β₂ w = β₀ w) ∧
      (∀ w, (1 : ℝ) / 2 ≤ ‖w.1‖ → β₂ w = β₁ w) ∧
      (∀ w, ‖w.1‖ ≤ (1 : ℝ) / 2 → β₁ w = ψ (northPole (m + 1))) ∧
      (∀ w : ClosedBall (m + 1),
        β₂ ⟨(1 / 2 : ℝ) • w.1, by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
          linarith [SqUniqueSuspInjAdj.norm_le_one_closedBall w]⟩ = ψ (pinchCap m (ballToSphere m w))) := by
  let z0 : ClosedBall (m + 1) := ⟨0, by rw [Metric.mem_closedBall, dist_zero_right, norm_zero]; norm_num⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined (ψ (northPole (m + 1))) (β₀ z0)
  have hmid_cont : Continuous (fun w : ClosedBall (m + 1) =>
      if ‖w.1‖ ≤ (3 : ℝ) / 4 then γ (clamp01 (4 * ‖w.1‖ - 2)) else β₀ (stretchOuterBall w)) := by
    refine Continuous.if_le
      (γ.continuous.comp (continuous_clamp01.comp
        ((continuous_const.mul (continuous_norm.comp continuous_subtype_val)).sub continuous_const)))
      (β₀.continuous.comp (continuous_stretchOuterBall m))
      (continuous_norm.comp continuous_subtype_val) continuous_const fun w hw => ?_
    rw [hw, show 4 * ((3 : ℝ) / 4) - 2 = 1 by norm_num, clamp01_one le_rfl, γ.target]
    congr 1; apply Subtype.ext; dsimp only [stretchOuterBall, z0]
    rw [hw, show 4 * ((3 : ℝ) / 4) - 3 = 0 by norm_num, max_self, zero_div, zero_smul]
  let β₁ : C(ClosedBall (m + 1), X) :=
    ⟨fun w => if ‖w.1‖ ≤ (1 : ℝ) / 2 then ψ (northPole (m + 1))
      else if ‖w.1‖ ≤ (3 : ℝ) / 4 then γ (clamp01 (4 * ‖w.1‖ - 2)) else β₀ (stretchOuterBall w), by
      refine Continuous.if_le continuous_const hmid_cont
        (continuous_norm.comp continuous_subtype_val) continuous_const fun w hw => ?_
      rw [if_pos (by linarith), hw, show 4 * ((1 : ℝ) / 2) - 2 = 0 by norm_num,
        clamp01_zero le_rfl, γ.source]⟩
  let β₂ : C(ClosedBall (m + 1), X) :=
    ⟨fun w => if ‖w.1‖ ≤ (1 : ℝ) / 2 then ψ (pinchCap m (ballToSphere m (scaleTwoBall w))) else β₁ w, by
      refine Continuous.if_le
        (ψ.continuous.comp ((pinchCap m).continuous.comp ((ballToSphere m).continuous.comp (continuous_scaleTwoBall m))))
        β₁.continuous (continuous_norm.comp continuous_subtype_val) continuous_const fun w hw => ?_
      have hsc_norm : ‖(scaleTwoBall w).1‖ = 1 := by
        dsimp only [scaleTwoBall]
        rw [norm_smul, hw, show 2 * ((1 : ℝ) / 2) = 1 by norm_num, max_self, div_one,
          Real.norm_of_nonneg (by norm_num)]; norm_num
      rw [ballToSphere_of_norm_eq_one (scaleTwoBall w) hsc_norm,
        pinchCap_eq_northPole (northPole (m + 1)) (by simp [northPole]; norm_num)]
      change ψ (northPole (m + 1)) = if ‖w.1‖ ≤ (1 : ℝ) / 2 then ψ (northPole (m + 1)) else _
      rw [if_pos (le_of_eq hw)]⟩
  refine ⟨β₁, β₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    change (if ‖w.1‖ ≤ (1 : ℝ) / 2 then _ else if ‖w.1‖ ≤ (3 : ℝ) / 4 then _ else β₀ (stretchOuterBall w)) = β₀ w
    rw [if_neg (by linarith), if_neg (by linarith)]
    congr 1; apply Subtype.ext; dsimp only [stretchOuterBall]
    rw [hw, show max (0 : ℝ) (4 * 1 - 3) = 1 by norm_num, show max ((3 : ℝ) / 4) 1 = 1 by norm_num, div_one, one_smul]
  · intro w hw
    change (if ‖w.1‖ ≤ (1 : ℝ) / 2 then _ else β₁ w) = β₀ w
    rw [if_neg (by linarith)]
    change (if ‖w.1‖ ≤ (1 : ℝ) / 2 then _ else if ‖w.1‖ ≤ (3 : ℝ) / 4 then _ else β₀ (stretchOuterBall w)) = β₀ w
    rw [if_neg (by linarith), if_neg (by linarith)]
    congr 1; apply Subtype.ext; dsimp only [stretchOuterBall]
    rw [hw, show max (0 : ℝ) (4 * 1 - 3) = 1 by norm_num, show max ((3 : ℝ) / 4) 1 = 1 by norm_num, div_one, one_smul]
  · intro w hw
    change (if ‖w.1‖ ≤ (1 : ℝ) / 2 then _ else β₁ w) = β₁ w
    by_cases hle : ‖w.1‖ ≤ (1 : ℝ) / 2
    · rw [if_pos hle]
      have heq : ‖w.1‖ = 1 / 2 := le_antisymm hle hw
      have hsc_norm : ‖(scaleTwoBall w).1‖ = 1 := by
        dsimp only [scaleTwoBall]
        rw [norm_smul, heq, show 2 * ((1 : ℝ) / 2) = 1 by norm_num, max_self, div_one,
          Real.norm_of_nonneg (by norm_num)]; norm_num
      rw [ballToSphere_of_norm_eq_one (scaleTwoBall w) hsc_norm,
        pinchCap_eq_northPole (northPole (m + 1)) (by simp [northPole]; norm_num)]
      change ψ (northPole (m + 1)) = if ‖w.1‖ ≤ (1 : ℝ) / 2 then ψ (northPole (m + 1)) else _
      rw [if_pos hle]
    · rw [if_neg hle]
  · intro w hw
    change (if ‖w.1‖ ≤ (1 : ℝ) / 2 then ψ (northPole (m + 1)) else _) = _
    rw [if_pos hw]
  · intro w
    let hw' : ‖((1 / 2 : ℝ) • w.1)‖ ≤ (1 : ℝ) / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [SqUniqueSuspInjAdj.norm_le_one_closedBall w]
    change (if ‖((1 / 2 : ℝ) • w.1)‖ ≤ (1 : ℝ) / 2 then _ else _) = _
    rw [if_pos hw']
    congr 3; apply Subtype.ext; dsimp only [scaleTwoBall]
    have hmax : max (1 : ℝ) (2 * ‖((1 / 2 : ℝ) • w.1)‖) = 1 := max_eq_left (by linarith)
    rw [hmax, div_one, smul_smul]; norm_num

lemma pathFiberAdj_nullhomotopic_of_nullhomotopic {k : ℕ} {B : Type} [TopologicalSpace B]
    {b₀ b₁ : B} (h : C(Sphere k, PathFiber B b₀ b₁))
    (hnull : ∃ c0 : PathFiber B b₀ b₁, ContinuousMap.Homotopic h (ContinuousMap.const (Sphere k) c0)) :
    ∃ cB : B, ContinuousMap.Homotopic (pathFiberAdj h) (ContinuousMap.const (Sphere (k + 1)) cB) := by
  obtain ⟨c0, ⟨Hfg⟩⟩ := hnull
  let raw : C((Sphere k × unitInterval) × unitInterval, B) :=
    ⟨fun q => (Hfg (q.2, q.1.1)).1.1 q.1.2,
      continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_subtype_val.comp
          (Hfg.continuous.comp (continuous_snd.prod_mk
            (continuous_fst.comp continuous_fst))))).prod_mk
          (continuous_snd.comp continuous_fst))⟩
  let Fc : C(Suspension (Sphere k), C(unitInterval, B)) :=
    ⟨Quot.lift (ContinuousMap.curry raw) fun _ _ hrel => by
      cases hrel with
      | zero u v => ext s; exact ((Hfg (s, u)).1.2).trans ((Hfg (s, v)).1.2).symm
      | one u v => ext s; exact ((Hfg (s, u)).2).trans ((Hfg (s, v)).2).symm,
      continuous_quot_lift _ (ContinuousMap.curry raw).continuous⟩
  let Hsusp : ContinuousMap.Homotopy
      (pathFiberAdj h) (pathFiberAdj (ContinuousMap.const (Sphere k) c0)) :=
    { toFun := fun p => Fc ((suspSphereHomeo k).symm p.2) p.1
      continuous_toFun := continuous_eval.comp
        ((Fc.continuous.comp ((suspSphereHomeo k).symm.continuous.comp continuous_snd)).prod_mk
          continuous_fst)
      map_zero_left := fun y => by
        dsimp only [pathFiberAdj, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        generalize (suspSphereHomeo k).symm y = z
        refine Quot.inductionOn z fun ⟨u, s⟩ => ?_
        dsimp only [Fc, raw, ContinuousMap.coe_mk, ContinuousMap.curry_apply]
        rw [Hfg.apply_zero]
      map_one_left := fun y => by
        dsimp only [pathFiberAdj, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        generalize (suspSphereHomeo k).symm y = z
        refine Quot.inductionOn z fun ⟨u, s⟩ => ?_
        dsimp only [Fc, raw, ContinuousMap.coe_mk, ContinuousMap.curry_apply]
        rw [Hfg.apply_one] }
  let γ0 : C(Suspension Unit, B) :=
    ⟨Quot.lift (fun p : Unit × unitInterval => c0.1.1 p.2) (fun _ _ hrel => by
      cases hrel with | zero _ _ => rfl | one _ _ => rfl),
      continuous_quot_lift _ (c0.1.1.continuous.comp continuous_snd)⟩
  have hfac : pathFiberAdj (ContinuousMap.const (Sphere k) c0) =
      γ0.comp ((suspMap (ContinuousMap.const (Sphere k) ())).comp
        ⟨(suspSphereHomeo k).symm, (suspSphereHomeo k).symm.continuous⟩) := by
    ext y
    dsimp only [pathFiberAdj, γ0, suspMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    generalize (suspSphereHomeo k).symm y = z
    refine Quot.inductionOn z fun ⟨_, s⟩ => rfl
  haveI : ContractibleSpace (Suspension Unit) := contractibleSpace_suspension_unit
  obtain ⟨⟨heq⟩⟩ := (inferInstance : ContractibleSpace (Suspension Unit))
  refine ⟨γ0 (heq.invFun ()), ContinuousMap.Homotopic.trans ⟨Hsusp⟩ ?_⟩
  rw [hfac]
  obtain ⟨Hc⟩ := heq.left_inv
  let Hc' := Hc.symm
  exact ⟨{ toFun := fun p => γ0 (Hc' (p.1, (suspMap (ContinuousMap.const (Sphere k) ()))
             ((suspSphereHomeo k).symm p.2)))
           continuous_toFun := γ0.continuous.comp (Hc'.continuous.comp
             (continuous_fst.prod_mk
               ((suspMap _).continuous.comp ((suspSphereHomeo k).symm.continuous.comp continuous_snd))))
           map_zero_left := fun y => by change γ0 (Hc' (0, _)) = _; rw [Hc'.apply_zero]; rfl
           map_one_left := fun y => by change γ0 (Hc' (1, _)) = _; rw [Hc'.apply_one]; rfl }⟩

lemma sphere_nullhomotopic_of_ball_extend {k : ℕ} {Y : Type} [TopologicalSpace Y]
    (D : C(ClosedBall (k + 1), Y)) (h : C(Sphere k, Y))
    (heq : ∀ (x : Sphere k), D ⟨x.1, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_eq (by rw [← dist_zero_right, ← Metric.mem_sphere]; exact x.2)⟩ = h x) :
    ∃ c0 : Y, ContinuousMap.Homotopic h (ContinuousMap.const (Sphere k) c0) := by
  have hmem : ∀ (p : unitInterval × Sphere k),
      (1 - (p.1 : ℝ)) • p.2.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := fun p => by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr p.1.2.2),
      show ‖p.2.1‖ = 1 by rw [← dist_zero_right, ← Metric.mem_sphere]; exact p.2.2, mul_one]
    linarith [p.1.2.1]
  refine ⟨D ⟨0, by simp [Metric.mem_closedBall]⟩, ⟨{
    toFun := fun p => D ⟨(1 - (p.1 : ℝ)) • p.2.1, hmem p⟩
    continuous_toFun := D.continuous.comp (Continuous.subtype_mk
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)) hmem)
    map_zero_left := fun x =>
      (congrArg D (Subtype.ext (by simp))).trans (heq x)
    map_one_left := fun x => congrArg D (Subtype.ext (by simp)) }⟩⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop
