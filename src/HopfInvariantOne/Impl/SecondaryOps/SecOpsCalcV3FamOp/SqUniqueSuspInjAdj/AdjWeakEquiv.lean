import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.SuspDiff
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.PathFiberConn
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.Basic
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV3Nat.Basic
import HopfInvariantOne.Impl.Cohomology.Main

/-!
# Adjoint Weak Equivalence and Cohomology Injectivity

Proves `adjMap_cohomology_injective`: for an `EMSpaceFamily` `M`, `n ≥ 1`, `x₀ : M.K n`,
and `ε : C(Suspension (M.K n), M.K (n + 1))` with `ε^* (ι (n + 1)) ≠ 0`, the adjoint map
`adjMap ε x₀ : M.K n → PathFiber (M.K (n + 1)) (ε (suspSouth x₀)) (ε (suspNorth x₀))`
induces an injective map on `SingCohomology` in every degree `q ≥ 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

open scoped Classical
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Impl.Cohomology.HomotopyInvariance
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber
open HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq
open HopfInvariantOne.Impl.SecondaryOps.SuspensionV3Nat
open HopfInvariantOne.Impl.SteenrodSquares.Adem (suspCohomMap)

noncomputable section

private lemma adjMap_eval {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (ε : C(Suspension X, B)) (x₀ x : X) (s : unitInterval) :
    (adjMap ε x₀ x).1.1 s = ε (Quot.mk (SuspRel (X := X)) (x, s)) := by
  simp [adjMap, restrictPair, coneBaseHomeo, coneToPath]

private lemma pathFiberAdj_comp_adjMap {k : ℕ} {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (ε : C(Suspension X, B)) (x₀ : X) (g : C(Sphere k, X)) :
    pathFiberAdj ((adjMap ε x₀).comp g) =
      (ε.comp (suspMap g)).comp ⟨(suspSphereHomeo k).symm, (suspSphereHomeo k).symm.continuous⟩ := by
  ext y
  change (Quot.lift _ _ ((suspSphereHomeo k).symm y)) = ε (suspMap g ((suspSphereHomeo k).symm y))
  refine Quot.inductionOn ((suspSphereHomeo k).symm y) fun ⟨u, s⟩ => ?_
  exact adjMap_eval ε x₀ (g u) s

private lemma cohomologyMap_const_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (c : Y) (q : ℕ) (hq : 1 ≤ q) (x : SingCohomology Y q) :
    cohomologyMap (ContinuousMap.const X c) q x = 0 := by
  have hfac : ContinuousMap.const X c =
      (ContinuousMap.const Unit c).comp (ContinuousMap.const X ()) := by ext _; rfl
  rw [hfac, cohomologyMap_comp, LinearMap.comp_apply]
  haveI : Subsingleton (SingCohomology Unit q) :=
    subsingleton_cohomology_of_contractible bundle Unit q hq
  rw [Subsingleton.elim (cohomologyMap (ContinuousMap.const Unit c) q x) 0, map_zero]

private lemma cohomologyMap_eq_zero_of_nullhomotopic {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} {q : ℕ} (hq : 1 ≤ q) (x : SingCohomology Y q)
    (hnull : ∃ c : Y, ContinuousMap.Homotopic f (ContinuousMap.const X c)) :
    cohomologyMap f q x = 0 := by
  obtain ⟨c, ⟨H⟩⟩ := hnull
  rw [bundle.homotopy_invariance H q]
  exact cohomologyMap_const_eq_zero c q hq x

private lemma cohomologyMap_homeo_injective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (q : ℕ) :
    Function.Injective (cohomologyMap (⟨e, e.continuous⟩ : C(X, Y)) q) := by
  intro a b hab
  have h1 := congrArg (cohomologyMap (⟨e.symm, e.symm.continuous⟩ : C(Y, X)) q) hab
  simp only [← LinearMap.comp_apply, ← cohomologyMap_comp] at h1
  have hcomp : (⟨e, e.continuous⟩ : C(X, Y)).comp ⟨e.symm, e.symm.continuous⟩ =
      ContinuousMap.id Y := ContinuousMap.ext fun y => e.apply_symm_apply y
  simpa [hcomp, cohomologyMap_id] using h1

private lemma eq_zero_or_eq_zero_of_finrank_zmod2_eq_one {V : Type*} [AddCommGroup V]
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

private lemma sphere_extend_ball_of_nullhomotopic {k : ℕ} {X : Type} [TopologicalSpace X]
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

private lemma sphere0_extend_ball_of_pathConnected {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (g : C(Sphere 0, X)) :
    ∃ β : C(ClosedBall 1, X),
      ∀ (w : ClosedBall 1) (hw : ‖w.1‖ = 1),
        β w = g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩ := by
  let pNeg : Sphere 0 := ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => -1), by
    rw [mem_sphere_iff_sum_sq]; simp⟩
  let pPos : Sphere 0 := ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => 1), by
    rw [mem_sphere_iff_sum_sq]; simp⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined (g pNeg) (g pPos)
  refine ⟨⟨fun w => γ (clamp01 ((w.1 0 + 1) / 2)),
    γ.continuous.comp (continuous_clamp01.comp
      ((((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val).add continuous_const).div_const 2))⟩,
    fun w hw => ?_⟩
  have hsq : (w.1 0) ^ 2 = 1 := by
    have h := sum_sq_eq_norm_sq w.1
    simp only [Fin.sum_univ_one] at h; rw [hw] at h; linarith
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · change γ (clamp01 ((w.1 0 + 1) / 2)) = _
    rw [h1, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, clamp01_one le_rfl, γ.target]
    congr 1; apply Subtype.ext; ext i
    rw [Fin.eq_zero i, h1]; simp [pPos]
  · change γ (clamp01 ((w.1 0 + 1) / 2)) = _
    rw [hm1, show ((-1 : ℝ) + 1) / 2 = 0 by norm_num, clamp01_zero le_rfl, γ.source]
    congr 1; apply Subtype.ext; ext i
    rw [Fin.eq_zero i, hm1]; simp [pNeg]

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
    have hw1 : ‖w.1‖ ≤ 1 := norm_le_one_closedBall w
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

private lemma modify_ball_on_half_disk {m : ℕ} {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (β₀ : C(ClosedBall (m + 1), X)) (ψ : C(Sphere (m + 1), X)) :
    ∃ β₁ β₂ : C(ClosedBall (m + 1), X),
      (∀ w, ‖w.1‖ = 1 → β₁ w = β₀ w) ∧
      (∀ w, ‖w.1‖ = 1 → β₂ w = β₀ w) ∧
      (∀ w, (1 : ℝ) / 2 ≤ ‖w.1‖ → β₂ w = β₁ w) ∧
      (∀ w, ‖w.1‖ ≤ (1 : ℝ) / 2 → β₁ w = ψ (northPole (m + 1))) ∧
      (∀ w : ClosedBall (m + 1),
        β₂ ⟨(1 / 2 : ℝ) • w.1, by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
          linarith [norm_le_one_closedBall w]⟩ = ψ (pinchCap m (ballToSphere m w))) := by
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
    rw [hw, show max (0 : ℝ) (4 * 1 - 3) = 1 by norm_num, show max ((3 : ℝ) / 4) 1 = 1 by norm_num,
      div_one, one_smul]
  · intro w hw
    change (if ‖w.1‖ ≤ (1 : ℝ) / 2 then _ else β₁ w) = β₀ w
    rw [if_neg (by linarith)]
    change (if ‖w.1‖ ≤ (1 : ℝ) / 2 then _ else if ‖w.1‖ ≤ (3 : ℝ) / 4 then _ else β₀ (stretchOuterBall w)) = β₀ w
    rw [if_neg (by linarith), if_neg (by linarith)]
    congr 1; apply Subtype.ext; dsimp only [stretchOuterBall]
    rw [hw, show max (0 : ℝ) (4 * 1 - 3) = 1 by norm_num, show max ((3 : ℝ) / 4) 1 = 1 by norm_num,
      div_one, one_smul]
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
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [norm_le_one_closedBall w]
    change (if ‖((1 / 2 : ℝ) • w.1)‖ ≤ (1 : ℝ) / 2 then _ else _) = _
    rw [if_pos hw']
    congr 3; apply Subtype.ext; dsimp only [scaleTwoBall]
    have hmax : max (1 : ℝ) (2 * ‖((1 / 2 : ℝ) • w.1)‖) = 1 := max_eq_left (by linarith)
    rw [hmax, div_one, smul_smul]; norm_num

private lemma pathFiberAdj_nullhomotopic_of_nullhomotopic {k : ℕ} {B : Type} [TopologicalSpace B]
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

private lemma stepB_critical (M : EMSpaceFamily) (k : ℕ) (x₀ : M.K (k + 1))
    (ε : @ContinuousMap (@Suspension (M.K (k + 1)) (M.top (k + 1))) (M.K (k + 2)) _ (M.top (k + 2)))
    (hε_eq : letI : TopologicalSpace (M.K (k + 1)) := M.top (k + 1)
      letI : TopologicalSpace (M.K (k + 2)) := M.top (k + 2)
      cohomologyMap ε (k + 2) (M.ι (k + 2)) = suspCohomMap (X := M.K (k + 1)) (k + 1) (M.ι (k + 1)))
    (σB : letI : TopologicalSpace (M.K (k + 1)) := M.top (k + 1)
      letI : TopologicalSpace (M.K (k + 2)) := M.top (k + 2)
      C(ClosedBall (k + 1), MappingCyl (adjMap ε x₀)))
    (β₀ : letI : TopologicalSpace (M.K (k + 1)) := M.top (k + 1)
      C(ClosedBall (k + 1), M.K (k + 1)))
    (hβ₀ : letI : TopologicalSpace (M.K (k + 1)) := M.top (k + 1)
      letI : TopologicalSpace (M.K (k + 2)) := M.top (k + 2)
      ∀ w : ClosedBall (k + 1), ‖w.1‖ = 1 → σB w = cylInX (adjMap ε x₀) (β₀ w)) :
    letI : TopologicalSpace (M.K (k + 1)) := M.top (k + 1)
    letI : TopologicalSpace (M.K (k + 2)) := M.top (k + 2)
    let f := adjMap ε x₀
    let D₁ := (cylRetract f).comp σB
    ∃ (β : C(ClosedBall (k + 1), M.K (k + 1)))
      (K : C(unitInterval × ClosedBall (k + 1), PathFiber (M.K (k + 2)) (ε (suspSouth x₀)) (ε (suspNorth x₀)))),
      (∀ w, ‖w.1‖ = 1 → σB w = cylInX f (β w)) ∧
      (∀ w, K (0, w) = D₁ w) ∧ (∀ w, K (1, w) = f (β w)) ∧
      (∀ s w, ‖w.1‖ = 1 → K (s, w) = f (β w)) := by
  letI : TopologicalSpace (M.K (k + 1)) := M.top (k + 1)
  letI : TopologicalSpace (M.K (k + 2)) := M.top (k + 2)
  haveI : PathConnectedSpace (M.K (k + 1)) := M.path_conn (k + 1) (by omega)
  let b₀ := ε (suspSouth x₀)
  let b₁ := ε (suspNorth x₀)
  let f : C(M.K (k + 1), PathFiber (M.K (k + 2)) b₀ b₁) := adjMap ε x₀
  let D₁ : C(ClosedBall (k + 1), PathFiber (M.K (k + 2)) b₀ b₁) := (cylRetract f).comp σB
  have hbd_of : ∀ (β : C(ClosedBall (k + 1), M.K (k + 1))),
      (∀ w, ‖w.1‖ = 1 → σB w = cylInX f (β w)) →
      ∀ w : ClosedBall (k + 1), ‖w.1‖ = 1 → D₁ w = f (β w) := fun β hβ w hw => by
    change cylRetract f (σB w) = f (β w); rw [hβ w hw]; rfl
  obtain ⟨ψ, hψ⟩ := exists_sphere_map_pullback_iota_ne_zero M (k + 1) (by omega)
  obtain ⟨β₁, β₂, h1bd, h2bd, h12_out, h1_in, h2_in⟩ := modify_ball_on_half_disk β₀ ψ
  have hβ₁ : ∀ w, ‖w.1‖ = 1 → σB w = cylInX f (β₁ w) := fun w hw => by rw [h1bd w hw]; exact hβ₀ w hw
  have hβ₂ : ∀ w, ‖w.1‖ = 1 → σB w = cylInX f (β₂ w) := fun w hw => by rw [h2bd w hw]; exact hβ₀ w hw
  let Φ₁ := glueHemispheres D₁ (f.comp β₁) (hbd_of β₁ hβ₁)
  let Φ₂ := glueHemispheres D₁ (f.comp β₂) (hbd_of β₂ hβ₂)
  let F₁ : C(Suspension (Sphere (k + 1)), M.K (k + 2)) :=
    ⟨Quot.lift (fun p : Sphere (k + 1) × unitInterval => (Φ₁ p.1).1.1 p.2) (fun _ _ h => by
      cases h with
      | zero u v => exact ((Φ₁ u).1.2).trans ((Φ₁ v).1.2).symm
      | one u v => exact ((Φ₁ u).2).trans ((Φ₁ v).2).symm),
      continuous_quot_lift _ (continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_subtype_val.comp
          (Φ₁.continuous.comp continuous_fst))).prod_mk continuous_snd))⟩
  let F₂ : C(Suspension (Sphere (k + 1)), M.K (k + 2)) :=
    ⟨Quot.lift (fun p : Sphere (k + 1) × unitInterval => (Φ₂ p.1).1.1 p.2) (fun _ _ h => by
      cases h with
      | zero u v => exact ((Φ₂ u).1.2).trans ((Φ₂ v).1.2).symm
      | one u v => exact ((Φ₂ u).2).trans ((Φ₂ v).2).symm),
      continuous_quot_lift _ (continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_subtype_val.comp
          (Φ₂.continuous.comp continuous_fst))).prod_mk continuous_snd))⟩
  let G : C(Suspension (Sphere (k + 1)), M.K (k + 2)) := ε.comp (suspMap ψ)
  let γ : C(Suspension Unit, M.K (k + 2)) :=
    ε.comp (suspMap (ContinuousMap.const Unit (ψ (northPole (k + 1)))))
  have hG_ne : cohomologyMap G (k + 2) (M.ι (k + 2)) ≠ 0 := by
    change cohomologyMap (ε.comp (suspMap ψ)) (k + 2) (M.ι (k + 2)) ≠ 0
    rw [cohomologyMap_comp, LinearMap.comp_apply, hε_eq, ← suspCohomMap_natural]
    intro h0
    exact hψ ((suspCohomMap_bijective (X := Sphere (k + 1)) (k + 1) (by omega)).1 (by rw [h0, map_zero]))
  have hF_ne : cohomologyMap F₂ (k + 2) (M.ι (k + 2)) ≠ cohomologyMap F₁ (k + 2) (M.ι (k + 2)) := by
    refine susp_diff_ne_zero_of_disk_modification F₁ F₂ G γ (M.ι (k + 2)) ?_ ?_ ?_ ?_ hG_ne
    · intro x t hx
      change (Φ₁ x).1.1 t = (Φ₂ x).1.1 t
      dsimp only [Φ₁, Φ₂, glueHemispheres, ContinuousMap.coe_mk]
      rcases hx with hlat | hnorm
      · rw [if_pos hlat, if_pos hlat]
      · by_cases hlat : 0 ≤ x.1 (Fin.last (k + 1))
        · rw [if_pos hlat, if_pos hlat]
        · rw [if_neg hlat, if_neg hlat]; dsimp only [ContinuousMap.comp_apply]; rw [h12_out _ hnorm]
    · intro w t
      change (Φ₁ (lowerDiskEmbed k w)).1.1 t = _
      have hlt : (lowerDiskEmbed k w).1 (Fin.last (k + 1)) < 0 := by
        simp only [lowerDiskEmbed, ContinuousMap.coe_mk, euclid_symm_apply, Fin.val_last,
          lt_self_iff_false, ↓reduceDIte]
        have hpos : 0 < Real.sqrt (1 - (1 / 4 : ℝ) * ‖w.1‖ ^ 2) :=
          Real.sqrt_pos.mpr (by nlinarith [norm_le_one_closedBall w, norm_nonneg w.1])
        linarith
      dsimp only [Φ₁, glueHemispheres, ContinuousMap.coe_mk]
      rw [if_neg (not_le.mpr hlt)]
      have hsb : sphereToBall (lowerDiskEmbed k w) =
          ⟨(1 / 2 : ℝ) • w.1, by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
            linarith [norm_le_one_closedBall w]⟩ := by
        apply Subtype.ext; ext i
        simp [sphereToBall, lowerDiskEmbed, euclid_symm_apply, Fin.coe_castSucc, i.isLt]
      dsimp only [ContinuousMap.comp_apply]
      rw [hsb, h1_in _ (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [norm_le_one_closedBall w])]
      exact adjMap_eval ε x₀ (ψ (northPole (k + 1))) t
    · intro w t
      change (Φ₂ (lowerDiskEmbed k w)).1.1 t = _
      have hlt : (lowerDiskEmbed k w).1 (Fin.last (k + 1)) < 0 := by
        simp only [lowerDiskEmbed, ContinuousMap.coe_mk, euclid_symm_apply, Fin.val_last,
          lt_self_iff_false, ↓reduceDIte]
        have hpos : 0 < Real.sqrt (1 - (1 / 4 : ℝ) * ‖w.1‖ ^ 2) :=
          Real.sqrt_pos.mpr (by nlinarith [norm_le_one_closedBall w, norm_nonneg w.1])
        linarith
      dsimp only [Φ₂, glueHemispheres, ContinuousMap.coe_mk]
      rw [if_neg (not_le.mpr hlt)]
      have hsb : sphereToBall (lowerDiskEmbed k w) =
          ⟨(1 / 2 : ℝ) • w.1, by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
            linarith [norm_le_one_closedBall w]⟩ := by
        apply Subtype.ext; ext i
        simp [sphereToBall, lowerDiskEmbed, euclid_symm_apply, Fin.coe_castSucc, i.isLt]
      dsimp only [ContinuousMap.comp_apply]
      rw [hsb, h2_in w]
      exact adjMap_eval ε x₀ (ψ (pinchCap k (ballToSphere k w))) t
    · intro t; rfl
  have hadj_ne : cohomologyMap (pathFiberAdj Φ₂) (k + 2) (M.ι (k + 2)) ≠
      cohomologyMap (pathFiberAdj Φ₁) (k + 2) (M.ι (k + 2)) := by
    intro heq
    apply hF_ne
    have h1 : pathFiberAdj Φ₁ = F₁.comp ⟨(suspSphereHomeo (k + 1)).symm, (suspSphereHomeo (k + 1)).symm.continuous⟩ := rfl
    have h2 : pathFiberAdj Φ₂ = F₂.comp ⟨(suspSphereHomeo (k + 1)).symm, (suspSphereHomeo (k + 1)).symm.continuous⟩ := rfl
    rw [h1, h2, cohomologyMap_comp, cohomologyMap_comp, LinearMap.comp_apply, LinearMap.comp_apply] at heq
    exact cohomologyMap_homeo_injective (suspSphereHomeo (k + 1)).symm (k + 2) heq
  have hdim : Module.finrank (ZMod 2) (SingCohomology (Sphere (k + 2)) (k + 2)) = 1 :=
    (HopfInvariantOne.Impl.Cohomology.Main.sphere_cohomology (k + 2) (by omega) (k + 2)).1 (Or.inr rfl)
  rcases eq_zero_or_eq_zero_of_finrank_zmod2_eq_one hdim hadj_ne with h0 | h0
  · have hnull : ∃ c', ContinuousMap.Homotopic Φ₂ (ContinuousMap.const (Sphere (k + 1)) c') :=
      sphere_pathFiber_nullhomotopic_of_adj_nullhomotopic Φ₂ ⟨b₀,
        M.pi_n_iso (k + 2) (by omega) (pathFiberAdj Φ₂) (ContinuousMap.const (Sphere (k + 2)) b₀)
          (by rw [h0, cohomologyMap_const_eq_zero b₀ (k + 2) (by omega)])⟩
    obtain ⟨K, hK0, hK1, hKbd⟩ := hemisphere_rel_boundary_homotopy D₁ (f.comp β₂) (hbd_of β₂ hβ₂) hnull
    exact ⟨β₂, K, hβ₂, hK0, hK1, hKbd⟩
  · have hnull : ∃ c', ContinuousMap.Homotopic Φ₁ (ContinuousMap.const (Sphere (k + 1)) c') :=
      sphere_pathFiber_nullhomotopic_of_adj_nullhomotopic Φ₁ ⟨b₀,
        M.pi_n_iso (k + 2) (by omega) (pathFiberAdj Φ₁) (ContinuousMap.const (Sphere (k + 2)) b₀)
          (by rw [h0, cohomologyMap_const_eq_zero b₀ (k + 2) (by omega)])⟩
    obtain ⟨K, hK0, hK1, hKbd⟩ := hemisphere_rel_boundary_homotopy D₁ (f.comp β₁) (hbd_of β₁ hβ₁) hnull
    exact ⟨β₁, K, hβ₁, hK0, hK1, hKbd⟩

private lemma sphere_nullhomotopic_of_ball_extend {k : ℕ} {Y : Type} [TopologicalSpace Y]
    (D : C(ClosedBall (k + 1), Y)) (h : C(Sphere k, Y))
    (heq : ∀ (x : Sphere k), D ⟨x.1, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_eq (by rw [← dist_zero_right, ← Metric.mem_sphere]; exact x.2)⟩ = h x) :
    ∃ c0 : Y, ContinuousMap.Homotopic h (ContinuousMap.const (Sphere k) c0) :=
  ⟨D ⟨0, by simp [Metric.mem_closedBall]⟩,
    ⟨{ toFun := fun p => D ⟨(1 - (p.1 : ℝ)) • p.2.1, by
         rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
           Real.norm_of_nonneg (sub_nonneg.mpr p.1.2.2),
           show ‖p.2.1‖ = 1 by rw [← dist_zero_right, ← Metric.mem_sphere]; exact p.2.2, mul_one]
         linarith [p.1.2.1]⟩
       continuous_toFun := D.continuous.comp (Continuous.subtype_mk
         ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
           (continuous_subtype_val.comp continuous_snd))
         (fun p => by
           dsimp only [Function.comp_apply]
           rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
             Real.norm_of_nonneg (sub_nonneg.mpr p.1.2.2),
             show ‖p.2.1‖ = 1 by rw [← dist_zero_right, ← Metric.mem_sphere]; exact p.2.2, mul_one]
           linarith [p.1.2.1]))
       map_zero_left := fun x => by
         trans D ⟨x.1, by
           rw [Metric.mem_closedBall, dist_zero_right]
           exact le_of_eq (by rw [← dist_zero_right, ← Metric.mem_sphere]; exact x.2)⟩
         · exact congrArg D (Subtype.ext (by simp))
         · exact heq x
       map_one_left := fun x => by
         exact congrArg D (Subtype.ext (by simp)) }⟩⟩

private lemma stepA_critical (M : EMSpaceFamily) (m : ℕ) (x₀ : M.K (m + 1))
    (ε : @ContinuousMap (@Suspension (M.K (m + 1)) (M.top (m + 1))) (M.K (m + 2)) _ (M.top (m + 2)))
    (hε_eq : letI : TopologicalSpace (M.K (m + 1)) := M.top (m + 1)
      letI : TopologicalSpace (M.K (m + 2)) := M.top (m + 2)
      cohomologyMap ε (m + 2) (M.ι (m + 2)) = suspCohomMap (X := M.K (m + 1)) (m + 1) (M.ι (m + 1)))
    (σB : letI : TopologicalSpace (M.K (m + 1)) := M.top (m + 1)
      letI : TopologicalSpace (M.K (m + 2)) := M.top (m + 2)
      C(ClosedBall (m + 2), MappingCyl (adjMap ε x₀)))
    (g : letI : TopologicalSpace (M.K (m + 1)) := M.top (m + 1)
      C(Sphere (m + 1), M.K (m + 1)))
    (hg_eq : letI : TopologicalSpace (M.K (m + 1)) := M.top (m + 1)
      letI : TopologicalSpace (M.K (m + 2)) := M.top (m + 2)
      ∀ (w : ClosedBall (m + 2)) (hw : ‖w.1‖ = 1),
        σB w = cylInX (adjMap ε x₀) (g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩)) :
    letI : TopologicalSpace (M.K (m + 1)) := M.top (m + 1)
    ∃ c : M.K (m + 1), ContinuousMap.Homotopic g (ContinuousMap.const (Sphere (m + 1)) c) := by
  letI : TopologicalSpace (M.K (m + 1)) := M.top (m + 1)
  letI : TopologicalSpace (M.K (m + 2)) := M.top (m + 2)
  let f := adjMap ε x₀
  let D₁ := (cylRetract f).comp σB
  refine ⟨x₀, M.pi_n_iso (m + 1) (by omega) g (ContinuousMap.const (Sphere (m + 1)) x₀) ?_⟩
  rw [cohomologyMap_const_eq_zero x₀ (m + 1) (by omega)]
  have hfg_null : ∃ c0, ContinuousMap.Homotopic (f.comp g) (ContinuousMap.const (Sphere (m + 1)) c0) :=
    sphere_nullhomotopic_of_ball_extend D₁ (f.comp g) (fun x => by
      have hx1 : ‖x.1‖ = 1 := by rw [← dist_zero_right, ← Metric.mem_sphere]; exact x.2
      have h1 := hg_eq ⟨x.1, by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq hx1⟩ hx1
      exact (congrArg (cylRetract f) h1).trans
        (ContinuousMap.congr_fun (cylRetract_comp_cylInX f) (g x)))
  have hadj_null := pathFiberAdj_nullhomotopic_of_nullhomotopic (f.comp g) hfg_null
  have hzero : cohomologyMap (pathFiberAdj (f.comp g)) (m + 2) (M.ι (m + 2)) = 0 :=
    cohomologyMap_eq_zero_of_nullhomotopic (by omega) (M.ι (m + 2)) hadj_null
  rw [pathFiberAdj_comp_adjMap, cohomologyMap_comp, LinearMap.comp_apply] at hzero
  have hzero' : cohomologyMap (ε.comp (suspMap g)) (m + 2) (M.ι (m + 2)) = 0 :=
    cohomologyMap_homeo_injective (suspSphereHomeo (m + 1)).symm (m + 2)
      (by rw [hzero, map_zero])
  rw [cohomologyMap_comp, LinearMap.comp_apply, hε_eq, ← suspCohomMap_natural] at hzero'
  exact (suspCohomMap_bijective (X := Sphere (m + 1)) (m + 1) (by omega)).1
    (by rw [hzero', map_zero])

private lemma stepA_extend (M : EMSpaceFamily) (n : ℕ) (hn : 1 ≤ n) (x₀ : M.K n)
    (ε : @ContinuousMap (@Suspension (M.K n) (M.top n)) (M.K (n + 1)) _ (M.top (n + 1)))
    (hε_eq : letI : TopologicalSpace (M.K n) := M.top n
      letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
      cohomologyMap ε (n + 1) (M.ι (n + 1)) = suspCohomMap (X := M.K n) n (M.ι n))
    (k : ℕ)
    (σB : letI : TopologicalSpace (M.K n) := M.top n
      letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
      C(ClosedBall (k + 1), MappingCyl (adjMap ε x₀)))
    (g : letI : TopologicalSpace (M.K n) := M.top n
      C(Sphere k, M.K n))
    (hg_eq : letI : TopologicalSpace (M.K n) := M.top n
      letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
      ∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
        σB w = cylInX (adjMap ε x₀) (g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩)) :
    letI : TopologicalSpace (M.K n) := M.top n
    letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
    ∃ β₀ : C(ClosedBall (k + 1), M.K n),
      ∀ w : ClosedBall (k + 1), ‖w.1‖ = 1 → σB w = cylInX (adjMap ε x₀) (β₀ w) := by
  letI : TopologicalSpace (M.K n) := M.top n
  letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
  haveI : PathConnectedSpace (M.K n) := M.path_conn n hn
  cases k with
  | zero =>
    obtain ⟨β₀, hβ₀⟩ := sphere0_extend_ball_of_pathConnected g
    exact ⟨β₀, fun w hw => by rw [hβ₀ w hw, hg_eq w hw]⟩
  | succ m =>
    have hg_null : ∃ c : M.K n, ContinuousMap.Homotopic g (ContinuousMap.const (Sphere (m + 1)) c) := by
      by_cases hmeq : m + 1 = n
      · subst hmeq
        exact stepA_critical M m x₀ ε hε_eq σB g hg_eq
      · exact ⟨x₀, M.pi_vanish n hn (m + 1) hmeq g (ContinuousMap.const (Sphere (m + 1)) x₀)⟩
    obtain ⟨β₀, hβ₀⟩ := sphere_extend_ball_of_nullhomotopic g hg_null
    exact ⟨β₀, fun w hw => by rw [hβ₀ w hw, hg_eq w hw]⟩

private lemma stepB_dispatch (M : EMSpaceFamily) (n : ℕ) (hn : 1 ≤ n) (x₀ : M.K n)
    (ε : @ContinuousMap (@Suspension (M.K n) (M.top n)) (M.K (n + 1)) _ (M.top (n + 1)))
    (hε_eq : letI : TopologicalSpace (M.K n) := M.top n
      letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
      cohomologyMap ε (n + 1) (M.ι (n + 1)) = suspCohomMap (X := M.K n) n (M.ι n))
    (k : ℕ)
    (σB : letI : TopologicalSpace (M.K n) := M.top n
      letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
      C(ClosedBall (k + 1), MappingCyl (adjMap ε x₀)))
    (β₀ : letI : TopologicalSpace (M.K n) := M.top n
      C(ClosedBall (k + 1), M.K n))
    (hβ₀ : letI : TopologicalSpace (M.K n) := M.top n
      letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
      ∀ w : ClosedBall (k + 1), ‖w.1‖ = 1 → σB w = cylInX (adjMap ε x₀) (β₀ w)) :
    letI : TopologicalSpace (M.K n) := M.top n
    letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
    let f := adjMap ε x₀
    let D₁ := (cylRetract f).comp σB
    ∃ (β : C(ClosedBall (k + 1), M.K n))
      (K : C(unitInterval × ClosedBall (k + 1), PathFiber (M.K (n + 1)) (ε (suspSouth x₀)) (ε (suspNorth x₀)))),
      (∀ w, ‖w.1‖ = 1 → σB w = cylInX f (β w)) ∧
      (∀ w, K (0, w) = D₁ w) ∧ (∀ w, K (1, w) = f (β w)) ∧
      (∀ s w, ‖w.1‖ = 1 → K (s, w) = f (β w)) := by
  by_cases hkn : k + 1 = n
  · subst hkn
    exact stepB_critical M k x₀ ε hε_eq σB β₀ hβ₀
  · letI : TopologicalSpace (M.K n) := M.top n
    letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
    let b₀ := ε (suspSouth x₀)
    let f := adjMap ε x₀
    let D₁ := (cylRetract f).comp σB
    have hbd₀ : ∀ w : ClosedBall (k + 1), ‖w.1‖ = 1 → D₁ w = f (β₀ w) := fun w hw => by
      change cylRetract f (σB w) = f (β₀ w); rw [hβ₀ w hw]; rfl
    let Φ₀ := glueHemispheres D₁ (f.comp β₀) hbd₀
    have hnull : ∃ c', ContinuousMap.Homotopic Φ₀ (ContinuousMap.const (Sphere (k + 1)) c') :=
      sphere_pathFiber_nullhomotopic_of_adj_nullhomotopic Φ₀
        ⟨b₀, M.pi_vanish (n + 1) (by omega) (k + 2) (by omega)
          (pathFiberAdj Φ₀) (ContinuousMap.const (Sphere (k + 2)) b₀)⟩
    obtain ⟨K, hK0, hK1, hKbd⟩ := hemisphere_rel_boundary_homotopy D₁ (f.comp β₀) hbd₀ hnull
    exact ⟨β₀, K, hβ₀, hK0, hK1, hKbd⟩

/-- `adjMap ε x₀ : M.K n → PathFiber (M.K (n + 1)) b₀ b₁` induces an injective map
on `SingCohomology` in every degree `q ≥ 1`. -/
theorem adjMap_cohomology_injective (M : EMSpaceFamily) (n : ℕ) (hn : 1 ≤ n)
    (x₀ : M.K n)
    (ε : @ContinuousMap (@Suspension (M.K n) (M.top n)) (M.K (n + 1)) _ (M.top (n + 1)))
    (hε : @cohomologyMap (@Suspension (M.K n) (M.top n)) (M.K (n + 1)) _ (M.top (n + 1))
      ε (n + 1) (M.ι (n + 1)) ≠ 0)
    (q : ℕ) (hq : 1 ≤ q) :
    letI : TopologicalSpace (M.K n) := M.top n
    letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
    Function.Injective (cohomologyMap (adjMap ε x₀) q) := by
  letI : TopologicalSpace (M.K n) := M.top n
  letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
  haveI : PathConnectedSpace (M.K n) := M.path_conn n hn
  haveI : PathConnectedSpace (M.K (n + 1)) := M.path_conn (n + 1) (by omega)
  let b₀ := ε (suspSouth x₀)
  let b₁ := ε (suspNorth x₀)
  let f : C(M.K n, PathFiber (M.K (n + 1)) b₀ b₁) := adjMap ε x₀
  haveI : PathConnectedSpace (PathFiber (M.K (n + 1)) b₀ b₁) :=
    pathConnectedSpace_pathFiber_of_pi1_trivial b₀ b₁ ⟨f x₀⟩ (M.pi_vanish (n + 1) (by omega) 1 (by omega))
  have hε_eq : cohomologyMap ε (n + 1) (M.ι (n + 1)) = suspCohomMap (X := M.K n) n (M.ι n) := by
    obtain ⟨u, hu⟩ := (suspCohomMap_bijective (X := M.K n) n hn).2 (cohomologyMap ε (n + 1) (M.ι (n + 1)))
    rcases M.h_n_span n hn u with rfl | rfl
    · rw [map_zero] at hu; exact absurd hu.symm hε
    · exact hu.symm
  have hcomp : PairCompress (MappingCyl f) (Set.range (cylInX f)) q :=
    { compress_zero := fun z => by
        obtain ⟨H⟩ := cylInY_comp_cylRetract_homotopic f
        obtain ⟨γ⟩ := PathConnectedSpace.joined (cylRetract f z) (f x₀)
        let α : unitInterval → MappingCyl f := fun t =>
          if (t : ℝ) ≤ 1 / 3 then H (clamp01 (1 - 3 * (t : ℝ)), z)
          else if (t : ℝ) ≤ 2 / 3 then cylInY f (γ (clamp01 (3 * (t : ℝ) - 1)))
          else Quot.mk (CylRel f) (Sum.inl (x₀, clamp01 (3 - 3 * (t : ℝ))))
        have hα_cont : Continuous α := by
          have hc23 : Continuous (fun t : unitInterval =>
              if (t : ℝ) ≤ 2 / 3 then cylInY f (γ (clamp01 (3 * (t : ℝ) - 1)))
              else Quot.mk (CylRel f) (Sum.inl (x₀, clamp01 (3 - 3 * (t : ℝ))))) := by
            refine Continuous.if_le
              ((cylInY f).continuous.comp (γ.continuous.comp (continuous_clamp01.comp
                ((continuous_const.mul continuous_subtype_val).sub continuous_const))))
              (continuous_quot_mk.comp (continuous_inl.comp (continuous_const.prod_mk
                (continuous_clamp01.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val))))))
              continuous_subtype_val continuous_const fun t ht => ?_
            rw [show 3 * (t : ℝ) - 1 = 1 by linarith, clamp01_one le_rfl, γ.target,
              show 3 - 3 * (t : ℝ) = 1 by linarith, clamp01_one le_rfl]
            exact (Quot.sound (CylRel.glue x₀)).symm
          refine Continuous.if_le
            (H.continuous.comp ((continuous_clamp01.comp
              (continuous_const.sub (continuous_const.mul continuous_subtype_val))).prod_mk continuous_const))
            hc23 continuous_subtype_val continuous_const fun t ht => ?_
          rw [if_pos (by linarith), show 1 - 3 * (t : ℝ) = 0 by linarith, clamp01_zero le_rfl, H.apply_zero,
            show 3 * (t : ℝ) - 1 = 0 by linarith, clamp01_zero le_rfl, γ.source]; rfl
        refine ⟨⟨α, hα_cont⟩, ?_, ?_⟩
        · change α 0 = z; dsimp only [α]
          rw [if_pos (by norm_num), Set.Icc.coe_zero, show 1 - 3 * (0 : ℝ) = 1 by norm_num,
            clamp01_one le_rfl, H.apply_one]; rfl
        · refine ⟨x₀, ?_⟩
          change cylInX f x₀ = α 1; dsimp only [α]
          rw [if_neg (by norm_num), if_neg (by norm_num), Set.Icc.coe_one,
            show 3 - 3 * (1 : ℝ) = 0 by norm_num, clamp01_zero le_rfl]; rfl
      compress_succ := fun k _ σ hbd => by
        let e := simplexBallHomeo k
        let σB : C(ClosedBall (k + 1), MappingCyl f) := σ.comp ⟨e.symm, e.symm.continuous⟩
        have hbdB : ∀ w : ClosedBall (k + 1), ‖w.1‖ = 1 → σB w ∈ Set.range (cylInX f) := fun w hw => by
          have hiff := simplexBallHomeo_boundary_iff (e.symm w)
          rw [e.apply_symm_apply w] at hiff
          obtain ⟨i, hi⟩ := hiff.mp hw
          exact hbd (e.symm w) ⟨i, by exact_mod_cast hi⟩
        let g : C(Sphere k, M.K n) :=
          ⟨fun x => (cylInX_homeo f).symm ⟨σB ⟨x.1, by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact le_of_eq (by rw [← dist_zero_right, ← Metric.mem_sphere]; exact x.2)⟩,
            hbdB _ (by rw [← dist_zero_right, ← Metric.mem_sphere]; exact x.2)⟩,
            (cylInX_homeo f).symm.continuous.comp (Continuous.subtype_mk
              (σB.continuous.comp (Continuous.subtype_mk continuous_subtype_val (fun x => by
                rw [Metric.mem_closedBall, dist_zero_right]
                exact le_of_eq (by rw [← dist_zero_right, ← Metric.mem_sphere]; exact x.2)))) _)⟩
        have hg_eq : ∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
            σB w = cylInX f (g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩) := fun w hw => by
          have h1 := (cylInX_homeo f).apply_symm_apply ⟨σB w, hbdB w hw⟩
          exact (congrArg Subtype.val h1).symm
        obtain ⟨β₀, hβ₀⟩ := stepA_extend M n hn x₀ ε hε_eq k σB g hg_eq
        obtain ⟨β, K, hβ, hK0, hK1, hKbd⟩ := stepB_dispatch M n hn x₀ ε hε_eq k σB β₀ hβ₀
        obtain ⟨G, hG0, hG1, hGbd⟩ := mappingCyl_rel_boundary_compress f σB β hβ K hK0 hK1 hKbd
        refine ⟨G.comp ⟨fun p => (p.1, e p.2), continuous_fst.prod_mk (e.continuous.comp continuous_snd)⟩,
          fun u => by change G (0, e u) = σ u; rw [hG0 (e u)]; exact congrArg σ (e.symm_apply_apply u),
          fun u => hG1 (e u),
          fun t u hu => by
            have hw : ‖(e u).1‖ = 1 := by
              rw [simplexBallHomeo_boundary_iff]; obtain ⟨i, hi⟩ := hu; exact ⟨i, by exact_mod_cast hi⟩
            change G (t, e u) = σ u
            rw [hGbd t (e u) hw]; exact congrArg σ (e.symm_apply_apply u)⟩ }
  exact cohomologyMap_injective_of_mappingCyl_pairCompress f hcomp q hq (le_refl q)

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
