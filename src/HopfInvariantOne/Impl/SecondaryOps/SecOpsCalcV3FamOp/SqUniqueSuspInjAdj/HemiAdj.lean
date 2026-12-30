import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.CylCompress

/-!
# Hemisphere Gluing and Path-Fiber Suspension Adjunction

Provides:
- `glueHemispheres` and `hemisphere_rel_boundary_homotopy`
- `pathFiberAdj` and `sphere_pathFiber_nullhomotopic_of_adj_nullhomotopic`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

open scoped Classical
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber

noncomputable section

/-- Project `Sphere (k + 1)` onto its first `k + 1` coordinates in `ClosedBall (k + 1)`. -/
def sphereToBall {k : ℕ} (x : Sphere (k + 1)) : ClosedBall (k + 1) :=
  ⟨(EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm (fun i => x.1 i.castSucc), by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsum := (mem_sphere_iff_sum_sq x.1).mp x.2
    rw [Fin.sum_univ_castSucc] at hsum
    have hnsq := sum_sq_eq_norm_sq ((EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm (fun i => x.1 i.castSucc))
    simp only [euclid_symm_apply] at hnsq
    nlinarith [sq_nonneg (x.1 (Fin.last (k + 1))), norm_nonneg
      ((EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm (fun i => x.1 i.castSucc))]⟩

lemma continuous_sphereToBall (k : ℕ) : Continuous (@sphereToBall k) :=
  Continuous.subtype_mk ((EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm.continuous.comp
    (continuous_pi fun i => (EuclideanSpace.proj i.castSucc).continuous.comp continuous_subtype_val)) _

/-- Glue two maps `D₁, D₂ : D^{k+1} → Y` agreeing on `∂D^{k+1}` into `S^{k+1} → Y`. -/
def glueHemispheres {k : ℕ} {Y : Type} [TopologicalSpace Y]
    (D₁ D₂ : C(ClosedBall (k + 1), Y))
    (hbd : ∀ w : ClosedBall (k + 1), ‖w.1‖ = 1 → D₁ w = D₂ w) :
    C(Sphere (k + 1), Y) where
  toFun x := if 0 ≤ x.1 (Fin.last (k + 1)) then D₁ (sphereToBall x) else D₂ (sphereToBall x)
  continuous_toFun := by
    refine Continuous.if_le (D₁.continuous.comp (continuous_sphereToBall k))
      (D₂.continuous.comp (continuous_sphereToBall k)) continuous_const
      ((EuclideanSpace.proj (Fin.last (k + 1))).continuous.comp continuous_subtype_val) ?_
    intro x hx
    have hnorm : ‖(sphereToBall x).1‖ = 1 := by
      have hsum := (mem_sphere_iff_sum_sq x.1).mp x.2
      rw [Fin.sum_univ_castSucc, ← hx] at hsum
      have hnsq := sum_sq_eq_norm_sq (sphereToBall x).1
      have hterm : ∀ i : Fin (k + 1), (sphereToBall x).1 i = x.1 i.castSucc := fun _ => rfl
      simp_rw [hterm] at hnsq
      nlinarith [norm_nonneg (sphereToBall x).1]
    exact hbd (sphereToBall x) hnorm

private def embedHemi {k : ℕ} (s : unitInterval) (w : ClosedBall (k + 1)) : ClosedBall (k + 2) :=
  ⟨(EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm (fun i =>
    if hi : i.val < k + 1 then w.1 ⟨i.val, hi⟩
    else (1 - 2 * (s : ℝ)) * Real.sqrt (1 - ‖w.1‖ ^ 2)), by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hw : ‖w.1‖ ≤ 1 := norm_le_one_closedBall w
    have hrad : 0 ≤ 1 - ‖w.1‖ ^ 2 := by nlinarith [norm_nonneg w.1]
    have hs : (1 - 2 * (s : ℝ)) ^ 2 ≤ 1 := by nlinarith [s.2.1, s.2.2]
    set v : EuclideanSpace ℝ (Fin (k + 2)) :=
      (EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm (fun i =>
        if hi : i.val < k + 1 then w.1 ⟨i.val, hi⟩
        else (1 - 2 * (s : ℝ)) * Real.sqrt (1 - ‖w.1‖ ^ 2))
    have hsum : ∑ i : Fin (k + 2), (v i) ^ 2 =
        ‖w.1‖ ^ 2 + (1 - 2 * (s : ℝ)) ^ 2 * (1 - ‖w.1‖ ^ 2) := by
      rw [Fin.sum_univ_castSucc]
      have h1 : ∑ i : Fin (k + 1), (v i.castSucc) ^ 2 = ‖w.1‖ ^ 2 := by
        rw [← sum_sq_eq_norm_sq]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [v, euclid_symm_apply, Fin.coe_castSucc, i.isLt]
      have h2 : (v (Fin.last (k + 1))) ^ 2 = (1 - 2 * (s : ℝ)) ^ 2 * (1 - ‖w.1‖ ^ 2) := by
        simp only [v, euclid_symm_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_pow,
          Real.sq_sqrt hrad]
      rw [h1, h2]
    have hnsq := sum_sq_eq_norm_sq v
    nlinarith [norm_nonneg v]⟩

private lemma continuous_embedHemi (k : ℕ) :
    Continuous (fun p : unitInterval × ClosedBall (k + 1) => embedHemi p.1 p.2) := by
  refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm.continuous.comp
    (continuous_pi fun i => ?_)) _
  by_cases hi : i.val < k + 1
  · simp only [hi, ↓reduceDIte]
    exact (EuclideanSpace.proj (⟨i.val, hi⟩ : Fin (k + 1))).continuous.comp
      (continuous_subtype_val.comp continuous_snd)
  · simp only [hi, ↓reduceDIte]
    exact (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
      (Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).pow 2)))

private lemma norm_embedHemi_sq {k : ℕ} (s : unitInterval) (w : ClosedBall (k + 1)) :
    ‖(embedHemi s w).1‖ ^ 2 = ‖w.1‖ ^ 2 + (1 - 2 * (s : ℝ)) ^ 2 * (1 - ‖w.1‖ ^ 2) := by
  rw [← sum_sq_eq_norm_sq, Fin.sum_univ_castSucc]
  have hrad : 0 ≤ 1 - ‖w.1‖ ^ 2 := by nlinarith [norm_le_one_closedBall w, norm_nonneg w.1]
  have h1 : ∑ i : Fin (k + 1), ((embedHemi s w).1 i.castSucc) ^ 2 = ‖w.1‖ ^ 2 := by
    rw [← sum_sq_eq_norm_sq]; refine Finset.sum_congr rfl fun i _ => ?_
    simp [embedHemi, euclid_symm_apply, Fin.coe_castSucc, i.isLt]
  have h2 : ((embedHemi s w).1 (Fin.last (k + 1))) ^ 2 = (1 - 2 * (s : ℝ)) ^ 2 * (1 - ‖w.1‖ ^ 2) := by
    simp only [embedHemi, euclid_symm_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_pow,
      Real.sq_sqrt hrad]
  rw [h1, h2]

/-- A free nullhomotopy of `glueHemispheres D₁ D₂ hbd` yields a rel-boundary homotopy `D₁ ≃ D₂`. -/
theorem hemisphere_rel_boundary_homotopy {k : ℕ} {Y : Type} [TopologicalSpace Y]
    (D₁ D₂ : C(ClosedBall (k + 1), Y))
    (hbd : ∀ w : ClosedBall (k + 1), ‖w.1‖ = 1 → D₁ w = D₂ w)
    (hnull : ∃ c : Y, ContinuousMap.Homotopic (glueHemispheres D₁ D₂ hbd)
      (ContinuousMap.const (Sphere (k + 1)) c)) :
    ∃ K : C(unitInterval × ClosedBall (k + 1), Y),
      (∀ w, K (0, w) = D₁ w) ∧ (∀ w, K (1, w) = D₂ w) ∧
      (∀ s w, ‖w.1‖ = 1 → K (s, w) = D₂ w) := by
  obtain ⟨c, ⟨H⟩⟩ := hnull
  let radialSphere : ClosedBall (k + 2) → Sphere (k + 1) := fun v =>
    if hv : ‖v.1‖ = 0 then northPole (k + 1)
    else ⟨(1 / ‖v.1‖) • v.1, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr (lt_of_le_of_ne (norm_nonneg v.1) (Ne.symm hv))),
        one_div_mul_eq_div, div_self hv]⟩
  let F : ClosedBall (k + 2) → Y := fun v =>
    if ‖v.1‖ ≤ 1 / 2 then c else H (clamp01 (2 - 2 * ‖v.1‖), radialSphere v)
  have hF_cont : Continuous F := by
    refine continuous_piecewise_le (continuous_norm.comp continuous_subtype_val) continuous_const
      continuous_const.continuousOn ?_ ?_
    · have hrad : ContinuousOn radialSphere {v : ClosedBall (k + 2) | (1 : ℝ) / 2 ≤ ‖v.1‖} := by
        rw [continuousOn_iff_continuous_restrict]
        refine Continuous.subtype_mk ?_ _
        change Continuous (fun p : {v : ClosedBall (k + 2) // (1 : ℝ) / 2 ≤ ‖v.1‖} => (radialSphere p.1).1)
        have heq : (fun p : {v : ClosedBall (k + 2) // (1 : ℝ) / 2 ≤ ‖v.1‖} => (radialSphere p.1).1) =
            (fun p => (1 / ‖p.1.1‖) • p.1.1) := by
          ext p; dsimp only [radialSphere]
          rw [dif_neg (by have := p.2; change (1 : ℝ) / 2 ≤ ‖p.1.1‖ at this; linarith)]
        rw [heq]
        exact (continuous_const.div (continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val))
          fun p => by
            change ‖p.1.1‖ ≠ 0
            have := p.2; change (1 : ℝ) / 2 ≤ ‖p.1.1‖ at this; linarith).smul
          (continuous_subtype_val.comp continuous_subtype_val)
      have harg : ContinuousOn (fun v : ClosedBall (k + 2) =>
          (clamp01 (2 - 2 * ‖v.1‖), radialSphere v)) {v | (1 : ℝ) / 2 ≤ ‖v.1‖} :=
        (continuous_clamp01.comp (continuous_const.sub
          (continuous_const.mul (continuous_norm.comp continuous_subtype_val)))).continuousOn.prod hrad
      exact H.continuous.comp_continuousOn harg
    · intro v hv; dsimp only [Function.comp_apply] at hv
      rw [show 2 - 2 * ‖v.1‖ = 1 by linarith, clamp01_one le_rfl, H.apply_one]; rfl
  have hF_sphere : ∀ (v : ClosedBall (k + 2)) (hv : ‖v.1‖ = 1),
      F v = glueHemispheres D₁ D₂ hbd ⟨v.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hv⟩ := by
    intro v hv
    dsimp only [F]; rw [if_neg (by linarith), show 2 - 2 * ‖v.1‖ = 0 by linarith,
      clamp01_zero le_rfl, H.apply_zero]
    congr 1; apply Subtype.ext; dsimp only [radialSphere]
    rw [dif_neg (by linarith)]; simp [hv]
  refine ⟨⟨fun p => F (embedHemi p.1 p.2), hF_cont.comp (continuous_embedHemi k)⟩, ?_, ?_, ?_⟩
  · intro w
    have hn1 : ‖(embedHemi 0 w).1‖ = 1 := by
      have hsq := norm_embedHemi_sq 0 w
      rw [Set.Icc.coe_zero] at hsq; nlinarith [norm_nonneg (embedHemi 0 w).1]
    change F (embedHemi 0 w) = D₁ w
    rw [hF_sphere _ hn1]
    dsimp only [glueHemispheres, ContinuousMap.coe_mk]
    have hlast : (0 : ℝ) ≤ (embedHemi 0 w).1 (Fin.last (k + 1)) := by
      simp only [embedHemi, euclid_symm_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
        Set.Icc.coe_zero, mul_zero, sub_zero, one_mul]
      exact Real.sqrt_nonneg _
    rw [if_pos hlast]
    congr 1; apply Subtype.ext; ext i
    simp [sphereToBall, embedHemi, euclid_symm_apply, Fin.coe_castSucc, i.isLt]
  · intro w
    have hn1 : ‖(embedHemi 1 w).1‖ = 1 := by
      have hsq := norm_embedHemi_sq 1 w
      rw [Set.Icc.coe_one] at hsq; nlinarith [norm_nonneg (embedHemi 1 w).1]
    change F (embedHemi 1 w) = D₂ w
    rw [hF_sphere _ hn1]
    dsimp only [glueHemispheres, ContinuousMap.coe_mk]
    have hsb : sphereToBall ⟨(embedHemi 1 w).1, by rw [Metric.mem_sphere, dist_zero_right]; exact hn1⟩ = w := by
      apply Subtype.ext; ext i
      simp [sphereToBall, embedHemi, euclid_symm_apply, Fin.coe_castSucc, i.isLt]
    rw [hsb]
    by_cases hw1 : ‖w.1‖ = 1
    · split_ifs; exact hbd w hw1; rfl
    · have hlt : (embedHemi 1 w).1 (Fin.last (k + 1)) < 0 := by
        simp only [embedHemi, euclid_symm_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
          Set.Icc.coe_one]
        have hlt1 : ‖w.1‖ < 1 := lt_of_le_of_ne (norm_le_one_closedBall w) hw1
        have hpos : 0 < Real.sqrt (1 - ‖w.1‖ ^ 2) :=
          Real.sqrt_pos.mpr (by nlinarith [norm_nonneg w.1])
        linarith
      rw [if_neg (not_le.mpr hlt)]
  · intro s w hw
    have hn1 : ‖(embedHemi s w).1‖ = 1 := by
      have hsq := norm_embedHemi_sq s w; rw [hw] at hsq; nlinarith [norm_nonneg (embedHemi s w).1]
    change F (embedHemi s w) = D₂ w
    rw [hF_sphere _ hn1]
    dsimp only [glueHemispheres, ContinuousMap.coe_mk]
    have hsb : sphereToBall ⟨(embedHemi s w).1, by rw [Metric.mem_sphere, dist_zero_right]; exact hn1⟩ = w := by
      apply Subtype.ext; ext i
      simp [sphereToBall, embedHemi, euclid_symm_apply, Fin.coe_castSucc, i.isLt]
    rw [hsb]
    split_ifs; exact hbd w hw; rfl

/-- Suspension adjoint `S^{k+1} → B` of a map `Φ : S^k → PathFiber B b₀ b₁`. -/
def pathFiberAdj {k : ℕ} {B : Type} [TopologicalSpace B] {b₀ b₁ : B}
    (Φ : C(Sphere k, PathFiber B b₀ b₁)) : C(Sphere (k + 1), B) :=
  let F : C(Suspension (Sphere k), B) :=
    ⟨Quot.lift (fun p : Sphere k × unitInterval => (Φ p.1).1.1 p.2) (fun _ _ h => by
      cases h with
      | zero x x' => exact ((Φ x).1.2).trans ((Φ x').1.2).symm
      | one x x' => exact ((Φ x).2).trans ((Φ x').2).symm),
      continuous_quot_lift _ (continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_subtype_val.comp (Φ.continuous.comp continuous_fst))).prod_mk
          continuous_snd))⟩
  F.comp ⟨(suspSphereHomeo k).symm, (suspSphereHomeo k).symm.continuous⟩

/-- If `pathFiberAdj Φ : S^{k+1} → B` is nullhomotopic, then `Φ : S^k → PathFiber B b₀ b₁` is nullhomotopic. -/
theorem sphere_pathFiber_nullhomotopic_of_adj_nullhomotopic
    {k : ℕ} {B : Type} [TopologicalSpace B] {b₀ b₁ : B}
    (Φ : C(Sphere k, PathFiber B b₀ b₁))
    (hnull : ∃ c : B, ContinuousMap.Homotopic (pathFiberAdj Φ) (ContinuousMap.const (Sphere (k + 1)) c)) :
    ∃ c' : PathFiber B b₀ b₁, ContinuousMap.Homotopic Φ (ContinuousMap.const (Sphere k) c') := by
  obtain ⟨c, ⟨H'⟩⟩ := hnull
  let e := suspSphereHomeo k
  let F : C(Suspension (Sphere k), B) :=
    ⟨Quot.lift (fun p : Sphere k × unitInterval => (Φ p.1).1.1 p.2) (fun _ _ h => by
      cases h with
      | zero x x' => exact ((Φ x).1.2).trans ((Φ x').1.2).symm
      | one x x' => exact ((Φ x).2).trans ((Φ x').2).symm),
      continuous_quot_lift _ (continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_subtype_val.comp (Φ.continuous.comp continuous_fst))).prod_mk
          continuous_snd))⟩
  let H : ContinuousMap.Homotopy F (ContinuousMap.const (Suspension (Sphere k)) c) :=
    { toFun := fun p => H' (p.1, e p.2)
      continuous_toFun := H'.continuous.comp (continuous_fst.prod_mk (e.continuous.comp continuous_snd))
      map_zero_left := fun z => by
        change H' (0, e z) = F z; rw [H'.apply_zero]
        change F (e.symm (e z)) = F z; rw [e.symm_apply_apply z]
      map_one_left := fun z => by change H' (1, e z) = c; rw [H'.apply_one]; rfl }
  let x₀ : Sphere k := sphereBasepoint k
  let p₀ : unitInterval → B := fun s => H (s, Quot.mk (SuspRel (X := Sphere k)) (x₀, 0))
  let p₁ : unitInterval → B := fun s => H (s, Quot.mk (SuspRel (X := Sphere k)) (x₀, 1))
  have hp₀_cont : Continuous p₀ := H.continuous.comp (continuous_id.prod_mk continuous_const)
  have hp₁_cont : Continuous p₁ := H.continuous.comp (continuous_id.prod_mk continuous_const)
  have hp₀_zero : p₀ 0 = b₀ := by
    change H (0, Quot.mk (SuspRel (X := Sphere k)) (x₀, 0)) = b₀; rw [H.apply_zero]; exact (Φ x₀).1.2
  have hp₁_zero : p₁ 0 = b₁ := by
    change H (0, Quot.mk (SuspRel (X := Sphere k)) (x₀, 1)) = b₁; rw [H.apply_zero]; exact (Φ x₀).2
  have hH_south : ∀ (s : unitInterval) (x : Sphere k),
      H (s, Quot.mk (SuspRel (X := Sphere k)) (x, 0)) = p₀ s := fun s x => by
    change H (s, Quot.mk (SuspRel (X := Sphere k)) (x, 0)) = H (s, Quot.mk (SuspRel (X := Sphere k)) (x₀, 0))
    rw [Quot.sound (SuspRel.zero x x₀)]
  have hH_north : ∀ (s : unitInterval) (x : Sphere k),
      H (s, Quot.mk (SuspRel (X := Sphere k)) (x, 1)) = p₁ s := fun s x => by
    change H (s, Quot.mk (SuspRel (X := Sphere k)) (x, 1)) = H (s, Quot.mk (SuspRel (X := Sphere k)) (x₀, 1))
    rw [Quot.sound (SuspRel.one x x₀)]
  let pieceFun : (unitInterval × Sphere k) × unitInterval → B := fun q =>
    if (q.2 : ℝ) ≤ 1 / 3 then p₀ (clamp01 ((q.1.1 : ℝ) * (3 * (q.2 : ℝ))))
    else if (q.2 : ℝ) ≤ 2 / 3 then
      H (q.1.1, Quot.mk (SuspRel (X := Sphere k)) (q.1.2, clamp01 (3 * (q.2 : ℝ) - 1)))
    else p₁ (clamp01 ((q.1.1 : ℝ) * (3 - 3 * (q.2 : ℝ))))
  have hpiece_cont : Continuous pieceFun := by
    have hs : Continuous (fun q : (unitInterval × Sphere k) × unitInterval => (q.1.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have hu : Continuous (fun q : (unitInterval × Sphere k) × unitInterval => (q.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hc1 : Continuous (fun q : (unitInterval × Sphere k) × unitInterval =>
        p₀ (clamp01 ((q.1.1 : ℝ) * (3 * (q.2 : ℝ))))) :=
      hp₀_cont.comp (continuous_clamp01.comp (hs.mul (continuous_const.mul hu)))
    have hc2 : Continuous (fun q : (unitInterval × Sphere k) × unitInterval =>
        H (q.1.1, Quot.mk (SuspRel (X := Sphere k)) (q.1.2, clamp01 (3 * (q.2 : ℝ) - 1)))) :=
      H.continuous.comp ((continuous_fst.comp continuous_fst).prod_mk
        (continuous_quot_mk.comp ((continuous_snd.comp continuous_fst).prod_mk
          (continuous_clamp01.comp ((continuous_const.mul hu).sub continuous_const)))))
    have hc3 : Continuous (fun q : (unitInterval × Sphere k) × unitInterval =>
        p₁ (clamp01 ((q.1.1 : ℝ) * (3 - 3 * (q.2 : ℝ))))) :=
      hp₁_cont.comp (continuous_clamp01.comp
        (hs.mul (continuous_const.sub (continuous_const.mul hu))))
    have hc23 : Continuous (fun q : (unitInterval × Sphere k) × unitInterval =>
        if (q.2 : ℝ) ≤ 2 / 3 then
          H (q.1.1, Quot.mk (SuspRel (X := Sphere k)) (q.1.2, clamp01 (3 * (q.2 : ℝ) - 1)))
        else p₁ (clamp01 ((q.1.1 : ℝ) * (3 - 3 * (q.2 : ℝ))))) := by
      refine Continuous.if_le hc2 hc3 hu continuous_const fun q hq => ?_
      rw [show 3 * (q.2 : ℝ) - 1 = 1 by linarith, clamp01_one le_rfl, hH_north,
        show (q.1.1 : ℝ) * (3 - 3 * (q.2 : ℝ)) = (q.1.1 : ℝ) by rw [hq]; ring]
      congr 1; apply Subtype.ext; exact (clamp01_of_mem q.1.1.2.1 q.1.1.2.2).symm
    refine Continuous.if_le hc1 hc23 hu continuous_const fun q hq => ?_
    rw [if_pos (by linarith), show (q.1.1 : ℝ) * (3 * (q.2 : ℝ)) = (q.1.1 : ℝ) by rw [hq]; ring,
      show 3 * (q.2 : ℝ) - 1 = 0 by linarith, clamp01_zero le_rfl, hH_south]
    congr 1; apply Subtype.ext; exact clamp01_of_mem q.1.1.2.1 q.1.1.2.2
  let pieceMap : unitInterval × Sphere k → PathFiber B b₀ b₁ := fun p =>
    ⟨⟨⟨fun u => pieceFun (p, u), hpiece_cont.comp (continuous_const.prod_mk continuous_id)⟩, by
      change pieceFun (p, 0) = b₀; dsimp only [pieceFun]
      rw [if_pos (by norm_num), Set.Icc.coe_zero, mul_zero, mul_zero, clamp01_zero le_rfl, hp₀_zero]⟩,
     by
      change pieceFun (p, 1) = b₁; dsimp only [pieceFun]
      rw [if_neg (by norm_num), if_neg (by norm_num), Set.Icc.coe_one,
        show (p.1 : ℝ) * (3 - 3 * (1 : ℝ)) = 0 by ring, clamp01_zero le_rfl, hp₁_zero]⟩
  have hpieceMap_cont : Continuous pieceMap :=
    Continuous.subtype_mk (Continuous.subtype_mk
      (ContinuousMap.curry (⟨pieceFun, hpiece_cont⟩ : C((unitInterval × Sphere k) × unitInterval, B))).continuous _) _
  let reparam : C(Sphere k, PathFiber B b₀ b₁) :=
    ⟨fun x => pieceMap (0, x), hpieceMap_cont.comp (continuous_const.prod_mk continuous_id)⟩
  let h1 : ContinuousMap.Homotopy Φ reparam :=
    { toFun := fun p =>
        ⟨⟨⟨fun u => (Φ p.2).1.1 (clamp01 ((1 - (p.1 : ℝ)) * (u : ℝ) + (p.1 : ℝ) * (3 * (u : ℝ) - 1))),
          (Φ p.2).1.1.continuous.comp (continuous_clamp01.comp
            ((continuous_const.mul continuous_subtype_val).add
              (continuous_const.mul ((continuous_const.mul continuous_subtype_val).sub continuous_const))))⟩,
          by
            change (Φ p.2).1.1 (clamp01 ((1 - (p.1 : ℝ)) * 0 + (p.1 : ℝ) * (3 * 0 - 1))) = b₀
            rw [clamp01_zero (by linarith [p.1.2.1])]; exact (Φ p.2).1.2⟩,
         by
          change (Φ p.2).1.1 (clamp01 ((1 - (p.1 : ℝ)) * 1 + (p.1 : ℝ) * (3 * 1 - 1))) = b₁
          rw [clamp01_one (by linarith [p.1.2.1])]; exact (Φ p.2).2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        let G : C((unitInterval × Sphere k) × unitInterval, B) :=
          ⟨fun q => (Φ q.1.2).1.1 (clamp01 ((1 - (q.1.1 : ℝ)) * (q.2 : ℝ) + (q.1.1 : ℝ) * (3 * (q.2 : ℝ) - 1))),
            continuous_eval.comp
              ((continuous_subtype_val.comp (continuous_subtype_val.comp
                (Φ.continuous.comp (continuous_snd.comp continuous_fst)))).prod_mk
                (continuous_clamp01.comp
                  (((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
                    (continuous_subtype_val.comp continuous_snd)).add
                    ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
                      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)))))⟩
        exact (ContinuousMap.curry G).continuous
      map_zero_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; ext u
        change (Φ x).1.1 (clamp01 ((1 - (0 : ℝ)) * (u : ℝ) + 0 * (3 * (u : ℝ) - 1))) = (Φ x).1.1 u
        congr 1; apply Subtype.ext; rw [show (1 - (0 : ℝ)) * (u : ℝ) + 0 * (3 * (u : ℝ) - 1) = (u : ℝ) by ring]
        exact clamp01_of_mem u.2.1 u.2.2
      map_one_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; ext u
        change (Φ x).1.1 (clamp01 ((1 - (1 : ℝ)) * (u : ℝ) + 1 * (3 * (u : ℝ) - 1))) = pieceFun ((0, x), u)
        rw [show (1 - (1 : ℝ)) * (u : ℝ) + 1 * (3 * (u : ℝ) - 1) = 3 * (u : ℝ) - 1 by ring]
        dsimp only [pieceFun]
        by_cases hu1 : (u : ℝ) ≤ 1 / 3
        · rw [if_pos hu1, Set.Icc.coe_zero, zero_mul, clamp01_zero le_rfl, hp₀_zero,
            clamp01_zero (by linarith), (Φ x).1.2]
        · rw [if_neg hu1]
          by_cases hu2 : (u : ℝ) ≤ 2 / 3
          · rw [if_pos hu2, H.apply_zero]; rfl
          · rw [if_neg hu2, Set.Icc.coe_zero, zero_mul, clamp01_zero le_rfl, hp₁_zero,
              clamp01_one (by linarith), (Φ x).2] }
  let c' : PathFiber B b₀ b₁ := pieceMap (1, x₀)
  let h2 : ContinuousMap.Homotopy reparam (ContinuousMap.const (Sphere k) c') :=
    { toFun := pieceMap
      continuous_toFun := hpieceMap_cont
      map_zero_left := fun _ => rfl
      map_one_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; ext u
        change pieceFun ((1, x), u) = pieceFun ((1, x₀), u)
        dsimp only [pieceFun]
        by_cases hu1 : (u : ℝ) ≤ 1 / 3
        · rw [if_pos hu1, if_pos hu1]
        · rw [if_neg hu1, if_neg hu1]
          by_cases hu2 : (u : ℝ) ≤ 2 / 3
          · rw [if_pos hu2, if_pos hu2, H.apply_one, H.apply_one]; rfl
          · rw [if_neg hu2, if_neg hu2] }
  exact ⟨c', ContinuousMap.Homotopic.trans ⟨h1⟩ ⟨h2⟩⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
