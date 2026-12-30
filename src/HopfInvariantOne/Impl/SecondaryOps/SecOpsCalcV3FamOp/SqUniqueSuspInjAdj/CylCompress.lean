import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.SimplexSphere

/-!
# Mapping Cylinder Rel-Boundary Compression

Provides `mappingCyl_rel_boundary_compress`: compresses `σ : D^{k+1} → MappingCyl f` into
`range (cylInX f)` rel `∂D^{k+1}` given `β : D^{k+1} → X` matching `σ` on `∂D^{k+1}` and a
rel-boundary homotopy `cylRetract f ∘ σ ≃ f ∘ β` in `Y`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

open scoped Classical
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux

noncomputable section

def clamp01 (r : ℝ) : unitInterval :=
  ⟨max 0 (min 1 r), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

lemma continuous_clamp01 : Continuous clamp01 :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

lemma clamp01_zero {r : ℝ} (hr : r ≤ 0) : clamp01 r = 0 := by
  apply Subtype.ext; change max 0 (min 1 r) = 0
  rw [min_eq_right (by linarith), max_eq_left hr]

lemma clamp01_one {r : ℝ} (hr : 1 ≤ r) : clamp01 r = 1 := by
  apply Subtype.ext; change max 0 (min 1 r) = 1
  rw [min_eq_left hr, max_eq_right (by norm_num)]

lemma clamp01_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (clamp01 r : ℝ) = r := by
  change max 0 (min 1 r) = r; rw [min_eq_right h1, max_eq_right h0]

private def cylLerp (s t : unitInterval) : unitInterval :=
  ⟨(s : ℝ) + (1 - (s : ℝ)) * (t : ℝ), by
    have h1 := s.2.1; have h2 := s.2.2; have h3 := t.2.1; have h4 := t.2.2
    constructor <;> nlinarith⟩

private lemma continuous_cylLerp : Continuous (fun p : unitInterval × unitInterval => cylLerp p.1 p.2) :=
  Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd))) _

private def cylDeformRaw {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(((X × unitInterval) ⊕ Y) × unitInterval, MappingCyl f) :=
  ⟨(Sum.elim
      (fun p : (X × unitInterval) × unitInterval =>
        Quot.mk (CylRel f) (Sum.inl (p.1.1, cylLerp p.2 p.1.2)))
      (fun p : Y × unitInterval => Quot.mk (CylRel f) (Sum.inr p.1))) ∘
    Homeomorph.sumProdDistrib,
    (Continuous.sum_elim
      (continuous_quot_mk.comp (continuous_inl.comp
        ((continuous_fst.comp continuous_fst).prod_mk
          (continuous_cylLerp.comp (continuous_snd.prod_mk (continuous_snd.comp continuous_fst))))))
      (continuous_quot_mk.comp (continuous_inr.comp continuous_fst))).comp
      Homeomorph.sumProdDistrib.continuous⟩

private def cylDeformCurried {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(MappingCyl f, C(unitInterval, MappingCyl f)) :=
  ⟨Quot.lift (ContinuousMap.curry (cylDeformRaw f)) fun _ _ h => by
    cases h with
    | glue x =>
      ext s
      change Quot.mk (CylRel f) (Sum.inl (x, cylLerp s 1)) = Quot.mk (CylRel f) (Sum.inr (f x))
      have h1 : cylLerp s 1 = 1 := by apply Subtype.ext; change (s : ℝ) + (1 - (s : ℝ)) * 1 = 1; ring
      rw [h1]; exact Quot.sound (CylRel.glue x),
    continuous_quot_lift _ (ContinuousMap.curry (cylDeformRaw f)).continuous⟩

private def cylDeform {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(unitInterval × MappingCyl f, MappingCyl f) :=
  ⟨fun p => cylDeformCurried f p.2 p.1,
    continuous_eval.comp (((cylDeformCurried f).continuous.comp continuous_snd).prod_mk continuous_fst)⟩

private lemma cylDeform_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (z : MappingCyl f) : cylDeform f (0, z) = z := by
  refine Quot.inductionOn z ?_
  rintro (⟨x, t⟩ | y)
  · have h0 : cylLerp 0 t = t := by apply Subtype.ext; change (0 : ℝ) + (1 - 0) * (t : ℝ) = (t : ℝ); ring
    simp [cylDeform, cylDeformCurried, cylDeformRaw, Homeomorph.sumProdDistrib,
      Equiv.sumProdDistrib, h0]
  · simp [cylDeform, cylDeformCurried, cylDeformRaw, Homeomorph.sumProdDistrib]

private lemma cylDeform_one {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (z : MappingCyl f) : cylDeform f (1, z) = cylInY f (cylRetract f z) := by
  refine Quot.inductionOn z ?_
  rintro (⟨x, t⟩ | y)
  · have h1 : cylLerp 1 t = 1 := by apply Subtype.ext; change (1 : ℝ) + (1 - 1) * (t : ℝ) = 1; ring
    simp [cylDeform, cylDeformCurried, cylDeformRaw, cylInY, cylRetract,
      Homeomorph.sumProdDistrib, Equiv.sumProdDistrib, h1]
    exact Quot.sound (CylRel.glue x)
  · simp [cylDeform, cylDeformCurried, cylDeformRaw, cylInY, cylRetract, Homeomorph.sumProdDistrib]

private lemma cylDeform_cylInX {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (s : unitInterval) (x : X) :
    cylDeform f (s, cylInX f x) = Quot.mk (CylRel f) (Sum.inl (x, s)) := by
  have hs : cylLerp s 0 = s := by apply Subtype.ext; change (s : ℝ) + (1 - (s : ℝ)) * 0 = (s : ℝ); ring
  simp [cylDeform, cylDeformCurried, cylDeformRaw, cylInX, Homeomorph.sumProdDistrib,
    Equiv.sumProdDistrib, hs]

private def unitProjBall {k : ℕ} (w : ClosedBall (k + 1)) : ClosedBall (k + 1) :=
  let d : ℝ := max (1 / 2) ‖w.1‖
  ⟨(1 / d) • w.1, by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hd : 0 < d := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd),
      one_div_mul_eq_div, div_le_one hd]
    exact le_max_right _ _⟩

private lemma continuous_unitProjBall (k : ℕ) : Continuous (@unitProjBall k) := by
  refine Continuous.subtype_mk ?_ _
  have hd : Continuous (fun w : ClosedBall (k + 1) => max ((1 : ℝ) / 2) ‖w.1‖) :=
    continuous_const.max (continuous_norm.comp continuous_subtype_val)
  exact (continuous_const.div hd fun w => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))).smul
    continuous_subtype_val

private def scaleBallHalf {k : ℕ} (s : unitInterval) (w : ClosedBall (k + 1)) : ClosedBall (k + 1) :=
  let d : ℝ := max (max (1 / 2) (1 - (s : ℝ))) ‖w.1‖
  ⟨(1 / d) • w.1, by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hd : 0 < d := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd),
      one_div_mul_eq_div, div_le_one hd]
    exact le_max_right _ _⟩

private lemma continuous_scaleBallHalf (k : ℕ) :
    Continuous (fun p : unitInterval × ClosedBall (k + 1) => scaleBallHalf p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  have hd : Continuous (fun p : unitInterval × ClosedBall (k + 1) =>
      max (max ((1 : ℝ) / 2) (1 - (p.1 : ℝ))) ‖p.2.1‖) :=
    (continuous_const.max (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).max
      (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
  exact (continuous_const.div hd fun p => ne_of_gt (lt_of_lt_of_le (by norm_num)
    (le_trans (le_max_left _ _) (le_max_left _ _)))).smul (continuous_subtype_val.comp continuous_snd)

/-- Compress `σ : D^{k+1} → MappingCyl f` into `range (cylInX f)` rel `∂D^{k+1}` given
`β : D^{k+1} → X` matching `σ` on `∂D^{k+1}` and a rel-boundary homotopy `cylRetract f ∘ σ ≃ f ∘ β`. -/
theorem mappingCyl_rel_boundary_compress {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {k : ℕ}
    (σ : C(ClosedBall (k + 1), MappingCyl f)) (β : C(ClosedBall (k + 1), X))
    (hbd : ∀ w : ClosedBall (k + 1), ‖w.1‖ = 1 → σ w = cylInX f (β w))
    (K : C(unitInterval × ClosedBall (k + 1), Y))
    (hK0 : ∀ w, K (0, w) = cylRetract f (σ w))
    (hK1 : ∀ w, K (1, w) = f (β w))
    (hKbd : ∀ s w, ‖w.1‖ = 1 → K (s, w) = f (β w)) :
    ∃ G : C(unitInterval × ClosedBall (k + 1), MappingCyl f),
      (∀ w, G (0, w) = σ w) ∧
      (∀ w, G (1, w) ∈ Set.range (cylInX f)) ∧
      (∀ s w, ‖w.1‖ = 1 → G (s, w) = σ w) := by
  let τ : ℝ → unitInterval := fun t => clamp01 (min (3 * t) (3 - 3 * t))
  have hτ_cont : Continuous τ :=
    continuous_clamp01.comp ((continuous_const.mul continuous_id).min
      (continuous_const.sub (continuous_const.mul continuous_id)))
  let G0 : unitInterval × ClosedBall (k + 1) → MappingCyl f := fun p =>
    if (p.1 : ℝ) ≤ 1 / 3 then cylDeform f (clamp01 (3 * (p.1 : ℝ)), σ p.2)
    else if (p.1 : ℝ) ≤ 2 / 3 then cylInY f (K (clamp01 (3 * (p.1 : ℝ) - 1), p.2))
    else Quot.mk (CylRel f) (Sum.inl (β p.2, clamp01 (3 - 3 * (p.1 : ℝ))))
  have hG0_cont : Continuous G0 := by
    have hs : Continuous (fun p : unitInterval × ClosedBall (k + 1) => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hc1 : Continuous (fun p : unitInterval × ClosedBall (k + 1) =>
        cylDeform f (clamp01 (3 * (p.1 : ℝ)), σ p.2)) :=
      (cylDeform f).continuous.comp
        ((continuous_clamp01.comp (continuous_const.mul hs)).prod_mk (σ.continuous.comp continuous_snd))
    have hc2 : Continuous (fun p : unitInterval × ClosedBall (k + 1) =>
        cylInY f (K (clamp01 (3 * (p.1 : ℝ) - 1), p.2))) :=
      (cylInY f).continuous.comp (K.continuous.comp
        ((continuous_clamp01.comp ((continuous_const.mul hs).sub continuous_const)).prod_mk continuous_snd))
    have hc3 : Continuous (fun p : unitInterval × ClosedBall (k + 1) =>
        Quot.mk (CylRel f) (Sum.inl (β p.2, clamp01 (3 - 3 * (p.1 : ℝ))))) :=
      continuous_quot_mk.comp (continuous_inl.comp ((β.continuous.comp continuous_snd).prod_mk
        (continuous_clamp01.comp (continuous_const.sub (continuous_const.mul hs)))))
    have hc23 : Continuous (fun p : unitInterval × ClosedBall (k + 1) =>
        if (p.1 : ℝ) ≤ 2 / 3 then cylInY f (K (clamp01 (3 * (p.1 : ℝ) - 1), p.2))
        else Quot.mk (CylRel f) (Sum.inl (β p.2, clamp01 (3 - 3 * (p.1 : ℝ))))) := by
      refine Continuous.if_le hc2 hc3 hs continuous_const fun p hp => ?_
      have h1 : 3 * (p.1 : ℝ) - 1 = 1 := by linarith
      have h2 : 3 - 3 * (p.1 : ℝ) = 1 := by linarith
      rw [h1, h2, clamp01_one le_rfl, hK1]
      exact (Quot.sound (CylRel.glue (β p.2))).symm
    refine Continuous.if_le hc1 hc23 hs continuous_const fun p hp => ?_
    have hle : (p.1 : ℝ) ≤ 2 / 3 := by linarith
    rw [if_pos hle, show 3 * (p.1 : ℝ) = 1 by linarith, clamp01_one le_rfl,
      sub_self, clamp01_zero le_rfl, cylDeform_one, hK0]
  have hG0_bd : ∀ (t : unitInterval) (w : ClosedBall (k + 1)), ‖w.1‖ = 1 →
      G0 (t, w) = Quot.mk (CylRel f) (Sum.inl (β w, τ (t : ℝ))) := fun t w hw => by
    dsimp only [G0, τ]
    by_cases h1 : (t : ℝ) ≤ 1 / 3
    · rw [if_pos h1, hbd w hw, cylDeform_cylInX, min_eq_left (by linarith)]
    · rw [if_neg h1]
      by_cases h2 : (t : ℝ) ≤ 2 / 3
      · rw [if_pos h2, hKbd _ w hw]
        have hmin : 1 ≤ min (3 * (t : ℝ)) (3 - 3 * (t : ℝ)) := le_min (by linarith) (by linarith)
        rw [clamp01_one hmin]; exact (Quot.sound (CylRel.glue (β w))).symm
      · rw [if_neg h2, min_eq_right (by linarith)]
  let halfI : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let F1a : unitInterval × ClosedBall (k + 1) → MappingCyl f := fun p =>
    G0 (clamp01 (2 * (p.1 : ℝ)), scaleBallHalf p.1 p.2)
  let F1b : unitInterval × ClosedBall (k + 1) → MappingCyl f := fun p =>
    Quot.mk (CylRel f) (Sum.inl (β (unitProjBall p.2), τ (2 * (1 - ‖p.2.1‖))))
  let F1 : unitInterval × ClosedBall (k + 1) → MappingCyl f := fun p =>
    if ‖p.2.1‖ ≤ max ((1 : ℝ) / 2) (1 - (p.1 : ℝ)) then F1a p else F1b p
  let F2 : unitInterval × ClosedBall (k + 1) → MappingCyl f := fun p =>
    if ‖p.2.1‖ ≤ 1 / 2 then cylInX f (β (scaleBallHalf halfI p.2))
    else Quot.mk (CylRel f) (Sum.inl (β (unitProjBall p.2),
      clamp01 ((2 - 2 * (p.1 : ℝ)) * (τ (2 * (1 - ‖p.2.1‖)) : ℝ))))
  have hF1a : Continuous F1a :=
    hG0_cont.comp ((continuous_clamp01.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prod_mk
      (continuous_scaleBallHalf k))
  have hF1b : Continuous F1b :=
    continuous_quot_mk.comp (continuous_inl.comp
      ((β.continuous.comp ((continuous_unitProjBall k).comp continuous_snd)).prod_mk
        (hτ_cont.comp (continuous_const.mul (continuous_const.sub
          (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))))))
  have hF1 : Continuous F1 := by
    refine Continuous.if_le hF1a hF1b
      (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
      (continuous_const.max (continuous_const.sub (continuous_subtype_val.comp continuous_fst))) ?_
    intro ⟨s, w⟩ heq
    dsimp only [Function.comp_apply] at heq
    have hw_ge : (1 : ℝ) / 2 ≤ ‖w.1‖ := by rw [heq]; exact le_max_left _ _
    have hw_pos : 0 < ‖w.1‖ := lt_of_lt_of_le (by norm_num) hw_ge
    have hsc_eq : scaleBallHalf s w = unitProjBall w := by
      apply Subtype.ext; change (1 / max (max ((1 : ℝ) / 2) (1 - (s : ℝ))) ‖w.1‖) • w.1 =
        (1 / max ((1 : ℝ) / 2) ‖w.1‖) • w.1
      rw [← heq, max_self, max_eq_right hw_ge]
    have hnorm1 : ‖(scaleBallHalf s w).1‖ = 1 := by
      change ‖(1 / max (max ((1 : ℝ) / 2) (1 - (s : ℝ))) ‖w.1‖) • w.1‖ = 1
      rw [← heq, max_self, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hw_pos),
        one_div_mul_eq_div, div_self (ne_of_gt hw_pos)]
    change G0 (clamp01 (2 * (s : ℝ)), scaleBallHalf s w) =
      Quot.mk (CylRel f) (Sum.inl (β (unitProjBall w), τ (2 * (1 - ‖w.1‖))))
    rw [hG0_bd _ _ hnorm1, hsc_eq]
    congr 3
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · rw [max_eq_right (by linarith)] at heq
      have h2 : (clamp01 (2 * (s : ℝ)) : ℝ) = 2 * (s : ℝ) := clamp01_of_mem (by linarith [s.2.1]) (by linarith)
      rw [h2, heq]; ring_nf
    · rw [max_eq_left (by linarith)] at heq
      rw [clamp01_one (by linarith), heq]
      change τ 1 = τ (2 * (1 - (1 / 2 : ℝ)))
      norm_num
  have hF2 : Continuous F2 := by
    have hF2a : Continuous (fun p : unitInterval × ClosedBall (k + 1) =>
        cylInX f (β (scaleBallHalf halfI p.2))) :=
      (cylInX f).continuous.comp (β.continuous.comp
        ((continuous_scaleBallHalf k).comp (continuous_const.prod_mk continuous_snd)))
    have hF2b : Continuous (fun p : unitInterval × ClosedBall (k + 1) =>
        Quot.mk (CylRel f) (Sum.inl (β (unitProjBall p.2),
          clamp01 ((2 - 2 * (p.1 : ℝ)) * (τ (2 * (1 - ‖p.2.1‖)) : ℝ))))) :=
      continuous_quot_mk.comp (continuous_inl.comp
        ((β.continuous.comp ((continuous_unitProjBall k).comp continuous_snd)).prod_mk
          (continuous_clamp01.comp
            ((continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
              (continuous_subtype_val.comp (hτ_cont.comp (continuous_const.mul (continuous_const.sub
                (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))))))))))
    refine Continuous.if_le hF2a hF2b
      (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const ?_
    intro ⟨s, w⟩ hw
    dsimp only [Function.comp_apply] at hw
    have hsc : scaleBallHalf halfI w = unitProjBall w := by
      apply Subtype.ext; change (1 / max (max ((1 : ℝ) / 2) (1 - ((1 : ℝ) / 2))) ‖w.1‖) • w.1 =
        (1 / max ((1 : ℝ) / 2) ‖w.1‖) • w.1
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, max_self]
    have hτ1 : τ (2 * (1 - ‖w.1‖)) = 0 := by
      rw [hw]; dsimp only [τ]; exact clamp01_zero (by norm_num)
    rw [hsc, hτ1, Set.Icc.coe_zero, mul_zero, clamp01_zero le_rfl]; rfl
  have hG_cont : Continuous (fun p : unitInterval × ClosedBall (k + 1) =>
      if (p.1 : ℝ) ≤ 1 / 2 then F1 p else F2 p) := by
    refine Continuous.if_le hF1 hF2 (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    intro ⟨s, w⟩ hs
    dsimp only [Function.comp_apply] at hs
    have hs_eq : s = halfI := Subtype.ext hs
    have hm : max ((1 : ℝ) / 2) (1 - (s : ℝ)) = 1 / 2 := by rw [hs]; norm_num
    change (if ‖w.1‖ ≤ max ((1 : ℝ) / 2) (1 - (s : ℝ)) then F1a (s, w) else F1b (s, w)) = F2 (s, w)
    rw [hm]; dsimp only [F2]
    by_cases hw : ‖w.1‖ ≤ 1 / 2
    · rw [if_pos hw, if_pos hw]; dsimp only [F1a]
      rw [hs_eq, show clamp01 (2 * (halfI : ℝ)) = 1 by exact clamp01_one (by norm_num)]
      dsimp only [G0]
      rw [if_neg (by norm_num), if_neg (by norm_num), show (3 - 3 * ((1 : unitInterval) : ℝ)) = 0 by simp,
        clamp01_zero le_rfl]; rfl
    · rw [if_neg hw, if_neg hw]; dsimp only [F1b]
      rw [show (2 - 2 * (s : ℝ)) = 1 by linarith, one_mul]
      congr 3; apply Subtype.ext; exact (clamp01_of_mem (τ _).2.1 (τ _).2.2).symm
  refine ⟨⟨_, hG_cont⟩, ?_, ?_, ?_⟩
  · intro w
    change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then F1 (0, w) else F2 (0, w)) = σ w
    rw [if_pos (by norm_num)]; dsimp only [F1]
    have hm : max ((1 : ℝ) / 2) (1 - ((0 : unitInterval) : ℝ)) = 1 := by norm_num
    rw [if_pos (by rw [hm]; exact norm_le_one_closedBall w)]; dsimp only [F1a]
    have hsc : scaleBallHalf 0 w = w := by
      apply Subtype.ext; change (1 / max (max ((1 : ℝ) / 2) (1 - ((0 : unitInterval) : ℝ))) ‖w.1‖) • w.1 = w.1
      rw [hm, max_eq_left (norm_le_one_closedBall w), div_one, one_smul]
    rw [hsc, show clamp01 (2 * ((0 : unitInterval) : ℝ)) = 0 by exact clamp01_zero (by norm_num)]
    dsimp only [G0]; rw [if_pos (by norm_num), show clamp01 (3 * ((0 : unitInterval) : ℝ)) = 0 by
      exact clamp01_zero (by norm_num), cylDeform_zero]
  · intro w
    change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then F1 (1, w) else F2 (1, w)) ∈ Set.range (cylInX f)
    rw [if_neg (by norm_num)]; dsimp only [F2]
    by_cases hw : ‖w.1‖ ≤ 1 / 2
    · rw [if_pos hw]; exact ⟨_, rfl⟩
    · rw [if_neg hw, show (2 - 2 * ((1 : unitInterval) : ℝ)) * _ = 0 by simp, clamp01_zero le_rfl]
      exact ⟨β (unitProjBall w), rfl⟩
  · intro s w hw
    have hup : unitProjBall w = w := by
      apply Subtype.ext; change (1 / max ((1 : ℝ) / 2) ‖w.1‖) • w.1 = w.1
      rw [hw, max_eq_right (by norm_num), div_one, one_smul]
    have hτ0 : τ (2 * (1 - ‖w.1‖)) = 0 := by rw [hw]; dsimp only [τ]; exact clamp01_zero (by norm_num)
    change (if (s : ℝ) ≤ 1 / 2 then F1 (s, w) else F2 (s, w)) = σ w
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · rw [if_pos hs]; dsimp only [F1]
      by_cases hle : ‖w.1‖ ≤ max ((1 : ℝ) / 2) (1 - (s : ℝ))
      · rw [if_pos hle]; dsimp only [F1a]
        have hs_eq : s = 0 := Subtype.ext (by
          have hs0 := s.2.1; rw [max_eq_right (by linarith), hw] at hle; rw [Set.Icc.coe_zero]; linarith)
        rw [hs_eq]
        have hsc : scaleBallHalf 0 w = w := by
          apply Subtype.ext; change (1 / max (max ((1 : ℝ) / 2) (1 - ((0 : unitInterval) : ℝ))) ‖w.1‖) • w.1 = w.1
          rw [show max ((1 : ℝ) / 2) (1 - ((0 : unitInterval) : ℝ)) = 1 by norm_num,
            max_eq_left (norm_le_one_closedBall w), div_one, one_smul]
        rw [hsc, show clamp01 (2 * ((0 : unitInterval) : ℝ)) = 0 by exact clamp01_zero (by norm_num)]
        dsimp only [G0]; rw [if_pos (by norm_num), show clamp01 (3 * ((0 : unitInterval) : ℝ)) = 0 by
          exact clamp01_zero (by norm_num), cylDeform_zero]
      · rw [if_neg hle]; dsimp only [F1b]; rw [hup, hτ0, hbd w hw]; rfl
    · rw [if_neg hs]; dsimp only [F2]
      rw [if_neg (by linarith), hup, hτ0, Set.Icc.coe_zero, mul_zero, clamp01_zero le_rfl, hbd w hw]; rfl

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
