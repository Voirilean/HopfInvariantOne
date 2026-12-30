import Mathlib.Analysis.SpecialFunctions.Sqrt
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux

/-!
# Path-Connectedness of `PathFiber B b₀ b₁` for `1`-Connected `B`

If every two continuous maps `Sphere 1 → B` are homotopic and `PathFiber B b₀ b₁` is nonempty,
then `PathFiber B b₀ b₁` is path-connected.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux

noncomputable section

private def clampI (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

private lemma continuous_clampI : Continuous clampI :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private lemma clampI_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (clampI x : ℝ) = x := by
  simp [clampI, min_eq_right h1, max_eq_right h0]

private lemma clampI_of_le_zero {x : ℝ} (h : x ≤ 0) : clampI x = 0 := by
  apply Subtype.ext
  have hle : min 1 x ≤ 0 := le_trans (min_le_right 1 x) h
  simp [clampI, max_eq_left hle]

private lemma clampI_of_one_le {x : ℝ} (h : 1 ≤ x) : clampI x = 1 := by
  apply Subtype.ext
  simp [clampI, min_eq_left h]

private lemma sphere1_sq_sum (z : Sphere 1) :
    (z.1 0) ^ 2 + (z.1 1) ^ 2 = 1 := by
  have hnorm : ‖z.1‖ = 1 := by
    have hz := z.2
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact hz
  have hsq : ‖z.1‖ ^ 2 = ∑ i : Fin 2, ‖z.1 i‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 2 => ℝ) z.1
  rw [hnorm, one_pow, Fin.sum_univ_two] at hsq
  simpa [Real.norm_eq_abs, sq_abs] using hsq.symm

private lemma sphere1_abs_coord0_le_one (z : Sphere 1) : |z.1 0| ≤ 1 := by
  have h := sphere1_sq_sum z
  have hle : (z.1 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z.1 1)]
  exact (sq_le_one_iff_abs_le_one (z.1 0)).mp hle

private def sphere1Param (z : Sphere 1) : unitInterval :=
  ⟨(1 - z.1 0) / 2, by
    have h := (abs_le.mp (sphere1_abs_coord0_le_one z)).2
    linarith, by
    have h := (abs_le.mp (sphere1_abs_coord0_le_one z)).1
    linarith⟩

private lemma continuous_sphere1Param : Continuous sphere1Param := by
  refine Continuous.subtype_mk ?_ _
  have h0 : Continuous (fun z : Sphere 1 => z.1 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
  exact (continuous_const.sub h0).div_const 2

private def semicircle (sgn : ℝ) (hsgn : sgn ^ 2 = 1) : C(unitInterval, Sphere 1) where
  toFun t :=
    ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![1 - 2 * (t : ℝ), sgn * (2 * Real.sqrt ((t : ℝ) * (1 - (t : ℝ))))], by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![1 - 2 * (t : ℝ), sgn * (2 * Real.sqrt ((t : ℝ) * (1 - (t : ℝ))))]‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        change |1 - 2 * (t : ℝ)| ^ 2 + |sgn * (2 * Real.sqrt ((t : ℝ) * (1 - (t : ℝ))))| ^ 2 = 1
        rw [sq_abs, sq_abs]
        have ht0 : 0 ≤ (t : ℝ) * (1 - (t : ℝ)) := mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)
        have hrt : (2 * Real.sqrt ((t : ℝ) * (1 - (t : ℝ)))) ^ 2 = 4 * ((t : ℝ) * (1 - (t : ℝ))) := by
          rw [mul_pow, Real.sq_sqrt ht0]; ring
        calc (1 - 2 * (t : ℝ)) ^ 2 + (sgn * (2 * Real.sqrt ((t : ℝ) * (1 - (t : ℝ))))) ^ 2
            = (1 - 2 * (t : ℝ)) ^ 2 + sgn ^ 2 * (2 * Real.sqrt ((t : ℝ) * (1 - (t : ℝ)))) ^ 2 := by ring
          _ = (1 - 2 * (t : ℝ)) ^ 2 + 1 * (4 * ((t : ℝ) * (1 - (t : ℝ)))) := by rw [hsgn, hrt]
          _ = 1 := by ring
      nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![1 - 2 * (t : ℝ), sgn * (2 * Real.sqrt ((t : ℝ) * (1 - (t : ℝ))))])]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const.sub (continuous_const.mul continuous_subtype_val)
    · exact continuous_const.mul (continuous_const.mul
        ((continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)).sqrt))

private lemma semicircle_coord0 (sgn : ℝ) (hsgn : sgn ^ 2 = 1) (t : unitInterval) :
    (semicircle sgn hsgn t).1 0 = 1 - 2 * (t : ℝ) := rfl

private lemma semicircle_coord1 (sgn : ℝ) (hsgn : sgn ^ 2 = 1) (t : unitInterval) :
    (semicircle sgn hsgn t).1 1 = sgn * (2 * Real.sqrt ((t : ℝ) * (1 - (t : ℝ)))) := rfl

private lemma semicircle_zero_eq (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    semicircle sgn hsgn 0 =
      ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0], by
        rw [Metric.mem_sphere, dist_zero_right]
        have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]‖ ^ 2 = 1 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
        nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0])]⟩ := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [semicircle]

private lemma semicircle_one_eq (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    semicircle sgn hsgn 1 =
      ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0], by
        rw [Metric.mem_sphere, dist_zero_right]
        have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0]‖ ^ 2 = 1 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
        nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0])]⟩ := by
  apply Subtype.ext; ext i; fin_cases i
  · simp [semicircle]; norm_num
  · simp [semicircle]

private def reparamJoined {B : Type} [TopologicalSpace B] {b₀ b₁ : B}
    (α : PathFiber B b₀ b₁) :
    Joined α ⟨⟨⟨fun t => α.1.1 (clampI (3 * (t : ℝ) - 1)),
        α.1.1.continuous.comp (continuous_clampI.comp
          ((continuous_const.mul continuous_subtype_val).sub continuous_const))⟩,
      by
        change α.1.1 (clampI (3 * (0 : ℝ) - 1)) = b₀
        rw [show clampI (3 * (0 : ℝ) - 1) = 0 from clampI_of_le_zero (by norm_num)]
        exact α.1.2⟩,
      by
        change α.1.1 (clampI (3 * (1 : ℝ) - 1)) = b₁
        rw [show clampI (3 * (1 : ℝ) - 1) = 1 from clampI_of_one_le (by norm_num)]
        exact α.2⟩ := by
  let F : C(unitInterval × unitInterval, B) :=
    ⟨fun p => α.1.1 (clampI ((1 + 2 * (p.1 : ℝ)) * (p.2 : ℝ) - (p.1 : ℝ))),
      α.1.1.continuous.comp (continuous_clampI.comp
        (((continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
          (continuous_subtype_val.comp continuous_snd)).sub (continuous_subtype_val.comp continuous_fst)))⟩
  have hcont : Continuous (fun s : unitInterval =>
      (⟨⟨ContinuousMap.curry F s, by
          change α.1.1 (clampI ((1 + 2 * (s : ℝ)) * 0 - (s : ℝ))) = b₀
          rw [clampI_of_le_zero (by linarith [s.2.1])]
          exact α.1.2⟩,
        by
          change α.1.1 (clampI ((1 + 2 * (s : ℝ)) * 1 - (s : ℝ))) = b₁
          rw [clampI_of_one_le (by linarith [s.2.1])]
          exact α.2⟩ : PathFiber B b₀ b₁)) :=
    Continuous.subtype_mk (Continuous.subtype_mk (ContinuousMap.curry F).continuous _) _
  refine ⟨{ toFun := _
            continuous_toFun := hcont
            source' := by
              apply Subtype.ext; apply Subtype.ext; ext t
              change α.1.1 (clampI ((1 + 2 * (0 : ℝ)) * (t : ℝ) - 0)) = α.1.1 t
              congr 1; apply Subtype.ext
              simpa using clampI_of_mem t.2.1 t.2.2
            target' := by
              apply Subtype.ext; apply Subtype.ext; ext t
              change α.1.1 (clampI ((1 + 2 * (1 : ℝ)) * (t : ℝ) - 1)) = α.1.1 (clampI (3 * (t : ℝ) - 1))
              congr 2; ring }⟩

/-- If every two maps `Sphere 1 → B` are homotopic and `PathFiber B b₀ b₁` is nonempty,
then `PathFiber B b₀ b₁` is path-connected. -/
lemma pathConnectedSpace_pathFiber_of_pi1_trivial
    {B : Type} [TopologicalSpace B] (b₀ b₁ : B)
    (hnonempty : Nonempty (PathFiber B b₀ b₁))
    (hpi1 : ∀ (f g : C(Sphere 1, B)), ContinuousMap.Homotopic f g) :
    PathConnectedSpace (PathFiber B b₀ b₁) := by
  refine { nonempty := hnonempty, joined := fun α β => ?_ }
  let f : C(Sphere 1, B) :=
    ⟨fun z => if 0 ≤ z.1 1 then α.1.1 (sphere1Param z) else β.1.1 (sphere1Param z), by
      refine Continuous.if_le
        (α.1.1.continuous.comp continuous_sphere1Param)
        (β.1.1.continuous.comp continuous_sphere1Param)
        continuous_const
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val) ?_
      intro z hz
      have hsq := sphere1_sq_sum z
      have h0 : (z.1 0) ^ 2 = 1 := by nlinarith [hz]
      rcases sq_eq_one_iff.mp h0 with h1 | hm1
      · have hp : sphere1Param z = 0 := Subtype.ext (by simp [sphere1Param, h1])
        rw [hp, α.1.2, β.1.2]
      · have hp : sphere1Param z = 1 := Subtype.ext (by simp [sphere1Param, hm1])
        rw [hp, α.2, β.2]⟩
  obtain ⟨H⟩ := hpi1 f (ContinuousMap.const (Sphere 1) b₀)
  let e₀ : Sphere 1 := semicircle 1 (by norm_num) 0
  let e₁ : Sphere 1 := semicircle 1 (by norm_num) 1
  have hf_e₀ : f e₀ = b₀ := by
    have h0 : e₀.1 1 = 0 := by simp [e₀, semicircle]
    have hp : sphere1Param e₀ = 0 := Subtype.ext (by simp [sphere1Param, e₀, semicircle])
    simp [f, h0, hp, α.1.2]
  have hf_e₁ : f e₁ = b₁ := by
    have h1 : e₁.1 1 = 0 := by simp [e₁, semicircle]
    have hp : sphere1Param e₁ = 1 := Subtype.ext (by simp [sphere1Param, e₁, semicircle])
    simp only [f, ContinuousMap.coe_mk, h1, le_refl, ↓reduceIte, hp]
    exact α.2
  let mkSlide : ∀ (sgn : ℝ) (hsgn : sgn ^ 2 = 1), C(unitInterval × unitInterval, B) :=
    fun sgn hsgn =>
      ⟨fun p =>
        if (p.2 : ℝ) ≤ 1 / 3 then
          H (clampI (3 * (p.2 : ℝ) * (p.1 : ℝ)), e₀)
        else if (p.2 : ℝ) ≤ 2 / 3 then
          H (p.1, semicircle sgn hsgn (clampI (3 * (p.2 : ℝ) - 1)))
        else
          H (clampI ((3 - 3 * (p.2 : ℝ)) * (p.1 : ℝ)), e₁), by
        have hc1 : Continuous (fun p : unitInterval × unitInterval =>
            H (clampI (3 * (p.2 : ℝ) * (p.1 : ℝ)), e₀)) :=
          H.continuous.comp ((continuous_clampI.comp
            ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).mul
              (continuous_subtype_val.comp continuous_fst))).prod_mk continuous_const)
        have hc2 : Continuous (fun p : unitInterval × unitInterval =>
            H (p.1, semicircle sgn hsgn (clampI (3 * (p.2 : ℝ) - 1)))) :=
          H.continuous.comp (continuous_fst.prod_mk
            ((semicircle sgn hsgn).continuous.comp (continuous_clampI.comp
              ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const))))
        have hc3 : Continuous (fun p : unitInterval × unitInterval =>
            H (clampI ((3 - 3 * (p.2 : ℝ)) * (p.1 : ℝ)), e₁)) :=
          H.continuous.comp ((continuous_clampI.comp
            ((continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).mul
              (continuous_subtype_val.comp continuous_fst))).prod_mk continuous_const)
        have hc23 : Continuous (fun p : unitInterval × unitInterval =>
            if (p.2 : ℝ) ≤ 2 / 3 then
              H (p.1, semicircle sgn hsgn (clampI (3 * (p.2 : ℝ) - 1)))
            else
              H (clampI ((3 - 3 * (p.2 : ℝ)) * (p.1 : ℝ)), e₁)) := by
          refine Continuous.if_le hc2 hc3 (continuous_subtype_val.comp continuous_snd) continuous_const ?_
          intro p hp
          have h1 : clampI (3 * (p.2 : ℝ) - 1) = 1 := clampI_of_one_le (by linarith)
          have h2 : clampI ((3 - 3 * (p.2 : ℝ)) * (p.1 : ℝ)) = p.1 := by
            apply Subtype.ext
            have hmul : (3 - 3 * (p.2 : ℝ)) * (p.1 : ℝ) = (p.1 : ℝ) := by rw [hp]; ring
            rw [hmul, clampI_of_mem p.1.2.1 p.1.2.2]
          rw [h1, h2]
          congr 2
          exact (semicircle_one_eq sgn hsgn).trans (semicircle_one_eq 1 (by norm_num)).symm
        refine Continuous.if_le hc1 hc23 (continuous_subtype_val.comp continuous_snd) continuous_const ?_
        intro p hp
        have hle : (p.2 : ℝ) ≤ 2 / 3 := by linarith
        rw [if_pos hle]
        have h1 : clampI (3 * (p.2 : ℝ) * (p.1 : ℝ)) = p.1 := by
          apply Subtype.ext
          have hmul : 3 * (p.2 : ℝ) * (p.1 : ℝ) = (p.1 : ℝ) := by rw [hp]; ring
          rw [hmul, clampI_of_mem p.1.2.1 p.1.2.2]
        have h2 : clampI (3 * (p.2 : ℝ) - 1) = 0 := clampI_of_le_zero (by linarith)
        rw [h1, h2]
        congr 2
        exact ((semicircle_zero_eq sgn hsgn).trans (semicircle_zero_eq 1 (by norm_num)).symm).symm⟩
  let slidePath : ∀ (sgn : ℝ) (hsgn : sgn ^ 2 = 1), C(unitInterval, PathFiber B b₀ b₁) :=
    fun sgn hsgn =>
      ⟨fun s => ⟨⟨ContinuousMap.curry (mkSlide sgn hsgn) s, by
            change (mkSlide sgn hsgn) (s, 0) = b₀
            simp only [mkSlide, ContinuousMap.coe_mk, Set.Icc.coe_zero]
            rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 3)]
            rw [show clampI (3 * 0 * (s : ℝ)) = 0 from clampI_of_le_zero (by norm_num)]
            rw [H.apply_zero, hf_e₀]⟩,
          by
            change (mkSlide sgn hsgn) (s, 1) = b₁
            simp only [mkSlide, ContinuousMap.coe_mk, Set.Icc.coe_one]
            rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 3)), if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 2 / 3))]
            rw [show clampI ((3 - 3 * 1) * (s : ℝ)) = 0 from clampI_of_le_zero (by norm_num)]
            rw [H.apply_zero, hf_e₁]⟩,
        by exact Continuous.subtype_mk (Continuous.subtype_mk (ContinuousMap.curry (mkSlide sgn hsgn)).continuous _) _⟩
  have hmid : slidePath 1 (by norm_num) 1 = slidePath (-1) (by norm_num) 1 := by
    apply Subtype.ext; apply Subtype.ext; ext t
    simp only [slidePath, mkSlide, ContinuousMap.coe_mk, ContinuousMap.curry_apply]
    split_ifs <;> try rfl
    rw [H.apply_one, H.apply_one]; rfl
  have hstart_α : slidePath 1 (by norm_num) 0 =
      ⟨⟨⟨fun t => α.1.1 (clampI (3 * (t : ℝ) - 1)),
          α.1.1.continuous.comp (continuous_clampI.comp
            ((continuous_const.mul continuous_subtype_val).sub continuous_const))⟩,
        by
          change α.1.1 (clampI (3 * (0 : ℝ) - 1)) = b₀
          rw [show clampI (3 * (0 : ℝ) - 1) = 0 from clampI_of_le_zero (by norm_num)]
          exact α.1.2⟩,
        by
          change α.1.1 (clampI (3 * (1 : ℝ) - 1)) = b₁
          rw [show clampI (3 * (1 : ℝ) - 1) = 1 from clampI_of_one_le (by norm_num)]
          exact α.2⟩ := by
    apply Subtype.ext; apply Subtype.ext; ext t
    simp only [slidePath, mkSlide, ContinuousMap.coe_mk, ContinuousMap.curry_apply, Set.Icc.coe_zero]
    split_ifs with h1 h2
    · rw [show clampI (3 * (t : ℝ) * 0) = 0 from clampI_of_le_zero (by norm_num), H.apply_zero, hf_e₀]
      rw [show clampI (3 * (t : ℝ) - 1) = 0 from clampI_of_le_zero (by linarith), α.1.2]
    · rw [H.apply_zero]
      have hy : 0 ≤ (semicircle 1 (by norm_num) (clampI (3 * (t : ℝ) - 1))).1 1 := by
        rw [semicircle_coord1, one_mul]
        positivity
      have hp : sphere1Param (semicircle 1 (by norm_num) (clampI (3 * (t : ℝ) - 1))) =
          clampI (3 * (t : ℝ) - 1) := by
        apply Subtype.ext
        change (1 - (semicircle 1 (by norm_num) (clampI (3 * (t : ℝ) - 1))).1 0) / 2 = _
        rw [semicircle_coord0]; ring
      simp only [f, ContinuousMap.coe_mk, if_pos hy, hp]
    · rw [show clampI ((3 - 3 * (t : ℝ)) * 0) = 0 from clampI_of_le_zero (by norm_num), H.apply_zero, hf_e₁]
      rw [show clampI (3 * (t : ℝ) - 1) = 1 from clampI_of_one_le (by linarith), α.2]
  have hstart_β : slidePath (-1) (by norm_num) 0 =
      ⟨⟨⟨fun t => β.1.1 (clampI (3 * (t : ℝ) - 1)),
          β.1.1.continuous.comp (continuous_clampI.comp
            ((continuous_const.mul continuous_subtype_val).sub continuous_const))⟩,
        by
          change β.1.1 (clampI (3 * (0 : ℝ) - 1)) = b₀
          rw [show clampI (3 * (0 : ℝ) - 1) = 0 from clampI_of_le_zero (by norm_num)]
          exact β.1.2⟩,
        by
          change β.1.1 (clampI (3 * (1 : ℝ) - 1)) = b₁
          rw [show clampI (3 * (1 : ℝ) - 1) = 1 from clampI_of_one_le (by norm_num)]
          exact β.2⟩ := by
    apply Subtype.ext; apply Subtype.ext; ext t
    simp only [slidePath, mkSlide, ContinuousMap.coe_mk, ContinuousMap.curry_apply, Set.Icc.coe_zero]
    split_ifs with h1 h2
    · rw [show clampI (3 * (t : ℝ) * 0) = 0 from clampI_of_le_zero (by norm_num), H.apply_zero, hf_e₀]
      rw [show clampI (3 * (t : ℝ) - 1) = 0 from clampI_of_le_zero (by linarith), β.1.2]
    · rw [H.apply_zero]
      have hp : sphere1Param (semicircle (-1) (by norm_num) (clampI (3 * (t : ℝ) - 1))) =
          clampI (3 * (t : ℝ) - 1) := by
        apply Subtype.ext
        change (1 - (semicircle (-1) (by norm_num) (clampI (3 * (t : ℝ) - 1))).1 0) / 2 = _
        rw [semicircle_coord0]; ring
      simp only [f, ContinuousMap.coe_mk, hp]
      by_cases hy : 0 ≤ (semicircle (-1) (by norm_num) (clampI (3 * (t : ℝ) - 1))).1 1
      · rw [if_pos hy]
        have hsq : Real.sqrt ((clampI (3 * (t : ℝ) - 1) : ℝ) * (1 - (clampI (3 * (t : ℝ) - 1) : ℝ))) = 0 := by
          rw [semicircle_coord1] at hy
          have hnn : 0 ≤ Real.sqrt ((clampI (3 * (t : ℝ) - 1) : ℝ) * (1 - (clampI (3 * (t : ℝ) - 1) : ℝ))) :=
            Real.sqrt_nonneg _
          linarith
        have hprod : (clampI (3 * (t : ℝ) - 1) : ℝ) * (1 - (clampI (3 * (t : ℝ) - 1) : ℝ)) = 0 :=
          (Real.sqrt_eq_zero (mul_nonneg (clampI _).2.1 (sub_nonneg.mpr (clampI _).2.2))).mp hsq
        rcases mul_eq_zero.mp hprod with hc0 | hc1
        · have hc : clampI (3 * (t : ℝ) - 1) = 0 := Subtype.ext hc0
          rw [hc, α.1.2, β.1.2]
        · have hc : clampI (3 * (t : ℝ) - 1) = 1 := Subtype.ext (show (clampI _ : ℝ) = 1 by linarith)
          rw [hc, α.2, β.2]
      · rw [if_neg hy]
    · rw [show clampI ((3 - 3 * (t : ℝ)) * 0) = 0 from clampI_of_le_zero (by norm_num), H.apply_zero, hf_e₁]
      rw [show clampI (3 * (t : ℝ) - 1) = 1 from clampI_of_one_le (by linarith), β.2]
  have j1 : Joined α (slidePath 1 (by norm_num) 0) := by
    rw [hstart_α]; exact reparamJoined α
  have j2 : Joined (slidePath 1 (by norm_num) 0) (slidePath 1 (by norm_num) 1) :=
    ⟨{ toFun := slidePath 1 (by norm_num)
       continuous_toFun := (slidePath 1 (by norm_num)).continuous
       source' := rfl
       target' := rfl }⟩
  have j3 : Joined (slidePath (-1) (by norm_num) 1) (slidePath (-1) (by norm_num) 0) :=
    Joined.symm ⟨{ toFun := slidePath (-1) (by norm_num)
                   continuous_toFun := (slidePath (-1) (by norm_num)).continuous
                   source' := rfl
                   target' := rfl }⟩
  have j4 : Joined (slidePath (-1) (by norm_num) 0) β := by
    rw [hstart_β]; exact (reparamJoined β).symm
  exact (j1.trans j2).trans (by rw [hmid]; exact j3.trans j4)

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
