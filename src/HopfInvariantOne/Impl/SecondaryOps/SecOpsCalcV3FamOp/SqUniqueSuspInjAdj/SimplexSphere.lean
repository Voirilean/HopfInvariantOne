import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.MappingCyl
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.SimplexBall
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber.SuspSphereHomeo
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux

/-!
# Ball-to-Sphere Quotient, Rel-Boundary Compression, and Nonzero `H^n(K_n)` Sphere Witness
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

open scoped Classical
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber

noncomputable section

/-- Continuity of `if g a ≤ h a then F₁ a else F₂ a` glued along `g = h`. -/
lemma continuous_piecewise_le {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {g h : α → ℝ} (hg : Continuous g) (hh : Continuous h)
    {F₁ F₂ : α → β}
    (hF₁ : ContinuousOn F₁ {a | g a ≤ h a})
    (hF₂ : ContinuousOn F₂ {a | h a ≤ g a})
    (hagree : ∀ a, g a = h a → F₁ a = F₂ a) :
    Continuous (fun a => if g a ≤ h a then F₁ a else F₂ a) := by
  rw [continuous_iff_isClosed]; intro C hC
  have hpre : (fun a => if g a ≤ h a then F₁ a else F₂ a) ⁻¹' C =
      ({a | g a ≤ h a} ∩ F₁ ⁻¹' C) ∪ ({a | h a ≤ g a} ∩ F₂ ⁻¹' C) := by
    ext a; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    by_cases hle : g a ≤ h a
    · simp only [hle, ↓reduceIte, true_and]
      exact ⟨Or.inl, fun h => h.elim id fun ⟨hge, h2⟩ => by rwa [hagree a (le_antisymm hle hge)]⟩
    · have hlt : h a ≤ g a := le_of_not_ge hle
      simp only [hle, ↓reduceIte, false_and, false_or, hlt, true_and]
  rw [hpre]
  exact (hF₁.preimage_isClosed_of_isClosed (isClosed_le hg hh) hC).union
    (hF₂.preimage_isClosed_of_isClosed (isClosed_le hh hg) hC)

lemma norm_le_one_closedBall {d : ℕ} (w : ClosedBall d) : ‖w.1‖ ≤ 1 := by
  have h := Metric.mem_closedBall.mp w.2
  rwa [dist_zero_right] at h

lemma sum_sq_eq_norm_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, (v i) ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

/-- North pole `(0, …, 0, 1) ∈ Sphere d`. -/
def northPole (d : ℕ) : Sphere d :=
  ⟨(EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (fun i => if i.val < d then 0 else 1), by
    rw [mem_sphere_iff_sum_sq, Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin d, (((EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
        (fun j => if j.val < d then 0 else 1)) i.castSucc) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [euclid_symm_apply, Fin.coe_castSucc, i.isLt]
    simp [h1, euclid_symm_apply, Fin.val_last]⟩

/-- Boundary basepoint `(1, 0, …, 0) ∈ ClosedBall (k + 1)`. -/
def ballBoundaryPt (k : ℕ) : ClosedBall (k + 1) :=
  ⟨(EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm (fun i => if i = 0 then 1 else 0), by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∑ i : Fin (k + 1), (((EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm
        (fun j => if j = 0 then 1 else 0)) i) ^ 2 = 1 := by simp [euclid_symm_apply]
    have hnsq := sum_sq_eq_norm_sq ((EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm
        (fun j => if j = 0 then 1 else 0))
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm
        (fun j => if j = 0 then 1 else 0))]⟩

lemma norm_ballBoundaryPt (k : ℕ) : ‖(ballBoundaryPt k).1‖ = 1 := by
  have hsq : ∑ i : Fin (k + 1), ((ballBoundaryPt k).1 i) ^ 2 = 1 := by
    simp [ballBoundaryPt, euclid_symm_apply]
  nlinarith [sum_sq_eq_norm_sq (ballBoundaryPt k).1, norm_nonneg (ballBoundaryPt k).1]

/-- Quotient map `ClosedBall (k + 1) → Sphere (k + 1)` collapsing `∂D^{k+1}` to `northPole`. -/
def ballToSphere (k : ℕ) : C(ClosedBall (k + 1), Sphere (k + 1)) where
  toFun w :=
    ⟨(EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm (fun i =>
      if hi : i.val < k + 1 then
        2 * Real.sqrt (1 - ‖w.1‖ ^ 2) * w.1 ⟨i.val, hi⟩
      else 2 * ‖w.1‖ ^ 2 - 1), by
      rw [mem_sphere_iff_sum_sq, Fin.sum_univ_castSucc]
      have hrad : 0 ≤ 1 - ‖w.1‖ ^ 2 := by nlinarith [norm_le_one_closedBall w, norm_nonneg w.1]
      have h1 : ∑ i : Fin (k + 1), (((EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm
          (fun j => if hj : j.val < k + 1 then
            2 * Real.sqrt (1 - ‖w.1‖ ^ 2) * w.1 ⟨j.val, hj⟩
          else 2 * ‖w.1‖ ^ 2 - 1)) i.castSucc) ^ 2 =
          4 * (1 - ‖w.1‖ ^ 2) * ‖w.1‖ ^ 2 := by
        have hterm : ∀ i : Fin (k + 1), (((EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm
            (fun j => if hj : j.val < k + 1 then
              2 * Real.sqrt (1 - ‖w.1‖ ^ 2) * w.1 ⟨j.val, hj⟩
            else 2 * ‖w.1‖ ^ 2 - 1)) i.castSucc) ^ 2 =
            (4 * (1 - ‖w.1‖ ^ 2)) * (w.1 i) ^ 2 := fun i => by
          simp only [euclid_symm_apply, Fin.coe_castSucc, i.isLt, ↓reduceDIte, Fin.eta]
          have hsq : (2 * Real.sqrt (1 - ‖w.1‖ ^ 2) * w.1 i) ^ 2 =
              4 * (Real.sqrt (1 - ‖w.1‖ ^ 2)) ^ 2 * (w.1 i) ^ 2 := by ring
          rw [hsq, Real.sq_sqrt hrad]
        simp_rw [hterm, ← Finset.mul_sum, sum_sq_eq_norm_sq]
      have h2 : (((EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm
          (fun j => if hj : j.val < k + 1 then
            2 * Real.sqrt (1 - ‖w.1‖ ^ 2) * w.1 ⟨j.val, hj⟩
          else 2 * ‖w.1‖ ^ 2 - 1)) (Fin.last (k + 1))) ^ 2 =
          (2 * ‖w.1‖ ^ 2 - 1) ^ 2 := by simp [euclid_symm_apply, Fin.val_last]
      rw [h1, h2]; ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm.continuous.comp
      (continuous_pi fun i => ?_)) _
    by_cases hi : i.val < k + 1
    · simp only [hi, ↓reduceDIte]
      exact (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2)))).mul
        ((EuclideanSpace.proj (⟨i.val, hi⟩ : Fin (k + 1))).continuous.comp continuous_subtype_val)
    · simp only [hi, ↓reduceDIte]
      exact (continuous_const.mul ((continuous_norm.comp continuous_subtype_val).pow 2)).sub continuous_const

lemma ballToSphere_of_norm_eq_one {k : ℕ} (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1) :
    ballToSphere k w = northPole (k + 1) := by
  apply Subtype.ext; ext i
  change (if hi : i.val < k + 1 then
    2 * Real.sqrt (1 - ‖w.1‖ ^ 2) * w.1 ⟨i.val, hi⟩
    else 2 * ‖w.1‖ ^ 2 - 1) = (if i.val < k + 1 then 0 else 1)
  by_cases hi : i.val < k + 1 <;> simp [hi, hw]; norm_num

lemma ballToSphere_surjective (k : ℕ) : Function.Surjective (ballToSphere k) := by
  intro x
  set z : ℝ := x.1 (Fin.last (k + 1))
  have hsum : ∑ i : Fin (k + 1), (x.1 i.castSucc) ^ 2 + z ^ 2 = 1 := by
    have h := (mem_sphere_iff_sum_sq x.1).mp x.2; rwa [Fin.sum_univ_castSucc] at h
  have hz_le : z ≤ 1 := by
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (k + 1))))
      (fun i _ => sq_nonneg (x.1 i.castSucc))]
  by_cases hz1 : z = 1
  · refine ⟨ballBoundaryPt k, ?_⟩
    rw [ballToSphere_of_norm_eq_one _ (norm_ballBoundaryPt k)]
    apply Subtype.ext; ext i
    change (if i.val < k + 1 then 0 else 1) = x.1 i
    by_cases hi : i.val < k + 1
    · simp only [hi, ↓reduceIte]
      have hzero : ∑ j : Fin (k + 1), (x.1 j.castSucc) ^ 2 = 0 := by nlinarith
      have hxeq : x.1 (⟨i.val, hi⟩ : Fin (k + 1)).castSucc = 0 :=
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp
          hzero _ (Finset.mem_univ _))
      have hi_eq : (⟨i.val, hi⟩ : Fin (k + 1)).castSucc = i := Fin.ext rfl
      rw [hi_eq] at hxeq; exact hxeq.symm
    · simp only [hi, ↓reduceIte]
      have hi_eq : i = Fin.last (k + 1) := Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
      rw [hi_eq]; exact hz1.symm
  · have hz_lt : z < 1 := lt_of_le_of_ne hz_le hz1
    have hdenom_pos : 0 < 2 * Real.sqrt ((1 - z) / 2) :=
      mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
    set v : EuclideanSpace ℝ (Fin (k + 1)) :=
      (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm
        (fun j => x.1 j.castSucc / (2 * Real.sqrt ((1 - z) / 2)))
    have hv_sq : ‖v‖ ^ 2 = (1 + z) / 2 := by
      rw [← sum_sq_eq_norm_sq]
      have hterm : ∀ j : Fin (k + 1), (v j) ^ 2 = (x.1 j.castSucc) ^ 2 / (2 * (1 - z)) := fun j => by
        simp only [v, euclid_symm_apply, div_pow, mul_pow]
        rw [Real.sq_sqrt (by linarith)]; ring
      simp_rw [hterm, ← Finset.sum_div]
      have hnum : ∑ j : Fin (k + 1), (x.1 j.castSucc) ^ 2 = (1 - z) * (1 + z) := by nlinarith
      rw [hnum]; have hne : (1 - z) ≠ 0 := by linarith
      field_simp [hne]; ring
    refine ⟨⟨v, by rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg v]⟩, ?_⟩
    apply Subtype.ext; ext i
    change (if hi : i.val < k + 1 then
      2 * Real.sqrt (1 - ‖v‖ ^ 2) * v ⟨i.val, hi⟩ else 2 * ‖v‖ ^ 2 - 1) = x.1 i
    by_cases hi : i.val < k + 1
    · simp only [hi, ↓reduceDIte, v, euclid_symm_apply]
      have h1 : 1 - ‖v‖ ^ 2 = (1 - z) / 2 := by linarith
      rw [h1, mul_div_cancel₀ _ (ne_of_gt hdenom_pos)]
      rfl
    · simp only [hi, ↓reduceDIte]
      have hi_eq : i = Fin.last (k + 1) := Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
      rw [hi_eq, hv_sq]; ring

/-- Factor any continuous map `D^{k+1} → Z` constant on `∂D^{k+1}` through `ballToSphere k`. -/
lemma factor_through_ballToSphere {k : ℕ} {Z : Type} [TopologicalSpace Z]
    (σ : C(ClosedBall (k + 1), Z)) (z₀ : Z)
    (hbd : ∀ w : ClosedBall (k + 1), ‖w.1‖ = 1 → σ w = z₀) :
    ∃ f : C(Sphere (k + 1), Z), ∀ w : ClosedBall (k + 1), f (ballToSphere k w) = σ w := by
  have hwell : ∀ w₁ w₂ : ClosedBall (k + 1),
      ballToSphere k w₁ = ballToSphere k w₂ → σ w₁ = σ w₂ := by
    intro w₁ w₂ h
    have hlast := congrArg (fun p : Sphere (k + 1) => p.1 (Fin.last (k + 1))) h
    simp only [ballToSphere, ContinuousMap.coe_mk, euclid_symm_apply, Fin.val_last,
      lt_self_iff_false, ↓reduceDIte] at hlast
    have hnorm_eq : ‖w₁.1‖ = ‖w₂.1‖ := by
      have hsq : ‖w₁.1‖ ^ 2 = ‖w₂.1‖ ^ 2 := by linarith
      nlinarith [norm_nonneg w₁.1, norm_nonneg w₂.1]
    by_cases h1 : ‖w₁.1‖ = 1
    · rw [hbd w₁ h1, hbd w₂ (hnorm_eq ▸ h1)]
    · have hlt : ‖w₁.1‖ < 1 := lt_of_le_of_ne (norm_le_one_closedBall w₁) h1
      have hrad : 0 < 2 * Real.sqrt (1 - ‖w₁.1‖ ^ 2) :=
        mul_pos (by norm_num) (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg w₁.1]))
      have hw_eq : w₁ = w₂ := by
        apply Subtype.ext; ext j
        have hj := congrArg (fun p : Sphere (k + 1) => p.1 j.castSucc) h
        simp only [ballToSphere, ContinuousMap.coe_mk, euclid_symm_apply, Fin.coe_castSucc,
          j.isLt, ↓reduceDIte, Fin.eta] at hj
        rw [← hnorm_eq] at hj
        exact mul_left_cancel₀ (ne_of_gt hrad) hj
      rw [hw_eq]
  let fFun : Sphere (k + 1) → Z := fun x => σ (Classical.choose (ballToSphere_surjective k x))
  have hf_eq : ∀ w : ClosedBall (k + 1), fFun (ballToSphere k w) = σ w := fun w =>
    hwell _ w (Classical.choose_spec (ballToSphere_surjective k (ballToSphere k w)))
  haveI : CompactSpace (ClosedBall (k + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
  have hf_cont : Continuous fFun := by
    rw [continuous_iff_isClosed]; intro C hC
    have hpre : fFun ⁻¹' C = ballToSphere k '' (σ ⁻¹' C) := by
      ext x; constructor
      · intro hx; exact ⟨Classical.choose (ballToSphere_surjective k x), hx,
          Classical.choose_spec (ballToSphere_surjective k x)⟩
      · rintro ⟨w, hw, rfl⟩; change fFun (ballToSphere k w) ∈ C; rwa [hf_eq w]
    rw [hpre]
    exact ((hC.preimage σ.continuous).isCompact.image (ballToSphere k).continuous).isClosed
  exact ⟨⟨fFun, hf_cont⟩, hf_eq⟩

private def clampI (r : ℝ) : unitInterval :=
  ⟨max 0 (min 1 r), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

private lemma continuous_clampI : Continuous clampI :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private lemma clampI_zero : clampI 0 = 0 := by apply Subtype.ext; change max 0 (min 1 0) = 0; norm_num

private lemma clampI_one_of_ge {r : ℝ} (hr : 1 ≤ r) : clampI r = 1 := by
  apply Subtype.ext; change max 0 (min 1 r) = 1; rw [min_eq_left hr, max_eq_right (by norm_num)]

private def scaleBallClamp {k : ℕ} (s : unitInterval) (w : ClosedBall (k + 1)) : ClosedBall (k + 1) :=
  let d : ℝ := max (max (1 / 2) (1 - (s : ℝ))) ‖w.1‖
  ⟨(1 / d) • w.1, by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hd_pos : 0 < d := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd_pos),
      one_div_mul_eq_div, div_le_one hd_pos]
    exact le_max_right _ _⟩

private lemma continuous_scaleBallClamp (k : ℕ) :
    Continuous (fun p : unitInterval × ClosedBall (k + 1) => scaleBallClamp p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  have hd : Continuous (fun p : unitInterval × ClosedBall (k + 1) =>
      max (max ((1 : ℝ) / 2) (1 - (p.1 : ℝ))) ‖p.2.1‖) :=
    (continuous_const.max (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).max
      (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
  exact (continuous_const.div hd fun p => ne_of_gt (lt_of_lt_of_le (by norm_num)
    (le_trans (le_max_left _ _) (le_max_left _ _)))).smul (continuous_subtype_val.comp continuous_snd)

private lemma scaleBallClamp_zero {k : ℕ} (w : ClosedBall (k + 1)) : scaleBallClamp 0 w = w := by
  apply Subtype.ext
  change (1 / max (max ((1 : ℝ) / 2) (1 - ((0 : unitInterval) : ℝ))) ‖w.1‖) • w.1 = w.1
  have hm : max ((1 : ℝ) / 2) (1 - ((0 : unitInterval) : ℝ)) = 1 := by norm_num
  rw [hm, max_eq_left (norm_le_one_closedBall w), div_one, one_smul]

/-- Turn a free nullhomotopy of `f : S^{k+1} → Z` into a rel-boundary compression of `σ = f ∘ q`. -/
lemma ball_rel_boundary_compress {k : ℕ} {Z : Type} [TopologicalSpace Z]
    (σ : C(ClosedBall (k + 1), Z)) (z₀ c : Z)
    (hbd : ∀ w : ClosedBall (k + 1), ‖w.1‖ = 1 → σ w = z₀)
    (f : C(Sphere (k + 1), Z)) (hf : ∀ w, f (ballToSphere k w) = σ w)
    (H : ContinuousMap.Homotopy f (ContinuousMap.const (Sphere (k + 1)) c)) :
    ∃ K : C(unitInterval × ClosedBall (k + 1), Z),
      (∀ w, K (0, w) = σ w) ∧ (∀ w, K (1, w) = z₀) ∧ (∀ s w, ‖w.1‖ = 1 → K (s, w) = z₀) := by
  have hfn : f (northPole (k + 1)) = z₀ := by
    rw [← ballToSphere_of_norm_eq_one (ballBoundaryPt k) (norm_ballBoundaryPt k), hf]
    exact hbd _ (norm_ballBoundaryPt k)
  let γ : C(unitInterval, Z) :=
    ⟨fun t => H (t, northPole (k + 1)), H.continuous.comp (continuous_id.prod_mk continuous_const)⟩
  have hγ0 : γ 0 = z₀ := by change H (0, northPole (k + 1)) = z₀; rw [H.apply_zero, hfn]
  have hγ1 : γ 1 = c := H.apply_one (northPole (k + 1))
  let F1a : unitInterval × ClosedBall (k + 1) → Z := fun p =>
    H (clampI (2 * (p.1 : ℝ)), ballToSphere k (scaleBallClamp p.1 p.2))
  let F1b : unitInterval × ClosedBall (k + 1) → Z := fun p => γ (clampI (2 * (1 - ‖p.2.1‖)))
  let F1 : unitInterval × ClosedBall (k + 1) → Z := fun p =>
    if ‖p.2.1‖ ≤ max ((1 : ℝ) / 2) (1 - (p.1 : ℝ)) then F1a p else F1b p
  let F2 : unitInterval × ClosedBall (k + 1) → Z := fun p =>
    γ (clampI ((2 - 2 * (p.1 : ℝ)) * min 1 (2 * (1 - ‖p.2.1‖))))
  have hF1a : Continuous F1a :=
    H.continuous.comp
      ((continuous_clampI.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prod_mk
        ((ballToSphere k).continuous.comp (continuous_scaleBallClamp k)))
  have hF1b : Continuous F1b :=
    γ.continuous.comp (continuous_clampI.comp
      (continuous_const.mul (continuous_const.sub (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))))
  have hF2 : Continuous F2 :=
    γ.continuous.comp (continuous_clampI.comp
      ((continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
        (continuous_const.min (continuous_const.mul (continuous_const.sub
          (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))))))
  have hF1 : Continuous F1 := by
    refine continuous_piecewise_le
      (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
      (continuous_const.max (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))
      hF1a.continuousOn hF1b.continuousOn ?_
    intro ⟨s, w⟩ heq
    dsimp only [Function.comp_apply] at heq
    have hnorm : ‖(scaleBallClamp s w).1‖ = 1 := by
      change ‖(1 / max (max ((1 : ℝ) / 2) (1 - (s : ℝ))) ‖w.1‖) • w.1‖ = 1
      have hd_eq : max (max ((1 : ℝ) / 2) (1 - (s : ℝ))) ‖w.1‖ = ‖w.1‖ := by rw [← heq, max_self]
      have hw_pos : 0 < ‖w.1‖ := by rw [heq]; exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      rw [hd_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hw_pos),
        one_div_mul_eq_div, div_self (ne_of_gt hw_pos)]
    change H (clampI (2 * (s : ℝ)), ballToSphere k (scaleBallClamp s w)) = γ (clampI (2 * (1 - ‖w.1‖)))
    rw [ballToSphere_of_norm_eq_one _ hnorm]
    show γ (clampI (2 * (s : ℝ))) = γ (clampI (2 * (1 - ‖w.1‖)))
    congr 1
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · rw [max_eq_right (by linarith)] at heq; rw [heq]; ring_nf
    · rw [max_eq_left (by linarith)] at heq
      rw [heq, clampI_one_of_ge (by linarith), clampI_one_of_ge (by norm_num)]
  have hK : Continuous (fun p : unitInterval × ClosedBall (k + 1) =>
      if (p.1 : ℝ) ≤ 1 / 2 then F1 p else F2 p) := by
    refine continuous_piecewise_le
      (continuous_subtype_val.comp continuous_fst) continuous_const
      hF1.continuousOn hF2.continuousOn ?_
    intro ⟨s, w⟩ hs
    dsimp only [Function.comp_apply] at hs
    change (if ‖w.1‖ ≤ max ((1 : ℝ) / 2) (1 - (s : ℝ)) then F1a (s, w) else F1b (s, w)) = F2 (s, w)
    have hm : max ((1 : ℝ) / 2) (1 - (s : ℝ)) = 1 / 2 := by rw [hs]; norm_num
    rw [hm]
    have h2s : 2 - 2 * (s : ℝ) = 1 := by linarith
    by_cases hw : ‖w.1‖ ≤ 1 / 2
    · rw [if_pos hw]; dsimp only [F1a, F2]; rw [h2s, one_mul]
      rw [clampI_one_of_ge (by linarith), H.apply_one, min_eq_left (by linarith),
        clampI_one_of_ge (le_refl 1), hγ1]; rfl
    · rw [if_neg hw]; dsimp only [F1b, F2]; rw [h2s, one_mul, min_eq_right (by linarith)]
  refine ⟨⟨_, hK⟩, ?_, ?_, ?_⟩
  · intro w
    have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    have hle : ‖w.1‖ ≤ max ((1 : ℝ) / 2) (1 - ((0 : unitInterval) : ℝ)) := by
      rw [show max ((1 : ℝ) / 2) (1 - ((0 : unitInterval) : ℝ)) = 1 by norm_num]
      exact norm_le_one_closedBall w
    change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then F1 (0, w) else F2 (0, w)) = σ w
    rw [if_pos h0]; dsimp only [F1]; rw [if_pos hle]; dsimp only [F1a]
    have hc0 : clampI (2 * ((0 : unitInterval) : ℝ)) = 0 := by
      rw [Set.Icc.coe_zero, mul_zero]; exact clampI_zero
    rw [scaleBallClamp_zero, hc0, H.apply_zero, hf]
  · intro w
    have h1 : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by norm_num
    change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then F1 (1, w) else F2 (1, w)) = z₀
    rw [if_neg h1]; dsimp only [F2]
    rw [show (2 - 2 * ((1 : unitInterval) : ℝ)) * min 1 (2 * (1 - ‖w.1‖)) = 0 by simp,
      clampI_zero, hγ0]
  · intro s w hw
    change (if (s : ℝ) ≤ 1 / 2 then F1 (s, w) else F2 (s, w)) = z₀
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · rw [if_pos hs]; dsimp only [F1]
      by_cases hle : ‖w.1‖ ≤ max ((1 : ℝ) / 2) (1 - (s : ℝ))
      · rw [if_pos hle]; dsimp only [F1a]
        have hs_eq : s = 0 := Subtype.ext (by
          have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
          rw [max_eq_right (by linarith), hw] at hle
          rw [Set.Icc.coe_zero]; linarith)
        rw [hs_eq, scaleBallClamp_zero, show clampI (2 * ((0 : unitInterval) : ℝ)) = 0 by
          rw [Set.Icc.coe_zero, mul_zero]; exact clampI_zero, H.apply_zero, hf, hbd w hw]
      · rw [if_neg hle]; dsimp only [F1b]
        rw [hw, show 2 * (1 - (1 : ℝ)) = 0 by ring, clampI_zero, hγ0]
    · rw [if_neg hs]; dsimp only [F2]
      rw [hw, show (2 - 2 * (s : ℝ)) * min 1 (2 * (1 - (1 : ℝ))) = 0 by norm_num, clampI_zero, hγ0]

/-- If `Z` is path-connected and all maps `S^m → Z` (`1 ≤ m ≤ N`) are nullhomotopic,
then `(Z, {x₀})` satisfies `PairCompress Z {x₀} N`. -/
theorem pairCompress_point_of_sphere_nullhomotopic
    {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z] (x₀ : Z) {N : ℕ}
    (hnull : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      ∀ f : C(Sphere m, Z), ∃ c : Z, ContinuousMap.Homotopic f (ContinuousMap.const (Sphere m) c)) :
    PairCompress Z ({x₀} : Set Z) N where
  compress_zero z := by
    obtain ⟨γ⟩ := PathConnectedSpace.joined z x₀
    exact ⟨⟨γ.toFun, γ.continuous_toFun⟩, γ.source, γ.target⟩
  compress_succ k hk σ hbd := by
    let e := simplexBallHomeo k
    let σB : C(ClosedBall (k + 1), Z) := σ.comp ⟨e.symm, e.symm.continuous⟩
    have hbdB : ∀ w : ClosedBall (k + 1), ‖w.1‖ = 1 → σB w = x₀ := fun w hw => by
      have hiff := simplexBallHomeo_boundary_iff (e.symm w)
      rw [e.apply_symm_apply w] at hiff
      obtain ⟨i, hi⟩ := hiff.mp hw
      exact hbd (e.symm w) ⟨i, by exact_mod_cast hi⟩
    obtain ⟨f, hf⟩ := factor_through_ballToSphere σB x₀ hbdB
    obtain ⟨c, ⟨H⟩⟩ := hnull (k + 1) (by omega) hk f
    obtain ⟨K, hK0, hK1, hKbd⟩ := ball_rel_boundary_compress σB x₀ c hbdB f hf H
    refine ⟨K.comp ⟨fun p => (p.1, e p.2), continuous_fst.prod_mk (e.continuous.comp continuous_snd)⟩,
      fun u => by change K (0, e u) = σ u; rw [hK0 (e u)]; exact congrArg σ (e.symm_apply_apply u),
      fun u => hK1 (e u),
      fun t u hu => by
        have hw : ‖(e u).1‖ = 1 := by
          rw [simplexBallHomeo_boundary_iff]; obtain ⟨i, hi⟩ := hu; exact ⟨i, by exact_mod_cast hi⟩
        change K (t, e u) = σ u
        rw [hKbd t (e u) hw, hbd u hu]⟩

/-- For an `EMSpaceFamily` and `n ≥ 1`, there exists `g : S^n → K n` with `g^* (ι n) ≠ 0`. -/
theorem exists_sphere_map_pullback_iota_ne_zero
    (M : EMSpaceFamily) (n : ℕ) (hn : 1 ≤ n) :
    letI : TopologicalSpace (M.K n) := M.top n
    ∃ g : C(Sphere n, M.K n), cohomologyMap g n (M.ι n) ≠ 0 := by
  letI : TopologicalSpace (M.K n) := M.top n
  by_contra h
  push_neg at h
  haveI : PathConnectedSpace (M.K n) := M.path_conn n hn
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (M.K n))
  have hcomp : PairCompress (M.K n) ({x₀} : Set (M.K n)) n := by
    refine pairCompress_point_of_sphere_nullhomotopic x₀ fun m hm1 hmn f => ⟨x₀, ?_⟩
    by_cases hmeq : m = n
    · subst hmeq
      refine M.pi_n_iso m hm1 f (ContinuousMap.const (Sphere m) x₀) ?_
      rw [h f]
      have hfac : ContinuousMap.const (Sphere m) x₀ =
          (ContinuousMap.const Unit x₀).comp (ContinuousMap.const (Sphere m) ()) := by ext _; rfl
      rw [hfac, cohomologyMap_comp, LinearMap.comp_apply]
      haveI : Subsingleton (SingCohomology Unit m) :=
        subsingleton_cohomology_of_contractible
          HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle Unit m hm1
      rw [Subsingleton.elim (cohomologyMap (ContinuousMap.const Unit x₀) m (M.ι m)) 0, map_zero]
    · exact M.pi_vanish n hn m hmeq f (ContinuousMap.const (Sphere m) x₀)
  haveI : Subsingleton (SingCohomology (M.K n) n) :=
    subsingleton_cohomology_of_point_pairCompress x₀ hcomp n hn (le_refl n)
  exact M.ι_ne_zero n hn (Subsingleton.elim (M.ι n) 0)

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
