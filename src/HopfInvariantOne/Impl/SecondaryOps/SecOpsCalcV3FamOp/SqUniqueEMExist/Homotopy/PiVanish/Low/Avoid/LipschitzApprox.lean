import Mathlib
import HopfInvariantOne.Specs.HopfInvariantOneGoal

/-!
# Lipschitz approximation on compact subsets of a metric space

Using a finite cover by metric balls and `1`-Lipschitz tent functions
`w_a(z) = max (2δ - dist z a) 0`, every continuous map from a compact subset
`K ⊆ X` into `Fin k → ℝ` is approximated uniformly on `K` by a global
Lipschitz map `X → (Fin k → ℝ)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Avoid

open scoped BigOperators
open HopfInvariantOne.Specs.HopfInvariantOneGoal

/-- Quotient of bounded Lipschitz real functions with positive lower bound is Lipschitz. -/
private lemma abs_div_sub_div_le {a₁ a₂ b₁ b₂ M δ La Lb : ℝ}
    (hδ : 0 < δ) (hb₁ : δ ≤ b₁) (hb₂ : δ ≤ b₂) (hM : |a₂| ≤ M)
    (hLa : |a₁ - a₂| ≤ La) (hLb : |b₁ - b₂| ≤ Lb) :
    |a₁ / b₁ - a₂ / b₂| ≤ (La * b₂ + M * Lb) / (δ * b₂) := by
  have hb1_pos : 0 < b₁ := lt_of_lt_of_le hδ hb₁
  have hb2_pos : 0 < b₂ := lt_of_lt_of_le hδ hb₂
  have hsub : a₁ / b₁ - a₂ / b₂ = ((a₁ - a₂) * b₂ + a₂ * (b₂ - b₁)) / (b₁ * b₂) := by
    field_simp; ring
  rw [hsub, abs_div, abs_of_pos (mul_pos hb1_pos hb2_pos)]
  have hnum : |(a₁ - a₂) * b₂ + a₂ * (b₂ - b₁)| ≤ La * b₂ + M * Lb := by
    calc |(a₁ - a₂) * b₂ + a₂ * (b₂ - b₁)|
        ≤ |(a₁ - a₂) * b₂| + |a₂ * (b₂ - b₁)| := abs_add_le _ _
      _ = |a₁ - a₂| * b₂ + |a₂| * |b₁ - b₂| := by
          rw [abs_mul, abs_mul, abs_of_pos hb2_pos, abs_sub_comm b₂ b₁]
      _ ≤ La * b₂ + M * Lb := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right hLa hb2_pos.le
          · exact mul_le_mul hM hLb (abs_nonneg _) (le_trans (abs_nonneg _) hM)
  have hden : δ * b₂ ≤ b₁ * b₂ := mul_le_mul_of_nonneg_right hb₁ hb2_pos.le
  calc |(a₁ - a₂) * b₂ + a₂ * (b₂ - b₁)| / (b₁ * b₂)
      ≤ (La * b₂ + M * Lb) / (b₁ * b₂) := div_le_div_of_nonneg_right hnum (mul_pos hb1_pos hb2_pos).le
    _ ≤ (La * b₂ + M * Lb) / (δ * b₂) := by
        apply div_le_div_of_nonneg_left _ (mul_pos hδ hb2_pos) hden
        have hLa0 : 0 ≤ La := le_trans (abs_nonneg _) hLa
        have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hM
        have hLb0 : 0 ≤ Lb := le_trans (abs_nonneg _) hLb
        positivity

/-- Uniform approximation of a continuous map on a compact subset `K` of a metric space `X`
by a global Lipschitz map `X → (Fin k → ℝ)`. -/
theorem exists_lipschitz_approx_on_compact {X : Type*} [MetricSpace X] {k : ℕ} {K : Set X}
    (hK : IsCompact K) (F : K → (Fin k → ℝ)) (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : X → (Fin k → ℝ)) (L : ℝ), 0 ≤ L ∧
      (∀ x y : X, dist (h x) (h y) ≤ L * dist x y) ∧
      (∀ x : K, ∀ j : Fin k, |h x.1 j - F x j| < ε) := by
  classical
  by_cases hKne : K.Nonempty
  · haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have huc : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous hF
    rw [Metric.uniformContinuous_iff] at huc
    obtain ⟨η, hη, hη_spec⟩ := huc ε hε
    set δ : ℝ := η / 2
    have hδ : 0 < δ := half_pos hη
    have hcov : K ⊆ ⋃ x ∈ K, Metric.ball x δ := fun x hx =>
      Set.mem_biUnion hx (Metric.mem_ball_self hδ)
    obtain ⟨Sset, hSK_set, hS_fin, hS_cov_set⟩ := hK.elim_finite_subcover_image
      (fun x _ => Metric.isOpen_ball) hcov
    let S : Finset X := hS_fin.toFinset
    have hSK : ∀ a ∈ S, a ∈ K := fun a ha => hSK_set (hS_fin.mem_toFinset.mp ha)
    have hS_cov : ∀ z ∈ K, ∃ a ∈ S, z ∈ Metric.ball a δ := by
      intro z hz
      have hmem := hS_cov_set hz
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨a, ha, haz⟩ := hmem
      exact ⟨a, hS_fin.mem_toFinset.mpr ha, haz⟩
    let w : X → X → ℝ := fun a z => max (2 * δ - dist z a) 0
    have hw_nn : ∀ a z, 0 ≤ w a z := fun a z => le_max_right _ _
    have hw_le : ∀ a z, w a z ≤ 2 * δ := fun a z =>
      max_le (sub_le_self (2 * δ) dist_nonneg) (by linarith)
    have hw_lip : ∀ a x y, |w a x - w a y| ≤ dist x y := fun a x y => by
      simp only [w]
      calc |max (2 * δ - dist x a) 0 - max (2 * δ - dist y a) 0|
          ≤ |(2 * δ - dist x a) - (2 * δ - dist y a)| := abs_max_sub_max_le_abs _ _ _
        _ = |dist y a - dist x a| := by ring_nf
        _ ≤ dist y x := abs_dist_sub_le y x a
        _ = dist x y := dist_comm y x
    let W : X → ℝ := fun z => max (∑ a ∈ S, w a z) δ
    have hW_ge : ∀ z, δ ≤ W z := fun z => le_max_right _ _
    have hW_eq_on_K : ∀ z ∈ K, W z = ∑ a ∈ S, w a z := by
      intro z hz
      obtain ⟨a, haS, haz⟩ := hS_cov z hz
      rw [Metric.mem_ball] at haz
      have hwa : δ ≤ w a z := le_trans (by linarith) (le_max_left _ _)
      have hsum : δ ≤ ∑ b ∈ S, w b z :=
        le_trans hwa (Finset.single_le_sum (f := fun b => w b z) (fun b _ => hw_nn b z) haS)
      exact max_eq_left hsum
    have hW_lip : ∀ x y, |W x - W y| ≤ (S.card : ℝ) * dist x y := by
      intro x y
      calc |W x - W y|
          ≤ |∑ a ∈ S, w a x - ∑ a ∈ S, w a y| := abs_max_sub_max_le_abs _ _ _
        _ = |∑ a ∈ S, (w a x - w a y)| := by rw [Finset.sum_sub_distrib]
        _ ≤ ∑ a ∈ S, |w a x - w a y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ S, dist x y := Finset.sum_le_sum (fun a _ => hw_lip a x y)
        _ = (S.card : ℝ) * dist x y := by rw [Finset.sum_const, nsmul_eq_mul]
    let Fext : X → (Fin k → ℝ) := fun a =>
      if ha : a ∈ K then F ⟨a, ha⟩ else 0
    let M : ℝ := ∑ a ∈ S, ∑ j : Fin k, |Fext a j|
    have hM_nn : 0 ≤ M := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    have hFext_le : ∀ a ∈ S, ∀ j : Fin k, |Fext a j| ≤ M := by
      intro a ha j
      have h1 : |Fext a j| ≤ ∑ j' : Fin k, |Fext a j'| :=
        Finset.single_le_sum (f := fun j' => |Fext a j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      exact h1.trans (Finset.single_le_sum (f := fun b => ∑ j' : Fin k, |Fext b j'|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) ha)
    let N : X → Fin k → ℝ := fun z j => ∑ a ∈ S, w a z * Fext a j
    have hN_le : ∀ z j, |N z j| ≤ (S.card : ℝ) * (2 * δ * M) := by
      intro z j
      calc |∑ a ∈ S, w a z * Fext a j|
          ≤ ∑ a ∈ S, |w a z * Fext a j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ S, (2 * δ * M) := by
            refine Finset.sum_le_sum (fun a ha => ?_)
            rw [abs_mul, abs_of_nonneg (hw_nn a z)]
            exact mul_le_mul (hw_le a z) (hFext_le a ha j) (abs_nonneg _) (by positivity)
        _ = (S.card : ℝ) * (2 * δ * M) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hN_lip : ∀ x y j, |N x j - N y j| ≤ (S.card : ℝ) * M * dist x y := by
      intro x y j
      calc |∑ a ∈ S, w a x * Fext a j - ∑ a ∈ S, w a y * Fext a j|
          = |∑ a ∈ S, (w a x - w a y) * Fext a j| := by
            rw [← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl (fun a _ => by ring)
        _ ≤ ∑ a ∈ S, |(w a x - w a y) * Fext a j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ S, (M * dist x y) := by
            refine Finset.sum_le_sum (fun a ha => ?_)
            rw [abs_mul, mul_comm]
            exact mul_le_mul (hFext_le a ha j) (hw_lip a x y) (abs_nonneg _) hM_nn
        _ = (S.card : ℝ) * (M * dist x y) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (S.card : ℝ) * M * dist x y := by ring
    let h : X → (Fin k → ℝ) := fun z j => N z j / W z
    let L : ℝ := ((S.card : ℝ) * M + (S.card : ℝ) * (2 * δ * M) * (S.card : ℝ) / δ) / δ
    have hL0 : 0 ≤ L := by positivity
    refine ⟨h, L, hL0, ?_, ?_⟩
    · intro x y
      rw [dist_pi_le_iff (mul_nonneg hL0 dist_nonneg)]
      intro j
      rw [Real.dist_eq]
      have hquot := abs_div_sub_div_le hδ (hW_ge x) (hW_ge y) (hN_le y j)
        (hN_lip x y j) (hW_lip x y)
      have hWy_pos : 0 < W y := lt_of_lt_of_le hδ (hW_ge y)
      have hsimp : ((S.card : ℝ) * M * dist x y * W y +
          (S.card : ℝ) * (2 * δ * M) * ((S.card : ℝ) * dist x y)) / (δ * W y) ≤
          L * dist x y := by
        have h1 : (S.card : ℝ) * M * dist x y * W y / (δ * W y) =
            ((S.card : ℝ) * M / δ) * dist x y := by field_simp; ring
        have h2 : (S.card : ℝ) * (2 * δ * M) * ((S.card : ℝ) * dist x y) / (δ * W y) ≤
            ((S.card : ℝ) * (2 * δ * M) * (S.card : ℝ) / (δ * δ)) * dist x y := by
          have hnum_nn : 0 ≤ (S.card : ℝ) * (2 * δ * M) * ((S.card : ℝ) * dist x y) := by
            have := dist_nonneg (x := x) (y := y); positivity
          calc (S.card : ℝ) * (2 * δ * M) * ((S.card : ℝ) * dist x y) / (δ * W y)
              ≤ (S.card : ℝ) * (2 * δ * M) * ((S.card : ℝ) * dist x y) / (δ * δ) :=
                div_le_div_of_nonneg_left hnum_nn (mul_pos hδ hδ)
                  (mul_le_mul_of_nonneg_left (hW_ge y) hδ.le)
            _ = ((S.card : ℝ) * (2 * δ * M) * (S.card : ℝ) / (δ * δ)) * dist x y := by ring
        rw [add_div, h1]
        have hL_eq : L * dist x y = ((S.card : ℝ) * M / δ) * dist x y +
            ((S.card : ℝ) * (2 * δ * M) * (S.card : ℝ) / (δ * δ)) * dist x y := by
          simp only [L]; field_simp; ring
        linarith
      exact hquot.trans hsimp
    · intro x j
      have hWx : W x.1 = ∑ a ∈ S, w a x.1 := hW_eq_on_K x.1 x.2
      have hW_pos : 0 < ∑ a ∈ S, w a x.1 := by rw [← hWx]; exact lt_of_lt_of_le hδ (hW_ge x.1)
      have hdiff : h x.1 j - F x j =
          (∑ a ∈ S, w a x.1 * (Fext a j - F x j)) / (∑ a ∈ S, w a x.1) := by
        simp only [h, N, hWx]
        rw [eq_div_iff hW_pos.ne', sub_mul, div_mul_cancel₀ _ hW_pos.ne', Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun a _ => by ring)
      rw [hdiff, abs_div, abs_of_pos hW_pos, div_lt_iff₀ hW_pos]
      have hterm : ∀ a ∈ S, |w a x.1 * (Fext a j - F x j)| ≤ w a x.1 * ε := by
        intro a ha
        rw [abs_mul, abs_of_nonneg (hw_nn a x.1)]
        by_cases hpos : 0 < w a x.1
        · have hdist : dist x.1 a < η := by
            have hlt : 0 < 2 * δ - dist x.1 a := by
              simp only [w] at hpos
              exact (lt_max_iff.mp hpos).resolve_right (lt_irrefl 0)
            have h2δ : 2 * δ = η := by simp only [δ]; ring
            linarith
          have haK : a ∈ K := hSK a ha
          have hdistK : dist (⟨a, haK⟩ : K) x < η := by
            change dist a x.1 < η
            rwa [dist_comm]
          have hFlt : dist (F ⟨a, haK⟩) (F x) < ε := hη_spec hdistK
          have hj_lt : |Fext a j - F x j| < ε := by
            simp only [Fext, dif_pos haK]
            exact lt_of_le_of_lt (by simpa [Real.dist_eq] using dist_le_pi_dist (F ⟨a, haK⟩) (F x) j) hFlt
          exact mul_le_mul_of_nonneg_left hj_lt.le (hw_nn a x.1)
        · have hw0 : w a x.1 = 0 := le_antisymm (not_lt.mp hpos) (hw_nn a x.1)
          rw [hw0, zero_mul, zero_mul]
      have hstrict : ∃ a ∈ S, |w a x.1 * (Fext a j - F x j)| < w a x.1 * ε := by
        obtain ⟨a, haS, haz⟩ := hS_cov x.1 x.2
        rw [Metric.mem_ball] at haz
        have hwa_pos : 0 < w a x.1 := by
          simp only [w]; exact lt_max_of_lt_left (by linarith)
        have haK : a ∈ K := hSK a haS
        have hdistK : dist (⟨a, haK⟩ : K) x < η := by
          change dist a x.1 < η
          have h2δ : 2 * δ = η := by simp only [δ]; ring
          rw [dist_comm]; linarith
        have hFlt : dist (F ⟨a, haK⟩) (F x) < ε := hη_spec hdistK
        have hj_lt : |Fext a j - F x j| < ε := by
          simp only [Fext, dif_pos haK]
          exact lt_of_le_of_lt (by simpa [Real.dist_eq] using dist_le_pi_dist (F ⟨a, haK⟩) (F x) j) hFlt
        refine ⟨a, haS, ?_⟩
        rw [abs_mul, abs_of_nonneg (hw_nn a x.1)]
        exact mul_lt_mul_of_pos_left hj_lt hwa_pos
      calc |∑ a ∈ S, w a x.1 * (Fext a j - F x j)|
          ≤ ∑ a ∈ S, |w a x.1 * (Fext a j - F x j)| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ a ∈ S, w a x.1 * ε := Finset.sum_lt_sum hterm hstrict
        _ = ε * ∑ a ∈ S, w a x.1 := by rw [← Finset.sum_mul, mul_comm]
  · refine ⟨fun _ _ => 0, 0, le_rfl, ?_, ?_⟩
    · intro x y; simp
    · intro x; exact absurd ⟨x.1, x.2⟩ hKne

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Avoid
