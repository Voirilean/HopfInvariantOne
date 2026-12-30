import Mathlib
import HopfInvariantOne.Specs.HopfInvariantOneGoal

/-!
# Point-avoidance for Lipschitz maps `Sphere m → (Fin k → ℝ)` (`m < k`)

We cover `Sphere m` by `2(m + 1)` Lipschitz charts from the cube `[-1, 1]^m`
(radial projection from the boundary of `[-1, 1]^{m+1}`) and use a finite
`N^m`-vs-`N^k` grid counting argument to find a point in any closed cube
`∏ j, [c j - ρ, c j + ρ]` missed by the image of a Lipschitz map `Sphere m → (Fin k → ℝ)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Avoid

open scoped BigOperators
open HopfInvariantOne.Specs.HopfInvariantOneGoal

/-- Radial normalization is `2`-Lipschitz on vectors of norm at least `1`. -/
private lemma norm_inv_smul_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {v w : E} (hv : 1 ≤ ‖v‖) (hw : 1 ≤ ‖w‖) :
    ‖‖v‖⁻¹ • v - ‖w‖⁻¹ • w‖ ≤ 2 * ‖v - w‖ := by
  have hv0 : 0 < ‖v‖ := by linarith
  have hw0 : 0 < ‖w‖ := by linarith
  have hdecomp : ‖v‖⁻¹ • v - ‖w‖⁻¹ • w =
      ‖v‖⁻¹ • (v - w) + (‖v‖⁻¹ - ‖w‖⁻¹) • w := by
    rw [smul_sub, sub_smul]; abel
  rw [hdecomp]
  have h1 : ‖‖v‖⁻¹ • (v - w)‖ ≤ ‖v - w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv0)]
    have hinv : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv
    nlinarith [norm_nonneg (v - w)]
  have h2 : ‖(‖v‖⁻¹ - ‖w‖⁻¹) • w‖ ≤ ‖v - w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hsub : ‖v‖⁻¹ - ‖w‖⁻¹ = (‖w‖ - ‖v‖) / (‖v‖ * ‖w‖) := by
      field_simp
    rw [hsub, abs_div, abs_of_pos (mul_pos hv0 hw0)]
    have hmul : |‖w‖ - ‖v‖| / (‖v‖ * ‖w‖) * ‖w‖ = |‖w‖ - ‖v‖| / ‖v‖ := by
      field_simp; ring
    rw [hmul]
    have htri : |‖w‖ - ‖v‖| ≤ ‖v - w‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le v w
    calc |‖w‖ - ‖v‖| / ‖v‖ ≤ ‖v - w‖ / ‖v‖ := div_le_div_of_nonneg_right htri hv0.le
      _ ≤ ‖v - w‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hv
      _ = ‖v - w‖ := div_one _
  exact (norm_add_le _ _).trans (by linarith)

/-- Embed `y : Fin m → ℝ` into the `(i, b)`-face of `∂([-1, 1]^{m+1})` in `EuclideanSpace`. -/
private noncomputable def faceVec {m : ℕ} (i : Fin (m + 1)) (b : Bool) (y : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (Fin.insertNth i (if b then (1 : ℝ) else -1) y)

private lemma one_le_norm_faceVec {m : ℕ} (i : Fin (m + 1)) (b : Bool) (y : Fin m → ℝ) :
    1 ≤ ‖faceVec i b y‖ := by
  rw [EuclideanSpace.norm_eq]
  have hcoord : ‖(faceVec i b y) i‖ ^ 2 = 1 := by
    simp only [faceVec, WithLp.equiv_symm_pi_apply, Fin.insertNth_apply_same, Real.norm_eq_abs]
    cases b <;> norm_num
  have hsum : 1 ≤ ∑ j : Fin (m + 1), ‖(faceVec i b y) j‖ ^ 2 := by
    rw [← hcoord]
    exact Finset.single_le_sum (f := fun j => ‖(faceVec i b y) j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (∑ j : Fin (m + 1), ‖(faceVec i b y) j‖ ^ 2) := Real.sqrt_le_sqrt hsum

private lemma norm_faceVec_sub_le {m : ℕ} (i : Fin (m + 1)) (b : Bool)
    (y z : Fin m → ℝ) :
    ‖faceVec i b y - faceVec i b z‖ ≤ Real.sqrt (m : ℝ) * dist y z := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ j : Fin (m + 1), ‖(faceVec i b y - faceVec i b z) j‖ ^ 2 ≤
      (m : ℝ) * dist y z ^ 2 := by
    have hrewrite : ∑ j : Fin (m + 1), ‖(faceVec i b y - faceVec i b z) j‖ ^ 2 =
        ∑ j : Fin m, ‖y j - z j‖ ^ 2 := by
      rw [Fin.sum_univ_succAbove _ i]
      have h0 : ‖(faceVec i b y - faceVec i b z) i‖ ^ 2 = 0 := by
        simp [faceVec]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [faceVec, Fin.insertNth_apply_succAbove]
    rw [hrewrite]
    calc ∑ j : Fin m, ‖y j - z j‖ ^ 2
        ≤ ∑ _j : Fin m, dist y z ^ 2 := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have h1 : ‖y j - z j‖ ≤ dist y z := by
            rw [← dist_eq_norm]
            exact dist_le_pi_dist y z j
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (m : ℝ) * dist y z ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc Real.sqrt (∑ j : Fin (m + 1), ‖(faceVec i b y - faceVec i b z) j‖ ^ 2)
      ≤ Real.sqrt ((m : ℝ) * dist y z ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (m : ℝ) * dist y z := by
        rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq dist_nonneg]

/-- Radial chart from `Fin m → ℝ` to `Sphere m` along face `(i, b)`. -/
private noncomputable def faceChart {m : ℕ} (i : Fin (m + 1)) (b : Bool) (y : Fin m → ℝ) :
    Sphere m :=
  ⟨‖faceVec i b y‖⁻¹ • faceVec i b y, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have hpos : 0 < ‖faceVec i b y‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_faceVec i b y)
    rw [abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩

private lemma dist_faceChart_le {m : ℕ} (i : Fin (m + 1)) (b : Bool) (y z : Fin m → ℝ) :
    dist (faceChart i b y) (faceChart i b z) ≤ 2 * Real.sqrt (m : ℝ) * dist y z := by
  change ‖(faceChart i b y).1 - (faceChart i b z).1‖ ≤ _
  calc ‖‖faceVec i b y‖⁻¹ • faceVec i b y - ‖faceVec i b z‖⁻¹ • faceVec i b z‖
      ≤ 2 * ‖faceVec i b y - faceVec i b z‖ :=
        norm_inv_smul_sub_le (one_le_norm_faceVec i b y) (one_le_norm_faceVec i b z)
    _ ≤ 2 * (Real.sqrt (m : ℝ) * dist y z) :=
        mul_le_mul_of_nonneg_left (norm_faceVec_sub_le i b y z) (by norm_num)
    _ = 2 * Real.sqrt (m : ℝ) * dist y z := by ring

private lemma sphere_mem_range_faceChart {m : ℕ} (x : Sphere m) :
    ∃ (i : Fin (m + 1)) (b : Bool) (y : Fin m → ℝ),
      (∀ j : Fin m, y j ∈ Set.Icc (-1 : ℝ) 1) ∧ faceChart i b y = x := by
  have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty := Finset.univ_nonempty
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image Finset.univ (fun j => |x.1 j|) hne
  have hM_pos : 0 < |x.1 i| := by
    by_contra hle
    push_neg at hle
    have hall : ∀ j : Fin (m + 1), x.1 j = 0 := by
      intro j
      have hj : |x.1 j| ≤ |x.1 i| := hi_max j (Finset.mem_univ j)
      exact abs_eq_zero.mp (le_antisymm (hj.trans hle) (abs_nonneg _))
    have hx0 : x.1 = 0 := by ext j; exact hall j
    have hx1 : ‖x.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using x.2
    rw [hx0, norm_zero] at hx1
    norm_num at hx1
  refine ⟨i, decide (0 ≤ x.1 i), fun j => x.1 (i.succAbove j) / |x.1 i|, ?_, ?_⟩
  · intro j
    have hj : |x.1 (i.succAbove j)| ≤ |x.1 i| := hi_max _ (Finset.mem_univ _)
    have hdiv : |x.1 (i.succAbove j) / (|x.1 i|)| ≤ 1 := by
      rw [abs_div, abs_abs]
      exact (div_le_one hM_pos).mpr hj
    exact abs_le.mp hdiv
  · ext t
    have hfv : faceVec i (decide (0 ≤ x.1 i)) (fun j => x.1 (i.succAbove j) / |x.1 i|) =
        |x.1 i|⁻¹ • x.1 := by
      ext j
      simp only [faceVec, WithLp.equiv_symm_pi_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hji : j = i
      · subst hji
        rw [Fin.insertNth_apply_same]
        by_cases h0 : 0 ≤ x.1 j
        · simp only [decide_eq_true_eq.mpr h0, ↓reduceIte, abs_of_nonneg h0]
          have hne0 : x.1 j ≠ 0 := by intro h; rw [h, abs_zero] at hM_pos; exact lt_irrefl _ hM_pos
          exact (inv_mul_cancel₀ hne0).symm
        · push_neg at h0
          simp only [decide_eq_false (not_le.mpr h0), Bool.false_eq_true, ↓reduceIte, abs_of_neg h0]
          have hne0 : x.1 j ≠ 0 := h0.ne
          field_simp
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji
        rw [Fin.insertNth_apply_succAbove]
        ring
    have hnorm : ‖faceVec i (decide (0 ≤ x.1 i)) (fun j => x.1 (i.succAbove j) / |x.1 i|)‖ =
        |x.1 i|⁻¹ := by
      rw [hfv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos)]
      have hx1 : ‖x.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using x.2
      rw [hx1, mul_one]
    change (‖faceVec i (decide (0 ≤ x.1 i)) (fun j => x.1 (i.succAbove j) / |x.1 i|)‖⁻¹ •
      faceVec i (decide (0 ≤ x.1 i)) (fun j => x.1 (i.succAbove j) / |x.1 i|)) t = x.1 t
    rw [hnorm, hfv, inv_inv, smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]

/-- Every Lipschitz map `Sphere m → (Fin k → ℝ)` (`m < k`) misses a point of any closed cube
`∏ j, [c j - ρ, c j + ρ]` (`ρ > 0`). -/
theorem exists_avoid_point_of_lipschitz {m k : ℕ} (hmk : m < k)
    (h : Sphere m → (Fin k → ℝ)) (L : ℝ) (hL0 : 0 ≤ L)
    (hLip : ∀ x y : Sphere m, dist (h x) (h y) ≤ L * dist x y)
    (c : Fin k → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ q : Fin k → ℝ, (∀ j : Fin k, |q j - c j| ≤ ρ) ∧ ∀ x : Sphere m, h x ≠ q := by
  -- Diameter factor D: a subcube of side 2/N in [-1, 1]^m maps to l^∞-diameter ≤ D / N
  set D : ℝ := L * (2 * Real.sqrt (m : ℝ)) * 2
  have hD0 : 0 ≤ D := by positivity
  -- Number of grid indices in one coordinate that can fit in an interval of radius D / N
  -- (diameter 2 * D / N) when grid spacing is ρ / N
  set B : ℕ := Nat.floor (2 * D / ρ) + 2
  have hB_ge : 2 * D / ρ < (B : ℝ) - 1 := by
    have := Nat.lt_floor_add_one (2 * D / ρ)
    push_cast [B]
    linarith
  set N : ℕ := 2 * (m + 1) * B ^ k + 1
  have hN_pos : 0 < N := by omega
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  -- Grid points inside [c j - ρ, c j + ρ] spaced by ρ / N
  let gridPt : (Fin k → Fin N) → (Fin k → ℝ) := fun b j =>
    c j + ((b j : ℕ) : ℝ) * (ρ / (N : ℝ))
  have hgrid_in : ∀ b : Fin k → Fin N, ∀ j : Fin k, |gridPt b j - c j| ≤ ρ := by
    intro b j
    have h1 : 0 ≤ ((b j : ℕ) : ℝ) * (ρ / (N : ℝ)) := by positivity
    have h2 : ((b j : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (b j).isLt.le
    have h3 : ((b j : ℕ) : ℝ) * (ρ / (N : ℝ)) ≤ ρ := by
      calc ((b j : ℕ) : ℝ) * (ρ / (N : ℝ))
          ≤ (N : ℝ) * (ρ / (N : ℝ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ρ := by field_simp
    simp only [gridPt, add_sub_cancel_left, abs_of_nonneg h1]
    exact h3
  -- Subcube centers in [-1, 1]^m: subcube a covers [-1 + 2*a_t/N, -1 + 2*(a_t+1)/N]
  let cubeCenter : (Fin m → Fin N) → (Fin m → ℝ) := fun a t =>
    -1 + (2 * ((a t : ℕ) : ℝ) + 1) / (N : ℝ)
  -- For each (i, s, a), the set of grid indices whose gridPt is within D/N of h(faceChart i s (cubeCenter a))
  let badBox : Fin (m + 1) → Bool → (Fin m → Fin N) → Finset (Fin k → Fin N) := fun i s a =>
    Finset.univ.filter (fun g =>
      ∀ j : Fin k, |gridPt g j - h (faceChart i s (cubeCenter a)) j| ≤ D / (N : ℝ))
  -- Each badBox has cardinality ≤ B ^ k
  have hbadBox_card : ∀ i s a, (badBox i s a).card ≤ B ^ k := by
    intro i s a
    let centerVal := h (faceChart i s (cubeCenter a))
    let coordSet : Fin k → Finset (Fin N) := fun j =>
      Finset.univ.filter (fun u : Fin N =>
        |c j + (u.1 : ℝ) * (ρ / (N : ℝ)) - centerVal j| ≤ D / (N : ℝ))
    have hsub : badBox i s a ⊆ Fintype.piFinset coordSet := by
      intro g hg
      simp only [badBox, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      rw [Fintype.mem_piFinset]
      intro j
      simp only [coordSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hg j
    have hcoord_card : ∀ j : Fin k, (coordSet j).card ≤ B := by
      intro j
      by_cases hne : (coordSet j).Nonempty
      · obtain ⟨u0, hu0, hmin⟩ := Finset.exists_min_image (coordSet j) (fun u : Fin N => u.1) hne
        have hle_B : ∀ u ∈ coordSet j, u.1 < u0.1 + B := by
          intro u hu
          have hge0 : u0.1 ≤ u.1 := hmin u hu
          simp only [coordSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu hu0
          have hdiff : ((u.1 : ℝ) - (u0.1 : ℝ)) * (ρ / (N : ℝ)) ≤ 2 * (D / (N : ℝ)) := by
            have h1 : |((u.1 : ℝ) - (u0.1 : ℝ)) * (ρ / (N : ℝ))| ≤ 2 * (D / (N : ℝ)) := by
              have heq : ((u.1 : ℝ) - (u0.1 : ℝ)) * (ρ / (N : ℝ)) =
                  (c j + (u.1 : ℝ) * (ρ / (N : ℝ)) - centerVal j) -
                  (c j + (u0.1 : ℝ) * (ρ / (N : ℝ)) - centerVal j) := by ring
              rw [heq]
              calc |(c j + (u.1 : ℝ) * (ρ / (N : ℝ)) - centerVal j) -
                    (c j + (u0.1 : ℝ) * (ρ / (N : ℝ)) - centerVal j)|
                  ≤ |c j + (u.1 : ℝ) * (ρ / (N : ℝ)) - centerVal j| +
                    |c j + (u0.1 : ℝ) * (ρ / (N : ℝ)) - centerVal j| := abs_sub _ _
                _ ≤ D / (N : ℝ) + D / (N : ℝ) := add_le_add hu hu0
                _ = 2 * (D / (N : ℝ)) := by ring
            exact (le_abs_self _).trans h1
          have hdiff2 : (u.1 : ℝ) - (u0.1 : ℝ) ≤ 2 * D / ρ := by
            have hpos : 0 < ρ / (N : ℝ) := div_pos hρ hN_posR
            have hmul : (u.1 : ℝ) - (u0.1 : ℝ) ≤ (2 * (D / (N : ℝ))) / (ρ / (N : ℝ)) :=
              (le_div_iff₀ hpos).mpr hdiff
            have hsimp : (2 * (D / (N : ℝ))) / (ρ / (N : ℝ)) = 2 * D / ρ := by
              field_simp
            linarith
          have hltR : (u.1 : ℝ) < (u0.1 : ℝ) + (B : ℝ) := by linarith
          have hltN : (u.1 : ℝ) < ((u0.1 + B : ℕ) : ℝ) := by push_cast; linarith
          exact Nat.cast_lt.mp hltN
        have himg_sub : (coordSet j).image (fun u : Fin N => u.1) ⊆ Finset.Ico u0.1 (u0.1 + B) := by
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
          rw [Finset.mem_Ico]
          exact ⟨hmin u hu, hle_B u hu⟩
        calc (coordSet j).card
            = ((coordSet j).image (fun u : Fin N => u.1)).card := by
              rw [Finset.card_image_of_injective _ Fin.val_injective]
          _ ≤ (Finset.Ico u0.1 (u0.1 + B)).card := Finset.card_le_card himg_sub
          _ = B := by rw [Nat.card_Ico]; omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    calc (badBox i s a).card
        ≤ (Fintype.piFinset coordSet).card := Finset.card_le_card hsub
      _ = ∏ j : Fin k, (coordSet j).card := Fintype.card_piFinset _
      _ ≤ ∏ _j : Fin k, B := Finset.prod_le_prod' (fun j _ => hcoord_card j)
      _ = B ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Total union of all badBoxes has cardinality < N ^ k
  let allBad : Finset (Fin k → Fin N) :=
    Finset.univ.biUnion (fun p : (Fin (m + 1) × Bool) × (Fin m → Fin N) =>
      badBox p.1.1 p.1.2 p.2)
  have hallBad_lt : allBad.card < (Finset.univ : Finset (Fin k → Fin N)).card := by
    have hcard_le : allBad.card ≤
        ∑ p : (Fin (m + 1) × Bool) × (Fin m → Fin N), (badBox p.1.1 p.1.2 p.2).card :=
      Finset.card_biUnion_le
    have hsum_le : ∑ p : (Fin (m + 1) × Bool) × (Fin m → Fin N), (badBox p.1.1 p.1.2 p.2).card ≤
        (2 * (m + 1) * B ^ k) * N ^ m := by
      calc ∑ p : (Fin (m + 1) × Bool) × (Fin m → Fin N), (badBox p.1.1 p.1.2 p.2).card
          ≤ ∑ _p : (Fin (m + 1) × Bool) × (Fin m → Fin N), B ^ k :=
            Finset.sum_le_sum (fun p _ => hbadBox_card p.1.1 p.1.2 p.2)
        _ = Fintype.card ((Fin (m + 1) × Bool) × (Fin m → Fin N)) * B ^ k := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = (2 * (m + 1) * B ^ k) * N ^ m := by
            simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_pi,
              Finset.prod_const, Finset.card_univ]
            ring
    have huniv_card : (Finset.univ : Finset (Fin k → Fin N)).card = N ^ k := by
      simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const]
    rw [huniv_card]
    have hpow_ge : N * N ^ m ≤ N ^ k := by
      have hm1 : m + 1 ≤ k := hmk
      calc N * N ^ m = N ^ (m + 1) := by rw [pow_succ']
        _ ≤ N ^ k := Nat.pow_le_pow_right hN_pos hm1
    have hNm_pos : 0 < N ^ m := Nat.pow_pos hN_pos
    have hstrict : (2 * (m + 1) * B ^ k) * N ^ m < N * N ^ m :=
      Nat.mul_lt_mul_of_pos_right (by omega) hNm_pos
    omega
  -- Pick a grid index g₀ not in allBad
  have hex_good : ∃ g₀ : Fin k → Fin N, g₀ ∉ allBad := by
    by_contra hall
    push_neg at hall
    have hsub : (Finset.univ : Finset (Fin k → Fin N)) ⊆ allBad := fun g _ => hall g
    exact absurd (Finset.card_le_card hsub) (not_le.mpr hallBad_lt)
  obtain ⟨g₀, hg₀⟩ := hex_good
  refine ⟨gridPt g₀, hgrid_in g₀, ?_⟩
  intro x hxeq
  obtain ⟨i, s, y, hy, rfl⟩ := sphere_mem_range_faceChart x
  -- Find the subcube index a : Fin m → Fin N containing y
  have ha_ex : ∀ t : Fin m, ∃ u : Fin N, |y t - (-1 + (2 * (u.1 : ℝ) + 1) / (N : ℝ))| ≤ 1 / (N : ℝ) := by
    intro t
    have hyt := hy t
    let idx : ℕ := min (N - 1) (Nat.floor ((y t + 1) * (N : ℝ) / 2))
    have hidx_lt : idx < N := by omega
    refine ⟨⟨idx, hidx_lt⟩, ?_⟩
    set v : ℝ := (y t + 1) * (N : ℝ) / 2
    have hv0 : 0 ≤ v := by
      have : 0 ≤ y t + 1 := by linarith [hyt.1]
      positivity
    have hvN : v ≤ (N : ℝ) := by
      have h1 : y t + 1 ≤ 2 := by linarith [hyt.2]
      calc (y t + 1) * (N : ℝ) / 2
          ≤ 2 * (N : ℝ) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hN_posR.le) (by norm_num)
        _ = (N : ℝ) := by ring
    have hidx_bounds : (idx : ℝ) ≤ v ∧ v ≤ (idx : ℝ) + 1 := by
      by_cases hfl : Nat.floor v ≤ N - 1
      · have hidx_eq : idx = Nat.floor v := Nat.min_eq_right hfl
        rw [hidx_eq]
        exact ⟨Nat.floor_le hv0, (Nat.lt_floor_add_one v).le⟩
      · push_neg at hfl
        have hidx_eq : idx = N - 1 := Nat.min_eq_left hfl.le
        rw [hidx_eq]
        have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub hN_pos]; simp
        rw [hN1]
        have hflN : (N : ℝ) ≤ v := by
          have h1 : N ≤ Nat.floor v := by omega
          exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hv0)
        exact ⟨by linarith, by linarith⟩
    rw [abs_le]
    have hdiff_eq : y t - (-1 + (2 * (idx : ℝ) + 1) / (N : ℝ)) =
        (2 * v - (2 * (idx : ℝ) + 1)) / (N : ℝ) := by
      simp only [v]
      field_simp
      ring
    rw [hdiff_eq]
    constructor
    · rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith [hidx_bounds.1]) hN_posR.le
    · exact div_le_div_of_nonneg_right (by linarith [hidx_bounds.2]) hN_posR.le
  choose a ha using ha_ex
  have hdist_y : dist y (cubeCenter a) ≤ 1 / (N : ℝ) := by
    rw [dist_pi_le_iff (by positivity)]
    intro t
    simpa [Real.dist_eq, cubeCenter] using ha t
  have hdist_h : dist (h (faceChart i s y)) (h (faceChart i s (cubeCenter a))) ≤ D / (N : ℝ) := by
    calc dist (h (faceChart i s y)) (h (faceChart i s (cubeCenter a)))
        ≤ L * dist (faceChart i s y) (faceChart i s (cubeCenter a)) := hLip _ _
      _ ≤ L * (2 * Real.sqrt (m : ℝ) * dist y (cubeCenter a)) :=
          mul_le_mul_of_nonneg_left (dist_faceChart_le i s y (cubeCenter a)) hL0
      _ ≤ L * (2 * Real.sqrt (m : ℝ) * (1 / (N : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hL0
          exact mul_le_mul_of_nonneg_left hdist_y (by positivity)
      _ ≤ D / (N : ℝ) := by
          simp only [D]
          have hnn : 0 ≤ L * (2 * Real.sqrt (m : ℝ)) / (N : ℝ) := by positivity
          have heq : L * (2 * Real.sqrt (m : ℝ) * (1 / (N : ℝ))) =
              L * (2 * Real.sqrt (m : ℝ)) / (N : ℝ) := by ring
          have heq2 : L * (2 * Real.sqrt (m : ℝ)) * 2 / (N : ℝ) =
              2 * (L * (2 * Real.sqrt (m : ℝ)) / (N : ℝ)) := by ring
          linarith
  have hg₀_mem : g₀ ∈ allBad := by
    rw [Finset.mem_biUnion]
    refine ⟨((i, s), a), Finset.mem_univ _, ?_⟩
    simp only [badBox, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    rw [← hxeq]
    have hj := dist_le_pi_dist (h (faceChart i s y)) (h (faceChart i s (cubeCenter a))) j
    simpa [Real.dist_eq] using hj.trans hdist_h
  exact hg₀ hg₀_mem

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Avoid
