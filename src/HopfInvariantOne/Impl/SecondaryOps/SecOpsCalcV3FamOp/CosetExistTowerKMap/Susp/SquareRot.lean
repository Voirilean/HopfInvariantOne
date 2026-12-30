import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.UnitInterval

/-!
# Boundary-Preserving 90-Degree Rotation Homotopy of the Unit Square

Constructs a continuous homotopy `squareRot : C(unitInterval × (unitInterval × unitInterval), unitInterval × unitInterval)`
between the identity `(s, t) ↦ (s, t)` and the quarter-turn `(s, t) ↦ (1 - t, s)` that maps
the boundary `∂([0, 1]²)` into itself at every time `θ ∈ [0, 1]`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerKMap.Susp.SquareRot

/-- `L∞`-norm-preserving rotation of `ℝ²` by angle `θ`. -/
private noncomputable def rotLinf (θ u v : ℝ) : ℝ × ℝ :=
  let r := max |u| |v|
  let u' := u * Real.cos θ - v * Real.sin θ
  let v' := u * Real.sin θ + v * Real.cos θ
  let r' := max |u'| |v'|
  if r' = 0 then (0, 0) else ((r / r') * u', (r / r') * v')

private lemma rotLinf_norm_sq (θ u v : ℝ) :
    (u * Real.cos θ - v * Real.sin θ) ^ 2 + (u * Real.sin θ + v * Real.cos θ) ^ 2 =
      u ^ 2 + v ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ
  nlinarith

private lemma rotLinf_r'_eq_zero_iff (θ u v : ℝ) :
    max |u * Real.cos θ - v * Real.sin θ| |u * Real.sin θ + v * Real.cos θ| = 0 ↔
      u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have h1 : |u * Real.cos θ - v * Real.sin θ| = 0 :=
      le_antisymm (le_trans (le_max_left _ _) (le_of_eq h)) (abs_nonneg _)
    have h2 : |u * Real.sin θ + v * Real.cos θ| = 0 :=
      le_antisymm (le_trans (le_max_right _ _) (le_of_eq h)) (abs_nonneg _)
    rw [abs_eq_zero] at h1 h2
    have hsq := rotLinf_norm_sq θ u v
    rw [h1, h2] at hsq
    constructor <;> nlinarith
  · rintro ⟨rfl, rfl⟩
    simp

private lemma rotLinf_max_abs (θ u v : ℝ) :
    max |(rotLinf θ u v).1| |(rotLinf θ u v).2| = max |u| |v| := by
  unfold rotLinf
  dsimp only
  set r := max |u| |v|
  set u' := u * Real.cos θ - v * Real.sin θ
  set v' := u * Real.sin θ + v * Real.cos θ
  set r' := max |u'| |v'|
  by_cases hr' : r' = 0
  · rw [if_pos hr']
    obtain ⟨rfl, rfl⟩ := (rotLinf_r'_eq_zero_iff θ u v).mp hr'
    simp [r]
  · rw [if_neg hr']
    have hr_nn : 0 ≤ r := le_trans (abs_nonneg u) (le_max_left _ _)
    have hr'_pos : 0 < r' := lt_of_le_of_ne (le_trans (abs_nonneg u') (le_max_left _ _)) (Ne.symm hr')
    have hq_nn : 0 ≤ r / r' := div_nonneg hr_nn (le_of_lt hr'_pos)
    rw [abs_mul, abs_mul, abs_of_nonneg hq_nn, ← mul_max_of_nonneg _ _ hq_nn]
    exact div_mul_cancel₀ r hr'

private lemma rotLinf_zero (u v : ℝ) : rotLinf 0 u v = (u, v) := by
  unfold rotLinf
  simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, sub_zero, zero_add]
  by_cases h : max |u| |v| = 0
  · rw [if_pos h]
    have h1 : |u| = 0 := le_antisymm (le_trans (le_max_left _ _) (le_of_eq h)) (abs_nonneg _)
    have h2 : |v| = 0 := le_antisymm (le_trans (le_max_right _ _) (le_of_eq h)) (abs_nonneg _)
    rw [abs_eq_zero] at h1 h2; exact Prod.ext h1.symm h2.symm
  · rw [if_neg h, div_self h, one_mul, one_mul]

private lemma rotLinf_pi_div_two (u v : ℝ) : rotLinf (Real.pi / 2) u v = (-v, u) := by
  unfold rotLinf
  simp only [Real.cos_pi_div_two, mul_zero, Real.sin_pi_div_two, mul_one, zero_sub, add_zero, abs_neg]
  have hmax : max |v| |u| = max |u| |v| := max_comm _ _
  rw [hmax]
  by_cases h : max |u| |v| = 0
  · rw [if_pos h]
    have h1 : |u| = 0 := le_antisymm (le_trans (le_max_left _ _) (le_of_eq h)) (abs_nonneg _)
    have h2 : |v| = 0 := le_antisymm (le_trans (le_max_right _ _) (le_of_eq h)) (abs_nonneg _)
    rw [abs_eq_zero] at h1 h2; simp [h1, h2]
  · rw [if_neg h, div_self h, one_mul, one_mul]

private lemma continuous_rotLinf : Continuous (fun p : ℝ × ℝ × ℝ => rotLinf p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨θ₀, u₀, v₀⟩
  by_cases h0 : u₀ = 0 ∧ v₀ = 0
  · rcases h0 with ⟨rfl, rfl⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    rintro ⟨θ, u, v⟩ hdist
    have hu : |u| < ε := by
      have h1 := lt_of_le_of_lt (le_max_right _ _) hdist
      have h2 := lt_of_le_of_lt (le_max_left _ _) h1
      simpa [Real.dist_eq] using h2
    have hv : |v| < ε := by
      have h1 := lt_of_le_of_lt (le_max_right _ _) hdist
      have h2 := lt_of_le_of_lt (le_max_right _ _) h1
      simpa [Real.dist_eq] using h2
    have hmax := rotLinf_max_abs θ u v
    have hval0 : rotLinf θ₀ 0 0 = (0, 0) := by unfold rotLinf; simp
    rw [hval0, Prod.dist_eq]
    simpa [Real.dist_eq, hmax] using max_lt hu hv
  · have hr'_ne : max |u₀ * Real.cos θ₀ - v₀ * Real.sin θ₀|
        |u₀ * Real.sin θ₀ + v₀ * Real.cos θ₀| ≠ 0 :=
      mt (rotLinf_r'_eq_zero_iff θ₀ u₀ v₀).mp h0
    let f : ℝ × ℝ × ℝ → ℝ × ℝ := fun p =>
      let r := max |p.2.1| |p.2.2|
      let u' := p.2.1 * Real.cos p.1 - p.2.2 * Real.sin p.1
      let v' := p.2.1 * Real.sin p.1 + p.2.2 * Real.cos p.1
      let r' := max |u'| |v'|
      ((r / r') * u', (r / r') * v')
    have hf_cont : ContinuousAt f (θ₀, u₀, v₀) := by
      have h1 : ContinuousAt (fun p : ℝ × ℝ × ℝ => max |p.2.1| |p.2.2|) (θ₀, u₀, v₀) := by fun_prop
      have h2 : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
          p.2.1 * Real.cos p.1 - p.2.2 * Real.sin p.1) (θ₀, u₀, v₀) := by fun_prop
      have h3 : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
          p.2.1 * Real.sin p.1 + p.2.2 * Real.cos p.1) (θ₀, u₀, v₀) := by fun_prop
      have h4 : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
          max |p.2.1 * Real.cos p.1 - p.2.2 * Real.sin p.1|
            |p.2.1 * Real.sin p.1 + p.2.2 * Real.cos p.1|) (θ₀, u₀, v₀) := by fun_prop
      exact ((h1.div h4 hr'_ne).mul h2).prod ((h1.div h4 hr'_ne).mul h3)
    have hopen : IsOpen {p : ℝ × ℝ × ℝ |
        max |p.2.1 * Real.cos p.1 - p.2.2 * Real.sin p.1|
          |p.2.1 * Real.sin p.1 + p.2.2 * Real.cos p.1| ≠ 0} := by
      refine isOpen_ne.preimage ?_; fun_prop
    refine hf_cont.congr ?_
    filter_upwards [hopen.mem_nhds hr'_ne] with p hp
    unfold rotLinf f
    dsimp only at hp ⊢
    rw [if_neg hp]

/-- Boundary-preserving quarter-turn homotopy on `[0, 1]²`. -/
noncomputable def squareRot :
    C(unitInterval × (unitInterval × unitInterval), unitInterval × unitInterval) where
  toFun p :=
    let res := rotLinf ((p.1 : ℝ) * (Real.pi / 2)) (2 * (p.2.1 : ℝ) - 1) (2 * (p.2.2 : ℝ) - 1)
    have hle : max |res.1| |res.2| ≤ 1 := by
      rw [rotLinf_max_abs]
      refine max_le (abs_le.mpr ⟨by linarith [p.2.1.2.1], by linarith [p.2.1.2.2]⟩)
        (abs_le.mpr ⟨by linarith [p.2.2.2.1], by linarith [p.2.2.2.2]⟩)
    have h1 := abs_le.mp (le_trans (le_max_left _ _) hle)
    have h2 := abs_le.mp (le_trans (le_max_right _ _) hle)
    (⟨(res.1 + 1) / 2, ⟨by linarith, by linarith⟩⟩,
     ⟨(res.2 + 1) / 2, ⟨by linarith, by linarith⟩⟩)
  continuous_toFun := by
    have hbase : Continuous (fun p : unitInterval × (unitInterval × unitInterval) =>
        rotLinf ((p.1 : ℝ) * (Real.pi / 2)) (2 * (p.2.1 : ℝ) - 1) (2 * (p.2.2 : ℝ) - 1)) := by
      have h1 : Continuous (fun p : unitInterval × (unitInterval × unitInterval) =>
          (p.1 : ℝ) * (Real.pi / 2)) :=
        (continuous_subtype_val.comp continuous_fst).mul continuous_const
      have h2 : Continuous (fun p : unitInterval × (unitInterval × unitInterval) =>
          2 * (p.2.1 : ℝ) - 1) :=
        (continuous_const.mul (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).sub
          continuous_const
      have h3 : Continuous (fun p : unitInterval × (unitInterval × unitInterval) =>
          2 * (p.2.2 : ℝ) - 1) :=
        (continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).sub
          continuous_const
      exact continuous_rotLinf.comp (h1.prod_mk (h2.prod_mk h3))
    exact (Continuous.subtype_mk (((continuous_fst.comp hbase).add continuous_const).div_const 2) _).prod_mk
      (Continuous.subtype_mk (((continuous_snd.comp hbase).add continuous_const).div_const 2) _)

lemma squareRot_zero (s t : unitInterval) : squareRot (0, (s, t)) = (s, t) := by
  apply Prod.ext <;> apply Subtype.ext
  · change ((rotLinf (0 * (Real.pi / 2)) (2 * (s : ℝ) - 1) (2 * (t : ℝ) - 1)).1 + 1) / 2 = (s : ℝ)
    rw [zero_mul, rotLinf_zero]; ring
  · change ((rotLinf (0 * (Real.pi / 2)) (2 * (s : ℝ) - 1) (2 * (t : ℝ) - 1)).2 + 1) / 2 = (t : ℝ)
    rw [zero_mul, rotLinf_zero]; ring

lemma squareRot_one (s t : unitInterval) : squareRot (1, (s, t)) = (unitInterval.symm t, s) := by
  apply Prod.ext <;> apply Subtype.ext
  · change ((rotLinf (1 * (Real.pi / 2)) (2 * (s : ℝ) - 1) (2 * (t : ℝ) - 1)).1 + 1) / 2 = 1 - (t : ℝ)
    rw [one_mul, rotLinf_pi_div_two]; ring
  · change ((rotLinf (1 * (Real.pi / 2)) (2 * (s : ℝ) - 1) (2 * (t : ℝ) - 1)).2 + 1) / 2 = (s : ℝ)
    rw [one_mul, rotLinf_pi_div_two]; ring

lemma squareRot_boundary (θ s t : unitInterval)
    (h : s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) :
    (squareRot (θ, (s, t))).1 = 0 ∨ (squareRot (θ, (s, t))).1 = 1 ∨
      (squareRot (θ, (s, t))).2 = 0 ∨ (squareRot (θ, (s, t))).2 = 1 := by
  set res := rotLinf ((θ : ℝ) * (Real.pi / 2)) (2 * (s : ℝ) - 1) (2 * (t : ℝ) - 1)
  have hmax_in : max |2 * (s : ℝ) - 1| |2 * (t : ℝ) - 1| = 1 := by
    have hs_le : |2 * (s : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
    have ht_le : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    rcases h with rfl | rfl | rfl | rfl
    · exact le_antisymm (max_le hs_le ht_le) (by norm_num [le_max_left])
    · exact le_antisymm (max_le hs_le ht_le) (by norm_num [le_max_left])
    · exact le_antisymm (max_le hs_le ht_le) (by norm_num [le_max_right])
    · exact le_antisymm (max_le hs_le ht_le) (by norm_num [le_max_right])
  have hmax_out : max |res.1| |res.2| = 1 := by
    rw [rotLinf_max_abs, hmax_in]
  rcases max_choice |res.1| |res.2| with h1 | h2
  · rw [h1] at hmax_out
    rcases eq_or_eq_neg_of_abs_eq hmax_out with hpos | hneg
    · right; left; apply Subtype.ext; change (res.1 + 1) / 2 = 1; linarith
    · left; apply Subtype.ext; change (res.1 + 1) / 2 = 0; linarith
  · rw [h2] at hmax_out
    rcases eq_or_eq_neg_of_abs_eq hmax_out with hpos | hneg
    · right; right; right; apply Subtype.ext; change (res.2 + 1) / 2 = 1; linarith
    · right; right; left; apply Subtype.ext; change (res.2 + 1) / 2 = 0; linarith

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerKMap.Susp.SquareRot
