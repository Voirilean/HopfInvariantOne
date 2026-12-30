import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux

/-!
# Cylinder-to-Ball, Nullhomotopy Extension, and Horn Retraction

1. `ballProdIntervalHomeo d : ClosedBall d × unitInterval ≃ₜ ClosedBall (d + 1)` sending
   `(∂D^d × I) ∪ (D^d × {0, 1})` onto `Sphere d`.
2. `extendFromSphere`: extend a nullhomotopic map `Sphere k → B` to `ClosedBall (k + 1) → B`.
3. `hornRetract d`: continuous retraction of `ClosedBall (d + 1) × I` onto
   `(ClosedBall (d + 1) × {0}) ∪ (Sphere d × I)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced

open Classical
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux

private lemma euclid_symm_apply' {d : ℕ} (f : Fin d → ℝ) (i : Fin d) :
    (EuclideanSpace.equiv (Fin d) ℝ).symm f i = f i := rfl

private lemma norm_le_one_closedBall {d : ℕ} (w : ClosedBall d) : ‖w.1‖ ≤ 1 := by
  have h := Metric.mem_closedBall.mp w.2
  rwa [dist_zero_right] at h

/-! ### 1. Cylinder-to-ball homeomorphism `D^d × I ≃ₜ D^{d+1}` -/

private noncomputable def cylVec {d : ℕ} (p : ClosedBall d × unitInterval) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
    (Fin.snoc (fun i : Fin d => p.1.1 i) (2 * (p.2 : ℝ) - 1))

private noncomputable def cylGauge {d : ℕ} (p : ClosedBall d × unitInterval) : ℝ :=
  max ‖p.1.1‖ |2 * (p.2 : ℝ) - 1|

private lemma cylVec_continuous (d : ℕ) : Continuous (@cylVec d) := by
  refine (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun k => ?_
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp only [Fin.snoc_last]
    exact (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)

private lemma cylGauge_continuous (d : ℕ) : Continuous (@cylGauge d) :=
  (continuous_subtype_val.comp continuous_fst).norm.max
    (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const).abs)

private lemma cylGauge_eq_zero_iff {d : ℕ} (p : ClosedBall d × unitInterval) :
    cylGauge p = 0 ↔ cylVec p = 0 := by
  unfold cylGauge
  have h1 : 0 ≤ ‖p.1.1‖ := norm_nonneg _
  have h2 : 0 ≤ |2 * (p.2 : ℝ) - 1| := abs_nonneg _
  constructor
  · intro h
    have hx0 : p.1.1 = 0 := norm_eq_zero.mp (le_antisymm (h ▸ le_max_left _ _) h1)
    have hy0 : 2 * (p.2 : ℝ) - 1 = 0 := abs_eq_zero.mp (le_antisymm (h ▸ le_max_right _ _) h2)
    ext k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp [cylVec, hy0]
    · simp [cylVec, hx0]
  · intro h
    have hx : p.1.1 = 0 := by
      ext i
      have hi : cylVec p i.castSucc = 0 := by rw [h]; rfl
      simpa [cylVec] using hi
    have hy : 2 * (p.2 : ℝ) - 1 = 0 := by
      have hl : cylVec p (Fin.last d) = 0 := by rw [h]; rfl
      simpa [cylVec] using hl
    simp [hx, hy]

private noncomputable def cylToBallRaw {d : ℕ} (p : ClosedBall d × unitInterval) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  if cylVec p = 0 then 0 else (cylGauge p / ‖cylVec p‖) • cylVec p

private lemma norm_cylToBallRaw {d : ℕ} (p : ClosedBall d × unitInterval) :
    ‖cylToBallRaw p‖ = cylGauge p := by
  unfold cylToBallRaw
  by_cases hv : cylVec p = 0
  · simp [hv, (cylGauge_eq_zero_iff p).mpr hv]
  · have hg : 0 ≤ cylGauge p := le_max_of_le_left (norm_nonneg _)
    simp only [hv, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_nonneg hg, abs_of_nonneg (norm_nonneg _)]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)

private lemma cylToBallRaw_continuous (d : ℕ) : Continuous (@cylToBallRaw d) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hv : cylVec p = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hgc := (cylGauge_continuous d).continuousAt (x := p)
    rw [Metric.continuousAt_iff] at hgc
    obtain ⟨δ, hδ, hball⟩ := hgc ε hε
    refine ⟨δ, hδ, fun q hq => ?_⟩
    rw [dist_eq_norm, show cylToBallRaw p = 0 by simp [cylToBallRaw, hv], sub_zero, norm_cylToBallRaw]
    have hg0 : cylGauge p = 0 := (cylGauge_eq_zero_iff p).mpr hv
    have hg_nonneg : 0 ≤ cylGauge q := le_max_of_le_left (norm_nonneg _)
    have hdist := hball hq
    rw [Real.dist_eq, hg0, sub_zero, abs_of_nonneg hg_nonneg] at hdist
    exact hdist
  · have hopen : IsOpen { q : ClosedBall d × unitInterval | cylVec q ≠ 0 } :=
      isOpen_ne.preimage (cylVec_continuous d)
    have hcont : ContinuousAt (fun q : ClosedBall d × unitInterval =>
        (cylGauge q / ‖cylVec q‖) • cylVec q) p :=
      ((cylGauge_continuous d).continuousAt.div
        ((cylVec_continuous d).norm.continuousAt) (norm_ne_zero_iff.mpr hv)).smul
        (cylVec_continuous d).continuousAt
    refine hcont.congr ?_
    filter_upwards [hopen.mem_nhds hv] with q hq
    simp [cylToBallRaw, hq]

private noncomputable def cylToBall {d : ℕ} (p : ClosedBall d × unitInterval) : ClosedBall (d + 1) :=
  ⟨cylToBallRaw p, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_cylToBallRaw]
    unfold cylGauge
    apply max_le
    · exact norm_le_one_closedBall p.1
    · rw [abs_le]; constructor <;> linarith [p.2.2.1, p.2.2.2]⟩

private noncomputable def ballInit {d : ℕ} (w : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => w i.castSucc)

private lemma ballInit_max_pos {d : ℕ} {w : EuclideanSpace ℝ (Fin (d + 1))} (hw : w ≠ 0) :
    0 < max ‖ballInit w‖ |w (Fin.last d)| := by
  by_contra hle; push_neg at hle
  have h1 : ballInit w = 0 := norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (norm_nonneg _))
  have h2 : w (Fin.last d) = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
  apply hw; ext k
  refine Fin.lastCases h2 (fun i => ?_) k
  have : ballInit w i = 0 := by rw [h1]; rfl
  simpa [ballInit] using this

private noncomputable def ballToCyl {d : ℕ} (w : ClosedBall (d + 1)) :
    ClosedBall d × unitInterval :=
  if hw : w.1 = 0 then
    (⟨0, by simp⟩, ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩)
  else
    let w' := ballInit w.1
    let r := max ‖w'‖ |w.1 (Fin.last d)|
    let s := ‖w.1‖ / r
    (⟨s • w', by
      have hr : 0 < r := ballInit_max_pos hw
      have hw1 : ‖w.1‖ ≤ 1 := norm_le_one_closedBall w
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (norm_nonneg _) (le_of_lt hr))]
      calc (‖w.1‖ / r) * ‖w'‖ = ‖w.1‖ * (‖w'‖ / r) := by ring
        _ ≤ ‖w.1‖ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hr).mpr (le_max_left _ _)) (norm_nonneg _)
        _ ≤ 1 := by linarith⟩,
     ⟨(s * w.1 (Fin.last d) + 1) / 2, by
      have hr : 0 < r := ballInit_max_pos hw
      have hw1 : ‖w.1‖ ≤ 1 := norm_le_one_closedBall w
      have habs : |s * w.1 (Fin.last d)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (div_nonneg (norm_nonneg _) (le_of_lt hr))]
        calc (‖w.1‖ / r) * |w.1 (Fin.last d)| = ‖w.1‖ * (|w.1 (Fin.last d)| / r) := by ring
          _ ≤ ‖w.1‖ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hr).mpr (le_max_right _ _)) (norm_nonneg _)
          _ ≤ 1 := by linarith
      rw [abs_le] at habs; constructor <;> linarith⟩)

private lemma ballToCyl_left_inv {d : ℕ} (p : ClosedBall d × unitInterval) :
    ballToCyl (cylToBall p) = p := by
  by_cases hv : cylVec p = 0
  · have hraw : (cylToBall p).1 = 0 := by simp [cylToBall, cylToBallRaw, hv]
    simp only [ballToCyl, hraw, ↓reduceDIte]
    have hx : p.1.1 = 0 := by
      ext i
      have hi : cylVec p i.castSucc = 0 := by rw [hv]; rfl
      simpa [cylVec] using hi
    have hy : 2 * (p.2 : ℝ) - 1 = 0 := by
      have hl : cylVec p (Fin.last d) = 0 := by rw [hv]; rfl
      simpa [cylVec] using hl
    exact Prod.ext (Subtype.ext hx.symm) (Subtype.ext (by change (1 : ℝ) / 2 = (p.2 : ℝ); linarith))
  · have hg_pos : 0 < cylGauge p :=
      lt_of_le_of_ne (le_max_of_le_left (norm_nonneg _)) (Ne.symm (mt (cylGauge_eq_zero_iff p).mp hv))
    have hnv : 0 < ‖cylVec p‖ := norm_pos_iff.mpr hv
    set c : ℝ := cylGauge p / ‖cylVec p‖
    have hc_pos : 0 < c := div_pos hg_pos hnv
    have hnorm : ‖(cylToBall p).1‖ = cylGauge p := norm_cylToBallRaw p
    have hw_ne : (cylToBall p).1 ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hnorm; linarith
    have hinit : ballInit (cylToBall p).1 = c • p.1.1 := by
      ext i
      change (cylToBallRaw p) i.castSucc = _
      rw [cylToBallRaw, if_neg hv]
      simp [cylVec, c, euclid_symm_apply']
    have hlast : (cylToBall p).1 (Fin.last d) = c * (2 * (p.2 : ℝ) - 1) := by
      change (cylToBallRaw p) (Fin.last d) = _
      rw [cylToBallRaw, if_neg hv]
      simp [cylVec, c, euclid_symm_apply']
    have hr : max ‖ballInit (cylToBall p).1‖ |(cylToBall p).1 (Fin.last d)| = c * cylGauge p := by
      rw [hinit, hlast, norm_smul, abs_mul, Real.norm_eq_abs, abs_of_pos hc_pos,
        ← mul_max_of_nonneg _ _ (le_of_lt hc_pos)]
      rfl
    have hs_eq : ‖(cylToBall p).1‖ / max ‖ballInit (cylToBall p).1‖ |(cylToBall p).1 (Fin.last d)| = c⁻¹ := by
      rw [hnorm, hr]; field_simp [ne_of_gt hg_pos, ne_of_gt hc_pos]; ring
    simp only [ballToCyl, hw_ne, ↓reduceDIte]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (‖(cylToBall p).1‖ / _) • ballInit (cylToBall p).1 = p.1.1
      rw [hs_eq, hinit, smul_smul, inv_mul_cancel₀ (ne_of_gt hc_pos), one_smul]
    · change ((‖(cylToBall p).1‖ / _) * (cylToBall p).1 (Fin.last d) + 1) / 2 = (p.2 : ℝ)
      rw [hs_eq, hlast, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc_pos), one_mul]; ring

private lemma ballToCyl_right_inv {d : ℕ} (w : ClosedBall (d + 1)) :
    cylToBall (ballToCyl w) = w := by
  apply Subtype.ext
  change cylToBallRaw (ballToCyl w) = w.1
  by_cases hw : w.1 = 0
  · have hv : cylVec (ballToCyl w) = 0 := by
      ext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp [ballToCyl, hw, cylVec]
      · simp [ballToCyl, hw, cylVec]
    rw [hw, cylToBallRaw, if_pos hv]
  · set w' := ballInit w.1
    set r := max ‖w'‖ |w.1 (Fin.last d)|
    have hr : 0 < r := ballInit_max_pos hw
    have hnw : 0 < ‖w.1‖ := norm_pos_iff.mpr hw
    set s := ‖w.1‖ / r
    have hs : 0 < s := div_pos hnw hr
    have hvec : cylVec (ballToCyl w) = s • w.1 := by
      ext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [cylVec, ballToCyl, hw, ↓reduceDIte, euclid_symm_apply',
          Fin.snoc_last, PiLp.smul_apply, smul_eq_mul]
        change 2 * ((s * w.1 (Fin.last d) + 1) / 2) - 1 = s * w.1 (Fin.last d); ring
      · simp only [cylVec, ballToCyl, hw, ↓reduceDIte, euclid_symm_apply',
          Fin.snoc_castSucc, PiLp.smul_apply, smul_eq_mul]
        rfl
    have hv_ne : cylVec (ballToCyl w) ≠ 0 := by rw [hvec]; exact smul_ne_zero (ne_of_gt hs) hw
    have hg : cylGauge (ballToCyl w) = ‖w.1‖ := by
      unfold cylGauge; simp only [ballToCyl, hw, ↓reduceDIte]
      change max ‖s • w'‖ |2 * ((s * w.1 (Fin.last d) + 1) / 2) - 1| = ‖w.1‖
      have hring : 2 * ((s * w.1 (Fin.last d) + 1) / 2) - 1 = s * w.1 (Fin.last d) := by ring
      rw [hring, norm_smul, abs_mul, Real.norm_eq_abs, abs_of_pos hs,
        ← mul_max_of_nonneg _ _ (le_of_lt hs)]
      exact div_mul_cancel₀ _ (ne_of_gt hr)
    rw [cylToBallRaw, if_neg hv_ne, hg, hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hs, smul_smul]
    have hcoef : ‖w.1‖ / (s * ‖w.1‖) * s = 1 := by field_simp [ne_of_gt hs, ne_of_gt hnw]; ring
    rw [hcoef, one_smul]

/-- Gauge homeomorphism `ClosedBall d × unitInterval ≃ₜ ClosedBall (d + 1)`. -/
noncomputable def ballProdIntervalHomeo (d : ℕ) :
    ClosedBall d × unitInterval ≃ₜ ClosedBall (d + 1) :=
  letI : CompactSpace (ClosedBall d) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  Continuous.homeoOfEquivCompactToT2
    (f :=
      { toFun := cylToBall
        invFun := ballToCyl
        left_inv := ballToCyl_left_inv
        right_inv := ballToCyl_right_inv })
    (Continuous.subtype_mk (cylToBallRaw_continuous d) _)

lemma ballProdIntervalHomeo_boundary_iff {d : ℕ} (p : ClosedBall d × unitInterval) :
    ‖(ballProdIntervalHomeo d p).1‖ = 1 ↔ ‖p.1.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 := by
  change ‖cylToBallRaw p‖ = 1 ↔ _
  rw [norm_cylToBallRaw]; unfold cylGauge
  have h1 : ‖p.1.1‖ ≤ 1 := norm_le_one_closedBall p.1
  have h2 : |2 * (p.2 : ℝ) - 1| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [p.2.2.1, p.2.2.2]
  constructor
  · intro h
    rcases max_choice ‖p.1.1‖ |2 * (p.2 : ℝ) - 1| with hm | hm
    · left; linarith
    · right; rw [hm] at h
      rcases eq_or_eq_neg_of_abs_eq h with hpos | hneg
      · right; apply Subtype.ext; change (p.2 : ℝ) = 1; linarith
      · left; apply Subtype.ext; change (p.2 : ℝ) = 0; linarith
  · rintro (hx | h0 | h1')
    · exact le_antisymm (max_le h1 h2) (le_max_of_le_left hx.ge)
    · have : |2 * (p.2 : ℝ) - 1| = 1 := by rw [h0]; norm_num
      exact le_antisymm (max_le h1 h2) (le_max_of_le_right this.ge)
    · have : |2 * (p.2 : ℝ) - 1| = 1 := by rw [h1']; norm_num
      exact le_antisymm (max_le h1 h2) (le_max_of_le_right this.ge)

/-! ### 2. Nullhomotopy extension from `Sphere k` to `ClosedBall (k + 1)` -/

theorem extendFromSphere {k : ℕ} {B : Type} [TopologicalSpace B] (b₁ : B)
    (G : C(Sphere k, B)) (hG : ContinuousMap.Homotopic G (ContinuousMap.const (Sphere k) b₁)) :
    ∃ F : C(ClosedBall (k + 1), B), ∀ u : Sphere k, F (sphereToClosedBall k u) = G u := by
  obtain ⟨H⟩ := hG
  let F_fun : ClosedBall (k + 1) → B := fun w =>
    if hw : ‖w.1‖ = 0 then b₁
    else H (⟨1 - ‖w.1‖, by
      have hw1 : ‖w.1‖ ≤ 1 := norm_le_one_closedBall w
      exact ⟨by linarith, by linarith [norm_nonneg w.1]⟩⟩,
      ⟨(‖w.1‖)⁻¹ • w.1, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hw]⟩)
  have hcont : Continuous F_fun := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : ‖w.1‖ = 0
    · rw [ContinuousAt, tendsto_nhds]
      intro U hU hmem
      have hFb : F_fun w = b₁ := by simp [F_fun, hw]
      rw [hFb] at hmem
      have hpre : IsOpen (H ⁻¹' U) := hU.preimage H.continuous
      have hslice : ({(1 : unitInterval)} ×ˢ (Set.univ : Set (Sphere k))) ⊆ H ⁻¹' U := by
        rintro ⟨t, u⟩ ⟨ht, _⟩
        rw [Set.mem_singleton_iff] at ht; subst ht
        simpa [H.apply_one] using hmem
      haveI : CompactSpace (Sphere k) :=
        isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
      obtain ⟨V, W, hVopen, _, h1V, hWuniv, hVU⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_univ hpre hslice
      have h1_nhds : V ∈ nhds (1 : unitInterval) := hVopen.mem_nhds (h1V rfl)
      rw [Metric.mem_nhds_iff] at h1_nhds
      obtain ⟨ε, hε, hball⟩ := h1_nhds
      have hopenW : IsOpen { w' : ClosedBall (k + 1) | ‖w'.1‖ < ε } :=
        isOpen_Iio.preimage continuous_subtype_val.norm
      have hwW : w ∈ { w' : ClosedBall (k + 1) | ‖w'.1‖ < ε } := by
        change ‖w.1‖ < ε; rw [hw]; exact hε
      filter_upwards [hopenW.mem_nhds hwW] with w' hw'
      change F_fun w' ∈ U
      by_cases hw'0 : ‖w'.1‖ = 0
      · simp [F_fun, hw'0, hmem]
      · simp only [F_fun, hw'0, ↓reduceDIte]
        have htV : (⟨1 - ‖w'.1‖, by
            have hw1 : ‖w'.1‖ ≤ 1 := norm_le_one_closedBall w'
            exact ⟨by linarith, by linarith [norm_nonneg w'.1]⟩⟩ : unitInterval) ∈ V := by
          apply hball
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
          change |(1 - ‖w'.1‖) - 1| < ε
          rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (norm_nonneg _)]
          exact hw'
        exact hVU (Set.mk_mem_prod htV (hWuniv (Set.mem_univ _)))
    · have hopen : IsOpen { w' : ClosedBall (k + 1) | ‖w'.1‖ ≠ 0 } :=
        isOpen_ne.preimage continuous_subtype_val.norm
      let g : { w' : ClosedBall (k + 1) // ‖w'.1‖ ≠ 0 } → unitInterval × Sphere k := fun w' =>
        (⟨1 - ‖w'.1.1‖, by
          have hw1 : ‖w'.1.1‖ ≤ 1 := norm_le_one_closedBall w'.1
          exact ⟨by linarith, by linarith [norm_nonneg w'.1.1]⟩⟩,
         ⟨(‖w'.1.1‖)⁻¹ • w'.1.1, by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ w'.2]⟩)
      have hg_cont : Continuous g := by
        refine Continuous.prod_mk ?_ ?_
        · exact Continuous.subtype_mk
            (continuous_const.sub (continuous_subtype_val.comp continuous_subtype_val).norm) _
        · refine Continuous.subtype_mk ?_ _
          exact ((continuous_subtype_val.comp continuous_subtype_val).norm.inv₀ (fun w' => w'.2)).smul
            (continuous_subtype_val.comp continuous_subtype_val)
      have hOn : ContinuousOn F_fun { w' : ClosedBall (k + 1) | ‖w'.1‖ ≠ 0 } := by
        rw [continuousOn_iff_continuous_restrict]
        have hreq : Set.restrict { w' : ClosedBall (k + 1) | ‖w'.1‖ ≠ 0 } F_fun = H ∘ g := by
          ext w'
          have hne : ‖w'.1.1‖ ≠ 0 := w'.2
          change (if hw : ‖w'.1.1‖ = 0 then b₁ else _) = _
          rw [dif_neg hne]
          rfl
        rw [hreq]
        exact H.continuous.comp hg_cont
      exact hOn.continuousAt (hopen.mem_nhds hw)
  refine ⟨⟨F_fun, hcont⟩, fun u => ?_⟩
  have hu : ‖(sphereToClosedBall k u).1‖ = 1 := by
    have h := Metric.mem_sphere.mp u.2
    simpa [sphereToClosedBall, dist_zero_right] using h
  have hu_ne : ‖(sphereToClosedBall k u).1‖ ≠ 0 := by rw [hu]; norm_num
  simp only [ContinuousMap.coe_mk, F_fun, hu_ne, ↓reduceDIte]
  have harg : (⟨1 - ‖(sphereToClosedBall k u).1‖, by
      have hw1 : ‖(sphereToClosedBall k u).1‖ ≤ 1 := norm_le_one_closedBall _
      exact ⟨by linarith, by linarith [norm_nonneg (sphereToClosedBall k u).1]⟩⟩ : unitInterval) = 0 := by
    apply Subtype.ext; change 1 - ‖(sphereToClosedBall k u).1‖ = 0; rw [hu]; norm_num
  have huarg : (⟨(‖(sphereToClosedBall k u).1‖)⁻¹ • (sphereToClosedBall k u).1, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hu_ne]⟩ : Sphere k) = u := by
    apply Subtype.ext; simp [hu, sphereToClosedBall]
  rw [harg, huarg, H.apply_zero]

/-! ### 3. Horn retraction `D^{d+1} × I → (D^{d+1} × {0}) ∪ (S^d × I)` -/

/-- Continuous retraction of `ClosedBall (d + 1) × I` onto
`(ClosedBall (d + 1) × {0}) ∪ (Sphere d × I)`. -/
noncomputable def hornRetract (d : ℕ) :
    C(ClosedBall (d + 1) × unitInterval, ClosedBall (d + 1) × unitInterval) where
  toFun p :=
    let δ : ℝ := max (2 - (p.2 : ℝ)) (2 * ‖p.1.1‖)
    (⟨(2 / δ) • p.1.1, by
      have hδ1 : 1 ≤ δ := le_trans (by linarith [p.2.2.2]) (le_max_left _ _)
      have hδpos : 0 < δ := by linarith
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (by norm_num) hδpos)]
      calc (2 / δ) * ‖p.1.1‖ = (2 * ‖p.1.1‖) / δ := by ring
        _ ≤ δ / δ := div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt hδpos)
        _ = 1 := div_self (ne_of_gt hδpos)⟩,
     ⟨2 - 2 * (2 - (p.2 : ℝ)) / δ, by
      have hδ1 : 1 ≤ δ := le_trans (by linarith [p.2.2.2]) (le_max_left _ _)
      have hδpos : 0 < δ := by linarith
      have hx1 : ‖p.1.1‖ ≤ 1 := norm_le_one_closedBall p.1
      have hδ2 : δ ≤ 2 := max_le (by linarith [p.2.2.1]) (by linarith)
      have hle : 2 - (p.2 : ℝ) ≤ δ := le_max_left _ _
      constructor
      · have : 2 * (2 - (p.2 : ℝ)) / δ ≤ 2 := by rw [div_le_iff₀ hδpos]; linarith
        linarith
      · have hge1 : 1 ≤ 2 - (p.2 : ℝ) := by linarith [p.2.2.2]
        have : 1 ≤ 2 * (2 - (p.2 : ℝ)) / δ := by rw [le_div_iff₀ hδpos]; nlinarith
        linarith⟩)
  continuous_toFun := by
    let δf : ClosedBall (d + 1) × unitInterval → ℝ := fun p => max (2 - (p.2 : ℝ)) (2 * ‖p.1.1‖)
    have hδc : Continuous δf :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).max
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst).norm)
    have hδne : ∀ p, δf p ≠ 0 := fun p => by
      have : 1 ≤ δf p := le_trans (by linarith [p.2.2.2]) (le_max_left _ _)
      linarith
    refine Continuous.prod_mk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact (continuous_const.div hδc hδne).smul (continuous_subtype_val.comp continuous_fst)
    · refine Continuous.subtype_mk ?_ _
      exact continuous_const.sub
        ((continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp continuous_snd))).div
          hδc hδne)

lemma hornRetract_bottom {d : ℕ} (x : ClosedBall (d + 1)) :
    hornRetract d (x, 0) = (x, 0) := by
  have hx1 : ‖x.1‖ ≤ 1 := norm_le_one_closedBall x
  have hδ : max (2 - ((0 : unitInterval) : ℝ)) (2 * ‖x.1‖) = 2 := by
    apply le_antisymm
    · exact max_le (by norm_num) (by linarith)
    · exact le_trans (by norm_num) (le_max_left _ _)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change (2 / max (2 - ((0 : unitInterval) : ℝ)) (2 * ‖x.1‖)) • x.1 = x.1
    rw [hδ]; norm_num
  · change 2 - 2 * (2 - ((0 : unitInterval) : ℝ)) / max (2 - ((0 : unitInterval) : ℝ)) (2 * ‖x.1‖) = 0
    rw [hδ]; norm_num

lemma hornRetract_side {d : ℕ} (u : Sphere d) (s : unitInterval) :
    hornRetract d (sphereToClosedBall d u, s) = (sphereToClosedBall d u, s) := by
  have hu1 : ‖(sphereToClosedBall d u).1‖ = 1 := by
    have h := Metric.mem_sphere.mp u.2
    simpa [sphereToClosedBall, dist_zero_right] using h
  have hδ : max (2 - (s : ℝ)) (2 * ‖(sphereToClosedBall d u).1‖) = 2 := by
    rw [hu1]
    apply le_antisymm
    · exact max_le (by linarith [s.2.1]) (by norm_num)
    · exact le_trans (by norm_num) (le_max_right _ _)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change (2 / max (2 - (s : ℝ)) (2 * ‖(sphereToClosedBall d u).1‖)) • (sphereToClosedBall d u).1 = _
    rw [hδ]; norm_num
  · change 2 - 2 * (2 - (s : ℝ)) / max (2 - (s : ℝ)) (2 * ‖(sphereToClosedBall d u).1‖) = (s : ℝ)
    rw [hδ]; ring

lemma hornRetract_mem_horn {d : ℕ} (p : ClosedBall (d + 1) × unitInterval) :
    (hornRetract d p).2 = 0 ∨ ‖(hornRetract d p).1.1‖ = 1 := by
  set δ : ℝ := max (2 - (p.2 : ℝ)) (2 * ‖p.1.1‖) with hδdef
  have hδ1 : 1 ≤ δ := le_trans (by linarith [p.2.2.2]) (le_max_left _ _)
  have hδpos : 0 < δ := by linarith
  rcases max_choice (2 - (p.2 : ℝ)) (2 * ‖p.1.1‖) with h | h
  · left; apply Subtype.ext
    change 2 - 2 * (2 - (p.2 : ℝ)) / δ = 0
    have h' : δ = 2 - (p.2 : ℝ) := h
    rw [h', mul_div_cancel_right₀ _ (ne_of_gt (h' ▸ hδpos)), sub_self]
  · right
    change ‖(2 / δ) • p.1.1‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hδpos)]
    have h' : δ = 2 * ‖p.1.1‖ := h
    calc (2 / δ) * ‖p.1.1‖ = (2 * ‖p.1.1‖) / δ := by ring
      _ = δ / δ := by rw [← h']
      _ = 1 := div_self (ne_of_gt hδpos)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
