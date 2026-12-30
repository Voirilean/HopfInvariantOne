import HopfInvariantOne.Specs.HopfInvariantOneGoal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Cylinder-to-Ball Homeomorphism `ClosedBall (k + 1) × I ≃ₜ ClosedBall (k + 2)`

Constructs a radial homeomorphism `cylBallHomeo k : ClosedBall (k + 1) × unitInterval ≃ₜ ClosedBall (k + 2)`
mapping the cylinder boundary `‖w‖ = 1 ∨ t = 0 ∨ t = 1` onto the sphere `‖z‖ = 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.CylHomeo

open scoped Classical
open HopfInvariantOne.Specs.HopfInvariantOneGoal

noncomputable section

private def splitVec {k : ℕ} (v : EuclideanSpace ℝ (Fin (k + 2))) :
    EuclideanSpace ℝ (Fin (k + 1)) × ℝ :=
  ((EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm (fun i => v i.castSucc), v (Fin.last (k + 1)))

private def joinVec {k : ℕ} (p : EuclideanSpace ℝ (Fin (k + 1)) × ℝ) :
    EuclideanSpace ℝ (Fin (k + 2)) :=
  (EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm (Fin.snoc (α := fun _ => ℝ) (fun i => p.1 i) p.2)

private lemma splitVec_zero {k : ℕ} :
    splitVec (0 : EuclideanSpace ℝ (Fin (k + 2))) = (0, 0) := by
  ext i <;> rfl

private lemma joinVec_zero {k : ℕ} :
    joinVec ((0, 0) : EuclideanSpace ℝ (Fin (k + 1)) × ℝ) = 0 := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.snoc (α := fun _ => ℝ) (fun _ => 0) 0 (Fin.last (k + 1)) = 0; exact Fin.snoc_last _ _
  · change Fin.snoc (α := fun _ => ℝ) (fun _ => 0) 0 j.castSucc = 0; exact Fin.snoc_castSucc _ _ _

private lemma joinVec_splitVec {k : ℕ} (v : EuclideanSpace ℝ (Fin (k + 2))) :
    joinVec (splitVec v) = v := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.snoc (α := fun _ => ℝ) _ _ (Fin.last (k + 1)) = _; exact Fin.snoc_last _ _
  · change Fin.snoc (α := fun _ => ℝ) _ _ j.castSucc = _; exact Fin.snoc_castSucc _ _ _

private lemma splitVec_smul_joinVec {k : ℕ} (r : ℝ) (p : EuclideanSpace ℝ (Fin (k + 1)) × ℝ) :
    splitVec (r • joinVec p) = (r • p.1, r * p.2) := by
  ext i
  · change r * Fin.snoc (α := fun _ => ℝ) (fun j => p.1 j) p.2 i.castSucc = _
    rw [Fin.snoc_castSucc]; rfl
  · change r * Fin.snoc (α := fun _ => ℝ) (fun j => p.1 j) p.2 (Fin.last (k + 1)) = _
    rw [Fin.snoc_last]

private lemma joinVec_smul_splitVec {k : ℕ} (r : ℝ) (z : EuclideanSpace ℝ (Fin (k + 2))) :
    joinVec (r • (splitVec z).1, r * (splitVec z).2) = r • z := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.snoc (α := fun _ => ℝ) _ _ (Fin.last (k + 1)) = _; rw [Fin.snoc_last]; rfl
  · change Fin.snoc (α := fun _ => ℝ) _ _ j.castSucc = _; rw [Fin.snoc_castSucc]; rfl

private lemma continuous_splitVec (k : ℕ) : Continuous (splitVec (k := k)) := by
  refine Continuous.prod_mk ?_ (EuclideanSpace.proj (Fin.last (k + 1))).continuous
  exact (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm.continuous.comp
    (continuous_pi fun i => (EuclideanSpace.proj i.castSucc).continuous)

private lemma continuous_joinVec (k : ℕ) : Continuous (joinVec (k := k)) := by
  refine (EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [Fin.snoc_last] using continuous_snd
  · simpa [Fin.snoc_castSucc] using (EuclideanSpace.proj j).continuous.comp continuous_fst

private lemma norm_sq_joinVec {k : ℕ} (w : EuclideanSpace ℝ (Fin (k + 1))) (s : ℝ) :
    ‖joinVec (w, s)‖ ^ 2 = ‖w‖ ^ 2 + s ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    change ‖Fin.snoc (α := fun _ => ℝ) (fun j => w j) s i.castSucc‖ ^ 2 = ‖w i‖ ^ 2
    rw [Fin.snoc_castSucc]
  · change ‖Fin.snoc (α := fun _ => ℝ) (fun j => w j) s (Fin.last (k + 1))‖ ^ 2 = s ^ 2
    rw [Fin.snoc_last, Real.norm_eq_abs, sq_abs]

private lemma norm_joinVec_pos_iff {k : ℕ} (w : EuclideanSpace ℝ (Fin (k + 1))) (s : ℝ) :
    0 < ‖joinVec (w, s)‖ ↔ 0 < max ‖w‖ |s| := by
  have hsq := norm_sq_joinVec w s
  constructor
  · intro h; by_contra hle; push_neg at hle
    have hw : ‖w‖ = 0 := le_antisymm ((le_max_left _ _).trans hle) (norm_nonneg w)
    have hs : s = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg s))
    rw [hs] at h hsq; rw [hw] at hsq; nlinarith
  · intro h; by_contra hle; push_neg at hle
    have h0 : ‖joinVec (w, s)‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at hsq
    have hw : ‖w‖ = 0 := by nlinarith [sq_nonneg ‖w‖, sq_nonneg s]
    have hs : |s| = 0 := abs_eq_zero.mpr (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖w‖, sq_nonneg s]))
    rw [hw, hs] at h; simp at h

private lemma norm_joinVec_ge_max {k : ℕ} (w : EuclideanSpace ℝ (Fin (k + 1))) (s : ℝ) :
    max ‖w‖ |s| ≤ ‖joinVec (w, s)‖ := by
  have hsq := norm_sq_joinVec w s
  have hnn : 0 ≤ ‖joinVec (w, s)‖ := norm_nonneg _
  rw [max_le_iff]
  exact ⟨by nlinarith [sq_nonneg s, norm_nonneg w],
    by have : |s| ^ 2 = s ^ 2 := sq_abs s; nlinarith [sq_nonneg ‖w‖, abs_nonneg s]⟩

private lemma norm_joinVec_le_sqrt2_max {k : ℕ} (w : EuclideanSpace ℝ (Fin (k + 1))) (s : ℝ) :
    ‖joinVec (w, s)‖ ≤ Real.sqrt 2 * max ‖w‖ |s| := by
  have hsq := norm_sq_joinVec w s
  have hm : 0 ≤ max ‖w‖ |s| := le_trans (norm_nonneg w) (le_max_left _ _)
  have hw : ‖w‖ ^ 2 ≤ (max ‖w‖ |s|) ^ 2 := by nlinarith [le_max_left ‖w‖ |s|, norm_nonneg w]
  have hs : s ^ 2 ≤ (max ‖w‖ |s|) ^ 2 := by
    rw [← sq_abs s]; nlinarith [le_max_right ‖w‖ |s|, abs_nonneg s]
  have h2 : (Real.sqrt 2 * max ‖w‖ |s|) ^ 2 = 2 * (max ‖w‖ |s|) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [norm_nonneg (joinVec (w, s)), Real.sqrt_nonneg 2, mul_nonneg (Real.sqrt_nonneg 2) hm]

private def cylToBallRaw {k : ℕ} (p : EuclideanSpace ℝ (Fin (k + 1)) × ℝ) :
    EuclideanSpace ℝ (Fin (k + 2)) :=
  let v := joinVec p
  let m := max ‖p.1‖ |p.2|
  if ‖v‖ = 0 then 0 else (m / ‖v‖) • v

private def ballToCylRaw {k : ℕ} (z : EuclideanSpace ℝ (Fin (k + 2))) :
    EuclideanSpace ℝ (Fin (k + 1)) × ℝ :=
  let p := splitVec z
  let m := max ‖p.1‖ |p.2|
  if m = 0 then (0, 0) else ((‖z‖ / m) • p.1, (‖z‖ / m) * p.2)

private lemma norm_cylToBallRaw {k : ℕ} (p : EuclideanSpace ℝ (Fin (k + 1)) × ℝ) :
    ‖cylToBallRaw p‖ = max ‖p.1‖ |p.2| := by
  unfold cylToBallRaw; dsimp only
  split_ifs with h0
  · rw [norm_zero]
    have hpos := norm_joinVec_pos_iff p.1 p.2
    have hm : 0 ≤ max ‖p.1‖ |p.2| := le_trans (norm_nonneg p.1) (le_max_left _ _)
    by_contra hne
    have := hpos.mpr (lt_of_le_of_ne hm hne); linarith
  · rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (le_trans (norm_nonneg p.1) (le_max_left _ _)) (norm_nonneg _)),
      div_mul_cancel₀ _ h0]

private lemma max_ballToCylRaw {k : ℕ} (z : EuclideanSpace ℝ (Fin (k + 2))) :
    max ‖(ballToCylRaw z).1‖ |(ballToCylRaw z).2| = ‖z‖ := by
  unfold ballToCylRaw; dsimp only
  split_ifs with h0
  · simp only [norm_zero, abs_zero, max_self]
    have h := norm_joinVec_le_sqrt2_max (splitVec z).1 (splitVec z).2
    rw [joinVec_splitVec, h0, mul_zero] at h
    exact (le_antisymm h (norm_nonneg z)).symm
  · have hm : 0 < max ‖(splitVec z).1‖ |(splitVec z).2| :=
      lt_of_le_of_ne (le_trans (norm_nonneg _) (le_max_left _ _)) (Ne.symm h0)
    have hr : 0 ≤ ‖z‖ / max ‖(splitVec z).1‖ |(splitVec z).2| := div_nonneg (norm_nonneg z) hm.le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, abs_mul, abs_of_nonneg hr,
      ← mul_max_of_nonneg _ _ hr, div_mul_cancel₀ _ h0]

private lemma ballToCylRaw_cylToBallRaw {k : ℕ} (p : EuclideanSpace ℝ (Fin (k + 1)) × ℝ) :
    ballToCylRaw (cylToBallRaw p) = p := by
  unfold cylToBallRaw ballToCylRaw; dsimp only
  split_ifs with h0 h1 h1
  · have hpos := norm_joinVec_pos_iff p.1 p.2
    have hm0 : max ‖p.1‖ |p.2| = 0 := by
      by_contra hne
      exact absurd (hpos.mpr (lt_of_le_of_ne (le_trans (norm_nonneg p.1) (le_max_left _ _)) (Ne.symm hne)))
        (by linarith)
    exact Prod.ext
      (norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hm0.le) (norm_nonneg _))).symm
      (abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hm0.le) (abs_nonneg _))).symm
  · rw [splitVec_zero] at h1; simp at h1
  · exfalso
    have hpos : 0 < max ‖p.1‖ |p.2| := (norm_joinVec_pos_iff p.1 p.2).mp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    have hr : 0 < max ‖p.1‖ |p.2| / ‖joinVec p‖ := div_pos hpos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    rw [splitVec_smul_joinVec, norm_smul, Real.norm_eq_abs, abs_of_pos hr, abs_mul, abs_of_pos hr,
      ← mul_max_of_nonneg _ _ hr.le] at h1
    exact absurd h1 (mul_pos hr hpos).ne'
  · have hpos : 0 < max ‖p.1‖ |p.2| := (norm_joinVec_pos_iff p.1 p.2).mp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    have hr : 0 < max ‖p.1‖ |p.2| / ‖joinVec p‖ := div_pos hpos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    have hnorm : ‖(max ‖p.1‖ |p.2| / ‖joinVec p‖) • joinVec p‖ = max ‖p.1‖ |p.2| := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, div_mul_cancel₀ _ h0]
    rw [splitVec_smul_joinVec, hnorm, norm_smul, Real.norm_eq_abs, abs_of_pos hr, abs_mul, abs_of_pos hr,
      ← mul_max_of_nonneg _ _ hr.le]
    have hratio : max ‖p.1‖ |p.2| / (max ‖p.1‖ |p.2| / ‖joinVec p‖ * max ‖p.1‖ |p.2|) =
        (max ‖p.1‖ |p.2| / ‖joinVec p‖)⁻¹ := by
      field_simp [hpos.ne', h0]; ring
    rw [hratio, inv_smul_smul₀ hr.ne', ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

private lemma cylToBallRaw_ballToCylRaw {k : ℕ} (z : EuclideanSpace ℝ (Fin (k + 2))) :
    cylToBallRaw (ballToCylRaw z) = z := by
  unfold ballToCylRaw cylToBallRaw; dsimp only
  split_ifs with h0 h1 h1
  · have h := norm_joinVec_le_sqrt2_max (splitVec z).1 (splitVec z).2
    rw [joinVec_splitVec, h0, mul_zero] at h
    exact (norm_eq_zero.mp (le_antisymm h (norm_nonneg z))).symm
  · rw [joinVec_zero] at h1; simp at h1
  · exfalso
    have hm : 0 < max ‖(splitVec z).1‖ |(splitVec z).2| :=
      lt_of_le_of_ne (le_trans (norm_nonneg _) (le_max_left _ _)) (Ne.symm h0)
    have hz : 0 < ‖z‖ := by
      have := norm_joinVec_ge_max (splitVec z).1 (splitVec z).2
      rw [joinVec_splitVec] at this; linarith
    rw [joinVec_smul_splitVec, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hz hm)] at h1
    exact absurd h1 (mul_pos (div_pos hz hm) hz).ne'
  · have hm : 0 < max ‖(splitVec z).1‖ |(splitVec z).2| :=
      lt_of_le_of_ne (le_trans (norm_nonneg _) (le_max_left _ _)) (Ne.symm h0)
    have hz : 0 < ‖z‖ := by
      have := norm_joinVec_ge_max (splitVec z).1 (splitVec z).2
      rw [joinVec_splitVec] at this; linarith
    have hr : 0 < ‖z‖ / max ‖(splitVec z).1‖ |(splitVec z).2| := div_pos hz hm
    rw [joinVec_smul_splitVec, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      norm_smul, Real.norm_eq_abs, abs_of_pos hr, abs_mul, abs_of_pos hr,
      ← mul_max_of_nonneg _ _ hr.le, smul_smul]
    have hcoeff :
        (‖z‖ / max ‖(splitVec z).1‖ |(splitVec z).2| * max ‖(splitVec z).1‖ |(splitVec z).2|) /
        (‖z‖ / max ‖(splitVec z).1‖ |(splitVec z).2| * ‖z‖) *
        (‖z‖ / max ‖(splitVec z).1‖ |(splitVec z).2|) = 1 := by
      field_simp [hm.ne', hz.ne']; ring
    rw [hcoeff, one_smul]

private lemma continuous_cylToBallRaw (k : ℕ) : Continuous (cylToBallRaw (k := k)) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h0 : ‖joinVec p‖ = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun q hq => ?_⟩
    rw [dist_eq_norm, show cylToBallRaw p = 0 by dsimp only [cylToBallRaw]; rw [if_pos h0],
      sub_zero, norm_cylToBallRaw]
    have hp0 : p = (0, 0) := by
      have hm := norm_joinVec_ge_max p.1 p.2
      rw [h0] at hm
      exact Prod.ext (norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hm) (norm_nonneg _)))
        (abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hm) (abs_nonneg _)))
    rw [hp0, Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs] at hq
    exact hq
  · have hopen : IsOpen {q : EuclideanSpace ℝ (Fin (k + 1)) × ℝ | ‖joinVec q‖ ≠ 0} :=
      isOpen_ne.preimage ((continuous_norm).comp (continuous_joinVec k))
    have hcont_on : ContinuousAt (fun q : EuclideanSpace ℝ (Fin (k + 1)) × ℝ =>
        (max ‖q.1‖ |q.2| / ‖joinVec q‖) • joinVec q) p :=
      (((continuous_norm.comp continuous_fst).max (continuous_abs.comp continuous_snd)).continuousAt.div
        ((continuous_norm.comp (continuous_joinVec k)).continuousAt) h0).smul
        (continuous_joinVec k).continuousAt
    refine hcont_on.congr (Filter.eventually_of_mem (hopen.mem_nhds h0) fun q hq => ?_)
    dsimp only [cylToBallRaw]; rw [if_neg hq]

private lemma continuous_ballToCylRaw (k : ℕ) : Continuous (ballToCylRaw (k := k)) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases h0 : max ‖(splitVec z).1‖ |(splitVec z).2| = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun w hw => ?_⟩
    have hz0 : z = 0 := by
      have h := norm_joinVec_le_sqrt2_max (splitVec z).1 (splitVec z).2
      rw [joinVec_splitVec, h0, mul_zero] at h
      exact norm_eq_zero.mp (le_antisymm h (norm_nonneg z))
    rw [show ballToCylRaw z = (0, 0) by dsimp only [ballToCylRaw]; rw [if_pos h0], Prod.dist_eq,
      dist_zero_right, dist_zero_right, Real.norm_eq_abs, max_ballToCylRaw]
    simpa [hz0, dist_zero_right] using hw
  · have hopen : IsOpen {w : EuclideanSpace ℝ (Fin (k + 2)) |
        max ‖(splitVec w).1‖ |(splitVec w).2| ≠ 0} :=
      isOpen_ne.preimage (((continuous_norm.comp continuous_fst).max
        (continuous_abs.comp continuous_snd)).comp (continuous_splitVec k))
    have hcont_on : ContinuousAt (fun w : EuclideanSpace ℝ (Fin (k + 2)) =>
        let q := splitVec w; let m := max ‖q.1‖ |q.2|; ((‖w‖ / m) • q.1, (‖w‖ / m) * q.2)) z := by
      have hm : ContinuousAt (fun w : EuclideanSpace ℝ (Fin (k + 2)) =>
          max ‖(splitVec w).1‖ |(splitVec w).2|) z :=
        (((continuous_norm.comp continuous_fst).max
          (continuous_abs.comp continuous_snd)).comp (continuous_splitVec k)).continuousAt
      have hdiv := continuous_norm.continuousAt.div hm h0
      exact (hdiv.smul (continuous_fst.comp (continuous_splitVec k)).continuousAt).prod
        (hdiv.mul (continuous_snd.comp (continuous_splitVec k)).continuousAt)
    refine hcont_on.congr (Filter.eventually_of_mem (hopen.mem_nhds h0) fun w hw => ?_)
    dsimp only [ballToCylRaw]; rw [if_neg hw]

/-- Homeomorphism `ClosedBall (k + 1) × I ≃ₜ ClosedBall (k + 2)` sending the cylinder boundary
onto `‖z‖ = 1`. -/
def cylBallHomeo (k : ℕ) : ClosedBall (k + 1) × unitInterval ≃ₜ ClosedBall (k + 2) where
  toFun p :=
    ⟨cylToBallRaw (p.1.1, 2 * (p.2 : ℝ) - 1), by
      rw [Metric.mem_closedBall, dist_zero_right, norm_cylToBallRaw, max_le_iff]
      refine ⟨by have h := p.1.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h, ?_⟩
      dsimp only; rw [abs_le]; constructor <;> linarith [p.2.2.1, p.2.2.2]⟩
  invFun z :=
    let q := ballToCylRaw z.1
    have hq : max ‖q.1‖ |q.2| ≤ 1 := by
      rw [max_ballToCylRaw]; have h := z.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
    (⟨q.1, by rw [Metric.mem_closedBall, dist_zero_right]; exact (le_max_left _ _).trans hq⟩,
     ⟨(q.2 + 1) / 2, by
       have h2 : |q.2| ≤ 1 := (le_max_right _ _).trans hq
       rw [abs_le] at h2; constructor <;> linarith⟩)
  left_inv p := Prod.ext
    (Subtype.ext (congrArg Prod.fst (ballToCylRaw_cylToBallRaw (p.1.1, 2 * (p.2 : ℝ) - 1))))
    (Subtype.ext (by
      change ((ballToCylRaw (cylToBallRaw (p.1.1, 2 * (p.2 : ℝ) - 1))).2 + 1) / 2 = (p.2 : ℝ)
      rw [ballToCylRaw_cylToBallRaw]; ring))
  right_inv z := by
    apply Subtype.ext
    change cylToBallRaw ((ballToCylRaw z.1).1, 2 * (((ballToCylRaw z.1).2 + 1) / 2) - 1) = z.1
    rw [show 2 * (((ballToCylRaw z.1).2 + 1) / 2) - 1 = (ballToCylRaw z.1).2 by ring]
    exact cylToBallRaw_ballToCylRaw z.1
  continuous_toFun := continuous_induced_rng.2 ((continuous_cylToBallRaw k).comp
    ((continuous_subtype_val.comp continuous_fst).prod_mk
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)))
  continuous_invFun := Continuous.prod_mk
    (continuous_induced_rng.2 (continuous_fst.comp ((continuous_ballToCylRaw k).comp continuous_subtype_val)))
    (continuous_induced_rng.2 (((continuous_snd.comp ((continuous_ballToCylRaw k).comp continuous_subtype_val)).add
      continuous_const).div_const 2))

lemma norm_cylBallHomeo_eq_one_iff {k : ℕ} (w : ClosedBall (k + 1)) (t : unitInterval) :
    ‖(cylBallHomeo k (w, t)).1‖ = 1 ↔ ‖w.1‖ = 1 ∨ t = 0 ∨ t = 1 := by
  change ‖cylToBallRaw (w.1, 2 * (t : ℝ) - 1)‖ = 1 ↔ _
  rw [norm_cylToBallRaw]
  have hw : ‖w.1‖ ≤ 1 := by have h := w.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
  have ht : |2 * (t : ℝ) - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2]
  constructor
  · intro h
    rcases le_total ‖w.1‖ |2 * (t : ℝ) - 1| with hle | hle
    · rw [max_eq_right hle] at h
      rcases eq_or_eq_neg_of_abs_eq h with h1 | h0
      · right; right; apply Subtype.ext; change (t : ℝ) = 1; linarith
      · right; left; apply Subtype.ext; change (t : ℝ) = 0; linarith
    · rw [max_eq_left hle] at h; exact Or.inl h
  · rintro (h | rfl | rfl)
    · exact le_antisymm (max_le hw ht) (le_trans (le_of_eq h.symm) (le_max_left _ _))
    · exact le_antisymm (max_le hw ht) (by simp [le_max_right])
    · exact le_antisymm (max_le hw ht) (by norm_num)

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.CylHomeo
