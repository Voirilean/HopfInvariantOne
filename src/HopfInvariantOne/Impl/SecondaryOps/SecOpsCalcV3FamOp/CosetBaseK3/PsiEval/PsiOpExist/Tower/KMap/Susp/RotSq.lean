import Mathlib.Topology.CompactOpen
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.EMAlgebra

/-!
# Boundary-Preserving Quarter-Turn Homotopy on the Unit Square `I × I`

Constructs an explicit continuous homotopy `rotSq : I × (I × I) → I × I` from the identity
`(t, s) ↦ (t, s)` to the quarter-turn `(t, s) ↦ (s, 1 - t)` preserving `∂(I × I)` at every time
`u ∈ I`, using radial `L^∞`-rescaling of the linear interpolation
`((1 - u) x + u y, (1 - u) y - u x)` on `[-1/2, 1/2]^2`.

Applies `rotSq` to show that any continuous map `f : X × (I × I) → Y` which is constant on
`X × ∂(I × I)` induces homotopic maps `Suspension (Suspension X) → Y` under coordinate swap
composed with `suspMap (suspFlip X)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.RotSq

open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.EMAlgebra

private def rotA (u x y : ℝ) : ℝ := (1 - u) * x + u * y
private def rotB (u x y : ℝ) : ℝ := (1 - u) * y - u * x

private lemma rotAB_sq_sum (u x y : ℝ) :
    (rotA u x y) ^ 2 + (rotB u x y) ^ 2 = ((1 - u) ^ 2 + u ^ 2) * (x ^ 2 + y ^ 2) := by
  dsimp only [rotA, rotB]; ring

private lemma rotAB_norm_pos {u x y : ℝ} (hr : 0 < max |x| |y|) :
    0 < max |rotA u x y| |rotB u x y| := by
  by_contra hle
  push_neg at hle
  have ha : rotA u x y = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) hle) (abs_nonneg _))
  have hb : rotB u x y = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) hle) (abs_nonneg _))
  have hsum := rotAB_sq_sum u x y
  rw [ha, hb] at hsum
  have hcoef : (0 : ℝ) < (1 - u) ^ 2 + u ^ 2 := by nlinarith [sq_nonneg (2 * u - 1)]
  have hxy : (0 : ℝ) < x ^ 2 + y ^ 2 := by
    have : 0 < |x| ∨ 0 < |y| := lt_max_iff.mp hr
    rcases this with hx | hy
    · have : 0 < x ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hx)
      linarith [sq_nonneg y]
    · have : 0 < y ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hy)
      linarith [sq_nonneg x]
  nlinarith

private noncomputable def rotCenter (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  let u := p.1
  let x := p.2.1
  let y := p.2.2
  let r := max |x| |y|
  if r = 0 then (0, 0)
  else
    let a := rotA u x y
    let b := rotB u x y
    let m := max |a| |b|
    (r / m * a, r / m * b)

private lemma rotCenter_norm (p : ℝ × ℝ × ℝ) :
    max |(rotCenter p).1| |(rotCenter p).2| = max |p.2.1| |p.2.2| := by
  dsimp only [rotCenter]
  set r := max |p.2.1| |p.2.2|
  by_cases hr : r = 0
  · simp [hr]
  · simp only [if_neg hr]
    have hr_pos : 0 < r := lt_of_le_of_ne (le_trans (abs_nonneg _) (le_max_left _ _)) (Ne.symm hr)
    set a := rotA p.1 p.2.1 p.2.2
    set b := rotB p.1 p.2.1 p.2.2
    set m := max |a| |b|
    have hm_pos : 0 < m := rotAB_norm_pos hr_pos
    have hrm_nn : 0 ≤ r / m := div_nonneg (le_of_lt hr_pos) (le_of_lt hm_pos)
    rw [abs_mul, abs_mul, abs_of_nonneg hrm_nn, ← mul_max_of_nonneg _ _ hrm_nn]
    exact div_mul_cancel₀ r (ne_of_gt hm_pos)

private lemma rotCenter_zero (x y : ℝ) : rotCenter (0, x, y) = (x, y) := by
  dsimp only [rotCenter]
  by_cases hr : max |x| |y| = 0
  · have hx : x = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) (le_of_eq hr)) (abs_nonneg _))
    have hy : y = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) (le_of_eq hr)) (abs_nonneg _))
    simp [hr, hx, hy]
  · simp only [if_neg hr, rotA, rotB, sub_zero, one_mul, zero_mul, add_zero, sub_zero]
    rw [div_self hr, one_mul, one_mul]

private lemma rotCenter_one (x y : ℝ) : rotCenter (1, x, y) = (y, -x) := by
  dsimp only [rotCenter]
  by_cases hr : max |x| |y| = 0
  · have hx : x = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) (le_of_eq hr)) (abs_nonneg _))
    have hy : y = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) (le_of_eq hr)) (abs_nonneg _))
    simp [hr, hx, hy]
  · simp only [if_neg hr, rotA, rotB, sub_self, zero_mul, one_mul, zero_add, zero_sub]
    have hmax : max |y| |-x| = max |x| |y| := by rw [abs_neg, max_comm]
    rw [hmax, div_self hr, one_mul, one_mul]

private lemma continuous_rotCenter : Continuous rotCenter := by
  rw [continuous_iff_continuousAt]
  intro p
  set r := max |p.2.1| |p.2.2|
  by_cases hr : r = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun q hq => ?_⟩
    have hp1 : p.2.1 = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) (le_of_eq hr)) (abs_nonneg _))
    have hp2 : p.2.2 = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) (le_of_eq hr)) (abs_nonneg _))
    have hrotp : rotCenter p = (0, 0) := by dsimp only [rotCenter]; simp [r, hr]
    rw [hrotp, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, rotCenter_norm]
    have hq_snd : dist q.2 p.2 < ε := lt_of_le_of_lt (le_max_right _ _) hq
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hp1, hp2, sub_zero, sub_zero] at hq_snd
    exact hq_snd
  · have hr_pos : 0 < r := lt_of_le_of_ne (le_trans (abs_nonneg _) (le_max_left _ _)) (Ne.symm hr)
    let fA : ℝ × ℝ × ℝ → ℝ := fun q => rotA q.1 q.2.1 q.2.2
    let fB : ℝ × ℝ × ℝ → ℝ := fun q => rotB q.1 q.2.1 q.2.2
    let fR : ℝ × ℝ × ℝ → ℝ := fun q => max |q.2.1| |q.2.2|
    let fM : ℝ × ℝ × ℝ → ℝ := fun q => max |fA q| |fB q|
    have hfA : Continuous fA := by
      unfold fA rotA; fun_prop
    have hfB : Continuous fB := by
      unfold fB rotB; fun_prop
    have hfR : Continuous fR := by
      unfold fR; fun_prop
    have hfM : Continuous fM := by
      unfold fM; exact (continuous_abs.comp hfA).max (continuous_abs.comp hfB)
    have hOpen : IsOpen {q : ℝ × ℝ × ℝ | 0 < fR q} := isOpen_lt continuous_const hfR
    have hMem : {q : ℝ × ℝ × ℝ | 0 < fR q} ∈ nhds p := hOpen.mem_nhds hr_pos
    have hEq : rotCenter =ᶠ[nhds p] fun q => (fR q / fM q * fA q, fR q / fM q * fB q) := by
      filter_upwards [hMem] with q hq
      dsimp only [rotCenter, fR, fM, fA, fB] at hq ⊢
      rw [if_neg (ne_of_gt hq)]
    rw [continuousAt_congr hEq]
    have hMne : fM p ≠ 0 := ne_of_gt (rotAB_norm_pos hr_pos)
    have hdiv : ContinuousAt (fun q => fR q / fM q) p :=
      hfR.continuousAt.div hfM.continuousAt hMne
    exact (hdiv.mul hfA.continuousAt).prod (hdiv.mul hfB.continuousAt)

/-- Continuous quarter-turn homotopy `I × (I × I) → I × I` preserving `∂(I × I)`. -/
noncomputable def rotSq :
    C(unitInterval × (unitInterval × unitInterval), unitInterval × unitInterval) where
  toFun p :=
    let c := rotCenter ((p.1 : ℝ), (p.2.1 : ℝ) - 1 / 2, (p.2.2 : ℝ) - 1 / 2)
    have hnorm : max |c.1| |c.2| = max |(p.2.1 : ℝ) - 1 / 2| |(p.2.2 : ℝ) - 1 / 2| :=
      rotCenter_norm _
    have hle1 : |(p.2.1 : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [p.2.1.2.1], by linarith [p.2.1.2.2]⟩
    have hle2 : |(p.2.2 : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [p.2.2.2.1], by linarith [p.2.2.2.2]⟩
    have hmax_le : max |c.1| |c.2| ≤ 1 / 2 := by rw [hnorm]; exact max_le hle1 hle2
    have hc1 : |c.1| ≤ 1 / 2 := le_trans (le_max_left _ _) hmax_le
    have hc2 : |c.2| ≤ 1 / 2 := le_trans (le_max_right _ _) hmax_le
    (⟨c.1 + 1 / 2, by linarith [(abs_le.mp hc1).1], by linarith [(abs_le.mp hc1).2]⟩,
     ⟨c.2 + 1 / 2, by linarith [(abs_le.mp hc2).1], by linarith [(abs_le.mp hc2).2]⟩)
  continuous_toFun := by
    have harg : Continuous (fun p : unitInterval × (unitInterval × unitInterval) =>
        ((p.1 : ℝ), (p.2.1 : ℝ) - 1 / 2, (p.2.2 : ℝ) - 1 / 2)) :=
      (continuous_subtype_val.comp continuous_fst).prod_mk
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).sub continuous_const).prod_mk
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).sub continuous_const))
    have hc : Continuous (fun p : unitInterval × (unitInterval × unitInterval) =>
        rotCenter ((p.1 : ℝ), (p.2.1 : ℝ) - 1 / 2, (p.2.2 : ℝ) - 1 / 2)) :=
      continuous_rotCenter.comp harg
    exact (((continuous_fst.comp hc).add continuous_const).subtype_mk _).prod_mk
      (((continuous_snd.comp hc).add continuous_const).subtype_mk _)

lemma rotSq_zero (t s : unitInterval) : rotSq (0, (t, s)) = (t, s) := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [rotSq, rotCenter_zero]

lemma rotSq_one (t s : unitInterval) : rotSq (1, (t, s)) = (s, unitInterval.symm t) := by
  apply Prod.ext <;> apply Subtype.ext
  · simp [rotSq, rotCenter_one]
  · simp [rotSq, rotCenter_one, unitInterval.symm]; ring

lemma rotSq_bdry (u t s : unitInterval)
    (h : t = 0 ∨ t = 1 ∨ s = 0 ∨ s = 1) :
    (rotSq (u, (t, s))).1 = 0 ∨ (rotSq (u, (t, s))).1 = 1 ∨
    (rotSq (u, (t, s))).2 = 0 ∨ (rotSq (u, (t, s))).2 = 1 := by
  set c := rotCenter ((u : ℝ), (t : ℝ) - 1 / 2, (s : ℝ) - 1 / 2)
  have hnorm : max |c.1| |c.2| = max |(t : ℝ) - 1 / 2| |(s : ℝ) - 1 / 2| := rotCenter_norm _
  have hle1 : |(t : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hle2 : |(s : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  have hr : max |(t : ℝ) - 1 / 2| |(s : ℝ) - 1 / 2| = 1 / 2 := by
    apply le_antisymm (max_le hle1 hle2)
    rcases h with rfl | rfl | rfl | rfl
    · exact le_trans (by norm_num [abs_of_nonneg]) (le_max_left _ _)
    · exact le_trans (by norm_num [abs_of_nonneg]) (le_max_left _ _)
    · exact le_trans (by norm_num [abs_of_nonneg]) (le_max_right _ _)
    · exact le_trans (by norm_num [abs_of_nonneg]) (le_max_right _ _)
  rw [hr] at hnorm
  rcases max_eq_iff.mp hnorm with ⟨hc1, _⟩ | ⟨hc2, _⟩
  · rcases eq_or_eq_neg_of_abs_eq hc1 with h1 | h1
    · right; left; apply Subtype.ext; change c.1 + 1 / 2 = 1; linarith
    · left; apply Subtype.ext; change c.1 + 1 / 2 = 0; linarith
  · rcases eq_or_eq_neg_of_abs_eq hc2 with h2 | h2
    · right; right; right; apply Subtype.ext; change c.2 + 1 / 2 = 1; linarith
    · right; right; left; apply Subtype.ext; change c.2 + 1 / 2 = 0; linarith

/-- Given `f : X × (I × I) → Y` constant (`= y₀`) on `X × ∂(I × I)`, constructs a continuous
homotopy on `Suspension (Suspension X)` from `((x, t), s) ↦ f (x, (t, s))` to
`((x, t), s) ↦ f (x, (s, 1 - t))`. -/
noncomputable def doubleSusp_rot_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y₀ : Y) (f : C(X × (unitInterval × unitInterval), Y))
    (hbdry : ∀ x t s, (t = 0 ∨ t = 1 ∨ s = 0 ∨ s = 1) → f (x, (t, s)) = y₀)
    (m0 m1 : C(Suspension (Suspension X), Y))
    (hm0 : ∀ x t s, m0 (Quot.mk SuspRel (Quot.mk SuspRel (x, t), s)) = f (x, (t, s)))
    (hm1 : ∀ x t s, m1 (Quot.mk SuspRel (Quot.mk SuspRel (x, t), s)) = f (x, (s, unitInterval.symm t))) :
    ContinuousMap.Homotopy m0 m1 := by
  let raw : C((X × unitInterval) × (unitInterval × unitInterval), Y) :=
    ⟨fun p => f (p.1.1, rotSq (p.2.2, (p.1.2, p.2.1))),
     f.continuous.comp
       ((continuous_fst.comp continuous_fst).prod_mk
         (rotSq.continuous.comp
           ((continuous_snd.comp continuous_snd).prod_mk
             ((continuous_snd.comp continuous_fst).prod_mk (continuous_fst.comp continuous_snd)))))⟩
  let cur1 : C(Suspension X, C(unitInterval × unitInterval, Y)) :=
    ⟨Quot.lift (ContinuousMap.curry raw) (by
      intro a b hr
      cases hr with
      | zero x x' =>
        ext ⟨s, u⟩
        change f (x, rotSq (u, (0, s))) = f (x', rotSq (u, (0, s)))
        rw [hbdry x _ _ (rotSq_bdry u 0 s (Or.inl rfl)),
            hbdry x' _ _ (rotSq_bdry u 0 s (Or.inl rfl))]
      | one x x' =>
        ext ⟨s, u⟩
        change f (x, rotSq (u, (1, s))) = f (x', rotSq (u, (1, s)))
        rw [hbdry x _ _ (rotSq_bdry u 1 s (Or.inr (Or.inl rfl))),
            hbdry x' _ _ (rotSq_bdry u 1 s (Or.inr (Or.inl rfl)))]),
     continuous_quot_lift _ (ContinuousMap.curry raw).continuous⟩
  let raw2 : C((Suspension X × unitInterval) × unitInterval, Y) :=
    ⟨fun p => cur1 p.1.1 (p.1.2, p.2),
     ContinuousEval.continuous_eval.comp
       ((cur1.continuous.comp (continuous_fst.comp continuous_fst)).prod_mk
         ((continuous_snd.comp continuous_fst).prod_mk continuous_snd))⟩
  let cur2 : C(Suspension (Suspension X), C(unitInterval, Y)) :=
    ⟨Quot.lift (ContinuousMap.curry raw2) (by
      intro a b hr
      cases hr with
      | zero z z' =>
        ext u
        refine Quot.inductionOn z fun ⟨x, t⟩ => ?_
        refine Quot.inductionOn z' fun ⟨x', t'⟩ => ?_
        simp only [raw2, cur1, raw, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
        rw [hbdry x _ _ (rotSq_bdry u t 0 (Or.inr (Or.inr (Or.inl rfl)))),
            hbdry x' _ _ (rotSq_bdry u t' 0 (Or.inr (Or.inr (Or.inl rfl))))]
      | one z z' =>
        ext u
        refine Quot.inductionOn z fun ⟨x, t⟩ => ?_
        refine Quot.inductionOn z' fun ⟨x', t'⟩ => ?_
        simp only [raw2, cur1, raw, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
        rw [hbdry x _ _ (rotSq_bdry u t 1 (Or.inr (Or.inr (Or.inr rfl)))),
            hbdry x' _ _ (rotSq_bdry u t' 1 (Or.inr (Or.inr (Or.inr rfl))))]),
     continuous_quot_lift _ (ContinuousMap.curry raw2).continuous⟩
  refine ⟨⟨fun p => cur2 p.2 p.1,
    ContinuousEval.continuous_eval.comp ((cur2.continuous.comp continuous_snd).prod_mk continuous_fst)⟩,
    ?_, ?_⟩
  · intro w
    refine Quot.inductionOn w fun ⟨z, s⟩ => ?_
    refine Quot.inductionOn z fun ⟨x, t⟩ => ?_
    simp only [cur2, raw2, cur1, raw, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
    rw [rotSq_zero, hm0]
  · intro w
    refine Quot.inductionOn w fun ⟨z, s⟩ => ?_
    refine Quot.inductionOn z fun ⟨x, t⟩ => ?_
    simp only [cur2, raw2, cur1, raw, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
    rw [rotSq_one, hm1]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.RotSq
