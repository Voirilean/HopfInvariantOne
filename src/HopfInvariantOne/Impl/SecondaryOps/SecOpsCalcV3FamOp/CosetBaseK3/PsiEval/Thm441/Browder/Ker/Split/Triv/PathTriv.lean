import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitSub
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel.HomotopyFive

/-!
# Generic Path Cancellation and Homotopy-Fiber Trivialization

Given a nullhomotopy `G : const b₀ ≃ g` for `g : C(X, K)`, constructs the trivialization
`trivForward G : C(X × LoopSpace K b₀, HomotopyFiber g b₀)` and proves it induces
cohomology bijections in all degrees via a single 3-branch right-cancellation homotopy
`(Q * P) * P⁻¹ ≃ Q` rel endpoints.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.PathTriv

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel

private lemma coe_zero_I : ((0 : unitInterval) : ℝ) = 0 := rfl
private lemma coe_one_I : ((1 : unitInterval) : ℝ) = 1 := rfl

/-- Clamp a real number into `unitInterval`. -/
noncomputable def clampI (r : ℝ) : unitInterval :=
  ⟨max 0 (min 1 r), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma continuous_clampI : Continuous clampI :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

lemma clampI_eq_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (clampI r : ℝ) = r := by
  change max 0 (min 1 r) = r; rw [min_eq_right h1, max_eq_right h0]

/-- Path concatenation using `unitHalfLeft` / `unitHalfRight`. -/
noncomputable def pathConcat {K : Type} [TopologicalSpace K]
    (p q : C(unitInterval, K)) (hpq : p 1 = q 0) : C(unitInterval, K) where
  toFun t := if (t : ℝ) ≤ 1 / 2 then p (unitHalfLeft t) else q (unitHalfRight t)
  continuous_toFun := by
    refine Continuous.if_le
      (p.continuous.comp unitHalfLeft.continuous)
      (q.continuous.comp unitHalfRight.continuous)
      continuous_subtype_val continuous_const ?_
    intro t ht
    have h1 : unitHalfLeft t = 1 := by ext; change min (2 * (t : ℝ)) 1 = 1; rw [ht]; norm_num
    have h2 : unitHalfRight t = 0 := by ext; change max (2 * (t : ℝ) - 1) 0 = 0; rw [ht]; norm_num
    rw [h1, h2, hpq]

lemma pathConcat_zero {K : Type} [TopologicalSpace K]
    (p q : C(unitInterval, K)) (hpq : p 1 = q 0) :
    pathConcat p q hpq 0 = p 0 := by
  have hle : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by rw [coe_zero_I]; norm_num
  change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then p (unitHalfLeft 0) else q (unitHalfRight 0)) = p 0
  rw [if_pos hle]
  have h0 : unitHalfLeft 0 = 0 := by ext; change min (2 * (0 : ℝ)) 1 = 0; norm_num
  rw [h0]

lemma pathConcat_one {K : Type} [TopologicalSpace K]
    (p q : C(unitInterval, K)) (hpq : p 1 = q 0) :
    pathConcat p q hpq 1 = q 1 := by
  have hnot : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by rw [coe_one_I]; norm_num
  change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then p (unitHalfLeft 1) else q (unitHalfRight 1)) = q 1
  rw [if_neg hnot]
  have h1 : unitHalfRight 1 = 1 := by ext; change max (2 * (1 : ℝ) - 1) 0 = 1; norm_num
  rw [h1]

/-- Path reversal `t ↦ p(1 - t)`. -/
noncomputable def pathRev {K : Type} [TopologicalSpace K] (p : C(unitInterval, K)) :
    C(unitInterval, K) where
  toFun t := p (unitInterval.symm t)
  continuous_toFun := p.continuous.comp unitInterval.continuous_symm

/-- Single-step parametric right-cancellation homotopy from `(Q_z * P_z) * P_z⁻¹` to `Q_z`
rel endpoints, continuous in `(s, z, t)`. -/
noncomputable def cancelRightEval {Z K : Type} [TopologicalSpace Z] [TopologicalSpace K]
    (Q P : C(Z × unitInterval, K)) (hQP : ∀ z, Q (z, 1) = P (z, 0)) :
    C((unitInterval × Z) × unitInterval, K) where
  toFun p :=
    let s : ℝ := p.1.1
    let z : Z := p.1.2
    let t : ℝ := p.2
    if t ≤ (1 + 3 * s) / 4 then Q (z, clampI (4 * t / (1 + 3 * s)))
    else if t ≤ (1 + s) / 2 then P (z, clampI (4 * t - 1 - 3 * s))
    else P (z, clampI (2 - 2 * t))
  continuous_toFun := by
    have hs : Continuous (fun p : (unitInterval × Z) × unitInterval => (p.1.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have hz : Continuous (fun p : (unitInterval × Z) × unitInterval => p.1.2) :=
      continuous_snd.comp continuous_fst
    have ht : Continuous (fun p : (unitInterval × Z) × unitInterval => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hbranch1 : Continuous (fun p : (unitInterval × Z) × unitInterval =>
        Q (p.1.2, clampI (4 * (p.2 : ℝ) / (1 + 3 * (p.1.1 : ℝ))))) := by
      refine Q.continuous.comp (hz.prod_mk (continuous_clampI.comp ?_))
      refine Continuous.div (continuous_const.mul ht)
        (continuous_const.add (continuous_const.mul hs)) ?_
      intro p; linarith [p.1.1.2.1]
    have hbranch2 : Continuous (fun p : (unitInterval × Z) × unitInterval =>
        P (p.1.2, clampI (4 * (p.2 : ℝ) - 1 - 3 * (p.1.1 : ℝ)))) :=
      P.continuous.comp (hz.prod_mk (continuous_clampI.comp
        (((continuous_const.mul ht).sub continuous_const).sub (continuous_const.mul hs))))
    have hbranch3 : Continuous (fun p : (unitInterval × Z) × unitInterval =>
        P (p.1.2, clampI (2 - 2 * (p.2 : ℝ)))) :=
      P.continuous.comp (hz.prod_mk (continuous_clampI.comp
        (continuous_const.sub (continuous_const.mul ht))))
    have htail : Continuous (fun p : (unitInterval × Z) × unitInterval =>
        if (p.2 : ℝ) ≤ (1 + (p.1.1 : ℝ)) / 2 then
          P (p.1.2, clampI (4 * (p.2 : ℝ) - 1 - 3 * (p.1.1 : ℝ)))
        else P (p.1.2, clampI (2 - 2 * (p.2 : ℝ)))) := by
      refine Continuous.if_le hbranch2 hbranch3 ht ((continuous_const.add hs).div_const 2) ?_
      intro p hp
      have heq : 4 * (p.2 : ℝ) - 1 - 3 * (p.1.1 : ℝ) = 2 - 2 * (p.2 : ℝ) := by linarith
      rw [heq]
    refine Continuous.if_le hbranch1 htail ht
      ((continuous_const.add (continuous_const.mul hs)).div_const 4) ?_
    intro p hp
    have hle : (p.2 : ℝ) ≤ (1 + (p.1.1 : ℝ)) / 2 := by linarith [p.1.1.2.2]
    rw [if_pos hle]
    have hpos : (0 : ℝ) < 1 + 3 * (p.1.1 : ℝ) := by linarith [p.1.1.2.1]
    have harg1 : clampI (4 * (p.2 : ℝ) / (1 + 3 * (p.1.1 : ℝ))) = 1 := by
      ext
      have h1 : 4 * (p.2 : ℝ) / (1 + 3 * (p.1.1 : ℝ)) = 1 := by
        rw [div_eq_one_iff_eq (ne_of_gt hpos)]; linarith
      rw [h1]; exact clampI_eq_of_mem zero_le_one le_rfl
    have harg2 : clampI (4 * (p.2 : ℝ) - 1 - 3 * (p.1.1 : ℝ)) = 0 := by
      ext
      have h0 : 4 * (p.2 : ℝ) - 1 - 3 * (p.1.1 : ℝ) = 0 := by linarith
      rw [h0]; exact clampI_eq_of_mem le_rfl zero_le_one
    rw [harg1, harg2, hQP p.1.2]

lemma cancelRightEval_t0 {Z K : Type} [TopologicalSpace Z] [TopologicalSpace K]
    (Q P : C(Z × unitInterval, K)) (hQP : ∀ z, Q (z, 1) = P (z, 0)) (s : unitInterval) (z : Z) :
    cancelRightEval Q P hQP ((s, z), 0) = Q (z, 0) := by
  change (if ((0 : unitInterval) : ℝ) ≤ (1 + 3 * (s : ℝ)) / 4 then
      Q (z, clampI (4 * ((0 : unitInterval) : ℝ) / (1 + 3 * (s : ℝ)))) else _) = Q (z, 0)
  rw [coe_zero_I]
  have hle : (0 : ℝ) ≤ (1 + 3 * (s : ℝ)) / 4 := by linarith [s.2.1]
  rw [if_pos hle]
  have h0 : clampI (4 * (0 : ℝ) / (1 + 3 * (s : ℝ))) = 0 := by
    ext; rw [mul_zero, zero_div]; exact clampI_eq_of_mem le_rfl zero_le_one
  rw [h0]

lemma cancelRightEval_t1 {Z K : Type} [TopologicalSpace Z] [TopologicalSpace K]
    (Q P : C(Z × unitInterval, K)) (hQP : ∀ z, Q (z, 1) = P (z, 0)) (s : unitInterval) (z : Z) :
    cancelRightEval Q P hQP ((s, z), 1) = Q (z, 1) := by
  change (if ((1 : unitInterval) : ℝ) ≤ (1 + 3 * (s : ℝ)) / 4 then
      Q (z, clampI (4 * ((1 : unitInterval) : ℝ) / (1 + 3 * (s : ℝ))))
    else if ((1 : unitInterval) : ℝ) ≤ (1 + (s : ℝ)) / 2 then _
    else P (z, clampI (2 - 2 * ((1 : unitInterval) : ℝ)))) = Q (z, 1)
  rw [coe_one_I]
  by_cases hs : (s : ℝ) = 1
  · have hle : (1 : ℝ) ≤ (1 + 3 * (s : ℝ)) / 4 := by linarith
    rw [if_pos hle]
    have h1 : clampI (4 * (1 : ℝ) / (1 + 3 * (s : ℝ))) = 1 := by
      ext; rw [hs]; norm_num [clampI]
    rw [h1]
  · have hlt : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 hs
    have h1 : ¬ ((1 : ℝ) ≤ (1 + 3 * (s : ℝ)) / 4) := by linarith
    have h2 : ¬ ((1 : ℝ) ≤ (1 + (s : ℝ)) / 2) := by linarith
    rw [if_neg h1, if_neg h2]
    have h0 : clampI (2 - 2 * (1 : ℝ)) = 0 := by ext; norm_num [clampI]
    rw [h0, ← hQP z]

lemma cancelRightEval_s0 {Z K : Type} [TopologicalSpace Z] [TopologicalSpace K]
    (Q P : C(Z × unitInterval, K)) (hQP : ∀ z, Q (z, 1) = P (z, 0))
    (z : Z) (t : unitInterval) :
    cancelRightEval Q P hQP ((0, z), t) =
      pathConcat
        (pathConcat (Q.comp (prodInr z)) (P.comp (prodInr z)) (hQP z))
        (pathRev (P.comp (prodInr z)))
        (by rw [pathConcat_one]; change P (z, 1) = P (z, unitInterval.symm 0); rw [unitInterval.symm_zero]) t := by
  change (if (t : ℝ) ≤ (1 + 3 * ((0 : unitInterval) : ℝ)) / 4 then
      Q (z, clampI (4 * (t : ℝ) / (1 + 3 * ((0 : unitInterval) : ℝ))))
    else if (t : ℝ) ≤ (1 + ((0 : unitInterval) : ℝ)) / 2 then
      P (z, clampI (4 * (t : ℝ) - 1 - 3 * ((0 : unitInterval) : ℝ)))
    else P (z, clampI (2 - 2 * (t : ℝ)))) = _
  rw [coe_zero_I]
  by_cases h1 : (t : ℝ) ≤ 1 / 2
  · have hhl : ((unitHalfLeft t : unitInterval) : ℝ) = 2 * (t : ℝ) := by
      change min (2 * (t : ℝ)) 1 = 2 * (t : ℝ); exact min_eq_left (by linarith)
    change _ = if (t : ℝ) ≤ 1 / 2 then
        if ((unitHalfLeft t : unitInterval) : ℝ) ≤ 1 / 2 then
          Q (z, unitHalfLeft (unitHalfLeft t))
        else P (z, unitHalfRight (unitHalfLeft t))
      else _
    rw [if_pos h1]
    by_cases h2 : (t : ℝ) ≤ 1 / 4
    · have h2a : (t : ℝ) ≤ (1 + 3 * (0 : ℝ)) / 4 := by linarith
      have h2b : ((unitHalfLeft t : unitInterval) : ℝ) ≤ 1 / 2 := by linarith
      rw [if_pos h2a, if_pos h2b]
      congr 2; ext
      have hv : 4 * (t : ℝ) / (1 + 3 * (0 : ℝ)) = 4 * (t : ℝ) := by ring
      rw [hv, clampI_eq_of_mem (by linarith [t.2.1]) (by linarith)]
      change 4 * (t : ℝ) = min (2 * ((unitHalfLeft t : unitInterval) : ℝ)) 1
      rw [hhl, min_eq_left (by linarith)]; ring
    · have h2a : ¬ ((t : ℝ) ≤ (1 + 3 * (0 : ℝ)) / 4) := by linarith
      have h2b : (t : ℝ) ≤ (1 + (0 : ℝ)) / 2 := by linarith
      have h2c : ¬ (((unitHalfLeft t : unitInterval) : ℝ) ≤ 1 / 2) := by linarith
      rw [if_neg h2a, if_pos h2b, if_neg h2c]
      congr 2; ext
      rw [clampI_eq_of_mem (by linarith) (by linarith)]
      change 4 * (t : ℝ) - 1 - 3 * 0 = max (2 * ((unitHalfLeft t : unitInterval) : ℝ) - 1) 0
      rw [hhl, max_eq_left (by linarith)]; ring
  · have h1a : ¬ ((t : ℝ) ≤ (1 + 3 * (0 : ℝ)) / 4) := by linarith
    have h1b : ¬ ((t : ℝ) ≤ (1 + (0 : ℝ)) / 2) := by linarith
    rw [if_neg h1a, if_neg h1b]
    change P (z, clampI (2 - 2 * (t : ℝ))) =
      if (t : ℝ) ≤ 1 / 2 then _ else P (z, unitInterval.symm (unitHalfRight t))
    rw [if_neg h1]
    congr 2; ext
    rw [clampI_eq_of_mem (by linarith [t.2.2]) (by linarith)]
    change 2 - 2 * (t : ℝ) = 1 - max (2 * (t : ℝ) - 1) 0
    rw [max_eq_left (by linarith)]; ring

lemma cancelRightEval_s1 {Z K : Type} [TopologicalSpace Z] [TopologicalSpace K]
    (Q P : C(Z × unitInterval, K)) (hQP : ∀ z, Q (z, 1) = P (z, 0))
    (z : Z) (t : unitInterval) :
    cancelRightEval Q P hQP ((1, z), t) = Q (z, t) := by
  change (if (t : ℝ) ≤ (1 + 3 * ((1 : unitInterval) : ℝ)) / 4 then
      Q (z, clampI (4 * (t : ℝ) / (1 + 3 * ((1 : unitInterval) : ℝ)))) else _) = Q (z, t)
  rw [coe_one_I]
  have hle : (t : ℝ) ≤ (1 + 3 * (1 : ℝ)) / 4 := by linarith [t.2.2]
  rw [if_pos hle]
  congr 2; ext
  have hv : 4 * (t : ℝ) / (1 + 3 * (1 : ℝ)) = (t : ℝ) := by ring
  rw [hv, clampI_eq_of_mem t.2.1 t.2.2]

/-- Trivialization `X × Ω(K, b₀) → HomotopyFiber g b₀` from a nullhomotopy `G : const b₀ ≃ g`. -/
noncomputable def trivForward {X K : Type} [TopologicalSpace X] [TopologicalSpace K]
    {g : C(X, K)} {b₀ : K} (G : ContinuousMap.Homotopy (ContinuousMap.const X b₀) g) :
    C(X × LoopSpace K b₀, HomotopyFiber g b₀) where
  toFun p :=
    ⟨(p.1,
      pathConcat p.2.1
        ⟨fun t => G (t, p.1), G.continuous.comp (continuous_id.prod_mk continuous_const)⟩
        (by
          have h0 : G (0, p.1) = b₀ := G.apply_zero p.1
          change p.2.1 1 = G (0, p.1); rw [p.2.2.2, h0])),
     ⟨by rw [pathConcat_zero]; exact p.2.2.1,
      by rw [pathConcat_one]; exact G.apply_one p.1⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prod_mk continuous_fst ?_
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine Continuous.if_le
      (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk
          (unitHalfLeft.continuous.comp continuous_snd)))
      (G.continuous.comp ((unitHalfRight.continuous.comp continuous_snd).prod_mk
        (continuous_fst.comp continuous_fst)))
      (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    intro q hq
    have h1 : unitHalfLeft q.2 = 1 := by ext; change min (2 * (q.2 : ℝ)) 1 = 1; rw [hq]; norm_num
    have h2 : unitHalfRight q.2 = 0 := by ext; change max (2 * (q.2 : ℝ) - 1) 0 = 0; rw [hq]; norm_num
    change q.1.2.1 (unitHalfLeft q.2) = G (unitHalfRight q.2, q.1.1)
    rw [h1, h2, q.1.2.2.2]; exact (G.apply_zero q.1.1).symm

/-- Homotopy inverse `HomotopyFiber g b₀ → X × Ω(K, b₀)` of `trivForward G`. -/
noncomputable def trivBackward {X K : Type} [TopologicalSpace X] [TopologicalSpace K]
    {g : C(X, K)} {b₀ : K} (G : ContinuousMap.Homotopy (ContinuousMap.const X b₀) g) :
    C(HomotopyFiber g b₀, X × LoopSpace K b₀) where
  toFun p :=
    (p.1.1,
     ⟨pathConcat p.1.2
        (pathRev ⟨fun t => G (t, p.1.1), G.continuous.comp (continuous_id.prod_mk continuous_const)⟩)
        (by
          have h1 : G (1, p.1.1) = g p.1.1 := G.apply_one p.1.1
          change p.1.2 1 = G (unitInterval.symm 0, p.1.1)
          rw [unitInterval.symm_zero, h1, p.2.2]),
      by rw [pathConcat_zero]; exact p.2.1,
      by
        rw [pathConcat_one]
        change G (unitInterval.symm 1, p.1.1) = b₀
        rw [unitInterval.symm_one]; exact G.apply_zero p.1.1⟩)
  continuous_toFun := by
    refine Continuous.prod_mk (continuous_fst.comp continuous_subtype_val) ?_
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine Continuous.if_le
      (ContinuousEval.continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prod_mk
          (unitHalfLeft.continuous.comp continuous_snd)))
      (G.continuous.comp ((unitInterval.continuous_symm.comp (unitHalfRight.continuous.comp continuous_snd)).prod_mk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))))
      (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    intro q hq
    have h1 : unitHalfLeft q.2 = 1 := by ext; change min (2 * (q.2 : ℝ)) 1 = 1; rw [hq]; norm_num
    have h2 : unitHalfRight q.2 = 0 := by ext; change max (2 * (q.2 : ℝ) - 1) 0 = 0; rw [hq]; norm_num
    change q.1.1.2 (unitHalfLeft q.2) = G (unitInterval.symm (unitHalfRight q.2), q.1.1.1)
    rw [h1, h2, unitInterval.symm_zero, q.1.2.2]; exact (G.apply_one q.1.1.1).symm

theorem trivForward_cohom_bijective {X K : Type} [TopologicalSpace X] [TopologicalSpace K]
    {g : C(X, K)} {b₀ : K} (G : ContinuousMap.Homotopy (ContinuousMap.const X b₀) g) (q : ℕ) :
    Function.Bijective (cohomologyMap (trivForward G) q) := by
  let Q1 : C(HomotopyFiber g b₀ × unitInterval, K) :=
    ⟨fun p => p.1.1.2 p.2,
      ContinuousEval.continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prod_mk continuous_snd)⟩
  let P1 : C(HomotopyFiber g b₀ × unitInterval, K) :=
    ⟨fun p => G (unitInterval.symm p.2, p.1.1.1),
      G.continuous.comp ((unitInterval.continuous_symm.comp continuous_snd).prod_mk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))⟩
  have hQP1 : ∀ z : HomotopyFiber g b₀, Q1 (z, 1) = P1 (z, 0) := fun z => by
    change z.1.2 1 = G (unitInterval.symm 0, z.1.1)
    rw [unitInterval.symm_zero, z.2.2]; exact (G.apply_one z.1.1).symm
  let H1 : ContinuousMap.Homotopy ((trivForward G).comp (trivBackward G)) (ContinuousMap.id _) :=
    { toFun := fun p =>
        ⟨(p.2.1.1,
          ⟨fun t => cancelRightEval Q1 P1 hQP1 (p, t),
            (cancelRightEval Q1 P1 hQP1).continuous.comp (continuous_const.prod_mk continuous_id)⟩),
         ⟨(cancelRightEval_t0 Q1 P1 hQP1 p.1 p.2).trans p.2.2.1,
          (cancelRightEval_t1 Q1 P1 hQP1 p.1 p.2).trans p.2.2.2⟩⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.prod_mk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)) ?_
        exact (ContinuousMap.curry (cancelRightEval Q1 P1 hQP1)).continuous
      map_zero_left := fun z => by
        apply Subtype.ext; apply Prod.ext; · rfl
        ext t
        have h := cancelRightEval_s0 Q1 P1 hQP1 z t
        simpa [Q1, P1, prodInr, trivForward, trivBackward, pathRev, pathConcat,
          unitInterval.symm_symm] using h
      map_one_left := fun z => by
        apply Subtype.ext; apply Prod.ext; · rfl
        ext t; exact cancelRightEval_s1 Q1 P1 hQP1 z t }
  let Q2 : C((X × LoopSpace K b₀) × unitInterval, K) :=
    ⟨fun p => p.1.2.1 p.2,
      ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk continuous_snd)⟩
  let P2 : C((X × LoopSpace K b₀) × unitInterval, K) :=
    ⟨fun p => G (p.2, p.1.1),
      G.continuous.comp (continuous_snd.prod_mk (continuous_fst.comp continuous_fst))⟩
  have hQP2 : ∀ z : X × LoopSpace K b₀, Q2 (z, 1) = P2 (z, 0) := fun z => by
    change z.2.1 1 = G (0, z.1)
    rw [z.2.2.2]; exact (G.apply_zero z.1).symm
  let H2 : ContinuousMap.Homotopy ((trivBackward G).comp (trivForward G)) (ContinuousMap.id _) :=
    { toFun := fun p =>
        (p.2.1,
         ⟨⟨fun t => cancelRightEval Q2 P2 hQP2 (p, t),
            (cancelRightEval Q2 P2 hQP2).continuous.comp (continuous_const.prod_mk continuous_id)⟩,
          (cancelRightEval_t0 Q2 P2 hQP2 p.1 p.2).trans p.2.2.2.1,
          (cancelRightEval_t1 Q2 P2 hQP2 p.1 p.2).trans p.2.2.2.2⟩)
      continuous_toFun := by
        refine Continuous.prod_mk (continuous_fst.comp continuous_snd) ?_
        refine Continuous.subtype_mk ?_ _
        exact (ContinuousMap.curry (cancelRightEval Q2 P2 hQP2)).continuous
      map_zero_left := fun z => by
        apply Prod.ext; · rfl
        apply Subtype.ext; ext t
        exact cancelRightEval_s0 Q2 P2 hQP2 z t
      map_one_left := fun z => by
        apply Prod.ext; · rfl
        apply Subtype.ext; ext t
        exact cancelRightEval_s1 Q2 P2 hQP2 z t }
  exact cohomologyMap_bijective_of_homotopyEquiv (trivForward G) (trivBackward G) H1 H2 q

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.PathTriv
