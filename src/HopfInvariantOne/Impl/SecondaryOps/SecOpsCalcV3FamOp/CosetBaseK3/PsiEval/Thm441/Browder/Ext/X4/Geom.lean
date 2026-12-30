import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4Split

/-!
# Geometric Helpers for `M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_EXT_X4`

Provides:
1. The coordinate-swap involution `swapLoop` on `Ω(Ω K)` and its naturality.
2. The canonical comparison map `loopToHofib : Ω(HomotopyFiber k (k x₀)) → HomotopyFiber (Ω k) _`
   intertwining `Ω(homotopyFiberIncl k x₀)` with `homotopyFiberIncl (Ω k) ∘ swapLoop`.
3. Explicit unit homotopies `loopMul ∘ axisLeft ≃ id` and `loopMul ∘ axisRight ≃ id`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Geom

open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit

noncomputable section

abbrev MLoopSpace (Y : Type) [TopologicalSpace Y] (y₀ : Y) : Type :=
  HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace Y y₀

def constLoop {K : Type} [TopologicalSpace K] (b₀ : K) : MLoopSpace K b₀ :=
  ⟨ContinuousMap.const _ b₀, rfl, rfl⟩

/-- Coordinate-swap involution `(α ↦ (s ↦ (t ↦ (α t) s)))` on `Ω(Ω(K, b₀))`. -/
def swapLoop (K : Type) [TopologicalSpace K] (b₀ : K) :
    C(MLoopSpace (MLoopSpace K b₀) (constLoop b₀),
      MLoopSpace (MLoopSpace K b₀) (constLoop b₀)) where
  toFun α :=
    ⟨⟨fun s =>
        ⟨⟨fun t => (α.1 t).1 s,
          ContinuousEval.continuous_eval.comp
            ((continuous_subtype_val.comp α.1.continuous).prod_mk continuous_const)⟩,
          by change (α.1 0).1 s = b₀; rw [α.2.1]; rfl,
          by change (α.1 1).1 s = b₀; rw [α.2.2]; rfl⟩,
      by
        refine Continuous.subtype_mk ?_ _
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        change Continuous (fun q : unitInterval × unitInterval => (α.1 q.2).1 q.1)
        exact ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp (α.1.continuous.comp continuous_snd)).prod_mk
            continuous_fst)⟩,
     by
       apply Subtype.ext; apply ContinuousMap.ext; intro t
       exact (α.1 t).2.1,
     by
       apply Subtype.ext; apply ContinuousMap.ext; intro t
       exact (α.1 t).2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous (fun q : (MLoopSpace (MLoopSpace K b₀) (constLoop b₀) × unitInterval) × unitInterval =>
      (q.1.1.1 q.2).1 q.1.2)
    exact ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp
        (ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prod_mk
            continuous_snd))).prod_mk
        (continuous_snd.comp continuous_fst))

lemma swapLoop_comp_swapLoop (K : Type) [TopologicalSpace K] (b₀ : K) :
    (swapLoop K b₀).comp (swapLoop K b₀) = ContinuousMap.id _ := by
  ext α; rfl

lemma swapLoop_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x₀ : X) :
    (loopMap (loopMap f x₀) (constLoop x₀)).comp (swapLoop X x₀) =
      (swapLoop Y (f x₀)).comp (loopMap (loopMap f x₀) (constLoop x₀)) := by
  ext α; rfl

/-- Canonical map `Ω(HomotopyFiber k (k x₀)) → HomotopyFiber (Ω k) (constLoop (k x₀))`. -/
def loopToHofib {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (x₀ : B) :
    C(MLoopSpace (HomotopyFiber k (k x₀)) ⟨(x₀, ContinuousMap.const _ (k x₀)), rfl, rfl⟩,
      HomotopyFiber (loopMap k x₀) ((loopMap k x₀) (constLoop x₀))) where
  toFun γ :=
    ⟨(⟨⟨fun t => (γ.1 t).1.1, continuous_fst.comp (continuous_subtype_val.comp γ.1.continuous)⟩,
        by change (γ.1 0).1.1 = x₀; rw [γ.2.1],
        by change (γ.1 1).1.1 = x₀; rw [γ.2.2]⟩,
      ⟨fun s =>
        ⟨⟨fun t => (γ.1 t).1.2 s,
          ContinuousEval.continuous_eval.comp
            ((continuous_snd.comp (continuous_subtype_val.comp γ.1.continuous)).prod_mk
              continuous_const)⟩,
          by change (γ.1 0).1.2 s = k x₀; rw [γ.2.1]; rfl,
          by change (γ.1 1).1.2 s = k x₀; rw [γ.2.2]; rfl⟩,
        by
          refine Continuous.subtype_mk ?_ _
          refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
          change Continuous (fun q : unitInterval × unitInterval => (γ.1 q.2).1.2 q.1)
          exact ContinuousEval.continuous_eval.comp
            ((continuous_snd.comp
              (continuous_subtype_val.comp (γ.1.continuous.comp continuous_snd))).prod_mk
              continuous_fst)⟩),
     by
       apply Subtype.ext; apply ContinuousMap.ext; intro t
       exact (γ.1 t).2.1,
     by
       apply Subtype.ext; apply ContinuousMap.ext; intro t
       exact (γ.1 t).2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prod_mk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      change Continuous (fun q : MLoopSpace (HomotopyFiber k (k x₀))
          ⟨(x₀, ContinuousMap.const _ (k x₀)), rfl, rfl⟩ × unitInterval => (q.1.1 q.2).1.1)
      exact continuous_fst.comp (continuous_subtype_val.comp
        (ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd)))
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      refine Continuous.subtype_mk ?_ _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      change Continuous (fun q : (MLoopSpace (HomotopyFiber k (k x₀))
          ⟨(x₀, ContinuousMap.const _ (k x₀)), rfl, rfl⟩ × unitInterval) × unitInterval =>
        (q.1.1.1 q.2).1.2 q.1.2)
      exact ContinuousEval.continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp
          (ContinuousEval.continuous_eval.comp
            ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prod_mk
              continuous_snd)))).prod_mk
          (continuous_snd.comp continuous_fst))

lemma loopToHofib_comp_incl {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (x₀ : B) :
    (loopToHofib k x₀).comp (loopMap (homotopyFiberIncl k x₀) (constLoop (k x₀))) =
      (homotopyFiberIncl (loopMap k x₀) (constLoop x₀)).comp (swapLoop K (k x₀)) := by
  ext α
  rfl

/-- Explicit homotopy `loopMul (γ, constLoop y₀) ≃ γ`. -/
def loopMul_axisLeft_homotopy {Y : Type} [TopologicalSpace Y] (y₀ : Y) :
    ContinuousMap.Homotopy
      ((loopMul Y y₀).comp
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (constLoop y₀))))
      (ContinuousMap.id (MLoopSpace Y y₀)) where
  toFun p :=
    ⟨⟨fun t => p.2.1 ⟨min ((2 - (p.1 : ℝ)) * (t : ℝ)) 1,
        le_min (mul_nonneg (by linarith [p.1.2.2]) t.2.1) zero_le_one,
        min_le_right _ _⟩,
      p.2.1.continuous.comp
        ((Continuous.min (continuous_const.mul continuous_subtype_val)
          continuous_const).subtype_mk _)⟩,
      by
        have h0 : (⟨min ((2 - (p.1 : ℝ)) * ((0 : unitInterval) : ℝ)) 1,
            le_min (mul_nonneg (by linarith [p.1.2.2]) (0 : unitInterval).2.1) zero_le_one,
            min_le_right _ _⟩ : unitInterval) = 0 := by
          ext; change min ((2 - (p.1 : ℝ)) * 0) 1 = 0; simp
        exact (congrArg p.2.1 h0).trans p.2.2.1,
      by
        have h1 : (⟨min ((2 - (p.1 : ℝ)) * ((1 : unitInterval) : ℝ)) 1,
            le_min (mul_nonneg (by linarith [p.1.2.2]) (1 : unitInterval).2.1) zero_le_one,
            min_le_right _ _⟩ : unitInterval) = 1 := by
          ext; change min ((2 - (p.1 : ℝ)) * 1) 1 = 1
          rw [mul_one, min_eq_right (by linarith [p.1.2.2])]
        exact (congrArg p.2.1 h1).trans p.2.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous (fun q : (unitInterval × MLoopSpace Y y₀) × unitInterval =>
      q.1.2.1 ⟨min ((2 - (q.1.1 : ℝ)) * (q.2 : ℝ)) 1, _⟩)
    have h0 : Continuous (fun q : (unitInterval × MLoopSpace Y y₀) × unitInterval => q.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have hc1 : Continuous (fun q : (unitInterval × MLoopSpace Y y₀) × unitInterval =>
        min ((2 - (q.1.1 : ℝ)) * (q.2 : ℝ)) 1) :=
      Continuous.min
        ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
          (continuous_subtype_val.comp continuous_snd))
        continuous_const
    exact ContinuousEval.continuous_eval.comp (h0.prod_mk (hc1.subtype_mk _))
  map_zero_left γ := by
    apply Subtype.ext; apply ContinuousMap.ext; intro t
    change γ.1 ⟨min ((2 - (0 : ℝ)) * (t : ℝ)) 1, _⟩ =
      if (t : ℝ) ≤ 1 / 2 then γ.1 (unitHalfLeft t) else y₀
    split_ifs with ht
    · congr 1; ext; change min ((2 - 0) * (t : ℝ)) 1 = min (2 * (t : ℝ)) 1; ring_nf
    · have h1 : (⟨min ((2 - (0 : ℝ)) * (t : ℝ)) 1,
          le_min (mul_nonneg (by norm_num) t.2.1) zero_le_one,
          min_le_right _ _⟩ : unitInterval) = 1 := by
        ext; change min ((2 - 0) * (t : ℝ)) 1 = 1
        rw [min_eq_right (by linarith)]
      exact (congrArg γ.1 h1).trans γ.2.2
  map_one_left γ := by
    apply Subtype.ext; apply ContinuousMap.ext; intro t
    change γ.1 ⟨min ((2 - (1 : ℝ)) * (t : ℝ)) 1, _⟩ = γ.1 t
    congr 1; ext
    change min ((2 - 1) * (t : ℝ)) 1 = (t : ℝ)
    rw [show (2 - 1 : ℝ) * (t : ℝ) = (t : ℝ) by ring, min_eq_left t.2.2]

/-- Explicit homotopy `loopMul (constLoop y₀, γ) ≃ γ`. -/
def loopMul_axisRight_homotopy {Y : Type} [TopologicalSpace Y] (y₀ : Y) :
    ContinuousMap.Homotopy
      ((loopMul Y y₀).comp
        ((ContinuousMap.const _ (constLoop y₀)).prodMk (ContinuousMap.id _)))
      (ContinuousMap.id (MLoopSpace Y y₀)) where
  toFun p :=
    ⟨⟨fun t => p.2.1 ⟨max ((2 - (p.1 : ℝ)) * (t : ℝ) - (1 - (p.1 : ℝ))) 0,
        le_max_right _ _,
        max_le (by
          have h1 : (2 - (p.1 : ℝ)) * (t : ℝ) ≤ (2 - (p.1 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left t.2.2 (by linarith [p.1.2.2])
          linarith) zero_le_one⟩,
      p.2.1.continuous.comp
        ((Continuous.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)
          continuous_const).subtype_mk _)⟩,
      by
        have h0 : (⟨max ((2 - (p.1 : ℝ)) * ((0 : unitInterval) : ℝ) - (1 - (p.1 : ℝ))) 0,
            le_max_right _ _,
            max_le (by
              change (2 - (p.1 : ℝ)) * 0 - (1 - (p.1 : ℝ)) ≤ 1
              linarith [p.1.2.1, p.1.2.2]) zero_le_one⟩ : unitInterval) = 0 := by
          ext; change max ((2 - (p.1 : ℝ)) * 0 - (1 - (p.1 : ℝ))) 0 = 0
          rw [mul_zero, zero_sub, max_eq_right (by linarith [p.1.2.2])]
        exact (congrArg p.2.1 h0).trans p.2.2.1,
      by
        have h1 : (⟨max ((2 - (p.1 : ℝ)) * ((1 : unitInterval) : ℝ) - (1 - (p.1 : ℝ))) 0,
            le_max_right _ _,
            max_le (by
              change (2 - (p.1 : ℝ)) * 1 - (1 - (p.1 : ℝ)) ≤ 1
              linarith) zero_le_one⟩ : unitInterval) = 1 := by
          ext; change max ((2 - (p.1 : ℝ)) * 1 - (1 - (p.1 : ℝ))) 0 = 1
          have : (2 - (p.1 : ℝ)) * 1 - (1 - (p.1 : ℝ)) = 1 := by ring
          rw [this]; norm_num
        exact (congrArg p.2.1 h1).trans p.2.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous (fun q : (unitInterval × MLoopSpace Y y₀) × unitInterval =>
      q.1.2.1 ⟨max ((2 - (q.1.1 : ℝ)) * (q.2 : ℝ) - (1 - (q.1.1 : ℝ))) 0, _⟩)
    have h0 : Continuous (fun q : (unitInterval × MLoopSpace Y y₀) × unitInterval => q.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have hc1 : Continuous (fun q : (unitInterval × MLoopSpace Y y₀) × unitInterval =>
        max ((2 - (q.1.1 : ℝ)) * (q.2 : ℝ) - (1 - (q.1.1 : ℝ))) 0) :=
      Continuous.max
        (((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
          (continuous_subtype_val.comp continuous_snd)).sub
          (continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))))
        continuous_const
    exact ContinuousEval.continuous_eval.comp (h0.prod_mk (hc1.subtype_mk _))
  map_zero_left γ := by
    apply Subtype.ext; apply ContinuousMap.ext; intro t
    change γ.1 ⟨max ((2 - (0 : ℝ)) * (t : ℝ) - (1 - (0 : ℝ))) 0, _⟩ =
      if (t : ℝ) ≤ 1 / 2 then y₀ else γ.1 (unitHalfRight t)
    split_ifs with ht
    · have h0 : (⟨max ((2 - (0 : ℝ)) * (t : ℝ) - (1 - (0 : ℝ))) 0,
          le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩ : unitInterval) = 0 := by
        ext; change max ((2 - 0) * (t : ℝ) - (1 - 0)) 0 = 0
        rw [max_eq_right (by linarith)]
      exact (congrArg γ.1 h0).trans γ.2.1
    · congr 1; ext; change max ((2 - 0) * (t : ℝ) - (1 - 0)) 0 = max (2 * (t : ℝ) - 1) 0; ring_nf
  map_one_left γ := by
    apply Subtype.ext; apply ContinuousMap.ext; intro t
    change γ.1 ⟨max ((2 - (1 : ℝ)) * (t : ℝ) - (1 - (1 : ℝ))) 0, _⟩ = γ.1 t
    congr 1; ext
    change max ((2 - 1) * (t : ℝ) - (1 - 1)) 0 = (t : ℝ)
    rw [show (2 - 1 : ℝ) * (t : ℝ) - (1 - 1) = (t : ℝ) by ring, max_eq_left t.2.1]

end
end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Geom
