import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.PathTriv

/-!
# Right Inverse Homotopy, Loop-Product Homeomorphism, and Cohomology Bijection

Completes the homotopy equivalence `hofibTrivFwd` / `hofibTrivBwd` (`hofibTriv_fwd_bwd`),
constructs `loopProdHomeo : ΩB₁ × ΩB₂ ≃ₜ Ω(B₁ × B₂)`, and proves
`cohomologyMap_bijective_of_homotopyEquiv`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.HofibSplit

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.PathTriv

noncomputable section

/-- Right inverse homotopy `fwd ∘ bwd ≃ id` on `HomotopyFiber g b₀`. -/
lemma hofibTriv_fwd_bwd {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {g : C(X, B)} {b₀ : B}
    (H : ContinuousMap.Homotopy (ContinuousMap.const X b₀) g) :
    ContinuousMap.Homotopic ((hofibTrivFwd H).comp (hofibTrivBwd H))
      (ContinuousMap.id (HomotopyFiber g b₀)) := by
  let shrinkEnd : unitInterval × X → C(unitInterval, B) := fun p =>
    { toFun := fun t => H (⟨1 - (p.1 : ℝ) * (1 - (t : ℝ)),
        by nlinarith [p.1.2.1, p.1.2.2, t.2.1, t.2.2],
        by nlinarith [p.1.2.1, p.1.2.2, t.2.1, t.2.2]⟩, p.2)
      continuous_toFun := H.continuous.comp
        (((continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_subtype_val))).subtype_mk _).prod_mk
          continuous_const) }
  have hshrink_cont : Continuous fun q : (unitInterval × HomotopyFiber g b₀) × unitInterval =>
      shrinkEnd (q.1.1, q.1.2.1.1) q.2 := by
    refine H.continuous.comp ?_
    refine (Continuous.subtype_mk
      (continuous_const.sub
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
          (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))) _).prod_mk
      (continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
  let mid : C(HomotopyFiber g b₀, HomotopyFiber g b₀) :=
    { toFun := fun p => ⟨(p.1.1, p.1.2.comp (unitQuadRescale.curry 1)),
        by change p.1.2 (unitQuadRescale (1, 0)) = b₀; rw [unitQuadRescale_zero_right]; exact p.2.1,
        by change p.1.2 (unitQuadRescale (1, 1)) = g p.1.1; rw [unitQuadRescale_one_right]; exact p.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prod_mk ?_) _
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact ContinuousEval.continuous_eval.comp
          ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prod_mk
            ((unitQuadRescale.curry 1).continuous.comp continuous_snd)) }
  have hshrink_one : ∀ s x, shrinkEnd (s, x) 1 = g x := by
    intro s x
    have h1 : (⟨1 - (s : ℝ) * (1 - ((1 : unitInterval) : ℝ)),
        by simp, by simp⟩ : unitInterval) = 1 := by
      ext; simp
    change H (_, x) = g x; rw [h1]; exact H.map_one_left x
  have hstep1 : ContinuousMap.Homotopic mid ((hofibTrivFwd H).comp (hofibTrivBwd H)) := by
    refine ⟨{
      toFun := fun q =>
        ⟨(q.2.1.1,
          pathConcat
            (pathConcat q.2.1.2 ((shrinkEnd (q.1, q.2.1.1)).comp unitSymm)
              (by
                rw [q.2.2.2]
                change g q.2.1.1 = shrinkEnd (q.1, q.2.1.1) (unitSymm 0)
                rw [unitSymm_zero, hshrink_one]))
            (shrinkEnd (q.1, q.2.1.1))
            (by
              rw [pathConcat_one]
              change shrinkEnd (q.1, q.2.1.1) (unitSymm 1) = shrinkEnd (q.1, q.2.1.1) 0
              rw [unitSymm_one])),
         by rw [pathConcat_zero, pathConcat_zero]; exact q.2.2.1,
         by rw [pathConcat_one]; exact hshrink_one q.1 q.2.1.1⟩
      continuous_toFun := by
        refine Continuous.subtype_mk
          ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prod_mk ?_) _
        have hinner : Continuous fun q : unitInterval × HomotopyFiber g b₀ =>
            pathConcat q.2.1.2 ((shrinkEnd (q.1, q.2.1.1)).comp unitSymm)
              (by
                rw [q.2.2.2]
                change g q.2.1.1 = shrinkEnd (q.1, q.2.1.1) (unitSymm 0)
                rw [unitSymm_zero, hshrink_one]) :=
          continuous_pathConcat _ _
            (ContinuousEval.continuous_eval.comp
              ((continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prod_mk
                continuous_snd))
            (hshrink_cont.comp (continuous_fst.prod_mk (unitSymm.continuous.comp continuous_snd))) _
        refine continuous_pathConcat _ _
          (ContinuousEval.continuous_eval.comp ((hinner.comp continuous_fst).prod_mk continuous_snd))
          hshrink_cont _
      map_zero_left := fun p => by
        dsimp only
        refine Subtype.ext (Prod.ext rfl ?_)
        have hcz : shrinkEnd (0, p.1.1) = ContinuousMap.const _ (g p.1.1) := by
          ext t
          have h1 : (⟨1 - ((0 : unitInterval) : ℝ) * (1 - (t : ℝ)),
              by simp, by simp⟩ : unitInterval) = 1 := by
            ext; simp
          change H (_, p.1.1) = g p.1.1; rw [h1]; exact H.map_one_left p.1.1
        have hcz' : (shrinkEnd (0, p.1.1)).comp unitSymm = ContinuousMap.const _ (g p.1.1) := by
          rw [hcz]; ext _; rfl
        simpa [mid, hcz, hcz'] using pathConcat_const_const_eq p.1.2 (g p.1.1) p.2.2
      map_one_left := fun p => by
        dsimp only
        refine Subtype.ext (Prod.ext rfl ?_)
        have hc1 : shrinkEnd (1, p.1.1) = htpyPath H p.1.1 := by
          ext t
          have ht : (⟨1 - ((1 : unitInterval) : ℝ) * (1 - (t : ℝ)),
              by simp [t.2.1, t.2.2], by simp [t.2.1, t.2.2]⟩ : unitInterval) = t := by
            ext; simp
          change H (_, p.1.1) = H (t, p.1.1); rw [ht]
        simp [hofibTrivFwd, hofibTrivBwd, hc1] }⟩
  have hstep2 : ContinuousMap.Homotopic (ContinuousMap.id (HomotopyFiber g b₀)) mid := by
    refine ⟨{
      toFun := fun q => ⟨(q.2.1.1, q.2.1.2.comp (unitQuadRescale.curry q.1)),
        by change q.2.1.2 (unitQuadRescale (q.1, 0)) = b₀
           rw [unitQuadRescale_zero_right]; exact q.2.2.1,
        by change q.2.1.2 (unitQuadRescale (q.1, 1)) = g q.2.1.1
           rw [unitQuadRescale_one_right]; exact q.2.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk
          ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prod_mk ?_) _
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact ContinuousEval.continuous_eval.comp
          ((continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prod_mk
            (unitQuadRescale.continuous.comp ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)))
      map_zero_left := fun p => by
        dsimp only
        refine Subtype.ext (Prod.ext rfl ?_)
        ext t
        change p.1.2 (unitQuadRescale (0, t)) = p.1.2 t; rw [unitQuadRescale_zero_left]
      map_one_left := fun _ => rfl }⟩
  exact hstep1.symm.trans hstep2.symm

/-- Homeomorphism `ΩB₁ × ΩB₂ ≃ₜ Ω(B₁ × B₂)`. -/
def loopProdHomeo {B₁ B₂ : Type} [TopologicalSpace B₁] [TopologicalSpace B₂]
    (b₁ : B₁) (b₂ : B₂) :
    (Specs.SecOpsCosetModelSplit.LoopSpace B₁ b₁ × Specs.SecOpsCosetModelSplit.LoopSpace B₂ b₂) ≃ₜ
      Specs.SecOpsCosetModelSplit.LoopSpace (B₁ × B₂) (b₁, b₂) where
  toFun p :=
    ⟨p.1.1.prodMk p.2.1,
      Prod.ext p.1.2.1 p.2.2.1,
      Prod.ext p.1.2.2 p.2.2.2⟩
  invFun γ :=
    (⟨ContinuousMap.fst.comp γ.1, congrArg Prod.fst γ.2.1, congrArg Prod.fst γ.2.2⟩,
     ⟨ContinuousMap.snd.comp γ.1, congrArg Prod.snd γ.2.1, congrArg Prod.snd γ.2.2⟩)
  left_inv p := by
    apply Prod.ext <;> (apply Subtype.ext; ext t; rfl)
  right_inv γ := by
    apply Subtype.ext; ext t <;> rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact (ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prod_mk continuous_snd)).prod_mk
      (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk continuous_snd))
  continuous_invFun := by
    refine (Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _).prod_mk
      (Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _)
    · exact continuous_fst.comp (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd))
    · exact continuous_snd.comp (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd))

/-- A homotopy equivalence induces a bijection on singular cohomology in every degree. -/
lemma cohomologyMap_bijective_of_homotopyEquiv {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (g : C(B, A))
    (hgf : ContinuousMap.Homotopic (g.comp f) (ContinuousMap.id A))
    (hfg : ContinuousMap.Homotopic (f.comp g) (ContinuousMap.id B)) (q : ℕ) :
    Function.Bijective (cohomologyMap f q) := by
  obtain ⟨H₁⟩ := hgf
  obtain ⟨H₂⟩ := hfg
  have h1 : (cohomologyMap f q).comp (cohomologyMap g q) = LinearMap.id := by
    rw [← cohomologyMap_comp, homotopy_invariance H₁ q, cohomologyMap_id]
  have h2 : (cohomologyMap g q).comp (cohomologyMap f q) = LinearMap.id := by
    rw [← cohomologyMap_comp, homotopy_invariance H₂ q, cohomologyMap_id]
  exact ⟨Function.LeftInverse.injective (fun x => by
      have := LinearMap.congr_fun h2 x; simpa using this),
    Function.RightInverse.surjective (fun y => by
      have := LinearMap.congr_fun h1 y; simpa using this)⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.HofibSplit
