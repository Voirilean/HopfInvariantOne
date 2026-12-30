import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.GeomConst

/-!
# Homeomorphism `ΩE_3 ≃ₜ HomotopyFiber psiF45Map psiF45Base`

Identifies `psiLoopSpace` with the homotopy fiber of `psiF45Map : ΩE'_2 → ΩK_6 × ΩK_7` over
`psiF45Base`, commuting on the nose with the projection `psiLoopProj : ΩE_3 → ΩE'_2`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.LoopHomeo

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.GeomConst

noncomputable section

/-- Forward map `ΩE_3 → HomotopyFiber psiF45Map psiF45Base`. -/
def psiLoopSpaceToHofib (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    C(psiLoopSpace S σ ι ψ,
      HomotopyFiber (psiF45Map S σ ι ψ) (psiF45Base S σ ι ψ)) where
  toFun γ :=
    ⟨(psiLoopProj S σ ι ψ γ,
      { toFun := fun s =>
          (⟨⟨fun t => (γ.1 t).1.2 s 1,
              (continuous_apply (1 : Fin 3)).comp
                (ContinuousEval.continuous_eval.comp
                  ((continuous_snd.comp (continuous_subtype_val.comp γ.1.continuous)).prod_mk
                    continuous_const))⟩,
            by change (γ.1 0).1.2 s 1 = _; rw [γ.2.1]; rfl,
            by change (γ.1 1).1.2 s 1 = _; rw [γ.2.2]; rfl⟩,
           ⟨⟨fun t => (γ.1 t).1.2 s 2,
              (continuous_apply (2 : Fin 3)).comp
                (ContinuousEval.continuous_eval.comp
                  ((continuous_snd.comp (continuous_subtype_val.comp γ.1.continuous)).prod_mk
                    continuous_const))⟩,
            by change (γ.1 0).1.2 s 2 = _; rw [γ.2.1]; rfl,
            by change (γ.1 1).1.2 s 2 = _; rw [γ.2.2]; rfl⟩)
        continuous_toFun := by
          refine (Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _).prod_mk
            (Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _)
          · exact (continuous_apply (1 : Fin 3)).comp (ContinuousEval.continuous_eval.comp
              ((continuous_snd.comp (continuous_subtype_val.comp (γ.1.continuous.comp continuous_snd))).prod_mk
                continuous_fst))
          · exact (continuous_apply (2 : Fin 3)).comp (ContinuousEval.continuous_eval.comp
              ((continuous_snd.comp (continuous_subtype_val.comp (γ.1.continuous.comp continuous_snd))).prod_mk
                continuous_fst)) }),
      by
        apply Prod.ext <;> (apply Subtype.ext; ext t)
        · exact congrArg (fun f => f 1) (γ.1 t).2.1
        · exact congrArg (fun f => f 2) (γ.1 t).2.1,
      by
        apply Prod.ext <;> (apply Subtype.ext; ext t)
        · exact congrArg (fun f => f 1) (γ.1 t).2.2
        · exact congrArg (fun f => f 2) (γ.1 t).2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((psiLoopProj S σ ι ψ).continuous.prod_mk ?_) _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine (Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _).prod_mk
      (Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _)
    · change Continuous fun a : (psiLoopSpace S σ ι ψ × unitInterval) × unitInterval =>
        ((a.1.1.1 a.2).1.2 a.1.2) (1 : Fin 3)
      exact (continuous_apply (1 : Fin 3)).comp (ContinuousEval.continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp
          (ContinuousEval.continuous_eval.comp
            ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prod_mk continuous_snd)))).prod_mk
          (continuous_snd.comp continuous_fst)))
    · change Continuous fun a : (psiLoopSpace S σ ι ψ × unitInterval) × unitInterval =>
        ((a.1.1.1 a.2).1.2 a.1.2) (2 : Fin 3)
      exact (continuous_apply (2 : Fin 3)).comp (ContinuousEval.continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp
          (ContinuousEval.continuous_eval.comp
            ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prod_mk continuous_snd)))).prod_mk
          (continuous_snd.comp continuous_fst)))

/-- Inverse map `HomotopyFiber psiF45Map psiF45Base → ΩE_3`. -/
def psiLoopSpaceOfHofib (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    C(HomotopyFiber (psiF45Map S σ ι ψ) (psiF45Base S σ ι ψ),
      psiLoopSpace S σ ι ψ) where
  toFun p :=
    ⟨{ toFun := fun t =>
        ⟨((p.1.1.1 t).1.1,
          { toFun := fun s i => match i with
              | ⟨0, _⟩ => (p.1.1.1 t).1.2 s
              | ⟨1, _⟩ => (p.1.2 s).1.1 t
              | ⟨2, _⟩ => (p.1.2 s).2.1 t
            continuous_toFun := by
              refine continuous_pi fun i => ?_
              fin_cases i
              · exact (p.1.1.1 t).1.2.continuous
              · exact ContinuousEval.continuous_eval.comp
                  ((continuous_subtype_val.comp (continuous_fst.comp p.1.2.continuous)).prod_mk
                    continuous_const)
              · exact ContinuousEval.continuous_eval.comp
                  ((continuous_subtype_val.comp (continuous_snd.comp p.1.2.continuous)).prod_mk
                    continuous_const) }),
         funext fun i => by
           fin_cases i
           · exact (p.1.1.1 t).2.1
           · exact congrArg (fun z => z.1.1 t) p.2.1
           · exact congrArg (fun z => z.2.1 t) p.2.1,
         funext fun i => by
           fin_cases i
           · exact (p.1.1.1 t).2.2
           · exact congrArg (fun z => z.1.1 t) p.2.2
           · exact congrArg (fun z => z.2.1 t) p.2.2⟩
       continuous_toFun := by
         refine Continuous.subtype_mk
           ((continuous_fst.comp (continuous_subtype_val.comp p.1.1.1.continuous)).prod_mk
             (ContinuousMap.continuous_of_continuous_uncurry _ (continuous_pi fun i => ?_))) _
         fin_cases i
         · exact ContinuousEval.continuous_eval.comp
             ((continuous_snd.comp (continuous_subtype_val.comp (p.1.1.1.continuous.comp continuous_fst))).prod_mk
               continuous_snd)
         · exact ContinuousEval.continuous_eval.comp
             ((continuous_subtype_val.comp (continuous_fst.comp (p.1.2.continuous.comp continuous_snd))).prod_mk
               continuous_fst)
         · exact ContinuousEval.continuous_eval.comp
             ((continuous_subtype_val.comp (continuous_snd.comp (p.1.2.continuous.comp continuous_snd))).prod_mk
               continuous_fst) },
     by
       apply Subtype.ext; apply Prod.ext
       · exact congrArg (fun e => e.1.1) p.1.1.2.1
       · ext s i; fin_cases i
         · exact congrArg (fun e => e.1.2 s) p.1.1.2.1
         · exact (p.1.2 s).1.2.1
         · exact (p.1.2 s).2.2.1,
     by
       apply Subtype.ext; apply Prod.ext
       · exact congrArg (fun e => e.1.1) p.1.1.2.2
       · ext s i; fin_cases i
         · exact congrArg (fun e => e.1.2 s) p.1.1.2.2
         · exact (p.1.2 s).1.2.2
         · exact (p.1.2 s).2.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    refine Continuous.subtype_mk ?_ _
    refine (continuous_fst.comp (continuous_subtype_val.comp
      (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prod_mk
          continuous_snd)))).prod_mk ?_
    refine ContinuousMap.continuous_of_continuous_uncurry _ (continuous_pi fun i => ?_)
    fin_cases i
    · dsimp only [Function.uncurry, ContinuousMap.coe_mk]
      exact ContinuousEval.continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp
          (ContinuousEval.continuous_eval.comp
            ((continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
              (continuous_fst.comp continuous_fst)))).prod_mk
              (continuous_snd.comp continuous_fst))))).prod_mk
          continuous_snd)
    · dsimp only [Function.uncurry, ContinuousMap.coe_mk]
      exact ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_fst.comp
          (ContinuousEval.continuous_eval.comp
            ((continuous_snd.comp (continuous_subtype_val.comp
              (continuous_fst.comp continuous_fst))).prod_mk
              continuous_snd)))).prod_mk
          (continuous_snd.comp continuous_fst))
    · dsimp only [Function.uncurry, ContinuousMap.coe_mk]
      exact ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp
          (ContinuousEval.continuous_eval.comp
            ((continuous_snd.comp (continuous_subtype_val.comp
              (continuous_fst.comp continuous_fst))).prod_mk
              continuous_snd)))).prod_mk
          (continuous_snd.comp continuous_fst))

lemma psiLoopSpaceOfHofib_toHofib (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) (γ : psiLoopSpace S σ ι ψ) :
    psiLoopSpaceOfHofib S σ ι ψ (psiLoopSpaceToHofib S σ ι ψ γ) = γ := by
  apply Subtype.ext; ext t
  apply Subtype.ext; refine Prod.ext rfl ?_
  ext s i; fin_cases i <;> rfl

lemma psiLoopSpaceToHofib_ofHofib (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
    (p : HomotopyFiber (psiF45Map S σ ι ψ) (psiF45Base S σ ι ψ)) :
    psiLoopSpaceToHofib S σ ι ψ (psiLoopSpaceOfHofib S σ ι ψ p) = p := by
  apply Subtype.ext; apply Prod.ext
  · apply Subtype.ext; ext t; apply Subtype.ext; refine Prod.ext rfl ?_; ext s; rfl
  · ext s <;> rfl

/-- Homeomorphism `ΩE_3 ≃ₜ HomotopyFiber psiF45Map psiF45Base` over `ΩE'_2`. -/
def psiLoopSpaceHomeo (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    psiLoopSpace S σ ι ψ ≃ₜ
      HomotopyFiber (psiF45Map S σ ι ψ) (psiF45Base S σ ι ψ) where
  toFun := psiLoopSpaceToHofib S σ ι ψ
  invFun := psiLoopSpaceOfHofib S σ ι ψ
  left_inv := psiLoopSpaceOfHofib_toHofib S σ ι ψ
  right_inv := psiLoopSpaceToHofib_ofHofib S σ ι ψ
  continuous_toFun := (psiLoopSpaceToHofib S σ ι ψ).continuous
  continuous_invFun := (psiLoopSpaceOfHofib S σ ι ψ).continuous

lemma homotopyFiberProj_comp_psiLoopSpaceHomeo (S : SteenrodSquareOperations)
    (σ : SuspensionStructure S) (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    (homotopyFiberProj (psiF45Map S σ ι ψ) (psiF45Base S σ ι ψ)).comp
      (psiLoopSpaceHomeo S σ ι ψ).toContinuousMap = psiLoopProj S σ ι ψ := by
  ext γ; rfl

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.LoopHomeo
