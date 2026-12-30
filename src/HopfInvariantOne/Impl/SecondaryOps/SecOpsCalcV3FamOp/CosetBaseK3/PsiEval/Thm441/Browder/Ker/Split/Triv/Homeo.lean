import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitSub
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel.HomotopyFive

/-!
# Homeomorphism `hofib(psiLoopG) ≃ ΩE_3`

Constructs the explicit continuous inverse `psiLoopToHofib` of `psiLoopHofibToLoop`,
proving that `psiLoopHofibToLoop` is a homeomorphism and hence induces bijections on
mod 2 singular cohomology in all degrees.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.Homeo

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitSub
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel

/-- Explicit continuous inverse `ΩE_3 → hofib(psiLoopG)` of `psiLoopHofibToLoop`. -/
noncomputable def psiLoopToHofib (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    C(psiLoopSpace S σ ι ψ,
      HomotopyFiber (psiLoopG S σ ι ψ) (psiLoopGBase S σ ι ψ)) where
  toFun γ :=
    ⟨(⟨⟨fun s =>
          ⟨((γ.1 s).1.1,
            ⟨fun t => (γ.1 s).1.2 t 0,
              (continuous_apply (0 : Fin 3)).comp (γ.1 s).1.2.continuous⟩),
           ⟨congrFun (γ.1 s).2.1 0, congrFun (γ.1 s).2.2 0⟩⟩,
        by
          refine Continuous.subtype_mk ?_ _
          refine Continuous.prod_mk ?_ ?_
          · exact continuous_fst.comp (continuous_subtype_val.comp γ.1.continuous)
          · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
            change Continuous fun st : unitInterval × unitInterval => ((γ.1 st.1).1.2 st.2) 0
            exact (continuous_apply (0 : Fin 3)).comp
              (ContinuousEval.continuous_eval.comp
                ((continuous_snd.comp (continuous_subtype_val.comp (γ.1.continuous.comp continuous_fst))).prod_mk
                  continuous_snd))⟩,
        by
          apply Subtype.ext
          apply Prod.ext
          · exact congrArg (fun e : psiE3 S σ ι ψ => e.1.1) γ.2.1
          · ext t
            exact congrFun (congrArg (fun e : psiE3 S σ ι ψ => e.1.2 t) γ.2.1) 0,
        by
          apply Subtype.ext
          apply Prod.ext
          · exact congrArg (fun e : psiE3 S σ ι ψ => e.1.1) γ.2.2
          · ext t
            exact congrFun (congrArg (fun e : psiE3 S σ ι ψ => e.1.2 t) γ.2.2) 0⟩,
      ⟨fun t =>
        (⟨⟨fun s => (γ.1 s).1.2 t 1,
            (continuous_apply (1 : Fin 3)).comp
              (ContinuousEval.continuous_eval.comp
                ((continuous_snd.comp (continuous_subtype_val.comp γ.1.continuous)).prod_mk
                  continuous_const))⟩,
          congrFun (congrArg (fun e : psiE3 S σ ι ψ => e.1.2 t) γ.2.1) 1,
          congrFun (congrArg (fun e : psiE3 S σ ι ψ => e.1.2 t) γ.2.2) 1⟩,
         ⟨⟨fun s => (γ.1 s).1.2 t 2,
            (continuous_apply (2 : Fin 3)).comp
              (ContinuousEval.continuous_eval.comp
                ((continuous_snd.comp (continuous_subtype_val.comp γ.1.continuous)).prod_mk
                  continuous_const))⟩,
          congrFun (congrArg (fun e : psiE3 S σ ι ψ => e.1.2 t) γ.2.1) 2,
          congrFun (congrArg (fun e : psiE3 S σ ι ψ => e.1.2 t) γ.2.2) 2⟩),
        by
          refine Continuous.prod_mk ?_ ?_
          · refine Continuous.subtype_mk ?_ _
            refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
            change Continuous fun ts : unitInterval × unitInterval => ((γ.1 ts.2).1.2 ts.1) 1
            exact (continuous_apply (1 : Fin 3)).comp
              (ContinuousEval.continuous_eval.comp
                ((continuous_snd.comp (continuous_subtype_val.comp (γ.1.continuous.comp continuous_snd))).prod_mk
                  continuous_fst))
          · refine Continuous.subtype_mk ?_ _
            refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
            change Continuous fun ts : unitInterval × unitInterval => ((γ.1 ts.2).1.2 ts.1) 2
            exact (continuous_apply (2 : Fin 3)).comp
              (ContinuousEval.continuous_eval.comp
                ((continuous_snd.comp (continuous_subtype_val.comp (γ.1.continuous.comp continuous_snd))).prod_mk
                  continuous_fst))⟩),
     ⟨by
        apply Prod.ext
        · apply Subtype.ext; ext s; exact congrFun (γ.1 s).2.1 1
        · apply Subtype.ext; ext s; exact congrFun (γ.1 s).2.1 2,
      by
        apply Prod.ext
        · apply Subtype.ext; ext s; exact congrFun (γ.1 s).2.2 1
        · apply Subtype.ext; ext s; exact congrFun (γ.1 s).2.2 2⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prod_mk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      refine Continuous.subtype_mk ?_ _
      refine Continuous.prod_mk ?_ ?_
      · exact continuous_fst.comp (continuous_subtype_val.comp
          (ContinuousEval.continuous_eval.comp
            ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd)))
      · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        change Continuous fun a : (psiLoopSpace S σ ι ψ × unitInterval) × unitInterval =>
          ((a.1.1.1 a.1.2).1.2 a.2) 0
        exact (continuous_apply (0 : Fin 3)).comp
          (ContinuousEval.continuous_eval.comp
            ((continuous_snd.comp (continuous_subtype_val.comp
                (ContinuousEval.continuous_eval.comp
                  ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prod_mk
                    (continuous_snd.comp continuous_fst))))).prod_mk
              continuous_snd))
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      refine Continuous.prod_mk ?_ ?_
      · refine Continuous.subtype_mk ?_ _
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        change Continuous fun a : (psiLoopSpace S σ ι ψ × unitInterval) × unitInterval =>
          ((a.1.1.1 a.2).1.2 a.1.2) 1
        exact (continuous_apply (1 : Fin 3)).comp
          (ContinuousEval.continuous_eval.comp
            ((continuous_snd.comp (continuous_subtype_val.comp
                (ContinuousEval.continuous_eval.comp
                  ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prod_mk
                    continuous_snd)))).prod_mk
              (continuous_snd.comp continuous_fst)))
      · refine Continuous.subtype_mk ?_ _
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        change Continuous fun a : (psiLoopSpace S σ ι ψ × unitInterval) × unitInterval =>
          ((a.1.1.1 a.2).1.2 a.1.2) 2
        exact (continuous_apply (2 : Fin 3)).comp
          (ContinuousEval.continuous_eval.comp
            ((continuous_snd.comp (continuous_subtype_val.comp
                (ContinuousEval.continuous_eval.comp
                  ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prod_mk
                    continuous_snd)))).prod_mk
              (continuous_snd.comp continuous_fst)))

lemma psiLoopHofibToLoop_comp_toHofib (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    (psiLoopHofibToLoop S σ ι ψ).comp (psiLoopToHofib S σ ι ψ) = ContinuousMap.id _ := by
  ext γ
  apply Subtype.ext
  ext s
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · ext t i
    fin_cases i <;> rfl

lemma psiLoopToHofib_comp_hofibToLoop (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    (psiLoopToHofib S σ ι ψ).comp (psiLoopHofibToLoop S σ ι ψ) = ContinuousMap.id _ := by
  ext p
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext; ext s
    apply Subtype.ext; apply Prod.ext
    · rfl
    · ext t; rfl
  · ext t
    · apply Subtype.ext; ext s; rfl
    · apply Subtype.ext; ext s; rfl

theorem psiLoopHofibToLoop_cohom_bijective (S : SteenrodSquareOperations)
    (σ : SuspensionStructure S) (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) (q : ℕ) :
    Function.Bijective (cohomologyMap (psiLoopHofibToLoop S σ ι ψ) q) := by
  refine cohomologyMap_bijective_of_homotopyEquiv
    (psiLoopHofibToLoop S σ ι ψ) (psiLoopToHofib S σ ι ψ) ?_ ?_ q
  · rw [psiLoopHofibToLoop_comp_toHofib]
    exact ContinuousMap.Homotopy.refl _
  · rw [psiLoopToHofib_comp_hofibToLoop]
    exact ContinuousMap.Homotopy.refl _

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.Homeo
