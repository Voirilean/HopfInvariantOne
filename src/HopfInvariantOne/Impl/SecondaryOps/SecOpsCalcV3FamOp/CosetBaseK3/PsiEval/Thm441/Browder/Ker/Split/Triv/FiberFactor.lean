import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitSub
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

/-!
# Fiber-Inclusion Factorizations for `Phi`

Constructs the canonical basepoint `geomRealBasepoint`, the factorization `j` of
`Φ ∘ prodInr x₀` through `psiOmegaFiberIncl`, and the factorization `m_fib` of
`(Φ ∘ prodInl y₀) ∘ |Sing(Ωi'_2)|` through `psiOmegaFiberIncl`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.FiberFactor

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitSub
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

/-- Canonical 0-cell in `|Sing(B)|` lying over a chosen basepoint `b₀ : B`. -/
noncomputable def geomRealBasepoint {B : Type} [TopologicalSpace B] (b₀ : B) :
    GeomReal (singSimpSet B) :=
  Quot.mk _ ⟨⟨0, ContinuousMap.const _ b₀⟩, ⟨fun _ => 1, by simp [SimplexCategory.toTopObj]; rfl⟩⟩

lemma geomRealCounit_basepoint {B : Type} [TopologicalSpace B] (b₀ : B) :
    geomRealCounit B (geomRealBasepoint b₀) = b₀ := rfl

/-- Factorization `j : Y_{4,5} → ΩF_3` of `Φ ∘ prodInr x₀` through `psiOmegaFiberIncl`. -/
noncomputable def trivInrFactor (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
    (α : C(GeomReal (singSimpSet (psiLoopE2Prime S σ ι ψ)) × psiLoopY45 S σ ι ψ,
      HomotopyFiber
        ((psiLoopG S σ ι ψ).comp (geomRealCounit (psiLoopE2Prime S σ ι ψ)))
        (psiLoopGBase S σ ι ψ)))
    (hα_fst : ∀ y, (α (geomRealBasepoint (psiLoopE2PrimeBase S σ ι ψ), y)).1.1 =
      geomRealBasepoint (psiLoopE2PrimeBase S σ ι ψ)) :
    C(psiLoopY45 S σ ι ψ, psiOmegaFiber3 S σ ι ψ) :=
  let x₀ := geomRealBasepoint (psiLoopE2PrimeBase S σ ι ψ)
  let b₁ := (ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1
  let b₂ := (ψ.univ 3 (by decide)).kMap (emBasepoint 3) 2
  { toFun := fun y =>
      ⟨⟨fun s =>
          ⟨⟨fun t => psiTripleAssemble
              ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 0)
              (((α (x₀, y)).1.2 t).1.1 s)
              (((α (x₀, y)).1.2 t).2.1 s),
            by
              refine continuous_pi ?_
              intro i; fin_cases i
              · exact continuous_const
              · exact ContinuousEval.continuous_eval.comp
                  ((continuous_subtype_val.comp (continuous_fst.comp (α (x₀, y)).1.2.continuous)).prod_mk
                    continuous_const)
              · exact ContinuousEval.continuous_eval.comp
                  ((continuous_subtype_val.comp (continuous_snd.comp (α (x₀, y)).1.2.continuous)).prod_mk
                    continuous_const)⟩,
           by
             funext i; fin_cases i
             · rfl
             · exact congrArg (fun q => q.1.1 s) (α (x₀, y)).2.1
             · exact congrArg (fun q => q.2.1 s) (α (x₀, y)).2.1,
           by
             funext i; fin_cases i
             · rfl
             · have h1 := congrArg (fun q => q.1.1 s) (α (x₀, y)).2.2
               dsimp only at h1
               change ((α (x₀, y)).1.2 1).1.1 s = b₁
               rw [h1, hα_fst y]
               change ((psiLoopG S σ ι ψ) (geomRealCounit (psiLoopE2Prime S σ ι ψ) x₀)).1.1 s = b₁
               rw [geomRealCounit_basepoint]; rfl
             · have h1 := congrArg (fun q => q.2.1 s) (α (x₀, y)).2.2
               dsimp only at h1
               change ((α (x₀, y)).1.2 1).2.1 s = b₂
               rw [h1, hα_fst y]
               change ((psiLoopG S σ ι ψ) (geomRealCounit (psiLoopE2Prime S σ ι ψ) x₀)).2.1 s = b₂
               rw [geomRealCounit_basepoint]; rfl⟩,
        by
          refine Continuous.subtype_mk ?_ _
          refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
          change Continuous fun st : unitInterval × unitInterval =>
            psiTripleAssemble ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 0)
              (((α (x₀, y)).1.2 st.2).1.1 st.1) (((α (x₀, y)).1.2 st.2).2.1 st.1)
          refine continuous_pi ?_
          intro i; fin_cases i
          · exact continuous_const
          · exact ContinuousEval.continuous_eval.comp
              ((continuous_subtype_val.comp (continuous_fst.comp ((α (x₀, y)).1.2.continuous.comp continuous_snd))).prod_mk
                continuous_fst)
          · exact ContinuousEval.continuous_eval.comp
              ((continuous_subtype_val.comp (continuous_snd.comp ((α (x₀, y)).1.2.continuous.comp continuous_snd))).prod_mk
                continuous_fst)⟩,
       by
         apply Subtype.ext; ext t i; fin_cases i
         · rfl
         · exact ((α (x₀, y)).1.2 t).1.2.1
         · exact ((α (x₀, y)).1.2 t).2.2.1,
       by
         apply Subtype.ext; ext t i; fin_cases i
         · rfl
         · exact ((α (x₀, y)).1.2 t).1.2.2
         · exact ((α (x₀, y)).1.2 t).2.2.2⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      refine Continuous.subtype_mk ?_ _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      change Continuous fun yt : (psiLoopY45 S σ ι ψ × unitInterval) × unitInterval =>
        psiTripleAssemble ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 0)
          (((α (x₀, yt.1.1)).1.2 yt.2).1.1 yt.1.2)
          (((α (x₀, yt.1.1)).1.2 yt.2).2.1 yt.1.2)
      refine continuous_pi ?_
      intro i; fin_cases i
      · exact continuous_const
      · exact ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp (continuous_fst.comp
            (ContinuousEval.continuous_eval.comp
              ((continuous_snd.comp (continuous_subtype_val.comp
                (α.continuous.comp (continuous_const.prod_mk (continuous_fst.comp continuous_fst))))).prod_mk
                continuous_snd)))).prod_mk
            (continuous_snd.comp continuous_fst))
      · exact ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp (continuous_snd.comp
            (ContinuousEval.continuous_eval.comp
              ((continuous_snd.comp (continuous_subtype_val.comp
                (α.continuous.comp (continuous_const.prod_mk (continuous_fst.comp continuous_fst))))).prod_mk
                continuous_snd)))).prod_mk
            (continuous_snd.comp continuous_fst)) }

lemma phi_comp_prodInr_eq (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
    (α : C(GeomReal (singSimpSet (psiLoopE2Prime S σ ι ψ)) × psiLoopY45 S σ ι ψ,
      HomotopyFiber
        ((psiLoopG S σ ι ψ).comp (geomRealCounit (psiLoopE2Prime S σ ι ψ)))
        (psiLoopGBase S σ ι ψ)))
    (hα_fst : ∀ y, (α (geomRealBasepoint (psiLoopE2PrimeBase S σ ι ψ), y)).1.1 =
      geomRealBasepoint (psiLoopE2PrimeBase S σ ι ψ)) :
    ((psiLoopHofibToLoop S σ ι ψ).comp
      ((counitLiftFiberMap (psiLoopG S σ ι ψ) (psiLoopGBase S σ ι ψ)).comp α)).comp
      (prodInr (geomRealBasepoint (psiLoopE2PrimeBase S σ ι ψ))) =
    (psiOmegaFiberIncl S σ ι ψ).comp (trivInrFactor S σ ι ψ α hα_fst) := by
  ext y
  apply Subtype.ext; ext s
  apply Subtype.ext; apply Prod.ext
  · change ((geomRealCounit (psiLoopE2Prime S σ ι ψ)
      (α (geomRealBasepoint (psiLoopE2PrimeBase S σ ι ψ), y)).1.1).1 s).1.1 = emBasepoint 3
    rw [hα_fst y, geomRealCounit_basepoint]; rfl
  · ext t i; fin_cases i
    · change ((geomRealCounit (psiLoopE2Prime S σ ι ψ)
        (α (geomRealBasepoint (psiLoopE2PrimeBase S σ ι ψ), y)).1.1).1 s).1.2 t = _
      rw [hα_fst y, geomRealCounit_basepoint]; rfl
    · rfl
    · rfl

/-- Factorization `m_fib : |Sing(ΩF'_2)| → ΩF_3` of `(Φ ∘ prodInl y₀) ∘ |Sing(Ωi'_2)|`
through `psiOmegaFiberIncl`. -/
noncomputable def trivInlFiberFactor (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
    (α : C(GeomReal (singSimpSet (psiLoopE2Prime S σ ι ψ)) × psiLoopY45 S σ ι ψ,
      HomotopyFiber
        ((psiLoopG S σ ι ψ).comp (geomRealCounit (psiLoopE2Prime S σ ι ψ)))
        (psiLoopGBase S σ ι ψ)))
    (hα_fst : ∀ x, (α (x, psiLoopY45Base S σ ι ψ)).1.1 = x) :
    C(GeomReal (singSimpSet (psiLoopF2Prime S σ ι ψ)), psiOmegaFiber3 S σ ι ψ) :=
  let B := psiLoopE2Prime S σ ι ψ
  let F' := psiLoopF2Prime S σ ι ψ
  let incMap : C(GeomReal (singSimpSet F'), GeomReal (singSimpSet B)) :=
    geomRealMap (singSimpMap (psiLoopE2PrimeIncl S σ ι ψ))
  let hcomm := counit_comp_singMap (psiLoopE2PrimeIncl S σ ι ψ)
  let b₁ := (ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1
  let b₂ := (ψ.univ 3 (by decide)).kMap (emBasepoint 3) 2
  { toFun := fun u =>
      ⟨⟨fun s =>
          ⟨⟨fun t => psiTripleAssemble
              (((geomRealCounit F' u).1 s).1 t)
              (((α (incMap u, psiLoopY45Base S σ ι ψ)).1.2 t).1.1 s)
              (((α (incMap u, psiLoopY45Base S σ ι ψ)).1.2 t).2.1 s),
            by
              refine continuous_pi ?_
              intro i; fin_cases i
              · exact ((geomRealCounit F' u).1 s).1.continuous
              · exact ContinuousEval.continuous_eval.comp
                  ((continuous_subtype_val.comp (continuous_fst.comp
                    (α (incMap u, psiLoopY45Base S σ ι ψ)).1.2.continuous)).prod_mk continuous_const)
              · exact ContinuousEval.continuous_eval.comp
                  ((continuous_subtype_val.comp (continuous_snd.comp
                    (α (incMap u, psiLoopY45Base S σ ι ψ)).1.2.continuous)).prod_mk continuous_const)⟩,
           by
             funext i; fin_cases i
             · exact ((geomRealCounit F' u).1 s).2.1
             · exact congrArg (fun q => q.1.1 s) (α (incMap u, psiLoopY45Base S σ ι ψ)).2.1
             · exact congrArg (fun q => q.2.1 s) (α (incMap u, psiLoopY45Base S σ ι ψ)).2.1,
           by
             funext i; fin_cases i
             · exact ((geomRealCounit F' u).1 s).2.2
             · have h1 := congrArg (fun q => q.1.1 s) (α (incMap u, psiLoopY45Base S σ ι ψ)).2.2
               dsimp only at h1
               change ((α (incMap u, psiLoopY45Base S σ ι ψ)).1.2 1).1.1 s = b₁
               rw [h1, hα_fst (incMap u)]
               have hc : geomRealCounit B (incMap u) = psiLoopE2PrimeIncl S σ ι ψ (geomRealCounit F' u) :=
                 ContinuousMap.congr_fun hcomm u
               change ((psiLoopG S σ ι ψ) (geomRealCounit B (incMap u))).1.1 s = b₁
               rw [hc]; rfl
             · have h1 := congrArg (fun q => q.2.1 s) (α (incMap u, psiLoopY45Base S σ ι ψ)).2.2
               dsimp only at h1
               change ((α (incMap u, psiLoopY45Base S σ ι ψ)).1.2 1).2.1 s = b₂
               rw [h1, hα_fst (incMap u)]
               have hc : geomRealCounit B (incMap u) = psiLoopE2PrimeIncl S σ ι ψ (geomRealCounit F' u) :=
                 ContinuousMap.congr_fun hcomm u
               change ((psiLoopG S σ ι ψ) (geomRealCounit B (incMap u))).2.1 s = b₂
               rw [hc]; rfl⟩,
        by
          refine Continuous.subtype_mk ?_ _
          refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
          change Continuous fun st : unitInterval × unitInterval =>
            psiTripleAssemble (((geomRealCounit F' u).1 st.1).1 st.2)
              (((α (incMap u, psiLoopY45Base S σ ι ψ)).1.2 st.2).1.1 st.1)
              (((α (incMap u, psiLoopY45Base S σ ι ψ)).1.2 st.2).2.1 st.1)
          refine continuous_pi ?_
          intro i; fin_cases i
          · exact ContinuousEval.continuous_eval.comp
              ((continuous_subtype_val.comp ((geomRealCounit F' u).1.continuous.comp continuous_fst)).prod_mk
                continuous_snd)
          · exact ContinuousEval.continuous_eval.comp
              ((continuous_subtype_val.comp (continuous_fst.comp
                ((α (incMap u, psiLoopY45Base S σ ι ψ)).1.2.continuous.comp continuous_snd))).prod_mk
                continuous_fst)
          · exact ContinuousEval.continuous_eval.comp
              ((continuous_subtype_val.comp (continuous_snd.comp
                ((α (incMap u, psiLoopY45Base S σ ι ψ)).1.2.continuous.comp continuous_snd))).prod_mk
                continuous_fst)⟩,
       by
         apply Subtype.ext; ext t i; fin_cases i
         · exact congrArg (fun γ : psiF2Prime S σ ι ψ => γ.1 t) (geomRealCounit F' u).2.1
         · exact ((α (incMap u, psiLoopY45Base S σ ι ψ)).1.2 t).1.2.1
         · exact ((α (incMap u, psiLoopY45Base S σ ι ψ)).1.2 t).2.2.1,
       by
         apply Subtype.ext; ext t i; fin_cases i
         · exact congrArg (fun γ : psiF2Prime S σ ι ψ => γ.1 t) (geomRealCounit F' u).2.2
         · exact ((α (incMap u, psiLoopY45Base S σ ι ψ)).1.2 t).1.2.2
         · exact ((α (incMap u, psiLoopY45Base S σ ι ψ)).1.2 t).2.2.2⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      refine Continuous.subtype_mk ?_ _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      change Continuous fun ut : (GeomReal (singSimpSet F') × unitInterval) × unitInterval =>
        psiTripleAssemble (((geomRealCounit F' ut.1.1).1 ut.1.2).1 ut.2)
          (((α (incMap ut.1.1, psiLoopY45Base S σ ι ψ)).1.2 ut.2).1.1 ut.1.2)
          (((α (incMap ut.1.1, psiLoopY45Base S σ ι ψ)).1.2 ut.2).2.1 ut.1.2)
      refine continuous_pi ?_
      intro i; fin_cases i
      · exact ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp (ContinuousEval.continuous_eval.comp
            ((continuous_subtype_val.comp ((geomRealCounit F').continuous.comp
              (continuous_fst.comp continuous_fst))).prod_mk
              (continuous_snd.comp continuous_fst)))).prod_mk
            continuous_snd)
      · exact ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp (continuous_fst.comp
            (ContinuousEval.continuous_eval.comp
              ((continuous_snd.comp (continuous_subtype_val.comp
                (α.continuous.comp ((incMap.continuous.comp (continuous_fst.comp continuous_fst)).prod_mk
                  continuous_const)))).prod_mk
                continuous_snd)))).prod_mk
            (continuous_snd.comp continuous_fst))
      · exact ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp (continuous_snd.comp
            (ContinuousEval.continuous_eval.comp
              ((continuous_snd.comp (continuous_subtype_val.comp
                (α.continuous.comp ((incMap.continuous.comp (continuous_fst.comp continuous_fst)).prod_mk
                  continuous_const)))).prod_mk
                continuous_snd)))).prod_mk
            (continuous_snd.comp continuous_fst)) }

lemma phi_comp_prodInl_inc_eq (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
    (α : C(GeomReal (singSimpSet (psiLoopE2Prime S σ ι ψ)) × psiLoopY45 S σ ι ψ,
      HomotopyFiber
        ((psiLoopG S σ ι ψ).comp (geomRealCounit (psiLoopE2Prime S σ ι ψ)))
        (psiLoopGBase S σ ι ψ)))
    (hα_fst : ∀ x, (α (x, psiLoopY45Base S σ ι ψ)).1.1 = x) :
    (((psiLoopHofibToLoop S σ ι ψ).comp
      ((counitLiftFiberMap (psiLoopG S σ ι ψ) (psiLoopGBase S σ ι ψ)).comp α)).comp
      (prodInl (psiLoopY45Base S σ ι ψ))).comp
      (geomRealMap (singSimpMap (psiLoopE2PrimeIncl S σ ι ψ))) =
    (psiOmegaFiberIncl S σ ι ψ).comp (trivInlFiberFactor S σ ι ψ α hα_fst) := by
  have hcomm := counit_comp_singMap (psiLoopE2PrimeIncl S σ ι ψ)
  ext u
  apply Subtype.ext; ext s
  apply Subtype.ext; apply Prod.ext
  · have hc : geomRealCounit (psiLoopE2Prime S σ ι ψ)
        (geomRealMap (singSimpMap (psiLoopE2PrimeIncl S σ ι ψ)) u) =
        psiLoopE2PrimeIncl S σ ι ψ (geomRealCounit (psiLoopF2Prime S σ ι ψ) u) :=
      ContinuousMap.congr_fun hcomm u
    change ((geomRealCounit (psiLoopE2Prime S σ ι ψ)
      (α (geomRealMap (singSimpMap (psiLoopE2PrimeIncl S σ ι ψ)) u, psiLoopY45Base S σ ι ψ)).1.1).1 s).1.1 =
      emBasepoint 3
    rw [hα_fst, hc]; rfl
  · ext t i; fin_cases i
    · have hc : geomRealCounit (psiLoopE2Prime S σ ι ψ)
          (geomRealMap (singSimpMap (psiLoopE2PrimeIncl S σ ι ψ)) u) =
          psiLoopE2PrimeIncl S σ ι ψ (geomRealCounit (psiLoopF2Prime S σ ι ψ) u) :=
        ContinuousMap.congr_fun hcomm u
      change ((geomRealCounit (psiLoopE2Prime S σ ι ψ)
        (α (geomRealMap (singSimpMap (psiLoopE2PrimeIncl S σ ι ψ)) u, psiLoopY45Base S σ ι ψ)).1.1).1 s).1.2 t = _
      rw [hα_fst, hc]; rfl
    · rfl
    · rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.FiberFactor
