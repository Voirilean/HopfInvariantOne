import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitSub

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit

/-- Pullback map on homotopy fibers induced by `geomRealCounit B : |Sing(B)| → B`. -/
noncomputable def counitLiftFiberMap {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (k : C(B, F)) (b₀ : F) :
    C(HomotopyFiber (k.comp (geomRealCounit B)) b₀, HomotopyFiber k b₀) where
  toFun p := ⟨(geomRealCounit B p.1.1, p.1.2), p.2⟩
  continuous_toFun :=
    (((geomRealCounit B).continuous.comp (continuous_fst.comp continuous_subtype_val)).prod_mk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- Child 1 (`M10M_BROWDER_KER_SPLIT_COUNIT_ISO`): pulling back a homotopy fiber along
`geomRealCounit B : |Sing(B)| → B` induces a cohomology isomorphism in every degree. -/
def CounitFiberCohomIso : Prop :=
  ∀ {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (k : C(B, F)) (b₀ : F) (q : ℕ),
    Function.Bijective (cohomologyMap (counitLiftFiberMap k b₀) q)

/-- Basepoint of `ΩK(ℤ₂, 6) × ΩK(ℤ₂, 7)`. -/
noncomputable def psiLoopGBase (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    LoopSpace (emSpace 6) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1) ×
    LoopSpace (emSpace 7) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 2) :=
  (loopBasepoint ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1),
   loopBasepoint ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 2))

/-- The looped classifying map `Ω(k_1, k_2) ∘ Ωp'_2 : ΩE'_2 → ΩK(ℤ₂, 6) × ΩK(ℤ₂, 7)`. -/
noncomputable def psiLoopG (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    C(psiLoopE2Prime S σ ι ψ,
      LoopSpace (emSpace 6) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1) ×
      LoopSpace (emSpace 7) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 2)) where
  toFun γ :=
    (loopMap (((emPsiProdProj 3 1).comp (ψ.univ 3 (by decide)).kMap).comp
        (homotopyFiberProj (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3))))
        (psiE2PrimeBase S σ ι ψ) γ,
     loopMap (((emPsiProdProj 3 2).comp (ψ.univ 3 (by decide)).kMap).comp
        (homotopyFiberProj (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3))))
        (psiE2PrimeBase S σ ι ψ) γ)
  continuous_toFun :=
    (loopMap _ _).continuous.prod_mk (loopMap _ _).continuous

/-- Assemble a triple `(a₀, a₁, a₂)` into `∀ i : Fin 3, emSpace (3 + psiDeg i)`. -/
def psiTripleAssemble (a₀ : emSpace 4) (a₁ : emSpace 6) (a₂ : emSpace 7) :
    ∀ i : Fin 3, emSpace (3 + psiDeg i)
  | ⟨0, _⟩ => a₀
  | ⟨1, _⟩ => a₁
  | ⟨2, _⟩ => a₂

/-- Canonical map `hofib(psiLoopG) → ΩE_3` reassembling the three coordinates of `E_3`. -/
noncomputable def psiLoopHofibToLoop (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    C(HomotopyFiber (psiLoopG S σ ι ψ) (psiLoopGBase S σ ι ψ), psiLoopSpace S σ ι ψ) where
  toFun p :=
    ⟨⟨fun s =>
      ⟨((p.1.1.1 s).1.1,
        ⟨fun t => psiTripleAssemble ((p.1.1.1 s).1.2 t) ((p.1.2 t).1.1 s) ((p.1.2 t).2.1 s),
        by
          refine continuous_pi ?_
          intro i
          fin_cases i
          · exact (p.1.1.1 s).1.2.continuous
          · exact (ContinuousEval.continuous_eval.comp
              ((continuous_subtype_val.comp (continuous_fst.comp p.1.2.continuous)).prod_mk
                continuous_const))
          · exact (ContinuousEval.continuous_eval.comp
              ((continuous_subtype_val.comp (continuous_snd.comp p.1.2.continuous)).prod_mk
                continuous_const))⟩),
       ⟨by
          funext i
          fin_cases i
          · exact (p.1.1.1 s).2.1
          · exact congrArg (fun q => q.1.1 s) p.2.1
          · exact congrArg (fun q => q.2.1 s) p.2.1,
        by
          funext i
          fin_cases i
          · exact (p.1.1.1 s).2.2
          · exact congrArg (fun q => q.1.1 s) p.2.2
          · exact congrArg (fun q => q.2.1 s) p.2.2⟩⟩,
      by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.prod_mk ?_ ?_
        · exact continuous_fst.comp (continuous_subtype_val.comp p.1.1.1.continuous)
        · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
          change Continuous fun st : unitInterval × unitInterval =>
            psiTripleAssemble ((p.1.1.1 st.1).1.2 st.2) ((p.1.2 st.2).1.1 st.1) ((p.1.2 st.2).2.1 st.1)
          refine continuous_pi ?_
          intro i
          fin_cases i
          · exact ContinuousEval.continuous_eval.comp
              ((continuous_snd.comp (continuous_subtype_val.comp (p.1.1.1.continuous.comp continuous_fst))).prod_mk
                continuous_snd)
          · exact ContinuousEval.continuous_eval.comp
              ((continuous_subtype_val.comp (continuous_fst.comp (p.1.2.continuous.comp continuous_snd))).prod_mk
                continuous_fst)
          · exact ContinuousEval.continuous_eval.comp
              ((continuous_subtype_val.comp (continuous_snd.comp (p.1.2.continuous.comp continuous_snd))).prod_mk
                continuous_fst)⟩,
      by
        apply Subtype.ext
        apply Prod.ext
        · exact congrArg (fun e : psiE2Prime S σ ι ψ => e.1.1) p.1.1.2.1
        · ext t i
          fin_cases i
          · exact congrArg (fun e : psiE2Prime S σ ι ψ => e.1.2 t) p.1.1.2.1
          · exact (p.1.2 t).1.2.1
          · exact (p.1.2 t).2.2.1,
      by
        apply Subtype.ext
        apply Prod.ext
        · exact congrArg (fun e : psiE2Prime S σ ι ψ => e.1.1) p.1.1.2.2
        · ext t i
          fin_cases i
          · exact congrArg (fun e : psiE2Prime S σ ι ψ => e.1.2 t) p.1.1.2.2
          · exact (p.1.2 t).1.2.2
          · exact (p.1.2 t).2.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prod_mk ?_ ?_
    · exact continuous_fst.comp (continuous_subtype_val.comp
        (ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prod_mk
            continuous_snd)))
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      change Continuous fun pt : (HomotopyFiber (psiLoopG S σ ι ψ) (psiLoopGBase S σ ι ψ) × unitInterval) × unitInterval =>
        psiTripleAssemble ((pt.1.1.1.1.1 pt.1.2).1.2 pt.2) ((pt.1.1.1.2 pt.2).1.1 pt.1.2) ((pt.1.1.1.2 pt.2).2.1 pt.1.2)
      refine continuous_pi ?_
      intro i
      fin_cases i
      · exact ContinuousEval.continuous_eval.comp
          ((continuous_snd.comp (continuous_subtype_val.comp
              (ContinuousEval.continuous_eval.comp
                ((continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))).prod_mk
                  (continuous_snd.comp continuous_fst))))).prod_mk
            continuous_snd)
      · exact ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp
              (continuous_fst.comp
                (ContinuousEval.continuous_eval.comp
                  ((continuous_snd.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prod_mk
                    continuous_snd)))).prod_mk
            (continuous_snd.comp continuous_fst))
      · exact ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp
              (continuous_snd.comp
                (ContinuousEval.continuous_eval.comp
                  ((continuous_snd.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prod_mk
                    continuous_snd)))).prod_mk
            (continuous_snd.comp continuous_fst))

/-- Child 2 (`M10M_BROWDER_KER_SPLIT_TRIV`): homeomorphism `hofib(psiLoopG) ≃ ΩE_3` and
nullhomotopy trivialization `α : |Sing(ΩE'_2)| × Y_{4,5} → hofib(psiLoopG ∘ counit)` with
all compatibility conditions for `u_2`, `x_4`, and the fiber inclusions. -/
def PsiLoopCounitTriv : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι),
      ∃ (x₀ : GeomReal (singSimpSet (psiLoopE2Prime S σ ι ψ)))
        (α : C(GeomReal (singSimpSet (psiLoopE2Prime S σ ι ψ)) × psiLoopY45 S σ ι ψ,
               HomotopyFiber
                 ((psiLoopG S σ ι ψ).comp (geomRealCounit (psiLoopE2Prime S σ ι ψ)))
                 (psiLoopGBase S σ ι ψ))),
        let Φ :=
          (psiLoopHofibToLoop S σ ι ψ).comp
            ((counitLiftFiberMap (psiLoopG S σ ι ψ) (psiLoopGBase S σ ι ψ)).comp α)
        (∀ q : ℕ, Function.Bijective (cohomologyMap (psiLoopHofibToLoop S σ ι ψ) q)) ∧
        (∀ q : ℕ, Function.Bijective (cohomologyMap α q)) ∧
        (cohomologyMap (Φ.comp (prodInl (psiLoopY45Base S σ ι ψ))) 2 (psiLoopU2 S σ ι ψ) =
          cohomologyMap (geomRealCounit (psiLoopE2Prime S σ ι ψ)) 2 (psiLoopU2Prime S σ ι ψ)) ∧
        (cohomologyMap (Φ.comp (prodInr x₀)) 2 (psiLoopU2 S σ ι ψ) = 0) ∧
        (∀ ext : PsiLoopFiberExtData S σ ι ψ,
          cohomologyMap (Φ.comp (prodInr x₀)) 4 ext.x₄ = psiLoopY45Class4 S σ ι ψ) ∧
        (∀ (q : ℕ) (z : SingCohomology (psiLoopSpace S σ ι ψ) q),
          cohomologyMap (psiOmegaFiberIncl S σ ι ψ) q z = 0 →
          cohomologyMap (Φ.comp (prodInr x₀)) q z = 0) ∧
        (∀ (q : ℕ) (z : SingCohomology (psiLoopSpace S σ ι ψ) q)
            (c : SingCohomology (psiLoopE2Prime S σ ι ψ) q),
          cohomologyMap (psiOmegaFiberIncl S σ ι ψ) q z = 0 →
          cohomologyMap (geomRealCounit (psiLoopE2Prime S σ ι ψ)) q c =
            cohomologyMap (Φ.comp (prodInl (psiLoopY45Base S σ ι ψ))) q z →
          cohomologyMap (psiLoopE2PrimeIncl S σ ι ψ) q c = 0)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitSub
