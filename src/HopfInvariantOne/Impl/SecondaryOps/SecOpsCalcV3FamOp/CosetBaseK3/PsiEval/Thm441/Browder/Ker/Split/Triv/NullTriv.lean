import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitSub
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel.HomotopyFive
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.PathTriv

/-!
# Nullhomotopy of `psiLoopG ∘ geomRealCounit` and Loop-Product Pairing

Proves that both coordinates of `psiLoopG ∘ geomRealCounit` are nullhomotopic via
`psiSuspEMNullHtpy` and Steenrod instability (`Sq^3 u'_2 = 0`, `Sq^4 u'_2 = 0`), and
provides the canonical homeomorphism `Y_4 × Y_5 ≃ Ω(ΩK(ℤ₂,6) × ΩK(ℤ₂,7))`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.NullTriv

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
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
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitSub
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.SimplexRel
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.PathTriv

/-- Nullhomotopy of the `i`-th coordinate (`i = 1` or `2`) of `psiLoopG ∘ geomRealCounit`. -/
lemma psiLoopG_coord_nullhomotopic (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) (i : Fin 3) (hi : 2 < psiDeg i) :
    Nonempty (ContinuousMap.Homotopy
      (ContinuousMap.const (GeomReal (singSimpSet (psiLoopE2Prime S σ ι ψ)))
        (loopBasepoint ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) i)))
      ((loopMap (((emPsiProdProj 3 i).comp (ψ.univ 3 (by decide)).kMap).comp
          (homotopyFiberProj (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3))))
          (psiE2PrimeBase S σ ι ψ)).comp
        (geomRealCounit (psiLoopE2Prime S σ ι ψ)))) := by
  let X := GeomReal (singSimpSet (psiLoopE2Prime S σ ι ψ))
  let b_i := (ψ.univ 3 (by decide)).kMap (emBasepoint 3) i
  let f : C(X, Specs.SecOpsCosetModelSplit.LoopSpace (emSpace (3 + psiDeg i)) b_i) :=
    (loopMap (((emPsiProdProj 3 i).comp (ψ.univ 3 (by decide)).kMap).comp
      (homotopyFiberProj (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3))))
      (psiE2PrimeBase S σ ι ψ)).comp (geomRealCounit (psiLoopE2Prime S σ ι ψ))
  let h : C(Suspension X, emSpace (3 + psiDeg i)) :=
    (evalLoop (emSpace (3 + psiDeg i)) b_i).comp (suspMap f)
  have hpoles : ∀ x : X, h (Quot.mk SuspRel (x, 0)) = b_i ∧ h (Quot.mk SuspRel (x, 1)) = b_i := by
    intro x
    simp only [h, ContinuousMap.comp_apply, suspMap, evalLoop, ContinuousMap.coe_mk]
    exact ⟨(f x).2.1, (f x).2.2⟩
  have hfactor : h = ((emPsiProdProj 3 i).comp (ψ.univ 3 (by decide)).kMap).comp
      (((homotopyFiberProj (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3))).comp
        (evalLoop (psiE2Prime S σ ι ψ) (psiE2PrimeBase S σ ι ψ))).comp
        (suspMap (geomRealCounit (psiLoopE2Prime S σ ι ψ)))) := by
    ext z
    refine Quot.inductionOn z fun ⟨x, t⟩ => ?_
    simp only [h, f, ContinuousMap.comp_apply, suspMap, evalLoop, loopMap, ContinuousMap.coe_mk]
    rfl
  have hcohom : cohomologyMap h (3 + psiDeg i) (ι.ι (3 + psiDeg i)) = 0 := by
    rw [hfactor, cohomologyMap_comp]
    change cohomologyMap _ (3 + psiDeg i)
      (cohomologyMap ((emPsiProdProj 3 i).comp (ψ.univ 3 (by decide)).kMap)
        (3 + psiDeg i) (ι.ι (3 + psiDeg i))) = 0
    rw [(ψ.univ 3 (by decide)).hkMap i, ← hS.natural]
    rw [cohomologyMap_comp]
    change S.sq (psiDeg i) 3
      (cohomologyMap (suspMap (geomRealCounit (psiLoopE2Prime S σ ι ψ))) 3
        (cohomologyMap
          ((homotopyFiberProj _ _).comp (evalLoop (psiE2Prime S σ ι ψ) (psiE2PrimeBase S σ ι ψ)))
          3 (ι.ι 3))) = 0
    have hu2 :
        cohomologyMap
          ((homotopyFiberProj _ _).comp (evalLoop (psiE2Prime S σ ι ψ) (psiE2PrimeBase S σ ι ψ)))
          3 (ι.ι 3) =
        σ.susp 2 (by decide) (psiLoopU2Prime S σ ι ψ) := by
      unfold psiLoopU2Prime
      rw [LinearEquiv.apply_symm_apply]
    rw [hu2, ← hσ.natural (geomRealCounit (psiLoopE2Prime S σ ι ψ)) 2 (by decide)]
    rw [← hσ.props.susp_sq (psiDeg i) 2 (by decide)]
    rw [hS.sq_instability (psiDeg i) _ hi, map_zero, map_zero]
  obtain ⟨H, hHpoles⟩ := psiSuspEMNullHtpy ι (singSimpSet (psiLoopE2Prime S σ ι ψ))
    (3 + psiDeg i) (by omega) b_i h hpoles hcohom
  refine ⟨{
    toFun := fun p =>
      ⟨⟨fun t => H (p.1, Quot.mk SuspRel (p.2, t)),
        H.continuous.comp (continuous_const.prod_mk
          (continuous_quot_mk.comp (continuous_const.prod_mk continuous_id)))⟩,
        (hHpoles p.1 p.2).1, (hHpoles p.1 p.2).2⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact H.continuous.comp ((continuous_fst.comp continuous_fst).prod_mk
        (continuous_quot_mk.comp ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)))
    map_zero_left := fun x => by
      apply Subtype.ext; ext t
      exact H.map_zero_left (Quot.mk SuspRel (x, t))
    map_one_left := fun x => by
      apply Subtype.ext; ext t
      have h1 := H.map_one_left (Quot.mk SuspRel (x, t))
      simp only [h, f, ContinuousMap.comp_apply, suspMap, evalLoop, ContinuousMap.coe_mk] at h1
      exact h1 }⟩

/-- Combined nullhomotopy of `psiLoopG ∘ geomRealCounit`. -/
lemma psiLoopG_counit_nullhomotopic (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    Nonempty (ContinuousMap.Homotopy
      (ContinuousMap.const (GeomReal (singSimpSet (psiLoopE2Prime S σ ι ψ)))
        (psiLoopGBase S σ ι ψ))
      ((psiLoopG S σ ι ψ).comp (geomRealCounit (psiLoopE2Prime S σ ι ψ)))) := by
  obtain ⟨G₁⟩ := psiLoopG_coord_nullhomotopic S σ hS hσ ι ψ 1 (by decide)
  obtain ⟨G₂⟩ := psiLoopG_coord_nullhomotopic S σ hS hσ ι ψ 2 (by decide)
  refine ⟨{
    toFun := fun p => (G₁ p, G₂ p)
    continuous_toFun := G₁.continuous.prod_mk G₂.continuous
    map_zero_left := fun x => Prod.ext (G₁.map_zero_left x) (G₂.map_zero_left x)
    map_one_left := fun x => Prod.ext (G₁.map_one_left x) (G₂.map_one_left x) }⟩

/-- Canonical pairing homeomorphism `ΩA × ΩB → Ω(A × B)`. -/
noncomputable def pairLoopMap {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (a₀ : A) (b₀ : B) :
    C(Specs.SecOpsCosetModelSplit.LoopSpace A a₀ × Specs.SecOpsCosetModelSplit.LoopSpace B b₀,
      Specs.SecOpsCosetModelSplit.LoopSpace (A × B) (a₀, b₀)) where
  toFun p :=
    ⟨⟨fun t => (p.1.1 t, p.2.1 t), p.1.1.continuous.prod_mk p.2.1.continuous⟩,
      Prod.ext p.1.2.1 p.2.2.1, Prod.ext p.1.2.2 p.2.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine Continuous.prod_mk ?_ ?_
    · exact ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prod_mk continuous_snd)
    · exact ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk continuous_snd)

noncomputable def unpairLoopMap {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (a₀ : A) (b₀ : B) :
    C(Specs.SecOpsCosetModelSplit.LoopSpace (A × B) (a₀, b₀),
      Specs.SecOpsCosetModelSplit.LoopSpace A a₀ × Specs.SecOpsCosetModelSplit.LoopSpace B b₀) where
  toFun γ :=
    (⟨ContinuousMap.fst.comp γ.1, congrArg Prod.fst γ.2.1, congrArg Prod.fst γ.2.2⟩,
     ⟨ContinuousMap.snd.comp γ.1, congrArg Prod.snd γ.2.1, congrArg Prod.snd γ.2.2⟩)
  continuous_toFun := by
    refine Continuous.prod_mk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact continuous_fst.comp (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd))
    · refine Continuous.subtype_mk ?_ _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact continuous_snd.comp (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd))

lemma pairLoopMap_prod_bijective {X A B : Type} [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace B] (a₀ : A) (b₀ : B) (q : ℕ) :
    Function.Bijective (cohomologyMap
      (ContinuousMap.prodMap (ContinuousMap.id X) (pairLoopMap a₀ b₀)) q) := by
  refine cohomologyMap_bijective_of_homotopyEquiv
    (ContinuousMap.prodMap (ContinuousMap.id X) (pairLoopMap a₀ b₀))
    (ContinuousMap.prodMap (ContinuousMap.id X) (unpairLoopMap a₀ b₀)) ?_ ?_ q
  · have h : (ContinuousMap.prodMap (ContinuousMap.id X) (pairLoopMap a₀ b₀)).comp
        (ContinuousMap.prodMap (ContinuousMap.id X) (unpairLoopMap a₀ b₀)) = ContinuousMap.id _ := by
      apply ContinuousMap.ext; intro p; apply Prod.ext; · rfl
      · apply Subtype.ext; ext t <;> rfl
    rw [h]; exact ContinuousMap.Homotopy.refl _
  · have h : (ContinuousMap.prodMap (ContinuousMap.id X) (unpairLoopMap a₀ b₀)).comp
        (ContinuousMap.prodMap (ContinuousMap.id X) (pairLoopMap a₀ b₀)) = ContinuousMap.id _ := by
      apply ContinuousMap.ext; intro p; apply Prod.ext; · rfl
      · apply Prod.ext <;> (apply Subtype.ext; ext t; rfl)
    rw [h]; exact ContinuousMap.Homotopy.refl _

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.NullTriv
