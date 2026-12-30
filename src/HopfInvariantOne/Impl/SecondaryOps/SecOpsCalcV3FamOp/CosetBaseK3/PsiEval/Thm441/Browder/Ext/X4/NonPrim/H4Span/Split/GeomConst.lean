import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Basic

/-!
# Geometric Realization of Constant Maps and Nullhomotopy of the Residual Classifying Map

1. Proves `geomRealMap_singSimpMap_const`: `|Sing(const b)| = const (geomRealZeroSimplex b)`.
2. Defines `psiLoopProj : ΩE_3 → ΩE'_2`, `psiF45Map : ΩE'_2 → ΩK_6 × ΩK_7`, and proves
   `psiLoopProj_pullback_u2Prime`.
3. Uses `psiSuspEMNullHtpy` and `sq_instability` (`2 < 3, 4`) to construct a continuous nullhomotopy
   `H : const psiF45Base ≃ psiF45Map ∘ geomRealCounit (ΩE'_2)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.GeomConst

open CategoryTheory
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
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Basic

noncomputable section

/-- Every point of the standard `0`-simplex `Δ⁰` equals `stdSimplexZeroPt`. -/
lemma stdSimplex_zero_eq (t : StdSimplex 0) : t = stdSimplexZeroPt := by
  ext i
  fin_cases i
  have hsum : ∑ j : Fin 1, t.1 j = 1 := t.2
  simpa [stdSimplexZeroPt] using hsum

/-- Canonical `0`-simplex point in `|Sing(X)|` associated to `x₀ : X`. -/
def geomRealZeroSimplex {X : Type} [TopologicalSpace X] (x₀ : X) :
    GeomReal (singSimpSet X) :=
  Quot.mk (GeomRealRel (singSimpSet X))
    ⟨⟨0, ContinuousMap.const (StdSimplex 0) x₀⟩, stdSimplexZeroPt⟩

lemma geomRealCounit_zeroSimplex {X : Type} [TopologicalSpace X] (x₀ : X) :
    geomRealCounit X (geomRealZeroSimplex x₀) = x₀ := rfl

/-- Geometric realization of `Sing(const b)` is the constant map at `geomRealZeroSimplex b`. -/
lemma geomRealMap_singSimpMap_const {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (b : B) :
    geomRealMap (singSimpMap (ContinuousMap.const A b)) =
      ContinuousMap.const (GeomReal (singSimpSet A)) (geomRealZeroSimplex b) := by
  ext z
  refine Quot.inductionOn z fun ⟨⟨n, σ⟩, t⟩ => ?_
  change Quot.mk (GeomRealRel (singSimpSet B))
      ⟨⟨n, (ContinuousMap.const A b).comp σ⟩, t⟩ = geomRealZeroSimplex b
  let α : SimplexCategory.mk n ⟶ SimplexCategory.mk 0 :=
    SimplexCategory.Hom.mk (OrderHom.const (Fin (n + 1)) (0 : Fin 1))
  have hmap : (ContinuousMap.const A b).comp σ =
      (singSimpSet B).map α (ContinuousMap.const (StdSimplex 0) b) := by
    ext u; rfl
  rw [hmap]
  have hglue := Quot.sound
    (GeomRealRel.glue (S := singSimpSet B) α (ContinuousMap.const (StdSimplex 0) b) t)
  rw [hglue]
  unfold geomRealZeroSimplex
  rw [stdSimplex_zero_eq (SimplexCategory.toTop.map α t)]

/-- Projection `E_3 → E'_2` forgetting coordinates `1, 2` of the path in `K_4 × K_6 × K_7`. -/
def psiE3ToE2Prime (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    C(psiE3 S σ ι ψ, psiE2Prime S σ ι ψ) where
  toFun p :=
    ⟨(p.1.1, (emPsiProdProj 3 0).comp p.1.2),
      congrArg (fun f => f 0) p.2.1,
      congrArg (fun f => f 0) p.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk
      ((continuous_fst.comp continuous_subtype_val).prod_mk ?_) _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (continuous_apply (0 : Fin 3)).comp
      (ContinuousEval.continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prod_mk continuous_snd))

lemma psiE3ToE2Prime_base (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    psiE3ToE2Prime S σ ι ψ (psiE3Base S σ ι ψ) = psiE2PrimeBase S σ ι ψ := by
  apply Subtype.ext; apply Prod.ext rfl; ext s; rfl

/-- Looped projection `Ωπ : ΩE_3 → ΩE'_2`. -/
def psiLoopProj (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    C(psiLoopSpace S σ ι ψ, psiLoopE2Prime S σ ι ψ) where
  toFun γ :=
    ⟨(psiE3ToE2Prime S σ ι ψ).comp γ.1,
      by simp [γ.2.1, psiE3ToE2Prime_base],
      by simp [γ.2.2, psiE3ToE2Prime_base]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact (psiE3ToE2Prime S σ ι ψ).continuous.comp
      (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd))

lemma psiLoopProj_pullback_u2Prime (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    cohomologyMap (psiLoopProj S σ ι ψ) 2 (psiLoopU2Prime S σ ι ψ) =
      psiLoopU2 S σ ι ψ := by
  apply (σ.susp 2 (by decide)).injective
  rw [hσ.natural (psiLoopProj S σ ι ψ) 2 (by decide) (psiLoopU2Prime S σ ι ψ)]
  dsimp only [psiLoopU2Prime, psiLoopU2]
  rw [(σ.susp 2 (by decide)).apply_symm_apply, (σ.susp 2 (by decide)).apply_symm_apply]
  rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
  have hmap :
      ((homotopyFiberProj (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3))).comp
        (evalLoop (psiE2Prime S σ ι ψ) (psiE2PrimeBase S σ ι ψ))).comp
        (suspMap (psiLoopProj S σ ι ψ)) =
      (homotopyFiberProj (ψ.univ 3 (by decide)).kMap
        ((ψ.univ 3 (by decide)).kMap (emBasepoint 3))).comp
        (evalLoop (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)) := by
    ext z
    induction z using Quot.ind with
    | _ p =>
      rcases p with ⟨γ, t⟩
      simp only [ContinuousMap.comp_apply, evalLoop, suspMap, ContinuousMap.coe_mk,
        homotopyFiberProj, psiLoopProj, psiE3ToE2Prime]
  rw [hmap]

/-- Residual looped classifying map `F : ΩE'_2 → ΩK_6 × ΩK_7`. -/
def psiF45Map (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    C(psiLoopE2Prime S σ ι ψ,
      Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 6) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1) ×
      Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 7) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 2)) where
  toFun ω :=
    (⟨((emPsiProdProj 3 1).comp ((ψ.univ 3 (by decide)).kMap.comp (homotopyFiberProj _ _))).comp ω.1,
        by change (ψ.univ 3 (by decide)).kMap (ω.1 0).1.1 1 = _
           rw [ω.2.1]; rfl,
        by change (ψ.univ 3 (by decide)).kMap (ω.1 1).1.1 1 = _
           rw [ω.2.2]; rfl⟩,
     ⟨((emPsiProdProj 3 2).comp ((ψ.univ 3 (by decide)).kMap.comp (homotopyFiberProj _ _))).comp ω.1,
        by change (ψ.univ 3 (by decide)).kMap (ω.1 0).1.1 2 = _
           rw [ω.2.1]; rfl,
        by change (ψ.univ 3 (by decide)).kMap (ω.1 1).1.1 2 = _
           rw [ω.2.2]; rfl⟩)
  continuous_toFun := by
    let g1 := (emPsiProdProj 3 1).comp ((ψ.univ 3 (by decide)).kMap.comp
      (homotopyFiberProj (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3))))
    let g2 := (emPsiProdProj 3 2).comp ((ψ.univ 3 (by decide)).kMap.comp
      (homotopyFiberProj (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3))))
    refine (Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _).prod_mk
      (Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _)
    · exact g1.continuous.comp (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd))
    · exact g2.continuous.comp (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd))

/-- Basepoint of `ΩK_6 × ΩK_7`. -/
def psiF45Base (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 6) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1) ×
    Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 7) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 2) :=
  (loopBasepoint ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1),
   loopBasepoint ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 2))

/-- Nullhomotopy of `psiF45Map ∘ geomRealCounit (ΩE'_2)` via `psiSuspEMNullHtpy` and `Sq^{3,4}(u'_2) = 0`. -/
lemma psiF45_comp_counit_nullhomotopic (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    Nonempty (ContinuousMap.Homotopy
      (ContinuousMap.const (GeomReal (singSimpSet (psiLoopE2Prime S σ ι ψ))) (psiF45Base S σ ι ψ))
      ((psiF45Map S σ ι ψ).comp (geomRealCounit (psiLoopE2Prime S σ ι ψ)))) := by
  let q := geomRealCounit (psiLoopE2Prime S σ ι ψ)
  let X := GeomReal (singSimpSet (psiLoopE2Prime S σ ι ψ))
  let k₃ := (ψ.univ 3 (by decide)).kMap
  let b₀ := k₃ (emBasepoint 3)
  let f₃ : C(Suspension X, emSpace 3) :=
    ((homotopyFiberProj (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3))).comp
      (evalLoop (psiE2Prime S σ ι ψ) (psiE2PrimeBase S σ ι ψ))).comp (suspMap q)
  have hf₃_cohom : cohomologyMap f₃ 3 (ι.ι 3) =
      σ.susp 2 (by decide) (cohomologyMap q 2 (psiLoopU2Prime S σ ι ψ)) := by
    rw [cohomologyMap_comp, LinearMap.comp_apply]
    have hu : cohomologyMap
        ((homotopyFiberProj (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3))).comp
          (evalLoop (psiE2Prime S σ ι ψ) (psiE2PrimeBase S σ ι ψ))) 3 (ι.ι 3) =
        σ.susp 2 (by decide) (psiLoopU2Prime S σ ι ψ) := by
      dsimp only [psiLoopU2Prime]
      rw [(σ.susp 2 (by decide)).apply_symm_apply]
    rw [hu, ← hσ.natural q 2 (by decide) (psiLoopU2Prime S σ ι ψ)]
  have hnull_coord : ∀ (i : Fin 3), i = 1 ∨ i = 2 →
      ∃ H : ContinuousMap.Homotopy
          (ContinuousMap.const (Suspension X) (b₀ i))
          ((emPsiProdProj 3 i).comp (k₃.comp f₃)),
        ∀ s x,
          H (s, Quot.mk SuspRel (x, 0)) = b₀ i ∧
          H (s, Quot.mk SuspRel (x, 1)) = b₀ i := by
    intro i hi
    have hpos := psiDeg_pos i
    apply psiSuspEMNullHtpy ι (singSimpSet (psiLoopE2Prime S σ ι ψ)) (3 + psiDeg i) (by omega)
      (b₀ i) ((emPsiProdProj 3 i).comp (k₃.comp f₃))
    · intro x
      have hse : ∀ t : unitInterval,
          evalLoop (psiE2Prime S σ ι ψ) (psiE2PrimeBase S σ ι ψ)
            (suspMap q (Quot.mk SuspRel (x, t))) = (q x).1 t := fun t => by
        have h1 : suspMap q (Quot.mk SuspRel (x, t)) = Quot.mk SuspRel (q x, t) := rfl
        rw [h1]; rfl
      constructor
      · dsimp only [emPsiProdProj, ContinuousMap.comp_apply, f₃, ContinuousMap.coe_mk]
        rw [hse 0, (q x).2.1]; rfl
      · dsimp only [emPsiProdProj, ContinuousMap.comp_apply, f₃, ContinuousMap.coe_mk]
        rw [hse 1, (q x).2.2]; rfl
    · have hassoc : (emPsiProdProj 3 i).comp (k₃.comp f₃) =
          ((emPsiProdProj 3 i).comp k₃).comp f₃ := by ext z; rfl
      rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply,
        (ψ.univ 3 (by decide)).hkMap i, ← hS.natural (psiDeg i) f₃ 3 (ι.ι 3), hf₃_cohom]
      have hcomm := hσ.props.susp_sq (psiDeg i) 2 (by decide)
        (cohomologyMap q 2 (psiLoopU2Prime S σ ι ψ))
      have hsq0 : S.sq (psiDeg i) 2 (cohomologyMap q 2 (psiLoopU2Prime S σ ι ψ)) = 0 := by
        rcases hi with rfl | rfl
        · exact hS.sq_instability 3 _ (by decide)
        · exact hS.sq_instability 4 _ (by decide)
      rw [hsq0, map_zero, map_zero] at hcomm
      exact hcomm.symm
  obtain ⟨H₁, hH₁⟩ := hnull_coord 1 (Or.inl rfl)
  obtain ⟨H₂, hH₂⟩ := hnull_coord 2 (Or.inr rfl)
  refine ⟨{
    toFun := fun p =>
      (⟨⟨fun t => H₁ (p.1, Quot.mk SuspRel (p.2, t)),
          H₁.continuous.comp (continuous_const.prod_mk
            (continuous_quot_mk.comp (continuous_const.prod_mk continuous_id)))⟩,
        (hH₁ p.1 p.2).1, (hH₁ p.1 p.2).2⟩,
       ⟨⟨fun t => H₂ (p.1, Quot.mk SuspRel (p.2, t)),
          H₂.continuous.comp (continuous_const.prod_mk
            (continuous_quot_mk.comp (continuous_const.prod_mk continuous_id)))⟩,
        (hH₂ p.1 p.2).1, (hH₂ p.1 p.2).2⟩)
    continuous_toFun := by
      refine (Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _).prod_mk
        (Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _)
      · exact H₁.continuous.comp ((continuous_fst.comp continuous_fst).prod_mk
          (continuous_quot_mk.comp ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)))
      · exact H₂.continuous.comp ((continuous_fst.comp continuous_fst).prod_mk
          (continuous_quot_mk.comp ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)))
    map_zero_left := fun x => by
      apply Prod.ext <;> (apply Subtype.ext; ext t)
      · exact H₁.map_zero_left (Quot.mk SuspRel (x, t))
      · exact H₂.map_zero_left (Quot.mk SuspRel (x, t))
    map_one_left := fun x => by
      dsimp only
      apply Prod.ext <;> (apply Subtype.ext; ext t)
      · exact (H₁.map_one_left (Quot.mk SuspRel (x, t))).trans (by
          change k₃ ((evalLoop (psiE2Prime S σ ι ψ) (psiE2PrimeBase S σ ι ψ)
            (suspMap q (Quot.mk SuspRel (x, t)))).1.1) 1 = k₃ (((q x).1 t).1.1) 1
          have h1 : suspMap q (Quot.mk SuspRel (x, t)) = Quot.mk SuspRel (q x, t) := rfl
          rw [h1]; rfl)
      · exact (H₂.map_one_left (Quot.mk SuspRel (x, t))).trans (by
          change k₃ ((evalLoop (psiE2Prime S σ ι ψ) (psiE2PrimeBase S σ ι ψ)
            (suspMap q (Quot.mk SuspRel (x, t)))).1.1) 2 = k₃ (((q x).1 t).1.1) 2
          have h1 : suspMap q (Quot.mk SuspRel (x, t)) = Quot.mk SuspRel (q x, t) := rfl
          rw [h1]; rfl) }⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.GeomConst
