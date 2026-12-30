import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.SuspMap.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Basic

/-!
# Parent Reduction for `M10M_SQFAM_COSET_BASE_K3_PSI_THM441_CPLIFT`

Reduces `PsiLoopCPLift` (existence of a continuous lift `g : |Sing(ℂP^∞)| → Ω E_3` pulling back
`u_2` to `counit^* y`) to two independent sub-obligations:
1. `PsiCPLiftSuspMap`: construct `f_3 : Σ|Sing(ℂP^∞)| → K(ℤ₂, 3)` mapping both poles to
   `emBasepoint 3` with `f_3^*(ι_3) = σ(counit^* y)`.
2. `PsiSuspEMNullHtpy`: any map `h : Σ|S| → K(ℤ₂, q)` (`q ≥ 2`) fixing both poles at `b_0` with
   `h^*(ι_q) = 0` is homotopic rel poles to `const b_0`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.SuspMap.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Basic

noncomputable section

/-- Universal lift `g : |Sing(ℂP^∞)| → Ω E_3` realizing `counit^* y`. -/
theorem psiLoopCPLift : PsiLoopCPLift := by
  intro S σ hS hσ ι ψ CP hCP
  let X : Type := GeomReal (singSimpSet CP.space)
  let k₃ := (ψ.univ 3 (by decide)).kMap
  let b₀ := k₃ (emBasepoint 3)
  obtain ⟨f₃, hf₃_poles, hf₃_cohom⟩ := psiCPLiftSuspMap S σ hS hσ ι CP.space CP.y
  -- For each `i : Fin 3`, the coordinate map `proj_i ∘ k₃ ∘ f₃` is cohomologically trivial on `ι`.
  have hnull_i :
      ∀ i : Fin 3,
        ∃ H : ContinuousMap.Homotopy
            (ContinuousMap.const (Suspension X) (b₀ i))
            ((emPsiProdProj 3 i).comp (k₃.comp f₃)),
          ∀ s x,
            H (s, Quot.mk SuspRel (x, 0)) = b₀ i ∧
            H (s, Quot.mk SuspRel (x, 1)) = b₀ i := by
    intro i
    have hpos := psiDeg_pos i
    apply psiSuspEMNullHtpy ι (singSimpSet CP.space) (3 + psiDeg i) (by omega)
      (b₀ i) ((emPsiProdProj 3 i).comp (k₃.comp f₃))
    · intro x
      have h0 := (hf₃_poles x).1
      have h1 := (hf₃_poles x).2
      constructor
      · change (k₃ (f₃ (Quot.mk SuspRel (x, 0)))) i = (k₃ (emBasepoint 3)) i
        rw [h0]
      · change (k₃ (f₃ (Quot.mk SuspRel (x, 1)))) i = (k₃ (emBasepoint 3)) i
        rw [h1]
    · have hassoc :
          (emPsiProdProj 3 i).comp (k₃.comp f₃) =
            ((emPsiProdProj 3 i).comp k₃).comp f₃ := by
        ext z; rfl
      rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply,
        (ψ.univ 3 (by decide)).hkMap i,
        ← hS.natural (psiDeg i) f₃ 3 (ι.ι 3),
        hf₃_cohom]
      have hcomm := hσ.props.susp_sq (psiDeg i) 2 (by decide)
        (cohomologyMap (geomRealCounit CP.space) 2 CP.y)
      have hsq_counit :
          S.sq (psiDeg i) 2 (cohomologyMap (geomRealCounit CP.space) 2 CP.y) = 0 := by
        rw [hS.natural (psiDeg i) (geomRealCounit CP.space) 2 CP.y]
        have hsq_y : S.sq (psiDeg i) 2 CP.y = 0 := by
          fin_cases i
          · change S.sq 1 2 CP.y = 0
            letI := hCP.odd_subsingleton 1
            exact Subsingleton.elim _ _
          · change S.sq 3 2 CP.y = 0
            exact hS.sq_instability 3 CP.y (by decide)
          · change S.sq 4 2 CP.y = 0
            exact hS.sq_instability 4 CP.y (by decide)
        rw [hsq_y, map_zero]
      rw [hsq_counit, map_zero, map_zero] at hcomm
      exact hcomm.symm
  -- Assemble the product nullhomotopy into a continuous lift `gTilde : Σ X → E_3`.
  let H_i := fun i => Classical.choose (hnull_i i)
  have hH_poles :
      ∀ i s x,
        (H_i i) (s, Quot.mk SuspRel (x, 0)) = b₀ i ∧
        (H_i i) (s, Quot.mk SuspRel (x, 1)) = b₀ i :=
    fun i => Classical.choose_spec (hnull_i i)
  let Hprod : C(Suspension X × unitInterval, ∀ i : Fin 3, emSpace (3 + psiDeg i)) :=
    { toFun := fun p i => (H_i i) (p.2, p.1)
      continuous_toFun := continuous_pi fun i =>
        (H_i i).continuous.comp (continuous_snd.prod_mk continuous_fst) }
  let gTilde : C(Suspension X, psiE3 S σ ι ψ) :=
    { toFun := fun z =>
        ⟨(f₃ z, Hprod.curry z),
          funext fun i => (H_i i).map_zero_left z,
          funext fun i => (H_i i).map_one_left z⟩
      continuous_toFun :=
        Continuous.subtype_mk
          (f₃.continuous.prod_mk Hprod.curry.continuous) _ }
  have hgTilde_zero : ∀ x : X, gTilde (Quot.mk SuspRel (x, 0)) = psiE3Base S σ ι ψ := by
    intro x
    apply Subtype.ext
    apply Prod.ext
    · exact (hf₃_poles x).1
    · ext s i
      exact (hH_poles i s x).1
  have hgTilde_one : ∀ x : X, gTilde (Quot.mk SuspRel (x, 1)) = psiE3Base S σ ι ψ := by
    intro x
    apply Subtype.ext
    apply Prod.ext
    · exact (hf₃_poles x).2
    · ext s i
      exact (hH_poles i s x).2
  -- Adjoint `gTilde : Σ X → E_3` to `g : X → Ω E_3`.
  let gProd : C(X × unitInterval, psiE3 S σ ι ψ) :=
    { toFun := fun p => gTilde (Quot.mk SuspRel p)
      continuous_toFun := gTilde.continuous.comp continuous_quot_mk }
  let g : C(X, psiLoopSpace S σ ι ψ) :=
    { toFun := fun x => ⟨gProd.curry x, hgTilde_zero x, hgTilde_one x⟩
      continuous_toFun :=
        Continuous.subtype_mk gProd.curry.continuous _ }
  refine ⟨g, ?_⟩
  apply (σ.susp 2 (by decide)).injective
  rw [hσ.natural g 2 (by decide) (psiLoopU2 S σ ι ψ)]
  dsimp only [psiLoopU2]
  rw [(σ.susp 2 (by decide)).apply_symm_apply]
  rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
  have heval_eq :
      ((homotopyFiberProj k₃ b₀).comp (evalLoop (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ))).comp
        (suspMap g) = f₃ := by
    ext z
    refine Quot.inductionOn z fun ⟨x, t⟩ => ?_
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply]
    change (evalLoop (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)
        (suspMap g (Quot.mk SuspRel (x, t)))).1.1 = f₃ (Quot.mk SuspRel (x, t))
    have h1 : suspMap g (Quot.mk SuspRel (x, t)) = Quot.mk SuspRel (g x, t) := rfl
    rw [h1]
    have h2 : evalLoop (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ) (Quot.mk SuspRel (g x, t)) =
        (g x).1 t := rfl
    rw [h2]
    change (gProd.curry x t).1.1 = f₃ (Quot.mk SuspRel (x, t))
    rw [ContinuousMap.curry_apply]
    rfl
  rw [heval_eq]
  exact hf₃_cohom

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.Basic
