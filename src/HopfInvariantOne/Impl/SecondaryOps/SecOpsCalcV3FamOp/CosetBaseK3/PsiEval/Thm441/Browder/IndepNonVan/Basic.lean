import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderIndepSplit
import HopfInvariantOne.Impl.Cohomology.CupStruct.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.ProjectiveSpaces.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund

/-!
# Nonvanishing of `u₂²` on `Ω E_3` and `e₄` on `Ω F_3`

Proves `PsiLoopU2SqAndFiberNeZero` (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_INDEP_NONVAN`):
1. `u₂² ≠ 0` in `H⁴(Ω E_3; ℤ₂)`, by pulling back along the lift `g : |Sing(ℂP^∞)| → Ω E_3`
   from `psiLoopCPLift` and using `y² ≠ 0` in `H⁴(ℂP^∞; ℤ₂)`.
2. `e₄ = psiOmegaFiberClass S σ ι ψ 1 ≠ 0` in `H⁴(Ω F_3; ℤ₂)`, by pulling back along the
   double-adjoint map `Φ : K(ℤ₂, 4) → Ω(K(ℤ₂, 5)) → Ω F_3` built from `etaEMBase 4` and
   `etaEMLoop 5 (b₀ 1)` in coordinate `1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepNonVan.Basic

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
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderIndepSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SteenrodSquares.Adem (suspCohomMap)
open HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq (suspCohomMap_bijective)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.FundClass
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund

noncomputable section

private lemma emFund_ne_zero (ι : EMFundClasses) (n : ℕ) (hn : 1 ≤ n) : ι.ι n ≠ 0 := by
  intro h0
  have h1 := ι.hι n
  rw [h0, map_zero] at h1
  exact (emFundSimpClass_spec n hn).1 h1.symm

private lemma psiLoopU2_sq_ne_zero (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    cupProduct 2 2 (psiLoopU2 S σ ι ψ) (psiLoopU2 S σ ι ψ) ≠ 0 := by
  obtain ⟨CP, hCP⟩ := (HopfInvariantOne.Impl.ProjectiveSpaces.Main.projectiveSpacesStatement S hS).1
  obtain ⟨g, hg⟩ := psiLoopCPLift S σ hS hσ ι ψ CP hCP
  intro h0
  have hcounit0 :
      cohomologyMap (geomRealCounit CP.space) 4 (cupProduct 2 2 CP.y CP.y) = 0 := by
    rw [HopfInvariantOne.Impl.Cohomology.CupStruct.bundle.natural (geomRealCounit CP.space) 2 2 CP.y CP.y,
      ← hg,
      ← HopfInvariantOne.Impl.Cohomology.CupStruct.bundle.natural g 2 2 (psiLoopU2 S σ ι ψ) (psiLoopU2 S σ ι ψ),
      h0, map_zero]
  have hy2 : cupProduct 2 2 CP.y CP.y = 0 :=
    (counit_cohomology_bijective CP.space 4).1 (by rw [hcounit0, map_zero])
  have hpow1 : cupPowEven CP.y 1 = CP.y := by
    simp only [cupPowEven]
    change cohomologyCast (by omega : 2 + 2 * 0 = 2 * 1)
      (cupProduct 2 0 CP.y (cohomologyOne CP.space)) = CP.y
    rw [(HopfInvariantOne.Impl.Cohomology.CupStruct.bundle.unit CP.space 2 CP.y).2]
    rfl
  have hpow2 : cupPowEven CP.y 2 = 0 := by
    change cohomologyCast (by omega : 2 + 2 * 1 = 2 * 2)
      (cupProduct 2 (2 * 1) CP.y (cupPowEven CP.y 1)) = 0
    rw [hpow1]
    change cohomologyCast (by omega : 2 + 2 * 1 = 2 * 2) (cupProduct 2 2 CP.y CP.y) = 0
    rw [hy2, map_zero]
  exact hCP.pow_ne_zero 2 hpow2

private lemma psiOmegaFiberClass_one_ne_zero (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    psiOmegaFiberClass S σ ι ψ 1 ≠ 0 := by
  let b₀ := (ψ.univ 3 (by decide)).kMap (emBasepoint 3)
  let coord1 : C(emSpace 6, ∀ j : Fin 3, emSpace (3 + psiDeg j)) :=
    { toFun := fun x j => if h : j = 1 then h ▸ x else b₀ j
      continuous_toFun := continuous_pi fun j => by
        by_cases h : j = 1
        · subst h; simpa using continuous_id
        · simp [h]; exact continuous_const }
  have hcoord1_base : coord1 (b₀ 1) = b₀ := by
    funext j
    by_cases h : j = 1
    · subst h; simp [coord1]
    · simp [coord1, h]
  let ψ₁ : C(emSpace 5, psiFiber3 S σ ι ψ) :=
    { toFun := fun y =>
        ⟨coord1.comp (etaEMLoop 5 (b₀ 1) y).1,
          by change coord1 ((etaEMLoop 5 (b₀ 1) y).1 0) = b₀
             rw [(etaEMLoop 5 (b₀ 1) y).2.1, hcoord1_base],
          by change coord1 ((etaEMLoop 5 (b₀ 1) y).1 1) = b₀
             rw [(etaEMLoop 5 (b₀ 1) y).2.2, hcoord1_base]⟩
      continuous_toFun :=
        Continuous.subtype_mk
          ((ContinuousMap.continuous_postcomp coord1).comp
            (continuous_subtype_val.comp (etaEMLoop 5 (b₀ 1)).continuous)) _ }
  have hψ₁_base : ψ₁ (emBasepoint 5) = psiFiber3Base S σ ι ψ := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    change coord1 ((etaEMLoop 5 (b₀ 1) (emBasepoint 5)).1 t) = b₀
    rw [etaEMLoop_basepoint 5 (by decide) (b₀ 1)]
    exact hcoord1_base
  let Φ : C(emSpace 4, psiOmegaFiber3 S σ ι ψ) :=
    { toFun := fun x =>
        ⟨ψ₁.comp (etaEMBase 4 x).1,
          by change ψ₁ ((etaEMBase 4 x).1 0) = psiFiber3Base S σ ι ψ
             rw [(etaEMBase 4 x).2.1, hψ₁_base],
          by change ψ₁ ((etaEMBase 4 x).1 1) = psiFiber3Base S σ ι ψ
             rw [(etaEMBase 4 x).2.2, hψ₁_base]⟩
      continuous_toFun :=
        Continuous.subtype_mk
          ((ContinuousMap.continuous_postcomp ψ₁).comp
            (continuous_subtype_val.comp (etaEMBase 4).continuous)) _ }
  -- Step 1: `ψ₁^* (psiLoopClass ... 1) = ι.ι 5` in `H⁵(K(ℤ₂, 5); ℤ₂)`.
  let y₅ : SingCohomology (emSpace 5) 5 :=
    cohomologyMap ψ₁ 5 (psiLoopClass S σ ι 3 (by decide) b₀ 1)
  have hy₅_susp : σ.susp 5 (by decide) y₅ = suspCohomMap 5 (ι.ι 5) := by
    change σ.susp 5 (by decide) (cohomologyMap ψ₁ 5 (psiLoopClass S σ ι 3 (by decide) b₀ 1)) = _
    rw [hσ.natural ψ₁ 5 (by decide) (psiLoopClass S σ ι 3 (by decide) b₀ 1)]
    dsimp only [psiLoopClass]
    change cohomologyMap (suspMap ψ₁) (5 + 1)
      ((σ.susp 5 (by decide)) ((σ.susp 5 (by decide)).symm _)) = _
    rw [(σ.susp 5 (by decide)).apply_symm_apply]
    change cohomologyMap (suspMap ψ₁) 6
      (cohomologyMap ((emPsiProdProj 3 1).comp
        (evalLoop (∀ j : Fin 3, emSpace (3 + psiDeg j)) b₀)) 6 (ι.ι 6)) = _
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
    have hcomp1 :
        ((emPsiProdProj 3 1).comp
          (evalLoop (∀ j : Fin 3, emSpace (3 + psiDeg j)) b₀)).comp (suspMap ψ₁) =
        (translateEM 6 (b₀ 1)).comp (suspEps 5) := by
      ext z
      refine Quot.inductionOn z fun ⟨y, t⟩ => ?_
      simp [emPsiProdProj, evalLoop, suspMap]
      rfl
    rw [hcomp1, cohomologyMap_comp, LinearMap.comp_apply]
    change cohomologyMap (suspEps 5) 6 (cohomologyMap (translateEM 6 (b₀ 1)) 6 (ι.ι 6)) =
      suspCohomMap 5 (ι.ι 5)
    rw [cohomologyMap_translateEM ι 6 (by decide) (b₀ 1)]
    exact suspEps_pullback_eq_suspCohomMap ι 5 (by decide)
  have hy₅_ne : y₅ ≠ 0 := by
    intro h0
    have h1 := hy₅_susp
    rw [h0, map_zero] at h1
    have h2 : ι.ι 5 = 0 :=
      (suspCohomMap_bijective (X := emSpace 5) 5 (by decide)).1 (by rw [← h1, map_zero])
    exact emFund_ne_zero ι 5 (by decide) h2
  have hy₅_eq : y₅ = ι.ι 5 := by
    have hbij := geomRealCohomIso (emSimpSet 5) 5
    rcases (emFundSimpClass_spec 5 (by decide)).2 (geomRealUnitCohom (emSimpSet 5) 5 y₅) with h0 | h1
    · exfalso
      exact hy₅_ne (hbij.1 (by rw [h0, map_zero]))
    · exact hbij.1 (by rw [h1, ι.hι 5])
  -- Step 2: `σ.susp 4 (Φ^* e₄) = suspEps 4^* (ι.ι 5) = suspCohomMap 4 (ι.ι 4) ≠ 0`.
  intro h0
  have hΦ0 : cohomologyMap Φ 4 (psiOmegaFiberClass S σ ι ψ 1) = 0 := by rw [h0, map_zero]
  have hs0 : σ.susp 4 (by decide) (cohomologyMap Φ 4 (psiOmegaFiberClass S σ ι ψ 1)) = 0 := by
    rw [hΦ0, map_zero]
  rw [hσ.natural Φ 4 (by decide) (psiOmegaFiberClass S σ ι ψ 1)] at hs0
  dsimp only [psiOmegaFiberClass] at hs0
  change cohomologyMap (suspMap Φ) (4 + 1)
    ((σ.susp 4 (by decide)) ((σ.susp 4 (by decide)).symm _)) = 0 at hs0
  rw [(σ.susp 4 (by decide)).apply_symm_apply] at hs0
  change cohomologyMap (suspMap Φ) 5
    (cohomologyMap (evalLoop (psiFiber3 S σ ι ψ) (psiFiber3Base S σ ι ψ)) 5
      (psiLoopClass S σ ι 3 (by decide) b₀ 1)) = 0 at hs0
  rw [← LinearMap.comp_apply, ← cohomologyMap_comp] at hs0
  have hcomp2 :
      (evalLoop (psiFiber3 S σ ι ψ) (psiFiber3Base S σ ι ψ)).comp (suspMap Φ) =
      ψ₁.comp (suspEps 4) := by
    ext z
    refine Quot.inductionOn z fun ⟨x, t⟩ => ?_
    simp [evalLoop, suspMap, Φ, etaEMBase]
  rw [hcomp2, cohomologyMap_comp, LinearMap.comp_apply] at hs0
  change cohomologyMap (suspEps 4) 5 y₅ = 0 at hs0
  rw [hy₅_eq, suspEps_pullback_eq_suspCohomMap ι 4 (by decide)] at hs0
  have hι4 : ι.ι 4 = 0 :=
    (suspCohomMap_bijective (X := emSpace 4) 4 (by decide)).1 (by rw [hs0, map_zero])
  exact emFund_ne_zero ι 4 (by decide) hι4

/-- Main target theorem (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_INDEP_NONVAN`). -/
theorem psiLoopU2SqAndFiberNeZero : PsiLoopU2SqAndFiberNeZero := fun S σ hS hσ ι ψ =>
  ⟨psiLoopU2_sq_ne_zero S σ hS hσ ι ψ, psiOmegaFiberClass_one_ne_zero S σ hσ ι ψ⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepNonVan.Basic
