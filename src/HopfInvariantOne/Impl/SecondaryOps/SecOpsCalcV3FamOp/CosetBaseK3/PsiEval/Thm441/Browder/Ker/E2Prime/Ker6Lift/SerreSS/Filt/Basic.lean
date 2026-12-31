import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Transg.Basic

/-!
# Reduction of `M10M_BROWDER_KER_E2PRIME_KER6_SERRE_FILT`

Assembles `PsiLoopE2PrimeFilteredDGA` from the three independent sub-obligations:
1. `psiLoopE2PrimeSimpModel` (`M10M_BROWDER_KER_E2PRIME_KER6_FILT_MODEL`)
2. `emPathPullbackE2Witness` (`M10M_BROWDER_KER_E2PRIME_KER6_FILT_E2`)
3. `emPathPullbackTransgressions` (`M10M_BROWDER_KER_E2PRIME_KER6_FILT_TRANSG`)
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6SerreSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Transg.Basic

/-- Transport a `FibrationE2Witness` along compatible multiplicative cohomology isomorphisms. -/
private def transportE2Witness (A : BoundedFilteredMod2DGA)
    {B₁ F₁ E₁ B₂ F₂ E₂ : Type}
    [TopologicalSpace B₁] [TopologicalSpace F₁] [TopologicalSpace E₁]
    [TopologicalSpace B₂] [TopologicalSpace F₂] [TopologicalSpace E₂]
    {p₁ : C(E₁, B₁)} {i₁ : C(F₁, E₁)}
    {p₂ : C(E₂, B₂)} {i₂ : C(F₂, E₂)}
    (W : FibrationE2Witness A p₂ i₂)
    (eB : ∀ m, SingCohomology B₁ m ≃ₗ[ZMod 2] SingCohomology B₂ m)
    (eF : ∀ n, SingCohomology F₁ n ≃ₗ[ZMod 2] SingCohomology F₂ n)
    (eE : ∀ n, SingCohomology E₁ n ≃ₗ[ZMod 2] SingCohomology E₂ n)
    (heB_mul : ∀ m₁ m₂ b₁ b₂,
      eB (m₁ + m₂) (cupProduct m₁ m₂ b₁ b₂) = cupProduct m₁ m₂ (eB m₁ b₁) (eB m₂ b₂))
    (heF_mul : ∀ n₁ n₂ f₁ f₂,
      eF (n₁ + n₂) (cupProduct n₁ n₂ f₁ f₂) = cupProduct n₁ n₂ (eF n₁ f₁) (eF n₂ f₂))
    (he_proj : ∀ n b,
      eE n (cohomologyMap p₁ n b) = cohomologyMap p₂ n (eB n b))
    (he_incl : ∀ n c,
      eF n (cohomologyMap i₁ n c) = cohomologyMap i₂ n (eE n c)) :
    FibrationE2Witness A p₁ i₁ where
  e2Base m := (W.e2Base m).comp (eB m).toLinearMap
  e2Fiber n := (W.e2Fiber n).comp (eF n).toLinearMap
  e2Base_inj m := (W.e2Base_inj m).comp (eB m).injective
  e2Base_mul m₁ m₂ b₁ b₂ := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, heB_mul, W.e2Base_mul]
  e2Fiber_mul n₁ n₂ f₁ f₂ := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, heF_mul, W.e2Fiber_mul]
  e2_span m n x := by
    have hx := W.e2_span m n x
    refine Submodule.span_mono ?_ hx
    rintro z ⟨b, f, rfl⟩
    refine ⟨(eB m).symm b, (eF n).symm f, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  cohomIso n := (eE n).trans (W.cohomIso n)
  ker_incl_mem_filt1 n c hc := by
    have hc2 : cohomologyMap i₂ n (eE n c) = 0 := by
      rw [← he_incl n c, hc, map_zero]
    exact W.ker_incl_mem_filt1 n (eE n c) hc2
  filt_top_mem_im_proj n c hc := by
    obtain ⟨w₂, hw₂⟩ := W.filt_top_mem_im_proj n (eE n c) hc
    refine ⟨(eB n).symm w₂, (eE n).injective ?_⟩
    rw [he_proj n ((eB n).symm w₂), LinearEquiv.apply_symm_apply, hw₂]

theorem psiLoopE2PrimeFilteredDGA : PsiLoopE2PrimeFilteredDGA := by
  intro S σ hS hσ ι ψ
  obtain ⟨φ, hφ0, eB, eF, eE, heB_mul, heF_mul, he_proj, he_incl,
    heF_class2, heF_sq1, heB_sq1, heB_sq21⟩ :=
    psiLoopE2PrimeSimpModel S σ hS hσ ι ψ
  obtain ⟨W, hW⟩ := emPathPullbackE2Witness φ hφ0
  obtain ⟨hd2, hd3, hd5⟩ := emPathPullbackTransgressions S hS ι φ hφ0 W hW
  let W' := transportE2Witness (emPathPullbackDGA φ) W eB eF eE
    heB_mul heF_mul he_proj he_incl
  refine ⟨emPathPullbackDGA φ, W', ?_, ?_, ?_⟩
  · rcases hd2 with ⟨x, hx, hdx⟩
    refine ⟨x, ?_, hdx⟩
    simpa only [W', transportE2Witness, LinearMap.comp_apply, LinearEquiv.coe_coe, heF_sq1] using hx
  · rcases hd3 with ⟨x, y, hx, hy, hdx⟩
    refine ⟨x, y, ?_, ?_, hdx⟩
    · simpa only [W', transportE2Witness, LinearMap.comp_apply, LinearEquiv.coe_coe, heF_class2] using hx
    · simpa only [W', transportE2Witness, LinearMap.comp_apply, LinearEquiv.coe_coe, heB_sq1] using hy
  · rcases hd5 with ⟨x, y, hx, hy, hdx⟩
    refine ⟨x, y, ?_, ?_, hdx⟩
    · have hcup : eF 4 (cupProduct 2 2 (psiLoopF2PrimeClass2 S σ ι ψ) (psiLoopF2PrimeClass2 S σ ι ψ)) =
          cupProduct 2 2 (ι.ι 2) (ι.ι 2) := by
        rw [heF_mul 2 2, heF_class2]
      simpa only [W', transportE2Witness, LinearMap.comp_apply, LinearEquiv.coe_coe, hcup] using hx
    · simpa only [W', transportE2Witness, LinearMap.comp_apply, LinearEquiv.coe_coe, heB_sq21] using hy

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Basic
