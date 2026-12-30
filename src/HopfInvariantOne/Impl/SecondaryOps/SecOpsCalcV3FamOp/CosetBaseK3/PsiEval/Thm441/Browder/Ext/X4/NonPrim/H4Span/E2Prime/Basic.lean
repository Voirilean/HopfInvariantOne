import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.Basic

/-!
# Reduction for `M10M_BROWDER_X4_NONPRIM_H4SPAN_E2PRIME`

Reduces `PsiLoopE2PrimeH4Span` (`H^4(ΩE'_2; ℤ₂) = ℤ₂{(u'_2)²}`) to two flat, independent
child obligations:
1. `PsiE2PrimeH5Span` (`M10M_BROWDER_X4_NONPRIM_H4SPAN_E2PRIME_H5`): `H^5(E'_2; ℤ₂) = ℤ₂{Sq² u_3}`,
2. `PsiE2PrimeEvalLoopSurj4` (`M10M_BROWDER_X4_NONPRIM_H4SPAN_E2PRIME_LOOP`):
   `σ⁻¹ ∘ (evalLoop)^* : H^5(E'_2; ℤ₂) → H^4(ΩE'_2; ℤ₂)` is surjective.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeSplit

private lemma cohomologyMap_comp_three {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z)) (g : C(X, Y))
    (x : SingCohomology Z 3) :
    cohomologyMap (f.comp g) 3 x = cohomologyMap g 3 (cohomologyMap f 3 x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ c => rfl

theorem psiLoopE2PrimeH4Span : PsiLoopE2PrimeH4Span := by
  intro S σ hS hσ ι ψ c
  obtain ⟨x, hx⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.Basic.psiE2PrimeEvalLoopSurj4
      S σ hS hσ ι ψ c
  obtain ⟨a, rfl⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5.Basic.psiE2PrimeH5Span
      S σ hS hσ ι ψ x
  refine ⟨a, ?_⟩
  rw [← hx, map_smul, map_smul]
  congr 1
  rw [← hS.natural 2 (evalLoop (psiE2Prime S σ ι ψ) (psiE2PrimeBase S σ ι ψ)) 3,
    ← cohomologyMap_comp_three]
  have hsq : σ.susp 4 (by decide) (S.sq 2 2 (psiLoopU2Prime S σ ι ψ)) =
      S.sq 2 3 (σ.susp 2 (by decide) (psiLoopU2Prime S σ ι ψ)) := by
    have h := hσ.props.susp_sq 2 2 (by decide) (psiLoopU2Prime S σ ι ψ)
    simpa using h
  have hu : σ.susp 2 (by decide) (psiLoopU2Prime S σ ι ψ) =
      cohomologyMap
        ((homotopyFiberProj (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3))).comp
          (evalLoop (psiE2Prime S σ ι ψ) (psiE2PrimeBase S σ ι ψ)))
        3 (ι.ι 3) := by
    unfold psiLoopU2Prime
    exact LinearEquiv.apply_symm_apply (σ.susp 2 (by decide)) _
  rw [← hu, ← hsq, LinearEquiv.symm_apply_apply, hS.sq_degree_eq_cup 2 (psiLoopU2Prime S σ ι ψ)]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Basic
