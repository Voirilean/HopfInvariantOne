import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderIndepSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepNonVan.Basic

/-!
# Reduction for `M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_INDEP`

Reduces `PsiLoopCrossIndep` to the two flat child obligations:
1. `CupCrossLinearIndep` (Eilenberg-Zilber cross-term linear independence),
2. `PsiLoopU2SqAndFiberNeZero` (nonvanishing of `u_2^2` and the looped fiber class `e_4`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Indep.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderIndepSplit

private lemma cohomologyMap_comp_three {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z)) (g : C(X, Y))
    (x : SingCohomology Z 3) :
    cohomologyMap (f.comp g) 3 x = cohomologyMap g 3 (cohomologyMap f 3 x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ c => rfl

private lemma cohomologyMap_cupProduct_two {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (x y : SingCohomology Y 2) :
    cohomologyMap f 4 (cupProduct 2 2 x y) =
      cupProduct 2 2 (cohomologyMap f 2 x) (cohomologyMap f 2 y) := by
  induction x using Submodule.Quotient.induction_on with
  | _ φ =>
    induction y using Submodule.Quotient.induction_on with
    | _ ψ => rfl

private lemma cohomologyMap_const_three_eq_zero {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (y₀ : Y) (x : SingCohomology Y 3) :
    cohomologyMap (ContinuousMap.const X y₀) 3 x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ c =>
    change Submodule.Quotient.mk _ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨0, ?_⟩
    apply Subtype.ext
    ext σ
    change 0 = c.1 ((ContinuousMap.const X y₀).comp σ)
    have hconst : (ContinuousMap.const X y₀).comp σ = ContinuousMap.const (StdSimplex 3) y₀ := by
      ext t; rfl
    rw [hconst]
    have hc := congrFun c.2 (ContinuousMap.const (StdSimplex 4) y₀)
    change ∑ i : Fin 5, c.1 ((ContinuousMap.const (StdSimplex 4) y₀).comp (faceMap i)) = 0 at hc
    have hface : ∀ i : Fin 5,
        (ContinuousMap.const (StdSimplex 4) y₀).comp (faceMap i) =
          ContinuousMap.const (StdSimplex 3) y₀ := fun _ => by ext t; rfl
    simp only [hface, Fin.sum_univ_five] at hc
    have h2 : c.1 (ContinuousMap.const (StdSimplex 3) y₀) +
        c.1 (ContinuousMap.const (StdSimplex 3) y₀) = 0 := CharTwo.add_self_eq_zero _
    rw [h2, zero_add, h2, zero_add] at hc
    exact hc.symm

private lemma psiLoopU2_restrict_fiber_eq_zero
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    cohomologyMap (psiOmegaFiberIncl S σ ι ψ) 2 (psiLoopU2 S σ ι ψ) = 0 := by
  apply (σ.susp 2 (by decide)).injective
  rw [map_zero, hσ.natural (psiOmegaFiberIncl S σ ι ψ) 2 (by decide) (psiLoopU2 S σ ι ψ)]
  unfold psiLoopU2
  rw [LinearEquiv.apply_symm_apply, ← cohomologyMap_comp_three]
  have hcomp :
      ((homotopyFiberProj (ψ.univ 3 (by decide)).kMap
          ((ψ.univ 3 (by decide)).kMap (emBasepoint 3))).comp
        (evalLoop (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ))).comp
        (suspMap (psiOmegaFiberIncl S σ ι ψ)) =
      ContinuousMap.const (Suspension (psiOmegaFiber3 S σ ι ψ)) (emBasepoint 3) := by
    ext p
    refine Quot.inductionOn p ?_
    rintro ⟨γ, t⟩
    simp [ContinuousMap.comp_apply, suspMap, evalLoop, psiOmegaFiberIncl, loopMap,
      homotopyFiberIncl, homotopyFiberProj]
    rfl
  rw [hcomp]
  exact cohomologyMap_const_three_eq_zero (emBasepoint 3) (ι.ι 3)

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> simp

theorem psiLoopCrossIndep : PsiLoopCrossIndep := by
  intro S σ hS hσ ι ψ ext a b hrel
  obtain ⟨hu2sq_ne, he4_ne⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepNonVan.Basic.psiLoopU2SqAndFiberNeZero
      S σ hS hσ ι ψ
  have hu2_ne : psiLoopU2 S σ ι ψ ≠ 0 := by
    intro h0
    apply hu2sq_ne
    simp [h0]
  have hu2_fib : cohomologyMap (psiOmegaFiberIncl S σ ι ψ) 2 (psiLoopU2 S σ ι ψ) = 0 :=
    psiLoopU2_restrict_fiber_eq_zero S σ hσ ι ψ
  have hu2sq_fib :
      cohomologyMap (psiOmegaFiberIncl S σ ι ψ) 4
        (cupProduct 2 2 (psiLoopU2 S σ ι ψ) (psiLoopU2 S σ ι ψ)) = 0 := by
    rw [cohomologyMap_cupProduct_two, hu2_fib]
    simp
  have hindep : ∀ c₁ c₂ : ZMod 2,
      c₁ • cupProduct 2 2 (psiLoopU2 S σ ι ψ) (psiLoopU2 S σ ι ψ) + c₂ • ext.x₄ = 0 →
      c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hlin
    have hfib := congrArg (cohomologyMap (psiOmegaFiberIncl S σ ι ψ) 4) hlin
    rw [map_add, map_smul, map_smul, map_zero, hu2sq_fib, smul_zero, zero_add,
      ext.hx₄_fiber] at hfib
    have hc2 : c₂ = 0 := by
      rcases zmod2_eq_zero_or_one c₂ with rfl | rfl
      · rfl
      · rw [one_smul] at hfib; exact absurd hfib he4_ne
    subst hc2
    rw [zero_smul, add_zero] at hlin
    have hc1 : c₁ = 0 := by
      rcases zmod2_eq_zero_or_one c₁ with rfl | rfl
      · rfl
      · rw [one_smul] at hlin; exact absurd hlin hu2sq_ne
    exact ⟨hc1, rfl⟩
  exact HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.Basic.cupCrossLinearIndep
    4 2 (by decide) (by decide) (by decide)
    (psiLoopU2 S σ ι ψ)
    (cupProduct 2 2 (psiLoopU2 S σ ι ψ) (psiLoopU2 S σ ι ψ))
    ext.x₄ hu2_ne hindep a b hrel

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Indep.Basic
