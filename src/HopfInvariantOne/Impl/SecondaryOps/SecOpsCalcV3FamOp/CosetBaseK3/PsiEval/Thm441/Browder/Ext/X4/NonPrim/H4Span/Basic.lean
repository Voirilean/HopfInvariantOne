import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.CupStruct.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.EMAlgebra
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathTrans
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepNonVan.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Kunneth.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Basic

/-!
# Reduction for `M10M_BROWDER_X4_NONPRIM_H4SPAN`

Reduces `PsiLoopH4Span` to two flat, independent child obligations (plus the already-completed
`PsiLoopProdKunneth` in `Browder.Ker.Kunneth.Basic`):
1. `PsiLoopH4ProdSplit` (`M10M_BROWDER_X4_NONPRIM_H4SPAN_SPLIT`),
2. `PsiLoopE2PrimeH4Span` (`M10M_BROWDER_X4_NONPRIM_H4SPAN_E2PRIME`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.EMAlgebra
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> simp

private lemma coho_add_self {X : Type} [TopologicalSpace X] {q : ℕ}
    (z : SingCohomology X q) : z + z = 0 := by
  have h1 : z + z = ((1 : ZMod 2) + (1 : ZMod 2)) • z := by
    rw [add_smul, one_smul]
  rw [h1, CharTwo.add_self_eq_zero, zero_smul]

private lemma cohomologyMap_comp_three {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z)) (g : C(X, Y))
    (x : SingCohomology Z 3) :
    cohomologyMap (f.comp g) 3 x = cohomologyMap g 3 (cohomologyMap f 3 x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ c => rfl

private lemma cohomologyMap_comp_four {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z)) (g : C(X, Y))
    (x : SingCohomology Z 4) :
    cohomologyMap (f.comp g) 4 x = cohomologyMap g 4 (cohomologyMap f 4 x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ c => rfl

private lemma psiLoopU2_restrict_fiber_eq_zero
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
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
  exact cohomologyMap_const_eq_zero (emBasepoint 3) 3 (by decide) (ι.ι 3)

private lemma psiLoopY45_h4_span
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
    (v : SingCohomology (psiLoopY45 S σ ι ψ) 4) :
    ∃ b : ZMod 2, v = b • psiLoopY45Class4 S σ ι ψ := by
  have hK6 : IsNConnected 5 (emSpace 6) := isNConnected_emSpace 6 (by decide)
  have hLK6 : IsNConnected 4
      (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 6) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1)) :=
    isNConnected_loopSpace (by decide) hK6 _
  have hY4 : IsNConnected 3 (psiLoopY4 S σ ι ψ) :=
    isNConnected_loopSpace (by decide) hLK6 _
  have hK7 : IsNConnected 6 (emSpace 7) := isNConnected_emSpace 7 (by decide)
  have hLK7 : IsNConnected 5
      (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 7) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 2)) :=
    isNConnected_loopSpace (by decide) hK7 _
  have hY5_4 : IsNConnected 4 (psiLoopY5 S σ ι ψ) :=
    isNConnected_loopSpace (by decide) hLK7 _
  have hY5_3 : IsNConnected 3 (psiLoopY5 S σ ι ψ) := isNConnected_mono (by decide) hY5_4
  have hsplit := prodCohomSplit_of_isNConnected (n := 3) (by decide) hY4 hY5_3
    (psiLoopY45Base S σ ι ψ).1 (psiLoopY45Base S σ ι ψ).2
    (q := 4) (by decide) (by decide) v
  have hsubY5 : Subsingleton (SingCohomology (psiLoopY5 S σ ι ψ) 4) :=
    connectedCohomologyVanishing 4 (psiLoopY5 S σ ι ψ) hY5_4 4 (by decide) (by decide)
  have hv_snd : cohomologyMap (prodInr (psiLoopY45Base S σ ι ψ).1) 4 v = 0 :=
    Subsingleton.elim _ _
  rw [hv_snd, map_zero, add_zero] at hsplit
  let w4 : SingCohomology (psiLoopY4 S σ ι ψ) 4 :=
    cohomologyMap (prodInl (psiLoopY45Base S σ ι ψ).2) 4 v
  have hbij4 := evalSuspLoop_bijective S σ hS hσ 4 (by decide) hLK6
    (loopBasepoint ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1))
    (q := 4) (by decide) (by decide)
  have hbij5 := evalSuspLoop_bijective S σ hS hσ 5 (by decide) hK6
    ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1)
    (q := 5) (by decide) (by decide)
  obtain ⟨w5, hw5⟩ := hbij4.2 w4
  obtain ⟨w6, hw6⟩ := hbij5.2 w5
  rcases emSpace_cohomology_eq_zero_or_fund ι 6 (by decide) w6 with rfl | rfl
  · refine ⟨0, ?_⟩
    rw [map_zero] at hw6
    rw [← hw6, map_zero] at hw5
    rw [hsplit]
    change cohomologyMap ContinuousMap.fst 4 w4 = 0 • psiLoopY45Class4 S σ ι ψ
    rw [← hw5, map_zero, zero_smul]
  · refine ⟨1, ?_⟩
    rw [one_smul, hsplit]
    change cohomologyMap ContinuousMap.fst 4 w4 =
      cohomologyMap ContinuousMap.fst 4 (psiLoopY4Class4 S σ ι ψ)
    rw [← hw5, ← hw6]
    rfl

theorem psiLoopH4Span : PsiLoopH4Span := by
  intro S σ hS hσ ι ψ x₄ hx₄_fib w
  obtain ⟨x₀, Φ, hΦ_bij4, hΦ_inl_u2, hΦ_inr_u2⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.Basic.psiLoopH4ProdSplit
      S σ hS hσ ι ψ
  obtain ⟨_, hSplit4, _⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Kunneth.Basic.psiLoopProdKunneth
      S σ hS hσ ι ψ x₀
  have he₄_ne : psiOmegaFiberClass S σ ι ψ 1 ≠ 0 :=
    (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepNonVan.Basic.psiLoopU2SqAndFiberNeZero
      S σ hS hσ ι ψ).2
  let y₀ := psiLoopY45Base S σ ι ψ
  let u₂ := psiLoopU2 S σ ι ψ
  let u₂' := psiLoopU2Prime S σ ι ψ
  have hu2sq_inr :
      cohomologyMap (Φ.comp (prodInr x₀)) 4 (cupProduct 2 2 u₂ u₂) = 0 := by
    rw [HopfInvariantOne.Impl.Cohomology.CupStruct.bundle.natural (Φ.comp (prodInr x₀)) 2 2 u₂ u₂,
      hΦ_inr_u2]
    simp
  have hu2sq_inl :
      cohomologyMap (Φ.comp (prodInl y₀)) 4 (cupProduct 2 2 u₂ u₂) =
        cohomologyMap (geomRealCounit (psiLoopE2Prime S σ ι ψ)) 4 (cupProduct 2 2 u₂' u₂') := by
    rw [HopfInvariantOne.Impl.Cohomology.CupStruct.bundle.natural (Φ.comp (prodInl y₀)) 2 2 u₂ u₂,
      hΦ_inl_u2,
      ← HopfInvariantOne.Impl.Cohomology.CupStruct.bundle.natural
        (geomRealCounit (psiLoopE2Prime S σ ι ψ)) 2 2 u₂' u₂']
  have hspan_of_inr_zero : ∀ z : SingCohomology (psiLoopSpace S σ ι ψ) 4,
      cohomologyMap (Φ.comp (prodInr x₀)) 4 z = 0 →
      ∃ a : ZMod 2, z = a • cupProduct 2 2 u₂ u₂ := by
    intro z hz_inr
    obtain ⟨c, hc⟩ := (counit_cohomology_bijective (psiLoopE2Prime S σ ι ψ) 4).2
      (cohomologyMap (Φ.comp (prodInl y₀)) 4 z)
    obtain ⟨a, rfl⟩ :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Basic.psiLoopE2PrimeH4Span
        S σ hS hσ ι ψ c
    refine ⟨a, hΦ_bij4.1 ?_⟩
    rw [hSplit4 (cohomologyMap Φ 4 z), hSplit4 (cohomologyMap Φ 4 (a • cupProduct 2 2 u₂ u₂))]
    have h1 : cohomologyMap (prodInr x₀) 4 (cohomologyMap Φ 4 z) = 0 := by
      rw [← cohomologyMap_comp_four]; exact hz_inr
    have h2 : cohomologyMap (prodInr x₀) 4 (cohomologyMap Φ 4 (a • cupProduct 2 2 u₂ u₂)) = 0 := by
      rw [← cohomologyMap_comp_four, map_smul, hu2sq_inr, smul_zero]
    have h3 : cohomologyMap (prodInl y₀) 4 (cohomologyMap Φ 4 z) =
        cohomologyMap (prodInl y₀) 4 (cohomologyMap Φ 4 (a • cupProduct 2 2 u₂ u₂)) := by
      rw [← cohomologyMap_comp_four, ← cohomologyMap_comp_four,
        map_smul, hu2sq_inl, ← map_smul, hc]
    rw [h1, h2, h3]
  have hx₄_inr_ne : cohomologyMap (Φ.comp (prodInr x₀)) 4 x₄ ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := hspan_of_inr_zero x₄ h0
    have hfib := congrArg (cohomologyMap (psiOmegaFiberIncl S σ ι ψ) 4) ha
    rw [hx₄_fib, map_smul,
      HopfInvariantOne.Impl.Cohomology.CupStruct.bundle.natural
        (psiOmegaFiberIncl S σ ι ψ) 2 2 u₂ u₂,
      psiLoopU2_restrict_fiber_eq_zero S σ hσ ι ψ] at hfib
    simp at hfib
    exact he₄_ne hfib
  obtain ⟨b₀, hb₀⟩ := psiLoopY45_h4_span S σ hS hσ ι ψ (cohomologyMap (Φ.comp (prodInr x₀)) 4 x₄)
  have hx₄_inr : cohomologyMap (Φ.comp (prodInr x₀)) 4 x₄ = psiLoopY45Class4 S σ ι ψ := by
    rcases zmod2_eq_zero_or_one b₀ with rfl | rfl
    · rw [zero_smul] at hb₀; exact absurd hb₀ hx₄_inr_ne
    · rw [one_smul] at hb₀; exact hb₀
  obtain ⟨b, hb⟩ := psiLoopY45_h4_span S σ hS hσ ι ψ (cohomologyMap (Φ.comp (prodInr x₀)) 4 w)
  have hw'_inr : cohomologyMap (Φ.comp (prodInr x₀)) 4 (w + b • x₄) = 0 := by
    rw [map_add, map_smul, hb, hx₄_inr]
    exact coho_add_self _
  obtain ⟨a, ha⟩ := hspan_of_inr_zero (w + b • x₄) hw'_inr
  refine ⟨a, b, ?_⟩
  have hadd := congrArg (· + b • x₄) ha
  dsimp only at hadd
  rw [add_assoc, coho_add_self, add_zero] at hadd
  exact hadd

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Basic
