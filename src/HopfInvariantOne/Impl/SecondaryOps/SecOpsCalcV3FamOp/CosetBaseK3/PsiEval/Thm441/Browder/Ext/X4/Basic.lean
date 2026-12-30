import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4Split
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathTrans
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.EMAlgebra
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Geom
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Span.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.Basic

/-!
# Reduction of `M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_EXT_X4`

Constructs `x₄ ∈ H^4(Ω E_3; ℤ₂)` restricting along `Ω i_3` to `e₄` directly via
`exact_fiber_of_evalSuspLoop` applied to `Ω k_3` (using `Sq^3(u_2) = 0` by instability)
and the natural involution `swapLoop` on `Ω² K(ℤ₂, 6)`.
Shows that the reduced coproduct `w = μ^*(x₄) - (π₁^*(x₄) + π₂^*(x₄))` vanishes on both
coordinate axes, then combines `PsiLoopAxisKerSpan4` (`w = c • (u₂ ⊗ u₂)`) with
`PsiLoopFiberExtX4NonPrim` (`w ≠ 0`) to conclude `c = 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4Split
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.EMAlgebra
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Geom
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Span.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.Basic

noncomputable section

private lemma evalLoop_comp_suspMap_loopMap
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x₀ : X) :
    (evalLoop Y (f x₀)).comp (suspMap (loopMap f x₀)) = f.comp (evalLoop X x₀) := by
  ext z
  induction z using Quot.ind with
  | _ p =>
      rcases p with ⟨γ, t⟩
      simp only [ContinuousMap.comp_apply, evalLoop, suspMap, loopMap, ContinuousMap.coe_mk]

private lemma swapLoop_fix_em6 (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (b₁ : emSpace 6) :
    let e₅ : SingCohomology (MLoopSpace (emSpace 6) b₁) 5 :=
      (σ.susp 5 (by decide)).symm (cohomologyMap (evalLoop (emSpace 6) b₁) 6 (ι.ι 6))
    let e₄ : SingCohomology (MLoopSpace (MLoopSpace (emSpace 6) b₁) (constLoop b₁)) 4 :=
      (σ.susp 4 (by decide)).symm
        (cohomologyMap (evalLoop (MLoopSpace (emSpace 6) b₁) (constLoop b₁)) 5 e₅)
    cohomologyMap (swapLoop (emSpace 6) b₁) 4 e₄ = e₄ := by
  intro e₅ e₄
  by_cases h0 : e₄ = 0
  · rw [h0, map_zero]
  · have hK : IsNConnected 5 (emSpace 6) := isNConnected_emSpace 6 (by decide)
    have hΩK : IsNConnected 4 (MLoopSpace (emSpace 6) b₁) :=
      isNConnected_loopSpace (n := 5) (by decide) hK b₁
    have hbij1 := evalSuspLoop_bijective S σ hS hσ 5 (by decide) hK b₁ (q := 5)
      (by decide) (by decide)
    have hbij2 := evalSuspLoop_bijective S σ hS hσ 4 (by decide) hΩK (constLoop b₁) (q := 4)
      (by decide) (by decide)
    obtain ⟨y₅, hy₅⟩ := hbij2.2 (cohomologyMap (swapLoop (emSpace 6) b₁) 4 e₄)
    obtain ⟨y₆, hy₆⟩ := hbij1.2 y₅
    have hne : cohomologyMap (swapLoop (emSpace 6) b₁) 4 e₄ ≠ 0 := by
      intro hzero
      have hinv := LinearMap.congr_fun
        (cohomologyMap_comp (f := swapLoop (emSpace 6) b₁) (g := swapLoop (emSpace 6) b₁) 4) e₄
      simp only [LinearMap.comp_apply] at hinv
      rw [swapLoop_comp_swapLoop, cohomologyMap_id, LinearMap.id_apply] at hinv
      rw [hzero, map_zero] at hinv
      exact h0 hinv
    rcases emSpace_cohomology_eq_zero_or_fund ι 6 (by decide) y₆ with rfl | rfl
    · exfalso
      apply hne
      rw [← hy₅, ← hy₆]
      simp [evalSuspLoop]
    · rw [← hy₅, ← hy₆]
      rfl

/-- Existence of `x₄ ∈ H^4(Ω E_3; ℤ₂)` restricting to `e₄` with reduced coproduct `u₂ ⊗ u₂`. -/
theorem psiLoopFiberExtX4Exists : PsiLoopFiberExtX4Exists := by
  intro S σ hS hσ ι ψ
  let U := ψ.univ 3 (by decide)
  let k := U.kMap
  let x₀ := emBasepoint 3
  let b₀ := k x₀
  let z₅ : SingCohomology (psiFiber3 S σ ι ψ) 5 :=
    psiLoopClass S σ ι 3 (by decide) b₀ 1
  have hkz : cohomologyMap (loopMap k x₀) 5 z₅ = 0 := by
    apply (σ.susp 5 (by decide)).injective
    rw [hσ.natural (loopMap k x₀) 5 (by decide) z₅, map_zero]
    have hz₅ : σ.susp 5 (by decide) z₅ =
        cohomologyMap ((emPsiProdProj 3 1).comp (evalLoop _ b₀)) 6 (ι.ι 6) := by
      dsimp only [z₅, psiLoopClass]
      change σ.susp 5 (by decide) ((σ.susp 5 (by decide)).symm _) = _
      rw [(σ.susp 5 (by decide)).apply_symm_apply]
      rfl
    rw [hz₅, ← LinearMap.comp_apply, ← cohomologyMap_comp]
    have hcomp :
        ((emPsiProdProj 3 1).comp (evalLoop _ b₀)).comp (suspMap (loopMap k x₀)) =
          ((emPsiProdProj 3 1).comp k).comp (evalLoop (emSpace 3) x₀) := by
      rw [ContinuousMap.comp_assoc, evalLoop_comp_suspMap_loopMap, ContinuousMap.comp_assoc]
    rw [hcomp, cohomologyMap_comp, LinearMap.comp_apply]
    change cohomologyMap (evalLoop (emSpace 3) x₀) 6
      (cohomologyMap ((emPsiProdProj 3 1).comp U.kMap) (3 + psiDeg 1) (ι.ι (3 + psiDeg 1))) = 0
    rw [U.hkMap 1]
    have hsq := hσ.props.susp_sq 3 2 (by decide)
      ((σ.susp 2 (by decide)).symm (cohomologyMap (evalLoop (emSpace 3) x₀) 3 (ι.ι 3)))
    rw [(σ.susp 2 (by decide)).apply_symm_apply] at hsq
    have hinst : S.sq 3 2
        ((σ.susp 2 (by decide)).symm (cohomologyMap (evalLoop (emSpace 3) x₀) 3 (ι.ι 3))) = 0 :=
      hS.sq_instability 3 _ (by decide : 2 < 3)
    rw [hinst, map_zero, map_zero] at hsq
    change cohomologyMap (evalLoop (emSpace 3) x₀) (3 + 3) (S.sq 3 3 (ι.ι 3)) = 0
    rw [← hS.natural 3 (evalLoop (emSpace 3) x₀) 3 (ι.ι 3)]
    exact hsq.symm
  obtain ⟨y₄, hy₄⟩ := exact_fiber_of_evalSuspLoop S σ hS hσ (loopMap k x₀) (constLoop x₀)
    (q := 4) (by decide) z₅ hkz
  let x₄ : SingCohomology (psiLoopSpace S σ ι ψ) 4 :=
    cohomologyMap (loopToHofib k x₀) 4 y₄
  have hx₄_fiber : cohomologyMap (psiOmegaFiberIncl S σ ι ψ) 4 x₄ =
      psiOmegaFiberClass S σ ι ψ 1 := by
    have hcomp_eq :
        cohomologyMap (psiOmegaFiberIncl S σ ι ψ) 4 x₄ =
        cohomologyMap ((loopToHofib k x₀).comp
          (loopMap (homotopyFiberIncl k x₀) (constLoop b₀))) 4 y₄ := by
      have h := LinearMap.congr_fun
        (cohomologyMap_comp (f := loopMap (homotopyFiberIncl k x₀) (constLoop b₀))
          (g := loopToHofib k x₀) 4) y₄
      exact h.symm
    rw [hcomp_eq, loopToHofib_comp_incl, cohomologyMap_comp, LinearMap.comp_apply, hy₄]
    have hfactor :
        (σ.susp 4 (by decide)).symm (cohomologyMap (evalLoop _ (constLoop b₀)) 5 z₅) =
        cohomologyMap (loopMap (loopMap (emPsiProdProj 3 1) b₀) (constLoop b₀)) 4
          ((σ.susp 4 (by decide)).symm
            (cohomologyMap (evalLoop (MLoopSpace (emSpace 6) (b₀ 1)) (constLoop (b₀ 1))) 5
              ((σ.susp 5 (by decide)).symm
                (cohomologyMap (evalLoop (emSpace 6) (b₀ 1)) 6 (ι.ι 6))))) := by
      apply (σ.susp 4 (by decide)).injective
      rw [(σ.susp 4 (by decide)).apply_symm_apply, hσ.natural,
        (σ.susp 4 (by decide)).apply_symm_apply]
      have hcmp4 := LinearMap.congr_fun
        (cohomologyMap_comp
          (f := suspMap (loopMap (loopMap (emPsiProdProj 3 1) b₀) (constLoop b₀)))
          (g := evalLoop (MLoopSpace (emSpace 6) (b₀ 1)) (constLoop (b₀ 1))) 5)
        ((σ.susp 5 (by decide)).symm (cohomologyMap (evalLoop (emSpace 6) (b₀ 1)) 6 (ι.ι 6)))
      simp only [LinearMap.comp_apply] at hcmp4
      refine Eq.trans ?_ hcmp4
      have hev4 :
          (evalLoop (MLoopSpace (emSpace 6) (b₀ 1)) (constLoop (b₀ 1))).comp
            (suspMap (loopMap (loopMap (emPsiProdProj 3 1) b₀) (constLoop b₀))) =
          (loopMap (emPsiProdProj 3 1) b₀).comp
            (evalLoop (MLoopSpace (∀ j : Fin 3, emSpace (3 + psiDeg j)) b₀) (constLoop b₀)) :=
        evalLoop_comp_suspMap_loopMap (loopMap (emPsiProdProj 3 1) b₀) (constLoop b₀)
      rw [hev4, cohomologyMap_comp, LinearMap.comp_apply]
      congr 1
      apply (σ.susp 5 (by decide)).injective
      rw [hσ.natural, (σ.susp 5 (by decide)).apply_symm_apply]
      have hcmp5 := LinearMap.congr_fun
        (cohomologyMap_comp (f := suspMap (loopMap (emPsiProdProj 3 1) b₀))
          (g := evalLoop (emSpace 6) (b₀ 1)) 6) (ι.ι 6)
      simp only [LinearMap.comp_apply] at hcmp5
      refine Eq.trans ?_ hcmp5
      have hev5 :
          (evalLoop (emSpace 6) (b₀ 1)).comp (suspMap (loopMap (emPsiProdProj 3 1) b₀)) =
          (emPsiProdProj 3 1).comp (evalLoop (∀ j : Fin 3, emSpace (3 + psiDeg j)) b₀) :=
        evalLoop_comp_suspMap_loopMap (emPsiProdProj 3 1) b₀
      rw [hev5]
      dsimp only [z₅, psiLoopClass]
      change σ.susp 5 (by decide) ((σ.susp 5 (by decide)).symm _) = _
      rw [(σ.susp 5 (by decide)).apply_symm_apply]
      rfl
    have he₄_eq : psiOmegaFiberClass S σ ι ψ 1 =
        (σ.susp 4 (by decide)).symm (cohomologyMap (evalLoop _ (constLoop b₀)) 5 z₅) := rfl
    change cohomologyMap (swapLoop _ b₀) 4
      ((σ.susp 4 (by decide)).symm (cohomologyMap (evalLoop _ (constLoop b₀)) 5 z₅)) = _
    rw [he₄_eq, hfactor]
    have hcmp_swap := LinearMap.congr_fun
      (cohomologyMap_comp (f := swapLoop _ b₀)
        (g := loopMap (loopMap (emPsiProdProj 3 1) b₀) (constLoop b₀)) 4)
      ((σ.susp 4 (by decide)).symm
        (cohomologyMap (evalLoop (MLoopSpace (emSpace 6) (b₀ 1)) (constLoop (b₀ 1))) 5
          ((σ.susp 5 (by decide)).symm
            (cohomologyMap (evalLoop (emSpace 6) (b₀ 1)) 6 (ι.ι 6)))))
    simp only [LinearMap.comp_apply] at hcmp_swap
    rw [← hcmp_swap, swapLoop_natural (emPsiProdProj 3 1) b₀,
      cohomologyMap_comp, LinearMap.comp_apply]
    congr 1
    exact swapLoop_fix_em6 S σ hS hσ ι (b₀ 1)
  let w : SingCohomology (psiLoopSpace S σ ι ψ × psiLoopSpace S σ ι ψ) 4 :=
    cohomologyMap (loopMul (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)) 4 x₄ -
      (cohomologyMap ContinuousMap.fst 4 x₄ + cohomologyMap ContinuousMap.snd 4 x₄)
  have hwL : cohomologyMap (psiLoopAxisLeft S σ ι ψ) 4 w = 0 := by
    dsimp only [w]
    rw [map_sub, map_add,
      ← LinearMap.comp_apply, ← cohomologyMap_comp,
      ← LinearMap.comp_apply, ← cohomologyMap_comp,
      ← LinearMap.comp_apply, ← cohomologyMap_comp]
    have h1 : cohomologyMap ((loopMul (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)).comp
        (psiLoopAxisLeft S σ ι ψ)) 4 x₄ = x₄ := by
      have hh := HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance
        (loopMul_axisLeft_homotopy (psiE3Base S σ ι ψ)) 4
      rw [show (loopMul (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)).comp (psiLoopAxisLeft S σ ι ψ) =
        (loopMul (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)).comp
          ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (constLoop (psiE3Base S σ ι ψ))))
        from rfl, hh, cohomologyMap_id, LinearMap.id_apply]
    have h2 : ContinuousMap.fst.comp (psiLoopAxisLeft S σ ι ψ) = ContinuousMap.id _ := by
      ext γ; rfl
    have h3 : ContinuousMap.snd.comp (psiLoopAxisLeft S σ ι ψ) =
        ContinuousMap.const _ (psiLoopBase S σ ι ψ) := by
      ext γ; rfl
    rw [h1, h2, h3, cohomologyMap_id, LinearMap.id_apply,
      cohomologyMap_const_eq_zero _ 4 (by decide) x₄, add_zero, sub_self]
  have hwR : cohomologyMap (psiLoopAxisRight S σ ι ψ) 4 w = 0 := by
    dsimp only [w]
    rw [map_sub, map_add,
      ← LinearMap.comp_apply, ← cohomologyMap_comp,
      ← LinearMap.comp_apply, ← cohomologyMap_comp,
      ← LinearMap.comp_apply, ← cohomologyMap_comp]
    have h1 : cohomologyMap ((loopMul (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)).comp
        (psiLoopAxisRight S σ ι ψ)) 4 x₄ = x₄ := by
      have hh := HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance
        (loopMul_axisRight_homotopy (psiE3Base S σ ι ψ)) 4
      rw [show (loopMul (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)).comp (psiLoopAxisRight S σ ι ψ) =
        (loopMul (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)).comp
          ((ContinuousMap.const _ (constLoop (psiE3Base S σ ι ψ))).prodMk (ContinuousMap.id _))
        from rfl, hh, cohomologyMap_id, LinearMap.id_apply]
    have h2 : ContinuousMap.fst.comp (psiLoopAxisRight S σ ι ψ) =
        ContinuousMap.const _ (psiLoopBase S σ ι ψ) := by
      ext γ; rfl
    have h3 : ContinuousMap.snd.comp (psiLoopAxisRight S σ ι ψ) = ContinuousMap.id _ := by
      ext γ; rfl
    rw [h1, h2, h3, cohomologyMap_id, LinearMap.id_apply,
      cohomologyMap_const_eq_zero _ 4 (by decide) x₄, zero_add, sub_self]
  obtain ⟨c, hc⟩ := psiLoopAxisKerSpan4 S σ hS hσ ι ψ w hwL hwR
  have hne : w ≠ 0 := sub_ne_zero.mpr (psiLoopFiberExtX4NonPrim S σ hS hσ ι ψ x₄ hx₄_fiber)
  have hc1 : c = 1 := by
    fin_cases c
    · exfalso; apply hne; rw [hc]; simp
    · rfl
  rw [hc1, one_smul] at hc
  exact ⟨x₄, hx₄_fiber, hc⟩

end
end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Basic
