import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathTrans
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Prim.Basic

/-!
# Primitive Fiber-Extension Class `x₅ ∈ H^5(Ω E_3; ℤ₂)` (Adams Addendum §4.4)

Proves `PsiLoopFiberExtX5Exists`: for the universal `Ψ`-space `E_3` over `K(ℤ₂, 3)`,
the top fiber class `v₂ ∈ H^6(F_3; ℤ₂)` lifts along `i_3^*` to `y₆ ∈ H^6(E_3; ℤ₂)`
because `k_3^*(pr₂^*(ι_7)) = Sq^4(ι_3) = 0` by Steenrod instability (`3 < 4`).
Applying the cohomology suspension `x₅ = σ⁻¹(ev*(y₆)) ∈ H^5(Ω E_3; ℤ₂)` yields a
primitive class (by `loopSuspPrimitive`) whose restriction along `Ω i_3` is `e₅`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X5.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Prim.Basic

private lemma evalLoop_comp_suspMap_loopMap
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x₀ : X) :
    (evalLoop Y (f x₀)).comp (suspMap (loopMap f x₀)) = f.comp (evalLoop X x₀) := by
  ext z
  induction z using Quot.ind with
  | _ p =>
      rcases p with ⟨γ, t⟩
      simp only [ContinuousMap.comp_apply, evalLoop, suspMap, loopMap, ContinuousMap.coe_mk]

/-- Existence of the primitive fiber-extension class `x₅ ∈ H^5(Ω E_3; ℤ₂)` restricting to `e₅`. -/
theorem psiLoopFiberExtX5Exists : PsiLoopFiberExtX5Exists := by
  intro S σ hS hσ ι ψ
  let U := ψ.univ 3 (by decide)
  let k := U.kMap
  let x₀ := emBasepoint 3
  let b₀ := k x₀
  let z : SingCohomology (∀ j : Fin 3, emSpace (3 + psiDeg j)) (6 + 1) :=
    cohomologyMap (emPsiProdProj 3 2) 7 (ι.ι 7)
  have hkz : cohomologyMap k (6 + 1) z = 0 := by
    change cohomologyMap U.kMap (3 + psiDeg 2)
      (cohomologyMap (emPsiProdProj 3 2) (3 + psiDeg 2) (ι.ι (3 + psiDeg 2))) = 0
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, U.hkMap 2]
    exact hS.sq_instability 4 (ι.ι 3) (by decide : 3 < 4)
  obtain ⟨y₆, hy₆⟩ := exact_fiber_of_evalSuspLoop S σ hS hσ k x₀ (q := 6) (by decide) z hkz
  have hy₆_fiber :
      cohomologyMap (homotopyFiberIncl k x₀) 6 y₆ =
        psiLoopClass S σ ι 3 (by decide) b₀ 2 := by
    rw [hy₆]
    change (σ.susp 6 (by decide)).symm
        (cohomologyMap (evalLoop _ b₀) 7 (cohomologyMap (emPsiProdProj 3 2) 7 (ι.ι 7))) =
      (σ.susp 6 (by decide)).symm
        (cohomologyCast rfl (cohomologyMap ((emPsiProdProj 3 2).comp (evalLoop _ b₀)) 7 (ι.ι 7)))
    simp only [cohomologyCast, LinearEquiv.refl_apply]
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
  let x₅ : SingCohomology (psiLoopSpace S σ ι ψ) 5 :=
    (σ.susp 5 (by decide)).symm
      (cohomologyMap (evalLoop (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)) 6 y₆)
  refine ⟨x₅, ?_, ?_⟩
  · apply (σ.susp 5 (by decide)).injective
    have hnat := hσ.natural (psiOmegaFiberIncl S σ ι ψ) 5 (by decide) x₅
    rw [hnat]
    have hx₅_apply :
        σ.susp 5 (by decide) x₅ =
          cohomologyMap (evalLoop (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)) 6 y₆ :=
      (σ.susp 5 (by decide)).apply_symm_apply _
    rw [hx₅_apply, ← LinearMap.comp_apply, ← cohomologyMap_comp]
    have hmap :
        (evalLoop (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)).comp
            (suspMap (psiOmegaFiberIncl S σ ι ψ)) =
          (homotopyFiberIncl k x₀).comp
            (evalLoop (psiFiber3 S σ ι ψ) (psiFiber3Base S σ ι ψ)) :=
      evalLoop_comp_suspMap_loopMap (homotopyFiberIncl k x₀) (psiFiber3Base S σ ι ψ)
    rw [hmap, cohomologyMap_comp, LinearMap.comp_apply, hy₆_fiber]
    symm
    change σ.susp 5 (by decide) ((σ.susp 5 (by decide)).symm _) = _
    rw [(σ.susp 5 (by decide)).apply_symm_apply]
    rfl
  · exact loopSuspPrimitive S σ hS hσ (psiE3Base S σ ι ψ) 5 (by decide) y₆

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X5.Basic
