import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeLoopSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathTrans
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.Cohom.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj.Basic

/-!
# Proof-carrying reduction for `M10M_BROWDER_X4_NONPRIM_H4SPAN_E2PRIME_LOOP`

Combines `PsiE2PrimeLowCohomAndSq`, `PsiE2PrimeCWKillH3`, and `PathPullbackRelSurj5`
with `PathTrans.connectingMap_pathSpace_eq_ev1` to deduce `PsiE2PrimeEvalLoopSurj4`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeLoopSplit
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans

theorem psiE2PrimeEvalLoopSurj4 : PsiE2PrimeEvalLoopSurj4 := by
  intro S σ hS hσ ι ψ c
  obtain ⟨hconn, hspan3, hsq⟩ :=
    Cohom.Basic.psiE2PrimeLowCohomAndSq S σ hS hσ ι ψ
  have hkill := CWExt.Basic.psiE2PrimeCWKillH3 S σ hS hσ ι ψ
  have hsurj := CWSurj.Basic.pathPullbackRelSurj5
    (psiE2PrimeBase S σ ι ψ) (psiE2PrimeU3 S σ ι ψ) hconn hspan3 hsq hkill
  let E := psiE2Prime S σ ι ψ
  let e₀ := psiE2PrimeBase S σ ι ψ
  let P := HomotopyFiber (ContinuousMap.id E) e₀
  let p_P := homotopyFiberProj (ContinuousMap.id E) e₀
  let fLoop : C(↥(p_P ⁻¹' {e₀}), HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace E e₀) :=
    pathFiberHomeoLoop E e₀
  let gLoop : C(HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace E e₀, ↥(p_P ⁻¹' {e₀})) :=
    (pathFiberHomeoLoop E e₀).symm
  have hfLoop_inj : Function.Injective (cohomologyMap fLoop 4) := by
    intro u v huv
    have hcomp : fLoop.comp gLoop = ContinuousMap.id _ := by
      ext γ; exact (pathFiberHomeoLoop E e₀).apply_symm_apply γ
    have hu := LinearMap.congr_fun (cohomologyMap_comp (f := gLoop) (g := fLoop) 4) u
    have hv := LinearMap.congr_fun (cohomologyMap_comp (f := gLoop) (g := fLoop) 4) v
    simp only [LinearMap.comp_apply] at hu hv
    have h1 := congrArg (cohomologyMap gLoop 4) huv
    rw [← hu, ← hv, hcomp, cohomologyMap_id, LinearMap.id_apply, LinearMap.id_apply] at h1
    exact h1
  let y := connectingMap P (p_P ⁻¹' {e₀}) 4 (cohomologyMap fLoop 4 c)
  obtain ⟨z_rel, hz_rel⟩ := hsurj y
  refine ⟨relToAbsMap E ({e₀} : Set E) 5 z_rel, ?_⟩
  have heq := connectingMap_pathSpace_eq_ev1 S σ hS hσ e₀ (q := 4) (by decide) z_rel
  have hleft_inj : Function.Injective
      ((connectingMap P (p_P ⁻¹' {e₀}) 4).comp (cohomologyMap fLoop 4)) :=
    (connectingMap_pathSpace_bijective E e₀ 4 (by decide)).1.comp hfLoop_inj
  exact hleft_inj (heq.symm.trans hz_rel)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.Basic
