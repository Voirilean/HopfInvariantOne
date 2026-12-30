import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4Split
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Span.KunnethAxisKer4
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Span.LoopLowCohom

/-!
# Degree-4 Axis-Kernel Spanning on `Ω E_3 × Ω E_3`

Proves `PsiLoopAxisKerSpan4` (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_EXT_X4_SPAN`) by
combining:
- `axisKerSpan4_of_low_cohom` (`KunnethAxisKer4.lean`): for any path-connected space `X` with
  `H^1(X; ℤ₂) = 0` and `H^2(X; ℤ₂) = ℤ₂ · u₂`, the kernel of both coordinate-axis restrictions
  in `H^4(X × X; ℤ₂)` is spanned by `π₁^*(u₂) ∪ π₂^*(u₂)` (with no finiteness needed in degrees `3, 4`).
- `LoopLowCohom.lean`: `Ω E_3` is `1`-connected (hence path-connected with `H^1(Ω E_3; ℤ₂) = 0`)
  and `H^2(Ω E_3; ℤ₂) = ℤ₂ · psiLoopU2`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Span.Basic

open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4Split
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Span

/-- Main target theorem (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_EXT_X4_SPAN`):
every class in `H^4(Ω E_3 × Ω E_3; ℤ₂)` vanishing on both coordinate axes is a `ℤ₂`-multiple
of `π₁^*(u₂) ∪ π₂^*(u₂)`. -/
theorem psiLoopAxisKerSpan4 : PsiLoopAxisKerSpan4 := by
  intro S σ hS hσ ι ψ w hL hR
  haveI : PathConnectedSpace (psiLoopSpace S σ ι ψ) :=
    psiLoopSpace_pathConnected S σ ι ψ
  exact axisKerSpan4_of_low_cohom (psiLoopBase S σ ι ψ)
    (psiLoopSpace_H1_subsingleton S σ ι ψ)
    (psiLoopU2 S σ ι ψ)
    (psiLoopSpace_H2_span S σ hS hσ ι ψ)
    w hL hR

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Span.Basic
