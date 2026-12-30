import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X5.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Basic

/-!
# Parent reduction for `M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_EXT`

Assembles `PsiLoopFiberExtExists` directly from its two flat independent sub-cards:
- `PsiLoopFiberExtX5Exists` (`x₅ ∈ H^5(ΩE_3; ℤ₂)` primitive, restricting to `e₅`)
- `PsiLoopFiberExtX4Exists` (`x₄ ∈ H^4(ΩE_3; ℤ₂)` restricting to `e₄` with coproduct `u₂ ⊗ u₂`)
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.Basic

open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtSplit

/-- Main target theorem (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_EXT`). -/
theorem psiLoopFiberExtExists : PsiLoopFiberExtExists := by
  intro S σ hS hσ ι ψ
  obtain ⟨x₄, hx₄_fiber, hx₄_coprod⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Basic.psiLoopFiberExtX4Exists
      S σ hS hσ ι ψ
  obtain ⟨x₅, hx₅_fiber, hx₅_prim⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X5.Basic.psiLoopFiberExtX5Exists
      S σ hS hσ ι ψ
  exact ⟨{
    x₄ := x₄
    x₅ := x₅
    hx₄_fiber := hx₄_fiber
    hx₅_fiber := hx₅_fiber
    hx₄_coprod := hx₄_coprod
    hx₅_prim := hx₅_prim
  }⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.Basic
