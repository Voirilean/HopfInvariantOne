import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.EilenbergZilber
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.AlgKunneth
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSpanSplit

/-!
# Mod-2 Künneth Cross-Product Spanning

Assembles the Eilenberg–Zilber chain homotopy equivalence (`EZ.EilenbergZilber`) and the
algebraic Künneth splitting theorem (`EZ.AlgKunneth`) to prove `KunnethSpanOfFiniteCohom`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSpanSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ

private lemma exists_toCohomologyClass {A : Type} [TopologicalSpace A] (n : ℕ)
    (x : SingCohomology A n) :
    ∃ φ : LinearMap.ker (coboundary A n), toCohomologyClass n φ = x := by
  cases n with
  | zero => exact ⟨x, rfl⟩
  | succ m =>
    refine Quotient.inductionOn' x ?_
    intro φ
    exact ⟨φ, rfl⟩

/-- Mod-2 Künneth cross-product spanning: if `H^p(X; ℤ₂)` is finite for all `p ≤ n`, then
the cross products span `H^n(X × Y; ℤ₂)`. -/
theorem kunnethSpanOfFiniteCohom : KunnethSpanOfFiniteCohom := by
  intro X Y _ _ n hfin
  rw [eq_top_iff]
  intro x _
  obtain ⟨φ, rfl⟩ := exists_toCohomologyClass n x
  obtain ⟨hcoc, hcohom⟩ := cohomologous_awPullback_ezMap n φ
  rw [hcohom]
  exact (mkChainSplit X).tensorCocycle_mem_crossProdSpan n hfin
    ((evalCochain n φ.1).comp (ezMap X Y n)) hcoc

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.Basic
