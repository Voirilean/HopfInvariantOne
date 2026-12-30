import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitSub
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitIso.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitSub
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitIso.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Triv.Basic

theorem psiLoopProdSplit : PsiLoopProdSplit := by
  intro S σ hS hσ ι ψ
  obtain ⟨x₀, α, hhomeo, hα, hu2_inl, hu2_inr, hx4, hfib_inr, hfib_inl⟩ :=
    psiLoopCounitTriv S σ hS hσ ι ψ
  have hcounit := counitFiberCohomIso (psiLoopG S σ ι ψ) (psiLoopGBase S σ ι ψ)
  refine ⟨x₀,
    (psiLoopHofibToLoop S σ ι ψ).comp
      ((counitLiftFiberMap (psiLoopG S σ ι ψ) (psiLoopGBase S σ ι ψ)).comp α),
    ?_, hu2_inl, hu2_inr, hx4, hfib_inr, hfib_inl⟩
  intro q
  have h1 :
      cohomologyMap
        ((psiLoopHofibToLoop S σ ι ψ).comp
          ((counitLiftFiberMap (psiLoopG S σ ι ψ) (psiLoopGBase S σ ι ψ)).comp α)) q =
      (cohomologyMap α q).comp
        ((cohomologyMap (counitLiftFiberMap (psiLoopG S σ ι ψ) (psiLoopGBase S σ ι ψ)) q).comp
          (cohomologyMap (psiLoopHofibToLoop S σ ι ψ) q)) := by
    rw [cohomologyMap_comp, cohomologyMap_comp]
    rfl
  rw [h1]
  exact (hα q).comp ((hcounit q).comp (hhomeo q))

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.Basic
