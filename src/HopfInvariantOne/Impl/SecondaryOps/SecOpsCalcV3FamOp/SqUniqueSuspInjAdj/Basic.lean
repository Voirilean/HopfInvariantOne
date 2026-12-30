import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.AdjWeakEquiv

/-!
# Adjoint Whitehead Injectivity for `M10M_SQFAM_SQ_UNIQUE_SUSP_INJ_ADJ`

Proves `coneToPathRelInj : ConeToPathRelInj` by combining:
- `coneToPath_relCohomologyMap_injective_of_adjMap_injective` (pair-LES reduction to `adjMap^*`),
- `pathConnectedSpace_pathFiber_of_pi1_trivial` (path-connectedness of `PathFiber`),
- `adjMap_cohomology_injective` (mapping-cylinder pair-compression / Whitehead injectivity of `adjMap^*`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

/-- Adjoint Whitehead cohomology injectivity for `coneToPath`. -/
theorem coneToPathRelInj : ConeToPathRelInj := by
  intro M n hn x₀ ε hε q hq
  letI : TopologicalSpace (M.K n) := M.top n
  letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
  haveI : PathConnectedSpace
      (PathFiber (M.K (n + 1)) (ε (suspSouth x₀)) (ε (suspNorth x₀))) :=
    pathConnectedSpace_pathFiber_of_pi1_trivial
      (ε (suspSouth x₀)) (ε (suspNorth x₀))
      ⟨adjMap ε x₀ x₀⟩
      (M.pi_vanish (n + 1) (by omega) 1 (by omega))
  exact coneToPath_relCohomologyMap_injective_of_adjMap_injective x₀ ε
    (fun r hr => adjMap_cohomology_injective M n hn x₀ ε hε r hr)
    q hq

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.Basic
