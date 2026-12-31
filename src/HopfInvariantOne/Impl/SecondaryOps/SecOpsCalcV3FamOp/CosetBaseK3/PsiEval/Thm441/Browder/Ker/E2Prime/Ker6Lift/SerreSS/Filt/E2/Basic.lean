import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.E2Span

/-!
# Canonical `E_2` Witness for `emPathPullbackDGA φ`

Assembles `emPathPullbackE2Witness : EMPathPullbackE2Witness` from the base-edge, fiber-edge,
and `E_2` tensor-spanning results proved in `BaseEdge`, `FiberEdge`, and `E2Span`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.Basic

open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2

/-- Canonical `FibrationE2Witness` for the simplicial EM path-pullback skeletal DGA. -/
theorem emPathPullbackE2Witness : EMPathPullbackE2Witness := by
  intro φ hφ0
  refine ⟨{
    e2Base := pullbackE2Base φ
    e2Fiber := pullbackE2Fiber φ hφ0
    e2Base_inj := pullbackE2Base_inj φ
    e2Base_mul := pullbackE2Base_mul φ
    e2Fiber_mul := pullbackE2Fiber_mul φ hφ0
    e2_span := pullbackE2_span φ hφ0
    cohomIso := pullbackCohomIso φ
    ker_incl_mem_filt1 := pullback_ker_incl_mem_filt1 φ hφ0
    filt_top_mem_im_proj := pullback_filt_top_mem_im_proj φ
  }, ⟨pullbackE2Base_canon φ, pullbackE2Fiber_canon φ hφ0⟩⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.E2.Basic
