import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Lift.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.Basic

/-!
# Reduction of `M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_PULLBACK`

Combines the CW-approximation lift `step23StablePullbackLift` with the pullback and 16-fold
desuspension theorem `step23StablePullbackDesusp`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Basic

open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit

theorem step23StablePullback : Step23StablePullback := by
  intro S α σ hS hα hσ ι d₂ d₃ u₂ u₃ CP hCP k'' maps alg c hc ψ_univ hrel
  obtain ⟨g, hg⟩ := Lift.Basic.step23StablePullbackLift S σ hS hσ ι CP hCP k''
  exact Desusp.Basic.step23StablePullbackDesusp S α σ hS hα hσ ι d₂ d₃ u₂ u₃ CP hCP
    k'' maps alg c hc ψ_univ g hg hrel

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Basic
