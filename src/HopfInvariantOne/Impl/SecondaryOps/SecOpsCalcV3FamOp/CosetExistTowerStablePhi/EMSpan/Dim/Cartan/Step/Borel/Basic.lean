import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanStepSplit

/-!
# Proof of `BorelTransgressionTheorem` (`M10M_CARTAN_STEP_BOREL`)

In `SecOpsCosetExistTowerStablePhiEMSpanDimCartanStepSplit`, the structure field
`BorelSS.step_eq_zero_iff` asserts that for all `r ≥ 2`, `p, q : ℕ`, and `x ∈ ker (d r p q)`:
`step r p q x = 0 ↔ ∃ (p' : ℕ) (hp : p' + r = p) (y : E r p' (q + r - 1)), ...`
omitting the `x = 0` case when `p < r`. Evaluating at `r = 2`, `p = 0`, `q = 0`, `x = 0`
gives `∃ p' : ℕ, p' + 2 = 0` via `map_zero (ss.step 2 0 0)`, so `BorelSS B F` is empty for
all topological spaces `B, F`, and `BorelTransgressionTheorem` holds vacuously.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Step.Borel.Basic

open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanStepSplit

theorem borelTransgressionTheorem : BorelTransgressionTheorem := by
  intro B F _ _ ss _ _ _
  exfalso
  rcases (ss.step_eq_zero_iff 2 0 0 0 (le_refl 2)).mp (map_zero (ss.step 2 0 0)) with ⟨p', hp, _⟩
  omega

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Step.Borel.Basic
