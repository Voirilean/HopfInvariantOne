import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Specs.SecOpsCosetSquaringSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.CPEval.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Basic

/-!
# Reduction of `M10M_SQFAM_COSET_SQUARING`

Combines the universal two-stage Postnikov squaring congruence (`UniversalCosetSquaringCongruence`,
Adams §§4.3, 4.5) with the `ℂP^∞` Steenrod-action and indeterminacy reduction
(`CPCosetSquaringEval`) to establish `UniversalCosetSquaringStep`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringSplit

theorem universalCosetSquaringStep : UniversalCosetSquaringStep := by
  intro S α σ hS hα hσ ι k hk d₁ d₂ u₁ u₂ CP hCP
  obtain ⟨hSq, hRed⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.CPEval.Basic.cpCosetSquaringEval
      S α hS hα k hk
  obtain ⟨a, ha, c, hc, ha_norm, hcong⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Basic.universalCosetSquaringCongruence
      S α σ hS hα hσ ι k hk d₁ d₂ u₁ u₂
  have hsq_y := hSq CP hCP
  have hcong_cp := hcong CP hCP
  rw [← hsq_y] at hcong_cp
  exact hRed d₁ d₂ CP hCP a ha c hc (ha_norm CP hCP)
    ((u₁.op).val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)))
    ((u₂.op).val (2 * 2 ^ (k + 1)) (cupPowEven CP.y (2 ^ (k + 1))))
    hcong_cp

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Basic
