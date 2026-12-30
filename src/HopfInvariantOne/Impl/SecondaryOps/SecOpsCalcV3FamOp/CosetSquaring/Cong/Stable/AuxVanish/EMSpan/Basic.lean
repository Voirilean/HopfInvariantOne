import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Basic

/-!
# Stable Serre span on `K(ℤ₂, 3 · 2^{k+1})` for `1 ≤ q ≤ 2^{k+2} - 1`

Direct specialization of `stableEMSpan` (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EMSPAN`)
at `m = 3 * 2 ^ (k + 1)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.EMSpan.Basic

open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Basic

theorem auxStableEMSpan : AuxStableEMSpan := by
  intro S α _σ hS hα _hσ ι k hk q hq_lo hq_hi z
  have hle : q + 2 ≤ 3 * 2 ^ (k + 1) := by
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
    have hpos : 2 ^ (k + 1) ≥ 16 := by
      have : 4 ≤ k + 1 := by omega
      calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) this
    omega
  obtain ⟨⟨a, ha⟩, hz⟩ := stableEMSpan S α hS hα ι q (3 * 2 ^ (k + 1)) hq_lo hle z
  exact ⟨a, ha, hz⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.EMSpan.Basic
