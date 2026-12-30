import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSerreSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Serre.EMSpan.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSerreSplit

private lemma cohomologyCast_symm_cancel {X : Type} [TopologicalSpace X] {a b : ℕ}
    (h : a = b) (x : SingCohomology X b) :
    cohomologyCast h (cohomologyCast h.symm x) = x := by
  subst h
  rfl

theorem cosetSquaringStableSerreEMSpan : CosetSquaringStableSerreEMSpan := by
  intro S α _σ hS hα _hσ ι k hk z
  have hpow : 16 ≤ 2 ^ (k + 1) := by
    have h1 : 4 ≤ k + 1 := by omega
    calc
      16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) h1
  have hq : 1 ≤ 2 ^ (k + 2) := Nat.one_le_two_pow
  have hqm : 2 ^ (k + 2) + 2 ≤ 3 * 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    omega
  have hdeg : 3 * 2 ^ (k + 1) + 2 ^ (k + 2) = 5 * 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    ring
  rcases HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Basic.stableEMSpan
      S α hS hα ι (2 ^ (k + 2)) (3 * 2 ^ (k + 1)) hq hqm (cohomologyCast hdeg.symm z) with
    ⟨⟨c, hc⟩, hz⟩
  refine ⟨c, hc, ?_⟩
  rw [← hz, cohomologyCast_symm_cancel]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Serre.EMSpan.Basic
