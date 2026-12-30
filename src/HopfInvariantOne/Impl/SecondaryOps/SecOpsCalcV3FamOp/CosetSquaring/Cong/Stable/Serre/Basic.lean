import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSerreSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Serre.Lift.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Serre.Ker.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Serre.EMSpan.Basic

/-!
# Stable Serre Lifting and Primary Factorization on `E''` (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_SERRE`)

Reduces `CosetSquaringStableSerre` to three independent flat sub-obligations:
1. `CosetSquaringStableSerreLift` (cycle lifting on `E''` for `2 ≤ N ≤ 2^{k+2}`),
2. `CosetSquaringStableSerreKer` (`ker(i''^*) ⊆ im(p''^*)` in degree `5 · 2^{k+1}`),
3. `CosetSquaringStableSerreEMSpan` (`H^{5·2^{k+1}}(K(ℤ₂, 3·2^{k+1})) = A_{2^{k+2}} · ι`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Serre.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSerreSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Serre.Lift.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Serre.Ker.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Serre.EMSpan.Basic

theorem cosetSquaringStableSerre : CosetSquaringStableSerre := by
  intro S α σ hS hα hσ ι k hk k''
  refine ⟨?_, ?_⟩
  · exact fun N hN_lo hN_hi w hw_deg hrel =>
      cosetSquaringStableSerreLift S α σ hS hα hσ ι k hk k'' N hN_lo hN_hi w hw_deg hrel
  · intro D hD
    obtain ⟨z, rfl⟩ := cosetSquaringStableSerreKer S α σ hS hα hσ ι k hk k'' D hD
    obtain ⟨c, hc, rfl⟩ := cosetSquaringStableSerreEMSpan S α σ hS hα hσ ι k hk z
    exact ⟨c, hc, rfl⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Serre.Basic
