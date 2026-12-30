import HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSplit
import HopfInvariantOne.Impl.SteenrodMilnor.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Eval.MilnorPairing
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Eval.CPAction

/-!
# `ℂP^∞` evaluation of the leading coefficient `a_{0,k}` (`M10M_SQFAM_COSET_SQUARING_CONG_ALG_EVAL`)

Proves `HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSplit.SquaringAlgDecompEval`:
for every `k ≥ 3`, `M : AdemRightMulMatrix k`, standard cycles `d₁ : StdCycle S α k` and
`d₂ : StdCycle S α (k + 1)`, and raw decomposition `raw : SquaringAlgDataRaw S α k hk M d₁ d₂`,
the leading coefficient `raw.a0k ∈ A_{3·2^k}` acts on `y^{3·2^{k-1}} ∈ H^{3·2^k}(ℂP^∞; ℤ₂)`
as `y^{3·2^k}`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Eval.Basic

open HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSplit
open HopfInvariantOne.Impl.SteenrodMilnor.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Eval.MilnorPairing
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Eval.CPAction

/-- Target declaration for `M10M_SQFAM_COSET_SQUARING_CONG_ALG_EVAL`. -/
theorem squaringAlgDecompEval : SquaringAlgDecompEval := by
  intro S α _hS hα k hk M d₁ d₂ raw CP hCP
  obtain ⟨P, hP⟩ := pairing_exists
  have hact := act_y_3pow_eq_milnor P hP hα hCP hk raw.a0k raw.ha0k
  rw [P_eta_a0k_eq_one P hP hk M d₁ d₂ raw, one_smul] at hact
  exact hact

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Eval.Basic
