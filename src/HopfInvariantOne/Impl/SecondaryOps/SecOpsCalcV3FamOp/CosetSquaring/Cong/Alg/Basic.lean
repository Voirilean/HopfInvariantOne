import HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
import HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Matrix.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Eval.Basic

/-!
# Assembly of `M10M_SQFAM_COSET_SQUARING_CONG_ALG` (`SquaringAlgDecomp`)

Combines the three flat proof children:
1. `M10M_SQFAM_COSET_SQUARING_CONG_ALG_MATRIX`: `AdemRightMulMatrixExists`
2. `M10M_SQFAM_COSET_SQUARING_CONG_ALG_SPAN`: `SquaringAlgDecompSpan`
3. `M10M_SQFAM_COSET_SQUARING_CONG_ALG_EVAL`: `SquaringAlgDecompEval`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Basic

open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Matrix.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Eval.Basic

theorem squaringAlgDecomp : SquaringAlgDecomp := by
  intro S α hS hα k hk d₁ d₂
  obtain ⟨M⟩ := ademRightMulMatrixExists k hk
  obtain ⟨raw⟩ := squaringAlgDecompSpan S α hS hα k hk M d₁ d₂
  exact ⟨{
    M := M
    a0k := raw.a0k
    ha0k := raw.ha0k
    a0k' := raw.a0k'
    ha0k' := raw.ha0k'
    numAux := raw.numAux
    N := raw.N
    hN_range := raw.hN_range
    w := raw.w
    hw_deg := raw.hw_deg
    hw_cyc := raw.hw_cyc
    b := raw.b
    hb := raw.hb
    hdecomp := raw.hdecomp
    ha0k_cp := squaringAlgDecompEval S α hS hα k hk M d₁ d₂ raw
  }⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Basic
