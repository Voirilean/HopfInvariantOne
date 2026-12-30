import HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSplit
import HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSpanSplit
import HopfInvariantOne.Impl.SteenrodMilnor.Main
import HopfInvariantOne.Impl.Chapter2Ext.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Section.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Cobar.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Induct.Basic

/-!
# Assembly of `M10M_SQFAM_COSET_SQUARING_CONG_ALG_SPAN` (`SquaringAlgDecompSpan`)

Combines the three flat proof children:
1. `M10M_SQFAM_COSET_SQUARING_CONG_ALG_SPAN_SECTION`: `BarToC0SectionExists`
2. `M10M_SQFAM_COSET_SQUARING_CONG_ALG_SPAN_COBAR`: `KerC0FunctionalVanishing`
3. `M10M_SQFAM_COSET_SQUARING_CONG_ALG_SPAN_INDUCT`: `SquaringAlgSpanFromVanishing`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Basic

open HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSpanSplit
open HopfInvariantOne.Impl.SteenrodMilnor.Main
open HopfInvariantOne.Impl.Chapter2Ext.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Section.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Cobar.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Induct.Basic

theorem squaringAlgDecompSpan : SquaringAlgDecompSpan := by
  intro S α hS hα k hk M d₁ d₂
  obtain ⟨P, hP⟩ := pairing_exists
  obtain ⟨sec⟩ := barToC0SectionExists k hk M P hP
  have h262 := theorem262 (k + 1) (by omega)
  have hvan := kerC0FunctionalVanishing S α hS hα k hk M P hP sec h262 d₁
  exact squaringAlgSpanFromVanishing S α hS hα k hk M d₁ d₂ hvan

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Basic
