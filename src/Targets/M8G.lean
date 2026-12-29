import HopfInvariantOne.Specs.Chapter2ExtBundles
import HopfInvariantOne.Impl.Chapter2Ext.SpanTwo

theorem verify_m8g (k : ℕ) (hk : 2 ≤ k)
    (hB : HopfInvariantOne.Specs.Chapter2ExtBundles.Basic k) (hG : HopfInvariantOne.Specs.Chapter2ExtBundles.Grading k)
    (r : HopfInvariantOne.Specs.Chapter2ExtBundles.RepData k) :
    HopfInvariantOne.Specs.Chapter2ExtBundles.Span2Statement k r :=
  HopfInvariantOne.Impl.Chapter2Ext.SpanTwo.span2 k hk hB hG r
