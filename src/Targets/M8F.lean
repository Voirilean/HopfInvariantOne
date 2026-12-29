import HopfInvariantOne.Specs.Chapter2ExtBundles
import HopfInvariantOne.Impl.Chapter2Ext.SpanOne

theorem verify_m8f (k : ℕ) (hk : 2 ≤ k)
    (hB : HopfInvariantOne.Specs.Chapter2ExtBundles.Basic k) (hG : HopfInvariantOne.Specs.Chapter2ExtBundles.Grading k)
    (r : HopfInvariantOne.Specs.Chapter2ExtBundles.RepData k) :
    HopfInvariantOne.Specs.Chapter2ExtBundles.Span1Statement k r :=
  HopfInvariantOne.Impl.Chapter2Ext.SpanOne.span1 k hk hB hG r
