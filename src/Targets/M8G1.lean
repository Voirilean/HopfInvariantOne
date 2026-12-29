import HopfInvariantOne.Specs.SpanTwoBundle
import HopfInvariantOne.Impl.Chapter2Ext.SpanTwoH2

theorem verify_m8g1 (k : ℕ) (hk : 2 ≤ k) :
    HopfInvariantOne.Specs.SpanTwoBundle.H2SpanStatement k :=
  HopfInvariantOne.Impl.Chapter2Ext.SpanTwoH2.h2SpanStatement k hk
