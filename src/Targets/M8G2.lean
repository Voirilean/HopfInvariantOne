import HopfInvariantOne.Specs.SpanTwoBundle
import HopfInvariantOne.Impl.Chapter2Ext.SpanTwoH3

theorem verify_m8g2 (k : ℕ) (hk : 2 ≤ k) :
    HopfInvariantOne.Specs.SpanTwoBundle.H3KernelStatement k :=
  HopfInvariantOne.Impl.Chapter2Ext.SpanTwoH3.h3KernelStatement k hk
