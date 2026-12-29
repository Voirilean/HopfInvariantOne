import HopfInvariantOne.Specs.Chapter2ExtBundles
import HopfInvariantOne.Impl.Chapter2Ext.Grading

theorem verify_m8b (k : ℕ) (hk : 2 ≤ k) :
    HopfInvariantOne.Specs.Chapter2ExtBundles.Grading k :=
  HopfInvariantOne.Impl.Chapter2Ext.Grading.grading k hk
