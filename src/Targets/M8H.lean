import HopfInvariantOne.Specs.Chapter2ExtBundles
import HopfInvariantOne.Impl.Chapter2Ext.Independence

theorem verify_m8h (k : ℕ) (hk : 2 ≤ k)
    (hB : HopfInvariantOne.Specs.Chapter2ExtBundles.Basic k) (hG : HopfInvariantOne.Specs.Chapter2ExtBundles.Grading k)
    (r : HopfInvariantOne.Specs.Chapter2ExtBundles.RepData k) :
    HopfInvariantOne.Specs.Chapter2ExtBundles.IndependenceStatement k r :=
  HopfInvariantOne.Impl.Chapter2Ext.Independence.indep k hk hB hG r
