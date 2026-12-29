import HopfInvariantOne.Specs.Chapter2ExtBundles
import HopfInvariantOne.Impl.Chapter2Ext.NullPair

theorem verify_m8c (k : ℕ) (hk : 2 ≤ k) :
    Nonempty (HopfInvariantOne.Specs.Chapter2ExtBundles.NullPairData k) :=
  HopfInvariantOne.Impl.Chapter2Ext.NullPair.exists_pair k hk
