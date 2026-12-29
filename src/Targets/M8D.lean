import HopfInvariantOne.Specs.Chapter2ExtBundles
import HopfInvariantOne.Impl.Chapter2Ext.NullTriple

theorem verify_m8d (k : ℕ) (hk : 2 ≤ k) :
    Nonempty (HopfInvariantOne.Specs.Chapter2ExtBundles.NullTripleData k) :=
  HopfInvariantOne.Impl.Chapter2Ext.NullTriple.exists_triple k hk
