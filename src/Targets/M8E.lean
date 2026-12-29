import HopfInvariantOne.Specs.Chapter2ExtBundles
import HopfInvariantOne.Impl.Chapter2Ext.Representatives

theorem verify_m8e (k : ℕ) (hk : 2 ≤ k)
    (hB : HopfInvariantOne.Specs.Chapter2ExtBundles.Basic k) (hG : HopfInvariantOne.Specs.Chapter2ExtBundles.Grading k)
    (hNP : HopfInvariantOne.Specs.Chapter2ExtBundles.NullPairData k) (hNT : HopfInvariantOne.Specs.Chapter2ExtBundles.NullTripleData k) :
    Nonempty (HopfInvariantOne.Specs.Chapter2ExtBundles.RepData k) :=
  HopfInvariantOne.Impl.Chapter2Ext.Representatives.representatives k hk hB hG hNP hNT
