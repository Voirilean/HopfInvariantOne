import HopfInvariantOne.Specs.Chapter2ExtBundles
import HopfInvariantOne.Impl.Chapter2Ext.Basic

theorem verify_m8a (k : ℕ) (hk : 2 ≤ k) :
    HopfInvariantOne.Specs.Chapter2ExtBundles.Basic k :=
  HopfInvariantOne.Impl.Chapter2Ext.Basic.basic k hk
