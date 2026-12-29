import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Impl.AdamsConclusion.Main

theorem verify_m9_non_power_of_two :
    ∀ n : ℕ, 2 ≤ n → (∀ r : ℕ, n ≠ 2 ^ r) →
      ¬ HopfInvariantOne.Specs.HopfInvariantOneGoal.IsHSpace
        (HopfInvariantOne.Specs.HopfInvariantOneGoal.Sphere (n - 1)) :=
  HopfInvariantOne.Impl.AdamsConclusion.Main.no_hspace_non_power_of_two
