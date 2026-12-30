import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomSplit

/-!
# Split contracts for `M10M_SQFAM_EM_HOM_VANISH`

Decomposes `EMSpacePiVanishStatement` (`m ≠ n`) into the two nontrivial dimension regimes
(with `m = 0` handled directly from `PathConnectedSpace (emSpace n)`):
1. `EMSpacePiVanishLowStatement`: `1 ≤ m < n` (below the fundamental dimension `n`);
2. `EMSpacePiVanishHighStatement`: `n < m` (above the fundamental dimension `n`).
-/

namespace HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomVanishSplit

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-- Low-dimensional regime (`1 ≤ m < n`): any two maps `Sphere m → emSpace n` are homotopic. -/
def EMSpacePiVanishLowStatement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 1 ≤ m → m < n →
    ∀ (f g : C(Sphere m, emSpace n)), ContinuousMap.Homotopic f g

/-- High-dimensional regime (`n < m`): any two maps `Sphere m → emSpace n` are homotopic. -/
def EMSpacePiVanishHighStatement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, n < m →
    ∀ (f g : C(Sphere m, emSpace n)), ContinuousMap.Homotopic f g

end HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomVanishSplit
