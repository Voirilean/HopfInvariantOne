import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-!
# Split contracts for `M10M_SQFAM_SQ_UNIQUE_EM_HOMOTOPY`

Decomposes `EMSpaceHomotopyStatement` into its three independent conjuncts:
1. `EMSpacePathConnStatement`: path-connectedness of `emSpace n` for `n ≥ 1`;
2. `EMSpacePiVanishStatement`: homotopy uniqueness of maps `Sphere m → emSpace n` for `m ≠ n`;
3. `EMSpacePiNIsoStatement`: cohomological classification of maps `Sphere n → emSpace n`.
-/

namespace HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomSplit

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-- Conjunct 1: `emSpace n = |emSimpSet n|` is path-connected for every `n ≥ 1`. -/
def EMSpacePathConnStatement : Prop :=
  ∀ n : ℕ, 1 ≤ n → PathConnectedSpace (emSpace n)

/-- Conjunct 2: any two maps `Sphere m → emSpace n` are homotopic when `n ≥ 1` and `m ≠ n`. -/
def EMSpacePiVanishStatement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, m ≠ n →
    ∀ (f g : C(Sphere m, emSpace n)), ContinuousMap.Homotopic f g

/-- Conjunct 3: maps `Sphere n → emSpace n` with equal pullback of the fundamental class are homotopic. -/
def EMSpacePiNIsoStatement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ (ι : SingCohomology (emSpace n) n),
    geomRealUnitCohom (emSimpSet n) n ι = emFundSimpClass n →
    ∀ (f g : C(Sphere n, emSpace n)),
      cohomologyMap f n ι = cohomologyMap g n ι →
      ContinuousMap.Homotopic f g

end HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomSplit
