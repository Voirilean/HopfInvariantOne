import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit

/-!
# Split contracts for `M10M_STEP23_EM16_BOREL_TRANSG`

Decomposes `EMPathLoopSimpleTransgressive` into two independent obligations:
1. `PolyToBinarySimpleSystem` (`M10M_STEP23_EM16_BOREL_BINPOW`): purely algebraic binary-power
   conversion from a polynomial generator family `u` (with counts `c`, `c 0 = 0`) to a simple
   system of generators `g` (with counts `d ↦ cartanStep c (d + 1)`) consisting of `2^r`-th
   cup powers of `u`.
2. `EMPathLoopTransgressivePoly` (`M10M_STEP23_EM16_BOREL_STEENROD`): existence of a path-loop
   `ContractibleSerreSS (emSpace (n + 1)) (emSpace n)` and a Cartan polynomial generator family
   for `emSpace n` whose `2^r`-th cup powers are all transgressive.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimTransgSplit

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit

/-- Child 1 (`M10M_STEP23_EM16_BOREL_BINPOW`):
Every mod 2 polynomial cohomology ring on generators `u` (degree counts `c`, `c 0 = 0`)
has a simple system of generators `g` (degree counts `d ↦ cartanStep c (d + 1)`) consisting
of `2^r`-th cup powers of `u`. -/
def PolyToBinarySimpleSystem : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (c : ℕ → ℕ),
    c 0 = 0 →
    ∀ (u : ∀ d : ℕ, Fin (c d) → SingCohomology X d),
      (∀ k : ℕ, Function.Bijective (evalPolyRing u k)) →
      ∃ g : ∀ d : ℕ, Fin (cartanStep c (d + 1)) → SingCohomology X d,
        IsSimpleSystem g ∧
        ∀ d (i : Fin (cartanStep c (d + 1))),
          ∃ (r d' : ℕ) (h : 2 ^ r * d' = d) (j : Fin (c d')),
            g d i = cohomologyCast h (cupPow (u d' j) (2 ^ r))

/-- Child 2 (`M10M_STEP23_EM16_BOREL_STEENROD`):
For `n ≥ 1`, assuming `IsCartanPolyRing n`, there exist a contractible Serre spectral sequence
for `(emSpace (n + 1), emSpace n)` and a Cartan polynomial generator family `u` for `emSpace n`
whose `2^r`-th cup powers are all transgressive. -/
def EMPathLoopTransgressivePoly : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    IsCartanPolyRing n →
    ∃ (ss : ContractibleSerreSS (emSpace (n + 1)) (emSpace n))
      (u : ∀ d : ℕ, Fin (cartanGenCount n d) → SingCohomology (emSpace n) d),
      (∀ k : ℕ, Function.Bijective (evalPolyRing u k)) ∧
      ∀ d (j : Fin (cartanGenCount n d)) (r : ℕ),
        IsTransgressive ss (2 ^ r * d) (cupPow (u d j) (2 ^ r))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimTransgSplit
