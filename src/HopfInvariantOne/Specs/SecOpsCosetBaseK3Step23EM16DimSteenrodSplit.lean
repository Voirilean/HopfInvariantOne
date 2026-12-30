import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.SteenrodSquares
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimTransgSplit

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimSteenrodSplit

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimTransgSplit

/-- Iterated Steenrod square application along a list of degrees `I`, applied from right to left:
`sqList S (a :: rest) q x = S.sq a (q + rest.sum) (sqList S rest q x)` (up to degree cast). -/
noncomputable def sqList (S : SteenrodSquareOperations) :
    (I : List ℕ) → ∀ {X : Type} [TopologicalSpace X] (q : ℕ),
      SingCohomology X q → SingCohomology X (q + I.sum)
  | [], _, _, q, x => cohomologyCast (Nat.add_zero q).symm x
  | a :: rest, _, _, q, x =>
      cohomologyCast (by simp only [List.sum_cons]; omega : (q + rest.sum) + a = q + (a :: rest).sum)
        (S.sq a (q + rest.sum) (sqList S rest q x))

/-- Subcard 1 (`M10M_STEP23_EM16_KUDO_SSS`): Existence of the contractible mod-2 Serre spectral
sequence for the path-loop fibration `emSpace n -> P(emSpace (n+1)) -> emSpace (n+1)` (`n ≥ 1`)
satisfying Kudo's transgression stability under Steenrod squares. -/
def EMPathLoopKudoSerreSS : Prop :=
  ∀ (S : SteenrodSquareOperations), SteenrodSquaresAxioms S →
    ∀ n : ℕ, 1 ≤ n →
      ∃ ss : ContractibleSerreSS (emSpace (n + 1)) (emSpace n),
        ∀ (q k : ℕ) (x : SingCohomology (emSpace n) q),
          IsTransgressive ss q x → IsTransgressive ss (q + k) (S.sq k q x)

/-- Subcard 2 (`M10M_STEP23_EM16_CARTAN_SQGEN`): Given `IsCartanPolyRing n` (`n ≥ 1`), the
polynomial generators of `H*(emSpace n; Z/2)` can be chosen as iterated Steenrod squares
`sqList S I n ι` of degree-`n` classes `ι ∈ H^n(emSpace n; Z/2)`. -/
def EMCartanPolySteenrodGen : Prop :=
  ∀ (S : SteenrodSquareOperations), SteenrodSquaresAxioms S →
    ∀ n : ℕ, 1 ≤ n →
      IsCartanPolyRing n →
      ∃ u : ∀ d : ℕ, Fin (cartanGenCount n d) → SingCohomology (emSpace n) d,
        (∀ k : ℕ, Function.Bijective (evalPolyRing u k)) ∧
        ∀ d (j : Fin (cartanGenCount n d)),
          ∃ (I : List ℕ) (h : n + I.sum = d) (ι : SingCohomology (emSpace n) n),
            u d j = cohomologyCast h (sqList S I n ι)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimSteenrodSplit
