import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_OP_STABLE_PHI_EMDEG4`

Decomposes `StableEMDeg4Span` (Serre 1953, Theorem 2 in stable degree `m + 4`, `m ≥ 6`) into
three flat, independent proof obligations:
1. `EMSpaceSuspDeg4Inj`: Serre–Freudenthal suspension injectivity for `K(ℤ₂, n)` in degree
   `n + 5` for `n ≥ 4`.
2. `EMSpaceDeg4BaseDimBound`: base-degree dimension bound `dim_{ℤ₂} H^8(K(ℤ₂, 4); ℤ₂) ≤ 2`.
3. `Sq3Sq1NonzeroDeg4`: nonvanishing of `Sq^3 Sq^1` on some degree-4 cohomology class.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiEMDeg4Split

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_STABLE_PHI_EMDEG4_SUSP_INJ`):
Serre–Freudenthal suspension injectivity for `K(ℤ₂, n)` in degree `n + 5` (`n ≥ 4`). -/
def EMSpaceSuspDeg4Inj : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∃ ε : C(Suspension (emSpace n), emSpace (n + 1)),
      Function.Injective (cohomologyMap ε (n + 5))

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_STABLE_PHI_EMDEG4_BASE_DIM`):
Serre (1953) base-degree dimension bound `dim_{ℤ₂} H^8(K(ℤ₂, 4); ℤ₂) ≤ 2`. -/
def EMSpaceDeg4BaseDimBound : Prop :=
  ∃ f : SingCohomology (emSpace 4) 8 →ₗ[ZMod 2] (Fin 2 → ZMod 2),
    Function.Injective f

/-- Child 3 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_STABLE_PHI_EMDEG4_SQ3SQ1`):
Nonvanishing of `Sq^3 Sq^1` on some degree-4 mod 2 singular cohomology class. -/
def Sq3Sq1NonzeroDeg4 : Prop :=
  ∀ (S : SteenrodSquareOperations),
    SteenrodSquaresAxioms S →
    ∃ (X : Type) (_ : TopologicalSpace X) (x : SingCohomology X 4),
      S.sq 3 5 (S.sq 1 4 x) ≠ 0

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiEMDeg4Split
