import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSerreEMSpanSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_SERRE_EMSPAN_DIM`

Reduces `Step23EM16DimBound` (`dim_{ℤ₂} H^{32}(K(ℤ₂, 16); ℤ₂) ≤ dim_{ℤ₂} A_{16}`) into two
flat, independent proof obligations reusing `CartanMonomial`:
1. `EMSimpCartanDimBound16`: Cartan–Serre simplicial cohomology dimension upper bound for
   `emSimpSet 16` in degree 32.
2. `CartanMonomial16Deg32Equiv`: finite combinatorial bijection between `CartanMonomial 16 32`
   and `AdmissibleSeq 16` (both of cardinality 12).
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_SERRE_EMSPAN_DIM_CARTAN`):
Cartan–Serre simplicial cohomology dimension upper bound for `emSimpSet 16` in degree 32. -/
def EMSimpCartanDimBound16 : Prop :=
  ∃ f : SimpCohomology (emSimpSet 16) 32 →ₗ[ZMod 2] (CartanMonomial 16 32 → ZMod 2),
    Function.Injective f

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_SERRE_EMSPAN_DIM_COMB`):
combinatorial bijection between Cartan degree-32 monomials on `K(ℤ₂, 16)`
and degree-16 admissible sequences in the mod 2 Steenrod algebra (`12 = 12`). -/
def CartanMonomial16Deg32Equiv : Prop :=
  Nonempty (CartanMonomial 16 32 ≃ AdmissibleSeq 16)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimSplit
