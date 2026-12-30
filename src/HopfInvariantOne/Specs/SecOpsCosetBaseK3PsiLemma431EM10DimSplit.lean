import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSerreEMSpanSplit

/-!
# Split contract for `M10M_SQFAM_COSET_BASE_K3_PSI_L431_STABLE_SERRE_EMSPAN_DIM`

Reduces `Lemma431EM10DimBound` (`dim_{ℤ₂} H^{20}(K(ℤ₂, 10); ℤ₂) ≤ dim_{ℤ₂} A_{10}`) to the
Cartan–Serre simplicial cohomology bound `EMSimpCartanDimBound10` at `(n, k) = (10, 20)`,
discharging the combinatorial bijection `CartanMonomial 10 20 ≃ AdmissibleSeq 10` directly in
the parent reduction.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431EM10DimSplit

open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit

/-- Child (`M10M_SQFAM_COSET_BASE_K3_PSI_L431_STABLE_SERRE_EMSPAN_DIM_CARTAN`):
Cartan–Serre simplicial cohomology dimension upper bound for `emSimpSet 10` in degree 20. -/
def EMSimpCartanDimBound10 : Prop :=
  ∃ f : SimpCohomology (emSimpSet 10) 20 →ₗ[ZMod 2] (CartanMonomial 10 20 → ZMod 2),
    Function.Injective f

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431EM10DimSplit
