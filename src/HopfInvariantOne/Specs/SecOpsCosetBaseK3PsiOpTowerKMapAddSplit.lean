import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP_ADD`

Decomposes `KMapBaseAddExistsK2` into two flat, independent obligations:
1. `EMSpaceHAddExists` (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP_ADD_EMADD`):
   continuous H-space addition on `emSpace q` for `q ≥ 1` realizing addition on `ι_q`.
2. `EMProdMapHomotopicOfCohom` (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP_ADD_HTPY`):
   cohomological homotopy uniqueness for maps `emSpace m × emSpace m → emSpace q` (`m, q ≥ 1`).
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapAddSplit

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP_ADD_EMADD`):
continuous H-space addition on `emSpace q` (`q ≥ 1`) realizing `pr₁^*(ι_q) + pr₂^*(ι_q)`. -/
def EMSpaceHAddExists : Prop :=
  ∀ (ι : EMFundClasses) (q : ℕ), 1 ≤ q →
    ∃ add : C(emSpace q × emSpace q, emSpace q),
      cohomologyMap add q (ι.ι q) =
        cohomologyMap ContinuousMap.fst q (ι.ι q) +
          cohomologyMap ContinuousMap.snd q (ι.ι q)

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP_ADD_HTPY`):
cohomological homotopy uniqueness for maps `emSpace m × emSpace m → emSpace q` (`m, q ≥ 1`). -/
def EMProdMapHomotopicOfCohom : Prop :=
  ∀ (ι : EMFundClasses) (m q : ℕ), 1 ≤ m → 1 ≤ q →
    ∀ (f₁ f₂ : C(emSpace m × emSpace m, emSpace q)),
      cohomologyMap f₁ q (ι.ι q) = cohomologyMap f₂ q (ι.ι q) →
      ContinuousMap.Homotopic f₁ f₂

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapAddSplit
