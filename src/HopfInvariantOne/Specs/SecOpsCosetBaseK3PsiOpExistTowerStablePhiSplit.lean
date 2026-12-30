import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_OP_EXIST_TOWER_STABLE_PHI`

Decomposes `StablePhiPsiExists` (stable-range `m ≥ 6` universal classes `φ_m` for Adams's
degree-4 secondary operation `Ψ`) into two independent, flat proof obligations:
1. `StableSerreLiftPsi`: existence of `φ_m ∈ H^{m+4}(E_m; ℤ₂)` restricting on the fiber `F_m` to
   `∑ i : Fin 3, Sq^{psiCoefDeg i}(psiLoopClass m i)`.
2. `StableEMDeg4SpanPsi`: for `m ≥ 6`, every class in `H^{m+4}(emSpace m; ℤ₂)` lies in
   `indeterminacyPsi S m`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerStablePhiSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerSplit

private lemma one_le_of_six_le {m : ℕ} (hm : 6 ≤ m) : 1 ≤ m := by omega

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_EXIST_TOWER_STABLE_PHI_LIFT`): for any geometric
tower `T : KMapTowerPsi` and `m ≥ 6`, there exists `φ_m ∈ H^{m+4}(E_m; ℤ₂)` restricting on the
fiber `F_m` to `∑ i : Fin 3, Sq^{psiCoefDeg i}(psiLoopClass m i)`. -/
def StableSerreLiftPsi : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (T : KMapTowerPsi S σ ι) (m : ℕ) (hm : 6 ≤ m),
      ∃ φ : SingCohomology
          (HomotopyFiber (T.kMap m (one_le_of_six_le hm))
            ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)))
          (m + 4),
        cohomologyMap (homotopyFiberIncl (T.kMap m (one_le_of_six_le hm)) (emBasepoint m))
            (m + 4) φ =
          ∑ i : Fin 3,
            cohomologyCast
              (by
                have hsum := psiDeg_add_psiCoefDeg i
                have hpos := psiDeg_pos i
                omega : (m + psiDeg i - 1) + psiCoefDeg i = m + 4)
              (S.sq (psiCoefDeg i) (m + psiDeg i - 1)
                (psiLoopClass S σ ι m (one_le_of_six_le hm)
                  ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)) i))

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_EXIST_TOWER_STABLE_PHI_EMDEG4`): for `m ≥ 6`,
every class in `H^{m+4}(emSpace m; ℤ₂)` lies in `indeterminacyPsi S m`. -/
def StableEMDeg4SpanPsi : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (_ι : EMFundClasses) (m : ℕ) (_hm : 6 ≤ m)
      (w : SingCohomology (emSpace m) (m + 4)),
      w ∈ indeterminacyPsi S m

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerStablePhiSplit
