import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_OP_EXIST`

Decomposes `UniversalPsiOpExists` (Adams §§3.3–3.6 / §4.3 for `Ψ` associated with
`Sq^4 Sq^1 + Sq^2 Sq^3 + Sq^1 Sq^4 = 0`) into two flat, independent proof obligations:
1. `UniversalPsiTowerExists`: construction of the compatible two-stage Postnikov tower
   `UniversalPsiTower S σ ι` (universal classes, lift existence on `|Sing(X)|`, lift uniqueness
   modulo `indeterminacyPsi`, H-space additivity modulo `indeterminacyPsi`, and suspension
   compatibility).
2. `UniversalPsiOpOfTower`: assembly of `UniversalPsiOp S σ ι` (`val`, `additive_mod`, `natural`,
   `stable`, `univ`, `compat`) from any `UniversalPsiTower S σ ι`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit

/-- A compatible Adams two-stage Postnikov tower for `Ψ` associated with
`Sq^4 Sq^1 + Sq^2 Sq^3 + Sq^1 Sq^4 = 0`, bundling the universal examples `univ m hm` together with
lift existence on `|Sing(X)|`, lift uniqueness modulo `indeterminacyPsi`, additivity modulo
`indeterminacyPsi`, and suspension compatibility. -/
structure UniversalPsiTower (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) : Type 1 where
  univ : ∀ (m : ℕ) (hm : 1 ≤ m), TwoStageUniversalPsiData S σ ι m hm
  lift_exists : ∀ (m : ℕ) (hm : 1 ≤ m) {X : Type} [TopologicalSpace X]
      (u : SingCohomology X m), InDomainPsi S m u →
      ∃ g : C(GeomReal (singSimpSet X),
          HomotopyFiber (univ m hm).kMap ((univ m hm).kMap (emBasepoint m))),
        cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m) =
          cohomologyMap (geomRealCounit X) m u
  lift_unique_mod : ∀ (m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
      (g₁ g₂ : C(Y, HomotopyFiber (univ m hm).kMap ((univ m hm).kMap (emBasepoint m)))),
      cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) =
        cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) →
      cohomologyMap g₁ (m + 4) (univ m hm).φ -
        cohomologyMap g₂ (m + 4) (univ m hm).φ ∈
        indeterminacyPsi S m
  add_exists : ∀ (m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
      (g₁ g₂ : C(Y, HomotopyFiber (univ m hm).kMap ((univ m hm).kMap (emBasepoint m)))),
      ∃ g₃ : C(Y, HomotopyFiber (univ m hm).kMap ((univ m hm).kMap (emBasepoint m))),
        cohomologyMap ((homotopyFiberProj _ _).comp g₃) m (ι.ι m) =
          cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) +
            cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) ∧
        cohomologyMap g₃ (m + 4) (univ m hm).φ -
          (cohomologyMap g₁ (m + 4) (univ m hm).φ +
            cohomologyMap g₂ (m + 4) (univ m hm).φ) ∈
          indeterminacyPsi S m
  susp_map : ∀ (m : ℕ) (hm : 1 ≤ m),
      ∃ s : C(Suspension (HomotopyFiber (univ m hm).kMap ((univ m hm).kMap (emBasepoint m))),
          HomotopyFiber (univ (m + 1) (by omega)).kMap
            ((univ (m + 1) (by omega)).kMap (emBasepoint (m + 1)))),
        cohomologyMap ((homotopyFiberProj _ _).comp s) (m + 1) (ι.ι (m + 1)) =
          σ.susp m hm (cohomologyMap (homotopyFiberProj _ _) m (ι.ι m)) ∧
        cohomologyMap s ((m + 1) + 4) (univ (m + 1) (by omega)).φ -
          cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
            (σ.susp (m + 4) (by omega) (univ m hm).φ) ∈
          indeterminacyPsi S (m + 1)

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_EXIST_TOWER`): existence of a compatible two-stage
Postnikov tower `UniversalPsiTower` for `Ψ`. -/
def UniversalPsiTowerExists : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses), Nonempty (UniversalPsiTower S σ ι)

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_EXIST_BUILD`): assembly of `UniversalPsiOp` from any
compatible two-stage Postnikov tower `UniversalPsiTower`. -/
def UniversalPsiOpOfTower : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses), UniversalPsiTower S σ ι →
      Nonempty (UniversalPsiOp S σ ι)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistSplit
