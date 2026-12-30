import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiExistSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_OP`

Decomposes `UniversalCosetOpK2OfCycle` (Adams §§3.3–3.6, Theorem 3.6.1 for `k = 2`) into two
flat, independent proof obligations:
1. `UniversalTowerK2Exists`: construction of the compatible two-stage Postnikov tower
   `UniversalTowerK2 S α σ ι d₂` (universal classes, lift existence on `|Sing(X)|`, lift
   uniqueness modulo indeterminacy, H-space additivity modulo indeterminacy, and suspension
   compatibility).
2. `UniversalCosetOpK2OfTower`: assembly of `UniversalCosetOpK2 S α σ ι d₂` (`CosetSecondaryOp`
   on all topological spaces + `compat`) from any `UniversalTowerK2 S α σ ι d₂`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split

/-- A compatible Adams two-stage Postnikov tower for a `k = 2` standard cycle `d : StdCycle S α 2`,
bundling the universal examples `univ m hm` together with lift existence on `|Sing(X)|`, lift
uniqueness modulo indeterminacy, additivity modulo indeterminacy, and suspension compatibility. -/
structure UniversalTowerK2 (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (ι : EMFundClasses)
    (d : StdCycle S α 2) : Type 1 where
  univ : ∀ (m : ℕ) (hm : 1 ≤ m), TwoStageUniversalData S α σ ι d m hm
  lift_exists : ∀ (m : ℕ) (hm : 1 ≤ m) {X : Type} [TopologicalSpace X]
      (u : SingCohomology X m), InDomain S d.J m u →
      ∃ g : C(GeomReal (singSimpSet X),
          HomotopyFiber (univ m hm).kMap ((univ m hm).kMap (emBasepoint m))),
        cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m) =
          cohomologyMap (geomRealCounit X) m u
  lift_unique_mod : ∀ (m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
      (g₁ g₂ : C(Y, HomotopyFiber (univ m hm).kMap ((univ m hm).kMap (emBasepoint m)))),
      cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) =
        cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) →
      cohomologyMap g₁ (m + (d.N - 1)) (univ m hm).φ -
        cohomologyMap g₂ (m + (d.N - 1)) (univ m hm).φ ∈
        indeterminacy S α d.z d.N d.hN m
  add_exists : ∀ (m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
      (g₁ g₂ : C(Y, HomotopyFiber (univ m hm).kMap ((univ m hm).kMap (emBasepoint m)))),
      ∃ g₃ : C(Y, HomotopyFiber (univ m hm).kMap ((univ m hm).kMap (emBasepoint m))),
        cohomologyMap ((homotopyFiberProj _ _).comp g₃) m (ι.ι m) =
          cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) +
            cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) ∧
        cohomologyMap g₃ (m + (d.N - 1)) (univ m hm).φ -
          (cohomologyMap g₁ (m + (d.N - 1)) (univ m hm).φ +
            cohomologyMap g₂ (m + (d.N - 1)) (univ m hm).φ) ∈
          indeterminacy S α d.z d.N d.hN m
  susp_map : ∀ (m : ℕ) (hm : 1 ≤ m),
      ∃ s : C(Suspension (HomotopyFiber (univ m hm).kMap ((univ m hm).kMap (emBasepoint m))),
          HomotopyFiber (univ (m + 1) (by omega)).kMap
            ((univ (m + 1) (by omega)).kMap (emBasepoint (m + 1)))),
        cohomologyMap ((homotopyFiberProj _ _).comp s) (m + 1) (ι.ι (m + 1)) =
          σ.susp m hm (cohomologyMap (homotopyFiberProj _ _) m (ι.ι m)) ∧
        cohomologyMap s ((m + 1) + (d.N - 1)) (univ (m + 1) (by omega)).φ -
          cohomologyCast (by omega : (m + (d.N - 1)) + 1 = (m + 1) + (d.N - 1))
            (σ.susp (m + (d.N - 1)) (by omega) (univ m hm).φ) ∈
          indeterminacy S α d.z d.N d.hN (m + 1)

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER`): existence of a compatible two-stage
Postnikov tower `UniversalTowerK2` for any `k = 2` standard cycle `d₂`. -/
def UniversalTowerK2Exists : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2),
      Nonempty (UniversalTowerK2 S α σ ι d₂)

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_BUILD`): assembly of `UniversalCosetOpK2` from any
compatible two-stage Postnikov tower `UniversalTowerK2`. -/
def UniversalCosetOpK2OfTower : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2),
      UniversalTowerK2 S α σ ι d₂ →
      Nonempty (UniversalCosetOpK2 S α σ ι d₂)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpSplit
