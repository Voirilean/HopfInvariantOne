import HopfInvariantOne.Specs.SecOpsCosetModelSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_EXIST`

Decomposes `UniversalCosetOpExists` (Adams §§3.3–3.6, Theorem 3.6.1 for all `k ≥ 3`) into three
flat, independent proof obligations:
1. `HomotopyFiberLiftStatement` (`M10M_SQFAM_COSET_EXIST_LIFT`): CW-approximation lifting into
   the two-stage Postnikov homotopy fiber `HomotopyFiber U.kMap (U.kMap (emBasepoint m))`.
2. `HomotopyFiberLiftUniqueStatement` (`M10M_SQFAM_COSET_EXIST_UNIQUE`): uniqueness modulo
   indeterminacy of lifts into `HomotopyFiber U.kMap (U.kMap (emBasepoint m))`.
3. `StableAdditiveTowerExists` (`M10M_SQFAM_COSET_EXIST_TOWER`): existence of a compatible
   stable additive two-stage Postnikov tower `StableAdditiveTower S α σ ι d` for every standard
   cycle `d : StdCycle S α k` (`k ≥ 3`).
-/

namespace HopfInvariantOne.Specs.SecOpsCosetExistSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit

/-- A compatible stable additive two-stage Postnikov tower for a standard cycle
`d : StdCycle S α k`, bundling the universal examples `univ m hm` together with H-space
additivity modulo indeterminacy and suspension compatibility maps `Σ E_m → E_{m+1}`. -/
structure StableAdditiveTower (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (ι : EMFundClasses)
    {k : ℕ} (d : StdCycle S α k) : Type 1 where
  univ : ∀ (m : ℕ) (hm : 1 ≤ m), TwoStageUniversalData S α σ ι d m hm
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

/-- Child 1 (`M10M_SQFAM_COSET_EXIST_LIFT`): CW-approximation lifting into the topological
homotopy fiber `HomotopyFiber U.kMap (U.kMap (emBasepoint m))` for any class in `InDomain`. -/
def HomotopyFiberLiftStatement : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (d : StdCycle S α k)
      (m : ℕ) (hm : 1 ≤ m) (U : TwoStageUniversalData S α σ ι d m hm)
      {X : Type} [TopologicalSpace X] (u : SingCohomology X m),
      InDomain S d.J m u →
      ∃ g : C(GeomReal (singSimpSet X),
          HomotopyFiber U.kMap (U.kMap (emBasepoint m))),
        cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m) =
          cohomologyMap (geomRealCounit X) m u

/-- Child 2 (`M10M_SQFAM_COSET_EXIST_UNIQUE`): uniqueness modulo indeterminacy for lifts into
`HomotopyFiber U.kMap (U.kMap (emBasepoint m))`. -/
def HomotopyFiberLiftUniqueStatement : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (d : StdCycle S α k)
      (m : ℕ) (hm : 1 ≤ m) (U : TwoStageUniversalData S α σ ι d m hm)
      {Y : Type} [TopologicalSpace Y]
      (g₁ g₂ : C(Y, HomotopyFiber U.kMap (U.kMap (emBasepoint m)))),
      cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) =
        cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) →
      cohomologyMap g₁ (m + (d.N - 1)) U.φ -
        cohomologyMap g₂ (m + (d.N - 1)) U.φ ∈
        indeterminacy S α d.z d.N d.hN m

/-- Child 3 (`M10M_SQFAM_COSET_EXIST_TOWER`): existence of a compatible stable additive
two-stage Postnikov tower `StableAdditiveTower S α σ ι d` for every standard cycle `d` (`k ≥ 3`). -/
def StableAdditiveTowerExists : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k),
      Nonempty (StableAdditiveTower S α σ ι d)

end HopfInvariantOne.Specs.SecOpsCosetExistSplit
