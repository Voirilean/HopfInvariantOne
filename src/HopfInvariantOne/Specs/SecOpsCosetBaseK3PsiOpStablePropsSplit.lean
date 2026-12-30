import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_STABLE_PROPS`

Decomposes `StablePhiK2Props` into two flat, independent obligations:
1. `StableKunnethK2`: stable-range (`m ≥ 6`) mod-2 cohomology splitting
   `z = fst^* (inl^* z) + snd^* (inr^* z)` in degree `m + (d₂.N - 1)` on `E_m × F_m` and `E_m × E_m`.
2. `FiberActionFactorK2`: principal loop-space fiber action `act : E_m × F_m → E_m` with standard
   axis restrictions on cohomology and CW-approximation difference factorization for lifts agreeing
   on `ι_m`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerSplit

private lemma one_le_of_six_le {m : ℕ} (hm : 6 ≤ m) : 1 ≤ m := by omega

/-- Canonical basepoint in `HomotopyFiber k (k b₀)` given by `(b₀, const path)`. -/
noncomputable def hofibBasepoint {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (b₀ : B) : HomotopyFiber k (k b₀) :=
  ⟨(b₀, ContinuousMap.const _ (k b₀)), rfl, rfl⟩

/-- Canonical basepoint in `LoopSpace K y₀` given by the constant loop. -/
noncomputable def loopBasepoint {K : Type} [TopologicalSpace K] (y₀ : K) : LoopSpace K y₀ :=
  ⟨ContinuousMap.const _ y₀, rfl, rfl⟩

/-- Left axis inclusion `x ↦ (x, y₀)` into a product `X × Y`. -/
def prodInl {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (y₀ : Y) :
    C(X, X × Y) :=
  ⟨fun x => (x, y₀), continuous_id.prod_mk continuous_const⟩

/-- Right axis inclusion `y ↦ (x₀, y)` into a product `X × Y`. -/
def prodInr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) :
    C(Y, X × Y) :=
  ⟨fun y => (x₀, y), continuous_const.prod_mk continuous_id⟩

/-- Cohomology splitting on a product `X × Y` in degree `q`: every class is the sum of pullbacks
of its restrictions to the two coordinate axes through `(x₀, y₀)`. -/
def ProdCohomSplit {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) (q : ℕ) : Prop :=
  ∀ z : SingCohomology (X × Y) q,
    z = cohomologyMap ContinuousMap.fst q (cohomologyMap (prodInl y₀) q z) +
        cohomologyMap ContinuousMap.snd q (cohomologyMap (prodInr x₀) q z)

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_STABLE_KUNNETH`): stable-range (`m ≥ 6`)
cohomology splitting on `E_m × F_m` and `E_m × E_m` in degree `m + (d₂.N - 1)`. -/
def StableKunnethK2 : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (T : KMapTowerK2 S α σ ι d₂)
      (m : ℕ) (hm : 6 ≤ m),
      ProdCohomSplit
        (hofibBasepoint (T.kMap m (one_le_of_six_le hm)) (emBasepoint m))
        (loopBasepoint ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)))
        (m + (d₂.N - 1)) ∧
      ProdCohomSplit
        (hofibBasepoint (T.kMap m (one_le_of_six_le hm)) (emBasepoint m))
        (hofibBasepoint (T.kMap m (one_le_of_six_le hm)) (emBasepoint m))
        (m + (d₂.N - 1))

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_FIBER_ACTION`): principal fiber action
`act : E_m × F_m → E_m` and CW-approximation difference factorization for lifts agreeing on `ι_m`. -/
def FiberActionFactorK2 : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (T : KMapTowerK2 S α σ ι d₂)
      (m : ℕ) (hm : 6 ≤ m),
      ∃ act :
          C(HomotopyFiber (T.kMap m (one_le_of_six_le hm))
                ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)) ×
              LoopSpace (∀ r : Fin (d₂.J + 1), emSpace (m + 2 ^ r.1))
                ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)),
            HomotopyFiber (T.kMap m (one_le_of_six_le hm))
              ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m))),
        (∀ (q : ℕ) (x : SingCohomology
            (HomotopyFiber (T.kMap m (one_le_of_six_le hm))
              ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m))) q),
          cohomologyMap (act.comp (prodInl
            (loopBasepoint ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m))))) q x = x) ∧
        (∀ (q : ℕ) (x : SingCohomology
            (HomotopyFiber (T.kMap m (one_le_of_six_le hm))
              ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m))) q),
          cohomologyMap (act.comp (prodInr
            (hofibBasepoint (T.kMap m (one_le_of_six_le hm)) (emBasepoint m)))) q x =
            cohomologyMap (homotopyFiberIncl (T.kMap m (one_le_of_six_le hm)) (emBasepoint m)) q x) ∧
        (∀ {Y : Type} [TopologicalSpace Y]
            (g₁ g₂ : C(Y, HomotopyFiber (T.kMap m (one_le_of_six_le hm))
              ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m)))),
          cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) =
            cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) →
          ∃ δ : C(GeomReal (singSimpSet Y),
              LoopSpace (∀ r : Fin (d₂.J + 1), emSpace (m + 2 ^ r.1))
                ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m))),
            ∀ (q : ℕ) (x : SingCohomology
                (HomotopyFiber (T.kMap m (one_le_of_six_le hm))
                  ((T.kMap m (one_le_of_six_le hm)) (emBasepoint m))) q),
              cohomologyMap (g₂.comp (geomRealCounit Y)) q x =
                cohomologyMap (act.comp ((g₁.comp (geomRealCounit Y)).prodMk δ)) q x)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
