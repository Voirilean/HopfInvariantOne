import HopfInvariantOne.Specs.SecOpsCosetModelSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_CARTAN` (Adams §3.9, Theorem 3.9.4)

Decomposes `UniversalCosetCartanPow` into two independent flat proof obligations:
1. `TwoStageLiftExists` (`M10M_SQFAM_COSET_CARTAN_LIFT`): universal lifting of classes in
   `InDomain S d.J m` from `|Sing(X)|` into the two-stage Postnikov homotopy fiber
   `HomotopyFiber td.kMap (td.kMap (emBasepoint m))`.
2. `UniversalProductCartanModIndet` (`M10M_SQFAM_COSET_CARTAN_UNIV`): Adams's universal Cartan
   formula modulo indeterminacy on `E₁ × E₂` in the stable range `2^k + 1 < m₁, m₂`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetCartanSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit

/-- Child 1 (`M10M_SQFAM_COSET_CARTAN_LIFT`): every cohomology class `x ∈ H^m(X; ℤ₂)`
lying in `InDomain S d.J m` lifts along `geomRealCounit X : |Sing(X)| → X` to a continuous map
`g : |Sing(X)| → HomotopyFiber td.kMap (td.kMap (emBasepoint m))`. -/
def TwoStageLiftExists : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (_hk : 3 ≤ k) (d : StdCycle S α k)
      (m : ℕ) (hm : 1 ≤ m) (td : TwoStageUniversalData S α σ ι d m hm)
      {X : Type} [TopologicalSpace X] (x : SingCohomology X m),
      InDomain S d.J m x →
      ∃ g : C(GeomReal (singSimpSet X),
          HomotopyFiber td.kMap (td.kMap (emBasepoint m))),
        cohomologyMap ((homotopyFiberProj td.kMap (td.kMap (emBasepoint m))).comp g) m (ι.ι m) =
          cohomologyMap (geomRealCounit X) m x

/-- Child 2 (`M10M_SQFAM_COSET_CARTAN_UNIV`): Adams (1960), §3.9, Theorem 3.9.4 — in the stable
range `2^k + 1 < m₁` and `2^k + 1 < m₂`, on the product `E₁ × E₂` of two universal two-stage
Postnikov examples, the external cup product `u₁ ⌣ u₂` lies in `InDomain S d.J (m₁ + m₂)` and
`u.op.val (m₁ + m₂) (u₁ ⌣ u₂)` agrees with `φ₁ ⌣ u₂ + u₁ ⌣ φ₂` modulo indeterminacy. -/
def UniversalProductCartanModIndet : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
      (u : UniversalCosetOp S α σ ι k hk d)
      (m₁ m₂ : ℕ) (hm₁ : 2 ^ k + 1 < m₁) (hm₂ : 2 ^ k + 1 < m₂),
      let hm₁_pos : 1 ≤ m₁ := by have := Nat.two_pow_pos k; omega
      let hm₂_pos : 1 ≤ m₂ := by have := Nat.two_pow_pos k; omega
      let E₁ := HomotopyFiber (u.univ m₁ hm₁_pos).kMap ((u.univ m₁ hm₁_pos).kMap (emBasepoint m₁))
      let E₂ := HomotopyFiber (u.univ m₂ hm₂_pos).kMap ((u.univ m₂ hm₂_pos).kMap (emBasepoint m₂))
      let u₁ : SingCohomology (E₁ × E₂) m₁ :=
        cohomologyMap ((homotopyFiberProj _ _).comp ContinuousMap.fst) m₁ (ι.ι m₁)
      let u₂ : SingCohomology (E₁ × E₂) m₂ :=
        cohomologyMap ((homotopyFiberProj _ _).comp ContinuousMap.snd) m₂ (ι.ι m₂)
      let φ₁ : SingCohomology (E₁ × E₂) (m₁ + (d.N - 1)) :=
        cohomologyMap ContinuousMap.fst (m₁ + (d.N - 1)) (u.univ m₁ hm₁_pos).φ
      let φ₂ : SingCohomology (E₁ × E₂) (m₂ + (d.N - 1)) :=
        cohomologyMap ContinuousMap.snd (m₂ + (d.N - 1)) (u.univ m₂ hm₂_pos).φ
      InDomain S d.J (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) ∧
      u.op.val (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) -
        (cohomologyCast (by omega : (m₁ + (d.N - 1)) + m₂ = (m₁ + m₂) + (d.N - 1))
            (cupProduct (m₁ + (d.N - 1)) m₂ φ₁ u₂) +
          cohomologyCast (by omega : m₁ + (m₂ + (d.N - 1)) = (m₁ + m₂) + (d.N - 1))
            (cupProduct m₁ (m₂ + (d.N - 1)) u₁ φ₂)) ∈
        indeterminacy S α d.z d.N d.hN (X := E₁ × E₂) (m₁ + m₂)

end HopfInvariantOne.Specs.SecOpsCosetCartanSplit
