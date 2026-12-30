import HopfInvariantOne.Specs.SecOpsCosetCartanSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_CARTAN_UNIV` (Adams §3.9, Theorem 3.9.4)

Decomposes `UniversalProductCartanModIndet` on `E₁ × E₂` into two independent flat proof obligations:
1. `ProductCartanFiberDetect` (`M10M_SQFAM_COSET_CARTAN_UNIV_KUNNETH`): in the stable range
   `2^k + 1 < m₁, m₂`, indeterminacy on `E₁ × E₂` is detected jointly by restricting to the two
   fiber products `ΩK₁ × E₂` and `E₁ × ΩK₂`.
2. `ProductCartanFiberLeft` (`M10M_SQFAM_COSET_CARTAN_UNIV_FIBER`): the Cartan discrepancy
   `u.op.val (m₁ + m₂) (u₁ ⌣ u₂) - (φ₁ ⌣ u₂ + u₁ ⌣ φ₂)` restricts into indeterminacy along
   `leftFiberIncl : ΩK₁ × E₂ → E₁ × E₂`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetCartanUnivSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanSplit

/-- Left fiber inclusion `i_L : ΩK₁ × E₂ → E₁ × E₂`. -/
def leftFiberIncl {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses} {k : ℕ} {d : StdCycle S α k}
    {m₁ m₂ : ℕ} {hm₁ : 1 ≤ m₁} {hm₂ : 1 ≤ m₂}
    (td₁ : TwoStageUniversalData S α σ ι d m₁ hm₁)
    (td₂ : TwoStageUniversalData S α σ ι d m₂ hm₂) :
    C(LoopSpace (∀ r : Fin (d.J + 1), emSpace (m₁ + 2 ^ r.1)) (td₁.kMap (emBasepoint m₁)) ×
        HomotopyFiber td₂.kMap (td₂.kMap (emBasepoint m₂)),
      HomotopyFiber td₁.kMap (td₁.kMap (emBasepoint m₁)) ×
        HomotopyFiber td₂.kMap (td₂.kMap (emBasepoint m₂))) where
  toFun p := (homotopyFiberIncl td₁.kMap (emBasepoint m₁) p.1, p.2)
  continuous_toFun :=
    ((homotopyFiberIncl td₁.kMap (emBasepoint m₁)).continuous.comp continuous_fst).prod_mk
      continuous_snd

/-- Right fiber inclusion `i_R : E₁ × ΩK₂ → E₁ × E₂`. -/
def rightFiberIncl {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses} {k : ℕ} {d : StdCycle S α k}
    {m₁ m₂ : ℕ} {hm₁ : 1 ≤ m₁} {hm₂ : 1 ≤ m₂}
    (td₁ : TwoStageUniversalData S α σ ι d m₁ hm₁)
    (td₂ : TwoStageUniversalData S α σ ι d m₂ hm₂) :
    C(HomotopyFiber td₁.kMap (td₁.kMap (emBasepoint m₁)) ×
        LoopSpace (∀ r : Fin (d.J + 1), emSpace (m₂ + 2 ^ r.1)) (td₂.kMap (emBasepoint m₂)),
      HomotopyFiber td₁.kMap (td₁.kMap (emBasepoint m₁)) ×
        HomotopyFiber td₂.kMap (td₂.kMap (emBasepoint m₂))) where
  toFun p := (p.1, homotopyFiberIncl td₂.kMap (emBasepoint m₂) p.2)
  continuous_toFun :=
    continuous_fst.prod_mk
      ((homotopyFiberIncl td₂.kMap (emBasepoint m₂)).continuous.comp continuous_snd)

/-- Child 1 (`M10M_SQFAM_COSET_CARTAN_UNIV_KUNNETH`): in the stable range `2^k + 1 < m₁, m₂`,
a class in `H^{m₁ + m₂ + (d.N - 1)}(E₁ × E₂; ℤ₂)` lies in indeterminacy as soon as its
restrictions to `ΩK₁ × E₂` and `E₁ × ΩK₂` both lie in indeterminacy. -/
def ProductCartanFiberDetect : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
      (u : UniversalCosetOp S α σ ι k hk d)
      (m₁ m₂ : ℕ) (hm₁ : 2 ^ k + 1 < m₁) (hm₂ : 2 ^ k + 1 < m₂),
      let hm₁_pos : 1 ≤ m₁ := by have := Nat.two_pow_pos k; omega
      let hm₂_pos : 1 ≤ m₂ := by have := Nat.two_pow_pos k; omega
      let td₁ := u.univ m₁ hm₁_pos
      let td₂ := u.univ m₂ hm₂_pos
      let E₁ := HomotopyFiber td₁.kMap (td₁.kMap (emBasepoint m₁))
      let E₂ := HomotopyFiber td₂.kMap (td₂.kMap (emBasepoint m₂))
      ∀ y : SingCohomology (E₁ × E₂) (m₁ + m₂ + (d.N - 1)),
        cohomologyMap (leftFiberIncl td₁ td₂) (m₁ + m₂ + (d.N - 1)) y ∈
          indeterminacy S α d.z d.N d.hN (m₁ + m₂) →
        cohomologyMap (rightFiberIncl td₁ td₂) (m₁ + m₂ + (d.N - 1)) y ∈
          indeterminacy S α d.z d.N d.hN (m₁ + m₂) →
        y ∈ indeterminacy S α d.z d.N d.hN (m₁ + m₂)

/-- Child 2 (`M10M_SQFAM_COSET_CARTAN_UNIV_FIBER`): in the stable range `2^k + 1 < m₁, m₂`,
the universal Cartan discrepancy restricts along `leftFiberIncl : ΩK₁ × E₂ → E₁ × E₂` into
indeterminacy. -/
def ProductCartanFiberLeft : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
      (u : UniversalCosetOp S α σ ι k hk d)
      (m₁ m₂ : ℕ) (hm₁ : 2 ^ k + 1 < m₁) (hm₂ : 2 ^ k + 1 < m₂),
      let hm₁_pos : 1 ≤ m₁ := by have := Nat.two_pow_pos k; omega
      let hm₂_pos : 1 ≤ m₂ := by have := Nat.two_pow_pos k; omega
      let td₁ := u.univ m₁ hm₁_pos
      let td₂ := u.univ m₂ hm₂_pos
      let E₁ := HomotopyFiber td₁.kMap (td₁.kMap (emBasepoint m₁))
      let E₂ := HomotopyFiber td₂.kMap (td₂.kMap (emBasepoint m₂))
      let u₁ : SingCohomology (E₁ × E₂) m₁ :=
        cohomologyMap ((homotopyFiberProj _ _).comp ContinuousMap.fst) m₁ (ι.ι m₁)
      let u₂ : SingCohomology (E₁ × E₂) m₂ :=
        cohomologyMap ((homotopyFiberProj _ _).comp ContinuousMap.snd) m₂ (ι.ι m₂)
      let φ₁ : SingCohomology (E₁ × E₂) (m₁ + (d.N - 1)) :=
        cohomologyMap ContinuousMap.fst (m₁ + (d.N - 1)) td₁.φ
      let φ₂ : SingCohomology (E₁ × E₂) (m₂ + (d.N - 1)) :=
        cohomologyMap ContinuousMap.snd (m₂ + (d.N - 1)) td₂.φ
      cohomologyMap (leftFiberIncl td₁ td₂) (m₁ + m₂ + (d.N - 1))
        (u.op.val (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) -
          (cohomologyCast (by omega : (m₁ + (d.N - 1)) + m₂ = (m₁ + m₂) + (d.N - 1))
              (cupProduct (m₁ + (d.N - 1)) m₂ φ₁ u₂) +
            cohomologyCast (by omega : m₁ + (m₂ + (d.N - 1)) = (m₁ + m₂) + (d.N - 1))
              (cupProduct m₁ (m₂ + (d.N - 1)) u₁ φ₂))) ∈
        indeterminacy S α d.z d.N d.hN (m₁ + m₂)

end HopfInvariantOne.Specs.SecOpsCosetCartanUnivSplit
