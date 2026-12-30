import HopfInvariantOne.Specs.SecOpsCosetCartanSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_SQUARING_CONG_U1SQ_CARTAN` (Adams §3.9, Theorem 3.9.4)

Decomposes `UniversalProductCartanModIndet` into two independent flat proof obligations:
1. `CartanProdFiberLift`: existence of `c₁` congruent to `u.op.val (m₁ + m₂) (u₁ ⌣ u₂)` modulo
   indeterminacy whose restriction to `F₁ × E₂` matches `φ₁ ⌣ u₂ + u₁ ⌣ φ₂`.
2. `CartanProdKunnethKill`: Künneth + stable-range Serre fiber-kernel elimination on `E₁ × E₂`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCosetModelSplit

/-- Child 1 (`M10M_SQFAM_COSET_SQUARING_CONG_U1SQ_CARTAN_LIFT`): existence of a representative
`c₁ ∈ H^{(m₁+m₂)+(d.N-1)}(E₁ × E₂; ℤ₂)` of the coset `u.op.val (m₁ + m₂) (u₁ ⌣ u₂)` whose
restriction along `i₁ × id : F₁ × E₂ → E₁ × E₂` agrees with `φ₁ ⌣ u₂ + u₁ ⌣ φ₂`. -/
def CartanProdFiberLift : Prop :=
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
      let i₁ := homotopyFiberIncl (u.univ m₁ hm₁_pos).kMap (emBasepoint m₁)
      ∃ c₁ : SingCohomology (E₁ × E₂) ((m₁ + m₂) + (d.N - 1)),
        u.op.val (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) - c₁ ∈
          indeterminacy S α d.z d.N d.hN (X := E₁ × E₂) (m₁ + m₂) ∧
        cohomologyMap (ContinuousMap.prodMap i₁ (ContinuousMap.id E₂)) ((m₁ + m₂) + (d.N - 1)) c₁ =
          cohomologyMap (ContinuousMap.prodMap i₁ (ContinuousMap.id E₂)) ((m₁ + m₂) + (d.N - 1))
            (cohomologyCast (by omega : (m₁ + (d.N - 1)) + m₂ = (m₁ + m₂) + (d.N - 1))
                (cupProduct (m₁ + (d.N - 1)) m₂ φ₁ u₂) +
              cohomologyCast (by omega : m₁ + (m₂ + (d.N - 1)) = (m₁ + m₂) + (d.N - 1))
                (cupProduct m₁ (m₂ + (d.N - 1)) u₁ φ₂))

/-- Child 2 (`M10M_SQFAM_COSET_SQUARING_CONG_U1SQ_CARTAN_KUNNETH`): if two classes
`D₁, D₂ ∈ H^{(m₁+m₂)+(d.N-1)}(E₁ × E₂; ℤ₂)` restrict to `0` on `F₁ × E₂` and `E₁ × F₂`
respectively and differ by an element of indeterminacy, then `D₁` lies in indeterminacy. -/
def CartanProdKunnethKill : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
      (u : UniversalCosetOp S α σ ι k hk d)
      (m₁ m₂ : ℕ) (hm₁ : 2 ^ k + 1 < m₁) (hm₂ : 2 ^ k + 1 < m₂),
      let hm₁_pos : 1 ≤ m₁ := by have := Nat.two_pow_pos k; omega
      let hm₂_pos : 1 ≤ m₂ := by have := Nat.two_pow_pos k; omega
      let E₁ := HomotopyFiber (u.univ m₁ hm₁_pos).kMap ((u.univ m₁ hm₁_pos).kMap (emBasepoint m₁))
      let E₂ := HomotopyFiber (u.univ m₂ hm₂_pos).kMap ((u.univ m₂ hm₂_pos).kMap (emBasepoint m₂))
      let i₁ := homotopyFiberIncl (u.univ m₁ hm₁_pos).kMap (emBasepoint m₁)
      let i₂ := homotopyFiberIncl (u.univ m₂ hm₂_pos).kMap (emBasepoint m₂)
      ∀ (D₁ D₂ : SingCohomology (E₁ × E₂) ((m₁ + m₂) + (d.N - 1))),
        cohomologyMap (ContinuousMap.prodMap i₁ (ContinuousMap.id E₂))
          ((m₁ + m₂) + (d.N - 1)) D₁ = 0 →
        cohomologyMap (ContinuousMap.prodMap (ContinuousMap.id E₁) i₂)
          ((m₁ + m₂) + (d.N - 1)) D₂ = 0 →
        D₁ - D₂ ∈ indeterminacy S α d.z d.N d.hN (X := E₁ × E₂) (m₁ + m₂) →
        D₁ ∈ indeterminacy S α d.z d.N d.hN (X := E₁ × E₂) (m₁ + m₂)

end HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanSplit
