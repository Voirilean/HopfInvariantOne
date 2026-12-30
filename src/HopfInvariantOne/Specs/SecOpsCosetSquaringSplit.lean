import HopfInvariantOne.Specs.SecOpsCosetModelSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_SQUARING`

Decomposes Adams §4.5 (`UniversalCosetSquaringStep`:
`Φ_{0,k+1}(y^{2^{k+1}}) = (Φ_{0,k}(y^{2^k}))^2` on `ℂP^∞` for `k ≥ 3`) into two flat,
independent proof obligations:
1. `CPCosetSquaringEval`: pure `ℂP^∞` Steenrod-action and indeterminacy reduction showing
   `y^{2^{k+1}} = Sq^{2^{k+1}}(y^{2^k})`, vanishing of degree-`2^{k+2}` primary errors and
   indeterminacy, and reduction of the Adams §4.3/§4.5 congruence to `w₂ = w₁ ⌣ w₁`.
2. `UniversalCosetSquaringCongruence`: the Adams §§4.3, 4.5 universal two-stage Postnikov
   squaring congruence modulo indeterminacy on `ℂP^∞`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetSquaringSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit

/-- Child 1 (`M10M_SQFAM_COSET_SQUARING_CP_EVAL`): pure `ℂP^∞` Steenrod-action and indeterminacy
reduction for the `k → k + 1` coset squaring step (`k ≥ 3`). -/
def CPCosetSquaringEval : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α →
    ∀ (k : ℕ) (hk : 3 ≤ k),
      (∀ (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
        cupPowEven CP.y (2 ^ (k + 1)) =
          cohomologyCast
            (by rw [Nat.pow_succ]; ring : 2 * 2 ^ k + 2 ^ (k + 1) = 2 * 2 ^ (k + 1))
            (S.sq (2 ^ (k + 1)) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)))) ∧
      (∀ (d₁ : StdCycle S α k) (d₂ : StdCycle S α (k + 1))
        (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
        ∀ (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece (3 * 2 ^ k))
          (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece (2 ^ (k + 2))),
          α.act (3 * 2 ^ k) ⟨a, ha⟩ (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1))) =
            cohomologyCast
              (by
                have hk1 : 2 ^ (k - 1) * 2 = 2 ^ k := by
                  rw [← Nat.pow_succ]; congr 1; omega
                linarith
                : 2 * (3 * 2 ^ k) = 2 * (3 * 2 ^ (k - 1)) + 3 * 2 ^ k)
              (cupPowEven CP.y (3 * 2 ^ k)) →
          ∀ (w₁ : SingCohomology CP.space (2 * 2 ^ k + (d₁.N - 1)))
            (w₂ : SingCohomology CP.space (2 * 2 ^ (k + 1) + (d₂.N - 1))),
            w₂ -
              cohomologyCast
                (by
                  have h1 : d₁.N - 1 = 2 ^ k := by rw [d₁.hNk]; simp
                  have h2 : d₂.N - 1 = 2 ^ (k + 1) := by rw [d₂.hNk]; simp
                  rw [h1, h2, Nat.pow_succ]; ring)
                (α.act (3 * 2 ^ k) ⟨a, ha⟩ (2 * 2 ^ k + (d₁.N - 1)) w₁) -
              cohomologyCast
                (by
                  have h2 : d₂.N - 1 = 2 ^ (k + 1) := by rw [d₂.hNk]; simp
                  rw [h2, Nat.pow_succ, Nat.pow_succ]; ring)
                (α.act (2 ^ (k + 2)) ⟨c, hc⟩ (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))) ∈
              indeterminacy S α d₂.z d₂.N d₂.hN (2 * 2 ^ (k + 1)) →
            w₂ =
              cohomologyCast
                (by
                  have h1 : d₁.N - 1 = 2 ^ k := by rw [d₁.hNk]; simp
                  have h2 : d₂.N - 1 = 2 ^ (k + 1) := by rw [d₂.hNk]; simp
                  rw [h1, h2, Nat.pow_succ]; ring)
                (cupProduct (2 * 2 ^ k + (d₁.N - 1)) (2 * 2 ^ k + (d₁.N - 1)) w₁ w₁))

/-- Child 2 (`M10M_SQFAM_COSET_SQUARING_CONG`): Adams §§4.3, 4.5 universal two-stage Postnikov
squaring congruence on `ℂP^∞` modulo the indeterminacy of `d₂`. -/
def UniversalCosetSquaringCongruence : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k)
      (d₁ : StdCycle S α k) (d₂ : StdCycle S α (k + 1))
      (u₁ : UniversalCosetOp S α σ ι k hk d₁)
      (u₂ : UniversalCosetOp S α σ ι (k + 1) (by omega) d₂),
      ∃ (a : SteenrodAlgebra) (ha : a ∈ steenrodDegreePiece (3 * 2 ^ k))
        (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece (2 ^ (k + 2))),
        (∀ (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
          α.act (3 * 2 ^ k) ⟨a, ha⟩ (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1))) =
            cohomologyCast
              (by
                have hk1 : 2 ^ (k - 1) * 2 = 2 ^ k := by
                  rw [← Nat.pow_succ]; congr 1; omega
                linarith
                : 2 * (3 * 2 ^ k) = 2 * (3 * 2 ^ (k - 1)) + 3 * 2 ^ k)
              (cupPowEven CP.y (3 * 2 ^ k))) ∧
        (∀ (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
          (u₂.op).val (2 * 2 ^ (k + 1))
              (cohomologyCast
                (by rw [Nat.pow_succ]; ring : 2 * 2 ^ k + 2 ^ (k + 1) = 2 * 2 ^ (k + 1))
                (S.sq (2 ^ (k + 1)) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)))) -
            cohomologyCast
              (by
                have h1 : d₁.N - 1 = 2 ^ k := by rw [d₁.hNk]; simp
                have h2 : d₂.N - 1 = 2 ^ (k + 1) := by rw [d₂.hNk]; simp
                rw [h1, h2, Nat.pow_succ]; ring)
              (α.act (3 * 2 ^ k) ⟨a, ha⟩ (2 * 2 ^ k + (d₁.N - 1))
                ((u₁.op).val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)))) -
            cohomologyCast
              (by
                have h2 : d₂.N - 1 = 2 ^ (k + 1) := by rw [d₂.hNk]; simp
                rw [h2, Nat.pow_succ, Nat.pow_succ]; ring)
              (α.act (2 ^ (k + 2)) ⟨c, hc⟩ (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))) ∈
            indeterminacy S α d₂.z d₂.N d₂.hN (2 * 2 ^ (k + 1)))

end HopfInvariantOne.Specs.SecOpsCosetSquaringSplit
