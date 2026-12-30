import HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_SQUARING_CONG_ALG`

Decomposes Adams Lemma 4.3.3 (`SquaringAlgDecomp` for `k ≥ 3`) into three flat, independent
purely algebraic proof obligations:
1. `AdemRightMulMatrixExists`: existence of `M : AdemRightMulMatrix k` for all `k ≥ 3`.
2. `SquaringAlgDecompSpan`: existence of the cycle decomposition `SquaringAlgDataRaw` in `C_0''`
   for any `M : AdemRightMulMatrix k` and standard cycles `d₁`, `d₂`.
3. `SquaringAlgDecompEval`: evaluation of the leading coefficient `a0k ∈ A_{3·2^k}` on
   `y^{3·2^{k-1}} ∈ H^*(ℂP^∞; ℤ₂)`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit

/-- Child 1 (`M10M_SQFAM_COSET_SQUARING_CONG_ALG_MATRIX`): existence of the Adem
right-multiplication matrix `M : AdemRightMulMatrix k` for every `k ≥ 3`. -/
def AdemRightMulMatrixExists : Prop :=
  ∀ (k : ℕ), 3 ≤ k → Nonempty (AdemRightMulMatrix k)

/-- Raw cycle decomposition data in `C_0''` for a fixed `M : AdemRightMulMatrix k` and
standard cycles `d₁`, `d₂`, without the `ℂP^∞` action identity `ha0k_cp`. -/
structure SquaringAlgDataRaw (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (k : ℕ) (hk : 3 ≤ k) (M : AdemRightMulMatrix k)
    (d₁ : StdCycle S α k) (d₂ : StdCycle S α (k + 1)) : Type where
  a0k : SteenrodAlgebra
  ha0k : a0k ∈ steenrodDegreePiece (3 * 2 ^ k)
  a0k' : SteenrodAlgebra
  ha0k' : a0k' ∈ steenrodDegreePiece (2 ^ k)
  numAux : ℕ
  N : Fin numAux → ℕ
  hN_range : ∀ j : Fin numAux,
    (Even (N j) ∧ 2 ≤ N j ∧ N j ≤ 2 ^ (k + 2)) ∨
    N j = 2 ^ (k + 1) + 1 ∨
    (∃ r : ℕ, 2 ≤ r ∧ r < k ∧ (N j = 2 ^ r + 1 ∨ N j = 2 ^ (k + 1) + 2 ^ r + 1))
  w : Fin numAux → Fin (2 * (k + 1)) → SteenrodAlgebra
  hw_deg : ∀ (j : Fin numAux) (i : Fin (2 * (k + 1))),
    (N j < degC0'' k i → w j i = 0) ∧ w j i ∈ steenrodDegreePiece (N j - degC0'' k i)
  hw_cyc : ∀ j : Fin numAux,
    ∑ i : Fin (2 * (k + 1)), w j i * Specs.SteenrodAlgebra.sq (degC0'' k i) = 0
  b : Fin numAux → SteenrodAlgebra
  hb : ∀ j : Fin numAux, b j ∈ steenrodDegreePiece (2 ^ (k + 2) + 1 - N j)
  hdecomp : ∀ i : Fin (2 * (k + 1)),
    rhoKSucc k M d₂.z i =
      a0k * iotaK k d₁.z i + a0k' * rhoK k M d₁.z i + ∑ j : Fin numAux, b j * w j i

/-- Child 2 (`M10M_SQFAM_COSET_SQUARING_CONG_ALG_SPAN`): existence of the raw cycle
decomposition in `C_0''` for any `M : AdemRightMulMatrix k` and standard cycles `d₁`, `d₂`. -/
def SquaringAlgDecompSpan : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α →
    ∀ (k : ℕ) (hk : 3 ≤ k) (M : AdemRightMulMatrix k)
      (d₁ : StdCycle S α k) (d₂ : StdCycle S α (k + 1)),
      Nonempty (SquaringAlgDataRaw S α k hk M d₁ d₂)

/-- Child 3 (`M10M_SQFAM_COSET_SQUARING_CONG_ALG_EVAL`): `ℂP^∞` action identity for the
leading coefficient `a0k ∈ A_{3·2^k}` of any raw cycle decomposition in `C_0''`. -/
def SquaringAlgDecompEval : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α →
    ∀ (k : ℕ) (hk : 3 ≤ k) (M : AdemRightMulMatrix k)
      (d₁ : StdCycle S α k) (d₂ : StdCycle S α (k + 1))
      (raw : SquaringAlgDataRaw S α k hk M d₁ d₂)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      α.act (3 * 2 ^ k) ⟨raw.a0k, raw.ha0k⟩ (2 * (3 * 2 ^ (k - 1)))
          (cupPowEven CP.y (3 * 2 ^ (k - 1))) =
        cohomologyCast
          (by
            have hk1 : 2 ^ (k - 1) * 2 = 2 ^ k := by
              rw [← Nat.pow_succ]; congr 1; omega
            linarith
            : 2 * (3 * 2 ^ k) = 2 * (3 * 2 ^ (k - 1)) + 3 * 2 ^ k)
          (cupPowEven CP.y (3 * 2 ^ k))

end HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSplit
