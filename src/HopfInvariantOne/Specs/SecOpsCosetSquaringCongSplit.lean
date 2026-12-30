import HopfInvariantOne.Specs.SecOpsCosetSquaringSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_SQUARING_CONG`

Decomposes Adams §§4.3, 4.5 (`UniversalCosetSquaringCongruence` for `k ≥ 3`) into three flat,
independent proof obligations mirroring the `k = 2` architecture of `SecOpsCosetBaseK3Step23Split`:
1. `SquaringAlgDecomp`: Adams Lemma 4.3.3 (`k ≥ 3`) pure Steenrod algebra decomposition in the
   `2(k + 1)`-generator free `A`-module `C_0''` on degrees `2^r` and `2^{k+1} + 2^r` (`0 ≤ r ≤ k`).
2. `CosetSquaringU1SquareVanish`: vanishing `u₁(y^{2^{k+1}}) = 0` on `ℂP^∞` for `u₁ : UniversalCosetOp`.
3. `CosetSquaringStableRelation`: Adams Theorem 3.7.2 stable two-stage Postnikov realization
   pulled back to `ℂP^∞`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringSplit

/-- Generator degrees of the `2(k + 1)`-generator free `A`-module `C_0''` corresponding to
`(Sq^{2^0}, ..., Sq^{2^k}, Sq^{2^{k+1} + 2^0}, ..., Sq^{2^{k+1} + 2^k})`. -/
def degC0'' (k : ℕ) (i : Fin (2 * (k + 1))) : ℕ :=
  if i.1 < k + 1 then 2 ^ i.1 else 2 ^ (k + 1) + 2 ^ (i.1 - (k + 1))

/-- Adem right-multiplication matrix representing `Sq^{2^r} Sq^{2^{k+1}}` (`0 ≤ r ≤ k + 1`)
in the `2(k + 1)`-generator free `A`-module `C_0''`. -/
structure AdemRightMulMatrix (k : ℕ) : Type where
  entry : Fin (k + 2) → Fin (2 * (k + 1)) → SteenrodAlgebra
  hdeg : ∀ (r : Fin (k + 2)) (i : Fin (2 * (k + 1))),
    (2 ^ r.1 + 2 ^ (k + 1) < degC0'' k i → entry r i = 0) ∧
    entry r i ∈ steenrodDegreePiece (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i)
  hadem : ∀ r : Fin (k + 2),
    Specs.SteenrodAlgebra.sq (2 ^ r.1) * Specs.SteenrodAlgebra.sq (2 ^ (k + 1)) =
      ∑ i : Fin (2 * (k + 1)), entry r i * Specs.SteenrodAlgebra.sq (degC0'' k i)

/-- Inclusion `ι_k : C_0(J = k) → C_0''` placing `(z 0, ..., z k)` in the first `k + 1`
coordinates. -/
def iotaK (k : ℕ) (z : ℕ →₀ SteenrodAlgebra) (i : Fin (2 * (k + 1))) : SteenrodAlgebra :=
  if i.1 < k + 1 then z i.1 else 0

/-- Right-multiplication map `ρ_k : C_0(J = k) → C_0''` induced by `M : AdemRightMulMatrix k`. -/
def rhoK (k : ℕ) (M : AdemRightMulMatrix k) (z : ℕ →₀ SteenrodAlgebra)
    (i : Fin (2 * (k + 1))) : SteenrodAlgebra :=
  ∑ r : Fin (k + 1), z r.1 * M.entry ⟨r.1, by omega⟩ i

/-- Right-multiplication map `ρ_{k+1} : C_0(J = k + 1) → C_0''` induced by `M`. -/
def rhoKSucc (k : ℕ) (M : AdemRightMulMatrix k) (z : ℕ →₀ SteenrodAlgebra)
    (i : Fin (2 * (k + 1))) : SteenrodAlgebra :=
  ∑ r : Fin (k + 2), z r.1 * M.entry r i

/-- Adams Lemma 4.3.3 (`k ≥ 3`) algebraic decomposition data in `C_0''` for a pair of standard
cycles `d₁ : StdCycle S α k` and `d₂ : StdCycle S α (k + 1)`. -/
structure SquaringAlgData (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (k : ℕ) (hk : 3 ≤ k) (d₁ : StdCycle S α k) (d₂ : StdCycle S α (k + 1)) : Type where
  M : AdemRightMulMatrix k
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
  ha0k_cp : ∀ (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
    α.act (3 * 2 ^ k) ⟨a0k, ha0k⟩ (2 * (3 * 2 ^ (k - 1))) (cupPowEven CP.y (3 * 2 ^ (k - 1))) =
      cohomologyCast
        (by
          have hk1 : 2 ^ (k - 1) * 2 = 2 ^ k := by
            rw [← Nat.pow_succ]; congr 1; omega
          linarith
          : 2 * (3 * 2 ^ k) = 2 * (3 * 2 ^ (k - 1)) + 3 * 2 ^ k)
        (cupPowEven CP.y (3 * 2 ^ k))

/-- Child 1 (`M10M_SQFAM_COSET_SQUARING_CONG_ALG`): pure Steenrod algebra decomposition for
Adams Lemma 4.3.3 (`k ≥ 3`). -/
def SquaringAlgDecomp : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α →
    ∀ (k : ℕ) (hk : 3 ≤ k) (d₁ : StdCycle S α k) (d₂ : StdCycle S α (k + 1)),
      Nonempty (SquaringAlgData S α k hk d₁ d₂)

/-- Child 2 (`M10M_SQFAM_COSET_SQUARING_CONG_U1SQ`): vanishing `Φ_{0,k}(y^{2^{k+1}}) = 0` on
`ℂP^∞` for any `k ≥ 3` and universal two-stage Postnikov coset secondary operation `u₁`. -/
def CosetSquaringU1SquareVanish : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k) (d₁ : StdCycle S α k)
      (u₁ : UniversalCosetOp S α σ ι k hk d₁)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      (u₁.op).val (2 * 2 ^ (k + 1)) (cupPowEven CP.y (2 ^ (k + 1))) = 0

/-- Child 3 (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE`): Adams Theorem 3.7.2 stable two-stage
Postnikov relation pulled back to `ℂP^∞` (with universal primary error `c ∈ A_{2^{k+2}}`). -/
def CosetSquaringStableRelation : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k)
      (d₁ : StdCycle S α k) (d₂ : StdCycle S α (k + 1))
      (u₁ : UniversalCosetOp S α σ ι k hk d₁)
      (u₂ : UniversalCosetOp S α σ ι (k + 1) (by omega) d₂)
      (alg : SquaringAlgData S α k hk d₁ d₂),
      ∃ (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece (2 ^ (k + 2))),
        ∀ (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
          (u₂.op).val (2 * 2 ^ (k + 1))
              (cohomologyCast
                (by rw [Nat.pow_succ]; ring : 2 * 2 ^ k + 2 ^ (k + 1) = 2 * 2 ^ (k + 1))
                (S.sq (2 ^ (k + 1)) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)))) -
            cohomologyCast
              (by
                have h1 : d₁.N - 1 = 2 ^ k := by rw [d₁.hNk]; simp
                have h2 : d₂.N - 1 = 2 ^ (k + 1) := by rw [d₂.hNk]; simp
                rw [h1, h2, Nat.pow_succ]; ring)
              (α.act (3 * 2 ^ k) ⟨alg.a0k, alg.ha0k⟩ (2 * 2 ^ k + (d₁.N - 1))
                ((u₁.op).val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)))) -
            cohomologyCast
              (by
                have h1 : d₁.N - 1 = 2 ^ k := by rw [d₁.hNk]; simp
                have h2 : d₂.N - 1 = 2 ^ (k + 1) := by rw [d₂.hNk]; simp
                rw [h1, h2, Nat.pow_succ]; ring)
              (α.act (2 ^ k) ⟨alg.a0k', alg.ha0k'⟩ (2 * 2 ^ (k + 1) + (d₁.N - 1))
                ((u₁.op).val (2 * 2 ^ (k + 1)) (cupPowEven CP.y (2 ^ (k + 1))))) -
            cohomologyCast
              (by
                have h2 : d₂.N - 1 = 2 ^ (k + 1) := by rw [d₂.hNk]; simp
                rw [h2, Nat.pow_succ, Nat.pow_succ]; ring)
              (α.act (2 ^ (k + 2)) ⟨c, hc⟩ (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))) ∈
            indeterminacy S α d₂.z d₂.N d₂.hN (2 * 2 ^ (k + 1))

end HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
