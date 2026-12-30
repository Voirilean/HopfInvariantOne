import HopfInvariantOne.Specs.SecOpsCosetBaseK3Split

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_STEP23`

Decomposes Adams §4.5 (`UniversalCosetStep23`: `Φ_{0,3}(y^8) = (Ψ(y^4))^2` on `ℂP^∞`) into
three flat, parallel proof obligations:
1. `Step23AlgDecomp`: Adams Lemma 4.3.3 (`k = 2`) pure Steenrod algebra decomposition in the
   6-generator free `A`-module `C_0''` on degrees `deg6 = ![1, 2, 4, 9, 10, 12]`.
2. `Step23PsiSquareVanish`: vanishing `Ψ(y^8) = 0` in `H^{20}(ℂP^∞; ℤ₂)` for `u₂ : UniversalCosetOpK2`.
3. `Step23StableRelation`: Adams Theorem 3.7.2 stable two-stage Postnikov realization pulled back
   to `ℂP^∞`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split

/-- Generator degrees of the 6-generator free `A`-module `C_0''` corresponding to
`(Sq^1, Sq^2, Sq^4, Sq^9, Sq^{10}, Sq^{12})`. -/
def deg6 : Fin 6 → ℕ := ![1, 2, 4, 9, 10, 12]

/-- Inclusion `ι₂ : C_0(J=2) → C_0''` placing `(z 0, z 1, z 2)` in the first 3 coordinates
(internal degree `5` for `d₂`). -/
def iota2 (z : ℕ →₀ SteenrodAlgebra) : Fin 6 → SteenrodAlgebra :=
  ![z 0, z 1, z 2, 0, 0, 0]

/-- Right-multiplication map `ρ₂ : C_0(J=2) → C_0''` induced by `Sq^{2^r} Sq^8`
(internal degree `13` for `d₂`). -/
def rho2 (z : ℕ →₀ SteenrodAlgebra) : Fin 6 → SteenrodAlgebra :=
  ![z 1 * Specs.SteenrodAlgebra.sq 9 + z 2 * Specs.SteenrodAlgebra.sq 11,
    z 2 * Specs.SteenrodAlgebra.sq 10,
    0,
    z 0,
    z 1,
    z 2]

/-- Right-multiplication map `ρ₃ : C_0(J=3) → C_0''` induced by `Sq^{2^r} Sq^8`
(internal degree `17` for `d₃`). -/
def rho3 (z : ℕ →₀ SteenrodAlgebra) : Fin 6 → SteenrodAlgebra :=
  ![z 1 * Specs.SteenrodAlgebra.sq 9 + z 2 * Specs.SteenrodAlgebra.sq 11 +
      z 3 * Specs.SteenrodAlgebra.sq 15,
    z 2 * Specs.SteenrodAlgebra.sq 10 + z 3 * Specs.SteenrodAlgebra.sq 14,
    z 3 * Specs.SteenrodAlgebra.sq 12,
    z 0,
    z 1,
    z 2]

/-- Adams Lemma 4.3.3 (`k = 2`) algebraic decomposition data in `C_0''` for a pair of standard
cycles `d₂ : StdCycle S α 2` and `d₃ : StdCycle S α 3`. -/
structure Step23AlgData (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (d₂ : StdCycle S α 2) (d₃ : StdCycle S α 3) : Type where
  a02 : SteenrodAlgebra
  ha02 : a02 ∈ steenrodDegreePiece 12
  a02' : SteenrodAlgebra
  ha02' : a02' ∈ steenrodDegreePiece 4
  M : ℕ
  N : Fin M → ℕ
  hN_range : ∀ j : Fin M, (Even (N j) ∧ 2 ≤ N j ∧ N j ≤ 16) ∨ N j = 9
  w : Fin M → Fin 6 → SteenrodAlgebra
  hw_deg : ∀ (j : Fin M) (i : Fin 6),
    (N j < deg6 i → w j i = 0) ∧ w j i ∈ steenrodDegreePiece (N j - deg6 i)
  hw_cyc : ∀ j : Fin M, ∑ i : Fin 6, w j i * Specs.SteenrodAlgebra.sq (deg6 i) = 0
  b : Fin M → SteenrodAlgebra
  hb : ∀ j : Fin M, b j ∈ steenrodDegreePiece (17 - N j)
  hdecomp : ∀ i : Fin 6,
    rho3 d₃.z i = a02 * iota2 d₂.z i + a02' * rho2 d₂.z i + ∑ j : Fin M, b j * w j i
  ha02_cp : ∀ (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
    α.act 12 ⟨a02, ha02⟩ 12 (cupPowEven CP.y 6) =
      cohomologyCast (by omega : 2 * 12 = 12 + 12) (cupPowEven CP.y 12)

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_STEP23_ALG`): pure Steenrod algebra decomposition. -/
def Step23AlgDecomp : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α →
    ∀ (d₂ : StdCycle S α 2) (d₃ : StdCycle S α 3),
      Nonempty (Step23AlgData S α d₂ d₃)

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ`): vanishing `Ψ(y^8) = 0` on `ℂP^∞`. -/
def Step23PsiSquareVanish : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (u₂ : UniversalCosetOpK2 S α σ ι d₂)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      u₂.op.val (2 * 2 ^ 3) (cupPowEven CP.y (2 ^ 3)) = 0

/-- Child 3 (`M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE`): Adams Theorem 3.7.2 stable two-stage
Postnikov realization pulled back to `ℂP^∞`. -/
def Step23StableRelation : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (d₃ : StdCycle S α 3)
      (u₂ : UniversalCosetOpK2 S α σ ι d₂)
      (u₃ : UniversalCosetOp S α σ ι 3 (le_refl 3) d₃)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      ∀ (alg : Step23AlgData S α d₂ d₃),
        ∃ (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece 16)
          (ψ : (j : Fin alg.M) → SingCohomology CP.space (8 + (alg.N j - 1))),
          cohomologyCast (by have h3 : d₃.N - 1 = 8 := (by rw [d₃.hNk]; simp); omega)
            (u₃.op.val (2 * 2 ^ 3) (cupPowEven CP.y (2 ^ 3))) =
          cohomologyCast (by omega : 12 + 12 = 24)
            (α.act 12 ⟨alg.a02, alg.ha02⟩ 12
              (cohomologyCast (by have h2 : d₂.N - 1 = 4 := (by rw [d₂.hNk]; simp); omega)
                (u₂.op.val (2 * 2 ^ 2) (cupPowEven CP.y (2 ^ 2))))) +
          cohomologyCast (by omega : 20 + 4 = 24)
            (α.act 4 ⟨alg.a02', alg.ha02'⟩ 20
              (cohomologyCast (by have h2 : d₂.N - 1 = 4 := (by rw [d₂.hNk]; simp); omega)
                (u₂.op.val (2 * 2 ^ 3) (cupPowEven CP.y (2 ^ 3))))) +
          (∑ j : Fin alg.M,
            cohomologyCast
              (by have := alg.hN_range j; omega : (8 + (alg.N j - 1)) + (17 - alg.N j) = 24)
              (α.act (17 - alg.N j) ⟨alg.b j, alg.hb j⟩ (8 + (alg.N j - 1)) (ψ j))) +
          cohomologyCast (by omega : 8 + 16 = 24)
            (α.act 16 ⟨c, hc⟩ 8 (cupPowEven CP.y 4))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
