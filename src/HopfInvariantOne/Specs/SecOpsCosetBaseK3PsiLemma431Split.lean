import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_LEMMA431`

Decomposes Adams §4.3 Lemma 4.3.1 on `ℂP^∞` (`UniversalPsiLemma431CP`:
`Φ_{0,2}(y^4) = Sq^6(Ψ(y))` in `H^{12}(ℂP^∞; ℤ₂)`) into two flat, parallel proof obligations:
1. `Lemma431AlgDecomp`: purely algebraic Steenrod algebra decomposition of the shifted
   relation `rho42 z - Sq^6 · psiZ` into three even-degree cycles of `C_0(Ψ)`, plus the
   degree-4 classification `z 0 = Sq^4 + c₀ • (Sq^3 * Sq^1)`.
2. `Lemma431StableRelation`: Adams Theorem 3.7.1 / two-stage Postnikov stable relation
   `Φ_{0,2}(Sq^4 Sq^2 u) - Sq^6(Ψ(u)) ∈ Q^{12}(Φ_{0,2}, X) + Sq^6(Q^6(Ψ, X))` for any space `X`
   with vanishing odd cohomology and any `u ∈ H^2(X; ℤ₂)` in `InDomainPsi`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431Split

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit

/-- The coefficient vector `(Sq^4, Sq^2, Sq^1)` defining Adams's auxiliary operation `Ψ`
for the Adem relation `Sq^4 Sq^1 + Sq^2 Sq^3 + Sq^1 Sq^4 = 0`. -/
def psiZ (i : Fin 3) : SteenrodAlgebra :=
  match i.1 with
  | 0 => SteenrodAlgebra.sq 4
  | 1 => SteenrodAlgebra.sq 2
  | _ => SteenrodAlgebra.sq 1

/-- Even-degree cycle `w₀ = (Sq^1, 0, 0)` of internal degree `2` in `C_0(Ψ)`. -/
def psiCycle0 (i : Fin 3) : SteenrodAlgebra :=
  match i.1 with
  | 0 => SteenrodAlgebra.sq 1
  | _ => 0

/-- Even-degree cycle `w₁ = (0, Sq^1, 0)` of internal degree `4` in `C_0(Ψ)`. -/
def psiCycle1 (i : Fin 3) : SteenrodAlgebra :=
  match i.1 with
  | 1 => SteenrodAlgebra.sq 1
  | _ => 0

/-- Even-degree cycle `w₂ = (0, Sq^7, Sq^6)` of internal degree `10` in `C_0(Ψ)`. -/
def psiCycle2 (i : Fin 3) : SteenrodAlgebra :=
  match i.1 with
  | 1 => SteenrodAlgebra.sq 7
  | 2 => SteenrodAlgebra.sq 6
  | _ => 0

/-- Left-shifted coefficient vector `ρ_{4,2}(z)` expressing `d_1(z) · Sq^4 Sq^2` in terms of
`(Sq^1, Sq^3, Sq^4)` via the Adem identities:
`Sq^1 (Sq^4 Sq^2) = Sq^4 Sq^3`,
`Sq^2 (Sq^4 Sq^2) = Sq^7 Sq^1 + Sq^5 Sq^3 + Sq^4 Sq^4`,
`Sq^4 (Sq^4 Sq^2) = Sq^6 Sq^3 Sq^1 + Sq^7 Sq^3`. -/
def rho42 (z : ℕ →₀ SteenrodAlgebra) (i : Fin 3) : SteenrodAlgebra :=
  match i.1 with
  | 0 => z 1 * SteenrodAlgebra.sq 7 + z 2 * (SteenrodAlgebra.sq 6 * SteenrodAlgebra.sq 3)
  | 1 => z 0 * SteenrodAlgebra.sq 4 + z 1 * SteenrodAlgebra.sq 5 + z 2 * SteenrodAlgebra.sq 7
  | _ => z 1 * SteenrodAlgebra.sq 4

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_L431_ALG`): purely algebraic Steenrod algebra
decomposition for Adams §4.3 Lemma 4.3.1. -/
def Lemma431AlgDecomp : Prop :=
  ∀ (z : ℕ →₀ SteenrodAlgebra),
    FreeHomogDeg z 5 →
    (∀ r : ℕ, 2 < r → z r = 0) →
    IsMinimalCycle z →
    z 2 = SteenrodAlgebra.sq 1 →
    ∃ (c₀ : ZMod 2),
      z 0 = SteenrodAlgebra.sq 4 + c₀ • (SteenrodAlgebra.sq 3 * SteenrodAlgebra.sq 1) ∧
      ∃ (b₀ b₁ b₂ : SteenrodAlgebra),
        b₀ ∈ steenrodDegreePiece 9 ∧
        b₁ ∈ steenrodDegreePiece 7 ∧
        b₂ ∈ steenrodDegreePiece 1 ∧
        ∀ i : Fin 3,
          rho42 z i =
            SteenrodAlgebra.sq 6 * psiZ i +
              b₀ * psiCycle0 i + b₁ * psiCycle1 i + b₂ * psiCycle2 i

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_L431_STABLE`): stable two-stage Postnikov relation
modulo indeterminacy for any space `X` with vanishing odd mod 2 cohomology and any `u ∈ H^2(X)`
in `InDomainPsi`. -/
def Lemma431StableRelation : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (u₂ : UniversalCosetOpK2 S α σ ι d₂)
      (ψ : UniversalPsiOp S σ ι)
      (b₀ b₁ b₂ : SteenrodAlgebra),
      b₀ ∈ steenrodDegreePiece 9 →
      b₁ ∈ steenrodDegreePiece 7 →
      b₂ ∈ steenrodDegreePiece 1 →
      (∀ i : Fin 3,
        rho42 d₂.z i =
          SteenrodAlgebra.sq 6 * psiZ i +
            b₀ * psiCycle0 i + b₁ * psiCycle1 i + b₂ * psiCycle2 i) →
      ∀ (X : Type) [TopologicalSpace X],
        (∀ k : ℕ, Subsingleton (SingCohomology X (2 * k + 1))) →
        ∀ (u : SingCohomology X 2), InDomainPsi S 2 u →
          u₂.op.val (2 * 2 ^ 2) (S.sq 4 4 (S.sq 2 2 u)) -
            cohomologyCast
              (by
                have hN : d₂.N - 1 = 2 ^ 2 := by rw [d₂.hNk]; simp
                rw [hN]; norm_num : (2 + 4) + 6 = 2 * 2 ^ 2 + (d₂.N - 1))
              (S.sq 6 (2 + 4) (ψ.val 2 u)) ∈
          indeterminacy S α d₂.z d₂.N d₂.hN (2 * 2 ^ 2) ⊔
            Submodule.map
              ((cohomologyCast
                (by
                  have hN : d₂.N - 1 = 2 ^ 2 := by rw [d₂.hNk]; simp
                  rw [hN]; norm_num : (2 + 4) + 6 = 2 * 2 ^ 2 + (d₂.N - 1))).toLinearMap.comp
                (S.sq 6 (2 + 4)))
              (indeterminacyPsi S 2)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431Split
