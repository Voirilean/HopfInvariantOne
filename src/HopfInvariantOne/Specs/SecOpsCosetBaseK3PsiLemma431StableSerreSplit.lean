import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_L431_STABLE_SERRE`

Decomposes `Lemma431StableSerre` into two flat, independent proof obligations:
1. `Lemma431StableSerreLifts`: Serre exact-sequence fiber lifts `θ₀ ∈ H¹⁵(E_{Ψ,14})`,
   `θ₁ ∈ H¹⁷(E_{Ψ,14})`, `θ₂ ∈ H²³(E_{Ψ,14})` and `ker(incl*) ⊆ im(proj*)` in `H²⁴(E_{Ψ,14})`.
2. `Lemma431StableSerreEMSpan`: Serre (1953) Theorem 2 in stable degree 24 on `K(ℤ₂, 14)`,
   `H²⁴(K(ℤ₂, 14); ℤ₂) = A₁₀ · ι₁₄`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSerreSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSplit

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_L431_STABLE_SERRE_LIFTS`):
Serre fiber lifts `θ₀, θ₁, θ₂` and `ker(incl*) ⊆ im(proj*)` in `H²⁴(E_{Ψ,14}; ℤ₂)`. -/
def Lemma431StableSerreLifts : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι),
      let U := ψ.univ 14 (by omega)
      (∃ θ₀ : SingCohomology (HomotopyFiber U.kMap (U.kMap (emBasepoint 14))) 15,
        cohomologyMap (homotopyFiberIncl U.kMap (emBasepoint 14)) 15 θ₀ =
          cohomologyCast deg_psi0
            (S.sq 1 (14 + psiDeg 0 - 1)
              (psiLoopClass S σ ι 14 (by omega) (U.kMap (emBasepoint 14)) 0))) ∧
      (∃ θ₁ : SingCohomology (HomotopyFiber U.kMap (U.kMap (emBasepoint 14))) 17,
        cohomologyMap (homotopyFiberIncl U.kMap (emBasepoint 14)) 17 θ₁ =
          cohomologyCast deg_psi1
            (S.sq 1 (14 + psiDeg 1 - 1)
              (psiLoopClass S σ ι 14 (by omega) (U.kMap (emBasepoint 14)) 1))) ∧
      (∃ θ₂ : SingCohomology (HomotopyFiber U.kMap (U.kMap (emBasepoint 14))) 23,
        cohomologyMap (homotopyFiberIncl U.kMap (emBasepoint 14)) 23 θ₂ =
          cohomologyCast deg_psi1_7
            (S.sq 7 (14 + psiDeg 1 - 1)
              (psiLoopClass S σ ι 14 (by omega) (U.kMap (emBasepoint 14)) 1)) +
          cohomologyCast deg_psi2_6
            (S.sq 6 (14 + psiDeg 2 - 1)
              (psiLoopClass S σ ι 14 (by omega) (U.kMap (emBasepoint 14)) 2))) ∧
      (∀ D : SingCohomology (HomotopyFiber U.kMap (U.kMap (emBasepoint 14))) 24,
        cohomologyMap (homotopyFiberIncl U.kMap (emBasepoint 14)) 24 D = 0 →
        ∃ b : SingCohomology (emSpace 14) 24,
          D = cohomologyMap (homotopyFiberProj U.kMap (U.kMap (emBasepoint 14))) 24 b)

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_L431_STABLE_SERRE_EMSPAN`):
Serre (1953) Theorem 2 in stable degree 24 on `K(ℤ₂, 14)`:
`H²⁴(K(ℤ₂, 14); ℤ₂) = A₁₀ · ι₁₄`. -/
def Lemma431StableSerreEMSpan : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α →
    ∀ (ι : EMFundClasses) (b : SingCohomology (emSpace 14) 24),
      ∃ (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece 10),
        b = cohomologyCast (by omega : 14 + 10 = 24) (α.act 10 ⟨c, hc⟩ 14 (ι.ι 14))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSerreSplit
