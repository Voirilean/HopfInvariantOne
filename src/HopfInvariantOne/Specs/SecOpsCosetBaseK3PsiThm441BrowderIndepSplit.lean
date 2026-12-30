import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_INDEP`

Decomposes `PsiLoopCrossIndep` into two flat, independent proof obligations:
1. `CupCrossLinearIndep`: general mod 2 Eilenberg-Zilber linear independence of
   symmetric cross-terms in `H^{p+q}(X × X; ℤ₂)` for `1 ≤ p, q`, `p ≠ q`.
2. `PsiLoopU2SqAndFiberNeZero`: nonvanishing of `u₂² ∈ H^4(Ω E_3; ℤ₂)` and the looped
   fiber class `e₄ ∈ H^4(Ω F_3; ℤ₂)`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderIndepSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit

/-- General mod 2 Eilenberg-Zilber linear independence of symmetric cross-terms in
`H^{p+q}(X × X; ℤ₂)` when `1 ≤ p`, `1 ≤ q`, `p ≠ q`, `u ≠ 0`, and `v₁, v₂` are linearly
independent in `H^p(X; ℤ₂)`. -/
def CupCrossLinearIndep : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (p q : ℕ), 1 ≤ p → 1 ≤ q → p ≠ q →
    ∀ (u : SingCohomology X q) (v₁ v₂ : SingCohomology X p),
      u ≠ 0 →
      (∀ c₁ c₂ : ZMod 2, c₁ • v₁ + c₂ • v₂ = 0 → c₁ = 0 ∧ c₂ = 0) →
      ∀ a b : ZMod 2,
        a • (cupProduct p q (cohomologyMap ContinuousMap.fst p v₁)
              (cohomologyMap ContinuousMap.snd q u) +
             cohomologyCast (Nat.add_comm q p)
              (cupProduct q p (cohomologyMap ContinuousMap.fst q u)
                (cohomologyMap ContinuousMap.snd p v₁))) +
        b • (cohomologyCast (Nat.add_comm q p)
              (cupProduct q p (cohomologyMap ContinuousMap.fst q u)
                (cohomologyMap ContinuousMap.snd p v₂)) +
             cupProduct p q (cohomologyMap ContinuousMap.fst p v₂)
              (cohomologyMap ContinuousMap.snd q u)) = 0 →
        a = 0 ∧ b = 0

/-- Nonvanishing of `u₂² ∈ H^4(Ω E_3; ℤ₂)` and the looped fiber class `e₄ ∈ H^4(Ω F_3; ℤ₂)`. -/
def PsiLoopU2SqAndFiberNeZero : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι),
      cupProduct 2 2 (psiLoopU2 S σ ι ψ) (psiLoopU2 S σ ι ψ) ≠ 0 ∧
      psiOmegaFiberClass S σ ι ψ 1 ≠ 0

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderIndepSplit
