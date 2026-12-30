import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ`

Decomposes `Step23PsiSquareVanish` (`Ψ(y^8) = 0` on `ℂP^∞` for any `k = 2` universal
two-stage Postnikov coset secondary operation `u₂ : UniversalCosetOpK2`) into three
flat, parallel proof obligations:
1. `Step23PsiLift`: CW-approximation lift `g₈ : |Sing(ℂP^∞)| → E₈` of `y^4`.
2. `Step23PsiE8Vanish`: cohomology vanishing `H^q(E₈; ℤ₂) = 0` for `1 ≤ q ≤ 7` and `q = 10`.
3. `Step23PsiKunneth`: Künneth cross-product spanning on `E₈ × E₈` in degrees `≤ 20`,
   plus asymmetry `u × v ≠ v × u` in `H^{20}(X × X; ℤ₂)` for nonzero `u ∈ H^{12}`, `v ∈ H^8`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split

/-- External cohomology cross product `a × b = π₁*(a) ⌣ π₂*(b) ∈ H^{p+q}(X × Y; ℤ₂)`. -/
noncomputable def crossProd {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (a : SingCohomology X p) (b : SingCohomology Y q) :
    SingCohomology (X × Y) (p + q) :=
  cupProduct p q (cohomologyMap ContinuousMap.fst p a) (cohomologyMap ContinuousMap.snd q b)

/-- Submodule of `H^n(X × Y; ℤ₂)` spanned by external cross products `a × b` with `p + q = n`. -/
noncomputable def crossProdSpan (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    Submodule (ZMod 2) (SingCohomology (X × Y) n) :=
  Submodule.span (ZMod 2)
    { z | ∃ (p q : ℕ) (hpq : p + q = n) (a : SingCohomology X p) (b : SingCohomology Y q),
        z = cohomologyCast hpq (crossProd p q a b) }

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_LIFT`): lifting `y^4 ∈ H^8(ℂP^∞; ℤ₂)`
from `|Sing(ℂP^∞)|` into the universal two-stage Postnikov space `E₈`. -/
def Step23PsiLift : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (u₂ : UniversalCosetOpK2 S α σ ι d₂)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      ∃ g₈ : C(GeomReal (singSimpSet CP.space),
          HomotopyFiber (u₂.univ 8 (by omega)).kMap
            ((u₂.univ 8 (by omega)).kMap (emBasepoint 8))),
        cohomologyMap ((homotopyFiberProj _ _).comp g₈) 8 (ι.ι 8) =
          cohomologyMap (geomRealCounit CP.space) 8 (cupPowEven CP.y 4)

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_E8VANISH`): cohomology vanishing
`H^q(E₈; ℤ₂) = 0` for `1 ≤ q ≤ 7` and `q = 10`. -/
def Step23PsiE8Vanish : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (u₂ : UniversalCosetOpK2 S α σ ι d₂),
      let E₈ := HomotopyFiber (u₂.univ 8 (by omega)).kMap
        ((u₂.univ 8 (by omega)).kMap (emBasepoint 8))
      ∀ q : ℕ, ((1 ≤ q ∧ q ≤ 7) ∨ q = 10) → Subsingleton (SingCohomology E₈ q)

/-- Child 3 (`M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_KUNNETH`): Künneth cross-product spanning
on `E₈ × E₈` in degrees `≤ 20`, plus asymmetry `u × v ≠ v × u` in `H^{20}(X × X; ℤ₂)`
for nonzero `u ∈ H^{12}(X; ℤ₂)` and `v ∈ H^8(X; ℤ₂)`. -/
def Step23PsiKunneth : Prop :=
  (∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (u₂ : UniversalCosetOpK2 S α σ ι d₂),
      let E₈ := HomotopyFiber (u₂.univ 8 (by omega)).kMap
        ((u₂.univ 8 (by omega)).kMap (emBasepoint 8))
      ∀ n : ℕ, n ≤ 20 → crossProdSpan E₈ E₈ n = ⊤) ∧
  (∀ {X : Type} [TopologicalSpace X]
      (u : SingCohomology X 12) (v : SingCohomology X 8),
      u ≠ 0 → v ≠ 0 →
      crossProd 12 8 u v ≠ cohomologyCast (by omega : 8 + 12 = 12 + 8) (crossProd 8 12 v u))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
