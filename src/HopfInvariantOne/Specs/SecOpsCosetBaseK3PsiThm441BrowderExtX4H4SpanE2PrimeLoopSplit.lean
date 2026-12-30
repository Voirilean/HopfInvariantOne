import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux

/-!
# Split contracts for `M10M_BROWDER_X4_NONPRIM_H4SPAN_E2PRIME_LOOP`

Decomposes `PsiE2PrimeEvalLoopSurj4` into three flat, independent proof obligations:
1. `PsiE2PrimeLowCohomAndSq`: `E'_2` is 2-connected, `H^3(E'_2; ℤ₂) = ℤ₂{u_3}`, and `u_3 ∪ u_3 ≠ 0`.
2. `PsiE2PrimeCWKillH3`: any pointed map `W → E'_2` from a finite reduced 2-connected CW complex
   factors through a finite reduced 2-connected CW complex `W'` whose `H^3(W'; ℤ₂)` is spanned by
   the pullback of `u_3`.
3. `PathPullbackRelSurj5`: for any 2-connected space `B` with `H^3(B; ℤ₂) = ℤ₂{u_3}`,
   `u_3 ∪ u_3 ≠ 0`, and `HasCWKillH3 b₀ u_3`, the path-space projection
   `H^5(B, {b₀}; ℤ₂) → H^5(P_{b₀} B, ΩB; ℤ₂)` is surjective.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeLoopSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux

/-- The canonical degree-3 class `u_3 = (p'_2)^*(ι_3) ∈ H^3(E'_2; ℤ₂)`. -/
noncomputable def psiE2PrimeU3
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    SingCohomology (psiE2Prime S σ ι ψ) 3 :=
  cohomologyMap
    (homotopyFiberProj (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3)))
    3 (ι.ι 3)

/-- Any pointed map from a finite reduced 2-connected CW complex `W` to `B` factors through a
finite reduced 2-connected CW complex `W'` whose `H^3(W'; ℤ₂)` is spanned by the pullback of `u_3`. -/
def HasCWKillH3 {B : Type} [TopologicalSpace B] (b₀ : B)
    (u₃ : SingCohomology B 3) : Prop :=
  ∀ (W : PointedSpace), IsFinReducedCW 2 W →
    ∀ (f : C(W.space, B)), f W.base = b₀ →
      ∃ (W' : PointedSpace) (j : C(W.space, W'.space)) (f' : C(W'.space, B)),
        IsFinReducedCW 2 W' ∧
        j W.base = W'.base ∧
        f' W'.base = b₀ ∧
        f'.comp j = f ∧
        (∀ y : SingCohomology W'.space 3,
          ∃ a : ZMod 2, y = a • cohomologyMap f' 3 u₃)

/-- Child 1 (`M10M_BROWDER_X4_E2P_LOOP_COHOM`): `E'_2` is 2-connected, `H^3(E'_2; ℤ₂)` is
spanned by `u_3`, and `u_3 ∪ u_3 ≠ 0` in `H^6(E'_2; ℤ₂)`. -/
def PsiE2PrimeLowCohomAndSq : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι),
      IsNConnected 2 (psiE2Prime S σ ι ψ) ∧
      (∀ x : SingCohomology (psiE2Prime S σ ι ψ) 3,
        ∃ a : ZMod 2, x = a • psiE2PrimeU3 S σ ι ψ) ∧
      cupProduct 3 3 (psiE2PrimeU3 S σ ι ψ) (psiE2PrimeU3 S σ ι ψ) ≠ 0

/-- Child 2 (`M10M_BROWDER_X4_E2P_LOOP_CW_EXT`): `E'_2` satisfies `HasCWKillH3`. -/
def PsiE2PrimeCWKillH3 : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι),
      HasCWKillH3 (psiE2PrimeBase S σ ι ψ) (psiE2PrimeU3 S σ ι ψ)

/-- Child 3 (`M10M_BROWDER_X4_E2P_LOOP_CW_SURJ`): degree-5 relative path-space surjectivity
for any 2-connected space `B` with `H^3(B; ℤ₂) = ℤ₂{u_3}`, `u_3 ∪ u_3 ≠ 0`, and `HasCWKillH3`. -/
def PathPullbackRelSurj5 : Prop :=
  ∀ {B : Type} [TopologicalSpace B] (b₀ : B) (u₃ : SingCohomology B 3),
    IsNConnected 2 B →
    (∀ x : SingCohomology B 3, ∃ a : ZMod 2, x = a • u₃) →
    cupProduct 3 3 u₃ u₃ ≠ 0 →
    HasCWKillH3 b₀ u₃ →
    Function.Surjective
      (relCohomologyMap (homotopyFiberProj (ContinuousMap.id B) b₀)
        (Set.mapsTo_preimage (homotopyFiberProj (ContinuousMap.id B) b₀) {b₀}) 5)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeLoopSplit
