import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_KER`

Decomposes `PsiLoopFiberKerSpan` (Adams Addendum §4.4, pp. 101–103) into three flat,
independent proof obligations via the intermediate fibration
`E'_2 = hofib(k_0 : K(ℤ₂, 3) → K(ℤ₂, 4))` and the residual looped fiber product
`Y_{4,5} = Ω²K(ℤ₂, 6) × Ω²K(ℤ₂, 7)`:
1. `PsiLoopProdSplit`: CW-approximated product splitting
   `Φ : |Sing(ΩE'_2)| × Y_{4,5} → ΩE_3` inducing cohomology isomorphisms in all degrees.
2. `PsiLoopProdKunneth`: mod 2 Künneth decomposition on `|Sing(ΩE'_2)| × Y_{4,5}` in degrees `2, 4, 6`.
3. `PsiLoopE2PrimeProps`: cohomology of `ΩE'_2` in degrees `2` and `6` and `ker((Ωi'_2)^*)`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit

/-- First coordinate `k_0 : K(ℤ₂, 3) → K(ℤ₂, 4)` of the degree-3 classifying map of `Ψ`. -/
def psiK0Map (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    C(emSpace 3, emSpace 4) :=
  (emPsiProdProj 3 0).comp (ψ.univ 3 (by decide)).kMap

/-- Intermediate two-stage space `E'_2 = hofib(k_0 : K(ℤ₂, 3) → K(ℤ₂, 4))`. -/
abbrev psiE2Prime (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) : Type :=
  HomotopyFiber (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3))

/-- Canonical basepoint of `E'_2`. -/
noncomputable def psiE2PrimeBase (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) : psiE2Prime S σ ι ψ :=
  hofibBasepoint (psiK0Map S σ ι ψ) (emBasepoint 3)

/-- Looped intermediate space `ΩE'_2`. -/
abbrev psiLoopE2Prime (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) : Type :=
  LoopSpace (psiE2Prime S σ ι ψ) (psiE2PrimeBase S σ ι ψ)

/-- Constant-loop basepoint of `ΩE'_2`. -/
noncomputable def psiLoopE2PrimeBase (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) : psiLoopE2Prime S σ ι ψ :=
  loopBasepoint (psiE2PrimeBase S σ ι ψ)

/-- Fiber `F'_2 = ΩK(ℤ₂, 4)` of `E'_2 → K(ℤ₂, 3)`. -/
abbrev psiF2Prime (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) : Type :=
  LoopSpace (emSpace 4) (psiK0Map S σ ι ψ (emBasepoint 3))

/-- Constant-loop basepoint of `F'_2`. -/
noncomputable def psiF2PrimeBase (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) : psiF2Prime S σ ι ψ :=
  loopBasepoint (psiK0Map S σ ι ψ (emBasepoint 3))

/-- Looped fiber `ΩF'_2 = Ω²K(ℤ₂, 4)` of `ΩE'_2 → ΩK(ℤ₂, 3)`. -/
abbrev psiLoopF2Prime (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) : Type :=
  LoopSpace (psiF2Prime S σ ι ψ) (psiF2PrimeBase S σ ι ψ)

/-- Looped fiber inclusion `Ωi'_2 : ΩF'_2 → ΩE'_2`. -/
noncomputable def psiLoopE2PrimeIncl (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    C(psiLoopF2Prime S σ ι ψ, psiLoopE2Prime S σ ι ψ) :=
  loopMap (homotopyFiberIncl (psiK0Map S σ ι ψ) (emBasepoint 3)) (psiF2PrimeBase S σ ι ψ)

/-- Canonical degree-2 class `u'_2 ∈ H^2(ΩE'_2; ℤ₂)`. -/
noncomputable def psiLoopU2Prime (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    SingCohomology (psiLoopE2Prime S σ ι ψ) 2 :=
  (σ.susp 2 (by decide)).symm
    (cohomologyMap
      ((homotopyFiberProj _ _).comp (evalLoop (psiE2Prime S σ ι ψ) (psiE2PrimeBase S σ ι ψ)))
      3 (ι.ι 3))

/-- First residual looped fiber factor `Y_4 = Ω²K(ℤ₂, 6)`. -/
abbrev psiLoopY4 (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) : Type :=
  LoopSpace
    (LoopSpace (emSpace 6) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1))
    (loopBasepoint ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1))

/-- Second residual looped fiber factor `Y_5 = Ω²K(ℤ₂, 7)`. -/
abbrev psiLoopY5 (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) : Type :=
  LoopSpace
    (LoopSpace (emSpace 7) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 2))
    (loopBasepoint ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 2))

/-- Residual looped fiber product `Y_{4,5} = Y_4 × Y_5`. -/
abbrev psiLoopY45 (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) : Type :=
  psiLoopY4 S σ ι ψ × psiLoopY5 S σ ι ψ

/-- Basepoint of `Y_{4,5}`. -/
noncomputable def psiLoopY45Base (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) : psiLoopY45 S σ ι ψ :=
  (loopBasepoint (loopBasepoint ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1)),
   loopBasepoint (loopBasepoint ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 2)))

/-- Fundamental degree-4 class on `Y_4 = Ω²K(ℤ₂, 6)`. -/
noncomputable def psiLoopY4Class4 (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    SingCohomology (psiLoopY4 S σ ι ψ) 4 :=
  (σ.susp 4 (by decide)).symm
    (cohomologyMap
      (evalLoop
        (LoopSpace (emSpace 6) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1))
        (loopBasepoint ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1)))
      5
      ((σ.susp 5 (by decide)).symm
        (cohomologyMap
          (evalLoop (emSpace 6) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1))
          6 (ι.ι 6))))

/-- Fundamental degree-4 class `e_4 ∈ H^4(Y_{4,5}; ℤ₂)`. -/
noncomputable def psiLoopY45Class4 (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    SingCohomology (psiLoopY45 S σ ι ψ) 4 :=
  cohomologyMap ContinuousMap.fst 4 (psiLoopY4Class4 S σ ι ψ)

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_KER_SPLIT`): CW-approximated product
splitting `Φ : |Sing(ΩE'_2)| × Y_{4,5} → ΩE_3` inducing cohomology isomorphisms in all degrees
and compatible with `u_2`, `x_4`, and the fiber inclusions. -/
def PsiLoopProdSplit : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι),
      ∃ (x₀ : GeomReal (singSimpSet (psiLoopE2Prime S σ ι ψ)))
        (Φ : C(GeomReal (singSimpSet (psiLoopE2Prime S σ ι ψ)) × psiLoopY45 S σ ι ψ,
               psiLoopSpace S σ ι ψ)),
        (∀ q : ℕ, Function.Bijective (cohomologyMap Φ q)) ∧
        (cohomologyMap (Φ.comp (prodInl (psiLoopY45Base S σ ι ψ))) 2 (psiLoopU2 S σ ι ψ) =
          cohomologyMap (geomRealCounit (psiLoopE2Prime S σ ι ψ)) 2 (psiLoopU2Prime S σ ι ψ)) ∧
        (cohomologyMap (Φ.comp (prodInr x₀)) 2 (psiLoopU2 S σ ι ψ) = 0) ∧
        (∀ ext : PsiLoopFiberExtData S σ ι ψ,
          cohomologyMap (Φ.comp (prodInr x₀)) 4 ext.x₄ = psiLoopY45Class4 S σ ι ψ) ∧
        (∀ (q : ℕ) (z : SingCohomology (psiLoopSpace S σ ι ψ) q),
          cohomologyMap (psiOmegaFiberIncl S σ ι ψ) q z = 0 →
          cohomologyMap (Φ.comp (prodInr x₀)) q z = 0) ∧
        (∀ (q : ℕ) (z : SingCohomology (psiLoopSpace S σ ι ψ) q)
            (c : SingCohomology (psiLoopE2Prime S σ ι ψ) q),
          cohomologyMap (psiOmegaFiberIncl S σ ι ψ) q z = 0 →
          cohomologyMap (geomRealCounit (psiLoopE2Prime S σ ι ψ)) q c =
            cohomologyMap (Φ.comp (prodInl (psiLoopY45Base S σ ι ψ))) q z →
          cohomologyMap (psiLoopE2PrimeIncl S σ ι ψ) q c = 0)

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_KER_KUNNETH`): mod 2 Künneth
decomposition on `|Sing(ΩE'_2)| × Y_{4,5}` in degrees `2`, `4`, and `6`. -/
def PsiLoopProdKunneth : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
      (x₀ : GeomReal (singSimpSet (psiLoopE2Prime S σ ι ψ))),
      ProdCohomSplit x₀ (psiLoopY45Base S σ ι ψ) 2 ∧
      ProdCohomSplit x₀ (psiLoopY45Base S σ ι ψ) 4 ∧
      (∀ z : SingCohomology
          (GeomReal (singSimpSet (psiLoopE2Prime S σ ι ψ)) × psiLoopY45 S σ ι ψ) 6,
        ∃ (a : SingCohomology (GeomReal (singSimpSet (psiLoopE2Prime S σ ι ψ))) 2)
          (b : SingCohomology (psiLoopY45 S σ ι ψ) 4),
          z = cohomologyMap ContinuousMap.fst 6
                (cohomologyMap (prodInl (psiLoopY45Base S σ ι ψ)) 6 z) +
              cohomologyMap ContinuousMap.snd 6
                (cohomologyMap (prodInr x₀) 6 z) +
              cupProduct 2 4
                (cohomologyMap ContinuousMap.fst 2 a)
                (cohomologyMap ContinuousMap.snd 4 b))

/-- Child 3 (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_KER_E2PRIME`): cohomology of `ΩE'_2`
in degrees `2` and `6` and `ker((Ωi'_2)^*)`. -/
def PsiLoopE2PrimeProps : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι),
      (cohomologyMap (psiLoopE2PrimeIncl S σ ι ψ) 2 (psiLoopU2Prime S σ ι ψ) = 0) ∧
      (∀ x : SingCohomology (psiLoopE2Prime S σ ι ψ) 2,
        ∃ a : ZMod 2, x = a • psiLoopU2Prime S σ ι ψ) ∧
      (∀ c : SingCohomology (psiLoopE2Prime S σ ι ψ) 6,
        cohomologyMap (psiLoopE2PrimeIncl S σ ι ψ) 6 c = 0 →
        ∃ a : ZMod 2,
          c = a • cohomologyCast (by norm_num : 2 * 3 = 6)
            (cupPowEven (psiLoopU2Prime S σ ι ψ) 3))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
