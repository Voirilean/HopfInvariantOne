import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_THM441_CPLIFT`

Decomposes `PsiLoopCPLift` (the universal lift `g : |Sing(ℂP^∞)| → Ω E_3` realizing `counit^* y`)
into two flat, independent topological obligations:
1. `PsiCPLiftSuspMap`: construct `f_3 : Σ|Sing(X)| → K(ℤ₂, 3)` sending both poles to `emBasepoint 3`
   with `f_3^*(ι_3) = σ(counit^* u)`.
2. `PsiSuspEMNullHtpy`: any map `h : Σ|S| → K(ℤ₂, q)` (`q ≥ 2`) fixing both poles at `b_0` with
   `h^*(ι_q) = 0` is homotopic rel poles to `const b_0`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_CPLIFT_SUSPMAP`): realization of the suspended
class `σ(counit^* u)` on `Σ|Sing(X)|` by a continuous map to `K(ℤ₂, 3)` sending both poles to
`emBasepoint 3`. -/
def PsiCPLiftSuspMap : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (X : Type) [TopologicalSpace X] (u : SingCohomology X 2),
      ∃ f₃ : C(Suspension (GeomReal (singSimpSet X)), emSpace 3),
        (∀ x, f₃ (Quot.mk SuspRel (x, 0)) = emBasepoint 3 ∧
              f₃ (Quot.mk SuspRel (x, 1)) = emBasepoint 3) ∧
        cohomologyMap f₃ 3 (ι.ι 3) =
          σ.susp 2 (by decide) (cohomologyMap (geomRealCounit X) 2 u)

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_CPLIFT_NULLHTPY`): any map
`h : Σ|S| → K(ℤ₂, q)` (`q ≥ 2`) sending both suspension poles to `b_0` with `h^*(ι_q) = 0` is
homotopic rel poles to `const b_0`. -/
def PsiSuspEMNullHtpy : Prop :=
  ∀ (ι : EMFundClasses) (S : SimpSet) (q : ℕ), 2 ≤ q →
    ∀ (b₀ : emSpace q) (h : C(Suspension (GeomReal S), emSpace q)),
      (∀ x, h (Quot.mk SuspRel (x, 0)) = b₀ ∧ h (Quot.mk SuspRel (x, 1)) = b₀) →
      cohomologyMap h q (ι.ι q) = 0 →
      ∃ H : ContinuousMap.Homotopy (ContinuousMap.const _ b₀) h,
        ∀ s x, H (s, Quot.mk SuspRel (x, 0)) = b₀ ∧ H (s, Quot.mk SuspRel (x, 1)) = b₀

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftSplit
