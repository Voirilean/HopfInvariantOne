import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_THM441`

Decomposes Adams 1960, Addendum to §4.4 (`UniversalPsiThm441`: `Ψ(y) = y^3` on `ℂP^∞`) into
three flat, parallel proof obligations on the loop space `Ω E_3` of the degree-3 universal
two-stage Postnikov example `E_3` of `Ψ`:
1. `PsiLoopCompat`: `u_2 ∈ InDomainPsi` and `ψ.val 2 u_2 - v_6 ∈ indeterminacyPsi` on `Ω E_3`.
2. `PsiLoopBrowderCongr`: Liulevicius–Browder congruence `v_6 - u_2^3 ∈ indeterminacyPsi` on `Ω E_3`.
3. `PsiLoopCPLift`: existence of a lift `g : |Sing(ℂP^∞)| → Ω E_3` with `g^* u_2 = counit^* y`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit

/-- The degree-3 universal two-stage Postnikov total space `E_3` for `Ψ`. -/
abbrev psiE3 (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) : Type :=
  HomotopyFiber (ψ.univ 3 (by decide)).kMap ((ψ.univ 3 (by decide)).kMap (emBasepoint 3))

/-- The canonical basepoint `e_3 = (b_3, const)` of `E_3`. -/
def psiE3Base (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) : psiE3 S σ ι ψ :=
  ⟨(emBasepoint 3, ContinuousMap.const _ ((ψ.univ 3 (by decide)).kMap (emBasepoint 3))), rfl, rfl⟩

/-- The based loop space `Ω(E_3, e_3)` used in Adams Addendum §§2–3 (`E_2 ≃ Ω E_3`). -/
abbrev psiLoopSpace (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) : Type :=
  LoopSpace (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)

/-- The looped fundamental class `u_2 = σ⁻¹((p_3 ∘ evalLoop)^* ι_3) ∈ H^2(Ω E_3; ℤ₂)`. -/
noncomputable def psiLoopU2 (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    SingCohomology (psiLoopSpace S σ ι ψ) 2 :=
  (σ.susp 2 (by decide)).symm
    (cohomologyMap
      ((homotopyFiberProj _ _).comp (evalLoop (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)))
      3 (ι.ι 3))

/-- The looped universal secondary class `v_6 = σ⁻¹(evalLoop^* φ_3) ∈ H^6(Ω E_3; ℤ₂)`. -/
noncomputable def psiLoopV6 (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    SingCohomology (psiLoopSpace S σ ι ψ) 6 :=
  (σ.susp 6 (by decide)).symm
    (cohomologyMap (evalLoop (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ))
      7 (ψ.univ 3 (by decide)).φ)

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_COMPAT`): `u_2 ∈ InDomainPsi` and
`ψ.val 2 u_2 - v_6 ∈ indeterminacyPsi S 2` on `Ω E_3`. -/
def PsiLoopCompat : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι),
      InDomainPsi S 2 (psiLoopU2 S σ ι ψ) ∧
      ψ.val 2 (psiLoopU2 S σ ι ψ) - psiLoopV6 S σ ι ψ ∈ indeterminacyPsi S 2

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER`): Adams Addendum (pp. 101–103)
Liulevicius–Browder primitive-element congruence `v_6 - u_2^3 ∈ indeterminacyPsi S 2` on `Ω E_3`. -/
def PsiLoopBrowderCongr : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι),
      psiLoopV6 S σ ι ψ -
        cohomologyCast (by norm_num : 2 * 3 = 2 + 4) (cupPowEven (psiLoopU2 S σ ι ψ) 3) ∈
        indeterminacyPsi S 2

/-- Child 3 (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_CPLIFT`): existence of a lift
`g : |Sing(ℂP^∞)| → Ω E_3` pulling back `u_2` to `(geomRealCounit ℂP^∞)^* y`. -/
def PsiLoopCPLift : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      ∃ g : C(GeomReal (singSimpSet CP.space), psiLoopSpace S σ ι ψ),
        cohomologyMap g 2 (psiLoopU2 S σ ι ψ) =
          cohomologyMap (geomRealCounit CP.space) 2 CP.y

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
