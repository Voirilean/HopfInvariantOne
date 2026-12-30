import HopfInvariantOne.Specs.SecOpsCosetModelSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3`

Decomposes Adams §§4.4–4.5 (`UniversalCosetBaseK3`: `Φ_{0,3}(y^8) = y^{12}` on `ℂP^∞`) into
three flat, parallel proof obligations via the `k = 2` universal coset secondary operation
`Ψ = Φ_{0,2}`:
1. `UniversalCosetPsiExists`: existence of a `k = 2` standard cycle `d₂` and `UniversalCosetOpK2`.
2. `UniversalCosetPsiEval`: evaluation `Ψ(y^4) = y^6` on every model of `ℂP^∞`.
3. `UniversalCosetStep23`: squaring step `Φ_{0,3}(y^8) = (Ψ(y^4))^2` on every model of `ℂP^∞`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3Split

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCosetModelSplit

/-- A coset-additive stable secondary operation associated with a `k = 2` standard cycle
`d : StdCycle S α 2` equipped with its Adams universal two-stage Postnikov examples in all
degrees `m ≥ 1` (exact `k = 2` analogue of `UniversalCosetOp`). -/
structure UniversalCosetOpK2 (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (ι : EMFundClasses)
    (d : StdCycle S α 2) : Type 1 where
  op : CosetSecondaryOp S α σ d.z d.N d.hN d.J
  univ : ∀ (m : ℕ) (hm : 1 ≤ m), TwoStageUniversalData S α σ ι d m hm
  compat : ∀ (m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
      (g : C(Y, HomotopyFiber (univ m hm).kMap ((univ m hm).kMap (emBasepoint m)))),
      op.val m (cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m)) -
        cohomologyMap g (m + (d.N - 1)) (univ m hm).φ ∈
        indeterminacy S α d.z d.N d.hN m

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_EXIST`): existence of a `k = 2` standard cycle `d₂`
and universal two-stage Postnikov coset secondary operation `Ψ = Φ_{0,2}`. -/
def UniversalCosetPsiExists : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses),
      ∃ d₂ : StdCycle S α 2, Nonempty (UniversalCosetOpK2 S α σ ι d₂)

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_EVAL`): Adams §4.4 (Theorem 4.4.1) evaluation
`Ψ(y^4) = y^6` on every model of `ℂP^∞`. -/
def UniversalCosetPsiEval : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (u₂ : UniversalCosetOpK2 S α σ ι d₂)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      u₂.op.val (2 * 2 ^ 2) (cupPowEven CP.y (2 ^ 2)) =
        cohomologyCast
          (by
            have hN : d₂.N - 1 = 2 ^ 2 := by rw [d₂.hNk]; simp
            rw [hN]; norm_num)
          (cupPowEven CP.y (2 ^ 2 + 2 ^ 1))

/-- Child 3 (`M10M_SQFAM_COSET_BASE_K3_STEP23`): Adams §4.5 squaring relation
`Φ_{0,3}(y^8) = (Ψ(y^4))^2` on every model of `ℂP^∞`. -/
def UniversalCosetStep23 : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (d₃ : StdCycle S α 3)
      (u₂ : UniversalCosetOpK2 S α σ ι d₂)
      (u₃ : UniversalCosetOp S α σ ι 3 (le_refl 3) d₃)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      u₃.op.val (2 * 2 ^ 3) (cupPowEven CP.y (2 ^ 3)) =
        cohomologyCast
          (by
            have h2 : d₂.N - 1 = 2 ^ 2 := by rw [d₂.hNk]; simp
            have h3 : d₃.N - 1 = 2 ^ 3 := by rw [d₃.hNk]; simp
            rw [h2, h3]; norm_num)
          (cupProduct (2 * 2 ^ 2 + (d₂.N - 1)) (2 * 2 ^ 2 + (d₂.N - 1))
            (u₂.op.val (2 * 2 ^ 2) (cupPowEven CP.y (2 ^ 2)))
            (u₂.op.val (2 * 2 ^ 2) (cupPowEven CP.y (2 ^ 2))))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
