import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_SERRE`

Decomposes `Step23StableSerre` on the universal 6-stage Postnikov fibration
`F'' -> E'' -> K(ℤ₂, 24)` classifying `(Sq^1, Sq^2, Sq^4, Sq^9, Sq^{10}, Sq^{12})` into three
flat, parallel proof obligations:
1. `Step23StableSerreTrans`: existence of the Serre transgression `tau` on degrees `24 ≤ q ≤ 39`,
   exact at the fiber, commuting with `S.sq k`, and sending `sixLoopClass i` to `Sq^{deg6 i}(ι_{24})`.
2. `Step23StableSerreKer`: exactness `ker(i''^*) ⊆ im(p''^*)` in degree 40 on `E''`.
3. `Step23StableSerreEMSpan`: Serre's stable span theorem `H^{40}(K(ℤ₂, 24); ℤ₂) = A_{16} · ι_{24}`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSerreSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit

/-- Serre transgression data on the 23-connected 6-stage universal Postnikov fibration
`F'' -> E'' -> K(ℤ₂, 24)` in the stable range `24 ≤ q ≤ 39`. -/
structure SixStageSerreTransgression (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (k'' : SixStageBase S ι 24) : Type where
  tau : ∀ (q : ℕ), 24 ≤ q → q ≤ 39 →
    SingCohomology (LoopSpace (∀ j : Fin 6, emSpace (24 + deg6 j))
      (k''.kMap (emBasepoint 24))) q →ₗ[ZMod 2]
    SingCohomology (emSpace 24) (q + 1)
  exact_fiber : ∀ (q : ℕ) (hqlo : 24 ≤ q) (hqhi : q ≤ 39)
    (y : SingCohomology (LoopSpace (∀ j : Fin 6, emSpace (24 + deg6 j))
      (k''.kMap (emBasepoint 24))) q),
    tau q hqlo hqhi y = 0 →
    ∃ ψ : SingCohomology (HomotopyFiber k''.kMap (k''.kMap (emBasepoint 24))) q,
      cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint 24)) q ψ = y
  tau_sq : ∀ (k q : ℕ) (hqlo : 24 ≤ q) (hqhi : q + k ≤ 39)
    (y : SingCohomology (LoopSpace (∀ j : Fin 6, emSpace (24 + deg6 j))
      (k''.kMap (emBasepoint 24))) q),
    tau (q + k) (by omega) hqhi (S.sq k q y) =
      cohomologyCast (by omega : (q + 1) + k = (q + k) + 1)
        (S.sq k (q + 1) (tau q hqlo (by omega) y))
  tau_sixLoopClass : ∀ (i : Fin 6),
    tau (24 + deg6 i - 1) (by have := deg6_pos i; omega) (by have := deg6_le i; omega)
      (sixLoopClass S σ ι 24 (by omega) (k''.kMap (emBasepoint 24)) i) =
      cohomologyCast (by have := deg6_pos i; omega : 24 + deg6 i = (24 + deg6 i - 1) + 1)
        (S.sq (deg6 i) 24 (ι.ι 24))

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_SERRE_TRANS`): existence of the Serre
transgression on `F'' -> E'' -> K(ℤ₂, 24)` for `24 ≤ q ≤ 39`. -/
def Step23StableSerreTrans : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k'' : SixStageBase S ι 24),
      Nonempty (SixStageSerreTransgression S σ ι k'')

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_SERRE_KER`): exactness
`ker(i''^*) ⊆ im(p''^*)` in degree 40 on `E''`. -/
def Step23StableSerreKer : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k'' : SixStageBase S ι 24)
      (D : SingCohomology (HomotopyFiber k''.kMap (k''.kMap (emBasepoint 24))) 40),
      cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint 24)) 40 D = 0 →
      ∃ z : SingCohomology (emSpace 24) 40,
        D = cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint 24))) 40 z

/-- Child 3 (`M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_SERRE_EMSPAN`): Serre Theorem 2 in
stable degree 40 on `K(ℤ₂, 24)`: `H^{40}(K(ℤ₂, 24); ℤ₂) = A_{16} · ι_{24}`. -/
def Step23StableSerreEMSpan : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (z : SingCohomology (emSpace 24) 40),
      ∃ (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece 16),
        z = cohomologyCast (by omega : 24 + 16 = 40) (α.act 16 ⟨c, hc⟩ 24 (ι.ι 24))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSerreSplit
