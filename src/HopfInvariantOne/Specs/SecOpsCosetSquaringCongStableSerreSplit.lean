import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_SQUARING_CONG_STABLE_SERRE`

Decomposes `CosetSquaringStableSerre` on the universal `2(k + 1)`-stage Postnikov fibration
`F'' -> E'' -> K(ℤ₂, 3 · 2^{k+1})` (`k ≥ 3`) into three flat, independent proof obligations:
1. `CosetSquaringStableSerreLift`: stable Serre cycle lifting on `E''` for `2 ≤ N ≤ 2^{k+2}`.
2. `CosetSquaringStableSerreKer`: exactness `ker(i''^*) ⊆ im(p''^*)` in degree `5 · 2^{k+1}`.
3. `CosetSquaringStableSerreEMSpan`: Serre Theorem 2 span
   `H^{5·2^{k+1}}(K(ℤ₂, 3·2^{k+1}); ℤ₂) = A_{2^{k+2}} · ι_{3·2^{k+1}}`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSerreSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit

/-- Child 1 (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_SERRE_LIFT`): stable Serre cycle lifting
on `E''` for `2 ≤ N ≤ 2 ^ (k + 2)`. -/
def CosetSquaringStableSerreLift : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (_hk : 3 ≤ k)
      (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1)))
      (N : ℕ) (hN_lo : 2 ≤ N) (_hN_hi : N ≤ 2 ^ (k + 2))
      (w : Fin (2 * (k + 1)) → SteenrodAlgebra)
      (hw_deg : ∀ i : Fin (2 * (k + 1)),
        (N < degC0'' k i → w i = 0) ∧ w i ∈ steenrodDegreePiece (N - degC0'' k i)),
      ∑ i : Fin (2 * (k + 1)), w i * Specs.SteenrodAlgebra.sq (degC0'' k i) = 0 →
      ∃ ψ : SingCohomology
          (HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
          (3 * 2 ^ (k + 1) + (N - 1)),
        cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
          (3 * 2 ^ (k + 1) + (N - 1)) ψ =
          ∑ i : Fin (2 * (k + 1)),
            multiCoefAct S α k (3 * 2 ^ (k + 1)) N (by omega) w hw_deg i
              (multiLoopClass S σ ι k (3 * 2 ^ (k + 1))
                (by have := Nat.two_pow_pos (k + 1); omega)
                (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))) i)

/-- Child 2 (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_SERRE_KER`): exactness
`ker(i''^*) ⊆ im(p''^*)` in degree `5 * 2 ^ (k + 1)` on `E''`. -/
def CosetSquaringStableSerreKer : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (_hk : 3 ≤ k)
      (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1)))
      (D : SingCohomology
        (HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
        (5 * 2 ^ (k + 1))),
      cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
        (5 * 2 ^ (k + 1)) D = 0 →
      ∃ z : SingCohomology (emSpace (3 * 2 ^ (k + 1))) (5 * 2 ^ (k + 1)),
        D = cohomologyMap
          (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
          (5 * 2 ^ (k + 1)) z

/-- Child 3 (`M10M_SQFAM_COSET_SQUARING_CONG_STABLE_SERRE_EMSPAN`): Serre Theorem 2 span
`H^{5·2^{k+1}}(K(ℤ₂, 3·2^{k+1}); ℤ₂) = A_{2^{k+2}} · ι_{3·2^{k+1}}`. -/
def CosetSquaringStableSerreEMSpan : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (k : ℕ) (_hk : 3 ≤ k)
      (z : SingCohomology (emSpace (3 * 2 ^ (k + 1))) (5 * 2 ^ (k + 1))),
      ∃ (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece (2 ^ (k + 2))),
        z = cohomologyCast
          (by rw [Nat.pow_succ]; ring :
            3 * 2 ^ (k + 1) + 2 ^ (k + 2) = 5 * 2 ^ (k + 1))
          (α.act (2 ^ (k + 2)) ⟨c, hc⟩ (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1))))

end HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSerreSplit
