import HopfInvariantOne.Specs.SecOpsCalcV3FamAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamBase.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamTransfer.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3Fam

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.Chapter4V2SecOpsAux
open HopfInvariantOne.Specs.SecOpsCalcV3Aux
open HopfInvariantOne.Specs.SecOpsCalcV3Std
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux

/-- Reduction of `M10M_SYS_VAL_FAM` from the two flat child cards:
`M10M_SYS_VAL_FAMBASE` (existence of a standard-cycle particular operation with the
Theorem 4.5.1 evaluations) and `M10M_SYS_VAL_FAMTRANS` (independence of the choice of
standard cycle). -/
private theorem fam_of_children (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (α : SteenrodAction S) (hα : SteenrodActionProps S α)
    (σ : SuspensionStructure S) (hσ : SuspensionPropsV3 S σ)
    (hBase : BaseEvalStatement S α σ) (hTrans : TransferStatement S α σ) :
    ∃ f : PhiFamily S α σ, FamilyEvalStd S α σ (assembleSystem S α σ f) := by
  classical
  have hData : ∀ k (hk : 3 ≤ k), StdOpData S α σ k hk := fun k hk =>
    Classical.choice (hBase hS hα hσ k hk)
  let f : PhiFamily S α σ :=
    { op := fun k hk z N hN J hcut hz hrel hNk hJk =>
        if hstd : z k = HopfInvariantOne.Specs.SteenrodAlgebra.sq 1 then
          Classical.choose
            (hTrans hS hα hσ k hk (hData k hk)
              { z := z, N := N, hN := hN, J := J, hcut := hcut, hz := hz, hrel := hrel,
                hNk := hNk, hJk := hJk, hstd := hstd })
        else zeroSecondaryOp S α σ z N hN J }
  refine ⟨f, ?_, ?_⟩
  · intro k hk z N hN J hcut hz hrel hNk hJk hstd CP hCP
    subst N
    subst J
    simp only [assembleSystem]
    rw [dif_pos (by exact ⟨hk, trivial⟩)]
    simp only [f]
    rw [dif_pos hstd]
    have hspec := Classical.choose_spec
      (hTrans hS hα hσ k hk (hData k hk)
        { z := z, N := 2 ^ k + 1, hN := hN, J := k, hcut := hcut, hz := hz,
          hrel := hrel, hNk := rfl, hJk := rfl, hstd := hstd })
    exact hspec.1 rfl rfl CP hCP
  · intro k k' hk0 hk' hkk' z N hN J hcut hz hrel hNk hJk hstd CP hCP
    subst N
    subst J
    by_cases hk3 : 3 ≤ k
    · simp only [assembleSystem]
      rw [dif_pos (by exact ⟨hk3, trivial⟩)]
      simp only [f]
      rw [dif_pos hstd]
      have hspec := Classical.choose_spec
        (hTrans hS hα hσ k hk3 (hData k hk3)
          { z := z, N := 2 ^ k + 1, hN := hN, J := k, hcut := hcut, hz := hz,
            hrel := hrel, hNk := rfl, hJk := rfl, hstd := hstd })
      exact hspec.2 rfl rfl k' hk0 hk' hkk' CP hCP
    · simp only [assembleSystem]
      rw [dif_neg]
      · rfl
      · intro hcond
        exact hk3 hcond.1

theorem famStatement :
    ∀ (S : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquareOperations),
      HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquaresAxioms S →
      ∀ (α : HopfInvariantOne.Specs.SecondaryOpsV2.SteenrodAction S),
        HopfInvariantOne.Specs.SecondaryOpsV2.SteenrodActionProps S α →
        ∀ (σ : HopfInvariantOne.Specs.SecondaryOpsV2.SuspensionStructure S),
          HopfInvariantOne.Specs.SecondaryOpsV3.SuspensionPropsV3 S σ →
          ∃ f : HopfInvariantOne.Specs.SecOpsCalcV3Aux.PhiFamily S α σ,
            HopfInvariantOne.Specs.SecOpsCalcV3Std.FamilyEvalStd S α σ
              (HopfInvariantOne.Specs.SecOpsCalcV3Aux.assembleSystem S α σ f) := by
  intro S hS α hα σ hσ
  exact fam_of_children S hS α hα σ hσ
    (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamBase.baseEval S α σ)
    (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamTransfer.transfer S α σ)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3Fam
