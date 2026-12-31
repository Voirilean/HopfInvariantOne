import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSquaring
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqFamSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ActUnique.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqSuspUnique.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CanonicalExist.Basic

/-!
# Reduction of `AdamsSquaringFamilyStatement` to uniqueness of `(S, α, σ)` and canonical existence
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ExistenceSqFam.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSquaring
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqFamSplit

theorem squaringFamily : AdamsSquaringFamilyStatement := by
  intro S α σ hS hα hσ
  obtain ⟨S₀, α₀, σ₀, hS₀, hα₀, hσ₀, hFam⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CanonicalExist.Basic.canonicalAdamsSquaringFamilyExists
  obtain ⟨hSe, hσe⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqSuspUnique.Basic.steenrodSqSuspUnique
      S₀ S σ₀ σ hS₀ hS hσ₀ hσ
  subst hSe
  have hσ_eq : σ₀ = σ := eq_of_heq hσe
  subst hσ_eq
  have hα_eq : α₀ = α :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ActUnique.Basic.steenrodActionUnique
      S₀ α₀ α hα₀ hα
  subst hα_eq
  exact hFam

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ExistenceSqFam.Basic
