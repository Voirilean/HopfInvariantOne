import HopfInvariantOne.Specs.SecOpsCanonicalModel
import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Impl.SteenrodSquares.Main
import HopfInvariantOne.Impl.SecondaryOps.ActionV2.Basic
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV3Nat.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExist.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartan.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Basic

/-!
# Reduction assembly for `M10M_SQFAM_COSET_MODEL`

Instantiates the canonical mainline model `(S, α, σ)` from `SteenrodSquares.Main`, `ActionV2`,
and `SuspensionV3Nat`, then combines the four independent flat proof children:
1. `M10M_SQFAM_COSET_EXIST` (`UniversalCosetOpExists`),
2. `M10M_SQFAM_COSET_CARTAN` (`UniversalCosetCartanPow`),
3. `M10M_SQFAM_COSET_BASE_K3` (`UniversalCosetBaseK3`),
4. `M10M_SQFAM_COSET_SQUARING` (`UniversalCosetSquaringStep`),
to prove `CosetAdamsSquaringFamilyExists`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetModel.Basic

open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCosetModelSplit

theorem cosetAdamsSquaringFamilyExists : CosetAdamsSquaringFamilyExists := by
  obtain ⟨S, hS, _⟩ := HopfInvariantOne.Impl.SteenrodSquares.Main.steenrodSquaresStatement
  obtain ⟨α, hα⟩ := HopfInvariantOne.Impl.SecondaryOps.ActionV2.steenrodActionStatement S hS
  obtain ⟨σ, hσ⟩ := HopfInvariantOne.Impl.SecondaryOps.SuspensionV3Nat.naturalSuspensionStatement S hS
  obtain ⟨ι, hU⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExist.Basic.universalCosetOpExists
      S α σ hS hα hσ
  let fam : ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k), UniversalCosetOp S α σ ι k hk d :=
    fun k hk d => Classical.choice (hU k hk d)
  refine ⟨S, α, σ, hS, hα, hσ, ⟨{
    op := fun k hk d => (fam k hk d).op
    cartan := fun k hk d =>
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartan.Basic.universalCosetCartanPow
        S α σ hS hα hσ ι k hk d (fam k hk d)
    base_k3 := fun d =>
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Basic.universalCosetBaseK3
        S α σ hS hα hσ ι d (fam 3 (le_refl 3) d)
    squaring_step := fun k hk d₁ d₂ CP hCP =>
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Basic.universalCosetSquaringStep
        S α σ hS hα hσ ι k hk d₁ d₂ (fam k hk d₁) (fam (k + 1) (by omega) d₂) CP hCP
  }⟩⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetModel.Basic
