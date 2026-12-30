import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimP2Split
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.OpenTriad.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Inj.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Cup.Basic

/-!
# Reduction of `M10M_BROWDER_X4_NONPRIM_P2` to `P2_INJ` and `P2_CUP`

Combines `LoopP2TriadInjective` (`M10M_BROWDER_X4_NONPRIM_P2_INJ`),
`LoopP2RelCupNonzero` (`M10M_BROWDER_X4_NONPRIM_P2_CUP`), and the open-triad small-chains
isomorphism `openTriadSmall` to prove `LoopSqZeroExistsNonPrim`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.CupSquareFromSlicesAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimP2Split
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.OpenTriad

private lemma lift_of_subsingleton {X : Type} [TopologicalSpace X] (B : Set X) (k : ℕ)
    [Subsingleton (SingCohomology (↥B) k)] (u : SingCohomology X k) :
    ∃ v : RelSingCohomology X B k, relToAbsMap X B k v = u := by
  rcases HopfInvariantOne.Impl.Cohomology.PairLES.bundle.long_exact_sequence_pair with ⟨δ, hδ⟩
  have hpair := hδ X B
  have hu_ker : u ∈ LinearMap.ker (cohomologyMap (subtypeIncl B) k) := by
    rw [LinearMap.mem_ker]
    exact Subsingleton.elim _ 0
  rw [← (hpair.2 k).1] at hu_ker
  exact hu_ker

theorem loopSqZeroExistsNonPrim : LoopSqZeroExistsNonPrim := by
  intro S σ hS hσ Y _ y₀ z hz2 u hu2
  by_contra hAllPrim
  push_neg at hAllPrim
  have hTriad :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Inj.Basic.loopP2TriadInjective
      Y y₀
  rcases hTriad with ⟨hOpen1, hOpen2, hSub1, hSub2, hInjOfPrim⟩
  have hInj := hInjOfPrim hAllPrim
  let zP : SingCohomology (LoopP2 Y y₀) 3 := cohomologyMap (loopP2Eval Y y₀) 3 z
  have hcup_zP : cupProduct 3 3 zP zP = 0 := by
    dsimp only [zP]
    rw [← cupProduct_natural, hz2, map_zero]
  have hrel_eq : cohomologyMap (loopP2Inr Y y₀) 3 zP = cohomologyMap (evalLoop Y y₀) 3 z := by
    dsimp only [zP]
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, loopP2Eval_comp_inr]
  have hu_ne : (σ.susp 2 (by decide)).symm (cohomologyMap (loopP2Inr Y y₀) 3 zP) ≠ 0 := by
    rw [hrel_eq]
    intro h0
    apply hu2
    change cupProduct 2 2 u u = 0
    have hu0 : u = 0 := h0
    rw [hu0, LinearMap.map_zero]
  haveI : Subsingleton (SingCohomology (↥(loopP2OpenLower Y y₀)) 3) := hSub1
  haveI : Subsingleton (SingCohomology (↥(loopP2OpenUpper Y y₀)) 3) := hSub2
  obtain ⟨α₁, hα₁⟩ := lift_of_subsingleton (loopP2OpenLower Y y₀) 3 zP
  obtain ⟨α₂, hα₂⟩ := lift_of_subsingleton (loopP2OpenUpper Y y₀) 3 zP
  have hbij := openTriadSmall.bijective_relSumToRel (LoopP2 Y y₀)
    (loopP2OpenLower Y y₀) (loopP2OpenUpper Y y₀) hOpen1 hOpen2 6
  obtain ⟨γ, hγ⟩ := hbij.2 (relCupToSumSucc 2 2 α₁ α₂)
  have hγ_abs :
      relToAbsMap (LoopP2 Y y₀) (loopP2OpenLower Y y₀ ∪ loopP2OpenUpper Y y₀) 6 γ = 0 := by
    rw [← relSumToAbsMap_comp_relSumToRelMap, hγ]
    exact (relSumToAbsMap_relCupToSumSucc 2 2 α₁ α₂).trans (by rw [hα₁, hα₂, hcup_zP])
  have hγ_zero : γ = 0 := hInj (by rw [hγ_abs, map_zero])
  have hcup_zero : relCupToSumSucc 2 2 α₁ α₂ = 0 := by
    rw [← hγ, hγ_zero, map_zero]
  exact HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Cup.Basic.loopP2RelCupNonzero
    S σ hS hσ Y y₀ zP α₁ α₂ hα₁ hα₂ hu_ne hcup_zero

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Basic
