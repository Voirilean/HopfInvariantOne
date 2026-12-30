import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6Split
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.EM2Deg13
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.EM2RP2
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.LoopEquiv

/-!
# Low-Degree Mod 2 Cohomology of `ΩK(ℤ₂, 3)` and `ΩF'_2 = Ω²K(ℤ₂, 4)`

Assembles `psiLoopE2PrimeKer6EM2Cohom : PsiLoopE2PrimeKer6EM2Cohom` by transporting the low-degree
mod 2 cohomology of `emSpace 2` (`EM2Deg13`, `EM2RP2`) along the cohomology equivalences
`etaEMBase 2 : emSpace 2 → ΩK(ℤ₂, 3)` and `etaEMLoop2 b₀ : emSpace 2 → Ω²K(ℤ₂, 4)` (`LoopEquiv`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6Split
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.EM2Deg13
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.EM2RP2
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.LoopEquiv
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund

private lemma transfer_em2_lowDeg
    (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S) (ι : EMFundClasses)
    {Z : Type} [TopologicalSpace Z] (f : C(emSpace 2, Z)) (c₂ : SingCohomology Z 2)
    (hbij : ∀ q, 1 ≤ q → Function.Bijective (cohomologyMap f q))
    (hc₂ : cohomologyMap f 2 c₂ = ι.ι 2) :
    Subsingleton (SingCohomology Z 1) ∧
    (∀ x : SingCohomology Z 2, ∃ a : ZMod 2, x = a • c₂) ∧
    (∀ x : SingCohomology Z 3, ∃ a : ZMod 2, x = a • S.sq 1 2 c₂) ∧
    (∀ x : SingCohomology Z 4, ∃ a : ZMod 2, x = a • cupProduct 2 2 c₂ c₂) := by
  haveI : Subsingleton (SingCohomology (emSpace 2) 1) := emSpace2_H1_subsingleton
  refine ⟨Function.Injective.subsingleton (hbij 1 (by decide)).1, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨a, ha⟩ := emSpace2_H2_span ι (cohomologyMap f 2 x)
    refine ⟨a, (hbij 2 (by decide)).1 ?_⟩
    rw [map_smul, hc₂, ha]
  · intro x
    obtain ⟨a, ha⟩ := emSpace2_H3_span S hS ι (cohomologyMap f 3 x)
    refine ⟨a, (hbij 3 (by decide)).1 ?_⟩
    have hnat : cohomologyMap f 3 (S.sq 1 2 c₂) = S.sq 1 2 (cohomologyMap f 2 c₂) :=
      (hS.natural 1 f 2 c₂).symm
    rw [map_smul, hnat, hc₂, ha]
  · intro x
    obtain ⟨a, ha⟩ := emSpace2_H4_span S hS ι (cohomologyMap f 4 x)
    refine ⟨a, (hbij 4 (by decide)).1 ?_⟩
    have hcup : cohomologyMap f 4 (cupProduct 2 2 c₂ c₂) =
        cupProduct 2 2 (cohomologyMap f 2 c₂) (cohomologyMap f 2 c₂) :=
      cupProduct_natural f 2 2 c₂ c₂
    rw [map_smul, hcup, hc₂, ha]

/-- Main theorem for `M10M_BROWDER_KER_E2PRIME_KER6_EM2_COHOM`. -/
theorem psiLoopE2PrimeKer6EM2Cohom : PsiLoopE2PrimeKer6EM2Cohom := by
  intro S σ hS hσ ι ψ
  obtain ⟨hB1, hB2, hB3, hB4⟩ := transfer_em2_lowDeg S hS ι (etaEMBase 2) (psiLoopEM3Class2 S σ ι)
    (fun q hq => etaEMBase_cohomology_bijective 2 (by decide) q hq)
    (cohomologyMap_etaEMBase_psiLoopEM3Class2 S σ hσ ι)
  obtain ⟨hF1, hF2, hF3, hF4⟩ := transfer_em2_lowDeg S hS ι
    (etaEMLoop2 (psiK0Map S σ ι ψ (emBasepoint 3))) (psiLoopF2PrimeClass2 S σ ι ψ)
    (fun q hq => etaEMLoop2_cohomology_bijective (psiK0Map S σ ι ψ (emBasepoint 3)) q hq)
    (cohomologyMap_etaEMLoop2_psiLoopF2PrimeClass2 S σ hσ ι ψ)
  have hB7 : ∀ a c : ZMod 2,
      a • cupProduct 4 3
            (cupProduct 2 2 (psiLoopEM3Class2 S σ ι) (psiLoopEM3Class2 S σ ι))
            (S.sq 1 2 (psiLoopEM3Class2 S σ ι)) +
      c • cupProduct 2 5
            (psiLoopEM3Class2 S σ ι)
            (S.sq 2 3 (S.sq 1 2 (psiLoopEM3Class2 S σ ι))) = 0 →
      a = 0 ∧ c = 0 := by
    intro a c h0
    apply emSpace2_H7_indep S hS ι a c
    let g := etaEMBase 2
    let c₂ := psiLoopEM3Class2 S σ ι
    have hc₂ : cohomologyMap g 2 c₂ = ι.ι 2 := cohomologyMap_etaEMBase_psiLoopEM3Class2 S σ hσ ι
    have hmap1 : cohomologyMap g 7 (cupProduct 4 3 (cupProduct 2 2 c₂ c₂) (S.sq 1 2 c₂)) =
        cupProduct 4 3 (cupProduct 2 2 (ι.ι 2) (ι.ι 2)) (S.sq 1 2 (ι.ι 2)) := by
      have h1 : cohomologyMap g 7 (cupProduct 4 3 (cupProduct 2 2 c₂ c₂) (S.sq 1 2 c₂)) =
          cupProduct 4 3 (cohomologyMap g 4 (cupProduct 2 2 c₂ c₂)) (cohomologyMap g 3 (S.sq 1 2 c₂)) :=
        cupProduct_natural g 4 3 _ _
      have h2 : cohomologyMap g 4 (cupProduct 2 2 c₂ c₂) =
          cupProduct 2 2 (cohomologyMap g 2 c₂) (cohomologyMap g 2 c₂) :=
        cupProduct_natural g 2 2 _ _
      have h3 : cohomologyMap g 3 (S.sq 1 2 c₂) = S.sq 1 2 (cohomologyMap g 2 c₂) :=
        (hS.natural 1 g 2 c₂).symm
      rw [h1, h2, h3, hc₂]
    have hmap2 : cohomologyMap g 7 (cupProduct 2 5 c₂ (S.sq 2 3 (S.sq 1 2 c₂))) =
        cupProduct 2 5 (ι.ι 2) (S.sq 2 3 (S.sq 1 2 (ι.ι 2))) := by
      have h1 : cohomologyMap g 7 (cupProduct 2 5 c₂ (S.sq 2 3 (S.sq 1 2 c₂))) =
          cupProduct 2 5 (cohomologyMap g 2 c₂) (cohomologyMap g 5 (S.sq 2 3 (S.sq 1 2 c₂))) :=
        cupProduct_natural g 2 5 _ _
      have h2 : cohomologyMap g 5 (S.sq 2 3 (S.sq 1 2 c₂)) =
          S.sq 2 3 (cohomologyMap g 3 (S.sq 1 2 c₂)) :=
        (hS.natural 2 g 3 _).symm
      have h3 : cohomologyMap g 3 (S.sq 1 2 c₂) = S.sq 1 2 (cohomologyMap g 2 c₂) :=
        (hS.natural 1 g 2 c₂).symm
      rw [h1, h2, h3, hc₂]
    have h1 := congrArg (cohomologyMap g 7) h0
    rw [map_zero, map_add, map_smul, map_smul, hmap1, hmap2] at h1
    exact h1
  exact ⟨hB1, hB2, hB3, hB4, hB7, hF1, hF2, hF3, hF4⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.Basic
