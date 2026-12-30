import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.Excision.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.FiveLemma
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Inj.SuspMaps
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Inj.JoinMaps

/-!
# Vanishing of `(loopHopfSwap Y y₀)* : H⁵(Σ(ΩY)) → H⁵(ΩY * ΩY)` under Degree-4 Primitivity

Proves that if every `w : SingCohomology (LoopSpace Y y₀) 4` is primitive for `loopMul Y y₀`,
then `cohomologyMap (loopHopfSwap Y y₀) 5 = 0`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Inj

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimP2Split
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision

noncomputable section

private lemma suspHeight_loopHopfSwap (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    (j : Join (LoopSpace Y y₀) (LoopSpace Y y₀)) :
    suspHeight (loopHopfSwap Y y₀ j) = joinHeight j := by
  refine Quot.inductionOn j ?_
  rintro ⟨x, y, s⟩
  simp [suspHeight, joinHeight, loopHopfSwap]

private lemma cohomologyMap_comp_apply {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (g : C(B, C)) (f : C(A, B)) (k : ℕ) (x : SingCohomology C k) :
    cohomologyMap (g.comp f) k x = cohomologyMap f k (cohomologyMap g k x) :=
  congrArg (fun L => L x) (cohomologyMap_comp g f k)

private lemma relCohomologyMap_comp_apply {X₁ X₂ X₃ : Type} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace X₃]
    {A₁ : Set X₁} {A₂ : Set X₂} {A₃ : Set X₃}
    (g : C(X₂, X₃)) (hg : Set.MapsTo g A₂ A₃)
    (f : C(X₁, X₂)) (hf : Set.MapsTo f A₁ A₂) (k : ℕ) (x : RelSingCohomology X₃ A₃ k) :
    relCohomologyMap (g.comp f) (hg.comp hf) k x =
      relCohomologyMap f hf k (relCohomologyMap g hg k x) :=
  congrArg (fun L => L x) (relCohomologyMap_comp g hg f hf k)

/-- If every degree-4 class on `ΩY` is primitive for `loopMul Y y₀`, then the swapped Hopf
construction `loopHopfSwap Y y₀ : ΩY * ΩY → Σ(ΩY)` induces the zero map on `H⁵`. -/
theorem cohomologyMap_loopHopfSwap_five_eq_zero (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    (hprim : ∀ w : SingCohomology (LoopSpace Y y₀) 4,
      cohomologyMap (loopMul Y y₀) 4 w =
        cohomologyMap ContinuousMap.fst 4 w + cohomologyMap ContinuousMap.snd 4 w)
    (ξ : SingCohomology (Suspension (LoopSpace Y y₀)) 5) :
    cohomologyMap (loopHopfSwap Y y₀) 5 ξ = 0 := by
  let X := LoopSpace Y y₀
  let H : C(Join X X, Suspension X) := loopHopfSwap Y y₀
  have hH_lower : Set.MapsTo H (joinLower X) (suspOpenLower X) := by
    intro j hj
    change suspHeight (H j) < 2 / 3
    rw [suspHeight_loopHopfSwap]; exact hj
  have hH_compl : Set.MapsTo H (joinHalf X)ᶜ (suspHalf X)ᶜ := by
    intro j hj
    change ¬ (suspHeight (H j) < 1 / 2)
    rw [suspHeight_loopHopfSwap]; exact hj
  let H_U : C(↥((joinHalf X)ᶜ), ↥((suspHalf X)ᶜ)) := restrictPairMap H hH_compl
  have hH_U_exc : Set.MapsTo H_U (joinExcSub X) (suspExcSub X) :=
    fun j hj => hH_lower hj
  -- Step 1: Lift `ξ` to `η ∈ H⁵(Σ X, suspOpenLower X)`.
  haveI : Subsingleton (SingCohomology (↥(suspOpenLower X)) 5) :=
    subsingleton_coho_suspOpenLower (constLoop Y y₀) 4
  have hξ_ker : ξ ∈ LinearMap.ker (cohomologyMap (subtypeIncl (suspOpenLower X)) 5) := by
    rw [LinearMap.mem_ker]
    exact Subsingleton.elim _ _
  rw [← range_relToAbsMap_eq_ker_pullback (Suspension X) (suspOpenLower X) 5] at hξ_ker
  rcases hξ_ker with ⟨η, hη⟩
  -- Step 2: Pull `η` back to `( (suspHalf X)ᶜ, suspExcSub X )` and write it as `δ w₀`.
  let j_S : C(↥((suspHalf X)ᶜ), Suspension X) := subtypeIncl (suspHalf X)ᶜ
  have hj_S : Set.MapsTo j_S (suspExcSub X) (suspOpenLower X) := fun _ hx => hx
  let j_J : C(↥((joinHalf X)ᶜ), Join X X) := subtypeIncl (joinHalf X)ᶜ
  have hj_J : Set.MapsTo j_J (joinExcSub X) (joinLower X) := fun _ hx => hx
  haveI : Subsingleton (SingCohomology (↥((suspHalf X)ᶜ)) 5) :=
    subsingleton_coho_suspHalf_compl (constLoop Y y₀) 4
  have hη_ker : relCohomologyMap j_S hj_S 5 η ∈
      LinearMap.ker (relToAbsMap (↥((suspHalf X)ᶜ)) (suspExcSub X) 5) := by
    rw [LinearMap.mem_ker]
    exact Subsingleton.elim _ _
  rw [← range_connectingMap_eq_ker_relToAbsMap (↥((suspHalf X)ᶜ)) (suspExcSub X) 4] at hη_ker
  rcases hη_ker with ⟨w₀, hw₀⟩
  -- Step 3: Factor `w₀ = (suspBandProj X)* w` using the homotopy `suspBandIncl ∘ suspBandProj ≃ id`.
  let w : SingCohomology X 4 := cohomologyMap (suspBandIncl X) 4 w₀
  have hw₀_eq : cohomologyMap (suspBandProj X) 4 w = w₀ := by
    dsimp only [w]
    rw [← cohomologyMap_comp_apply,
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance
        (suspBand_homotopy X) 4,
      cohomologyMap_id]; rfl
  -- Step 4: Express `(H_U|_{exc})* (suspBandProj* w)` via `p_J : joinExcSub X → X × X`.
  let p_J : C(↥(joinExcSub X), X × X) :=
    ((joinLowerProj X).comp (restrictPairMap j_J hj_J)).prodMk
      ((joinUpperProj X).comp (subtypeIncl (joinExcSub X)))
  have hmul_pJ : (loopMul Y y₀).comp p_J =
      (suspBandProj X).comp (restrictPairMap H_U hH_U_exc) := by
    ext ⟨⟨j, hj1⟩, hj2⟩
    refine Quot.inductionOn j (fun ⟨x, y, s⟩ h1 h2 => ?_) hj1 hj2
    let z : X := loopMul Y y₀ (y, x)
    have hz1 : Quot.mk (SuspRel (X := X)) (z, s) ∈ (suspHalf X)ᶜ := hH_compl h1
    have hz2 : Quot.mk (SuspRel (X := X)) (z, s) ∈ suspOpenLower X := hH_lower (hj_J h2)
    refine Eq.trans ?_ (suspBandProj_mk (X := X) z s hz1 hz2).symm
    change loopMul Y y₀ (joinLowerProj X ⟨Quot.mk _ (x, y, s), h2⟩,
      joinUpperProj X ⟨Quot.mk _ (x, y, s), h1⟩) = loopMul Y y₀ (y, x)
    congr 1
    exact Prod.ext (joinLowerProjFun_mk x y s h2) (joinUpperProjFun_mk x y s h1)
  have hpull_eq :
      cohomologyMap (restrictPairMap H_U hH_U_exc) 4 w₀ =
        cohomologyMap (restrictPairMap j_J hj_J) 4 (cohomologyMap (joinLowerProj X) 4 w) +
        cohomologyMap (subtypeIncl (joinExcSub X)) 4 (cohomologyMap (joinUpperProj X) 4 w) := by
    rw [← hw₀_eq, ← cohomologyMap_comp_apply, ← hmul_pJ, cohomologyMap_comp_apply, hprim w,
      map_add, ← cohomologyMap_comp_apply ContinuousMap.fst p_J,
      ← cohomologyMap_comp_apply ContinuousMap.snd p_J]
    have hfst : ContinuousMap.fst.comp p_J = (joinLowerProj X).comp (restrictPairMap j_J hj_J) := by
      ext j; rfl
    have hsnd : ContinuousMap.snd.comp p_J = (joinUpperProj X).comp (subtypeIncl (joinExcSub X)) := by
      ext j; rfl
    rw [hfst, hsnd, cohomologyMap_comp_apply, cohomologyMap_comp_apply]
  -- Step 5: Apply `δ` on `( (joinHalf X)ᶜ, joinExcSub X )` and cancel excision `j_J`.
  have hcomm_H : H.comp j_J = j_S.comp H_U := by ext j; rfl
  have hexc_eq :
      relCohomologyMap j_J hj_J 5 (relCohomologyMap H hH_lower 5 η) =
        relCohomologyMap j_J hj_J 5
          (connectingMap (Join X X) (joinLower X) 4 (cohomologyMap (joinLowerProj X) 4 w)) := by
    have h1 : relCohomologyMap j_J hj_J 5 (relCohomologyMap H hH_lower 5 η) =
        relCohomologyMap H_U hH_U_exc 5 (relCohomologyMap j_S hj_S 5 η) := by
      rw [← relCohomologyMap_comp_apply H hH_lower j_J hj_J,
        ← relCohomologyMap_comp_apply j_S hj_S H_U hH_U_exc]
      exact congrArg (fun L => L η)
        (SerreCWCellExcision.relCohomologyMap_congr hcomm_H (hH_lower.comp hj_J) (hj_S.comp hH_U_exc) 5)
    rw [h1, ← hw₀, connectingMap_natural H_U hH_U_exc 4 w₀, hpull_eq, map_add]
    have hvan : connectingMap (↥((joinHalf X)ᶜ)) (joinExcSub X) 4
        (cohomologyMap (subtypeIncl (joinExcSub X)) 4 (cohomologyMap (joinUpperProj X) 4 w)) = 0 := by
      have hmem : cohomologyMap (subtypeIncl (joinExcSub X)) 4
          (cohomologyMap (joinUpperProj X) 4 w) ∈
          LinearMap.ker (connectingMap (↥((joinHalf X)ᶜ)) (joinExcSub X) 4) := by
        rw [← range_pullback_eq_ker_connectingMap]
        exact ⟨cohomologyMap (joinUpperProj X) 4 w, rfl⟩
      exact hmem
    rw [hvan, add_zero, connectingMap_natural j_J hj_J 4]
  have hexc_inj : Function.Injective (relCohomologyMap j_J hj_J 5) :=
    (HopfInvariantOne.Impl.Cohomology.Excision.bundle.excision
      (joinHalf X) (joinLower X) (closure_joinHalf_subset_interior X) 5).1
  have hrel_eq : relCohomologyMap H hH_lower 5 η =
      connectingMap (Join X X) (joinLower X) 4 (cohomologyMap (joinLowerProj X) 4 w) :=
    hexc_inj hexc_eq
  -- Step 6: Apply `relToAbsMap` to conclude `H* ξ = 0`.
  rw [← hη, relToAbsMap_natural H hH_lower 5 η, hrel_eq]
  have hmem : connectingMap (Join X X) (joinLower X) 4 (cohomologyMap (joinLowerProj X) 4 w) ∈
      LinearMap.ker (relToAbsMap (Join X X) (joinLower X) 5) := by
    rw [← range_connectingMap_eq_ker_relToAbsMap]
    exact ⟨cohomologyMap (joinLowerProj X) 4 w, rfl⟩
  exact hmem

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Inj
