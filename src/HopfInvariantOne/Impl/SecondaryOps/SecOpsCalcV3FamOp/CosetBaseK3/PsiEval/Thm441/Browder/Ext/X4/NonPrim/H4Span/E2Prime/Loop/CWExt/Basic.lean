import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeLoopSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.E2PrimePi3

/-!
# Finite 2-Connected CW Extension Killing Extra `H³` Classes over `E'_2`

Proves `PsiE2PrimeCWKillH3`: for any pointed map `f : W → E'_2` from a finite reduced 2-connected
CW complex `W`, there exists a finite reduced 2-connected CW complex `W'` with pointed maps
`j : W → W'` and `f' : W' → E'_2` such that `f' ∘ j = f` and `H³(W'; ℤ₂)` is spanned by
`(f')^*(u_3)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.Basic

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeLoopSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.SphereOps
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.CellOps
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.CellCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.Deg2Sphere
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.E2PrimePi3

noncomputable section

private lemma kill_extra_h3_ind
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
    (g₀ : C(Sphere 3, psiE2Prime S σ ι ψ))
    (hg₀_np : g₀ (northPole 3) = psiE2PrimeBase S σ ι ψ)
    (hg₀_ne : cohomologyMap g₀ 3 (psiE2PrimeU3 S σ ι ψ) ≠ 0) :
    ∀ (n : ℕ) (W : PointedSpace) (hW : IsFinReducedCW 2 W)
      (f : C(W.space, psiE2Prime S σ ι ψ)) (hf : f W.base = psiE2PrimeBase S σ ι ψ)
      (inclS3 : C(Sphere 3, W.space)) (hincl_np : inclS3 (northPole 3) = W.base)
      (hfincl : f.comp inclS3 = g₀),
      Module.finrank (ZMod 2) (SingCohomology W.space 3) ≤ n →
      ∃ (W' : PointedSpace) (j : C(W.space, W'.space)) (f' : C(W'.space, psiE2Prime S σ ι ψ)),
        IsFinReducedCW 2 W' ∧
        j W.base = W'.base ∧
        f' W'.base = psiE2PrimeBase S σ ι ψ ∧
        f'.comp j = f ∧
        (∀ y : SingCohomology W'.space 3,
          ∃ a : ZMod 2, y = a • cohomologyMap f' 3 (psiE2PrimeU3 S σ ι ψ)) := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih W hW f hf inclS3 hincl_np hfincl hn
  let b₀ := psiE2PrimeBase S σ ι ψ
  let u₃ := psiE2PrimeU3 S σ ι ψ
  by_cases hspan : ∀ y : SingCohomology W.space 3, ∃ a : ZMod 2, y = a • cohomologyMap f 3 u₃
  · exact ⟨W, ContinuousMap.id W.space, f, hW, rfl, hf, ContinuousMap.comp_id f, hspan⟩
  · push_neg at hspan
    rcases hspan with ⟨y, hy_not⟩
    obtain ⟨α, hα_np, hα_u, hα_y⟩ :=
      cw_h3_exists_killing_sphere hW (cohomologyMap f 3 u₃) y (fun ⟨a, ha⟩ => hy_not a ha)
    have hfα_np : (f.comp α) (northPole 3) = b₀ := by
      change f (α (northPole 3)) = b₀; rw [hα_np, hf]
    have hfα_ker : cohomologyMap (f.comp α) 3 u₃ = 0 := by
      rw [cohomologyMap_comp, LinearMap.comp_apply]; exact hα_u
    have hα'_exists : ∃ α' : C(Sphere 3, W.space),
        ContinuousMap.Homotopic (f.comp α') (ContinuousMap.const (Sphere 3) b₀) ∧
        cohomologyMap α' 3 y ≠ 0 := by
      rcases e2Prime_pi3_ker_dichotomy S σ hS hσ ι ψ g₀ hg₀_np hg₀_ne (f.comp α) hfα_np hfα_ker with
        hnull | hsum_null
      · exact ⟨α, hnull, hα_y⟩
      · have hβ_np : (inclS3.comp deg2Sphere3) (northPole 3) = W.base := by
          change inclS3 (deg2Sphere3 (northPole 3)) = W.base
          rw [deg2Sphere3_northPole, hincl_np]
        let α' : C(Sphere 3, W.space) :=
          sphereSum W.base α (inclS3.comp deg2Sphere3) hα_np hβ_np
        have hfα'_eq : f.comp α' =
            sphereSum b₀ (f.comp α) (g₀.comp deg2Sphere3) hfα_np
              (by change g₀ (deg2Sphere3 (northPole 3)) = b₀; rw [deg2Sphere3_northPole, hg₀_np]) := by
          apply ContinuousMap.ext; intro x
          change f (if (swapCoord03 x).1 (Fin.last 3) ≤ 0 then α (collapseLower (swapCoord03 x))
            else inclS3 (deg2Sphere3 (collapseUpper (swapCoord03 x)))) =
            (if (swapCoord03 x).1 (Fin.last 3) ≤ 0 then f (α (collapseLower (swapCoord03 x)))
            else g₀ (deg2Sphere3 (collapseUpper (swapCoord03 x))))
          split_ifs
          · rfl
          · exact congrFun (congrArg DFunLike.coe hfincl) (deg2Sphere3 (collapseUpper (swapCoord03 x)))
        refine ⟨α', by rw [hfα'_eq]; exact hsum_null, ?_⟩
        rw [sphereSum_cohomologyMap, cohomologyMap_comp, LinearMap.comp_apply,
          cohomologyMap_deg2Sphere3_eq_zero S σ hσ, LinearMap.zero_apply, add_zero]
        exact hα_y
    obtain ⟨α', ⟨H⟩, hα'_y⟩ := hα'_exists
    obtain ⟨f_next, hf_next_comp⟩ := mappingCone_extend α' f b₀ H
    let W_next : PointedSpace := attachCell W 3 α'
    have hW_next : IsFinReducedCW 2 W_next := IsFinReducedCW.attach hW 3 (by decide) α'
    have hf_next_base : f_next W_next.base = b₀ := by
      change (f_next.comp (mappingConeInr α')) W.base = b₀
      rw [hf_next_comp]; exact hf
    let inclS3_next : C(Sphere 3, W_next.space) := (mappingConeInr α').comp inclS3
    have hincl_next_np : inclS3_next (northPole 3) = W_next.base := by
      change mappingConeInr α' (inclS3 (northPole 3)) = mappingConeInr α' W.base
      rw [hincl_np]
    have hfincl_next : f_next.comp inclS3_next = g₀ := by
      dsimp only [inclS3_next]
      rw [← ContinuousMap.comp_assoc, hf_next_comp, hfincl]
    haveI : CompactSpace W.space := compactSpace_finReducedCW hW
    haveI : T2Space W.space := t2Space_finReducedCW hW
    haveI : Module.Finite (ZMod 2) (SingCohomology W.space 3) := (cw_h3_finite_and_detect hW).1
    have hlt : Module.finrank (ZMod 2) (SingCohomology W_next.space 3) < n :=
      lt_of_lt_of_le (mappingCone_h3_finrank_lt α' ⟨y, hα'_y⟩).2 hn
    obtain ⟨W', j_rec, f', hW', hj_rec_base, hf'_base, hf'_comp, hspan'⟩ :=
      ih (Module.finrank (ZMod 2) (SingCohomology W_next.space 3)) hlt
        W_next hW_next f_next hf_next_base inclS3_next hincl_next_np hfincl_next le_rfl
    refine ⟨W', j_rec.comp (mappingConeInr α'), f', hW', ?_, hf'_base, ?_, hspan'⟩
    · change j_rec W_next.base = W'.base; exact hj_rec_base
    · rw [← ContinuousMap.comp_assoc, hf'_comp, hf_next_comp]

/-- Main theorem (`M10M_BROWDER_X4_E2P_LOOP_CW_EXT`): `E'_2` satisfies `HasCWKillH3`. -/
theorem psiE2PrimeCWKillH3 : PsiE2PrimeCWKillH3 := by
  intro S σ hS hσ ι ψ W hW f hf
  obtain ⟨g₀, hg₀_np, hg₀_ne⟩ := exists_e2Prime_fund_sphere S σ ι ψ
  let c : C(Sphere 2, W.space) := ContinuousMap.const (Sphere 2) W.base
  obtain ⟨f₁, inclS3, hf₁_comp, hinclS3_np, hf₁_incl⟩ := mappingCone_wedge_sphere f hf g₀ hg₀_np
  let W₁ : PointedSpace := attachCell W 2 c
  have hW₁ : IsFinReducedCW 2 W₁ := IsFinReducedCW.attach hW 2 (by decide) c
  have hf₁_base : f₁ W₁.base = psiE2PrimeBase S σ ι ψ := by
    change (f₁.comp (mappingConeInr c)) W.base = _
    rw [hf₁_comp]; exact hf
  obtain ⟨W', j₂, f', hW', hj₂_base, hf'_base, hf'_comp, hspan'⟩ :=
    kill_extra_h3_ind S σ hS hσ ι ψ g₀ hg₀_np hg₀_ne
      (Module.finrank (ZMod 2) (SingCohomology W₁.space 3))
      W₁ hW₁ f₁ hf₁_base inclS3 hinclS3_np hf₁_incl le_rfl
  refine ⟨W', j₂.comp (mappingConeInr c), f', hW', ?_, hf'_base, ?_, hspan'⟩
  · change j₂ W₁.base = W'.base; exact hj₂_base
  · rw [← ContinuousMap.comp_assoc, hf'_comp, hf₁_comp]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.Basic
