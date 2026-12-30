import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathTrans
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.LES
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.FiveLemma
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5.Sq2Sq1Nonzero
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5.EM2Deg4
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5.AsymSerreInj
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5.AsymSerreSurj

/-!
# Degree-5 Cohomology of `E'_2` (`M10M_BROWDER_X4_NONPRIM_H4SPAN_E2PRIME_H5`)

Proves `PsiE2PrimeH5Span`: every class `x ∈ H^5(E'_2; ℤ₂)` is a `ℤ₂`-multiple of
`Sq^2((p'_2)^*(ι_3))`, where `E'_2 = hofib(k_0 : K(ℤ₂, 3) → K(ℤ₂, 4))`.

## Proof outline
1. **Nontrivial transgression**: `z_0 = Sq^2(ι_4) ∈ H^6(K(ℤ₂, 4))` pulls back to
   `v_0 ∈ H^5(A)` (`A = (p'_2)⁻¹{x_0} ≃ₜ ΩK(ℤ₂, 4)`). By `connectingMap_pathSpace_eq_ev1`,
   asymmetric Serre relative injectivity (`n = 2, m = 2, q = 6 ≤ 6`), and
   `k_0^*(Sq^2(ι_4)) = Sq^2(Sq^1(ι_3)) ≠ 0`, we get `δ(v_0) ≠ 0` in `H^6(E'_2, A)`.
2. **Fiber restriction vanishes**: `evalSuspLoop` is bijective `H^6(K(ℤ₂, 4)) ≃ H^5(ΩK(ℤ₂, 4))`
   (`5 + 1 ≤ 2 * 3`), and `H^6(K(ℤ₂, 4)) = ℤ₂ · Sq^2(ι_4)`, so `H^5(A) = ℤ₂ · v_0`.
   Since `δ(i^*(x)) = 0` and `δ(v_0) ≠ 0`, we must have `i^*(x) = 0`.
3. **Relative lift and base span**: By the pair LES, `x` lifts to `H^5(E'_2, A)`. By
   asymmetric Serre relative surjectivity (`n = 2, m = 2, q = 5 ≤ 5`), it pulls back from
   `H^5(K(ℤ₂, 3), {x_0}) → H^5(K(ℤ₂, 3)) = ℤ₂ · Sq^2(ι_3)`. Naturality of `Sq^2` concludes.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho (cohomologyMap_comp cohomologyMap_id relCohomologyMap_comp)
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision
  (connectingMap_natural restrictPairMap)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5

theorem psiE2PrimeH5Span : PsiE2PrimeH5Span := by
  intro S σ hS hσ ι ψ x
  let k := psiK0Map S σ ι ψ
  let x₀ := emBasepoint 3
  let b₀ := k x₀
  let E := psiE2Prime S σ ι ψ
  let p := homotopyFiberProj k b₀
  let A : Set E := p ⁻¹' {x₀}
  let z₀ : SingCohomology (emSpace 4) 6 := S.sq 2 4 (ι.ι 4)
  let v₀ : SingCohomology (↥A) 5 :=
    cohomologyMap (hofibFiberHomeoLoop k x₀ : C(↥A, Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀)) 5
      (evalSuspLoop S σ b₀ 5 (by decide) z₀)
  -- Step 1: `δ(v₀) ≠ 0` in `H^6(E'_2, A)`.
  have hδv₀ : connectingMap E A 5 v₀ ≠ 0 := by
    let P := HomotopyFiber (ContinuousMap.id (emSpace 4)) b₀
    let p_P := homotopyFiberProj (ContinuousMap.id (emSpace 4)) b₀
    obtain ⟨z_rel, hz_rel⟩ := (relToAbsMap_singleton_bijective (emSpace 4) b₀ 5 (by decide)).2 z₀
    let pr2 : C(E, P) :=
      ⟨fun e => ⟨(k e.1.1, e.1.2), e.2.1, e.2.2⟩,
        ((k.continuous.comp (continuous_fst.comp continuous_subtype_val)).prod_mk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
    have hpr2_maps : Set.MapsTo pr2 A (p_P ⁻¹' {b₀}) := fun e he => congrArg k he
    have hk_maps : Set.MapsTo k ({x₀} : Set (emSpace 3)) ({b₀} : Set (emSpace 4)) := by
      intro y hy; rw [Set.mem_singleton_iff] at hy ⊢; rw [hy]
    have hcomm : p_P.comp pr2 = k.comp p := by ext e; rfl
    have hpull_eq :
        relCohomologyMap pr2 hpr2_maps 6
          (relCohomologyMap p_P (Set.mapsTo_preimage p_P {b₀}) 6 z_rel) =
        relCohomologyMap p (Set.mapsTo_preimage p {x₀}) 6
          (relCohomologyMap k hk_maps 6 z_rel) := by
      have h1 := LinearMap.congr_fun
        (relCohomologyMap_comp p_P (Set.mapsTo_preimage p_P {b₀}) pr2 hpr2_maps 6) z_rel
      have h2 := LinearMap.congr_fun
        (relCohomologyMap_comp k hk_maps p (Set.mapsTo_preimage p {x₀}) 6) z_rel
      simp only [LinearMap.comp_apply] at h1 h2
      have hcongr : ∀ {f g : C(E, emSpace 4)} (_ : f = g)
          (hf : Set.MapsTo f A {b₀}) (hg : Set.MapsTo g A {b₀}),
          relCohomologyMap f hf 6 z_rel = relCohomologyMap g hg 6 z_rel := by
        rintro f _ rfl _ _; rfl
      rw [← h1, hcongr hcomm _ _, h2]
    have hmaster := congrArg (relCohomologyMap pr2 hpr2_maps 6)
      (connectingMap_pathSpace_eq_ev1 S σ hS hσ b₀ (q := 5) (by decide) z_rel)
    rw [hpull_eq, hz_rel, connectingMap_natural pr2 hpr2_maps 5] at hmaster
    have htoLoop_comp :
        (pathFiberHomeoLoop (emSpace 4) b₀ : C(↥(p_P ⁻¹' {b₀}), Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀)).comp
          (restrictPairMap pr2 hpr2_maps) =
        (hofibFiberHomeoLoop k x₀ : C(↥A, Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀)) := by ext a; rfl
    have hδ_eq : connectingMap E A 5 v₀ =
        relCohomologyMap p (Set.mapsTo_preimage p {x₀}) 6
          (relCohomologyMap k hk_maps 6 z_rel) := by
      have h := LinearMap.congr_fun
        (cohomologyMap_comp
          (f := restrictPairMap pr2 hpr2_maps)
          (g := (pathFiberHomeoLoop (emSpace 4) b₀ : C(↥(p_P ⁻¹' {b₀}), Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀))) 5)
        (evalSuspLoop S σ b₀ 5 (by decide) z₀)
      simp only [LinearMap.comp_apply] at h
      rw [show v₀ = cohomologyMap (restrictPairMap pr2 hpr2_maps) 5
        (cohomologyMap (pathFiberHomeoLoop (emSpace 4) b₀ : C(↥(p_P ⁻¹' {b₀}), Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀)) 5
          (evalSuspLoop S σ b₀ 5 (by decide) z₀)) by
        dsimp only [v₀]; rw [← h, htoLoop_comp]]
      exact hmaster.symm
    intro h0
    rw [hδ_eq] at h0
    have hp6_inj := homotopyFiberProj_relCohomologyMap_injective_asym 2 2 (by decide)
      (isNConnected_emSpace 3 (by decide)) (isNConnected_emSpace 4 (by decide))
      k x₀ (r := 5) (by decide)
    have hk_rel0 : relCohomologyMap k hk_maps 6 z_rel = 0 :=
      hp6_inj (by rw [h0, map_zero])
    have hk_abs0 : cohomologyMap k 6 z₀ = 0 := by
      rw [← hz_rel]
      change cohomologyMap k 6 (relToAbsMap (emSpace 4) {b₀} 6 z_rel) = 0
      rw [relToAbsMap_relCohomologyMap k hk_maps 6 z_rel, hk_rel0, map_zero]
    have hk_iota4 : cohomologyMap k 4 (ι.ι 4) = S.sq 1 3 (ι.ι 3) :=
      (ψ.univ 3 (by decide)).hkMap 0
    have hk_z0 : cohomologyMap k 6 z₀ = S.sq 2 4 (S.sq 1 3 (ι.ι 3)) := by
      dsimp only [z₀]
      rw [← hS.natural 2 k 4 (ι.ι 4), hk_iota4]
    exact sq2_sq1_iota3_ne_zero S hS ι (hk_z0.symm.trans hk_abs0)
  -- Step 2: `i^*(x) = 0` in `H^5(A)`.
  have hix0 : cohomologyMap (subtypeIncl A) 5 x = 0 := by
    have hbij_ev := evalSuspLoop_bijective S σ hS hσ 3 (by decide)
      (isNConnected_emSpace 4 (by decide)) b₀ (q := 5) (by decide) (by decide)
    have hsurj_homeo : Function.Surjective
        (cohomologyMap (hofibFiberHomeoLoop k x₀ : C(↥A, Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀)) 5) := by
      intro y
      refine ⟨cohomologyMap ((hofibFiberHomeoLoop k x₀).symm : C(Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀, ↥A)) 5 y, ?_⟩
      have hcomp := LinearMap.congr_fun
        (cohomologyMap_comp
          (f := (hofibFiberHomeoLoop k x₀ : C(↥A, Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀)))
          (g := ((hofibFiberHomeoLoop k x₀).symm : C(Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀, ↥A))) 5) y
      simp only [LinearMap.comp_apply] at hcomp
      rw [← hcomp]
      have hid : ((hofibFiberHomeoLoop k x₀).symm : C(Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀, ↥A)).comp
          (hofibFiberHomeoLoop k x₀ : C(↥A, Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀)) = ContinuousMap.id _ := by
        apply ContinuousMap.ext; intro a; exact (hofibFiberHomeoLoop k x₀).symm_apply_apply a
      rw [hid, cohomologyMap_id]; rfl
    obtain ⟨w, hw⟩ := hsurj_homeo (cohomologyMap (subtypeIncl A) 5 x)
    obtain ⟨z, rfl⟩ := hbij_ev.2 w
    obtain ⟨a, rfl⟩ := emSpace4_H6_span S σ hS ι z
    have ha01 : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    rcases ha01 with rfl | rfl
    · rw [zero_smul, map_zero, map_zero] at hw
      exact hw.symm
    · exfalso
      rw [one_smul] at hw
      have hker : cohomologyMap (subtypeIncl A) 5 x ∈ LinearMap.ker (connectingMap E A 5) := by
        rw [← range_pullback_eq_ker_connectingMap]; exact ⟨x, rfl⟩
      rw [LinearMap.mem_ker, ← hw] at hker
      exact hδv₀ hker
  -- Step 3: Lift `x` to `H^5(E'_2, A) ← H^5(K(ℤ₂, 3), {x₀}) → H^5(K(ℤ₂, 3)) = ℤ₂ · Sq^2(ι_3)`.
  have hx_mem : x ∈ LinearMap.range (relToAbsMap E A 5) := by
    rw [HopfInvariantOne.Impl.Cohomology.TwoCell.les_range_relToAbs
      HopfInvariantOne.Impl.Cohomology.PairLES.bundle E A 5]
    exact hix0
  obtain ⟨x_rel, hx_rel⟩ := hx_mem
  have hp5_surj := homotopyFiberProj_relCohomologyMap_surjective_asym 2 2 (by decide)
    (isNConnected_emSpace 3 (by decide)) (isNConnected_emSpace 4 (by decide))
    k x₀ (r := 4) (by decide)
  obtain ⟨u_rel, hu_rel⟩ := hp5_surj x_rel
  have hx_eq : x = cohomologyMap p 5 (relToAbsMap (emSpace 3) {x₀} 5 u_rel) := by
    rw [← hx_rel, ← hu_rel, relToAbsMap_relCohomologyMap]
  obtain ⟨a, ha⟩ := emSpace3_H5_span S σ hS ι (relToAbsMap (emSpace 3) {x₀} 5 u_rel)
  refine ⟨a, ?_⟩
  rw [hx_eq, ha, map_smul, ← hS.natural 2 p 3 (ι.ι 3)]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5.Basic
