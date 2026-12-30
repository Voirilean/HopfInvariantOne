import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Kunneth.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.HofibSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.LoopHomeo

/-!
# Degree-4 Cohomology Product Splitting on `ΩE_3` (`PsiLoopH4ProdSplit`)

Proves `PsiLoopH4ProdSplit` by combining:
1. The homeomorphism `ΩE_3 ≃ₜ HomotopyFiber psiF45Map psiF45Base` over `ΩE'_2` (`LoopHomeo.lean`);
2. The nullhomotopy `H : const psiF45Base ≃ psiF45Map ∘ geomRealCounit (ΩE'_2)` (`GeomConst.lean`);
3. The explicit homotopy equivalence `|Sing(ΩE'_2)| × Y_{4,5} ≃ HomotopyFiber (F ∘ q)` (`PathTriv.lean`, `HofibSplit.lean`);
4. The pullback map `qHat : HomotopyFiber (F ∘ q) → HomotopyFiber F`, whose cohomology map is
   injective (via `ψ₃ : |Sing(ΩE_3)| → HomotopyFiber (F ∘ q)`) and surjective in degree `4`
   (combining `psiLoopProdKunneth` with the fiber section `x_β` induced by `ψ₃` and
   `geomRealMap_singSimpMap_const`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Kunneth.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.PathTriv
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.HofibSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.GeomConst
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.LoopHomeo

noncomputable section

theorem psiLoopH4ProdSplit : PsiLoopH4ProdSplit := by
  intro S σ hS hσ ι ψ
  let X := GeomReal (singSimpSet (psiLoopE2Prime S σ ι ψ))
  let Y := psiLoopY45 S σ ι ψ
  let y₀ : Y := psiLoopY45Base S σ ι ψ
  let x₀ : X := geomRealZeroSimplex (psiLoopE2PrimeBase S σ ι ψ)
  let q : C(X, psiLoopE2Prime S σ ι ψ) := geomRealCounit (psiLoopE2Prime S σ ι ψ)
  let F := psiF45Map S σ ι ψ
  let base := psiF45Base S σ ι ψ
  let toHofib := psiLoopSpaceHomeo S σ ι ψ
  let yHomeo := loopProdHomeo
    (loopBasepoint ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 1))
    (loopBasepoint ((ψ.univ 3 (by decide)).kMap (emBasepoint 3) 2))
  obtain ⟨H⟩ := psiF45_comp_counit_nullhomotopic S σ hS hσ ι ψ
  let P := HomotopyFiber (F.comp q) base
  let fwd0 : C(X × Specs.SecOpsCosetModelSplit.LoopSpace _ base, P) := hofibTrivFwd H
  let bwd0 : C(P, X × Specs.SecOpsCosetModelSplit.LoopSpace _ base) := hofibTrivBwd H
  let fwd : C(X × Y, P) :=
    fwd0.comp (ContinuousMap.fst.prodMk (yHomeo.toContinuousMap.comp ContinuousMap.snd))
  let bwd : C(P, X × Y) :=
    (ContinuousMap.fst.prodMk (yHomeo.symm.toContinuousMap.comp ContinuousMap.snd)).comp bwd0
  have hbwd_fwd : ContinuousMap.Homotopic (bwd.comp fwd) (ContinuousMap.id (X × Y)) := by
    have hcomp : bwd.comp fwd =
        (ContinuousMap.fst.prodMk (yHomeo.symm.toContinuousMap.comp ContinuousMap.snd)).comp
          ((bwd0.comp fwd0).comp
            (ContinuousMap.fst.prodMk (yHomeo.toContinuousMap.comp ContinuousMap.snd))) := by
      apply ContinuousMap.ext; intro p; rfl
    rw [hcomp]
    have h1 := (ContinuousMap.Homotopic.refl
      (ContinuousMap.fst.prodMk (yHomeo.toContinuousMap.comp ContinuousMap.snd))).hcomp
      (hofibTriv_bwd_fwd H)
    have h2 := h1.hcomp (ContinuousMap.Homotopic.refl
      (ContinuousMap.fst.prodMk (yHomeo.symm.toContinuousMap.comp ContinuousMap.snd)))
    have hid :
        (ContinuousMap.fst.prodMk (yHomeo.symm.toContinuousMap.comp ContinuousMap.snd)).comp
          ((ContinuousMap.id _).comp
            (ContinuousMap.fst.prodMk (yHomeo.toContinuousMap.comp ContinuousMap.snd))) =
        ContinuousMap.id (X × Y) := by
      apply ContinuousMap.ext; rintro ⟨x, y⟩
      apply Prod.ext
      · rfl
      · exact yHomeo.left_inv y
    simpa [hid] using h2
  have hfwd_bwd : ContinuousMap.Homotopic (fwd.comp bwd) (ContinuousMap.id P) := by
    have hcomp : fwd.comp bwd = fwd0.comp bwd0 := by
      ext p
      apply Subtype.ext
      apply Prod.ext rfl
      simp [fwd, bwd, yHomeo]
    rw [hcomp]
    exact hofibTriv_fwd_bwd H
  let qHat : C(P, HomotopyFiber F base) :=
    { toFun := fun p => ⟨(q p.1.1, p.1.2), p.2.1, p.2.2⟩
      continuous_toFun := Continuous.subtype_mk
        ((q.continuous.comp (continuous_fst.comp continuous_subtype_val)).prod_mk
          (continuous_snd.comp continuous_subtype_val)) _ }
  let Φ : C(X × Y, psiLoopSpace S σ ι ψ) :=
    toHofib.symm.toContinuousMap.comp (qHat.comp fwd)
  have hproj_Φ : (psiLoopProj S σ ι ψ).comp Φ = q.comp ContinuousMap.fst := by
    ext p
    change psiLoopProj S σ ι ψ (toHofib.symm (qHat (fwd p))) = q p.1
    rw [← homotopyFiberProj_comp_psiLoopSpaceHomeo S σ ι ψ]
    simp only [ContinuousMap.comp_apply, Homeomorph.toContinuousMap_apply,
      Homeomorph.apply_symm_apply]
    rfl
  have hu2_inl :
      cohomologyMap (Φ.comp (prodInl y₀)) 2 (psiLoopU2 S σ ι ψ) =
        cohomologyMap q 2 (psiLoopU2Prime S σ ι ψ) := by
    rw [← psiLoopProj_pullback_u2Prime S σ hσ ι ψ, ← LinearMap.comp_apply, ← cohomologyMap_comp]
    have hcomp : (psiLoopProj S σ ι ψ).comp (Φ.comp (prodInl y₀)) = q := by
      ext x
      have := ContinuousMap.congr_fun hproj_Φ (x, y₀)
      simpa [prodInl] using this
    rw [hcomp]
  have hu2_inr :
      cohomologyMap (Φ.comp (prodInr x₀)) 2 (psiLoopU2 S σ ι ψ) = 0 := by
    rw [← psiLoopProj_pullback_u2Prime S σ hσ ι ψ, ← LinearMap.comp_apply, ← cohomologyMap_comp]
    have hcomp : (psiLoopProj S σ ι ψ).comp (Φ.comp (prodInr x₀)) =
        ContinuousMap.const Y (psiLoopE2PrimeBase S σ ι ψ) := by
      ext y
      have := ContinuousMap.congr_fun hproj_Φ (x₀, y)
      simpa [prodInr, x₀, q, geomRealCounit_zeroSimplex] using this
    rw [hcomp]
    exact cohomologyMap_const_eq_zero _ 2 (by decide) _
  let q₃ := geomRealCounit (psiLoopSpace S σ ι ψ)
  let ψ₃ : C(GeomReal (singSimpSet (psiLoopSpace S σ ι ψ)), P) :=
    { toFun := fun z =>
        ⟨(geomRealMap (singSimpMap (psiLoopProj S σ ι ψ)) z, (toHofib (q₃ z)).1.2),
         (toHofib (q₃ z)).2.1,
         by
           have h1 := (toHofib (q₃ z)).2.2
           have h2 : q (geomRealMap (singSimpMap (psiLoopProj S σ ι ψ)) z) =
               (toHofib (q₃ z)).1.1 :=
             ContinuousMap.congr_fun (counit_comp_singMap (psiLoopProj S σ ι ψ)) z
           change (toHofib (q₃ z)).1.2 1 = F (q (geomRealMap (singSimpMap (psiLoopProj S σ ι ψ)) z))
           rw [h2]; exact h1⟩
      continuous_toFun := Continuous.subtype_mk
        ((geomRealMap (singSimpMap (psiLoopProj S σ ι ψ))).continuous.prod_mk
          (continuous_snd.comp (continuous_subtype_val.comp (toHofib.continuous.comp q₃.continuous)))) _ }
  have hqHat_ψ₃ : qHat.comp ψ₃ = toHofib.toContinuousMap.comp q₃ := by
    ext z
    apply Subtype.ext; apply Prod.ext
    · exact ContinuousMap.congr_fun (counit_comp_singMap (psiLoopProj S σ ι ψ)) z
    · rfl
  have htoHofib_bij : Function.Bijective (cohomologyMap toHofib.toContinuousMap 4) :=
    cohomologyMap_bijective_of_homotopyEquiv toHofib.toContinuousMap toHofib.symm.toContinuousMap
      (by
        have h : toHofib.symm.toContinuousMap.comp toHofib.toContinuousMap = ContinuousMap.id _ := by
          apply ContinuousMap.ext; intro x; exact toHofib.left_inv x
        rw [h])
      (by
        have h : toHofib.toContinuousMap.comp toHofib.symm.toContinuousMap = ContinuousMap.id _ := by
          apply ContinuousMap.ext; intro x; exact toHofib.right_inv x
        rw [h]) 4
  have htoHofib_symm_bij : Function.Bijective (cohomologyMap toHofib.symm.toContinuousMap 4) :=
    cohomologyMap_bijective_of_homotopyEquiv toHofib.symm.toContinuousMap toHofib.toContinuousMap
      (by
        have h : toHofib.toContinuousMap.comp toHofib.symm.toContinuousMap = ContinuousMap.id _ := by
          apply ContinuousMap.ext; intro x; exact toHofib.right_inv x
        rw [h])
      (by
        have h : toHofib.symm.toContinuousMap.comp toHofib.toContinuousMap = ContinuousMap.id _ := by
          apply ContinuousMap.ext; intro x; exact toHofib.left_inv x
        rw [h]) 4
  have hfwd_bij : Function.Bijective (cohomologyMap fwd 4) :=
    cohomologyMap_bijective_of_homotopyEquiv fwd bwd hbwd_fwd hfwd_bwd 4
  have hqHat_inj : Function.Injective (cohomologyMap qHat 4) := by
    have hcomp_bij : Function.Bijective (cohomologyMap (qHat.comp ψ₃) 4) := by
      rw [hqHat_ψ₃, cohomologyMap_comp]
      exact (counit_cohomology_bijective _ 4).comp htoHofib_bij
    rw [cohomologyMap_comp, LinearMap.coe_comp] at hcomp_bij
    exact hcomp_bij.1.of_comp
  have hΦ_inj : Function.Injective (cohomologyMap Φ 4) := by
    have hΦeq : cohomologyMap Φ 4 =
        (cohomologyMap fwd 4).comp
          ((cohomologyMap qHat 4).comp (cohomologyMap toHofib.symm.toContinuousMap 4)) := by
      simp only [Φ, cohomologyMap_comp, LinearMap.comp_assoc]
    rw [hΦeq]
    exact hfwd_bij.1.comp (hqHat_inj.comp htoHofib_symm_bij.1)
  have hinr_surj : Function.Surjective (cohomologyMap (Φ.comp (prodInr x₀)) 4) := by
    intro β
    let qY := geomRealCounit Y
    obtain ⟨xβ, hxβ⟩ := (counit_cohomology_bijective (psiLoopSpace S σ ι ψ) 4).2
      (cohomologyMap (ContinuousMap.snd.comp (bwd.comp ψ₃)) 4 β)
    refine ⟨xβ, ?_⟩
    apply (counit_cohomology_bijective Y 4).1
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp,
      ← counit_comp_singMap (Φ.comp (prodInr x₀)),
      cohomologyMap_comp, LinearMap.comp_apply, hxβ,
      ← LinearMap.comp_apply, ← cohomologyMap_comp]
    have hlift : ψ₃.comp (geomRealMap (singSimpMap (Φ.comp (prodInr x₀)))) =
        fwd.comp ((prodInr x₀).comp qY) := by
      ext z
      apply Subtype.ext; apply Prod.ext
      · change geomRealMap (singSimpMap (psiLoopProj S σ ι ψ))
            (geomRealMap (singSimpMap (Φ.comp (prodInr x₀))) z) = x₀
        have hcomp_gm :
            (geomRealMap (singSimpMap (psiLoopProj S σ ι ψ))).comp
              (geomRealMap (singSimpMap (Φ.comp (prodInr x₀)))) =
            geomRealMap (singSimpMap ((psiLoopProj S σ ι ψ).comp (Φ.comp (prodInr x₀)))) := by
          apply ContinuousMap.ext; intro u
          refine Quot.inductionOn u fun ⟨⟨n, τ⟩, t⟩ => ?_
          simp only [ContinuousMap.comp_apply, geomRealMap, singSimpMap,
            ContinuousMap.coe_mk, ContinuousMap.comp_assoc]
        have hconst : (psiLoopProj S σ ι ψ).comp (Φ.comp (prodInr x₀)) =
            ContinuousMap.const Y (psiLoopE2PrimeBase S σ ι ψ) := by
          ext y
          have := ContinuousMap.congr_fun hproj_Φ (x₀, y)
          simpa [prodInr, x₀, q, geomRealCounit_zeroSimplex] using this
        have := ContinuousMap.congr_fun hcomp_gm z
        rw [hconst, geomRealMap_singSimpMap_const] at this
        exact this
      · have hcz := ContinuousMap.congr_fun (counit_comp_singMap (Φ.comp (prodInr x₀))) z
        change (toHofib (q₃ (geomRealMap (singSimpMap (Φ.comp (prodInr x₀))) z))).1.2 =
          (fwd (x₀, qY z)).1.2
        rw [show q₃ (geomRealMap (singSimpMap (Φ.comp (prodInr x₀))) z) =
            Φ (x₀, qY z) from hcz]
        simp only [Φ, ContinuousMap.comp_apply, Homeomorph.toContinuousMap_apply,
          Homeomorph.apply_symm_apply]
        rfl
    have hhtpy : ContinuousMap.Homotopic
        ((ContinuousMap.snd.comp (bwd.comp ψ₃)).comp
          (geomRealMap (singSimpMap (Φ.comp (prodInr x₀))))) qY := by
      have hrew : (ContinuousMap.snd.comp (bwd.comp ψ₃)).comp
            (geomRealMap (singSimpMap (Φ.comp (prodInr x₀)))) =
          ContinuousMap.snd.comp ((bwd.comp fwd).comp ((prodInr x₀).comp qY)) := by
        apply ContinuousMap.ext; intro z
        change (bwd (ψ₃ (geomRealMap (singSimpMap (Φ.comp (prodInr x₀))) z))).2 =
          (bwd (fwd (x₀, qY z))).2
        have hz : ψ₃ (geomRealMap (singSimpMap (Φ.comp (prodInr x₀))) z) = fwd (x₀, qY z) :=
          ContinuousMap.congr_fun hlift z
        rw [hz]
      rw [hrew]
      have h1 := ((ContinuousMap.Homotopic.refl ((prodInr x₀).comp qY)).hcomp hbwd_fwd).hcomp
        (ContinuousMap.Homotopic.refl ContinuousMap.snd)
      have hid : ContinuousMap.snd.comp ((ContinuousMap.id _).comp ((prodInr x₀).comp qY)) = qY := by
        apply ContinuousMap.ext; intro z; rfl
      simpa [hid] using h1
    obtain ⟨H_y⟩ := hhtpy
    exact LinearMap.congr_fun (homotopy_invariance H_y 4) β
  have hΦ_surj : Function.Surjective (cohomologyMap Φ 4) := by
    intro z
    have hkunneth : ProdCohomSplit x₀ y₀ 4 :=
      (psiLoopProdKunneth S σ hS hσ ι ψ x₀).2.1
    obtain ⟨xβ, hxβ⟩ := hinr_surj (cohomologyMap (prodInr x₀) 4 z)
    let z' := z - cohomologyMap Φ 4 xβ
    have hz'_inr : cohomologyMap (prodInr x₀) 4 z' = 0 := by
      simp only [z', map_sub, ← LinearMap.comp_apply, ← cohomologyMap_comp, hxβ, sub_self]
    have hz'_split : z' = cohomologyMap ContinuousMap.fst 4 (cohomologyMap (prodInl y₀) 4 z') := by
      have hsp := hkunneth z'
      rw [hz'_inr, map_zero, add_zero] at hsp
      exact hsp
    obtain ⟨a, ha⟩ := (counit_cohomology_bijective (psiLoopE2Prime S σ ι ψ) 4).2
      (cohomologyMap (prodInl y₀) 4 z')
    refine ⟨cohomologyMap (psiLoopProj S σ ι ψ) 4 a + xβ, ?_⟩
    rw [map_add, ← LinearMap.comp_apply, ← cohomologyMap_comp, hproj_Φ,
      cohomologyMap_comp, LinearMap.comp_apply, ha, ← hz'_split]
    simp [z']
  exact ⟨x₀, Φ, ⟨hΦ_inj, hΦ_surj⟩, hu2_inl, hu2_inr⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Split.Basic
