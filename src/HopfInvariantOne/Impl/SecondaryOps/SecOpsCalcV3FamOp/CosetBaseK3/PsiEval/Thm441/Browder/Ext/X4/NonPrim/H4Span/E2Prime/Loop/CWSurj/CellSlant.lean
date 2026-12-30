import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellDiskProd.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj.RadialTriv

/-!
# Single-Cell Slant Injectivity for `attachCell X p g` (`p ≥ 2`)

Proves `cell_slantConeMap_injective`: for any `(p + 1)`-cell attachment `attachCell X p g`
with `p ≥ 2`, the slanted mapping-cone map `slantConeMap` on `(PullbackPath b₀ f', π⁻¹ AX)`
is injective in degree 4:
- For `p ≥ 3`: `ConeCohom _ 4` is `Subsingleton` by `pullbackCellExcision` +
  `diskProductRelCohomology` + `connectedCohomologyVanishing 1` + `coneCohom_subsingleton_of_surj_inj`.
- For `p = 2`: `H^5(M, AX) = H^6(M, AX) = 0`, so `coneIota` is bijective and `slantConeMap`
  reduces to `pureSlantCohom c₂ 1 ∘ (leftLoopAct b₀ f')^*`, which transfers across the 5-step
  excision / radial-trivialization ladder to `disk3_prodLoopAct_slant_injective`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj

open Classical
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellStepAux
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.Cohomology.Excision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.Duality

/-- Single-cell slant injectivity on `ConeCohom (pullbackProj b₀ f') _ 4` for `p ≥ 2`. -/
theorem cell_slantConeMap_injective
    {B : Type} [TopologicalSpace B] (b₀ : B)
    (hF : ∀ b : B, IsNConnected 1 (PathFiber B b₀ b))
    (c₂ : LinearMap.ker (boundary (PathFiber B b₀ b₀) 1))
    (hF_eval : ∀ b₁ : B,
      ∃ (γ₀ : PathFiber B b₀ b₁) (v₂ : SingCohomology (PathFiber B b₀ b₁) 2),
        (∀ x : SingCohomology (PathFiber B b₀ b₁) 2, ∃ a : ZMod 2, x = a • v₂) ∧
        evalClass (PathFiber B b₀ b₀) 1 c₂ (cohomologyMap (fiberLoopSlice b₀ b₁ γ₀) 2 v₂) = 1)
    (X : PointedSpace) (p : ℕ) (hp : 2 ≤ p)
    (g : C(Sphere p, X.space)) (f' : C((attachCell X p g).space, B)) :
    let AX : Set (MappingCone g) := Set.range (mappingConeInr g)
    let π := pullbackProj b₀ f'
    Function.Injective
      (slantConeMap π (Set.mapsTo_preimage π AX)
        (leftLoopAct b₀ f') (leftLoopAct_mapsTo b₀ f' AX) (leftLoopAct_proj b₀ f') c₂) := by
  intro AX π
  by_cases hp3 : 3 ≤ p
  · -- Case `p ≥ 3`: `ConeCohom π _ 4` is `Subsingleton`
    let b₁ := f' (mappingConeInl g (closedBallCenter (p + 1)))
    have hFb₁ : IsNConnected 1 (PathFiber B b₀ b₁) := hF b₁
    have hpc : PathConnectedSpace (PathFiber B b₀ b₁) := hFb₁.1
    have hsurj5 : Function.Surjective (relCohomologyMap π (Set.mapsTo_preimage π AX) 5) := by
      have hexc := SerreCWCellExcision.Basic.pullbackCellExcision b₀ X p (by omega) g f' 5
      have hdisk := SerreCWCellDiskProd.Basic.diskProductRelCohomology p (by omega)
        (PathFiber B b₀ b₁) hpc 5
      have hbi_disk : Function.Bijective
          (relCohomologyMap (ContinuousMap.fst : C(ClosedBall (p + 1) × PathFiber B b₀ b₁, ClosedBall (p + 1)))
            (Set.mapsTo_preimage _ (closedBallBoundary p)) 5) := by
        by_cases hle : 5 ≤ p + 1
        · exact hdisk.2.1 hle
        · have hp_eq : p = 3 := by omega
          have hsub1 : Subsingleton (SingCohomology (PathFiber B b₀ b₁) (5 - (p + 1))) := by
            have h5 : 5 - (p + 1) = 1 := by omega
            rw [h5]
            exact SerreCWCellConnVanish.Basic.connectedCohomologyVanishing 1
              (PathFiber B b₀ b₁) hFb₁ 1 (by omega) (by omega)
          exact hdisk.2.2 (by omega) hsub1
      exact (hexc.1 hbi_disk).2
    have hinj6 : Function.Injective (relCohomologyMap π (Set.mapsTo_preimage π AX) 6) := by
      have hexc := SerreCWCellExcision.Basic.pullbackCellExcision b₀ X p (by omega) g f' 6
      have hdisk := SerreCWCellDiskProd.Basic.diskProductRelCohomology p (by omega)
        (PathFiber B b₀ b₁) hpc 6
      exact hexc.2 hdisk.1
    haveI : Subsingleton (ConeCohom π (Set.mapsTo_preimage π AX) 4) :=
      coneCohom_subsingleton_of_surj_inj π (Set.mapsTo_preimage π AX) 4 hsurj5 hinj6
    intro a b _; exact Subsingleton.elim a b
  · -- Case `p = 2`: `coneIota` is surjective, transfer slanted action across 5-step ladder
    have hp2 : p = 2 := by omega
    subst hp2
    have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
    have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
    have hab : (1 / 2 : ℝ) < 3 / 4 := by norm_num
    have hb0 : (0 : ℝ) < 3 / 4 := by norm_num
    have hb1 : (3 / 4 : ℝ) < 1 := by norm_num
    have hr0 : (0 : ℝ) < 2 / 3 := by norm_num
    have hr1 : (2 / 3 : ℝ) < 1 := by norm_num
    let Ω := PathFiber B b₀ b₀
    let U_M := Uimg g (1 / 2)
    let U_E := π ⁻¹' U_M
    let K_M := ballImg g (3 / 4)
    let K_E := π ⁻¹' K_M
    have hsub_M : AX ⊆ U_M := subset_Uimg_AX g (1 / 2)
    have hsub_E : π ⁻¹' AX ⊆ U_E := Set.preimage_mono hsub_M
    have hcl_M : closure (K_Mᶜ) ⊆ interior U_M := closure_compl_ballImg_subset_interior_Uimg g hab hb1
    have hcl_E : closure (K_Eᶜ) ⊆ interior U_E := by
      change closure (π ⁻¹' (K_Mᶜ)) ⊆ interior (π ⁻¹' U_M)
      exact (π.continuous.closure_preimage_subset _).trans
        ((Set.preimage_mono hcl_M).trans (preimage_interior_subset_interior_preimage π.continuous))
    let eM : ClosedBall 3 ≃ₜ ↑((K_Mᶜ)ᶜ : Set (MappingCone g)) :=
      ((scaleBallHomeo 2 hb0 hb1).trans (homeomorph_DbSet_ballImg g hb1)).trans
        (Homeomorph.setCongr (compl_compl K_M).symm)
    let V : Set (ClosedBall 3) := { x | (2 / 3 : ℝ) < ‖x.1‖ }
    have heM_mem : ∀ x : ClosedBall 3, (eM x).1 ∈ U_M ↔ x ∈ V := fun x => by
      change mappingConeInl g ((scaleBallHomeo 2 hb0 hb1 x).1) ∈ U_M ↔ x ∈ V
      rw [mem_Uimg_iff_of_inl g ha1]
      change (1 / 2 : ℝ) < ‖(3 / 4 : ℝ) • x.1‖ ↔ (2 / 3 : ℝ) < ‖x.1‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb0]
      constructor <;> intro h <;> linarith
    have hsub_D : closedBallBoundary 2 ⊆ V := by
      rintro x ⟨s, rfl⟩
      change (2 / 3 : ℝ) < ‖(sb 2 s).1‖
      rw [norm_sb_eq_one 2 s]; exact hr1
    -- Vanishing `H^6(MappingCone g, AX) = 0` via the same 4-step excision to `(ClosedBall 3, S^2)`
    have hsub6 : Subsingleton (RelSingCohomology (MappingCone g) AX 6) := by
      have hsubD6 : Subsingleton (RelSingCohomology (ClosedBall 3) (closedBallBoundary 2) 6) := by
        have hD6 : Subsingleton (SingCohomology (ClosedBall 3) 6) := by
          have hbi := bijective_cohomologyMap_of_homotopyEquiv
            HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
            { toFun := ContinuousMap.const (ClosedBall 3) PUnit.unit
              invFun := ContinuousMap.const PUnit (closedBallCenter 3)
              left_inv := ⟨{
                toFun := fun tx => ⟨(tx.1 : ℝ) • tx.2.1, by
                  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg tx.1.2.1]
                  have h2 : ‖tx.2.1‖ ≤ 1 := by
                    have h := tx.2.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
                  exact mul_le_one₀ tx.1.2.2 (norm_nonneg _) h2⟩
                continuous_toFun := continuous_induced_rng.mpr
                  ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))
                map_zero_left := fun _ => by apply Subtype.ext; simp [closedBallCenter]
                map_one_left := fun _ => by apply Subtype.ext; simp }⟩
              right_inv := ⟨{
                toFun := fun _ => PUnit.unit
                continuous_toFun := continuous_const
                map_zero_left := fun _ => rfl
                map_one_left := fun _ => rfl }⟩ } 6
          have hpt : Subsingleton (SingCohomology PUnit 6) :=
            punit_H_subsingleton 6 (by omega)
          exact ⟨fun a b => by
            rcases hbi.2 a with ⟨a', rfl⟩
            rcases hbi.2 b with ⟨b', rfl⟩
            exact congrArg _ (@Subsingleton.elim _ hpt a' b')⟩
        have hS5 : Subsingleton (SingCohomology (closedBallBoundary 2) 5) := by
          let eS : Sphere 2 ≃ₜ closedBallBoundary 2 :=
            { toFun := fun s => ⟨sb 2 s, ⟨s, rfl⟩⟩
              invFun := fun x => ⟨x.1.1, by
                rcases x.2 with ⟨s, hs⟩; rw [← hs]
                rw [Metric.mem_sphere, dist_zero_right]
                exact norm_sb_eq_one 2 s⟩
              left_inv := fun s => Subtype.ext rfl
              right_inv := fun x => Subtype.ext (Subtype.ext rfl)
              continuous_toFun := by
                have h1 : Continuous (fun s : Sphere 2 => sb 2 s) := (sb 2).continuous
                exact h1.subtype_mk _
              continuous_invFun := by
                have h1 : Continuous (fun x : closedBallBoundary 2 => x.1.1) :=
                  continuous_subtype_val.comp continuous_subtype_val
                exact h1.subtype_mk _ }
          have hbi := bijective_cohomologyMap_of_homeomorph
            HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle eS 5
          have hsp := (HopfInvariantOne.Impl.Cohomology.Main.sphere_cohomology 2 (by omega) 5).2
            (by omega) (by omega)
          exact ⟨fun a b => hbi.1 (@Subsingleton.elim _ hsp _ _)⟩
        refine ⟨fun a b => sub_eq_zero.mp ?_⟩
        have h0 : relToAbsMap (ClosedBall 3) (closedBallBoundary 2) 6 (a - b) = 0 :=
          @Subsingleton.elim _ hD6 _ _
        have hmem : a - b ∈ LinearMap.range
            (HopfInvariantOne.Impl.Cohomology.PairLES.connectingMap (ClosedBall 3) (closedBallBoundary 2) 5) := by
          rw [HopfInvariantOne.Impl.Cohomology.PairLES.range_connectingMap_eq_ker_relToAbsMap]; exact h0
        rcases hmem with ⟨w, hw⟩
        rw [← hw, @Subsingleton.elim _ hS5 w 0, map_zero]
      have hb4 : Function.Bijective (relCohomologyMap (ContinuousMap.id (ClosedBall 3)) hsub_D 6) :=
        bijective_relCohomologyMap_thicken hsub_D (homotopyEquiv_bdry_openAnn 2 hr0 hr1) rfl 6
      have hb3 : Function.Bijective (relCohomologyMap (eM : C(ClosedBall 3, ↑((K_Mᶜ)ᶜ : Set (MappingCone g))))
          (fun x hx => (heM_mem x).mpr hx) 6) :=
        bijective_relCohomologyMap_of_homeomorph HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
          eM (fun x hx => (heM_mem x).mpr hx)
          (fun y hy => (heM_mem (eM.symm y)).mp (by
            have h := congrArg Subtype.val (eM.apply_symm_apply y)
            change (eM (eM.symm y)).1 ∈ U_M; rw [h]; exact hy)) 6
      have hb2 : Function.Bijective (relCohomologyMap
          (X := ↑((K_Mᶜ)ᶜ : Set (MappingCone g))) (Y := MappingCone g)
          (A := { z : ↑((K_Mᶜ)ᶜ : Set (MappingCone g)) | (z : MappingCone g) ∈ U_M }) (B := U_M)
          (subtypeIncl ((K_Mᶜ)ᶜ : Set (MappingCone g))) (fun _ h => h) 6) :=
        HopfInvariantOne.Impl.Cohomology.Main.excision (K_Mᶜ) U_M hcl_M 6
      have hb1 : Function.Bijective (relCohomologyMap (ContinuousMap.id (MappingCone g)) hsub_M 6) :=
        bijective_relCohomologyMap_thicken hsub_M (homotopyEquiv_AX_Uimg g ha0 ha1) rfl 6
      have hsubV : Subsingleton (RelSingCohomology (ClosedBall 3) V 6) :=
        ⟨fun a b => hb4.1 (@Subsingleton.elim _ hsubD6 _ _)⟩
      have hsubK : Subsingleton (RelSingCohomology ↑((K_Mᶜ)ᶜ : Set (MappingCone g))
          { z | (z : MappingCone g) ∈ U_M } 6) :=
        ⟨fun a b => hb3.1 (@Subsingleton.elim _ hsubV _ _)⟩
      have hsubU : Subsingleton (RelSingCohomology (MappingCone g) U_M 6) :=
        ⟨fun a b => hb2.1 (@Subsingleton.elim _ hsubK _ _)⟩
      exact ⟨fun a b => by
        rcases hb1.2 a with ⟨a', rfl⟩
        rcases hb1.2 b with ⟨b', rfl⟩
        exact congrArg _ (@Subsingleton.elim _ hsubU a' b')⟩
    have hiota_surj : Function.Surjective (coneIota π (Set.mapsTo_preimage π AX) 4) := fun z => by
      have hz : conePi π (Set.mapsTo_preimage π AX) 4 z = 0 := @Subsingleton.elim _ hsub6 _ _
      exact cone_exact_pi π (Set.mapsTo_preimage π AX) 4 z hz
    suffices hinj_act : Function.Injective
        ((pureSlantCohom c₂ 1).comp
          (relCohomologyMap (leftLoopAct b₀ f') (leftLoopAct_mapsTo b₀ f' AX) 5)) by
      intro a b hab
      rcases hiota_surj a with ⟨a', rfl⟩
      rcases hiota_surj b with ⟨b', rfl⟩
      have ha' := slantConeMap_comp_coneIota π (Set.mapsTo_preimage π AX)
        (leftLoopAct b₀ f') (leftLoopAct_mapsTo b₀ f' AX) (leftLoopAct_proj b₀ f') c₂ a'
      have hb' := slantConeMap_comp_coneIota π (Set.mapsTo_preimage π AX)
        (leftLoopAct b₀ f') (leftLoopAct_mapsTo b₀ f' AX) (leftLoopAct_proj b₀ f') c₂ b'
      rw [ha', hb'] at hab
      exact congrArg (coneIota π (Set.mapsTo_preimage π AX) 4) (hinj_act hab)
    let fD : C(ClosedBall 3, B) :=
      f'.comp ((subtypeIncl ((K_Mᶜ)ᶜ : Set (MappingCone g))).comp (eM : C(_, _)))
    let b₁ := fD (closedBallCenter 3)
    -- Base step (DiskSlant): `(ClosedBall 3 × F_D, S^2 × F_D)`
    obtain ⟨γ₀, v₂, hspan, heval⟩ := hF_eval b₁
    have h5_disk : Function.Injective ((pureSlantCohom c₂ 1).comp
        (relCohomologyMap (prodLoopAct b₀ b₁ 3)
          (prodLoopAct_mapsTo b₀ b₁ 3 (closedBallBoundary 2)) 5)) :=
      disk3_prodLoopAct_slant_injective b₀ b₁ γ₀ v₂ hspan c₂ heval
    -- Step 5: Boundary thickening `(D^3 × F_D, S^2 × F_D) ↪ (D^3 × F_D, V × F_D)`
    let pr₁ : C(ClosedBall 3 × PathFiber B b₀ b₁, ClosedBall 3) := ContinuousMap.fst
    have hsub_DF : pr₁ ⁻¹' closedBallBoundary 2 ⊆ pr₁ ⁻¹' V := Set.preimage_mono hsub_D
    have hstep5 : ∀ q, Function.Bijective (relCohomologyMap (ContinuousMap.id _) hsub_DF q) := fun q =>
      bijective_relCohomologyMap_thicken hsub_DF
        (homotopyEquiv_bdryProd_openAnnProd 2 hr0 hr1 (PathFiber B b₀ b₁)) rfl q
    have h4_prod : Function.Injective ((pureSlantCohom c₂ 1).comp
        (relCohomologyMap (prodLoopAct b₀ b₁ 3) (prodLoopAct_mapsTo b₀ b₁ 3 V) 5)) :=
      (transfer_slant_inj (prodLoopAct b₀ b₁ 3) (prodLoopAct_mapsTo b₀ b₁ 3 (closedBallBoundary 2))
        (prodLoopAct b₀ b₁ 3) (prodLoopAct_mapsTo b₀ b₁ 3 V)
        (ContinuousMap.id _) hsub_DF (hstep5 3) (hstep5 5) c₂
        (relCohomologyMap_congr (by apply ContinuousMap.ext; intro p; rfl) _ _ 5)).mp h5_disk
    -- Step 4: Radial trivialization `(D^3 × F_D, V × F_D) → (PullbackPath b₀ fD, π_D⁻¹ V)`
    have hV_ne : ∃ x₀ : ClosedBall 3, x₀ ∈ V :=
      ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by change (2 / 3 : ℝ) < ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖; simp; norm_num⟩
    have h3_fD : Function.Injective ((pureSlantCohom c₂ 1).comp
        (relCohomologyMap (leftLoopAct b₀ fD) (leftLoopAct_mapsTo b₀ fD V) 5)) :=
      radial_triv_slant_inj b₀ fD V hV_ne c₂ h4_prod
    -- Step 3: Homeomorphism `eE : PullbackPath b₀ fD ≃ₜ ↑((K_Eᶜ)ᶜ)`
    let eE : PullbackPath b₀ fD ≃ₜ ↑((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f')) :=
      { toFun := fun e => ⟨⟨((eM e.1.1).1, e.1.2), e.2⟩, (eM e.1.1).2⟩
        invFun := fun e => ⟨(eM.symm ⟨e.1.1.1, e.2⟩, e.1.1.2), by
          change f' (eM (eM.symm ⟨e.1.1.1, e.2⟩)).1 = e.1.1.2.1 1
          rw [eM.apply_symm_apply]; exact e.1.2⟩
        left_inv := fun e => Subtype.ext (Prod.ext (eM.symm_apply_apply e.1.1) rfl)
        right_inv := fun e => Subtype.ext (Subtype.ext (Prod.ext
          (congrArg Subtype.val (eM.apply_symm_apply ⟨e.1.1.1, e.2⟩)) rfl))
        continuous_toFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr
          ((continuous_subtype_val.comp (eM.continuous.comp (continuous_fst.comp continuous_subtype_val))).prod_mk
            (continuous_snd.comp continuous_subtype_val)))
        continuous_invFun := by
          have h1 : Continuous (fun e : ↑((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f')) =>
              (⟨e.1.1.1, e.2⟩ : ↑((K_Mᶜ)ᶜ : Set (MappingCone g)))) :=
            continuous_induced_rng.mpr (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
          exact continuous_induced_rng.mpr ((eM.symm.continuous.comp h1).prod_mk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))) }
    let subU : Set ↑((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f')) :=
      { e : ↑((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f')) | (e : PullbackPath b₀ f') ∈ U_E }
    have heE_maps : Set.MapsTo eE (pullbackProj b₀ fD ⁻¹' V) subU :=
      fun e he => (heM_mem e.1.1).mpr he
    have heE_symm_maps : Set.MapsTo eE.symm subU (pullbackProj b₀ fD ⁻¹' V) :=
      fun e he => (heM_mem (eM.symm ⟨e.1.1.1, e.2⟩)).mp (by
        have h := congrArg Subtype.val (eM.apply_symm_apply ⟨e.1.1.1, e.2⟩)
        change (eM (eM.symm ⟨e.1.1.1, e.2⟩)).1 ∈ U_M; rw [h]; exact he)
    have hstep3 := fun q =>
      bijective_relCohomologyMap_of_homeomorph HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
        eE heE_maps heE_symm_maps q
    let μK : C(↑((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f')) × Ω, ↑((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f'))) :=
      ⟨fun p => ⟨leftLoopAct b₀ f' (p.1.1, p.2), p.1.2⟩,
        ((leftLoopAct b₀ f').continuous.comp ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd)).subtype_mk _⟩
    have hμK : Set.MapsTo μK (subU ×ˢ Set.univ) subU := fun _ h => h.1
    have hcomm3 : (eE : C(PullbackPath b₀ fD, ↑((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f')))).comp (leftLoopAct b₀ fD) =
        μK.comp ((eE : C(PullbackPath b₀ fD, ↑((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f')))).prodMap (ContinuousMap.id Ω)) := by
      apply ContinuousMap.ext; rintro ⟨e, ω⟩
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · change (eM e.1.1).1 = (eM e.1.1).1; rfl
      · rfl
    have h2_exc : Function.Injective ((pureSlantCohom c₂ 1).comp (relCohomologyMap μK hμK 5)) :=
      (transfer_slant_inj (leftLoopAct b₀ fD) (leftLoopAct_mapsTo b₀ fD V) μK hμK
        (eE : C(PullbackPath b₀ fD, ↑((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f')))) heE_maps (hstep3 3) (hstep3 5) c₂
        (relCohomologyMap_congr hcomm3 _ _ 5)).mp h3_fD
    -- Step 2: Excision `subtypeIncl : ((K_Eᶜ)ᶜ, subU) ↪ (PullbackPath b₀ f', U_E)`
    have hstep2 : ∀ q, Function.Bijective
        (relCohomologyMap (X := ↑((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f'))) (Y := PullbackPath b₀ f')
          (A := subU) (B := U_E) (subtypeIncl ((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f'))) (fun _ h => h) q) :=
      fun q => HopfInvariantOne.Impl.Cohomology.Main.excision (K_Eᶜ) U_E hcl_E q
    have h1_U : Function.Injective ((pureSlantCohom c₂ 1).comp
        (relCohomologyMap (leftLoopAct b₀ f') (leftLoopAct_mapsTo b₀ f' U_M) 5)) :=
      (transfer_slant_inj μK hμK (leftLoopAct b₀ f') (leftLoopAct_mapsTo b₀ f' U_M)
        (subtypeIncl ((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f'))) (fun _ h => h) (hstep2 3) (hstep2 5) c₂
        (relCohomologyMap_congr (by apply ContinuousMap.ext; intro p; rfl) _ _ 5)).mp h2_exc
    -- Step 1: Open-collar thickening `(PullbackPath b₀ f', π⁻¹ AX) ↪ (PullbackPath b₀ f', U_E)`
    have hstep1 : ∀ q, Function.Bijective (relCohomologyMap (ContinuousMap.id _) hsub_E q) := fun q =>
      bijective_relCohomologyMap_thicken hsub_E
        (homotopyEquiv_pullbackAX_pullbackUimg b₀ g f' ha0 ha1) rfl q
    exact (transfer_slant_inj (leftLoopAct b₀ f') (leftLoopAct_mapsTo b₀ f' AX)
      (leftLoopAct b₀ f') (leftLoopAct_mapsTo b₀ f' U_M)
      (ContinuousMap.id _) hsub_E (hstep1 3) (hstep1 5) c₂
      (relCohomologyMap_congr (by apply ContinuousMap.ext; intro p; rfl) _ _ 5)).mpr h1_U

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj
