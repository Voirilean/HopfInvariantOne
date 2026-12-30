import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Embedding.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellDiskProd.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.FiveLemma
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.OpenCollar
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreCWCell.DiagramChase
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreCWCellTriple.Basic

/-!
# Relative Cohomology Bijectivity for `W × Y → W` on Finite Reduced CW Complexes

Proves that for any `n ≥ 1`, any `n`-connected space `Y`, and any finite reduced CW complex `W`
with cells in dimensions `≥ n + 1` (`IsFinReducedCW n W`), the first projection
`fst : (W × Y, {w₀} × Y) → (W, {w₀})` induces a bijection on mod-2 relative singular cohomology
`H^q(-; ℤ₂)` for all `q ≤ 2n + 1` (and an injection for `q = 2n + 2`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellStepAux
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Embedding
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreCWCell

/-- Relative cohomology of `(Z, A)` vanishes when `A = Set.univ`. -/
private lemma relSingCohomology_eq_zero_of_eq_univ
    {Z : Type} [TopologicalSpace Z] {A : Set Z} (hA : A = Set.univ) (q : ℕ)
    (z : RelSingCohomology Z A q) : z = 0 := by
  have hcochain : ∀ (k : ℕ) (φ : RelSingCochain Z A k), φ = 0 := by
    intro k φ
    apply Subtype.ext
    ext σ
    exact φ.2 σ (by rw [hA]; exact Set.subset_univ _)
  cases q with
  | zero =>
      apply Subtype.ext
      exact hcochain 0 z.1
  | succ q =>
      induction z using Submodule.Quotient.induction_on with
      | _ c =>
        have hc : c = 0 := Subtype.ext (hcochain (q + 1) c.1)
        rw [hc]
        rfl

/-- Lift a homotopy equivalence of subspaces `A ↪ B` of `X` to `fst⁻¹ A ↪ fst⁻¹ B` in `X × Y`. -/
private noncomputable def homotopyEquiv_preimage_fst
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} (hAB : A ⊆ B)
    (e : ContinuousMap.HomotopyEquiv A B)
    (he : e.toFun = restrictPairMap (ContinuousMap.id X) hAB) :
    ContinuousMap.HomotopyEquiv
      ((ContinuousMap.fst : C(X × Y, X)) ⁻¹' A)
      ((ContinuousMap.fst : C(X × Y, X)) ⁻¹' B) where
  toFun := restrictPairMap (ContinuousMap.id (X × Y)) (Set.preimage_mono hAB)
  invFun :=
    ⟨fun q => ⟨((e.invFun ⟨q.1.1, q.2⟩).1, q.1.2), (e.invFun ⟨q.1.1, q.2⟩).2⟩, by
      refine Continuous.subtype_mk ?_ _
      have h1 : Continuous (fun q : ↥((ContinuousMap.fst : C(X × Y, X)) ⁻¹' B) =>
          (⟨q.1.1, q.2⟩ : ↥B)) :=
        (continuous_fst.comp continuous_subtype_val).subtype_mk _
      exact (continuous_subtype_val.comp (e.invFun.continuous.comp h1)).prod_mk
        (continuous_snd.comp continuous_subtype_val)⟩
  left_inv := by
    obtain ⟨H⟩ := e.left_inv
    refine ⟨{
      toContinuousMap :=
        ⟨fun tp => ⟨((H (tp.1, ⟨tp.2.1.1, tp.2.2⟩)).1, tp.2.1.2),
            (H (tp.1, ⟨tp.2.1.1, tp.2.2⟩)).2⟩, by
          refine Continuous.subtype_mk ?_ _
          have h1 : Continuous (fun tp : unitInterval × ↥((ContinuousMap.fst : C(X × Y, X)) ⁻¹' A) =>
              (tp.1, (⟨tp.2.1.1, tp.2.2⟩ : ↥A))) :=
            continuous_fst.prod_mk
              ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
          exact (continuous_subtype_val.comp (H.continuous.comp h1)).prod_mk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))⟩
      map_zero_left := fun p => by
        apply Subtype.ext; apply Prod.ext
        · have h0 : H (0, ⟨p.1.1, p.2⟩) = (e.invFun.comp e.toFun) ⟨p.1.1, p.2⟩ :=
            H.map_zero_left ⟨p.1.1, p.2⟩
          change (H (0, ⟨p.1.1, p.2⟩)).1 = (e.invFun ⟨p.1.1, hAB p.2⟩).1
          rw [h0]
          change (e.invFun (e.toFun ⟨p.1.1, p.2⟩)).1 = (e.invFun ⟨p.1.1, hAB p.2⟩).1
          rw [he]; rfl
        · rfl
      map_one_left := fun p => by
        apply Subtype.ext; apply Prod.ext
        · have h1 : H (1, ⟨p.1.1, p.2⟩) = (ContinuousMap.id ↑A) ⟨p.1.1, p.2⟩ :=
            H.map_one_left ⟨p.1.1, p.2⟩
          change (H (1, ⟨p.1.1, p.2⟩)).1 = p.1.1
          rw [h1]; rfl
        · rfl }⟩
  right_inv := by
    obtain ⟨H⟩ := e.right_inv
    refine ⟨{
      toContinuousMap :=
        ⟨fun tq => ⟨((H (tq.1, ⟨tq.2.1.1, tq.2.2⟩)).1, tq.2.1.2),
            (H (tq.1, ⟨tq.2.1.1, tq.2.2⟩)).2⟩, by
          refine Continuous.subtype_mk ?_ _
          have h1 : Continuous (fun tq : unitInterval × ↥((ContinuousMap.fst : C(X × Y, X)) ⁻¹' B) =>
              (tq.1, (⟨tq.2.1.1, tq.2.2⟩ : ↥B))) :=
            continuous_fst.prod_mk
              ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
          exact (continuous_subtype_val.comp (H.continuous.comp h1)).prod_mk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))⟩
      map_zero_left := fun q => by
        apply Subtype.ext; apply Prod.ext
        · have h0 : H (0, ⟨q.1.1, q.2⟩) = (e.toFun.comp e.invFun) ⟨q.1.1, q.2⟩ :=
            H.map_zero_left ⟨q.1.1, q.2⟩
          change (H (0, ⟨q.1.1, q.2⟩)).1 = (e.invFun ⟨q.1.1, q.2⟩).1
          rw [h0]
          change (e.toFun (e.invFun ⟨q.1.1, q.2⟩)).1 = (e.invFun ⟨q.1.1, q.2⟩).1
          rw [he]; rfl
        · rfl
      map_one_left := fun q => by
        apply Subtype.ext; apply Prod.ext
        · have h1 : H (1, ⟨q.1.1, q.2⟩) = (ContinuousMap.id ↑B) ⟨q.1.1, q.2⟩ :=
            H.map_one_left ⟨q.1.1, q.2⟩
          change (H (1, ⟨q.1.1, q.2⟩)).1 = q.1.1
          rw [h1]; rfl
        · rfl }⟩

/-- Single-cell excision for `MappingCone g × Y → MappingCone g`, transferring bijectivity and
injectivity from `(ClosedBall (p + 1) × Y, S^p × Y) → (ClosedBall (p + 1), S^p)`. -/
private lemma prodCellExcision
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : ℕ} (g : C(Sphere p, X)) (q : ℕ) :
    let AX : Set (MappingCone g) := Set.range (mappingConeInr g)
    let π : C(MappingCone g × Y, MappingCone g) := ContinuousMap.fst
    let pr₁ : C(ClosedBall (p + 1) × Y, ClosedBall (p + 1)) := ContinuousMap.fst
    (Function.Bijective (relCohomologyMap pr₁ (Set.mapsTo_preimage pr₁ (closedBallBoundary p)) q) →
      Function.Bijective (relCohomologyMap π (Set.mapsTo_preimage π AX) q)) ∧
    (Function.Injective (relCohomologyMap pr₁ (Set.mapsTo_preimage pr₁ (closedBallBoundary p)) q) →
      Function.Injective (relCohomologyMap π (Set.mapsTo_preimage π AX) q)) := by
  intro AX π pr₁
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hab : (1 / 2 : ℝ) < 3 / 4 := by norm_num
  have hb0 : (0 : ℝ) < 3 / 4 := by norm_num
  have hb1 : (3 / 4 : ℝ) < 1 := by norm_num
  have hr0 : (0 : ℝ) < 2 / 3 := by norm_num
  have hr1 : (2 / 3 : ℝ) < 1 := by norm_num
  let U_M := Uimg g (1 / 2)
  let U_E := π ⁻¹' U_M
  let K_M := ballImg g (3 / 4)
  let K_E := π ⁻¹' K_M
  -- Step 1: Open-collar thickening
  have hsub_M : AX ⊆ U_M := subset_Uimg_AX g (1 / 2)
  have hsub_E : π ⁻¹' AX ⊆ U_E := Set.preimage_mono hsub_M
  have hstep1_M : Function.Bijective (relCohomologyMap (ContinuousMap.id _) hsub_M q) :=
    bijective_relCohomologyMap_thicken hsub_M (homotopyEquiv_AX_Uimg g ha0 ha1) rfl q
  have hstep1_E : Function.Bijective (relCohomologyMap (ContinuousMap.id _) hsub_E q) :=
    bijective_relCohomologyMap_thicken hsub_E
      (homotopyEquiv_preimage_fst hsub_M (homotopyEquiv_AX_Uimg g ha0 ha1) rfl) rfl q
  have hcomm1 : ∀ x,
      relCohomologyMap (ContinuousMap.id _) hsub_E q
        (relCohomologyMap π (Set.mapsTo_preimage π U_M) q x) =
      relCohomologyMap π (Set.mapsTo_preimage π AX) q
        (relCohomologyMap (ContinuousMap.id _) hsub_M q x) := fun x => by
    have hL := LinearMap.congr_fun
      (relCohomologyMap_comp π (Set.mapsTo_preimage π U_M) (ContinuousMap.id _) hsub_E q).symm x
    have hR := LinearMap.congr_fun
      (relCohomologyMap_comp (ContinuousMap.id _) hsub_M π (Set.mapsTo_preimage π AX) q).symm x
    exact hL.trans ((LinearMap.congr_fun (relCohomologyMap_congr (by ext e; rfl) _ _ q) x).trans hR.symm)
  -- Step 2: Excision of `K_Mᶜ` and `K_Eᶜ`
  have hcl_M : closure (K_Mᶜ) ⊆ interior U_M :=
    closure_compl_ballImg_subset_interior_Uimg g hab hb1
  have hcl_E : closure (K_Eᶜ) ⊆ interior U_E := by
    have h1 : K_Eᶜ = π ⁻¹' (K_Mᶜ) := rfl
    rw [h1]
    exact (π.continuous.closure_preimage_subset _).trans
      ((Set.preimage_mono hcl_M).trans (preimage_interior_subset_interior_preimage π.continuous))
  have hstep2_M : Function.Bijective
      (relCohomologyMap (X := ↑((K_Mᶜ)ᶜ : Set (MappingCone g))) (Y := MappingCone g)
        (A := { z : ↑((K_Mᶜ)ᶜ : Set (MappingCone g)) | (z : MappingCone g) ∈ U_M }) (B := U_M)
        (subtypeIncl ((K_Mᶜ)ᶜ : Set (MappingCone g))) (fun _ hz => hz) q) :=
    HopfInvariantOne.Impl.Cohomology.Main.excision (K_Mᶜ) U_M hcl_M q
  have hstep2_E : Function.Bijective
      (relCohomologyMap (X := ↑((K_Eᶜ)ᶜ : Set (MappingCone g × Y))) (Y := MappingCone g × Y)
        (A := { e : ↑((K_Eᶜ)ᶜ : Set (MappingCone g × Y)) | (e : MappingCone g × Y) ∈ U_E }) (B := U_E)
        (subtypeIncl ((K_Eᶜ)ᶜ : Set (MappingCone g × Y))) (fun _ he => he) q) :=
    HopfInvariantOne.Impl.Cohomology.Main.excision (K_Eᶜ) U_E hcl_E q
  let πK : C(↑((K_Eᶜ)ᶜ : Set (MappingCone g × Y)), ↑((K_Mᶜ)ᶜ : Set (MappingCone g))) :=
    ⟨fun e => ⟨π e.1, e.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hπK_maps : Set.MapsTo πK
      { e : ↑((K_Eᶜ)ᶜ : Set (MappingCone g × Y)) | (e : MappingCone g × Y) ∈ U_E }
      { z : ↑((K_Mᶜ)ᶜ : Set (MappingCone g)) | (z : MappingCone g) ∈ U_M } := fun _ he => he
  have hcomm2 : ∀ x,
      relCohomologyMap πK hπK_maps q
        (relCohomologyMap (subtypeIncl ((K_Mᶜ)ᶜ : Set (MappingCone g))) (fun _ hz => hz) q x) =
      relCohomologyMap (subtypeIncl ((K_Eᶜ)ᶜ : Set (MappingCone g × Y))) (fun _ he => he) q
        (relCohomologyMap π (Set.mapsTo_preimage π U_M) q x) := fun x => by
    have hL := LinearMap.congr_fun
      (relCohomologyMap_comp (subtypeIncl ((K_Mᶜ)ᶜ : Set (MappingCone g))) (fun _ hz => hz)
        πK hπK_maps q).symm x
    have hR := LinearMap.congr_fun
      (relCohomologyMap_comp π (Set.mapsTo_preimage π U_M)
        (subtypeIncl ((K_Eᶜ)ᶜ : Set (MappingCone g × Y))) (fun _ he => he) q).symm x
    exact hL.trans ((LinearMap.congr_fun (relCohomologyMap_congr (by ext e; rfl) _ _ q) x).trans hR.symm)
  -- Step 3: Rescaling homeomorphism `ClosedBall (p + 1) ≃ₜ ↑((K_Mᶜ)ᶜ)` and its product with `Y`
  let eM : ClosedBall (p + 1) ≃ₜ ↑((K_Mᶜ)ᶜ : Set (MappingCone g)) :=
    ((scaleBallHomeo p hb0 hb1).trans (homeomorph_DbSet_ballImg g hb1)).trans
      (Homeomorph.setCongr (compl_compl K_M).symm)
  let V : Set (ClosedBall (p + 1)) := { x | (2 / 3 : ℝ) < ‖x.1‖ }
  have heM_val : ∀ x : ClosedBall (p + 1),
      (eM x).1 = mappingConeInl g ((scaleBallHomeo p hb0 hb1 x).1) := fun _ => rfl
  have heM_mem : ∀ x : ClosedBall (p + 1), (eM x).1 ∈ U_M ↔ x ∈ V := fun x => by
    rw [heM_val, mem_Uimg_iff_of_inl g ha1]
    change (1 / 2 : ℝ) < ‖(3 / 4 : ℝ) • x.1‖ ↔ (2 / 3 : ℝ) < ‖x.1‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb0]
    constructor <;> intro h <;> linarith
  let eE : ClosedBall (p + 1) × Y ≃ₜ ↑((K_Eᶜ)ᶜ : Set (MappingCone g × Y)) :=
    { toFun := fun xy => ⟨((eM xy.1).1, xy.2), (eM xy.1).2⟩
      invFun := fun e => (eM.symm ⟨e.1.1, e.2⟩, e.1.2)
      left_inv := fun xy => by
        apply Prod.ext
        · exact eM.symm_apply_apply xy.1
        · rfl
      right_inv := fun e => by
        apply Subtype.ext; apply Prod.ext
        · exact congrArg Subtype.val (eM.apply_symm_apply ⟨e.1.1, e.2⟩)
        · rfl
      continuous_toFun :=
        continuous_induced_rng.mpr
          ((continuous_subtype_val.comp (eM.continuous.comp continuous_fst)).prod_mk continuous_snd)
      continuous_invFun := by
        have h1 : Continuous (fun e : ↑((K_Eᶜ)ᶜ : Set (MappingCone g × Y)) =>
            (⟨e.1.1, e.2⟩ : ↑((K_Mᶜ)ᶜ : Set (MappingCone g)))) :=
          (continuous_fst.comp continuous_subtype_val).subtype_mk _
        exact (eM.symm.continuous.comp h1).prod_mk (continuous_snd.comp continuous_subtype_val) }
  have heM_maps : Set.MapsTo eM.toContinuousMap V
      { z : ↑((K_Mᶜ)ᶜ : Set (MappingCone g)) | (z : MappingCone g) ∈ U_M } :=
    fun x hx => (heM_mem x).mpr hx
  have heM_symm_maps : Set.MapsTo eM.symm.toContinuousMap
      { z : ↑((K_Mᶜ)ᶜ : Set (MappingCone g)) | (z : MappingCone g) ∈ U_M } V :=
    fun z hz => (heM_mem (eM.symm z)).mp (by simpa using hz)
  have heE_maps : Set.MapsTo eE.toContinuousMap (pr₁ ⁻¹' V)
      { e : ↑((K_Eᶜ)ᶜ : Set (MappingCone g × Y)) | (e : MappingCone g × Y) ∈ U_E } :=
    fun xy hxy => (heM_mem xy.1).mpr hxy
  have heE_symm_maps : Set.MapsTo eE.symm.toContinuousMap
      { e : ↑((K_Eᶜ)ᶜ : Set (MappingCone g × Y)) | (e : MappingCone g × Y) ∈ U_E }
      (pr₁ ⁻¹' V) :=
    fun e he => (heM_mem (eM.symm ⟨e.1.1, e.2⟩)).mp (by
      have h := congrArg Subtype.val (eM.apply_symm_apply ⟨e.1.1, e.2⟩)
      change (eM (eM.symm ⟨e.1.1, e.2⟩)).1 ∈ U_M
      rw [h]; exact he)
  have hstep3_M : Function.Bijective (relCohomologyMap eM.toContinuousMap heM_maps q) :=
    bijective_relCohomologyMap_of_homeomorph HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
      eM heM_maps heM_symm_maps q
  have hstep3_E : Function.Bijective (relCohomologyMap eE.toContinuousMap heE_maps q) :=
    bijective_relCohomologyMap_of_homeomorph HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
      eE heE_maps heE_symm_maps q
  have hcomm3 : ∀ x,
      relCohomologyMap pr₁ (Set.mapsTo_preimage pr₁ V) q
        (relCohomologyMap eM.toContinuousMap heM_maps q x) =
      relCohomologyMap eE.toContinuousMap heE_maps q
        (relCohomologyMap πK hπK_maps q x) := fun x => by
    have hL := LinearMap.congr_fun
      (relCohomologyMap_comp eM.toContinuousMap heM_maps pr₁ (Set.mapsTo_preimage pr₁ V) q).symm x
    have hR := LinearMap.congr_fun
      (relCohomologyMap_comp πK hπK_maps eE.toContinuousMap heE_maps q).symm x
    exact hL.trans ((LinearMap.congr_fun (relCohomologyMap_congr (by ext xy; rfl) _ _ q) x).trans hR.symm)
  -- Step 4: Boundary thickening `(D, S^p) ↪ (D, V)` and `(D × Y, S^p × Y) ↪ (D × Y, V × Y)`
  have hsub_D : closedBallBoundary p ⊆ V := by
    rintro x ⟨s, rfl⟩
    change (2 / 3 : ℝ) < ‖(sb p s).1‖
    rw [norm_sb_eq_one p s]
    exact hr1
  have hsub_DY : pr₁ ⁻¹' closedBallBoundary p ⊆ pr₁ ⁻¹' V := Set.preimage_mono hsub_D
  have hstep4_M : Function.Bijective (relCohomologyMap (ContinuousMap.id _) hsub_D q) :=
    bijective_relCohomologyMap_thicken hsub_D (homotopyEquiv_bdry_openAnn p hr0 hr1) rfl q
  have hstep4_E : Function.Bijective (relCohomologyMap (ContinuousMap.id _) hsub_DY q) :=
    bijective_relCohomologyMap_thicken hsub_DY (homotopyEquiv_bdryProd_openAnnProd p hr0 hr1 Y) rfl q
  have hcomm4 : ∀ x,
      relCohomologyMap (ContinuousMap.id _) hsub_DY q
        (relCohomologyMap pr₁ (Set.mapsTo_preimage pr₁ V) q x) =
      relCohomologyMap pr₁ (Set.mapsTo_preimage pr₁ (closedBallBoundary p)) q
        (relCohomologyMap (ContinuousMap.id _) hsub_D q x) := fun x => by
    have hL := LinearMap.congr_fun
      (relCohomologyMap_comp pr₁ (Set.mapsTo_preimage pr₁ V) (ContinuousMap.id _) hsub_DY q).symm x
    have hR := LinearMap.congr_fun
      (relCohomologyMap_comp (ContinuousMap.id _) hsub_D pr₁ (Set.mapsTo_preimage pr₁ (closedBallBoundary p)) q).symm x
    exact hL.trans ((LinearMap.congr_fun (relCohomologyMap_congr (by ext xy; rfl) _ _ q) x).trans hR.symm)
  -- Chain transfers
  have t4 := transfer_bijective_injective hcomm4 hstep4_M hstep4_E
  have t3 := transfer_bijective_injective (fun x => (hcomm3 x).symm) hstep3_M hstep3_E
  have t2 := transfer_bijective_injective (fun x => (hcomm2 x).symm) hstep2_M hstep2_E
  have t1_rev :
      (Function.Bijective (relCohomologyMap π (Set.mapsTo_preimage π U_M) q) →
       Function.Bijective (relCohomologyMap π (Set.mapsTo_preimage π AX) q)) ∧
      (Function.Injective (relCohomologyMap π (Set.mapsTo_preimage π U_M) q) →
       Function.Injective (relCohomologyMap π (Set.mapsTo_preimage π AX) q)) := by
    let eM1 := Equiv.ofBijective _ hstep1_M
    let eE1 := Equiv.ofBijective _ hstep1_E
    have hcomm1' : ∀ y,
        eE1.symm (relCohomologyMap π (Set.mapsTo_preimage π AX) q y) =
        relCohomologyMap π (Set.mapsTo_preimage π U_M) q (eM1.symm y) := fun y => by
      apply eE1.injective
      rw [Equiv.apply_symm_apply]
      change relCohomologyMap π (Set.mapsTo_preimage π AX) q y =
        relCohomologyMap (ContinuousMap.id _) hsub_E q
          (relCohomologyMap π (Set.mapsTo_preimage π U_M) q (eM1.symm y))
      rw [hcomm1]
      change relCohomologyMap π (Set.mapsTo_preimage π AX) q y =
        relCohomologyMap π (Set.mapsTo_preimage π AX) q (eM1 (eM1.symm y))
      rw [Equiv.apply_symm_apply]
    exact transfer_bijective_injective hcomm1' eM1.symm.bijective eE1.symm.bijective
  exact ⟨fun h => t1_rev.1 (t2.1 (t3.1 (t4.1 h))),
         fun h => t1_rev.2 (t2.2 (t3.2 (t4.2 h)))⟩

/-- Single-cell relative cohomology step for `MappingCone g × Y → MappingCone g` when `p ≥ n`
and `Y` is `n`-connected. -/
private lemma prodCellStep
    (n : ℕ) (hn : 1 ≤ n)
    {Y : Type} [TopologicalSpace Y] (hY : IsNConnected n Y)
    (X : PointedSpace) (p : ℕ) (hnp : n ≤ p) (g : C(Sphere p, X.space)) :
    let AX : Set (MappingCone g) := Set.range (mappingConeInr g)
    let π : C(MappingCone g × Y, MappingCone g) := ContinuousMap.fst
    (∀ q ≤ 2 * n + 1, Function.Bijective (relCohomologyMap π (Set.mapsTo_preimage π AX) q)) ∧
    Function.Injective (relCohomologyMap π (Set.mapsTo_preimage π AX) (2 * n + 2)) := by
  intro AX π
  have hp : 1 ≤ p := le_trans hn hnp
  have hConn := SerreCWCellConnVanish.Basic.connectedCohomologyVanishing n Y hY
  have hDisk := SerreCWCellDiskProd.Basic.diskProductRelCohomology p hp Y hY.1
  constructor
  · intro q hq
    apply (prodCellExcision (Y := Y) g q).1
    by_cases hqp : q ≤ p + 1
    · exact (hDisk q).2.1 hqp
    · have hlt : p + 1 < q := Nat.lt_of_not_ge hqp
      have hk1 : 1 ≤ q - (p + 1) := by omega
      have hkn : q - (p + 1) ≤ n := by omega
      exact (hDisk q).2.2 hlt (hConn (q - (p + 1)) hk1 hkn)
  · exact (prodCellExcision (Y := Y) g (2 * n + 2)).2 (hDisk (2 * n + 2)).1

/-- Canonical homeomorphism `X ≃ₜ Set.range (mappingConeInr g)`. -/
private noncomputable def mappingConeInrHomeoRange
    {p : ℕ} {X : Type} [TopologicalSpace X] (g : C(Sphere p, X)) :
    X ≃ₜ Set.range (mappingConeInr g) where
  toEquiv := Equiv.ofInjective (mappingConeInr g) (mappingConeInr_injective g)
  continuous_toFun := (mappingConeInr g).continuous.subtype_mk _
  continuous_invFun := by
    rw [continuous_iff_isClosed]
    intro s hs
    have hclosed : IsClosed ((mappingConeInr g) '' s) := mappingConeInr_isClosedMap g s hs
    have hpre :
        (Equiv.ofInjective (mappingConeInr g) (mappingConeInr_injective g)).symm ⁻¹' s =
          Subtype.val ⁻¹' ((mappingConeInr g) '' s) := by
      ext ⟨y, x, rfl⟩
      constructor
      · intro hx
        refine ⟨x, ?_, rfl⟩
        simpa [Equiv.ofInjective_symm_apply] using hx
      · rintro ⟨x', hx', hxx'⟩
        have heq : x' = x := mappingConeInr_injective g hxx'
        subst heq
        simpa [Equiv.ofInjective_symm_apply] using hx'
    change IsClosed ((Equiv.ofInjective (mappingConeInr g) (mappingConeInr_injective g)).symm ⁻¹' s)
    rw [hpre]
    exact hclosed.preimage continuous_subtype_val

/-- Main CW-induction theorem: for any `n ≥ 1`, any `n`-connected space `Y`, and any finite reduced
CW complex `W` with cells in dimensions `≥ n + 1`, the projection
`fst : (W × Y, {w₀} × Y) → (W, {w₀})` induces a bijection on `H^q(-; ℤ₂)` for all `q ≤ 2n + 1`
and an injection for `q = 2n + 2`. -/
theorem prodCWBijective
    (n : ℕ) (hn : 1 ≤ n)
    {Y : Type} [TopologicalSpace Y] (hY : IsNConnected n Y)
    (W : PointedSpace) (hW : IsFinReducedCW n W) :
    (∀ q ≤ 2 * n + 1,
      Function.Bijective
        (relCohomologyMap (ContinuousMap.fst : C(W.space × Y, W.space))
          (Set.mapsTo_preimage _ {W.base}) q)) ∧
    Function.Injective
      (relCohomologyMap (ContinuousMap.fst : C(W.space × Y, W.space))
        (Set.mapsTo_preimage _ {W.base}) (2 * n + 2)) := by
  rcases SqUniqueSuspInjSerreCWCellTriple.Basic.tripleLES with ⟨δ, hexact, hnat⟩
  induction hW with
  | @pt X hU =>
      have hXuniv : ({X.base} : Set X.space) = Set.univ := by
        ext x; simp [Subsingleton.elim x X.base]
      have hEuniv : (ContinuousMap.fst : C(X.space × Y, X.space)) ⁻¹' {X.base} = Set.univ := by
        ext p; simp [Subsingleton.elim p.1 X.base]
      have hbij : ∀ q : ℕ,
          Function.Bijective
            (relCohomologyMap (ContinuousMap.fst : C(X.space × Y, X.space))
              (Set.mapsTo_preimage _ {X.base}) q) := by
        intro q
        refine ⟨?_, ?_⟩
        · intro x y _
          rw [relSingCohomology_eq_zero_of_eq_univ hXuniv q x,
            relSingCohomology_eq_zero_of_eq_univ hXuniv q y]
        · intro y
          refine ⟨0, ?_⟩
          rw [map_zero, relSingCohomology_eq_zero_of_eq_univ hEuniv q y]
      exact ⟨fun q _ => hbij q, (hbij (2 * n + 2)).1⟩
  | @attach X hX p hp g ih =>
      let X' : PointedSpace := attachCell X p g
      let AX : Set (MappingCone g) := Set.range (mappingConeInr g)
      let CX : Set (MappingCone g) := {X'.base}
      have hCA_X : CX ⊆ AX := by
        rintro _ rfl; exact ⟨X.base, rfl⟩
      let E' : Type := MappingCone g × Y
      let π : C(E', MappingCone g) := ContinuousMap.fst
      let AE : Set E' := π ⁻¹' AX
      let CE : Set E' := π ⁻¹' CX
      have hCA_E : CE ⊆ AE := Set.preimage_mono hCA_X
      have hπA : Set.MapsTo π AE AX := Set.mapsTo_preimage π AX
      have hπC : Set.MapsTo π CE CX := Set.mapsTo_preimage π CX
      let πA : C(↥AE, ↥AX) :=
        ⟨fun a => ⟨π a.1, hπA a.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
      have hπAC : Set.MapsTo πA (tripleSubSet AE CE) (tripleSubSet AX CX) :=
        fun _ ha => hπC ha
      let eX : X.space ≃ₜ ↥AX := mappingConeInrHomeoRange g
      have heX_fwd : Set.MapsTo (eX : C(X.space, ↥AX)) {X.base} (tripleSubSet AX CX) := by
        rintro _ rfl; rfl
      have heX_bwd : Set.MapsTo (eX.symm : C(↥AX, X.space)) (tripleSubSet AX CX) {X.base} := by
        rintro ⟨_, x, rfl⟩ hx
        change mappingConeInr g x = mappingConeInr g X.base at hx
        have hx' : x = X.base := mappingConeInr_injective g hx
        subst hx'
        change (Equiv.ofInjective (mappingConeInr g) (mappingConeInr_injective g)).symm
          ⟨mappingConeInr g X.base, X.base, rfl⟩ = X.base
        exact Equiv.ofInjective_symm_apply _ _
      let eE : X.space × Y ≃ₜ ↥AE :=
        { toFun := fun xy => ⟨(mappingConeInr g xy.1, xy.2), ⟨xy.1, rfl⟩⟩
          invFun := fun a => (eX.symm ⟨a.1.1, a.2⟩, a.1.2)
          left_inv := fun xy => by
            apply Prod.ext
            · exact eX.symm_apply_apply xy.1
            · rfl
          right_inv := fun a => by
            apply Subtype.ext; apply Prod.ext
            · exact congrArg Subtype.val (eX.apply_symm_apply ⟨a.1.1, a.2⟩)
            · rfl
          continuous_toFun :=
            (((mappingConeInr g).continuous.comp continuous_fst).prod_mk continuous_snd).subtype_mk _
          continuous_invFun := by
            have hfst : Continuous (fun a : ↥AE => (⟨a.1.1, a.2⟩ : ↥AX)) :=
              (continuous_fst.comp continuous_subtype_val).subtype_mk _
            exact (eX.continuous_invFun.comp hfst).prod_mk (continuous_snd.comp continuous_subtype_val) }
      have heE_fwd :
          Set.MapsTo (eE : C(X.space × Y, ↥AE))
            ((ContinuousMap.fst : C(X.space × Y, X.space)) ⁻¹' {X.base}) (tripleSubSet AE CE) := by
        intro xy hxy
        change mappingConeInr g xy.1 = mappingConeInr g X.base
        exact congrArg (mappingConeInr g) hxy
      have heE_bwd :
          Set.MapsTo (eE.symm : C(↥AE, X.space × Y))
            (tripleSubSet AE CE) ((ContinuousMap.fst : C(X.space × Y, X.space)) ⁻¹' {X.base}) := by
        intro a ha
        have hval : mappingConeInr g (eX.symm ⟨a.1.1, a.2⟩) = a.1.1 :=
          congrArg Subtype.val (eX.apply_symm_apply ⟨a.1.1, a.2⟩)
        change eX.symm ⟨a.1.1, a.2⟩ = X.base
        apply mappingConeInr_injective g
        rw [hval]
        exact ha
      have hsq_top :
          (eX : C(X.space, ↥AX)).comp (ContinuousMap.fst : C(X.space × Y, X.space)) =
          πA.comp (eE : C(X.space × Y, ↥AE)) := by
        ext xy; rfl
      have hα_transfer : ∀ k : ℕ,
          (Function.Bijective
            (relCohomologyMap (ContinuousMap.fst : C(X.space × Y, X.space))
              (Set.mapsTo_preimage _ {X.base}) k) →
            Function.Bijective (relCohomologyMap πA hπAC k)) ∧
          (Function.Injective
            (relCohomologyMap (ContinuousMap.fst : C(X.space × Y, X.space))
              (Set.mapsTo_preimage _ {X.base}) k) →
            Function.Injective (relCohomologyMap πA hπAC k)) := by
        intro k
        have hbijX := bijective_relCohomologyMap_of_homeomorph
          HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle eX heX_fwd heX_bwd k
        have hbijE := bijective_relCohomologyMap_of_homeomorph
          HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle eE heE_fwd heE_bwd k
        have hcomm : ∀ x,
            relCohomologyMap (eE : C(X.space × Y, ↥AE)) heE_fwd k
              (relCohomologyMap πA hπAC k x) =
            relCohomologyMap (ContinuousMap.fst : C(X.space × Y, X.space))
              (Set.mapsTo_preimage _ {X.base}) k
              (relCohomologyMap (eX : C(X.space, ↥AX)) heX_fwd k x) := fun x => by
          have hL := LinearMap.congr_fun
            (relCohomologyMap_comp πA hπAC (eE : C(X.space × Y, ↥AE)) heE_fwd k).symm x
          have hR := LinearMap.congr_fun
            (relCohomologyMap_comp (eX : C(X.space, ↥AX)) heX_fwd
              (ContinuousMap.fst : C(X.space × Y, X.space))
              (Set.mapsTo_preimage _ {X.base}) k).symm x
          exact hL.trans ((LinearMap.congr_fun (relCohomologyMap_congr hsq_top.symm _ _ k) x).trans hR.symm)
        exact transfer_bijective_injective hcomm hbijX hbijE
      have hα_bij : ∀ q ≤ 2 * n + 1, Function.Bijective (relCohomologyMap πA hπAC q) :=
        fun q hq => (hα_transfer q).1 (ih.1 q hq)
      have hα_injTop : Function.Injective (relCohomologyMap πA hπAC (2 * n + 2)) :=
        (hα_transfer (2 * n + 2)).2 ih.2
      have hStepRes := prodCellStep n hn hY X p hp g
      have hβ_bij : ∀ q ≤ 2 * n + 1, Function.Bijective (relCohomologyMap π hπA q) := hStepRes.1
      have hβ_injTop : Function.Injective (relCohomologyMap π hπA (2 * n + 2)) := hStepRes.2
      have hexX := hexact (MappingCone g) AX CX hCA_X
      have hexE := hexact E' AE CE hCA_E
      have hcomm_j : ∀ (k : ℕ) (b : RelSingCohomology (MappingCone g) AX k),
          relCohomologyMap π hπC k (relCohomologyMap (ContinuousMap.id (MappingCone g)) hCA_X k b) =
          relCohomologyMap (ContinuousMap.id E') hCA_E k (relCohomologyMap π hπA k b) := by
        intro k b
        have h1 := LinearMap.congr_fun
          (relCohomologyMap_comp (ContinuousMap.id (MappingCone g)) hCA_X π hπC k) b
        have h2 := LinearMap.congr_fun
          (relCohomologyMap_comp π hπA (ContinuousMap.id E') hCA_E k) b
        simp only [LinearMap.comp_apply] at h1 h2
        calc
          relCohomologyMap π hπC k (relCohomologyMap (ContinuousMap.id (MappingCone g)) hCA_X k b)
            = relCohomologyMap ((ContinuousMap.id (MappingCone g)).comp π) _ k b := h1.symm
          _ = relCohomologyMap (π.comp (ContinuousMap.id E')) _ k b :=
              LinearMap.congr_fun (relCohomologyMap_congr (by ext q; rfl) _ _ k) b
          _ = relCohomologyMap (ContinuousMap.id E') hCA_E k (relCohomologyMap π hπA k b) := h2
      have hcomm_i : ∀ (k : ℕ) (c : RelSingCohomology (MappingCone g) CX k),
          relCohomologyMap πA hπAC k
            (relCohomologyMap (subtypeIncl AX)
              (fun _ h => h : Set.MapsTo (subtypeIncl AX) (tripleSubSet AX CX) CX) k c) =
          relCohomologyMap (subtypeIncl AE)
            (fun _ h => h : Set.MapsTo (subtypeIncl AE) (tripleSubSet AE CE) CE) k
            (relCohomologyMap π hπC k c) := by
        intro k c
        have h1 := LinearMap.congr_fun
          (relCohomologyMap_comp (subtypeIncl AX)
            (fun _ h => h : Set.MapsTo (subtypeIncl AX) (tripleSubSet AX CX) CX) πA hπAC k) c
        have h2 := LinearMap.congr_fun
          (relCohomologyMap_comp π hπC (subtypeIncl AE)
            (fun _ h => h : Set.MapsTo (subtypeIncl AE) (tripleSubSet AE CE) CE) k) c
        simp only [LinearMap.comp_apply] at h1 h2
        calc
          relCohomologyMap πA hπAC k
              (relCohomologyMap (subtypeIncl AX)
                (fun _ h => h : Set.MapsTo (subtypeIncl AX) (tripleSubSet AX CX) CX) k c)
            = relCohomologyMap ((subtypeIncl AX).comp πA) _ k c := h1.symm
          _ = relCohomologyMap (π.comp (subtypeIncl AE)) _ k c :=
              LinearMap.congr_fun (relCohomologyMap_congr (by ext q; rfl) _ _ k) c
          _ = relCohomologyMap (subtypeIncl AE)
                (fun _ h => h : Set.MapsTo (subtypeIncl AE) (tripleSubSet AE CE) CE) k
                (relCohomologyMap π hπC k c) := h2
      have hcomm_δ : ∀ k a,
          relCohomologyMap π hπA (k + 1) (δ (MappingCone g) AX CX hCA_X k a) =
          δ E' AE CE hCA_E k (relCohomologyMap πA hπAC k a) :=
        fun k a => hnat E' (MappingCone g) AE CE hCA_E AX CX hCA_X π hπA hπC k a
      have hβ_inj_all : ∀ q ≤ 2 * n + 2, Function.Injective (relCohomologyMap π hπA q) := by
        intro q hq
        by_cases hle : q ≤ 2 * n + 1
        · exact (hβ_bij q hle).1
        · have heq : q = 2 * n + 2 := by omega
          subst heq; exact hβ_injTop
      have hα_inj_all : ∀ q ≤ 2 * n + 2, Function.Injective (relCohomologyMap πA hπAC q) := by
        intro q hq
        by_cases hle : q ≤ 2 * n + 1
        · exact (hα_bij q hle).1
        · have heq : q = 2 * n + 2 := by omega
          subst heq; exact hα_injTop
      have hγ_inj : ∀ q ≤ 2 * n + 2, Function.Injective (relCohomologyMap π hπC q) := by
        intro q hq
        cases q with
        | zero =>
            exact chase_zero_inj
              (relCohomologyMap (ContinuousMap.id (MappingCone g)) hCA_X 0)
              (relCohomologyMap (subtypeIncl AX) (fun _ h => h) 0)
              (relCohomologyMap (ContinuousMap.id E') hCA_E 0)
              (relCohomologyMap (subtypeIncl AE) (fun _ h => h) 0)
              (relCohomologyMap π hπA 0) (relCohomologyMap π hπC 0) (relCohomologyMap πA hπAC 0)
              hexE.1 (hexX.2 0).1 (hcomm_j 0) (hcomm_i 0)
              (hβ_inj_all 0 (by omega)) (hα_inj_all 0 (by omega))
        | succ m =>
            exact chase_four_inj
              (δ (MappingCone g) AX CX hCA_X m)
              (relCohomologyMap (ContinuousMap.id (MappingCone g)) hCA_X (m + 1))
              (relCohomologyMap (subtypeIncl AX) (fun _ h => h) (m + 1))
              (δ E' AE CE hCA_E m)
              (relCohomologyMap (ContinuousMap.id E') hCA_E (m + 1))
              (relCohomologyMap (subtypeIncl AE) (fun _ h => h) (m + 1))
              (relCohomologyMap πA hπAC m) (relCohomologyMap π hπA (m + 1))
              (relCohomologyMap π hπC (m + 1)) (relCohomologyMap πA hπAC (m + 1))
              (hexX.2 (m + 1)).1 (hexX.2 m).2.2 (hexE.2 m).2.2
              (hcomm_δ m) (hcomm_j (m + 1)) (hcomm_i (m + 1))
              (hα_bij m (by omega)).2 (hβ_inj_all (m + 1) hq) (hα_inj_all (m + 1) hq)
      have hγ_surj : ∀ q ≤ 2 * n + 1, Function.Surjective (relCohomologyMap π hπC q) := by
        intro q hq
        exact chase_four_surj
          (relCohomologyMap (ContinuousMap.id (MappingCone g)) hCA_X q)
          (relCohomologyMap (subtypeIncl AX) (fun _ h => h) q)
          (δ (MappingCone g) AX CX hCA_X q)
          (relCohomologyMap (ContinuousMap.id E') hCA_E q)
          (relCohomologyMap (subtypeIncl AE) (fun _ h => h) q)
          (δ E' AE CE hCA_E q)
          (relCohomologyMap π hπA q) (relCohomologyMap π hπC q)
          (relCohomologyMap πA hπAC q) (relCohomologyMap π hπA (q + 1))
          (hexX.2 q).2.1 (hexE.2 q).1 (hexE.2 q).2.1
          (hcomm_j q) (hcomm_i q) (hcomm_δ q)
          (hβ_bij q hq).2 (hα_bij q hq).2 (hβ_inj_all (q + 1) (by omega))
      exact ⟨fun q hq => ⟨hγ_inj q (by omega), hγ_surj q hq⟩, hγ_inj (2 * n + 2) le_rfl⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
