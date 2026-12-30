import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Embedding.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreCWCellTriple.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5.AsymSerreCW
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj.CellSlant

/-!
# CW Induction for Slant Injectivity (`IsFinReducedCW 2 X`)

Proves `cw_slantConeMap_injective`: for any finite reduced 2-connected CW complex `X`
(`IsFinReducedCW 2 X`) and any `f : C(X.space, B)`, the slanted mapping-cone map
`slantConeMap : ConeCohom (pullbackProj b₀ f) _ 4 →ₗ RelSingCohomology (PullbackPath b₀ f) F 3`
is injective.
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
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Embedding
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.Duality
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5

private lemma relSingCohomology_eq_zero_of_eq_univ
    {X : Type} [TopologicalSpace X] {A : Set X} (hA : A = Set.univ) (n : ℕ)
    (x : RelSingCohomology X A n) : x = 0 := by
  haveI : Subsingleton (RelSingCochain X A n) :=
    ⟨fun a b => Subtype.ext (funext fun σ => by
      rw [a.2 σ (fun _ _ => by rw [hA]; trivial), b.2 σ (fun _ _ => by rw [hA]; trivial)])⟩
  haveI : Subsingleton (LinearMap.ker (relCoboundary X A n)) :=
    ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  cases n with
  | zero =>
    haveI : Subsingleton (RelSingCohomology X A 0) := by
      unfold RelSingCohomology; infer_instance
    exact Subsingleton.elim x 0
  | succ m =>
    haveI : Subsingleton (RelSingCohomology X A (m + 1)) :=
      Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)
    exact Subsingleton.elim x 0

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
      · intro hx; refine ⟨x, ?_, rfl⟩; simpa [Equiv.ofInjective_symm_apply] using hx
      · rintro ⟨x', hx', hxx'⟩
        have heq : x' = x := mappingConeInr_injective g hxx'
        subst heq; simpa [Equiv.ofInjective_symm_apply] using hx'
    change IsClosed ((Equiv.ofInjective (mappingConeInr g) (mappingConeInr_injective g)).symm ⁻¹' s)
    rw [hpre]
    exact hclosed.preimage continuous_subtype_val

/-- If `coneMap` induced by a pair of homeomorphisms sends `z` to `0`, then `z = 0`. -/
private lemma coneMap_eq_zero_of_homeomorph {E₁ X₁ E₂ X₂ : Type}
    [TopologicalSpace E₁] [TopologicalSpace X₁] [TopologicalSpace E₂] [TopologicalSpace X₂]
    {EA₁ : Set E₁} {A₁ : Set X₁} {EA₂ : Set E₂} {A₂ : Set X₂}
    {p₁ : C(E₁, X₁)} {p₂ : C(E₂, X₂)}
    (hA₁ : Set.MapsTo p₁ EA₁ A₁) (hA₂ : Set.MapsTo p₂ EA₂ A₂)
    (eE : E₁ ≃ₜ E₂) (eX : X₁ ≃ₜ X₂)
    (hfE : Set.MapsTo eE EA₁ EA₂) (hfE_inv : Set.MapsTo eE.symm EA₂ EA₁)
    (hfX : Set.MapsTo eX A₁ A₂) (hfX_inv : Set.MapsTo eX.symm A₂ A₁)
    (hsq : p₂.comp (eE : C(E₁, E₂)) = (eX : C(X₁, X₂)).comp p₁) (n : ℕ)
    (z : ConeCohom p₂ hA₂ n)
    (hz : coneMap hA₁ hA₂ (eE : C(E₁, E₂)) (eX : C(X₁, X₂)) hfE hfX hsq n z = 0) :
    z = 0 := by
  have hsq_inv : p₁.comp (eE.symm : C(E₂, E₁)) = (eX.symm : C(X₂, X₁)).comp p₂ := by
    apply ContinuousMap.ext; intro y
    apply eX.injective
    have h1 := ContinuousMap.congr_fun hsq (eE.symm y)
    change p₂ (eE (eE.symm y)) = eX (p₁ (eE.symm y)) at h1
    rw [eE.apply_symm_apply] at h1
    change eX (p₁ (eE.symm y)) = eX (eX.symm (p₂ y))
    rw [eX.apply_symm_apply, ← h1]
  have hleft : ∀ w : ConeCohom p₂ hA₂ n,
      coneMap hA₂ hA₁ (eE.symm : C(E₂, E₁)) (eX.symm : C(X₂, X₁)) hfE_inv hfX_inv hsq_inv n
        (coneMap hA₁ hA₂ (eE : C(E₁, E₂)) (eX : C(X₁, X₂)) hfE hfX hsq n w) = w := by
    intro w
    obtain ⟨⟨⟨ω, θ⟩, hωθ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    apply congrArg Submodule.Quotient.mk; apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; funext τ
      change ω.1 (((eX : C(X₁, X₂)).comp ((eX.symm : C(X₂, X₁)).comp τ))) = ω.1 τ
      exact congrArg ω.1 (ContinuousMap.ext fun t => eX.apply_symm_apply (τ t))
    · apply Subtype.ext; funext σ
      change θ.1 (((eE : C(E₁, E₂)).comp ((eE.symm : C(E₂, E₁)).comp σ))) = θ.1 σ
      exact congrArg θ.1 (ContinuousMap.ext fun t => eE.apply_symm_apply (σ t))
  rw [← hleft z, hz, map_zero]

private lemma eq_zero_of_coneMap_eq {E₁ X₁ E₂ X₂ : Type}
    [TopologicalSpace E₁] [TopologicalSpace X₁] [TopologicalSpace E₂] [TopologicalSpace X₂]
    {EA₁ : Set E₁} {A₁ : Set X₁} {EA₂ : Set E₂} {A₂ : Set X₂}
    {p₁ : C(E₁, X₁)} {p₂ : C(E₂, X₂)}
    {hA₁ : Set.MapsTo p₁ EA₁ A₁} {hA₂ : Set.MapsTo p₂ EA₂ A₂}
    {fE : C(E₁, E₂)} {fX : C(X₁, X₂)}
    {hfE : Set.MapsTo fE EA₁ EA₂} {hfX : Set.MapsTo fX A₁ A₂}
    {hsq : p₂.comp fE = fX.comp p₁} {n : ℕ}
    {w : ConeCohom p₂ hA₂ n} {z : ConeCohom p₁ hA₁ n}
    (hw : coneMap hA₁ hA₂ fE fX hfE hfX hsq n w = z) (hw0 : w = 0) : z = 0 := by
  rw [← hw, hw0, map_zero]

/-- `H^2(MappingCone g, AX) = 0` for any `(p + 1)`-cell attachment with `p ≥ 2`. -/
private lemma cell_relH2_subsingleton
    (X : PointedSpace) (p : ℕ) (hp : 2 ≤ p) (g : C(Sphere p, X.space)) :
    Subsingleton (RelSingCohomology (MappingCone g) (Set.range (mappingConeInr g)) 2) := by
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hab : (1 / 2 : ℝ) < 3 / 4 := by norm_num
  have hb0 : (0 : ℝ) < 3 / 4 := by norm_num
  have hb1 : (3 / 4 : ℝ) < 1 := by norm_num
  have hr0 : (0 : ℝ) < 2 / 3 := by norm_num
  have hr1 : (2 / 3 : ℝ) < 1 := by norm_num
  let AX : Set (MappingCone g) := Set.range (mappingConeInr g)
  let U_M := Uimg g (1 / 2)
  let K_M := ballImg g (3 / 4)
  have hsub_M : AX ⊆ U_M := subset_Uimg_AX g (1 / 2)
  have hcl_M : closure (K_Mᶜ) ⊆ interior U_M := closure_compl_ballImg_subset_interior_Uimg g hab hb1
  let eM : ClosedBall (p + 1) ≃ₜ ↑((K_Mᶜ)ᶜ : Set (MappingCone g)) :=
    ((scaleBallHomeo p hb0 hb1).trans (homeomorph_DbSet_ballImg g hb1)).trans
      (Homeomorph.setCongr (compl_compl K_M).symm)
  let V : Set (ClosedBall (p + 1)) := { x | (2 / 3 : ℝ) < ‖x.1‖ }
  have heM_mem : ∀ x : ClosedBall (p + 1), (eM x).1 ∈ U_M ↔ x ∈ V := fun x => by
    change mappingConeInl g ((scaleBallHomeo p hb0 hb1 x).1) ∈ U_M ↔ x ∈ V
    rw [mem_Uimg_iff_of_inl g ha1]
    change (1 / 2 : ℝ) < ‖(3 / 4 : ℝ) • x.1‖ ↔ (2 / 3 : ℝ) < ‖x.1‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb0]
    constructor <;> intro h <;> linarith
  have hsub_D : closedBallBoundary p ⊆ V := by
    rintro x ⟨s, rfl⟩
    change (2 / 3 : ℝ) < ‖(sb p s).1‖
    rw [norm_sb_eq_one p s]; exact hr1
  have hsubD2 : Subsingleton (RelSingCohomology (ClosedBall (p + 1)) (closedBallBoundary p) 2) := by
    have hD2 : Subsingleton (SingCohomology (ClosedBall (p + 1)) 2) := by
      have hbi := bijective_cohomologyMap_of_homotopyEquiv
        HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
        { toFun := ContinuousMap.const (ClosedBall (p + 1)) PUnit.unit
          invFun := ContinuousMap.const PUnit (closedBallCenter (p + 1))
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
            map_one_left := fun _ => rfl }⟩ } 2
      have hpt : Subsingleton (SingCohomology PUnit 2) := punit_H_subsingleton 2 (by omega)
      exact ⟨fun a b => by
        rcases hbi.2 a with ⟨a', rfl⟩; rcases hbi.2 b with ⟨b', rfl⟩
        exact congrArg _ (@Subsingleton.elim _ hpt a' b')⟩
    have hS1 : Subsingleton (SingCohomology (closedBallBoundary p) 1) := by
      let eS : Sphere p ≃ₜ closedBallBoundary p :=
        { toFun := fun s => ⟨sb p s, ⟨s, rfl⟩⟩
          invFun := fun x => ⟨x.1.1, by
            rcases x.2 with ⟨s, hs⟩; rw [← hs]
            rw [Metric.mem_sphere, dist_zero_right]; exact norm_sb_eq_one p s⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          continuous_toFun := by
            have h1 : Continuous (fun s : Sphere p => sb p s) := (sb p).continuous
            exact h1.subtype_mk _
          continuous_invFun := by
            have h1 : Continuous (fun x : closedBallBoundary p => x.1.1) :=
              continuous_subtype_val.comp continuous_subtype_val
            exact h1.subtype_mk _ }
      have hbi := bijective_cohomologyMap_of_homeomorph
        HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle eS 1
      have hsp := (HopfInvariantOne.Impl.Cohomology.Main.sphere_cohomology p (by omega) 1).2
        (by omega) (by omega)
      exact ⟨fun a b => hbi.1 (@Subsingleton.elim _ hsp _ _)⟩
    refine ⟨fun a b => sub_eq_zero.mp ?_⟩
    have h0 : relToAbsMap (ClosedBall (p + 1)) (closedBallBoundary p) 2 (a - b) = 0 :=
      @Subsingleton.elim _ hD2 _ _
    have hmem : a - b ∈ LinearMap.range
        (HopfInvariantOne.Impl.Cohomology.PairLES.connectingMap (ClosedBall (p + 1)) (closedBallBoundary p) 1) := by
      rw [HopfInvariantOne.Impl.Cohomology.PairLES.range_connectingMap_eq_ker_relToAbsMap]; exact h0
    rcases hmem with ⟨w, hw⟩
    rw [← hw, @Subsingleton.elim _ hS1 w 0, map_zero]
  have hb4 := bijective_relCohomologyMap_thicken hsub_D (homotopyEquiv_bdry_openAnn p hr0 hr1) rfl 2
  have hb3 := bijective_relCohomologyMap_of_homeomorph
    HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle eM
    (fun x hx => (heM_mem x).mpr hx)
    (fun y hy => (heM_mem (eM.symm y)).mp (by
      have h := congrArg Subtype.val (eM.apply_symm_apply y)
      change (eM (eM.symm y)).1 ∈ U_M; rw [h]; exact hy)) 2
  have hb2 := HopfInvariantOne.Impl.Cohomology.Main.excision (K_Mᶜ) U_M hcl_M 2
  have hb1 := bijective_relCohomologyMap_thicken hsub_M (homotopyEquiv_AX_Uimg g ha0 ha1) rfl 2
  have hsubV : Subsingleton (RelSingCohomology (ClosedBall (p + 1)) V 2) :=
    ⟨fun a b => hb4.1 (@Subsingleton.elim _ hsubD2 _ _)⟩
  have hsubK : Subsingleton (RelSingCohomology ↑((K_Mᶜ)ᶜ : Set (MappingCone g))
      { z | (z : MappingCone g) ∈ U_M } 2) :=
    ⟨fun a b => hb3.1 (@Subsingleton.elim _ hsubV _ _)⟩
  have hsubU : Subsingleton (RelSingCohomology (MappingCone g) U_M 2) :=
    ⟨fun a b => hb2.1 (@Subsingleton.elim _ hsubK _ _)⟩
  exact ⟨fun a b => by
    rcases hb1.2 a with ⟨a', rfl⟩; rcases hb1.2 b with ⟨b', rfl⟩
    exact congrArg _ (@Subsingleton.elim _ hsubU a' b')⟩

/-- `H^2(X, {X.base}) = 0` for any `IsFinReducedCW 2 X`. -/
lemma cw2_relH2_subsingleton (X : PointedSpace) (hX : IsFinReducedCW 2 X) :
    Subsingleton (RelSingCohomology X.space {X.base} 2) := by
  rcases SqUniqueSuspInjSerreCWCellTriple.Basic.tripleLES with ⟨δ, hexact, _⟩
  induction hX with
  | @pt X hU =>
    have hXuniv : ({X.base} : Set X.space) = Set.univ := by ext x; simp [Subsingleton.elim x X.base]
    exact ⟨fun a b => by
      rw [relSingCohomology_eq_zero_of_eq_univ hXuniv 2 a,
          relSingCohomology_eq_zero_of_eq_univ hXuniv 2 b]⟩
  | @attach X hX p hp g ih =>
    let AX : Set (MappingCone g) := Set.range (mappingConeInr g)
    let CX : Set (MappingCone g) := {(attachCell X p g).base}
    have hCA_X : CX ⊆ AX := by rintro _ rfl; exact ⟨X.base, rfl⟩
    let eX : X.space ≃ₜ ↥AX := mappingConeInrHomeoRange g
    have heX_fwd : Set.MapsTo (eX : C(X.space, ↥AX)) {X.base} (tripleSubSet AX CX) := by
      rintro _ rfl; rfl
    have heX_bwd : Set.MapsTo (eX.symm : C(↥AX, X.space)) (tripleSubSet AX CX) {X.base} := by
      rintro ⟨_, x, rfl⟩ hx
      have hx' : x = X.base := mappingConeInr_injective g hx
      subst hx'
      exact Equiv.ofInjective_symm_apply (mappingConeInr_injective g) _
    have hbijX := bijective_relCohomologyMap_of_homeomorph
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle eX heX_fwd heX_bwd 2
    have hsubAX : Subsingleton (RelSingCohomology ↥AX (tripleSubSet AX CX) 2) :=
      ⟨fun a b => hbijX.1 (@Subsingleton.elim _ ih _ _)⟩
    have hsubCell := cell_relH2_subsingleton X p hp g
    have hex := (hexact (MappingCone g) AX CX hCA_X).2 2
    refine ⟨fun a b => sub_eq_zero.mp ?_⟩
    have hi0 : relCohomologyMap (subtypeIncl AX)
        (fun _ h => h : Set.MapsTo (subtypeIncl AX) (tripleSubSet AX CX) CX) 2 (a - b) = 0 :=
      @Subsingleton.elim _ hsubAX _ _
    rcases (SetLike.ext_iff.mp hex.1 (a - b)).mpr hi0 with ⟨w, hw⟩
    rw [← hw, @Subsingleton.elim _ hsubCell w 0, map_zero]

set_option maxHeartbeats 400000 in
/-- Main CW induction: `slantConeMap` is injective on `ConeCohom (pullbackProj b₀ f) _ 4`
for every finite reduced 2-connected CW complex `X` and continuous map `f : C(X.space, B)`. -/
theorem cw_slantConeMap_injective
    {B : Type} [TopologicalSpace B] (b₀ : B)
    (hF : ∀ b : B, IsNConnected 1 (PathFiber B b₀ b))
    (c₂ : LinearMap.ker (boundary (PathFiber B b₀ b₀) 1))
    (hF_eval : ∀ b₁ : B,
      ∃ (γ₀ : PathFiber B b₀ b₁) (v₂ : SingCohomology (PathFiber B b₀ b₁) 2),
        (∀ x : SingCohomology (PathFiber B b₀ b₁) 2, ∃ a : ZMod 2, x = a • v₂) ∧
        evalClass (PathFiber B b₀ b₀) 1 c₂ (cohomologyMap (fiberLoopSlice b₀ b₁ γ₀) 2 v₂) = 1)
    (X : PointedSpace) (hX : IsFinReducedCW 2 X) :
    ∀ (f : C(X.space, B)),
      Function.Injective
        (slantConeMap (pullbackProj b₀ f) (pullbackProj_mapsTo b₀ f X.base)
          (leftLoopAct b₀ f) (leftLoopAct_mapsTo b₀ f {X.base}) (leftLoopAct_proj b₀ f) c₂) := by
  rcases SqUniqueSuspInjSerreCWCellTriple.Basic.tripleLES with ⟨δ, hexact, _⟩
  induction hX with
  | @pt X hU =>
    intro f
    have hXuniv : ({X.base} : Set X.space) = Set.univ := by ext x; simp [Subsingleton.elim x X.base]
    have hEuniv : PullbackFiber b₀ f X.base = Set.univ := by
      ext p; simp [PullbackFiber, Subsingleton.elim p.1.1 X.base]
    have hsurj5 : Function.Surjective (relCohomologyMap (pullbackProj b₀ f) (pullbackProj_mapsTo b₀ f X.base) 5) :=
      fun y => ⟨0, by rw [map_zero, relSingCohomology_eq_zero_of_eq_univ hEuniv 5 y]⟩
    have hinj6 : Function.Injective (relCohomologyMap (pullbackProj b₀ f) (pullbackProj_mapsTo b₀ f X.base) 6) :=
      fun x y _ => by
        rw [relSingCohomology_eq_zero_of_eq_univ hXuniv 6 x,
            relSingCohomology_eq_zero_of_eq_univ hXuniv 6 y]
    haveI : Subsingleton (ConeCohom (pullbackProj b₀ f) (pullbackProj_mapsTo b₀ f X.base) 4) :=
      coneCohom_subsingleton_of_surj_inj _ _ 4 hsurj5 hinj6
    intro a b _; exact Subsingleton.elim a b
  | @attach X hX p hp g ih =>
    intro f'
    let X' : PointedSpace := attachCell X p g
    let f : C(X.space, B) := f'.comp (mappingConeInr g)
    let AX : Set (MappingCone g) := Set.range (mappingConeInr g)
    let CX : Set (MappingCone g) := {X'.base}
    have hCA_X : CX ⊆ AX := by rintro _ rfl; exact ⟨X.base, rfl⟩
    let E' : Type := PullbackPath b₀ f'
    let AE : Set E' := (pullbackProj b₀ f') ⁻¹' AX
    let CE : Set E' := PullbackFiber b₀ f' X'.base
    have hCA_E : CE ⊆ AE := fun _ hq => hCA_X hq
    let π : C(E', MappingCone g) := pullbackProj b₀ f'
    have hπA : Set.MapsTo π AE AX := Set.mapsTo_preimage π AX
    have hπC : Set.MapsTo π CE CX := pullbackProj_mapsTo b₀ f' X'.base
    let Ω := PathFiber B b₀ b₀
    let μA : C(↥AE × Ω, ↥AE) :=
      ⟨fun q => ⟨leftLoopAct b₀ f' (q.1.1, q.2), q.1.2⟩,
        ((leftLoopAct b₀ f').continuous.comp ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd)).subtype_mk _⟩
    have hμA : Set.MapsTo μA ({ a : ↥AE | a.1 ∈ CE } ×ˢ Set.univ) { a : ↥AE | a.1 ∈ CE } := fun _ h => h.1
    have hμAp : (⟨fun a => ⟨π a.1, hπA a.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(↥AE, ↥AX)).comp μA =
        (⟨fun a => ⟨π a.1, hπA a.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(↥AE, ↥AX)).comp ContinuousMap.fst := by
      apply ContinuousMap.ext; rintro ⟨a, ω⟩; rfl
    let eX : X.space ≃ₜ ↥AX := mappingConeInrHomeoRange g
    have heX_fwd : Set.MapsTo (eX : C(X.space, ↥AX)) {X.base} { a : ↥AX | a.1 ∈ CX } := by
      rintro _ rfl; rfl
    have heX_bwd : Set.MapsTo (eX.symm : C(↥AX, X.space)) { a : ↥AX | a.1 ∈ CX } {X.base} := by
      rintro ⟨_, x, rfl⟩ hx
      have hx' : x = X.base := mappingConeInr_injective g hx
      subst hx'
      exact Equiv.ofInjective_symm_apply (mappingConeInr_injective g) _
    let eE : PullbackPath b₀ f ≃ₜ ↥AE :=
      { toFun := fun q => ⟨⟨(mappingConeInr g q.1.1, q.1.2), q.2⟩, ⟨q.1.1, rfl⟩⟩
        invFun := fun a =>
          ⟨(eX.symm ⟨a.1.1.1, a.2⟩, a.1.1.2), by
            change f' (mappingConeInr g (eX.symm ⟨a.1.1.1, a.2⟩)) = pathEval B b₀ a.1.1.2
            have hval : mappingConeInr g (eX.symm ⟨a.1.1.1, a.2⟩) = a.1.1.1 :=
              congrArg Subtype.val (eX.apply_symm_apply ⟨a.1.1.1, a.2⟩)
            rw [hval]; exact a.1.2⟩
        left_inv := fun q => Subtype.ext (Prod.ext (eX.symm_apply_apply q.1.1) rfl)
        right_inv := fun a => Subtype.ext (Subtype.ext (Prod.ext
          (congrArg Subtype.val (eX.apply_symm_apply ⟨a.1.1.1, a.2⟩)) rfl))
        continuous_toFun :=
          (((mappingConeInr g).continuous.comp (continuous_fst.comp continuous_subtype_val)).prod_mk
            (continuous_snd.comp continuous_subtype_val)).subtype_mk _ |>.subtype_mk _
        continuous_invFun := by
          have hfst : Continuous (fun a : ↥AE => (⟨a.1.1.1, a.2⟩ : ↥AX)) :=
            (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
          exact ((eX.continuous_invFun.comp hfst).prod_mk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _ }
    have heE_fwd : Set.MapsTo (eE : C(PullbackPath b₀ f, ↥AE))
        (PullbackFiber b₀ f X.base) { a : ↥AE | a.1 ∈ CE } :=
      fun _ hq => congrArg (mappingConeInr g) hq
    have heE_bwd : Set.MapsTo (eE.symm : C(↥AE, PullbackPath b₀ f))
        { a : ↥AE | a.1 ∈ CE } (PullbackFiber b₀ f X.base) := by
      intro a ha
      have hval : mappingConeInr g (eX.symm ⟨a.1.1.1, a.2⟩) = a.1.1.1 :=
        congrArg Subtype.val (eX.apply_symm_apply ⟨a.1.1.1, a.2⟩)
      change eX.symm ⟨a.1.1.1, a.2⟩ = X.base
      apply mappingConeInr_injective g; rw [hval]; exact ha
    have hsq_e : (⟨fun a => ⟨π a.1, hπA a.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(↥AE, ↥AX)).comp
        (eE : C(PullbackPath b₀ f, ↥AE)) =
        (eX : C(X.space, ↥AX)).comp (pullbackProj b₀ f) := by
      apply ContinuousMap.ext; intro q; rfl
    have heq_e : (eE : C(PullbackPath b₀ f, ↥AE)).comp (leftLoopAct b₀ f) =
        μA.comp ((eE : C(PullbackPath b₀ f, ↥AE)).prodMap (ContinuousMap.id Ω)) := by
      apply ContinuousMap.ext; rintro ⟨q, ω⟩; rfl
    have heq_sub : (subtypeIncl AE).comp μA =
        (leftLoopAct b₀ f').comp ((subtypeIncl AE).prodMap (ContinuousMap.id Ω)) := by
      apply ContinuousMap.ext; rintro ⟨a, ω⟩; rfl
    have hsub_AE2 : Subsingleton (RelSingCohomology ↥AE (tripleSubSet AE CE) 2) := by
      have hbijE := bijective_relCohomologyMap_of_homeomorph
        HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle eE heE_fwd heE_bwd 2
      have hbijCW := (pullbackCWBijectiveInj_asym 2 1 (by omega) b₀ hF X hX f).1 2 (by omega)
      have hsubX2 := cw2_relH2_subsingleton X hX
      have hsubE2 : Subsingleton (RelSingCohomology (PullbackPath b₀ f) (PullbackFiber b₀ f X.base) 2) :=
        ⟨fun a b => by
          rcases hbijCW.2 a with ⟨a', rfl⟩; rcases hbijCW.2 b with ⟨b', rfl⟩
          exact congrArg _ (@Subsingleton.elim _ hsubX2 a' b')⟩
      exact ⟨fun a b => hbijE.1 (@Subsingleton.elim _ hsubE2 _ _)⟩
    have hj_inj3 : Function.Injective (relCohomologyMap (ContinuousMap.id E') hCA_E 3) := by
      have hexE := (hexact E' AE CE hCA_E).2 2
      intro a b hab
      apply sub_eq_zero.mp
      have h0 : relCohomologyMap (ContinuousMap.id E') hCA_E 3 (a - b) = 0 := by
        rw [map_sub, hab, sub_self]
      rcases (SetLike.ext_iff.mp hexE.2.2 (a - b)).mpr h0 with ⟨u, hu⟩
      rw [← hu, @Subsingleton.elim _ hsub_AE2 u 0, map_zero]
    -- Show `slantConeMap` on `(E', CE)` is injective via `ker = 0`
    intro z₁ z₂ h12
    apply sub_eq_zero.mp
    let z := z₁ - z₂
    let μ' := leftLoopAct b₀ f'
    have hμ'C : Set.MapsTo μ' (CE ×ˢ Set.univ) CE := leftLoopAct_mapsTo b₀ f' CX
    have hμ'A : Set.MapsTo μ' (AE ×ˢ Set.univ) AE := leftLoopAct_mapsTo b₀ f' AX
    have hμ'p : π.comp μ' = π.comp ContinuousMap.fst := leftLoopAct_proj b₀ f'
    have hz : slantConeMap π hπC μ' hμ'C hμ'p c₂ z = 0 := by
      change slantConeMap π hπC μ' hμ'C hμ'p c₂ (z₁ - z₂) = 0
      rw [map_sub, h12, sub_self]
    let zA :=
      coneMap
        (p₁ := ⟨fun a => ⟨π a.1, hπA a.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩)
        (p₂ := π) (EA₁ := { a : ↥AE | a.1 ∈ CE }) (A₁ := { a : ↥AX | a.1 ∈ CX })
        (fun _ ha => hπC ha) hπC (subtypeIncl AE) (subtypeIncl AX)
        (fun _ ha => ha) (fun _ ha => ha) rfl 4 z
    have hzA_slant : slantConeMap
        (⟨fun a => ⟨π a.1, hπA a.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(↥AE, ↥AX))
        (fun _ ha => hπC ha : Set.MapsTo _ { a : ↥AE | a.1 ∈ CE } { a : ↥AX | a.1 ∈ CX })
        μA hμA hμAp c₂ zA = 0 := by
      have hnat := slantConeMap_natural
        (EA₁ := { a : ↥AE | a.1 ∈ CE }) (A₁ := { a : ↥AX | a.1 ∈ CX })
        (fun _ ha => hπC ha) hπC μA hμA hμAp μ' hμ'C hμ'p
        (subtypeIncl AE) (subtypeIncl AX) (fun _ ha => ha) (fun _ ha => ha) rfl heq_sub c₂ z
      rw [← hnat, hz, map_zero]
    let φX := coneMap (pullbackProj_mapsTo b₀ f X.base)
      (EA₂ := { a : ↥AE | a.1 ∈ CE }) (A₂ := { a : ↥AX | a.1 ∈ CX }) (fun _ ha => hπC ha)
      (eE : C(PullbackPath b₀ f, ↥AE)) (eX : C(X.space, ↥AX)) heE_fwd heX_fwd hsq_e 4
    let zX := φX zA
    have hzX_slant : slantConeMap (pullbackProj b₀ f) (pullbackProj_mapsTo b₀ f X.base)
        (leftLoopAct b₀ f) (leftLoopAct_mapsTo b₀ f {X.base}) (leftLoopAct_proj b₀ f) c₂ zX = 0 := by
      have hnat := slantConeMap_natural (pullbackProj_mapsTo b₀ f X.base)
        (EA₂ := { a : ↥AE | a.1 ∈ CE }) (A₂ := { a : ↥AX | a.1 ∈ CX }) (fun _ ha => hπC ha)
        (leftLoopAct b₀ f) (leftLoopAct_mapsTo b₀ f {X.base}) (leftLoopAct_proj b₀ f)
        μA hμA hμAp (eE : C(PullbackPath b₀ f, ↥AE)) (eX : C(X.space, ↥AX))
        heE_fwd heX_fwd hsq_e heq_e c₂ zA
      rw [← hnat, hzA_slant, map_zero]
    have hzX : zX = 0 := ih f (by rw [hzX_slant, map_zero])
    have hzA : zA = 0 := coneMap_eq_zero_of_homeomorph
      (pullbackProj_mapsTo b₀ f X.base)
      (EA₂ := { a : ↥AE | a.1 ∈ CE }) (A₂ := { a : ↥AX | a.1 ∈ CX })
      (fun _ ha => hπC ha) eE eX heE_fwd heE_bwd heX_fwd heX_bwd hsq_e 4 zA hzX
    obtain ⟨w, hw⟩ := cone_triple_exact hCA_X hCA_E π hπA hπC 4 z hzA
    have hw_slant_j : relCohomologyMap (ContinuousMap.id E') hCA_E 3
        (slantConeMap π hπA μ' hμ'A hμ'p c₂ w) = 0 := by
      have hsq_id : π.comp (ContinuousMap.id E') = (ContinuousMap.id (MappingCone g)).comp π := by
        ext q; rfl
      have hμ_id : (ContinuousMap.id E').comp μ' =
          μ'.comp ((ContinuousMap.id E').prodMap (ContinuousMap.id Ω)) := by
        ext q; rfl
      have hnat := slantConeMap_natural hπC hπA μ' hμ'C hμ'p μ' hμ'A hμ'p
        (ContinuousMap.id E') (ContinuousMap.id (MappingCone g)) hCA_E hCA_X hsq_id hμ_id c₂ w
      rw [hnat, hw, hz]
    have hw_slant : slantConeMap π hπA μ' hμ'A hμ'p c₂ w = 0 :=
      hj_inj3 (by rw [hw_slant_j, map_zero])
    have hw0 : w = 0 := cell_slantConeMap_injective b₀ hF c₂ hF_eval X p hp g f'
      (by rw [hw_slant, map_zero])
    exact eq_zero_of_coneMap_eq hw hw0

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj
