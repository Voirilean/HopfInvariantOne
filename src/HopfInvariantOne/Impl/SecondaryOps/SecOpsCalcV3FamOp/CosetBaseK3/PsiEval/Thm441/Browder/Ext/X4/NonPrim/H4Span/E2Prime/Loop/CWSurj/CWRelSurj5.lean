import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5.AsymSerreSurj
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5.AsymSerreInj
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj.CWSlantInj

/-!
# Relative Cohomology Surjectivity in Degree 5 for CW Complexes with `H^3(W') = ⟨f'^* u₃⟩`

Proves:
- `pathFiber_H2_span_and_eval`: constructs `c₂ ∈ Z_2(PathFiber B b₀ b₀; ℤ₂)` and a
  1-dimensional generator `v₂` of `H^2(PathFiber B b₀ b₁)` evaluating to `1` under `c₂`
  for every `b₁ : B`.
- `cw_pullback_relSurj5`: for `IsFinReducedCW 2 W'`, `f' : C(W'.space, B)`, `f' W'.base = b₀`,
  `H^3(W')` spanned by `f'^* u₃`, and `(f'^* u₃) ∪ (f'^* u₃) ≠ 0`, the homotopy-fiber projection
  `homotopyFiberProj f' b₀` induces a surjection in relative cohomology degree 5.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj

open Classical
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.Cohomology.Excision
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.Duality
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5

/-- `relToAbsMap X {x₀} q` is bijective for `q ≥ 2`. -/
lemma relToAbsMap_bijective_singleton {X : Type} [TopologicalSpace X]
    (x₀ : X) (q : ℕ) (hq : 2 ≤ q) :
    Function.Bijective (relToAbsMap X {x₀} q) := by
  let ePt : ({x₀} : Set X) ≃ₜ PUnit :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨x₀, rfl⟩
      left_inv := fun ⟨_, hx⟩ => Subtype.ext hx.symm
      right_inv := fun _ => rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  have hsub : ∀ k, 1 ≤ k → Subsingleton (SingCohomology ({x₀} : Set X) k) := fun k hk => by
    have hbi := bijective_cohomologyMap_of_homeomorph
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle ePt k
    have hpt := punit_H_subsingleton k hk
    exact ⟨fun a b => by
      rcases hbi.2 a with ⟨a', rfl⟩; rcases hbi.2 b with ⟨b', rfl⟩
      exact congrArg _ (@Subsingleton.elim _ hpt a' b')⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hsub_k := hsub k (by omega)
  have hsub_k1 := hsub (k + 1) (by omega)
  constructor
  · intro a b hab
    apply sub_eq_zero.mp
    have hker : a - b ∈ LinearMap.ker (relToAbsMap X {x₀} (k + 1)) := by
      rw [LinearMap.mem_ker, map_sub, hab, sub_self]
    rw [← range_connectingMap_eq_ker_relToAbsMap] at hker
    rcases hker with ⟨w, hw⟩
    rw [← hw, @Subsingleton.elim _ hsub_k w 0, map_zero]
  · intro y
    have hker : y ∈ LinearMap.ker (cohomologyMap (subtypeIncl ({x₀} : Set X)) (k + 1)) := by
      rw [LinearMap.mem_ker]; exact @Subsingleton.elim _ hsub_k1 _ _
    rw [← range_relToAbsMap_eq_ker_pullback] at hker
    exact hker

/-- For `2`-connected `B` with `H^3(B) = ⟨u₃⟩` and `u₃ ≠ 0`, there is a 2-cycle `c₂` on
`PathFiber B b₀ b₀` and for every `b₁ : B` a path `γ₀` and generator `v₂` of
`H^2(PathFiber B b₀ b₁)` with `⟨c₂, (fiberLoopSlice b₀ b₁ γ₀)^* v₂⟩ = 1`. -/
lemma pathFiber_H2_span_and_eval
    {B : Type} [TopologicalSpace B] (b₀ : B) (u₃ : SingCohomology B 3)
    (hB : IsNConnected 2 B)
    (hspan3 : ∀ x : SingCohomology B 3, ∃ a : ZMod 2, x = a • u₃)
    (hu3_ne : u₃ ≠ 0) :
    ∃ c₂ : LinearMap.ker (boundary (PathFiber B b₀ b₀) 1),
      ∀ b₁ : B,
        ∃ (γ₀ : PathFiber B b₀ b₁) (v₂ : SingCohomology (PathFiber B b₀ b₁) 2),
          (∀ x : SingCohomology (PathFiber B b₀ b₁) 2, ∃ a : ZMod 2, x = a • v₂) ∧
          evalClass (PathFiber B b₀ b₀) 1 c₂ (cohomologyMap (fiberLoopSlice b₀ b₁ γ₀) 2 v₂) = 1 := by
  let p_id := homotopyFiberProj (ContinuousMap.id B) b₀
  let F₀ : Set (HomotopyFiber (ContinuousMap.id B) b₀) := p_id ⁻¹' {b₀}
  have hrel3 := relToAbsMap_bijective_singleton b₀ 3 (by omega)
  have hp_surj3 : Function.Surjective (relCohomologyMap p_id (Set.mapsTo_preimage p_id {b₀}) 3) :=
    homotopyFiberProj_relCohomologyMap_surjective_asym 2 1 (by omega) hB hB (ContinuousMap.id B) b₀
      (r := 2) (by omega)
  have hp_inj3 : Function.Injective (relCohomologyMap p_id (Set.mapsTo_preimage p_id {b₀}) 3) :=
    homotopyFiberProj_relCohomologyMap_injective_asym 2 1 (by omega) hB hB (ContinuousMap.id B) b₀
      (r := 2) (by omega)
  have hconn2 : Function.Bijective (connectingMap (HomotopyFiber (ContinuousMap.id B) b₀) F₀ 2) :=
    connectingMap_pathSpace_bijective B b₀ 2 (by omega)
  let eΩ : PathFiber B b₀ b₀ ≃ₜ ↥F₀ :=
    { toFun := fun ω => ⟨⟨(b₀, ω.1.1), ⟨ω.1.2, ω.2⟩⟩, rfl⟩
      invFun := fun q => ⟨⟨q.1.1.2, q.1.2.1⟩, q.1.2.2.trans q.2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun q => Subtype.ext (Subtype.ext (Prod.ext q.2.symm rfl))
      continuous_toFun := by
        apply continuous_induced_rng.mpr; apply continuous_induced_rng.mpr
        exact continuous_const.prod_mk (continuous_subtype_val.comp continuous_subtype_val)
      continuous_invFun := by
        apply continuous_induced_rng.mpr; apply continuous_induced_rng.mpr
        exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val) }
  have heΩ2 : Function.Bijective (cohomologyMap (eΩ : C(PathFiber B b₀ b₀, ↥F₀)) 2) :=
    bijective_cohomologyMap_of_homeomorph
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle eΩ 2
  -- Transfer generator `u₃ ≠ 0` to `w₂ ≠ 0` spanning `H^2(PathFiber B b₀ b₀)`
  obtain ⟨u₃_rel, hu₃_rel⟩ := hrel3.2 u₃
  have hu₃_rel_ne : u₃_rel ≠ 0 := fun h => hu3_ne (by rw [← hu₃_rel, h, map_zero])
  obtain ⟨w_F, hw_F⟩ := hconn2.2 (relCohomologyMap p_id (Set.mapsTo_preimage p_id {b₀}) 3 u₃_rel)
  let w₂ : SingCohomology (PathFiber B b₀ b₀) 2 := cohomologyMap (eΩ : C(PathFiber B b₀ b₀, ↥F₀)) 2 w_F
  have hw₂_ne : w₂ ≠ 0 := by
    intro h0
    have hwF0 : w_F = 0 := heΩ2.1 (by rw [map_zero]; exact h0)
    have hpu0 : relCohomologyMap p_id (Set.mapsTo_preimage p_id {b₀}) 3 u₃_rel = 0 := by
      rw [← hw_F, hwF0, map_zero]
    exact hu₃_rel_ne (hp_inj3 (by rw [hpu0, map_zero]))
  have hw₂_span : ∀ x : SingCohomology (PathFiber B b₀ b₀) 2, ∃ a : ZMod 2, x = a • w₂ := by
    intro x
    obtain ⟨xF, rfl⟩ := heΩ2.2 x
    obtain ⟨y_rel, hy_rel⟩ := hp_surj3 (connectingMap (HomotopyFiber (ContinuousMap.id B) b₀) F₀ 2 xF)
    obtain ⟨a, ha⟩ := hspan3 (relToAbsMap B {b₀} 3 y_rel)
    have hy_eq : y_rel = a • u₃_rel := hrel3.1 (by rw [map_smul, hu₃_rel, ha])
    have hxF_eq : xF = a • w_F := hconn2.1 (by rw [map_smul, hw_F, ← map_smul, ← hy_eq, hy_rel])
    exact ⟨a, by rw [hxF_eq, map_smul]⟩
  obtain ⟨c₂, hc₂⟩ := exists_cycle_of_ne_zero (PathFiber B b₀ b₀) 1 w₂ hw₂_ne
  refine ⟨c₂, fun b₁ => ?_⟩
  haveI : PathConnectedSpace B := hB.1
  let p := (PathConnectedSpace.joined b₀ b₁).somePath
  let γ₀ : PathFiber B b₀ b₁ := ⟨⟨p.toContinuousMap, p.source⟩, p.target⟩
  have hbi := fiberLoopSlice_bijective b₀ b₁ γ₀ 2
  obtain ⟨v₂, hv₂⟩ := hbi.2 w₂
  refine ⟨γ₀, v₂, fun x => ?_, by rw [hv₂, hc₂]⟩
  obtain ⟨a, ha⟩ := hw₂_span (cohomologyMap (fiberLoopSlice b₀ b₁ γ₀) 2 x)
  exact ⟨a, hbi.1 (by rw [map_smul, hv₂, ha])⟩

/-- Relative cup product with a class killed by `π^*` yields a relative class in degree 6
mapping to `relToAbsMap x ∪ y` and killed by `relCohomologyMap π`. -/
private lemma relCup_pullback_eq_zero {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    (π : C(E, X)) (A : Set X) (hπ : Set.MapsTo π (π ⁻¹' A) A)
    (x : RelSingCohomology X A 3) (y : SingCohomology X 3)
    (hy : cohomologyMap π 3 y = 0) :
    ∃ v₆ : RelSingCohomology X A 6,
      relToAbsMap X A 6 v₆ = cupProduct 3 3 (relToAbsMap X A 3 x) y ∧
      relCohomologyMap π hπ 6 v₆ = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hφ_van : ∀ (q : ℕ) (α : SingCochain X q) (σ : SingSimplex X (3 + q)),
      Set.range σ ⊆ A → cupCochain 3 q φ.1.1 α σ = 0 := by
    intro q α σ hσ
    change φ.1.1 (σ.comp (frontFaceMap 3 q)) * α (σ.comp (backFaceMap 3 q)) = 0
    have hfront : Set.range (σ.comp (frontFaceMap 3 q)) ⊆ A := fun _ ⟨t, ht⟩ => by
      rw [← ht]; exact hσ ⟨frontFaceMap 3 q t, rfl⟩
    rw [φ.1.2 _ hfront, zero_mul]
  let φψ : RelSingCochain X A 6 := ⟨cupCochain 3 3 φ.1.1 ψ.1, hφ_van 3 ψ.1⟩
  have hφψ_cyc : relCoboundary X A 6 φψ = 0 := by
    apply Subtype.ext
    change coboundary X 6 (cupCochain 3 3 φ.1.1 ψ.1) = 0
    have hcob := coboundary_cupCochain 3 3 φ.1.1 ψ.1
    have hφ0 : coboundary X 3 φ.1.1 = 0 := congrArg Subtype.val φ.2
    have hψ0 : coboundary X 3 ψ.1 = 0 := ψ.2
    rw [hφ0, hψ0, LinearMap.map_zero, LinearMap.zero_apply, LinearEquiv.map_zero,
      LinearMap.map_zero, add_zero] at hcob
    exact hcob
  refine ⟨Submodule.Quotient.mk ⟨φψ, hφψ_cyc⟩, rfl, ?_⟩
  have hy' := (Submodule.Quotient.mk_eq_zero _).mp hy
  rcases hy' with ⟨β, hβ⟩
  have hψ_pull : cochainPullback π 3 ψ.1 = coboundary E 2 β :=
    (congrArg Subtype.val hβ).symm
  let η : RelSingCochain E (π ⁻¹' A) 5 :=
    ⟨cupCochain 3 2 (cochainPullback π 3 φ.1.1) β, fun σ hσ => by
      change φ.1.1 (π.comp (σ.comp (frontFaceMap 3 2))) * β (σ.comp (backFaceMap 3 2)) = 0
      have hfront : Set.range (π.comp (σ.comp (frontFaceMap 3 2))) ⊆ A := fun _ ⟨t, ht⟩ => by
        rw [← ht]; exact hπ (hσ ⟨frontFaceMap 3 2 t, rfl⟩)
      rw [φ.1.2 _ hfront, zero_mul]⟩
  change Submodule.Quotient.mk _ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨η, Subtype.ext (Subtype.ext ?_)⟩
  change coboundary E 5 (cupCochain 3 2 (cochainPullback π 3 φ.1.1) β) =
    cochainPullback π 6 (cupCochain 3 3 φ.1.1 ψ.1)
  have hcob := coboundary_cupCochain 3 2 (cochainPullback π 3 φ.1.1) β
  have hφp0 : coboundary E 3 (cochainPullback π 3 φ.1.1) = 0 := by
    funext σ; exact congrFun (congrArg Subtype.val φ.2) (π.comp σ)
  rw [hφp0, LinearMap.map_zero, LinearMap.zero_apply, LinearEquiv.map_zero, zero_add] at hcob
  rw [hcob, ← hψ_pull]
  funext σ; rfl

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

set_option maxHeartbeats 400000 in
/-- Relative cohomology surjectivity in degree 5 for any finite reduced 2-connected CW complex `W'`
with `H^3(W') = ⟨f'^* u₃⟩` and `(f'^* u₃) ∪ (f'^* u₃) ≠ 0`. -/
theorem cw_pullback_relSurj5
    {B : Type} [TopologicalSpace B] (b₀ : B) (u₃ : SingCohomology B 3)
    (hB : IsNConnected 2 B)
    (hspan3 : ∀ x : SingCohomology B 3, ∃ a : ZMod 2, x = a • u₃)
    (hcup : cupProduct 3 3 u₃ u₃ ≠ 0)
    (W' : PointedSpace) (hW' : IsFinReducedCW 2 W')
    (f' : C(W'.space, B)) (hf' : f' W'.base = b₀)
    (hW'span3 : ∀ y : SingCohomology W'.space 3, ∃ a : ZMod 2, y = a • cohomologyMap f' 3 u₃)
    (hW'cup : cupProduct 3 3 (cohomologyMap f' 3 u₃) (cohomologyMap f' 3 u₃) ≠ 0) :
    Function.Surjective
      (relCohomologyMap (homotopyFiberProj f' b₀)
        (Set.mapsTo_preimage (homotopyFiberProj f' b₀) {W'.base}) 5) := by
  have hu3_ne : u₃ ≠ 0 := by intro h; subst h; exact hcup (by simp)
  have hF : ∀ b : B, IsNConnected 1 (PathFiber B b₀ b) :=
    fun b => SqUniqueSuspInjSerreFiber.Basic.pathFiberConnected 2 (by omega) hB b₀ b
  obtain ⟨c₂, hF_eval⟩ := pathFiber_H2_span_and_eval b₀ u₃ hB hspan3 hu3_ne
  let π := pullbackProj b₀ f'
  have hπ : Set.MapsTo π (PullbackFiber b₀ f' W'.base) {W'.base} := pullbackProj_mapsTo b₀ f' W'.base
  -- First prove surjectivity for `pullbackProj b₀ f'`
  have hsurj_pb : Function.Surjective (relCohomologyMap π hπ 5) := by
    have hrel3 := relToAbsMap_bijective_singleton W'.base 3 (by omega)
    obtain ⟨x₃, hx₃⟩ := hrel3.2 (cohomologyMap f' 3 u₃)
    have hpull_u3 : cohomologyMap π 3 (cohomologyMap f' 3 u₃) = 0 := by
      let qE : C(PullbackPath b₀ f', HomotopyFiber (ContinuousMap.id B) b₀) :=
        ⟨fun e => ⟨(f' e.1.1, e.1.2.1), ⟨e.1.2.2, e.2.symm⟩⟩, by
          apply continuous_induced_rng.mpr
          exact (f'.continuous.comp (continuous_fst.comp continuous_subtype_val)).prod_mk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))⟩
      have hfac : f'.comp π = (homotopyFiberProj (ContinuousMap.id B) b₀).comp qE := by
        apply ContinuousMap.ext; intro e; rfl
      have h1 : cohomologyMap π 3 (cohomologyMap f' 3 u₃) =
          cohomologyMap qE 3 (cohomologyMap (homotopyFiberProj (ContinuousMap.id B) b₀) 3 u₃) := by
        change ((cohomologyMap π 3).comp (cohomologyMap f' 3)) u₃ =
          ((cohomologyMap qE 3).comp (cohomologyMap (homotopyFiberProj (ContinuousMap.id B) b₀) 3)) u₃
        rw [← HopfInvariantOne.Impl.Cohomology.TwoCell.cohomologyMap_comp,
            ← HopfInvariantOne.Impl.Cohomology.TwoCell.cohomologyMap_comp, hfac]
      have hsub := pathSpace_contractible B b₀ 2
      have h0 : cohomologyMap (homotopyFiberProj (ContinuousMap.id B) b₀) 3 u₃ = 0 :=
        @Subsingleton.elim _ hsub _ 0
      rw [h1, h0, map_zero]
    obtain ⟨v₆, hv₆_abs, hv₆_pull⟩ := relCup_pullback_eq_zero π {W'.base} hπ x₃
      (cohomologyMap f' 3 u₃) hpull_u3
    have hv₆_ne : v₆ ≠ 0 := by
      intro h
      have h1 : cupProduct 3 3 (cohomologyMap f' 3 u₃) (cohomologyMap f' 3 u₃) =
          relToAbsMap W'.space {W'.base} 6 v₆ := by
        rw [hv₆_abs, hx₃]
      rw [h1, h, map_zero] at hW'cup
      exact hW'cup rfl
    -- Lift `v₆` to `z₀ ∈ ConeCohom π hπ 4` with `conePi π hπ 4 z₀ = v₆`
    obtain ⟨φ₆, rfl⟩ := Submodule.Quotient.mk_surjective _ v₆
    have hv₆_pull' := (Submodule.Quotient.mk_eq_zero _).mp hv₆_pull
    rcases hv₆_pull' with ⟨θ₅, hθ₅⟩
    have hcyc0 : coneCoboundary π hπ 5 (φ₆.1, θ₅) = 0 := by
      apply Prod.ext
      · exact φ₆.2
      · change relCochainPullback π hπ 6 φ₆.1 +
            relCoboundary (PullbackPath b₀ f') (PullbackFiber b₀ f' W'.base) 5 θ₅ = 0
        have h : relCoboundary (PullbackPath b₀ f') (PullbackFiber b₀ f' W'.base) 5 θ₅ =
            relCochainPullback π hπ 6 φ₆.1 := congrArg Subtype.val hθ₅
        rw [h]; apply Subtype.ext; funext σ; exact CharTwo.add_self_eq_zero _
    let z₀ : ConeCohom π hπ 4 := Submodule.Quotient.mk ⟨(φ₆.1, θ₅), hcyc0⟩
    have hz₀_pi : conePi π hπ 4 z₀ = Submodule.Quotient.mk φ₆ := rfl
    have hz₀_ne : z₀ ≠ 0 := fun h => hv₆_ne (by rw [← hz₀_pi, h, map_zero])
    -- `slantConeMap` injects `ConeCohom π hπ 4` into `H^3(E, F)` which is at most 1-dimensional
    let S := slantConeMap π hπ (leftLoopAct b₀ f') (leftLoopAct_mapsTo b₀ f' {W'.base})
      (leftLoopAct_proj b₀ f') c₂
    have hS_inj : Function.Injective S :=
      cw_slantConeMap_injective b₀ hF c₂ hF_eval W' hW' f'
    have hbij3 := (pullbackCWBijectiveInj_asym 2 1 (by omega) b₀ hF W' hW' f').1 3 (by omega)
    let s₃ : RelSingCohomology (PullbackPath b₀ f') (PullbackFiber b₀ f' W'.base) 3 :=
      relCohomologyMap π hπ 3 x₃
    have hspan_E3 : ∀ u : RelSingCohomology (PullbackPath b₀ f') (PullbackFiber b₀ f' W'.base) 3,
        ∃ a : ZMod 2, u = a • s₃ := by
      intro u
      obtain ⟨y, rfl⟩ := hbij3.2 u
      obtain ⟨a, ha⟩ := hW'span3 (relToAbsMap W'.space {W'.base} 3 y)
      have hy : y = a • x₃ := hrel3.1 (by rw [map_smul, hx₃, ha])
      exact ⟨a, by rw [hy, map_smul]⟩
    have hSz₀_ne : S z₀ ≠ 0 := fun h => hz₀_ne (hS_inj (by rw [h, map_zero]))
    obtain ⟨b, hb⟩ := hspan_E3 (S z₀)
    have hb1 : b = 1 := by
      rcases zmod2_eq_zero_or_one b with rfl | rfl
      · exfalso; apply hSz₀_ne; rw [hb, zero_smul]
      · rfl
    have hSz₀_eq : S z₀ = s₃ := by rw [hb, hb1, one_smul]
    -- Every `α ∈ H^5(E, F)` has `coneIota α = 0`, hence lies in `range (relCohomologyMap π hπ 5)`
    intro α
    obtain ⟨a, ha⟩ := hspan_E3 (S (coneIota π hπ 4 α))
    have hiota_eq : coneIota π hπ 4 α = a • z₀ :=
      hS_inj (by rw [map_smul, hSz₀_eq, ha])
    have ha0 : a = 0 := by
      have h0 : conePi π hπ 4 (coneIota π hπ 4 α) = 0 := by
        obtain ⟨α_rep, rfl⟩ := Submodule.Quotient.mk_surjective _ α
        rfl
      have hpi_smul : ∀ (z : ConeCohom π hπ 4), conePi π hπ 4 (a • z) = a • conePi π hπ 4 z :=
        fun z => map_smul (conePi π hπ 4) a z
      rw [hiota_eq, hpi_smul, hz₀_pi] at h0
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · rfl
      · rw [one_smul] at h0; exact absurd h0 hv₆_ne
    have hiota0 : coneIota π hπ 4 α = 0 := by
      rw [hiota_eq, ha0]
      exact zero_smul (ZMod 2) z₀
    exact cone_exact_iota π hπ 4 α hiota0
  -- Transfer from `PullbackPath b₀ f'` to `HomotopyFiber f' b₀`
  let ePF : PullbackPath b₀ f' ≃ₜ HomotopyFiber f' b₀ :=
    { toFun := fun e => ⟨(e.1.1, e.1.2.1), ⟨e.1.2.2, e.2.symm⟩⟩
      invFun := fun q => ⟨(q.1.1, ⟨q.1.2, q.2.1⟩), q.2.2.symm⟩
      left_inv := fun _ => Subtype.ext (Prod.ext rfl (Subtype.ext rfl))
      right_inv := fun _ => Subtype.ext (Prod.ext rfl rfl)
      continuous_toFun := by
        apply continuous_induced_rng.mpr
        exact (continuous_fst.comp continuous_subtype_val).prod_mk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
      continuous_invFun := by
        apply continuous_induced_rng.mpr
        exact (continuous_fst.comp continuous_subtype_val).prod_mk
          (continuous_induced_rng.mpr (continuous_snd.comp continuous_subtype_val)) }
  have hePF_fwd : Set.MapsTo (ePF : C(PullbackPath b₀ f', HomotopyFiber f' b₀))
      (PullbackFiber b₀ f' W'.base) ((homotopyFiberProj f' b₀) ⁻¹' {W'.base}) := fun _ h => h
  have hePF_bwd : Set.MapsTo (ePF.symm : C(HomotopyFiber f' b₀, PullbackPath b₀ f'))
      ((homotopyFiberProj f' b₀) ⁻¹' {W'.base}) (PullbackFiber b₀ f' W'.base) := fun _ h => h
  have hbijPF := bijective_relCohomologyMap_of_homeomorph
    HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle ePF hePF_fwd hePF_bwd 5
  intro y
  obtain ⟨x, hx⟩ := hsurj_pb (relCohomologyMap (ePF : C(PullbackPath b₀ f', HomotopyFiber f' b₀)) hePF_fwd 5 y)
  refine ⟨x, hbijPF.1 ?_⟩
  have h1 : relCohomologyMap (ePF : C(PullbackPath b₀ f', HomotopyFiber f' b₀)) hePF_fwd 5
      (relCohomologyMap (homotopyFiberProj f' b₀)
        (Set.mapsTo_preimage (homotopyFiberProj f' b₀) {W'.base}) 5 x) =
      relCohomologyMap π hπ 5 x := by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl
  change relCohomologyMap (ePF : C(PullbackPath b₀ f', HomotopyFiber f' b₀)) hePF_fwd 5 _ =
    relCohomologyMap (ePF : C(PullbackPath b₀ f', HomotopyFiber f' b₀)) hePF_fwd 5 _
  rw [h1, hx]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj
