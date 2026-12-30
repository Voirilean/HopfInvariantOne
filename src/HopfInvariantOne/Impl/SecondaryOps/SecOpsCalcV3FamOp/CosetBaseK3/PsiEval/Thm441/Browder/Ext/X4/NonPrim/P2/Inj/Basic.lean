import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimP2Split
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.Excision.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.FiveLemma
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Inj.Thicken
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Inj.JoinMV

/-!
# Open Triad and Injectivity of `H⁶(P₂(ΩY), U₁ ∪ U₂) → H⁶(P₂(ΩY))`

Proves `LoopP2TriadInjective` (`M10M_BROWDER_X4_NONPRIM_P2_INJ`):
1. `loopP2OpenLower Y y₀` and `loopP2OpenUpper Y y₀` are open with trivial `H³`.
2. Excising `{ r > 3/4 } ∪ Σ(ΩY)` inside `U₁ ∪ U₂ = loopP2OpenThicken Y y₀ Set.univ`
   reduces the connecting map `δ : H⁵(U₁ ∪ U₂) → H⁶(P₂(ΩY), U₁ ∪ U₂)` to
   `cohomologyMap (loopHopfSwap Y y₀) 5`, which vanishes when `H⁴(ΩY)` is primitive.
   By the pair long exact sequence, `relToAbsMap (LoopP2 Y y₀) (U₁ ∪ U₂) 6` is injective.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Inj.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimP2Split
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Inj

noncomputable section

/-- Global continuous radial coordinate `p2Radius : LoopP2 Y y₀ → ℝ` (`inl (j, r) ↦ r`, `inr z ↦ 1`). -/
def p2Radius (Y : Type) [TopologicalSpace Y] (y₀ : Y) : C(LoopP2 Y y₀, ℝ) where
  toFun := Quot.lift
    (Sum.elim (fun p => (p.2 : ℝ)) (fun _ => (1 : ℝ)))
    (by
      intro a b h
      cases h with
      | apex _ _ => rfl
      | attach _ => rfl)
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    rw [continuous_sum_dom]
    exact ⟨continuous_subtype_val.comp continuous_snd, continuous_const⟩

private def p2Outer (Y : Type) [TopologicalSpace Y] (y₀ : Y) : Set (LoopP2 Y y₀) :=
  { x | (3 / 4 : ℝ) < p2Radius Y y₀ x }

private def p2MidOpen (Y : Type) [TopologicalSpace Y] (y₀ : Y) : Set (LoopP2 Y y₀) :=
  { x | (1 / 2 : ℝ) < p2Radius Y y₀ x ∧ p2Radius Y y₀ x < 1 }

private lemma p2Outer_closure_subset_interior (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    closure (p2Outer Y y₀) ⊆ interior (loopP2OpenThicken Y y₀ Set.univ) := by
  rw [(isOpen_loopP2OpenThicken Y y₀ isOpen_univ).interior_eq]
  have hcl : IsClosed { x : LoopP2 Y y₀ | (3 / 4 : ℝ) ≤ p2Radius Y y₀ x } :=
    isClosed_le continuous_const (p2Radius Y y₀).continuous
  have hsub : closure (p2Outer Y y₀) ⊆ { x : LoopP2 Y y₀ | (3 / 4 : ℝ) ≤ p2Radius Y y₀ x } :=
    closure_minimal (fun _ hx => le_of_lt (show (3 / 4 : ℝ) < p2Radius Y y₀ _ from hx)) hcl
  refine hsub.trans ?_
  intro x hx
  refine Quot.inductionOn x (fun u hu => ?_) hx
  cases u with
  | inl p =>
      rcases p with ⟨j, r⟩
      have hr : (3 / 4 : ℝ) ≤ (r : ℝ) := hu
      exact Or.inl ⟨j, r, rfl, by linarith, Set.mem_univ _⟩
  | inr z =>
      exact Or.inr ⟨z, rfl, Set.mem_univ _⟩

private lemma exists_mid_rep (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    (x : ↥(p2MidOpen Y y₀)) :
    ∃ p : Join (LoopSpace Y y₀) (LoopSpace Y y₀) × unitInterval,
      x.1 = loopP2Inl Y y₀ p := by
  rcases x with ⟨x, hx⟩
  refine Quot.inductionOn x (fun u hu => ?_) hx
  cases u with
  | inl p => exact ⟨p, rfl⟩
  | inr z =>
      have hlt : (1 : ℝ) < 1 := hu.2
      exact absurd hlt (lt_irrefl 1)

private def p2MidJoinFun (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    (x : ↥(p2MidOpen Y y₀)) : Join (LoopSpace Y y₀) (LoopSpace Y y₀) :=
  (Classical.choose (exists_mid_rep Y y₀ x)).1

private lemma p2MidJoinFun_inl (Y : Type) [TopologicalSpace Y] (y₀ : Y)
    (j : Join (LoopSpace Y y₀) (LoopSpace Y y₀)) (r : unitInterval)
    (hmem : loopP2Inl Y y₀ (j, r) ∈ p2MidOpen Y y₀) :
    p2MidJoinFun Y y₀ ⟨loopP2Inl Y y₀ (j, r), hmem⟩ = j := by
  have hrep := Classical.choose_spec (exists_mid_rep Y y₀ ⟨loopP2Inl Y y₀ (j, r), hmem⟩)
  rcases (quot_mk_eq_iff_loopP2EquivRel Y y₀ (Sum.inl (j, r)) (Sum.inl _)).mp hrep with
    h | ⟨h0, _⟩ | ⟨h1, _, _⟩
  · exact (congrArg Prod.fst h).symm
  · dsimp only at h0
    have hgt : (1 / 2 : ℝ) < (r : ℝ) := hmem.1
    rw [h0] at hgt; norm_num at hgt
  · dsimp only at h1
    have hlt : (r : ℝ) < 1 := hmem.2
    rw [h1] at hlt; norm_num at hlt

private def p2MidJoin (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    C(↥(p2MidOpen Y y₀), Join (LoopSpace Y y₀) (LoopSpace Y y₀)) where
  toFun := p2MidJoinFun Y y₀
  continuous_toFun := by
    rw [continuous_def]
    intro W hW
    let S : Set (LoopP2 Y y₀) := { x | ∃ j r, x = loopP2Inl Y y₀ (j, r) ∧
      (1 / 2 : ℝ) < (r : ℝ) ∧ (r : ℝ) < 1 ∧ j ∈ W }
    have hSopen : IsOpen S := by
      change IsOpen (Quot.mk (LoopP2Rel Y y₀) ⁻¹' S)
      rw [isOpen_sum_iff]
      constructor
      · have hpre : Sum.inl ⁻¹' (Quot.mk (LoopP2Rel Y y₀) ⁻¹' S) =
            { p : Join (LoopSpace Y y₀) (LoopSpace Y y₀) × unitInterval |
              (1 / 2 : ℝ) < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1 ∧ p.1 ∈ W } := by
          ext ⟨j, r⟩
          simp only [Set.mem_preimage, Set.mem_setOf_eq, S]
          constructor
          · rintro ⟨j', r', heq, h1, h2, hj'⟩
            rcases (quot_mk_eq_iff_loopP2EquivRel Y y₀ (Sum.inl (j, r)) (Sum.inl (j', r'))).mp heq with
              h | ⟨_, h0⟩ | ⟨_, h1', _⟩
            · cases h; exact ⟨h1, h2, hj'⟩
            · dsimp only at h0; rw [h0] at h1; norm_num at h1
            · dsimp only at h1'; rw [h1'] at h2; norm_num at h2
          · rintro ⟨h1, h2, hj⟩
            exact ⟨j, r, rfl, h1, h2, hj⟩
        rw [hpre]
        have hr : Continuous (fun p : Join (LoopSpace Y y₀) (LoopSpace Y y₀) × unitInterval =>
            (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
        exact (isOpen_lt continuous_const hr).inter
          ((isOpen_lt hr continuous_const).inter (hW.preimage continuous_fst))
      · have hpre : Sum.inr ⁻¹' (Quot.mk (LoopP2Rel Y y₀) ⁻¹' S) = ∅ := by
          ext z
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, S, Set.mem_setOf_eq]
          rintro ⟨j, r, heq, _, h2, _⟩
          rcases (quot_mk_eq_iff_loopP2EquivRel Y y₀ (Sum.inr z) (Sum.inl (j, r))).mp heq with
            ⟨h1, _⟩
          dsimp only at h1; rw [h1] at h2; norm_num at h2
        rw [hpre]; exact isOpen_empty
    have hpre : p2MidJoinFun Y y₀ ⁻¹' W = Subtype.val ⁻¹' S := by
      ext ⟨x, hx⟩
      rcases exists_mid_rep Y y₀ ⟨x, hx⟩ with ⟨⟨j, r⟩, rfl⟩
      simp only [Set.mem_preimage, p2MidJoinFun_inl Y y₀ j r hx, Set.mem_setOf_eq, S]
      constructor
      · intro hj; exact ⟨j, r, rfl, hx.1, hx.2, hj⟩
      · rintro ⟨j', r', heq, h1, h2, hj'⟩
        rcases (quot_mk_eq_iff_loopP2EquivRel Y y₀ (Sum.inl (j, r)) (Sum.inl (j', r'))).mp heq with
          h | ⟨_, h0⟩ | ⟨_, h1', _⟩
        · cases h; exact hj'
        · dsimp only at h0; rw [h0] at h1; norm_num at h1
        · dsimp only at h1'; rw [h1'] at h2; norm_num at h2
    rw [hpre]
    exact hSopen.preimage continuous_subtype_val

/-- Main theorem for card `M10M_BROWDER_X4_NONPRIM_P2_INJ`. -/
theorem loopP2TriadInjective : LoopP2TriadInjective := by
  intro Y _ y₀
  refine ⟨isOpen_loopP2OpenLower Y y₀, isOpen_loopP2OpenUpper Y y₀,
    subsingleton_coho_loopP2OpenLower Y y₀ 2, subsingleton_coho_loopP2OpenUpper Y y₀ 2, ?_⟩
  intro hprim
  rw [loopP2OpenLower_union_upper Y y₀]
  let A : Set (LoopP2 Y y₀) := loopP2OpenThicken Y y₀ Set.univ
  let E : Set (LoopP2 Y y₀) := p2Outer Y y₀
  let A_E : Set ↥(Eᶜ) := { x | (x : LoopP2 Y y₀) ∈ A }
  let j_exc : C(↥(Eᶜ), LoopP2 Y y₀) := subtypeIncl Eᶜ
  have hj_exc : Set.MapsTo j_exc A_E A := fun _ hx => hx
  -- Inclusion `f_join : Join (ΩY) (ΩY) → ↥A_E`, `j ↦ loopP2Inl (j, 3/4)`.
  let r34 : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let f_join : C(Join (LoopSpace Y y₀) (LoopSpace Y y₀), ↥A_E) :=
    { toFun := fun j => ⟨⟨loopP2Inl Y y₀ (j, r34),
          by change ¬ ((3 / 4 : ℝ) < 3 / 4); norm_num⟩,
        Or.inl ⟨j, r34, rfl, by norm_num, Set.mem_univ _⟩⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact (loopP2Inl Y y₀).continuous.comp (continuous_id.prod_mk continuous_const) }
  -- Projection `g_join : ↥A_E → Join (ΩY) (ΩY)` via `p2MidJoin`.
  have hAE_mid : ∀ x : ↥A_E, x.1.1 ∈ p2MidOpen Y y₀ := by
    rintro ⟨⟨x, hxE⟩, hxA⟩
    have hle : p2Radius Y y₀ x ≤ 3 / 4 := not_lt.mp hxE
    refine ⟨?_, by linarith⟩
    rcases hxA with ⟨j, r, hx_eq, hr, _⟩ | ⟨z, hx_eq, _⟩
    · dsimp only at hx_eq
      change (1 / 2 : ℝ) < p2Radius Y y₀ x
      rw [hx_eq]; exact hr
    · dsimp only at hx_eq
      rw [hx_eq] at hle
      change (1 : ℝ) ≤ 3 / 4 at hle; linarith
  let g_join : C(↥A_E, Join (LoopSpace Y y₀) (LoopSpace Y y₀)) :=
    (p2MidJoin Y y₀).comp ⟨fun x => ⟨x.1.1, hAE_mid x⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  -- Homotopy `f_join ∘ g_join ≃ id` on `↥A_E`.
  let hFG : ContinuousMap.Homotopy (f_join.comp g_join) (ContinuousMap.id ↥A_E) :=
    { toFun := fun q =>
        let r : unitInterval :=
          ⟨(1 - (q.1 : ℝ)) * (3 / 4) + (q.1 : ℝ) * p2Radius Y y₀ q.2.1.1, by
            have hu0 := q.1.2.1; have hu1 := q.1.2.2
            have hr1 : (1 / 2 : ℝ) < p2Radius Y y₀ q.2.1.1 := (hAE_mid q.2).1
            have hr2 : p2Radius Y y₀ q.2.1.1 ≤ 3 / 4 := not_lt.mp q.2.1.2
            exact ⟨by nlinarith, by nlinarith⟩⟩
        ⟨⟨loopP2Inl Y y₀ (g_join q.2, r), by
          change ¬ ((3 / 4 : ℝ) < (1 - (q.1 : ℝ)) * (3 / 4) + (q.1 : ℝ) * p2Radius Y y₀ q.2.1.1)
          have hu0 := q.1.2.1; have hr2 : p2Radius Y y₀ q.2.1.1 ≤ 3 / 4 := not_lt.mp q.2.1.2
          nlinarith⟩,
        Or.inl ⟨g_join q.2, r, rfl, by
          change (1 / 2 : ℝ) < (1 - (q.1 : ℝ)) * (3 / 4) + (q.1 : ℝ) * p2Radius Y y₀ q.2.1.1
          have hu0 := q.1.2.1; have hu1 := q.1.2.2
          have hr1 : (1 / 2 : ℝ) < p2Radius Y y₀ q.2.1.1 := (hAE_mid q.2).1
          rcases eq_or_lt_of_le hu0 with h0 | h0
          · rw [← h0]; norm_num
          · nlinarith, Set.mem_univ _⟩⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        refine (loopP2Inl Y y₀).continuous.comp ((g_join.continuous.comp continuous_snd).prod_mk ?_)
        refine Continuous.subtype_mk ?_ _
        have hu : Continuous (fun q : unitInterval × ↥A_E => (q.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hr : Continuous (fun q : unitInterval × ↥A_E => p2Radius Y y₀ q.2.1.1) :=
          (p2Radius Y y₀).continuous.comp
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
        exact ((continuous_const.sub hu).mul continuous_const).add (hu.mul hr)
      map_zero_left := fun x => by
        apply Subtype.ext; apply Subtype.ext
        change loopP2Inl Y y₀ (g_join x, _) = loopP2Inl Y y₀ (g_join x, r34)
        congr 2; apply Subtype.ext; change (1 - (0 : ℝ)) * (3 / 4) + (0 : ℝ) * _ = 3 / 4; ring
      map_one_left := fun x => by
        rcases x with ⟨⟨x, hxE⟩, hxA⟩
        have hmid := hAE_mid ⟨⟨x, hxE⟩, hxA⟩
        rcases exists_mid_rep Y y₀ ⟨x, hmid⟩ with ⟨⟨j, r⟩, rfl⟩
        apply Subtype.ext; apply Subtype.ext
        change loopP2Inl Y y₀ (p2MidJoinFun Y y₀ ⟨loopP2Inl Y y₀ (j, r), hmid⟩, _) =
          loopP2Inl Y y₀ (j, r)
        rw [p2MidJoinFun_inl Y y₀ j r hmid]
        congr 2; apply Subtype.ext
        change (1 - (1 : ℝ)) * (3 / 4) + (1 : ℝ) * (r : ℝ) = (r : ℝ); ring }
  have hf_inj : Function.Injective (cohomologyMap f_join 5) := by
    intro a b hab
    have hcomp : ∀ z : SingCohomology ↥A_E 5,
        cohomologyMap g_join 5 (cohomologyMap f_join 5 z) = z := by
      intro z
      have hc := congrArg (fun L => L z) (cohomologyMap_comp f_join g_join 5).symm
      dsimp only [LinearMap.comp_apply] at hc
      rw [hc, HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance hFG 5,
        cohomologyMap_id]; rfl
    rw [← hcomp a, ← hcomp b, hab]
  -- Show `connectingMap (LoopP2 Y y₀) A 5 = 0`, hence `relToAbsMap (LoopP2 Y y₀) A 6` is injective.
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  rw [← range_connectingMap_eq_ker_relToAbsMap (LoopP2 Y y₀) A 5] at hz
  rcases hz with ⟨u, rfl⟩
  let r_univ : C(↥A, ↥(Set.univ : Set (Suspension (LoopSpace Y y₀)))) :=
    loopP2ThickenRetract Y y₀ isOpen_univ
  have hr_surj : Function.Surjective (cohomologyMap r_univ 5) :=
    (bijective_cohomologyMap_loopP2ThickenRetract Y y₀ isOpen_univ 5).2
  rcases hr_surj u with ⟨ξ₀, rfl⟩
  let eUniv : C(↥(Set.univ : Set (Suspension (LoopSpace Y y₀))), Suspension (LoopSpace Y y₀)) :=
    subtypeIncl Set.univ
  let eUnivInv : C(Suspension (LoopSpace Y y₀), ↥(Set.univ : Set (Suspension (LoopSpace Y y₀)))) :=
    ⟨fun s => ⟨s, Set.mem_univ s⟩, continuous_id.subtype_mk _⟩
  let ξ : SingCohomology (Suspension (LoopSpace Y y₀)) 5 := cohomologyMap eUnivInv 5 ξ₀
  have hξ₀ : cohomologyMap eUniv 5 ξ = ξ₀ := by
    have hc := congrArg (fun L => L ξ₀) (cohomologyMap_comp eUnivInv eUniv 5).symm
    dsimp only [LinearMap.comp_apply] at hc
    have hid : eUnivInv.comp eUniv = ContinuousMap.id _ := by ext s; rfl
    rw [hc, hid, cohomologyMap_id]; rfl
  have hcomp_hopf :
      (eUniv.comp r_univ).comp ((restrictPairMap j_exc hj_exc).comp f_join) =
        loopHopfSwap Y y₀ := by
    ext j
    exact loopP2ThickenRetractFun_inl Y y₀ Set.univ j r34 (by norm_num) (Set.mem_univ _)
  have hpull_zero :
      cohomologyMap (restrictPairMap j_exc hj_exc) 5 (cohomologyMap r_univ 5 ξ₀) = 0 := by
    apply hf_inj
    rw [map_zero, ← hξ₀]
    have h1 := congrArg (fun L => L ξ)
      (cohomologyMap_comp (eUniv.comp r_univ) ((restrictPairMap j_exc hj_exc).comp f_join) 5)
    have h2 := congrArg (fun L => L ξ) (cohomologyMap_comp eUniv r_univ 5)
    have h3 := congrArg (fun L => L (cohomologyMap r_univ 5 (cohomologyMap eUniv 5 ξ)))
      (cohomologyMap_comp (restrictPairMap j_exc hj_exc) f_join 5)
    dsimp only [LinearMap.comp_apply] at h1 h2 h3
    rw [← h3, ← h2, ← h1, hcomp_hopf]
    exact cohomologyMap_loopHopfSwap_five_eq_zero Y y₀ hprim ξ
  have hexc_inj : Function.Injective (relCohomologyMap j_exc hj_exc 6) :=
    (HopfInvariantOne.Impl.Cohomology.Excision.bundle.excision
      E A (p2Outer_closure_subset_interior Y y₀) 6).1
  apply hexc_inj
  rw [map_zero, connectingMap_natural j_exc hj_exc 5, hpull_zero, map_zero]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Inj.Basic
