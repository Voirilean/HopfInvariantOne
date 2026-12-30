import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Basic
import HopfInvariantOne.Specs.HopfConstructionAux
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad.SuspOpen
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Inj.Thicken

/-!
# Upper Hemisphere Contraction and Band Projection on `Suspension X`

Provides:
- `suspHalf X := { z | suspHeight z < 1/2 }` and contractibility of `(suspHalf X)ᶜ`;
- `suspBandIncl : C(X, ↥(suspExcSub X))`, `suspBandProj : C(↥(suspExcSub X), X)`,
  and the homotopy `suspBandIncl ∘ suspBandProj ≃ id`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Inj

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.HopfTriad

noncomputable section

private def suspEqRel {X : Type*} (a b : X × unitInterval) : Prop :=
  a = b ∨ (a.2 = 0 ∧ b.2 = 0) ∨ (a.2 = 1 ∧ b.2 = 1)

private lemma suspEqRel_equiv (X : Type*) : Equivalence (suspEqRel (X := X)) where
  refl _ := Or.inl rfl
  symm := by
    rintro a b (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
  trans := by
    rintro a b c (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩) hbc
    · exact hbc
    · rcases hbc with rfl | ⟨_, h2'⟩ | ⟨h1', _⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨h1, h2'⟩)
      · have : (0 : unitInterval) = 1 := h2.symm.trans h1'
        exact absurd (congrArg Subtype.val this) (by norm_num)
    · rcases hbc with rfl | ⟨h1', _⟩ | ⟨_, h2'⟩
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · have : (0 : unitInterval) = 1 := h1'.symm.trans h2
        exact absurd (congrArg Subtype.val this) (by norm_num)
      · exact Or.inr (Or.inr ⟨h1, h2'⟩)

lemma susp_mk_eq_iff {X : Type*} [TopologicalSpace X] (a b : X × unitInterval) :
    Quot.mk (SuspRel (X := X)) a = Quot.mk (SuspRel (X := X)) b ↔ suspEqRel a b := by
  constructor
  · intro h
    let S : Setoid (X × unitInterval) := ⟨suspEqRel, suspEqRel_equiv X⟩
    let q : Suspension X → Quotient S := Quot.lift (Quotient.mk S) (by
      intro u v hrel
      cases hrel with
      | zero _ _ => exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
      | one _ _ => exact Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    exact Quotient.exact (congrArg q h)
  · rintro (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rfl
    · rcases a with ⟨x₁, t₁⟩; rcases b with ⟨x₂, t₂⟩
      dsimp only at h1 h2; subst h1; subst h2
      exact Quot.sound (SuspRel.zero x₁ x₂)
    · rcases a with ⟨x₁, t₁⟩; rcases b with ⟨x₂, t₂⟩
      dsimp only at h1 h2; subst h1; subst h2
      exact Quot.sound (SuspRel.one x₁ x₂)

def suspHalf (X : Type*) [TopologicalSpace X] : Set (Suspension X) :=
  { z | suspHeight z < 1 / 2 }

def suspExcSub (X : Type*) [TopologicalSpace X] : Set ↥((suspHalf X)ᶜ) :=
  { z | (z : Suspension X) ∈ suspOpenLower X }

lemma closure_suspHalf_subset_interior (X : Type*) [TopologicalSpace X] :
    closure (suspHalf X) ⊆ interior (suspOpenLower X) := by
  rw [(isOpen_suspOpenLower X).interior_eq]
  have hcl : IsClosed { z : Suspension X | suspHeight z ≤ 1 / 2 } :=
    isClosed_le (suspHeight (X := X)).continuous continuous_const
  have hsub : closure (suspHalf X) ⊆ { z : Suspension X | suspHeight z ≤ 1 / 2 } :=
    closure_minimal (fun _ hz => le_of_lt (show suspHeight _ < 1 / 2 from hz)) hcl
  refine hsub.trans ?_
  intro z hz
  change suspHeight z < 2 / 3
  have hz' : suspHeight z ≤ 1 / 2 := hz
  linarith

private def suspUpperCurried (X : Type*) [TopologicalSpace X] :
    C(Suspension X, C(unitInterval, Suspension X)) where
  toFun := Quot.lift
    (fun p : X × unitInterval =>
      ⟨fun u => Quot.mk (SuspRel (X := X)) (p.1, p2CollarRadius u p.2),
        continuous_quot_mk.comp
          (continuous_const.prod_mk
            (continuous_p2CollarRadius.comp (continuous_id.prod_mk continuous_const)))⟩)
    (by
      intro a b h
      cases h with
      | zero x x' =>
          ext u
          change Quot.mk _ (x, p2CollarRadius u 0) = Quot.mk _ (x', p2CollarRadius u 0)
          rw [p2CollarRadius_zero_r]
          exact Quot.sound (SuspRel.zero x x')
      | one x x' =>
          ext u
          change Quot.mk _ (x, p2CollarRadius u 1) = Quot.mk _ (x', p2CollarRadius u 1)
          rw [p2CollarRadius_one_r]
          exact Quot.sound (SuspRel.one x x'))
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine continuous_quot_mk.comp ?_
    exact (continuous_fst.comp continuous_fst).prod_mk
      (continuous_p2CollarRadius.comp (continuous_snd.prod_mk (continuous_snd.comp continuous_fst)))

private def suspUpperFun (X : Type*) [TopologicalSpace X]
    (q : unitInterval × Suspension X) : Suspension X :=
  suspUpperCurried X q.2 q.1

private lemma continuous_suspUpperFun (X : Type*) [TopologicalSpace X] :
    Continuous (suspUpperFun X) :=
  ContinuousEval.continuous_eval.comp
    (((suspUpperCurried X).continuous.comp continuous_snd).prod_mk continuous_fst)

theorem subsingleton_coho_suspHalf_compl {X : Type} [TopologicalSpace X] (x₀ : X) (k : ℕ) :
    Subsingleton (SingCohomology (↥((suspHalf X)ᶜ)) (k + 1)) := by
  have hnorth : suspNorthPole x₀ ∈ (suspHalf X)ᶜ := by
    change ¬ ((1 : ℝ) < 1 / 2); norm_num
  have hH : ContinuousMap.Homotopy
      (ContinuousMap.const (↥((suspHalf X)ᶜ)) ⟨suspNorthPole x₀, hnorth⟩)
      (ContinuousMap.id ↥((suspHalf X)ᶜ)) :=
    { toFun := fun q => ⟨suspUpperFun X (q.1, q.2.1), by
        rcases q with ⟨u, ⟨z, hz⟩⟩
        refine Quot.inductionOn z (fun p hp => ?_) hz
        dsimp only [suspUpperFun, suspUpperCurried, ContinuousMap.coe_mk]
        change ¬ (p2CollarRadius u p.2 : ℝ) < 1 / 2
        have hge : (1 / 2 : ℝ) ≤ (p.2 : ℝ) := not_lt.mp hp
        change ¬ ((1 - (u : ℝ)) * min (2 * (p.2 : ℝ)) 1 + (u : ℝ) * (p.2 : ℝ) < 1 / 2)
        rw [min_eq_right (by linarith : (1 : ℝ) ≤ 2 * (p.2 : ℝ))]
        have hu0 := u.2.1; have hu1 := u.2.2
        linarith [mul_nonneg (sub_nonneg.mpr hu1) (by norm_num : (0 : ℝ) ≤ 1 / 2),
          mul_nonneg hu0 (sub_nonneg.mpr hge)]⟩
      continuous_toFun := by
        exact Continuous.subtype_mk
          ((continuous_suspUpperFun X).comp
            (continuous_fst.prod_mk (continuous_subtype_val.comp continuous_snd))) _
      map_zero_left := fun ⟨z, hz⟩ => by
        apply Subtype.ext
        change suspUpperFun X (0, z) = suspNorthPole x₀
        revert hz
        refine Quot.inductionOn z (fun p hp => ?_)
        have hge : (1 / 2 : ℝ) ≤ (p.2 : ℝ) := not_lt.mp hp
        dsimp only [suspUpperFun, suspUpperCurried, ContinuousMap.coe_mk]
        have h1 : p2CollarRadius 0 p.2 = 1 := by
          apply Subtype.ext
          change (1 - (0 : ℝ)) * min (2 * (p.2 : ℝ)) 1 + (0 : ℝ) * (p.2 : ℝ) = 1
          rw [min_eq_right (by linarith : (1 : ℝ) ≤ 2 * (p.2 : ℝ))]; ring
        rw [h1]
        exact Quot.sound (SuspRel.one p.1 x₀)
      map_one_left := fun ⟨z, _⟩ => by
        apply Subtype.ext
        change suspUpperFun X (1, z) = z
        refine Quot.inductionOn z (fun p => ?_)
        dsimp only [suspUpperFun, suspUpperCurried, ContinuousMap.coe_mk]
        rw [p2CollarRadius_one_t] }
  exact (contractible_cohomology HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
    ⟨suspNorthPole x₀, hnorth⟩ hH).2 k

/-- Inclusion `X → ↥(suspExcSub X)` sending `x ↦ [x, 1/2]`. -/
def suspBandIncl (X : Type) [TopologicalSpace X] : C(X, ↥(suspExcSub X)) where
  toFun x := ⟨⟨Quot.mk (SuspRel (X := X)) (x, ⟨1 / 2, by norm_num, by norm_num⟩),
      by change ¬ ((1 / 2 : ℝ) < 1 / 2); norm_num⟩,
    by change (1 / 2 : ℝ) < 2 / 3; norm_num⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_quot_mk.comp (continuous_id.prod_mk continuous_const)

private def suspOpenBandProjFun {X : Type} [TopologicalSpace X]
    (z : ↥(suspOpenLower X ∩ suspOpenUpper X)) : X :=
  (Classical.choose (Quot.exists_rep z.1)).1

private lemma suspOpenBandProjFun_mk {X : Type} [TopologicalSpace X]
    (x : X) (t : unitInterval) (hmem : Quot.mk (SuspRel (X := X)) (x, t) ∈
      suspOpenLower X ∩ suspOpenUpper X) :
    suspOpenBandProjFun ⟨Quot.mk (SuspRel (X := X)) (x, t), hmem⟩ = x := by
  have hrep := Classical.choose_spec (Quot.exists_rep (Quot.mk (SuspRel (X := X)) (x, t)))
  rcases (susp_mk_eq_iff _ _).mp hrep with h | ⟨_, h0⟩ | ⟨_, h1⟩
  · exact congrArg Prod.fst h
  · dsimp only at h0
    have hu : (1 / 3 : ℝ) < (t : ℝ) := hmem.2
    rw [h0] at hu; norm_num at hu
  · dsimp only at h1
    have hl : (t : ℝ) < 2 / 3 := hmem.1
    rw [h1] at hl; norm_num at hl

private def suspOpenBandProj (X : Type) [TopologicalSpace X] :
    C(↥(suspOpenLower X ∩ suspOpenUpper X), X) where
  toFun := suspOpenBandProjFun
  continuous_toFun := by
    rw [continuous_def]
    intro W hW
    let S : Set (Suspension X) := { z | ∃ x t, z = Quot.mk (SuspRel (X := X)) (x, t) ∧
      (1 / 3 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 2 / 3 ∧ x ∈ W }
    have hSopen : IsOpen S := by
      change IsOpen (Quot.mk (SuspRel (X := X)) ⁻¹' S)
      have hpre : Quot.mk (SuspRel (X := X)) ⁻¹' S =
          { p : X × unitInterval | (1 / 3 : ℝ) < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 / 3 ∧ p.1 ∈ W } := by
        ext ⟨x, t⟩
        simp only [Set.mem_preimage, Set.mem_setOf_eq, S]
        constructor
        · rintro ⟨x', t', heq, h1, h2, hx'⟩
          rcases (susp_mk_eq_iff (x, t) (x', t')).mp heq with h | ⟨_, h0⟩ | ⟨_, h1'⟩
          · cases h; exact ⟨h1, h2, hx'⟩
          · dsimp only at h0; rw [h0] at h1; norm_num at h1
          · dsimp only at h1'; rw [h1'] at h2; norm_num at h2
        · rintro ⟨h1, h2, hx⟩
          exact ⟨x, t, rfl, h1, h2, hx⟩
      rw [hpre]
      have ht : Continuous (fun p : X × unitInterval => (p.2 : ℝ)) :=
        continuous_subtype_val.comp continuous_snd
      exact (isOpen_lt continuous_const ht).inter
        ((isOpen_lt ht continuous_const).inter (hW.preimage continuous_fst))
    have hpre : suspOpenBandProjFun ⁻¹' W = Subtype.val ⁻¹' S := by
      ext ⟨z, hz⟩
      refine Quot.inductionOn z (fun ⟨x, t⟩ hmem => ?_) hz
      simp only [Set.mem_preimage, suspOpenBandProjFun_mk x t hmem, Set.mem_setOf_eq, S]
      constructor
      · intro hx; exact ⟨x, t, rfl, hmem.2, hmem.1, hx⟩
      · rintro ⟨x', t', heq, h1, h2, hx'⟩
        rcases (susp_mk_eq_iff (x, t) (x', t')).mp heq with h | ⟨_, h0⟩ | ⟨_, h1'⟩
        · cases h; exact hx'
        · dsimp only at h0; rw [h0] at h1; norm_num at h1
        · dsimp only at h1'; rw [h1'] at h2; norm_num at h2
    rw [hpre]
    exact hSopen.preimage continuous_subtype_val

/-- Continuous projection `↥(suspExcSub X) → X` sending `[x, t] ↦ x`. -/
def suspBandProj (X : Type) [TopologicalSpace X] : C(↥(suspExcSub X), X) :=
  (suspOpenBandProj X).comp
    ⟨fun z => ⟨z.1.1, z.2, by
      change (1 / 3 : ℝ) < suspHeight z.1.1
      have hge : (1 / 2 : ℝ) ≤ suspHeight z.1.1 := not_lt.mp z.1.2
      linarith⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

lemma suspBandProj_mk {X : Type} [TopologicalSpace X] (x : X) (t : unitInterval)
    (h1 : Quot.mk (SuspRel (X := X)) (x, t) ∈ (suspHalf X)ᶜ)
    (h2 : Quot.mk (SuspRel (X := X)) (x, t) ∈ suspOpenLower X) :
    suspBandProj X ⟨⟨Quot.mk (SuspRel (X := X)) (x, t), h1⟩, h2⟩ = x :=
  suspOpenBandProjFun_mk x t _

lemma suspBandProj_comp_incl (X : Type) [TopologicalSpace X] :
    (suspBandProj X).comp (suspBandIncl X) = ContinuousMap.id X := by
  ext x
  exact suspBandProj_mk x ⟨1 / 2, by norm_num, by norm_num⟩ _ _

/-- Homotopy `suspBandIncl ∘ suspBandProj ≃ id` on `↥(suspExcSub X)`. -/
def suspBand_homotopy (X : Type) [TopologicalSpace X] :
    ContinuousMap.Homotopy
      ((suspBandIncl X).comp (suspBandProj X))
      (ContinuousMap.id ↥(suspExcSub X)) where
  toFun q :=
    let t : unitInterval := ⟨(1 - (q.1 : ℝ)) * (1 / 2) + (q.1 : ℝ) * suspHeight q.2.1.1, by
      have hu0 := q.1.2.1; have hu1 := q.1.2.2
      have ht0 : (1 / 2 : ℝ) ≤ suspHeight q.2.1.1 := not_lt.mp q.2.1.2
      have ht1 : suspHeight q.2.1.1 < 2 / 3 := q.2.2
      exact ⟨by nlinarith, by nlinarith⟩⟩
    ⟨⟨Quot.mk (SuspRel (X := X)) (suspBandProj X q.2, t), by
      change ¬ ((1 - (q.1 : ℝ)) * (1 / 2) + (q.1 : ℝ) * suspHeight q.2.1.1 < 1 / 2)
      have hu0 := q.1.2.1; have ht0 : (1 / 2 : ℝ) ≤ suspHeight q.2.1.1 := not_lt.mp q.2.1.2
      nlinarith⟩, by
      change (1 - (q.1 : ℝ)) * (1 / 2) + (q.1 : ℝ) * suspHeight q.2.1.1 < 2 / 3
      have hu0 := q.1.2.1; have hu1 := q.1.2.2; have ht1 : suspHeight q.2.1.1 < 2 / 3 := q.2.2
      rcases eq_or_lt_of_le hu0 with h0 | h0
      · rw [← h0]; norm_num
      · nlinarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine continuous_quot_mk.comp ((suspBandProj X).continuous.comp continuous_snd |>.prod_mk ?_)
    refine Continuous.subtype_mk ?_ _
    have hu : Continuous (fun q : unitInterval × ↥(suspExcSub X) => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hh : Continuous (fun q : unitInterval × ↥(suspExcSub X) => suspHeight q.2.1.1) :=
      suspHeight.continuous.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    exact ((continuous_const.sub hu).mul continuous_const).add (hu.mul hh)
  map_zero_left z := by
    apply Subtype.ext; apply Subtype.ext
    change Quot.mk (SuspRel (X := X)) (suspBandProj X z, _) =
      Quot.mk (SuspRel (X := X)) (suspBandProj X z, _)
    congr 2; apply Subtype.ext; change (1 - (0 : ℝ)) * (1 / 2) + (0 : ℝ) * _ = 1 / 2; ring
  map_one_left z := by
    rcases z with ⟨⟨z, hz1⟩, hz2⟩
    refine Quot.inductionOn z (fun ⟨x, s⟩ h1 h2 => ?_) hz1 hz2
    apply Subtype.ext; apply Subtype.ext
    change Quot.mk (SuspRel (X := X)) (suspBandProj X ⟨⟨Quot.mk _ (x, s), h1⟩, h2⟩, _) =
      Quot.mk (SuspRel (X := X)) (x, s)
    rw [suspBandProj_mk x s h1 h2]
    congr 2; apply Subtype.ext
    change (1 - (1 : ℝ)) * (1 / 2) + (1 : ℝ) * (s : ℝ) = (s : ℝ); ring

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Inj
