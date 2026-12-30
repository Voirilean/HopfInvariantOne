import Mathlib.Topology.CompactOpen
import HopfInvariantOne.Specs.HopfConstructionAux

/-!
# Coordinate Projections on `Join X X`

Provides `joinHeight`, `joinLower X`, `joinHalf X`, `joinExcSub X`, and the continuous
coordinate projections `joinLowerProj : C(↥(joinLower X), X)` (`[x, y, s] ↦ y`) and
`joinUpperProj : C(↥((joinHalf X)ᶜ), X)` (`[x, y, s] ↦ x`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Inj

open HopfInvariantOne.Specs.HopfConstructionAux

noncomputable section

private def joinEqRel {X : Type*} (a b : X × X × unitInterval) : Prop :=
  a = b ∨ (a.2.2 = 0 ∧ b.2.2 = 0 ∧ a.2.1 = b.2.1) ∨ (a.2.2 = 1 ∧ b.2.2 = 1 ∧ a.1 = b.1)

private lemma joinEqRel_equiv (X : Type*) : Equivalence (joinEqRel (X := X)) where
  refl _ := Or.inl rfl
  symm := by
    rintro a b (rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
    · exact Or.inr (Or.inr ⟨h2, h1, h3.symm⟩)
  trans := by
    rintro a b c (rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) hbc
    · exact hbc
    · rcases hbc with rfl | ⟨_, h2', h3'⟩ | ⟨h1', _, _⟩
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inl ⟨h1, h2', h3.trans h3'⟩)
      · have : (0 : unitInterval) = 1 := h2.symm.trans h1'
        exact absurd (congrArg Subtype.val this) (by norm_num)
    · rcases hbc with rfl | ⟨h1', _, _⟩ | ⟨_, h2', h3'⟩
      · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
      · have : (0 : unitInterval) = 1 := h1'.symm.trans h2
        exact absurd (congrArg Subtype.val this) (by norm_num)
      · exact Or.inr (Or.inr ⟨h1, h2', h3.trans h3'⟩)

lemma join_mk_eq_iff {X : Type*} [TopologicalSpace X] (a b : X × X × unitInterval) :
    Quot.mk (JoinRel (X := X) (Y := X)) a = Quot.mk (JoinRel (X := X) (Y := X)) b ↔
      joinEqRel a b := by
  constructor
  · intro h
    let S : Setoid (X × X × unitInterval) := ⟨joinEqRel, joinEqRel_equiv X⟩
    let q : Join X X → Quotient S := Quot.lift (Quotient.mk S) (by
      intro u v hrel
      cases hrel with
      | zero _ _ _ => exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      | one _ _ _ => exact Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
    exact Quotient.exact (congrArg q h)
  · rintro (rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · rfl
    · rcases a with ⟨x₁, y₁, s₁⟩; rcases b with ⟨x₂, y₂, s₂⟩
      dsimp only at h1 h2 h3; subst h1; subst h2; subst h3
      exact Quot.sound (JoinRel.zero x₁ x₂ y₁)
    · rcases a with ⟨x₁, y₁, s₁⟩; rcases b with ⟨x₂, y₂, s₂⟩
      dsimp only at h1 h2 h3; subst h1; subst h2; subst h3
      exact Quot.sound (JoinRel.one x₁ y₁ y₂)

/-- Continuous height coordinate `Join X X → ℝ`, `[x, y, s] ↦ s`. -/
def joinHeight {X : Type*} [TopologicalSpace X] : C(Join X X, ℝ) where
  toFun := Quot.lift (fun p : X × X × unitInterval => (p.2.2 : ℝ)) (by
    intro a b h
    cases h with
    | zero _ _ _ => rfl
    | one _ _ _ => rfl)
  continuous_toFun := continuous_quot_lift _
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))

def joinLower (X : Type*) [TopologicalSpace X] : Set (Join X X) :=
  { j | joinHeight j < 2 / 3 }

def joinHalf (X : Type*) [TopologicalSpace X] : Set (Join X X) :=
  { j | joinHeight j < 1 / 2 }

def joinExcSub (X : Type*) [TopologicalSpace X] : Set ↥((joinHalf X)ᶜ) :=
  { j | (j : Join X X) ∈ joinLower X }

lemma closure_joinHalf_subset_interior (X : Type*) [TopologicalSpace X] :
    closure (joinHalf X) ⊆ interior (joinLower X) := by
  have hopen : IsOpen (joinLower X) := isOpen_lt (joinHeight (X := X)).continuous continuous_const
  rw [hopen.interior_eq]
  have hcl : IsClosed { j : Join X X | joinHeight j ≤ 1 / 2 } :=
    isClosed_le (joinHeight (X := X)).continuous continuous_const
  have hsub : closure (joinHalf X) ⊆ { j : Join X X | joinHeight j ≤ 1 / 2 } :=
    closure_minimal (fun _ hj => le_of_lt (show joinHeight _ < 1 / 2 from hj)) hcl
  refine hsub.trans ?_
  intro j hj
  change joinHeight j < 2 / 3
  have hj' : joinHeight j ≤ 1 / 2 := hj
  linarith

private def joinLowerProjFun {X : Type} [TopologicalSpace X] (j : ↥(joinLower X)) : X :=
  (Classical.choose (Quot.exists_rep j.1)).2.1

lemma joinLowerProjFun_mk {X : Type} [TopologicalSpace X] (x y : X) (s : unitInterval)
    (hmem : Quot.mk (JoinRel (X := X) (Y := X)) (x, y, s) ∈ joinLower X) :
    joinLowerProjFun ⟨Quot.mk (JoinRel (X := X) (Y := X)) (x, y, s), hmem⟩ = y := by
  have hrep := Classical.choose_spec
    (Quot.exists_rep (Quot.mk (JoinRel (X := X) (Y := X)) (x, y, s)))
  rcases (join_mk_eq_iff _ _).mp hrep with h | ⟨_, _, hy⟩ | ⟨_, h1, _⟩
  · exact congrArg (fun p => p.2.1) h
  · exact hy
  · dsimp only at h1
    have hl : (s : ℝ) < 2 / 3 := hmem
    rw [h1] at hl; norm_num at hl

/-- Continuous second-coordinate projection `↥(joinLower X) → X`, `[x, y, s] ↦ y`. -/
def joinLowerProj (X : Type) [TopologicalSpace X] : C(↥(joinLower X), X) where
  toFun := joinLowerProjFun
  continuous_toFun := by
    rw [continuous_def]
    intro W hW
    let S : Set (Join X X) := { j | ∃ x y s, j = Quot.mk (JoinRel (X := X) (Y := X)) (x, y, s) ∧
      (s : ℝ) < 2 / 3 ∧ y ∈ W }
    have hSopen : IsOpen S := by
      change IsOpen (Quot.mk (JoinRel (X := X) (Y := X)) ⁻¹' S)
      have hpre : Quot.mk (JoinRel (X := X) (Y := X)) ⁻¹' S =
          { p : X × X × unitInterval | (p.2.2 : ℝ) < 2 / 3 ∧ p.2.1 ∈ W } := by
        ext ⟨x, y, s⟩
        simp only [Set.mem_preimage, Set.mem_setOf_eq, S]
        constructor
        · rintro ⟨x', y', s', heq, hs', hy'⟩
          rcases (join_mk_eq_iff (x, y, s) (x', y', s')).mp heq with h | ⟨h0, _, hy⟩ | ⟨_, h1, _⟩
          · cases h; exact ⟨hs', hy'⟩
          · dsimp only at h0 hy; rw [h0, hy]; exact ⟨by norm_num, hy'⟩
          · dsimp only at h1; rw [h1] at hs'; norm_num at hs'
        · rintro ⟨hs, hy⟩
          exact ⟨x, y, s, rfl, hs, hy⟩
      rw [hpre]
      have hs : Continuous (fun p : X × X × unitInterval => (p.2.2 : ℝ)) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
      exact (isOpen_lt hs continuous_const).inter (hW.preimage (continuous_fst.comp continuous_snd))
    have hpre : joinLowerProjFun ⁻¹' W = Subtype.val ⁻¹' S := by
      ext ⟨j, hj⟩
      refine Quot.inductionOn j (fun ⟨x, y, s⟩ hmem => ?_) hj
      simp only [Set.mem_preimage, joinLowerProjFun_mk x y s hmem, Set.mem_setOf_eq, S]
      constructor
      · intro hy; exact ⟨x, y, s, rfl, hmem, hy⟩
      · rintro ⟨x', y', s', heq, hs', hy'⟩
        rcases (join_mk_eq_iff (x, y, s) (x', y', s')).mp heq with h | ⟨_, _, hy⟩ | ⟨_, h1, _⟩
        · cases h; exact hy'
        · dsimp only at hy; rwa [hy]
        · dsimp only at h1; rw [h1] at hs'; norm_num at hs'
    rw [hpre]
    exact hSopen.preimage continuous_subtype_val

private def joinUpperProjFun {X : Type} [TopologicalSpace X] (j : ↥((joinHalf X)ᶜ)) : X :=
  (Classical.choose (Quot.exists_rep j.1)).1

lemma joinUpperProjFun_mk {X : Type} [TopologicalSpace X] (x y : X) (s : unitInterval)
    (hmem : Quot.mk (JoinRel (X := X) (Y := X)) (x, y, s) ∈ (joinHalf X)ᶜ) :
    joinUpperProjFun ⟨Quot.mk (JoinRel (X := X) (Y := X)) (x, y, s), hmem⟩ = x := by
  have hrep := Classical.choose_spec
    (Quot.exists_rep (Quot.mk (JoinRel (X := X) (Y := X)) (x, y, s)))
  rcases (join_mk_eq_iff _ _).mp hrep with h | ⟨_, h0, _⟩ | ⟨_, _, hx⟩
  · exact congrArg Prod.fst h
  · dsimp only at h0
    have hge : (1 / 2 : ℝ) ≤ (s : ℝ) := not_lt.mp hmem
    rw [h0] at hge; norm_num at hge
  · exact hx

/-- Continuous first-coordinate projection `↥((joinHalf X)ᶜ) → X`, `[x, y, s] ↦ x`. -/
def joinUpperProj (X : Type) [TopologicalSpace X] : C(↥((joinHalf X)ᶜ), X) where
  toFun := joinUpperProjFun
  continuous_toFun := by
    rw [continuous_iff_isClosed]
    intro F hF
    let C : Set (Join X X) := { j | ∃ x y s, j = Quot.mk (JoinRel (X := X) (Y := X)) (x, y, s) ∧
      (1 / 2 : ℝ) ≤ (s : ℝ) ∧ x ∈ F }
    have hCclosed : IsClosed C := by
      rw [← isOpen_compl_iff]
      change IsOpen (Quot.mk (JoinRel (X := X) (Y := X)) ⁻¹' Cᶜ)
      rw [Set.preimage_compl, isOpen_compl_iff]
      have hpre : Quot.mk (JoinRel (X := X) (Y := X)) ⁻¹' C =
          { p : X × X × unitInterval | (1 / 2 : ℝ) ≤ (p.2.2 : ℝ) ∧ p.1 ∈ F } := by
        ext ⟨x, y, s⟩
        simp only [Set.mem_preimage, Set.mem_setOf_eq, C]
        constructor
        · rintro ⟨x', y', s', heq, hs', hx'⟩
          rcases (join_mk_eq_iff (x, y, s) (x', y', s')).mp heq with h | ⟨_, h0, _⟩ | ⟨h1, _, hx⟩
          · cases h; exact ⟨hs', hx'⟩
          · dsimp only at h0; rw [h0] at hs'; norm_num at hs'
          · dsimp only at h1 hx; rw [h1, hx]; exact ⟨by norm_num, hx'⟩
        · rintro ⟨hs, hx⟩
          exact ⟨x, y, s, rfl, hs, hx⟩
      rw [hpre]
      have hs : Continuous (fun p : X × X × unitInterval => (p.2.2 : ℝ)) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
      exact (isClosed_le continuous_const hs).inter (hF.preimage continuous_fst)
    have hpre : joinUpperProjFun ⁻¹' F = Subtype.val ⁻¹' C := by
      ext ⟨j, hj⟩
      refine Quot.inductionOn j (fun ⟨x, y, s⟩ hmem => ?_) hj
      simp only [Set.mem_preimage, joinUpperProjFun_mk x y s hmem, Set.mem_setOf_eq, C]
      constructor
      · intro hx; exact ⟨x, y, s, rfl, not_lt.mp hmem, hx⟩
      · rintro ⟨x', y', s', heq, hs', hx'⟩
        rcases (join_mk_eq_iff (x, y, s) (x', y', s')).mp heq with h | ⟨_, h0, _⟩ | ⟨_, _, hx⟩
        · cases h; exact hx'
        · dsimp only at h0; rw [h0] at hs'; norm_num at hs'
        · dsimp only at hx; rwa [hx]
    rw [hpre]
    exact hCclosed.preimage continuous_subtype_val

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Inj
