import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.HopfConstructionAux

namespace HopfInvariantOne.Specs.SuspensionV2StabAux

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux

inductive PinchedRel (X : Type) : X × unitInterval → X × unitInterval → Prop
  | pole (x₁ x₂ : X) (t₁ t₂ : unitInterval)
      (h₁ : t₁ = 0 ∨ t₁ = 1) (h₂ : t₂ = 0 ∨ t₂ = 1) :
      PinchedRel X (x₁, t₁) (x₂, t₂)

def PinchedSusp (X : Type) [TopologicalSpace X] : Type :=
  Quot (PinchedRel X)

instance instTopologicalSpacePinchedSusp (X : Type) [TopologicalSpace X] :
    TopologicalSpace (PinchedSusp X) :=
  inferInstanceAs (TopologicalSpace (Quot (PinchedRel X)))

abbrev PinchedCircle : Type := PinchedSusp PUnit

lemma pinchedRel_pole_iff {X : Type} {a b : X × unitInterval}
    (h : Relation.EqvGen (PinchedRel X) a b) :
    (a.2 = 0 ∨ a.2 = 1) ↔ (b.2 = 0 ∨ b.2 = 1) := by
  induction h with
  | rel _ _ r =>
    cases r with
    | pole _ _ _ _ h1 h2 => exact ⟨fun _ => h2, fun _ => h1⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma pinchedRel_eq_of_open {X : Type} {a b : X × unitInterval}
    (ha : ¬(a.2 = 0 ∨ a.2 = 1)) (h : Relation.EqvGen (PinchedRel X) a b) : a = b := by
  induction h with
  | rel _ _ hxy =>
    cases hxy with
    | pole _ _ _ _ h1 _ => exact absurd h1 ha
  | refl _ => rfl
  | symm _ _ hxy ih =>
    exact (ih (fun hx => ha ((pinchedRel_pole_iff hxy).mp hx))).symm
  | trans _ _ _ _ _ ih1 ih2 =>
    have hxy := ih1 ha
    rw [hxy] at ha ⊢
    exact ih2 ha

lemma pinched_mk_eq_of_open {X : Type} {a b : X × unitInterval}
    (ha : ¬(a.2 = 0 ∨ a.2 = 1))
    (h : Quot.mk (PinchedRel X) a = Quot.mk (PinchedRel X) b) : a = b :=
  pinchedRel_eq_of_open ha (Quot.eqvGen_exact h)

noncomputable def pinchedFromSusp (X : Type) [TopologicalSpace X] :
    C(Suspension X, PinchedSusp X) where
  toFun := Quot.lift
    (fun p : X × unitInterval => Quot.mk (PinchedRel X) p)
    (by
      intro a b h
      cases h with
      | zero x x' => exact Quot.sound (PinchedRel.pole x x' 0 0 (Or.inl rfl) (Or.inl rfl))
      | one x x' => exact Quot.sound (PinchedRel.pole x x' 1 1 (Or.inr rfl) (Or.inr rfl)))
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk

noncomputable def pinchedFromProd (X : Type) [TopologicalSpace X] :
    C(X × PinchedCircle, PinchedSusp X) where
  toFun := fun p =>
    Quot.lift
      (fun q : PUnit × unitInterval => Quot.mk (PinchedRel X) (p.1, q.2))
      (by
        intro a b h
        cases h with
        | pole _ _ t₁ t₂ h₁ h₂ =>
          exact Quot.sound (PinchedRel.pole p.1 p.1 t₁ t₂ h₁ h₂))
      p.2
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro ⟨x, c⟩
    refine Quot.inductionOn c ?_
    intro ⟨_, t⟩
    rw [ContinuousAt, nhds_prod_eq]
    intro U hU
    rw [Filter.mem_map]
    rw [mem_nhds_iff] at hU
    rcases hU with ⟨V, hVU, hVopen, hxV⟩
    have hpre : IsOpen ((Quot.mk (PinchedRel X)) ⁻¹' V) := hVopen.preimage continuous_quot_mk
    by_cases ht : t = 0 ∨ t = 1
    · have h0 : (x, (0 : unitInterval)) ∈ (Quot.mk (PinchedRel X)) ⁻¹' V := by
        change Quot.mk (PinchedRel X) (x, 0) ∈ V
        have heq : Quot.mk (PinchedRel X) (x, 0) = Quot.mk (PinchedRel X) (x, t) :=
          Quot.sound (PinchedRel.pole x x 0 t (Or.inl rfl) ht)
        rw [heq]; exact hxV
      have h1 : (x, (1 : unitInterval)) ∈ (Quot.mk (PinchedRel X)) ⁻¹' V := by
        change Quot.mk (PinchedRel X) (x, 1) ∈ V
        have heq : Quot.mk (PinchedRel X) (x, 1) = Quot.mk (PinchedRel X) (x, t) :=
          Quot.sound (PinchedRel.pole x x 1 t (Or.inr rfl) ht)
        rw [heq]; exact hxV
      rw [isOpen_prod_iff] at hpre
      rcases hpre x 0 h0 with ⟨Ux0, Ut0, hUx0, hUt0, hx0, ht0, hsub0⟩
      rcases hpre x 1 h1 with ⟨Ux1, Ut1, hUx1, hUt1, hx1, ht1, hsub1⟩
      let Ut := Ut0 ∪ Ut1
      let Wc : Set PinchedCircle :=
        {z | ∀ q : PUnit × unitInterval, Quot.mk (PinchedRel PUnit) q = z → q.2 ∈ Ut}
      have hWc_open : IsOpen Wc := by
        rw [isOpen_coinduced]
        have heq : (Quot.mk (PinchedRel PUnit)) ⁻¹' Wc = Set.univ ×ˢ Ut := by
          ext ⟨u, s⟩
          simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, true_and, Wc]
          constructor
          · intro h; exact h (u, s) rfl
          · intro hs ⟨u', s'⟩ hq
            by_cases hs' : s' = 0 ∨ s' = 1
            · rcases hs' with rfl | rfl
              · exact Or.inl ht0
              · exact Or.inr ht1
            · have heq' := pinched_mk_eq_of_open hs' hq
              have hss : s' = s := congrArg Prod.snd heq'
              rw [hss]; exact hs
        rw [heq]
        exact isOpen_univ.prod (hUt0.union hUt1)
      have hc_mem : Quot.mk (PinchedRel PUnit) (PUnit.unit, t) ∈ Wc := by
        intro ⟨u', s'⟩ hq
        have hs' : s' = 0 ∨ s' = 1 := by
          by_contra hnot
          have heq' := pinched_mk_eq_of_open hnot hq
          have hss : s' = t := congrArg Prod.snd heq'
          exact hnot (hss ▸ ht)
        rcases hs' with rfl | rfl
        · exact Or.inl ht0
        · exact Or.inr ht1
      refine Filter.mem_of_superset
        (Filter.prod_mem_prod ((hUx0.inter hUx1).mem_nhds ⟨hx0, hx1⟩) (hWc_open.mem_nhds hc_mem)) ?_
      intro ⟨x', c'⟩ ⟨hx', hc'⟩
      refine Quot.inductionOn c' (fun q hq => ?_) hc'
      have hqt : q.2 ∈ Ut := hq q rfl
      rcases hqt with hq0 | hq1
      · exact hVU (hsub0 ⟨hx'.1, hq0⟩)
      · exact hVU (hsub1 ⟨hx'.2, hq1⟩)
    · rw [isOpen_prod_iff] at hpre
      rcases hpre x t hxV with ⟨Ux, Ut, hUx, hUt, hx, ht_mem, hsub⟩
      let Ut' := Ut ∩ ({0, 1} : Set unitInterval)ᶜ
      have hUt'_open : IsOpen Ut' := hUt.inter (isClosed_singleton.union isClosed_singleton).isOpen_compl
      have ht'_mem : t ∈ Ut' := ⟨ht_mem, by simp [ht]⟩
      let Wc : Set PinchedCircle :=
        {z | ∀ q : PUnit × unitInterval, Quot.mk (PinchedRel PUnit) q = z → q.2 ∈ Ut'}
      have hWc_open : IsOpen Wc := by
        rw [isOpen_coinduced]
        have heq : (Quot.mk (PinchedRel PUnit)) ⁻¹' Wc = Set.univ ×ˢ Ut' := by
          ext ⟨u, s⟩
          simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, true_and, Wc]
          constructor
          · intro h; exact h (u, s) rfl
          · intro hs ⟨u', s'⟩ hq
            have hs_not : ¬(s = 0 ∨ s = 1) := by
              intro h01
              exact hs.2 (by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h01)
            have heq' := pinched_mk_eq_of_open hs_not hq.symm
            have hss : s = s' := congrArg Prod.snd heq'
            rw [← hss]; exact hs
        rw [heq]
        exact isOpen_univ.prod hUt'_open
      have hc_mem : Quot.mk (PinchedRel PUnit) (PUnit.unit, t) ∈ Wc := by
        intro ⟨u', s'⟩ hq
        have heq' := pinched_mk_eq_of_open ht hq.symm
        have hss : t = s' := congrArg Prod.snd heq'
        rw [← hss]; exact ht'_mem
      refine Filter.mem_of_superset
        (Filter.prod_mem_prod (hUx.mem_nhds hx) (hWc_open.mem_nhds hc_mem)) ?_
      intro ⟨x', c'⟩ ⟨hx', hc'⟩
      refine Quot.inductionOn c' (fun q hq => ?_) hc'
      exact hVU (hsub ⟨hx', (hq q rfl).1⟩)

def CircleH2ZeroStatement : Prop :=
  Subsingleton (SingCohomology PinchedCircle 2)

def PinchedProdInjStatement : Prop :=
  ∀ {X : Type} [TopologicalSpace X], Nonempty X →
    ∀ (m : ℕ), 2 ≤ m → Function.Injective (cohomologyMap (pinchedFromProd X) m)

end HopfInvariantOne.Specs.SuspensionV2StabAux
