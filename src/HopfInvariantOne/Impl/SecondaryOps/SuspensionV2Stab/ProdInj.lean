import HopfInvariantOne.Specs.SuspensionV2StabAux
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SuspensionV2StabAux
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho

section Helpers

private lemma relToAbsMap_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (n : ℕ) :
    (cohomologyMap f n).comp (relToAbsMap Y B n) =
      (relToAbsMap X A n).comp (relCohomologyMap f hf n) := by
  cases n with
  | zero =>
    apply LinearMap.ext; intro φ
    apply Subtype.ext; ext σ
    rfl
  | succ n =>
    apply Submodule.linearMap_qext
    apply LinearMap.ext; intro φ
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1

private noncomputable def shrinkVal (s t : unitInterval) : unitInterval :=
  ⟨(1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * max 0 (min 1 (2 * (t : ℝ) - 1 / 2)), by
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    set α : ℝ := max 0 (min 1 (2 * (t : ℝ) - 1 / 2))
    have hα0 : 0 ≤ α := le_max_left _ _
    have hα1 : α ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    constructor <;> nlinarith⟩

private lemma continuous_shrinkVal : Continuous (fun p : unitInterval × unitInterval => shrinkVal p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  have hs : Continuous (fun p : unitInterval × unitInterval => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun p : unitInterval × unitInterval => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hα : Continuous (fun p : unitInterval × unitInterval =>
      max (0 : ℝ) (min 1 (2 * (p.2 : ℝ) - 1 / 2))) :=
    continuous_const.max (continuous_const.min ((continuous_const.mul ht).sub continuous_const))
  exact ((continuous_const.sub hs).mul ht).add (hs.mul hα)

private lemma shrinkVal_zero_right (s : unitInterval) : shrinkVal s 0 = 0 := by
  apply Subtype.ext
  change (1 - (s : ℝ)) * 0 + (s : ℝ) * max 0 (min 1 (2 * 0 - 1 / 2)) = 0
  have : max (0 : ℝ) (min 1 (2 * 0 - 1 / 2)) = 0 := by norm_num
  rw [this]; ring

private lemma shrinkVal_one_right (s : unitInterval) : shrinkVal s 1 = 1 := by
  apply Subtype.ext
  change (1 - (s : ℝ)) * 1 + (s : ℝ) * max 0 (min 1 (2 * 1 - 1 / 2)) = 1
  have : max (0 : ℝ) (min 1 (2 * 1 - 1 / 2)) = 1 := by norm_num
  rw [this]; ring

private lemma shrinkVal_zero_left (t : unitInterval) : shrinkVal 0 t = t := by
  apply Subtype.ext
  change (1 - 0) * (t : ℝ) + 0 * _ = (t : ℝ)
  ring

private lemma shrinkVal_le_quarter {s t : unitInterval} (ht : (t : ℝ) ≤ 1 / 4) :
    (shrinkVal s t : ℝ) ≤ 1 / 4 := by
  change (1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * max 0 (min 1 (2 * (t : ℝ) - 1 / 2)) ≤ 1 / 4
  have hα : max (0 : ℝ) (min 1 (2 * (t : ℝ) - 1 / 2)) = 0 := by
    apply max_eq_left
    exact le_trans (min_le_right _ _) (by linarith)
  rw [hα]
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  nlinarith

private lemma shrinkVal_ge_three_quarters {s t : unitInterval} (ht : (3 / 4 : ℝ) ≤ t) :
    (3 / 4 : ℝ) ≤ (shrinkVal s t : ℝ) := by
  change (3 / 4 : ℝ) ≤ (1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * max 0 (min 1 (2 * (t : ℝ) - 1 / 2))
  have hα : max (0 : ℝ) (min 1 (2 * (t : ℝ) - 1 / 2)) = 1 := by
    have hmin : min (1 : ℝ) (2 * (t : ℝ) - 1 / 2) = 1 := min_eq_left (by linarith)
    rw [hmin]; norm_num
  rw [hα]
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  nlinarith

private lemma shrinkVal_one_left_le {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 4) :
    shrinkVal 1 t = 0 := by
  apply Subtype.ext
  change (1 - 1) * (t : ℝ) + 1 * max 0 (min 1 (2 * (t : ℝ) - 1 / 2)) = 0
  have hα : max (0 : ℝ) (min 1 (2 * (t : ℝ) - 1 / 2)) = 0 :=
    max_eq_left (le_trans (min_le_right _ _) (by linarith))
  rw [hα]; ring

private lemma shrinkVal_one_left_ge {t : unitInterval} (ht : (3 / 4 : ℝ) ≤ t) :
    shrinkVal 1 t = 1 := by
  apply Subtype.ext
  change (1 - 1) * (t : ℝ) + 1 * max 0 (min 1 (2 * (t : ℝ) - 1 / 2)) = 1
  have hα : max (0 : ℝ) (min 1 (2 * (t : ℝ) - 1 / 2)) = 1 := by
    rw [min_eq_left (by linarith)]; norm_num
  rw [hα]; ring

/-- Collar subsets of `PinchedSusp X`. -/
private def collarA (X : Type) [TopologicalSpace X] : Set (PinchedSusp X) :=
  { y | ∀ p : X × unitInterval, Quot.mk (PinchedRel X) p = y →
    (p.2 : ℝ) ≤ 1 / 4 ∨ (3 / 4 : ℝ) ≤ p.2 }

private def collarU (X : Type) [TopologicalSpace X] : Set (PinchedSusp X) :=
  { y | ∀ p : X × unitInterval, Quot.mk (PinchedRel X) p = y →
    (p.2 : ℝ) < 1 / 8 ∨ (7 / 8 : ℝ) < p.2 }

private lemma mem_collarA_mk {X : Type} [TopologicalSpace X] (x : X) (t : unitInterval) :
    Quot.mk (PinchedRel X) (x, t) ∈ collarA X ↔ (t : ℝ) ≤ 1 / 4 ∨ (3 / 4 : ℝ) ≤ t := by
  constructor
  · intro h; exact h (x, t) rfl
  · intro ht ⟨x', t'⟩ hq
    by_cases h01 : t' = 0 ∨ t' = 1
    · rcases h01 with rfl | rfl
      · left; norm_num
      · right; norm_num
    · have heq := pinched_mk_eq_of_open h01 hq
      have htt : t' = t := congrArg Prod.snd heq
      rw [htt]; exact ht

private lemma mem_collarU_mk {X : Type} [TopologicalSpace X] (x : X) (t : unitInterval) :
    Quot.mk (PinchedRel X) (x, t) ∈ collarU X ↔ (t : ℝ) < 1 / 8 ∨ (7 / 8 : ℝ) < t := by
  constructor
  · intro h; exact h (x, t) rfl
  · intro ht ⟨x', t'⟩ hq
    by_cases h01 : t' = 0 ∨ t' = 1
    · rcases h01 with rfl | rfl
      · left; norm_num
      · right; norm_num
    · have heq := pinched_mk_eq_of_open h01 hq
      have htt : t' = t := congrArg Prod.snd heq
      rw [htt]; exact ht

private lemma closure_collarU_subset_interior_collarA (X : Type) [TopologicalSpace X] :
    closure (collarU X) ⊆ interior (collarA X) := by
  let K : Set (PinchedSusp X) :=
    { y | ∀ p : X × unitInterval, Quot.mk (PinchedRel X) p = y →
      (p.2 : ℝ) ≤ 1 / 8 ∨ (7 / 8 : ℝ) ≤ p.2 }
  let O : Set (PinchedSusp X) :=
    { y | ∀ p : X × unitInterval, Quot.mk (PinchedRel X) p = y →
      (p.2 : ℝ) < 1 / 4 ∨ (3 / 4 : ℝ) < p.2 }
  have hK_closed : IsClosed K := by
    rw [isClosed_coinduced]
    have hpre : Quot.mk (PinchedRel X) ⁻¹' K =
        Set.univ ×ˢ { t : unitInterval | (t : ℝ) ≤ 1 / 8 ∨ (7 / 8 : ℝ) ≤ t } := by
      ext ⟨x, t⟩
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, true_and, K]
      constructor
      · intro h; exact h (x, t) rfl
      · intro ht ⟨x', t'⟩ hq
        by_cases h01 : t' = 0 ∨ t' = 1
        · rcases h01 with rfl | rfl
          · left; norm_num
          · right; norm_num
        · have htt : t' = t := congrArg Prod.snd (pinched_mk_eq_of_open h01 hq)
          rw [htt]; exact ht
    rw [hpre]
    exact isClosed_univ.prod
      ((isClosed_le continuous_subtype_val continuous_const).union
        (isClosed_le continuous_const continuous_subtype_val))
  have hO_open : IsOpen O := by
    rw [isOpen_coinduced]
    have hpre : Quot.mk (PinchedRel X) ⁻¹' O =
        Set.univ ×ˢ { t : unitInterval | (t : ℝ) < 1 / 4 ∨ (3 / 4 : ℝ) < t } := by
      ext ⟨x, t⟩
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, true_and, O]
      constructor
      · intro h; exact h (x, t) rfl
      · intro ht ⟨x', t'⟩ hq
        by_cases h01 : t' = 0 ∨ t' = 1
        · rcases h01 with rfl | rfl
          · left; norm_num
          · right; norm_num
        · have htt : t' = t := congrArg Prod.snd (pinched_mk_eq_of_open h01 hq)
          rw [htt]; exact ht
    rw [hpre]
    exact isOpen_univ.prod
      ((isOpen_lt continuous_subtype_val continuous_const).union
        (isOpen_lt continuous_const continuous_subtype_val))
  have hUK : collarU X ⊆ K := by
    intro y hy p hp
    rcases hy p hp with h | h
    · left; linarith
    · right; linarith
  have hKO : K ⊆ O := by
    intro y hy p hp
    rcases hy p hp with h | h
    · left; linarith
    · right; linarith
  have hOA : O ⊆ collarA X := by
    intro y hy p hp
    rcases hy p hp with h | h
    · left; linarith
    · right; linarith
  exact (closure_minimal hUK hK_closed).trans (hKO.trans (interior_maximal hOA hO_open))

/-- Global homotopy on `PinchedSusp X` that shrinks `collarA X` to the pole. -/
private noncomputable def shrinkSusp (X : Type) [TopologicalSpace X] :
    C(unitInterval × PinchedSusp X, PinchedSusp X) where
  toFun := fun p =>
    Quot.lift
      (fun q : X × unitInterval => Quot.mk (PinchedRel X) (q.1, shrinkVal p.1 q.2))
      (by
        intro a b h
        cases h with
        | pole x₁ x₂ t₁ t₂ h₁ h₂ =>
          have hs1 : shrinkVal p.1 t₁ = 0 ∨ shrinkVal p.1 t₁ = 1 := by
            rcases h₁ with rfl | rfl
            · exact Or.inl (shrinkVal_zero_right p.1)
            · exact Or.inr (shrinkVal_one_right p.1)
          have hs2 : shrinkVal p.1 t₂ = 0 ∨ shrinkVal p.1 t₂ = 1 := by
            rcases h₂ with rfl | rfl
            · exact Or.inl (shrinkVal_zero_right p.1)
            · exact Or.inr (shrinkVal_one_right p.1)
          exact Quot.sound (PinchedRel.pole x₁ x₂ _ _ hs1 hs2))
      p.2
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro ⟨s, y⟩
    refine Quot.inductionOn y ?_
    intro ⟨x, t⟩
    rw [ContinuousAt, nhds_prod_eq]
    intro U hU
    rw [Filter.mem_map]
    rw [mem_nhds_iff] at hU
    rcases hU with ⟨V, hVU, hVopen, hsyV⟩
    let F : unitInterval × (X × unitInterval) → X × unitInterval :=
      fun p => (p.2.1, shrinkVal p.1 p.2.2)
    have hF_cont : Continuous F :=
      (continuous_fst.comp continuous_snd).prod_mk
        (continuous_shrinkVal.comp (continuous_fst.prod_mk (continuous_snd.comp continuous_snd)))
    have hpre_open : IsOpen (F ⁻¹' (Quot.mk (PinchedRel X) ⁻¹' V)) :=
      (hVopen.preimage continuous_quot_mk).preimage hF_cont
    by_cases ht : t = 0 ∨ t = 1
    · have hpoleV : ∀ x' : X, ∀ t' : unitInterval, (t' = 0 ∨ t' = 1) →
          Quot.mk (PinchedRel X) (x', t') ∈ V := by
        intro x' t' ht'
        have hst : shrinkVal s t = 0 ∨ shrinkVal s t = 1 := by
          rcases ht with rfl | rfl
          · exact Or.inl (shrinkVal_zero_right s)
          · exact Or.inr (shrinkVal_one_right s)
        have heq : Quot.mk (PinchedRel X) (x', t') = Quot.mk (PinchedRel X) (x, shrinkVal s t) :=
          Quot.sound (PinchedRel.pole x' x t' (shrinkVal s t) ht' hst)
        rw [heq]; exact hsyV
      have htube : ∀ x' : X, ∀ t' : unitInterval, (t' = 0 ∨ t' = 1) →
          ∃ W : Set (X × unitInterval), IsOpen W ∧ (x', t') ∈ W ∧
            (Set.univ : Set unitInterval) ×ˢ W ⊆ F ⁻¹' (Quot.mk (PinchedRel X) ⁻¹' V) := by
        intro x' t' ht'
        have hsub : (Set.univ : Set unitInterval) ×ˢ ({(x', t')} : Set (X × unitInterval)) ⊆
            F ⁻¹' (Quot.mk (PinchedRel X) ⁻¹' V) := by
          rintro ⟨s', ⟨x'', t''⟩⟩ ⟨_, hmem⟩
          have heq : (x'', t'') = (x', t') := Set.mem_singleton_iff.mp hmem
          cases heq
          change Quot.mk (PinchedRel X) (x', shrinkVal s' t') ∈ V
          rcases ht' with rfl | rfl
          · rw [shrinkVal_zero_right]; exact hpoleV x' 0 (Or.inl rfl)
          · rw [shrinkVal_one_right]; exact hpoleV x' 1 (Or.inr rfl)
        rcases generalized_tube_lemma isCompact_univ isCompact_singleton hpre_open hsub with
          ⟨U1, W, _, hWopen, hU1, hWmem, hUW⟩
        refine ⟨W, hWopen, Set.singleton_subset_iff.mp hWmem, ?_⟩
        intro p hp
        exact hUW ⟨hU1 (Set.mem_univ p.1), hp.2⟩
      choose W0 hW0_open hW0_mem hW0_sub using fun x' : X => htube x' 0 (Or.inl rfl)
      choose W1 hW1_open hW1_mem hW1_sub using fun x' : X => htube x' 1 (Or.inr rfl)
      let Wpre : Set (X × unitInterval) := (⋃ x' : X, W0 x') ∪ (⋃ x' : X, W1 x')
      have hWpre_open : IsOpen Wpre :=
        (isOpen_iUnion hW0_open).union (isOpen_iUnion hW1_open)
      have hWpre_pole : ∀ x' : X, ∀ t' : unitInterval, (t' = 0 ∨ t' = 1) → (x', t') ∈ Wpre := by
        intro x' t' ht'
        rcases ht' with rfl | rfl
        · exact Or.inl (Set.mem_iUnion.mpr ⟨x', hW0_mem x'⟩)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨x', hW1_mem x'⟩)
      let WY : Set (PinchedSusp X) :=
        { z | ∀ q : X × unitInterval, Quot.mk (PinchedRel X) q = z → q ∈ Wpre }
      have hWY_open : IsOpen WY := by
        rw [isOpen_coinduced]
        have heq : Quot.mk (PinchedRel X) ⁻¹' WY = Wpre := by
          ext ⟨x', t'⟩
          simp only [Set.mem_preimage, Set.mem_setOf_eq, WY]
          constructor
          · intro h; exact h (x', t') rfl
          · intro hmem ⟨x'', t''⟩ hq
            by_cases h01 : t'' = 0 ∨ t'' = 1
            · exact hWpre_pole x'' t'' h01
            · have heq' := pinched_mk_eq_of_open h01 hq
              rw [heq']; exact hmem
        rw [heq]; exact hWpre_open
      have hy_mem : Quot.mk (PinchedRel X) (x, t) ∈ WY := by
        intro ⟨x', t'⟩ hq
        have h01 : t' = 0 ∨ t' = 1 :=
          (pinchedRel_pole_iff (Quot.eqvGen_exact hq)).mpr ht
        exact hWpre_pole x' t' h01
      refine Filter.mem_of_superset
        (Filter.prod_mem_prod Filter.univ_mem (hWY_open.mem_nhds hy_mem)) ?_
      intro ⟨s', y'⟩ ⟨_, hy'⟩
      refine Quot.inductionOn y' (fun q hq => ?_) hy'
      have hqmem : q ∈ Wpre := hq q rfl
      rcases hqmem with h0 | h1
      · rcases Set.mem_iUnion.mp h0 with ⟨x', hx'⟩
        exact hVU (hW0_sub x' (show (s', q) ∈ (Set.univ : Set unitInterval) ×ˢ W0 x' from ⟨Set.mem_univ s', hx'⟩))
      · rcases Set.mem_iUnion.mp h1 with ⟨x', hx'⟩
        exact hVU (hW1_sub x' (show (s', q) ∈ (Set.univ : Set unitInterval) ×ˢ W1 x' from ⟨Set.mem_univ s', hx'⟩))
    · rw [isOpen_prod_iff] at hpre_open
      rcases hpre_open s (x, t) hsyV with ⟨Us, Wxt, hUs, hWxt, hs_mem, hxt_mem, hsub⟩
      let Wxt' := Wxt ∩ (Set.univ ×ˢ ({0, 1} : Set unitInterval)ᶜ)
      have hWxt'_open : IsOpen Wxt' :=
        hWxt.inter (isOpen_univ.prod (isClosed_singleton.union isClosed_singleton).isOpen_compl)
      have hxt'_mem : (x, t) ∈ Wxt' := ⟨hxt_mem, ⟨trivial, by simp [ht]⟩⟩
      let WY : Set (PinchedSusp X) :=
        { z | ∀ q : X × unitInterval, Quot.mk (PinchedRel X) q = z → q ∈ Wxt' }
      have hWY_open : IsOpen WY := by
        rw [isOpen_coinduced]
        have heq : Quot.mk (PinchedRel X) ⁻¹' WY = Wxt' := by
          ext ⟨x', t'⟩
          simp only [Set.mem_preimage, Set.mem_setOf_eq, WY]
          constructor
          · intro h; exact h (x', t') rfl
          · intro hmem ⟨x'', t''⟩ hq
            have ht'_not : ¬(t' = 0 ∨ t' = 1) := by
              intro h01
              exact hmem.2.2 (by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h01)
            have heq' := pinched_mk_eq_of_open ht'_not hq.symm
            rw [← heq']; exact hmem
        rw [heq]; exact hWxt'_open
      have hy_mem : Quot.mk (PinchedRel X) (x, t) ∈ WY := by
        intro q hq
        have heq' := pinched_mk_eq_of_open ht hq.symm
        rw [← heq']; exact hxt'_mem
      refine Filter.mem_of_superset
        (Filter.prod_mem_prod (hUs.mem_nhds hs_mem) (hWY_open.mem_nhds hy_mem)) ?_
      intro ⟨s', y'⟩ ⟨hs', hy'⟩
      refine Quot.inductionOn y' (fun q hq => ?_) hy'
      exact hVU (hsub (show (s', q) ∈ Us ×ˢ Wxt from ⟨hs', (hq q rfl).1⟩))

private lemma shrinkSusp_mem_collarA {X : Type} [TopologicalSpace X]
    (s : unitInterval) {y : PinchedSusp X} (hy : y ∈ collarA X) :
    shrinkSusp X (s, y) ∈ collarA X := by
  refine Quot.inductionOn y (fun ⟨x, t⟩ ht => ?_) hy
  rw [mem_collarA_mk] at ht
  change Quot.mk (PinchedRel X) (x, shrinkVal s t) ∈ collarA X
  rw [mem_collarA_mk]
  rcases ht with h | h
  · exact Or.inl (shrinkVal_le_quarter h)
  · exact Or.inr (shrinkVal_ge_three_quarters h)

private lemma shrinkSusp_zero {X : Type} [TopologicalSpace X] (y : PinchedSusp X) :
    shrinkSusp X (0, y) = y := by
  refine Quot.inductionOn y fun ⟨x, t⟩ => ?_
  change Quot.mk (PinchedRel X) (x, shrinkVal 0 t) = Quot.mk (PinchedRel X) (x, t)
  rw [shrinkVal_zero_left]

private lemma shrinkSusp_one_of_collarA {X : Type} [TopologicalSpace X]
    (x₀ : X) {y : PinchedSusp X} (hy : y ∈ collarA X) :
    shrinkSusp X (1, y) = Quot.mk (PinchedRel X) (x₀, 0) := by
  refine Quot.inductionOn y (fun ⟨x, t⟩ ht => ?_) hy
  rw [mem_collarA_mk] at ht
  change Quot.mk (PinchedRel X) (x, shrinkVal 1 t) = Quot.mk (PinchedRel X) (x₀, 0)
  rcases ht with h | h
  · rw [shrinkVal_one_left_le h]
    exact Quot.sound (PinchedRel.pole x x₀ 0 0 (Or.inl rfl) (Or.inl rfl))
  · rw [shrinkVal_one_left_ge h]
    exact Quot.sound (PinchedRel.pole x x₀ 1 0 (Or.inr rfl) (Or.inl rfl))

private lemma subsingleton_cohomology_collarA_succ {X : Type} [TopologicalSpace X]
    (x₀ : X) (k : ℕ) :
    Subsingleton (SingCohomology ↑(collarA X) (k + 1)) := by
  let pole : ↑(collarA X) := ⟨Quot.mk (PinchedRel X) (x₀, 0),
    (mem_collarA_mk x₀ 0).mpr (Or.inl (by norm_num))⟩
  let toPt : C(↑(collarA X), PUnit.{1}) := ContinuousMap.const _ PUnit.unit
  let fromPt : C(PUnit.{1}, ↑(collarA X)) := ContinuousMap.const _ pole
  have hcomp_id : ContinuousMap.Homotopy (fromPt.comp toPt) (ContinuousMap.id ↑(collarA X)) :=
    (ContinuousMap.Homotopy.mk
      ⟨fun p : unitInterval × ↑(collarA X) =>
        ⟨shrinkSusp X (p.1, p.2.1), shrinkSusp_mem_collarA p.1 p.2.2⟩,
       Continuous.subtype_mk
        ((shrinkSusp X).continuous.comp (continuous_fst.prod_mk (continuous_subtype_val.comp continuous_snd))) _⟩
      (fun a => Subtype.ext (shrinkSusp_zero a.1))
      (fun a => Subtype.ext (shrinkSusp_one_of_collarA x₀ a.2))).symm
  haveI : Subsingleton (SingCohomology PUnit.{1} (k + 1)) :=
    subsingleton_singCohomology_punit_succ k
  constructor
  intro u v
  have hmap : ∀ z : SingCohomology ↑(collarA X) (k + 1),
      cohomologyMap toPt (k + 1) (cohomologyMap fromPt (k + 1) z) = z := by
    intro z
    have hc := congrArg (fun φ => φ z) (cohomologyMap_comp fromPt toPt (k + 1))
    simp only [LinearMap.comp_apply] at hc
    rw [← hc, homotopy_invariance hcomp_id (k + 1), cohomologyMap_id]
    rfl
  rw [← hmap u, ← hmap v]
  exact congrArg (cohomologyMap toPt (k + 1)) (Subsingleton.elim _ _)

private lemma not_pole_of_not_mem_collarU {X : Type} [TopologicalSpace X]
    {x : X} {t : unitInterval} (h : Quot.mk (PinchedRel X) (x, t) ∉ collarU X) :
    ¬(t = 0 ∨ t = 1) := by
  intro h01
  apply h
  rw [mem_collarU_mk]
  rcases h01 with rfl | rfl
  · left; norm_num
  · right; norm_num

/-- Inverse of `pinchedFromProd X` on the excised complement `(collarU X)ᶜ`. -/
private noncomputable def unpinchExc (X : Type) [TopologicalSpace X] :
    C(↑((collarU X)ᶜ), ↑(((Set.univ : Set X) ×ˢ collarU PUnit)ᶜ)) where
  toFun := fun y =>
    let p := Classical.choose (Quot.exists_rep y.1)
    have hp : Quot.mk (PinchedRel X) p = y.1 := Classical.choose_spec (Quot.exists_rep y.1)
    ⟨(p.1, Quot.mk (PinchedRel PUnit) (PUnit.unit, p.2)), by
      intro hmem
      have hU : Quot.mk (PinchedRel PUnit) (PUnit.unit, p.2) ∈ collarU PUnit := hmem.2
      rw [mem_collarU_mk] at hU
      have hyU : y.1 ∈ collarU X := by
        rw [← hp, mem_collarU_mk]
        exact hU
      exact y.2 hyU⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro y
    let p0 := Classical.choose (Quot.exists_rep y.1)
    have hp0 : Quot.mk (PinchedRel X) p0 = y.1 := Classical.choose_spec (Quot.exists_rep y.1)
    have hp0_open : ¬(p0.2 = 0 ∨ p0.2 = 1) :=
      not_pole_of_not_mem_collarU (by rw [hp0]; exact y.2)
    rw [ContinuousAt]
    intro U hU
    rw [Filter.mem_map]
    rw [mem_nhds_iff] at hU
    rcases hU with ⟨V, hVU, hVopen, hyV⟩
    rw [isOpen_prod_iff] at hVopen
    rcases hVopen p0.1 (Quot.mk (PinchedRel PUnit) (PUnit.unit, p0.2)) hyV with
      ⟨Ux, Uc, hUx, hUc, hx0, hc0, hsub⟩
    have hpre_c : IsOpen (Quot.mk (PinchedRel PUnit) ⁻¹' Uc) := hUc.preimage continuous_quot_mk
    rw [isOpen_prod_iff] at hpre_c
    rcases hpre_c PUnit.unit p0.2 hc0 with ⟨Uu, Ut, _, hUt, hu0, ht0, hsub_c⟩
    let Ut' := Ut ∩ ({0, 1} : Set unitInterval)ᶜ
    have hUt'_open : IsOpen Ut' :=
      hUt.inter (isClosed_singleton.union isClosed_singleton).isOpen_compl
    have ht0' : p0.2 ∈ Ut' := ⟨ht0, by simp [hp0_open]⟩
    let WY : Set (PinchedSusp X) :=
      { z | ∀ q : X × unitInterval, Quot.mk (PinchedRel X) q = z → q ∈ Ux ×ˢ Ut' }
    have hWY_open : IsOpen WY := by
      rw [isOpen_coinduced]
      have heq : Quot.mk (PinchedRel X) ⁻¹' WY = Ux ×ˢ Ut' := by
        ext ⟨x', t'⟩
        simp only [Set.mem_preimage, Set.mem_setOf_eq, WY]
        constructor
        · intro h; exact h (x', t') rfl
        · intro hmem ⟨x'', t''⟩ hq
          have ht'_not : ¬(t' = 0 ∨ t' = 1) := by
            intro h01
            exact hmem.2.2 (by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h01)
          have heq' := pinched_mk_eq_of_open ht'_not hq.symm
          rw [← heq']; exact hmem
      rw [heq]; exact hUx.prod hUt'_open
    have hy_mem : y.1 ∈ WY := by
      intro q hq
      have heq' := pinched_mk_eq_of_open hp0_open (hp0.trans hq.symm)
      rw [← heq']; exact ⟨hx0, ht0'⟩
    have hnhds : (Subtype.val : ↑((collarU X)ᶜ) → PinchedSusp X) ⁻¹' WY ∈ nhds y :=
      (hWY_open.preimage continuous_subtype_val).mem_nhds hy_mem
    refine Filter.mem_of_superset hnhds ?_
    intro y' hy'
    let q := Classical.choose (Quot.exists_rep y'.1)
    have hq : Quot.mk (PinchedRel X) q = y'.1 := Classical.choose_spec (Quot.exists_rep y'.1)
    have hq_mem : q ∈ Ux ×ˢ Ut' := hy' q hq
    exact hVU (hsub ⟨hq_mem.1, hsub_c ⟨hu0, hq_mem.2.1⟩⟩)

private lemma unpinchExc_mk {X : Type} [TopologicalSpace X]
    (x : X) (t : unitInterval) (h : Quot.mk (PinchedRel X) (x, t) ∉ collarU X) :
    (unpinchExc X ⟨Quot.mk (PinchedRel X) (x, t), h⟩).1 =
      (x, Quot.mk (PinchedRel PUnit) (PUnit.unit, t)) := by
  dsimp [unpinchExc]
  set p := Classical.choose (Quot.exists_rep (Quot.mk (PinchedRel X) (x, t)))
  have hp : Quot.mk (PinchedRel X) p = Quot.mk (PinchedRel X) (x, t) :=
    Classical.choose_spec (Quot.exists_rep (Quot.mk (PinchedRel X) (x, t)))
  have hopen : ¬(t = 0 ∨ t = 1) := not_pole_of_not_mem_collarU h
  have heq : (x, t) = p := pinched_mk_eq_of_open hopen hp.symm
  rw [← heq]

private lemma pinchExc_mem {X : Type} [TopologicalSpace X]
    (p : X × PinchedCircle) (hz : p ∉ (Set.univ : Set X) ×ˢ collarU PUnit) :
    pinchedFromProd X p ∉ collarU X := by
  rcases p with ⟨x, c⟩
  refine Quot.inductionOn c (fun ⟨_, t⟩ hz' => ?_) hz
  change Quot.mk (PinchedRel X) (x, t) ∉ collarU X
  rw [mem_collarU_mk]
  intro hU
  apply hz'
  exact ⟨trivial, (mem_collarU_mk PUnit.unit t).mpr hU⟩

/-- Restriction of `pinchedFromProd X` to the excised complements. -/
private noncomputable def pinchExc (X : Type) [TopologicalSpace X] :
    C(↑(((Set.univ : Set X) ×ˢ collarU PUnit)ᶜ), ↑((collarU X)ᶜ)) where
  toFun := fun z => ⟨pinchedFromProd X z.1, pinchExc_mem z.1 z.2⟩
  continuous_toFun :=
    ((pinchedFromProd X).continuous.comp continuous_subtype_val).subtype_mk
      (fun z => pinchExc_mem z.1 z.2)

private lemma pinchExc_comp_unpinchExc (X : Type) [TopologicalSpace X] :
    (pinchExc X).comp (unpinchExc X) = ContinuousMap.id _ := by
  ext y
  rcases y with ⟨y0, hy0⟩
  refine Quot.inductionOn y0 (fun ⟨x, t⟩ hy => ?_) hy0
  change (pinchExc X (unpinchExc X ⟨Quot.mk (PinchedRel X) (x, t), hy⟩)).1 =
    Quot.mk (PinchedRel X) (x, t)
  simp only [pinchExc, ContinuousMap.coe_mk]
  rw [unpinchExc_mk x t hy]
  rfl

private lemma unpinchExc_comp_pinchExc (X : Type) [TopologicalSpace X] :
    (unpinchExc X).comp (pinchExc X) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  rcases z with ⟨⟨x, c⟩, hz⟩
  refine Quot.inductionOn c (fun ⟨u, t⟩ hz' => ?_) hz
  change (unpinchExc X (pinchExc X ⟨(x, Quot.mk (PinchedRel PUnit) (u, t)), hz'⟩)).1 =
    (x, Quot.mk (PinchedRel PUnit) (u, t))
  cases u
  have hy : Quot.mk (PinchedRel X) (x, t) ∉ collarU X := (pinchExc X ⟨(x, Quot.mk (PinchedRel PUnit) (PUnit.unit, t)), hz'⟩).2
  simpa [pinchExc] using unpinchExc_mk x t hy

end Helpers

theorem pinchedFromProd_injective : PinchedProdInjStatement := by
  intro X _ hX m hm
  let x₀ : X := Classical.choice hX
  let Y := PinchedSusp X
  let Z := X × PinchedCircle
  let f : C(Z, Y) := pinchedFromProd X
  let AY : Set Y := collarA X
  let UY : Set Y := collarU X
  let AC : Set PinchedCircle := collarA PUnit
  let UC : Set PinchedCircle := collarU PUnit
  let AZ : Set Z := Set.univ ×ˢ AC
  let UZ : Set Z := Set.univ ×ˢ UC
  have hf_maps : Set.MapsTo f AZ AY := by
    rintro ⟨x, c⟩ ⟨_, hc⟩
    refine Quot.inductionOn c (fun ⟨u, t⟩ hc' => ?_) hc
    cases u
    change Quot.mk (PinchedRel X) (x, t) ∈ collarA X
    rw [mem_collarA_mk]
    exact (mem_collarA_mk PUnit.unit t).mp hc'
  -- Step 1: Excision on Y and Z, plus homeomorphism of excised pairs -> f_rel^* is bijective.
  have hUY_AY : closure UY ⊆ interior AY := closure_collarU_subset_interior_collarA X
  have hUZ_AZ : closure UZ ⊆ interior AZ := by
    change closure (Set.univ ×ˢ UC) ⊆ interior (Set.univ ×ˢ AC)
    rw [closure_prod_eq, closure_univ, interior_prod_eq, interior_univ]
    exact Set.prod_mono Set.Subset.rfl (closure_collarU_subset_interior_collarA PUnit)
  have hexcY : Function.Bijective
      (relCohomologyMap (X := ↑(UYᶜ)) (Y := Y)
        (A := { y : ↑(UYᶜ) | (y : Y) ∈ AY }) (B := AY)
        (subtypeIncl (UYᶜ)) (fun _ hy => hy) m) :=
    excision UY AY hUY_AY m
  have hexcZ : Function.Bijective
      (relCohomologyMap (X := ↑(UZᶜ)) (Y := Z)
        (A := { z : ↑(UZᶜ) | (z : Z) ∈ AZ }) (B := AZ)
        (subtypeIncl (UZᶜ)) (fun _ hz => hz) m) :=
    excision UZ AZ hUZ_AZ m
  have hpinch_maps : Set.MapsTo (pinchExc X)
      { z : ↑(UZᶜ) | (z : Z) ∈ AZ } { y : ↑(UYᶜ) | (y : Y) ∈ AY } := by
    intro z hz
    exact hf_maps hz
  have hunpinch_maps : Set.MapsTo (unpinchExc X)
      { y : ↑(UYᶜ) | (y : Y) ∈ AY } { z : ↑(UZᶜ) | (z : Z) ∈ AZ } := by
    rintro ⟨y0, hy0⟩ hyA
    refine Quot.inductionOn y0 (fun ⟨x, t⟩ hy0' hyA' => ?_) hy0 hyA
    change (unpinchExc X ⟨Quot.mk (PinchedRel X) (x, t), hy0'⟩).1 ∈ AZ
    rw [unpinchExc_mk x t hy0']
    exact ⟨trivial, (mem_collarA_mk PUnit.unit t).mpr ((mem_collarA_mk x t).mp hyA')⟩
  have hpinch_bij : Function.Bijective (relCohomologyMap (pinchExc X) hpinch_maps m) := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have hcomp := congrArg (fun φ => φ a)
        (relCohomologyMap_comp (pinchExc X) hpinch_maps (unpinchExc X) hunpinch_maps m)
      have hcomp' := congrArg (fun φ => φ b)
        (relCohomologyMap_comp (pinchExc X) hpinch_maps (unpinchExc X) hunpinch_maps m)
      simp only [LinearMap.comp_apply] at hcomp hcomp'
      have hid := relCohomologyMap_id (X := ↑(UYᶜ)) { y : ↑(UYᶜ) | (y : Y) ∈ AY } m
      have ha : relCohomologyMap (unpinchExc X) hunpinch_maps m
          (relCohomologyMap (pinchExc X) hpinch_maps m a) = a := by
        rw [← hcomp]
        have heq : (pinchExc X).comp (unpinchExc X) = ContinuousMap.id _ :=
          pinchExc_comp_unpinchExc X
        revert hcomp
        generalize hmaps : hpinch_maps.comp hunpinch_maps = hm'
        intro _
        rw [show relCohomologyMap ((pinchExc X).comp (unpinchExc X)) hm' m =
            relCohomologyMap (ContinuousMap.id _) (fun _ hx => hx) m by
          congr 1]
        rw [hid]; rfl
      have hb : relCohomologyMap (unpinchExc X) hunpinch_maps m
          (relCohomologyMap (pinchExc X) hpinch_maps m b) = b := by
        rw [← hcomp']
        generalize hmaps : hpinch_maps.comp hunpinch_maps = hm'
        rw [show relCohomologyMap ((pinchExc X).comp (unpinchExc X)) hm' m =
            relCohomologyMap (ContinuousMap.id _) (fun _ hx => hx) m by
          congr 1; exact pinchExc_comp_unpinchExc X]
        rw [hid]; rfl
      rw [← ha, ← hb, hab]
    · intro b
      refine ⟨relCohomologyMap (unpinchExc X) hunpinch_maps m b, ?_⟩
      have hcomp := congrArg (fun φ => φ b)
        (relCohomologyMap_comp (unpinchExc X) hunpinch_maps (pinchExc X) hpinch_maps m)
      simp only [LinearMap.comp_apply] at hcomp
      rw [← hcomp]
      have hid := relCohomologyMap_id (X := ↑(UZᶜ)) { z : ↑(UZᶜ) | (z : Z) ∈ AZ } m
      have heq : (unpinchExc X).comp (pinchExc X) = ContinuousMap.id _ :=
        unpinchExc_comp_pinchExc X
      generalize hmaps : hunpinch_maps.comp hpinch_maps = hm'
      rw [show relCohomologyMap ((unpinchExc X).comp (pinchExc X)) hm' m =
          relCohomologyMap (ContinuousMap.id _) (fun _ hx => hx) m by
        congr 1]
      rw [hid]; rfl
  have hf_rel_inj : Function.Injective (relCohomologyMap f hf_maps m) := by
    have hcomm :
        (relCohomologyMap (X := ↑(UZᶜ)) (Y := Z)
          (A := { z : ↑(UZᶜ) | (z : Z) ∈ AZ }) (B := AZ)
          (subtypeIncl (UZᶜ)) (fun _ hz => hz) m).comp (relCohomologyMap f hf_maps m) =
        (relCohomologyMap (pinchExc X) hpinch_maps m).comp
          (relCohomologyMap (X := ↑(UYᶜ)) (Y := Y)
            (A := { y : ↑(UYᶜ) | (y : Y) ∈ AY }) (B := AY)
            (subtypeIncl (UYᶜ)) (fun _ hy => hy) m) := by
      rw [← relCohomologyMap_comp, ← relCohomologyMap_comp]
      congr 1
    intro a b hab
    have h1 : relCohomologyMap (pinchExc X) hpinch_maps m
        (relCohomologyMap (X := ↑(UYᶜ)) (Y := Y)
          (A := { y : ↑(UYᶜ) | (y : Y) ∈ AY }) (B := AY)
          (subtypeIncl (UYᶜ)) (fun _ hy => hy) m a) =
      relCohomologyMap (pinchExc X) hpinch_maps m
        (relCohomologyMap (X := ↑(UYᶜ)) (Y := Y)
          (A := { y : ↑(UYᶜ) | (y : Y) ∈ AY }) (B := AY)
          (subtypeIncl (UYᶜ)) (fun _ hy => hy) m b) := by
      have ha : relCohomologyMap (pinchExc X) hpinch_maps m
          (relCohomologyMap (X := ↑(UYᶜ)) (Y := Y)
            (A := { y : ↑(UYᶜ) | (y : Y) ∈ AY }) (B := AY)
            (subtypeIncl (UYᶜ)) (fun _ hy => hy) m a) =
        relCohomologyMap (X := ↑(UZᶜ)) (Y := Z)
          (A := { z : ↑(UZᶜ) | (z : Z) ∈ AZ }) (B := AZ)
          (subtypeIncl (UZᶜ)) (fun _ hz => hz) m (relCohomologyMap f hf_maps m a) :=
        (congrArg (fun φ => φ a) hcomm).symm
      have hb : relCohomologyMap (pinchExc X) hpinch_maps m
          (relCohomologyMap (X := ↑(UYᶜ)) (Y := Y)
            (A := { y : ↑(UYᶜ) | (y : Y) ∈ AY }) (B := AY)
            (subtypeIncl (UYᶜ)) (fun _ hy => hy) m b) =
        relCohomologyMap (X := ↑(UZᶜ)) (Y := Z)
          (A := { z : ↑(UZᶜ) | (z : Z) ∈ AZ }) (B := AZ)
          (subtypeIncl (UZᶜ)) (fun _ hz => hz) m (relCohomologyMap f hf_maps m b) :=
        (congrArg (fun φ => φ b) hcomm).symm
      rw [ha, hb, hab]
    exact hexcY.1 (hpinch_bij.1 h1)
  -- Step 2: Pair LES on (Y, AY) -> relToAbsMap Y AY m is surjective (since H^m(AY) = 0).
  obtain ⟨δ, hLES⟩ := long_exact_sequence_pair
  have hrelY_surj : Function.Surjective (relToAbsMap Y AY m) := by
    have hm1 : m = (m - 1) + 1 := by omega
    haveI : Subsingleton (SingCohomology ↑AY m) := by
      rw [hm1]; exact subsingleton_cohomology_collarA_succ x₀ (m - 1)
    have hker := (hLES Y AY).2 m
    intro y
    have hy_ker : y ∈ LinearMap.ker (cohomologyMap (subtypeIncl AY) m) := by
      rw [LinearMap.mem_ker]
      exact Subsingleton.elim _ _
    rw [← hker.1] at hy_ker
    exact hy_ker
  -- Step 3: Pair LES on (Z, AZ) -> relToAbsMap Z AZ m is injective (since AZ is a homotopy retract of Z).
  have hrelZ_inj : Function.Injective (relToAbsMap Z AZ m) := by
    let poleC : PinchedCircle := Quot.mk (PinchedRel PUnit) (PUnit.unit, 0)
    have hpoleC : poleC ∈ AC := (mem_collarA_mk PUnit.unit 0).mpr (Or.inl (by norm_num))
    let r : C(Z, ↑AZ) :=
      ⟨fun z => ⟨(z.1, poleC), ⟨trivial, hpoleC⟩⟩,
       Continuous.subtype_mk (continuous_fst.prod_mk continuous_const) _⟩
    have hr_hom : ContinuousMap.Homotopy (r.comp (subtypeIncl AZ)) (ContinuousMap.id ↑AZ) :=
      (ContinuousMap.Homotopy.mk
        ⟨fun p : unitInterval × ↑AZ =>
          ⟨(p.2.1.1, shrinkSusp PUnit (p.1, p.2.1.2)),
           ⟨trivial, shrinkSusp_mem_collarA p.1 p.2.2.2⟩⟩,
         Continuous.subtype_mk
          ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prod_mk
            ((shrinkSusp PUnit).continuous.comp
              (continuous_fst.prod_mk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))) _⟩
        (fun a => Subtype.ext (Prod.ext rfl (shrinkSusp_zero a.1.2)))
        (fun a => Subtype.ext (Prod.ext rfl (shrinkSusp_one_of_collarA PUnit.unit a.2.2)))).symm
    have hsurj_AZ : Function.Surjective (cohomologyMap (subtypeIncl AZ) (m - 1)) := by
      intro w
      refine ⟨cohomologyMap r (m - 1) w, ?_⟩
      have hc := congrArg (fun φ => φ w) (cohomologyMap_comp r (subtypeIncl AZ) (m - 1))
      simp only [LinearMap.comp_apply] at hc
      rw [← hc, homotopy_invariance hr_hom (m - 1), cohomologyMap_id]
      rfl
    have hker_eq : LinearMap.ker (relToAbsMap Z AZ m) = ⊥ := by
      have hm1 : (m - 1) + 1 = m := by omega
      have h1 := ((hLES Z AZ).2 (m - 1)).2.1
      have h2 := ((hLES Z AZ).2 (m - 1)).2.2
      rw [← hm1, ← h2]
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨w, rfl⟩
      rcases hsurj_AZ w with ⟨z, rfl⟩
      have hz : cohomologyMap (subtypeIncl AZ) (m - 1) z ∈ LinearMap.ker (δ Z AZ (m - 1)) := by
        rw [← h1]
        exact ⟨z, rfl⟩
      exact hz
    exact LinearMap.ker_eq_bot.mp hker_eq
  -- Step 4: Naturality square gives injectivity of cohomologyMap f m.
  intro a b hab
  rcases hrelY_surj a with ⟨a', rfl⟩
  rcases hrelY_surj b with ⟨b', rfl⟩
  have hnat := relToAbsMap_natural f hf_maps m
  have ha := congrArg (fun φ => φ a') hnat
  have hb := congrArg (fun φ => φ b') hnat
  simp only [LinearMap.comp_apply] at ha hb
  have hrel_eq : relToAbsMap Z AZ m (relCohomologyMap f hf_maps m a') =
      relToAbsMap Z AZ m (relCohomologyMap f hf_maps m b') := by
    rw [← ha, ← hb, hab]
  have h' : a' = b' := hf_rel_inj (hrelZ_inj hrel_eq)
  rw [h']

end HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab

