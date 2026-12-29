import HopfInvariantOne.Specs.CartanWordChains
import HopfInvariantOne.Specs.WordCoboundarySplit
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin

/-!
# Positive-dimensional word-action coboundary assembly (`M4C1A1C1`)

We prove `WordCoboundaryPositiveStatement` for `N > 0` from
`JoinBoundaryStatement` and `CutDiagonalChainMapStatement`, following the
chain-level Leibniz rule for the Surjection-operad action on normalized cochains
(Medina-Mardones, arXiv:1907.12113, §4.3; McClure–Smith, Proposition 2.18;
Berger–Fresse, §2.2).
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary

open scoped BigOperators
open HopfInvariantOne.Specs.CartanWordChains
open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.WordCoboundarySplit

private lemma zmod2_add_eq_zero_iff (x y : ZMod 2) : x + y = 0 ↔ x = y := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  constructor
  · intro h
    calc x = x + 0 := (add_zero x).symm
      _ = x + (y + y) := by rw [← two_mul, h2, zero_mul]
      _ = (x + y) + y := (add_assoc x y y).symm
      _ = y := by rw [h, zero_add]
  · rintro rfl
    calc x + x = (2 : ZMod 2) * x := by ring
      _ = 0 := by rw [h2, zero_mul]

noncomputable section
attribute [local instance] Classical.propDecidable

private lemma sum_sigma_eq {α : Type*} {β : α → Type*} [Fintype α] [∀ a, Fintype (β a)]
    {R : Type*} [AddCommMonoid R] (f : (Σ a, β a) → R) :
    (∑ x : Σ a, β a, f x) = ∑ a : α, ∑ b : β a, f ⟨a, b⟩ := by
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]

private lemma prod_sigma_eq {α : Type*} {β : α → Type*} [Fintype α] [∀ a, Fintype (β a)]
    {R : Type*} [CommMonoid R] (f : (Σ a, β a) → R) :
    (∏ x : Σ a, β a, f x) = ∏ a : α, ∏ b : β a, f ⟨a, b⟩ := by
  rw [← Finset.univ_sigma_univ, Finset.prod_sigma]

/-! ### Section 1: Basic Chain helpers -/

private def ind {M : ℕ} (W : Finset (Fin M)) : Chain M :=
  fun U => if U = W then 1 else 0

private lemma isNorm_ind {M : ℕ} {W : Finset (Fin M)} (hW : W ≠ ∅) : IsNorm (ind W) := by
  simp [IsNorm, ind, hW.symm]

private lemma isNorm_bdry {M : ℕ} (c : Chain M) : IsNorm (bdry c) := by
  simp [IsNorm, bdry]

private lemma isNorm_conv {M : ℕ} {p q : Chain M} (_hp : IsNorm p) (hq : IsNorm q) :
    IsNorm (conv p q) := by
  unfold IsNorm at hq ⊢
  simp [conv, hq]

private lemma conv_indEmpty {M : ℕ} (c : Chain M) : conv c (ind ∅) = c := by
  funext U
  unfold conv ind
  rw [Finset.sum_eq_single U]
  · simp
  · intro A hA hne
    have hsub : A ⊆ U := Finset.mem_powerset.mp hA
    have hsdiff : U \ A ≠ ∅ := by
      intro h
      rw [Finset.sdiff_eq_empty_iff_subset] at h
      exact hne (Finset.Subset.antisymm hsub h)
    simp [hsdiff]
  · intro hU
    exact (hU (Finset.mem_powerset.mpr (Finset.Subset.refl U))).elim

private lemma aug_conv {M : ℕ} {p q : Chain M} (hp : IsNorm p) (hq : IsNorm q) :
    aug (conv p q) = 0 := by
  unfold IsNorm at hp hq
  unfold aug conv
  refine Finset.sum_eq_zero fun x _ => ?_
  have hpws : ({x} : Finset (Fin M)).powerset = {∅, {x}} := by
    ext A
    simp [Finset.subset_singleton_iff]
  rw [hpws, Finset.sum_pair (Finset.singleton_ne_empty x).symm]
  simp [hp, hq]

private lemma conv_add_right {M : ℕ} (p q₁ q₂ : Chain M) :
    conv p (q₁ + q₂) = conv p q₁ + conv p q₂ := by
  funext U
  simp [conv, mul_add, Finset.sum_add_distrib]

private lemma conv_sum_right {M : ℕ} {ι : Type*} (s : Finset ι) (p : Chain M)
    (q : ι → Chain M) (U : Finset (Fin M)) :
    conv p (fun V => ∑ i ∈ s, q i V) U = ∑ i ∈ s, conv p (q i) U := by
  simp only [conv, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma conv_const_mul_right {M : ℕ} (p q : Chain M) (r : ZMod 2) (U : Finset (Fin M)) :
    conv p (fun V => r * q V) U = r * conv p q U := by
  simp only [conv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => by ring

/-! ### Section 2: Iterated join (`convList`) and its boundary -/

private def convList {M : ℕ} : List (Chain M) → Chain M
  | [] => ind ∅
  | c :: cs => conv c (convList cs)

private lemma isNorm_convList {M : ℕ} :
    ∀ (cs : List (Chain M)), cs ≠ [] → (∀ c ∈ cs, IsNorm c) → IsNorm (convList cs)
  | [], hne, _ => (hne rfl).elim
  | [c], _, hnorm => by
      simpa [convList, conv_indEmpty] using hnorm c (by simp)
  | c :: c' :: cs, _, hnorm => by
      have hc : IsNorm c := hnorm c (by simp)
      have hrest : IsNorm (convList (c' :: cs)) :=
        isNorm_convList (c' :: cs) (by simp) (fun x hx => hnorm x (by simp [hx]))
      exact isNorm_conv hc hrest

private lemma bdry_convList {M : ℕ} (hJoin : JoinBoundaryStatement) :
    ∀ (cs : List (Chain M)), (∀ c ∈ cs, IsNorm c) →
      ∀ U : Finset (Fin M), U ≠ ∅ →
        bdry (convList cs) U =
          (∑ k : Fin cs.length, convList (cs.set k.1 (bdry (cs.get k))) U) +
          (∑ k : Fin cs.length, aug (cs.get k) * convList (cs.eraseIdx k.1) U)
  | [], _, U, hU => by
      simp [convList, bdry, ind, hU]
  | [c], _, U, hU => by
      have h0 : ind (∅ : Finset (Fin M)) U = 0 := by simp [ind, hU]
      simp [convList, conv_indEmpty, h0]
  | c :: c' :: cs, hnorm, U, hU => by
      have hc : IsNorm c := hnorm c (by simp)
      have hrest_norm : ∀ x ∈ c' :: cs, IsNorm x := fun x hx => hnorm x (by simp [hx])
      have hrest_isNorm : IsNorm (convList (c' :: cs)) :=
        isNorm_convList (c' :: cs) (by simp) hrest_norm
      have hJ := congrFun (hJoin M c (convList (c' :: cs)) hc hrest_isNorm) U
      simp only [Pi.add_apply] at hJ
      change bdry (conv c (convList (c' :: cs))) U = _
      rw [hJ]
      have hsplit1 :
          (∑ k : Fin (c :: c' :: cs).length,
            convList ((c :: c' :: cs).set k.1 (bdry ((c :: c' :: cs).get k))) U) =
          conv (bdry c) (convList (c' :: cs)) U +
          ∑ k : Fin (c' :: cs).length,
            conv c (convList ((c' :: cs).set k.1 (bdry ((c' :: cs).get k)))) U := by
        change (∑ k : Fin ((c' :: cs).length + 1),
            convList ((c :: c' :: cs).set k.1 (bdry ((c :: c' :: cs).get k))) U) = _
        rw [Fin.sum_univ_succ]
        simp [convList]
      have hsplit2 :
          (∑ k : Fin (c :: c' :: cs).length,
            aug ((c :: c' :: cs).get k) * convList ((c :: c' :: cs).eraseIdx k.1) U) =
          aug c * convList (c' :: cs) U +
          ∑ k : Fin (c' :: cs).length,
            aug ((c' :: cs).get k) * conv c (convList ((c' :: cs).eraseIdx k.1)) U := by
        change (∑ k : Fin ((c' :: cs).length + 1),
            aug ((c :: c' :: cs).get k) * convList ((c :: c' :: cs).eraseIdx k.1) U) = _
        rw [Fin.sum_univ_succ]
        simp [convList]
      rw [hsplit1, hsplit2]
      cases cs with
      | nil =>
        simp only [List.length_singleton, Fin.sum_univ_one, Fin.val_zero,
          List.get_cons_zero, List.set_cons_zero, List.eraseIdx_zero, List.tail_cons,
          convList, conv_indEmpty]
        ring
      | cons c'' cs' =>
        have haug0 : aug (convList (c' :: c'' :: cs')) = 0 := by
          have hc' : IsNorm c' := hrest_norm c' (by simp)
          have htail : IsNorm (convList (c'' :: cs')) :=
            isNorm_convList (c'' :: cs') (by simp) (fun x hx => hrest_norm x (by simp [hx]))
          exact aug_conv hc' htail
        have hih_all : ∀ V : Finset (Fin M),
            bdry (convList (c' :: c'' :: cs')) V =
              (∑ k : Fin (c' :: c'' :: cs').length,
                convList ((c' :: c'' :: cs').set k.1 (bdry ((c' :: c'' :: cs').get k))) V) +
              (∑ k : Fin (c' :: c'' :: cs').length,
                aug ((c' :: c'' :: cs').get k) *
                  convList ((c' :: c'' :: cs').eraseIdx k.1) V) := by
          intro V
          by_cases hV : V = ∅
          · subst hV
            have h1 : bdry (convList (c' :: c'' :: cs')) ∅ = 0 := isNorm_bdry _
            have h2 : ∀ k : Fin (c' :: c'' :: cs').length,
                convList ((c' :: c'' :: cs').set k.1 (bdry ((c' :: c'' :: cs').get k))) ∅ = 0 := by
              intro k
              apply isNorm_convList
              · intro h
                have := congrArg List.length h
                simp at this
              · intro x hx
                rcases List.mem_iff_get.mp hx with ⟨i, rfl⟩
                by_cases hik : i.1 = k.1
                · simp [List.get_eq_getElem, hik, isNorm_bdry]
                · simp only [List.get_eq_getElem, List.getElem_set_ne (Ne.symm hik)]
                  exact hrest_norm _ (List.getElem_mem _)
            have h3 : ∀ k : Fin (c' :: c'' :: cs').length,
                convList ((c' :: c'' :: cs').eraseIdx k.1) ∅ = 0 := by
              intro k
              apply isNorm_convList
              · intro h
                have := congrArg List.length h
                rw [List.length_eraseIdx_of_lt k.2] at this
                simp at this
              · intro x hx
                exact hrest_norm x (List.mem_of_mem_eraseIdx hx)
            rw [h1, Finset.sum_eq_zero (fun k _ => h2 k),
              Finset.sum_eq_zero (fun k _ => by rw [h3 k, mul_zero]), add_zero]
          · exact bdry_convList hJoin (c' :: c'' :: cs') hrest_norm V hV
        have hbdry_eq : bdry (convList (c' :: c'' :: cs')) =
            (fun V => ∑ k : Fin (c' :: c'' :: cs').length,
              convList ((c' :: c'' :: cs').set k.1 (bdry ((c' :: c'' :: cs').get k))) V) +
            (fun V => ∑ k : Fin (c' :: c'' :: cs').length,
              aug ((c' :: c'' :: cs').get k) *
                convList ((c' :: c'' :: cs').eraseIdx k.1) V) := by
          funext V
          exact hih_all V
        rw [haug0, mul_zero, add_zero, hbdry_eq, conv_add_right]
        simp only [Pi.add_apply]
        rw [conv_sum_right, conv_sum_right]
        have hconst : ∀ k : Fin (c' :: c'' :: cs').length,
            conv c (fun V => aug ((c' :: c'' :: cs').get k) *
              convList ((c' :: c'' :: cs').eraseIdx k.1) V) U =
            aug ((c' :: c'' :: cs').get k) *
              conv c (convList ((c' :: c'' :: cs').eraseIdx k.1)) U :=
          fun k => conv_const_mul_right c _ _ U
        simp only [hconst]
        ring

/-! ### Section 3: Filtered cocycle pairing `pair4` and `pair4 (dTensor 4 M z) = 0` -/

private def degOf (p q : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => p
  | ⟨1, _⟩ => p
  | ⟨2, _⟩ => q
  | ⟨3, _⟩ => q

private def coeffOf {M : ℕ} (a b : Chain M) : Fin 4 → Chain M
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => a
  | ⟨2, _⟩ => b
  | ⟨3, _⟩ => b

private def filtCoeff {M : ℕ} (p q : ℕ) (a b : Chain M) (l : Fin 4) : Chain M :=
  fun U => if U.card = degOf p q l + 1 then coeffOf a b l U else 0

private lemma filtCoeff_empty {M : ℕ} (p q : ℕ) (a b : Chain M) (l : Fin 4) :
    filtCoeff p q a b l ∅ = 0 := by
  simp [filtCoeff]

private lemma isCocycle_coeffOf {M : ℕ} {p q : ℕ} {a b : Chain M}
    (ha : IsCocycleData p M a) (hb : IsCocycleData q M b) (l : Fin 4) :
    IsCocycleData (degOf p q l) M (coeffOf a b l) := by
  fin_cases l <;> assumption

private def pair4 {M : ℕ} (f : Fin 4 → Chain M) (z : TChain 4 M) : ZMod 2 :=
  ∑ U : Fin 4 → Finset (Fin M), z U * ∏ l : Fin 4, f l (U l)

private lemma pair4_add {M : ℕ} (f : Fin 4 → Chain M) (z₁ z₂ : TChain 4 M) :
    pair4 f (z₁ + z₂) = pair4 f z₁ + pair4 f z₂ := by
  simp [pair4, add_mul, Finset.sum_add_distrib]

private lemma pair4_sum {M : ℕ} {ι : Type*} (s : Finset ι) (f : Fin 4 → Chain M)
    (z : ι → TChain 4 M) :
    pair4 f (fun U => ∑ i ∈ s, z i U) = ∑ i ∈ s, pair4 f (z i) := by
  simp only [pair4, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma sum_filtCoeff_erase {M : ℕ} {p q : ℕ} {a b : Chain M}
    (ha : IsCocycleData p M a) (hb : IsCocycleData q M b)
    (l : Fin 4) (W : Finset (Fin M)) :
    (∑ x ∈ W, filtCoeff p q a b l (W.erase x)) = 0 := by
  by_cases hcard : W.card = degOf p q l + 2
  · have hterm : ∀ x ∈ W, filtCoeff p q a b l (W.erase x) = coeffOf a b l (W.erase x) := by
      intro x hx
      unfold filtCoeff
      rw [Finset.card_erase_of_mem hx, hcard]
      simp
    rw [Finset.sum_congr rfl hterm]
    exact isCocycle_coeffOf ha hb l W hcard
  · refine Finset.sum_eq_zero fun x hx => ?_
    unfold filtCoeff
    rw [Finset.card_erase_of_mem hx]
    have hne : W.card - 1 ≠ degOf p q l + 1 := by
      have hpos : 1 ≤ W.card := Finset.one_le_card.mpr ⟨x, hx⟩
      omega
    simp [hne]

private lemma pair4_dTensor_eq_zero {M : ℕ} {p q : ℕ} {a b : Chain M}
    (ha : IsCocycleData p M a) (hb : IsCocycleData q M b)
    (z : TChain 4 M) :
    pair4 (filtCoeff p q a b) (dTensor 4 M z) = 0 := by
  let f := filtCoeff p q a b
  unfold pair4 dTensor
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  have h1 :
      (∑ U : Fin 4 → Finset (Fin M),
        (if U l = ∅ then 0 else ∑ x : Fin M, if x ∈ U l then 0 else z (Function.update U l (insert x (U l)))) *
          ∏ l' : Fin 4, f l' (U l')) =
      ∑ p : (Fin 4 → Finset (Fin M)) × Fin M,
        if p.1 l ≠ ∅ ∧ p.2 ∉ p.1 l then
          z (Function.update p.1 l (insert p.2 (p.1 l))) * ∏ l' : Fin 4, f l' (p.1 l')
        else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases hU : U l = ∅
    · simp [hU]
    · simp only [hU, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ U l <;> simp [hx]
  rw [h1, ← Finset.sum_filter]
  have hbij :
      (∑ p ∈ Finset.univ.filter (fun p : (Fin 4 → Finset (Fin M)) × Fin M =>
          p.1 l ≠ ∅ ∧ p.2 ∉ p.1 l),
        z (Function.update p.1 l (insert p.2 (p.1 l))) * ∏ l' : Fin 4, f l' (p.1 l')) =
      ∑ p ∈ Finset.univ.filter (fun p : (Fin 4 → Finset (Fin M)) × Fin M =>
          p.2 ∈ p.1 l ∧ (p.1 l).erase p.2 ≠ ∅),
        z p.1 * ∏ l' : Fin 4, f l' (Function.update p.1 l ((p.1 l).erase p.2) l') := by
    refine Finset.sum_bij (fun p _ => (Function.update p.1 l (insert p.2 (p.1 l)), p.2))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨by simp, ?_⟩
      simp only [Function.update_self, Finset.erase_insert hp.2]
      exact hp.1
    · rintro ⟨U₁, x₁⟩ hp₁ ⟨U₂, x₂⟩ hp₂ heq
      dsimp only at heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hx : x₁ = x₂ := (Prod.mk.inj heq).2
      have hU : Function.update U₁ l (insert x₁ (U₁ l)) =
          Function.update U₂ l (insert x₂ (U₂ l)) := (Prod.mk.inj heq).1
      apply Prod.ext _ hx
      funext l'
      by_cases hl' : l' = l
      · subst hl'
        have hsame : insert x₁ (U₁ l') = insert x₂ (U₂ l') := by
          simpa [Function.update_self] using congrFun hU l'
        have h1' : (insert x₁ (U₁ l')).erase x₁ = (insert x₂ (U₂ l')).erase x₁ :=
          congrArg (fun S => S.erase x₁) hsame
        rw [Finset.erase_insert hp₁.2, hx, Finset.erase_insert hp₂.2] at h1'
        exact h1'
      · have hne := congrFun hU l'
        simpa [Function.update_of_ne hl'] using hne
    · rintro ⟨U', x⟩ hp'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      refine ⟨(Function.update U' l ((U' l).erase x), x), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
        exact ⟨hp'.2, Finset.not_mem_erase _ _⟩
      · dsimp only
        refine Prod.ext ?_ rfl
        funext l'
        by_cases hl' : l' = l
        · subst hl'
          simp [Finset.insert_erase hp'.1]
        · simp [Function.update_of_ne hl']
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      dsimp only
      congr 1
      refine Finset.prod_congr rfl fun l' _ => ?_
      by_cases hl' : l' = l
      · subst hl'
        simp [Finset.erase_insert hp.2]
      · simp [Function.update_of_ne hl']
  rw [hbij, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun U' _ => ?_
  have hfactor :
      ∀ x : Fin M,
        (if x ∈ U' l ∧ (U' l).erase x ≠ ∅ then
          z U' * ∏ l' : Fin 4, f l' (Function.update U' l ((U' l).erase x) l')
        else 0) =
        (z U' * ∏ l' ∈ Finset.univ.erase l, f l' (U' l')) *
          (if x ∈ U' l then f l ((U' l).erase x) else 0) := by
    intro x
    by_cases hx : x ∈ U' l
    · by_cases her : (U' l).erase x = ∅
      · simp [hx, her, f, filtCoeff_empty]
      · simp only [hx, her, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
        simp only [Function.update_self]
        have hprod : (∏ l' ∈ Finset.univ.erase l,
            f l' (Function.update U' l ((U' l).erase x) l')) =
            ∏ l' ∈ Finset.univ.erase l, f l' (U' l') := by
          refine Finset.prod_congr rfl fun l' hl' => ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hl').1]
        rw [hprod]
        ring
    · simp [hx]
  simp_rw [hfactor]
  rw [← Finset.mul_sum, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun x : Fin M => x ∈ U' l) = U' l := by
    ext x; simp
  rw [hfilt, sum_filtCoeff_erase ha hb l (U' l), mul_zero]

/-! ### Section 4: Word merge, pure tensors, and `dTensor 4` vs `dTensor L + contractAug` -/

private def merge {M : ℕ} (s : List (Fin 4)) (w : TChain s.length M) : TChain 4 M :=
  fun U => ∑ S : Fin s.length → Finset (Fin M),
    if (∀ j j' : Fin s.length, j ≠ j' → s.get j = s.get j' → Disjoint (S j) (S j')) ∧
       (∀ l : Fin 4, (Finset.univ.filter (fun j : Fin s.length => s.get j = l)).biUnion S = U l)
    then w S else 0

private lemma merge_sum {M : ℕ} {ι : Type*} (t : Finset ι) (s : List (Fin 4))
    (w : ι → TChain s.length M) :
    merge s (fun S => ∑ i ∈ t, w i S) = fun U => ∑ i ∈ t, merge s (w i) U := by
  funext U
  unfold merge
  have h1 : ∀ S : Fin s.length → Finset (Fin M),
      (if (∀ j j' : Fin s.length, j ≠ j' → s.get j = s.get j' → Disjoint (S j) (S j')) ∧
          (∀ l : Fin 4, (Finset.univ.filter (fun j : Fin s.length => s.get j = l)).biUnion S = U l)
       then ∑ i ∈ t, w i S else 0) =
      ∑ i ∈ t,
        if (∀ j j' : Fin s.length, j ≠ j' → s.get j = s.get j' → Disjoint (S j) (S j')) ∧
           (∀ l : Fin 4, (Finset.univ.filter (fun j : Fin s.length => s.get j = l)).biUnion S = U l)
        then w i S else 0 := fun S => by split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]

private lemma merge_const_mul {M : ℕ} (s : List (Fin 4)) (r : ZMod 2) (w : TChain s.length M) :
    merge s (fun S => r * w S) = fun U => r * merge s w U := by
  funext U
  simp only [merge, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp

private def pureTensor {L M : ℕ} (cs : Fin L → Chain M) : TChain L M :=
  fun S => ∏ j : Fin L, cs j (S j)

private def idxList (s : List (Fin 4)) (l : Fin 4) : List (Fin s.length) :=
  (List.finRange s.length).filter (fun j => s.get j == l)

private lemma nodup_idxList (s : List (Fin 4)) (l : Fin 4) : (idxList s l).Nodup :=
  (List.nodup_finRange s.length).filter _

private lemma mem_idxList (s : List (Fin 4)) (l : Fin 4) (j : Fin s.length) :
    j ∈ idxList s l ↔ s.get j = l := by
  simp [idxList]

private lemma convList_map_eq_sum {L M : ℕ} (cs : Fin L → Chain M) :
    ∀ (js : List (Fin L)), js.Nodup → ∀ V : Finset (Fin M),
      convList (js.map cs) V =
        ∑ S : {j : Fin L // j ∈ js} → Finset (Fin M),
          if (∀ j₁ j₂ : {j : Fin L // j ∈ js}, j₁ ≠ j₂ → Disjoint (S j₁) (S j₂)) ∧
             (Finset.univ.biUnion S = V)
          then ∏ j : {j : Fin L // j ∈ js}, cs j.1 (S j) else 0
  | [], _, V => by
      haveI : Unique ({j : Fin L // j ∈ ([] : List (Fin L))} → Finset (Fin M)) :=
        ⟨⟨fun j => nomatch j.2⟩, fun f => funext fun j => nomatch j.2⟩
      rw [Fintype.sum_unique]
      let d : {j : Fin L // j ∈ ([] : List (Fin L))} → Finset (Fin M) := default
      have hbi : Finset.univ.biUnion d = ∅ := by ext x; simp
      have hpr : (∏ j : {j : Fin L // j ∈ ([] : List (Fin L))}, cs j.1 (d j)) = 1 :=
        Finset.prod_eq_one (fun j _ => nomatch j.2)
      change ind ∅ V = if _ ∧ Finset.univ.biUnion d = V then
          ∏ j : {j : Fin L // j ∈ ([] : List (Fin L))}, cs j.1 (d j) else 0
      simp [hbi, hpr, ind, eq_comm]
  | j₀ :: rest, hnd, V => by
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hj₀, hrest_nd⟩
      simp only [List.map_cons, convList, conv]
      simp_rw [convList_map_eq_sum cs rest hrest_nd]
      simp only [Finset.mul_sum]
      let eSub : ({j : Fin L // j ∈ j₀ :: rest} → Finset (Fin M)) ≃
          Finset (Fin M) × ({j : Fin L // j ∈ rest} → Finset (Fin M)) :=
        { toFun := fun S => (S ⟨j₀, by simp⟩, fun j => S ⟨j.1, by simp [j.2]⟩)
          invFun := fun p j =>
            if h : j.1 = j₀ then p.1
            else p.2 ⟨j.1, (List.mem_cons.mp j.2).resolve_left h⟩
          left_inv := fun S => by
            funext j
            by_cases h : j.1 = j₀
            · have hj : j = ⟨j₀, by simp⟩ := Subtype.ext h
              simp [h, hj]
            · simp [h]
          right_inv := fun p => by
            apply Prod.ext
            · simp
            · funext j
              have hne : j.1 ≠ j₀ := fun h => hj₀ (h ▸ j.2)
              simp [hne] }
      have hLHS :
          (∑ x ∈ V.powerset,
            ∑ i : {j : Fin L // j ∈ rest} → Finset (Fin M),
              cs j₀ x *
                if (∀ j₁ j₂ : {j : Fin L // j ∈ rest}, j₁ ≠ j₂ → Disjoint (i j₁) (i j₂)) ∧
                   Finset.univ.biUnion i = V \ x
                then ∏ j : {j : Fin L // j ∈ rest}, cs j.1 (i j) else 0) =
          ∑ x : Finset (Fin M) × ({j : Fin L // j ∈ rest} → Finset (Fin M)),
            if x.1 ⊆ V ∧
               (∀ j₁ j₂ : {j : Fin L // j ∈ rest}, j₁ ≠ j₂ → Disjoint (x.2 j₁) (x.2 j₂)) ∧
               Finset.univ.biUnion x.2 = V \ x.1
            then cs j₀ x.1 * ∏ j : {j : Fin L // j ∈ rest}, cs j.1 (x.2 j) else 0 := by
        rw [← Finset.sum_product']
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun x hx => ?_
          have hsub : x.1 ⊆ V := Finset.mem_powerset.mp (Finset.mem_product.mp hx).1
          simp only [hsub, true_and]
          split_ifs <;> simp
        · intro x _ hx
          have hnsub : ¬ x.1 ⊆ V := by
            intro h
            exact hx (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr h, Finset.mem_univ _⟩)
          simp [hnsub]
      rw [hLHS]
      symm
      refine Fintype.sum_equiv eSub _ _ fun S => ?_
      let p := eSub S
      have hbiU : Finset.univ.biUnion S = p.1 ∪ Finset.univ.biUnion p.2 := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨⟨j, hj⟩, hx⟩
          rcases List.mem_cons.mp hj with rfl | hjr
          · exact Or.inl hx
          · exact Or.inr ⟨⟨j, hjr⟩, hx⟩
        · rintro (hx | ⟨⟨j, hjr⟩, hx⟩)
          · exact ⟨⟨j₀, by simp⟩, hx⟩
          · exact ⟨⟨j, by simp [hjr]⟩, hx⟩
      have hcond :
          ((∀ j₁ j₂ : {j : Fin L // j ∈ j₀ :: rest}, j₁ ≠ j₂ → Disjoint (S j₁) (S j₂)) ∧
            Finset.univ.biUnion S = V) ↔
          (p.1 ⊆ V ∧
            (∀ j₁ j₂ : {j : Fin L // j ∈ rest}, j₁ ≠ j₂ → Disjoint (p.2 j₁) (p.2 j₂)) ∧
            Finset.univ.biUnion p.2 = V \ p.1) := by
        rw [hbiU]
        constructor
        · rintro ⟨hdisj, hunion⟩
          refine ⟨?_, ?_, ?_⟩
          · rw [← hunion]; exact Finset.subset_union_left
          · intro a b hne
            exact hdisj ⟨a.1, by simp [a.2]⟩ ⟨b.1, by simp [b.2]⟩
              (fun h => hne (Subtype.ext (Subtype.mk.inj h)))
          · have hdisj0 : Disjoint p.1 (Finset.univ.biUnion p.2) := by
              rw [Finset.disjoint_biUnion_right]
              intro b _
              exact hdisj ⟨j₀, by simp⟩ ⟨b.1, by simp [b.2]⟩
                (fun h => hj₀ ((Subtype.mk.inj h) ▸ b.2))
            rw [← hunion, Finset.union_sdiff_cancel_left hdisj0]
        · rintro ⟨hsub, hdisj, hunion⟩
          refine ⟨?_, ?_⟩
          · intro ⟨a, ha⟩ ⟨b, hb⟩ hne
            rcases List.mem_cons.mp ha with rfl | har <;>
            rcases List.mem_cons.mp hb with rfl | hbr
            · exact (hne rfl).elim
            · have hbsub : p.2 ⟨b, hbr⟩ ⊆ V \ p.1 := by
                rw [← hunion]
                exact Finset.subset_biUnion_of_mem p.2 (Finset.mem_univ _)
              exact Disjoint.mono_right hbsub disjoint_sdiff_self_right
            · have hasub : p.2 ⟨a, har⟩ ⊆ V \ p.1 := by
                rw [← hunion]
                exact Finset.subset_biUnion_of_mem p.2 (Finset.mem_univ _)
              exact Disjoint.mono_left hasub disjoint_sdiff_self_left
            · exact hdisj ⟨a, har⟩ ⟨b, hbr⟩ (fun h => hne (Subtype.ext (Subtype.mk.inj h)))
          · rw [hunion, Finset.union_sdiff_of_subset hsub]
      have hprod :
          (∏ j : {j : Fin L // j ∈ j₀ :: rest}, cs j.1 (S j)) =
          cs j₀ p.1 * ∏ j : {j : Fin L // j ∈ rest}, cs j.1 (p.2 j) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨j₀, by simp⟩ : {j : Fin L // j ∈ j₀ :: rest}))]
        congr 1
        refine Finset.prod_bij (fun (j : {j : Fin L // j ∈ j₀ :: rest}) hj =>
            ⟨j.1, (List.mem_cons.mp j.2).resolve_left (fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h))⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h))
          (fun b _ => ⟨⟨b.1, by simp [b.2]⟩,
            Finset.mem_erase.mpr ⟨fun h => hj₀ ((Subtype.mk.inj h).symm ▸ b.2), Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
      by_cases hP : (∀ j₁ j₂ : {j : Fin L // j ∈ j₀ :: rest}, j₁ ≠ j₂ → Disjoint (S j₁) (S j₂)) ∧
          Finset.univ.biUnion S = V
      · rw [if_pos hP, if_pos (hcond.mp hP), hprod]
      · rw [if_neg hP, if_neg (fun h => hP (hcond.mpr h))]

private lemma merge_pureTensor {M : ℕ} (s : List (Fin 4)) (cs : Fin s.length → Chain M)
    (U : Fin 4 → Finset (Fin M)) :
    merge s (pureTensor cs) U = ∏ l : Fin 4, convList ((idxList s l).map cs) (U l) := by
  simp_rw [convList_map_eq_sum cs (idxList s _) (nodup_idxList s _)]
  rw [Fintype.prod_sum]
  let e : (Fin s.length → Finset (Fin M)) ≃
      (∀ l : Fin 4, {j : Fin s.length // j ∈ idxList s l} → Finset (Fin M)) :=
    { toFun := fun S _ j => S j.1
      invFun := fun T j => T (s.get j) ⟨j, (mem_idxList s (s.get j) j).mpr rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun T => by
        funext l ⟨j, hj⟩
        have hl : s.get j = l := (mem_idxList s l j).mp hj
        subst hl
        rfl }
  unfold merge pureTensor
  refine Fintype.sum_equiv e _ _ fun S => ?_
  have hcond :
      ((∀ j j' : Fin s.length, j ≠ j' → s.get j = s.get j' → Disjoint (S j) (S j')) ∧
        ∀ l : Fin 4, (Finset.univ.filter (fun j : Fin s.length => s.get j = l)).biUnion S = U l) ↔
      (∀ l : Fin 4,
        (∀ j₁ j₂ : {j : Fin s.length // j ∈ idxList s l}, j₁ ≠ j₂ → Disjoint (e S l j₁) (e S l j₂)) ∧
        Finset.univ.biUnion (e S l) = U l) := by
    constructor
    · rintro ⟨hdisj, hunion⟩ l
      refine ⟨?_, ?_⟩
      · intro j₁ j₂ hne
        have hl₁ : s.get j₁.1 = l := (mem_idxList s l j₁.1).mp j₁.2
        have hl₂ : s.get j₂.1 = l := (mem_idxList s l j₂.1).mp j₂.2
        exact hdisj j₁.1 j₂.1 (fun h => hne (Subtype.ext h)) (hl₁.trans hl₂.symm)
      · rw [← hunion l]
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, e,
          Equiv.coe_fn_mk]
        constructor
        · rintro ⟨⟨j, hj⟩, hx⟩
          exact ⟨j, (mem_idxList s l j).mp hj, hx⟩
        · rintro ⟨j, hj, hx⟩
          exact ⟨⟨j, (mem_idxList s l j).mpr hj⟩, hx⟩
    · intro h
      refine ⟨?_, ?_⟩
      · intro j j' hne hget
        exact (h (s.get j)).1 ⟨j, (mem_idxList s _ j).mpr rfl⟩
          ⟨j', (mem_idxList s _ j').mpr hget.symm⟩ (fun heq => hne (Subtype.mk.inj heq))
      · intro l
        rw [← (h l).2]
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, e,
          Equiv.coe_fn_mk]
        constructor
        · rintro ⟨j, hj, hx⟩
          exact ⟨⟨j, (mem_idxList s l j).mpr hj⟩, hx⟩
        · rintro ⟨⟨j, hj⟩, hx⟩
          exact ⟨j, (mem_idxList s l j).mp hj, hx⟩
  by_cases hP : (∀ j j' : Fin s.length, j ≠ j' → s.get j = s.get j' → Disjoint (S j) (S j')) ∧
      ∀ l : Fin 4, (Finset.univ.filter (fun j : Fin s.length => s.get j = l)).biUnion S = U l
  · rw [if_pos hP]
    have hP' := hcond.mp hP
    have hprod_rhs :
        (∏ l : Fin 4,
          if (∀ j₁ j₂ : {j : Fin s.length // j ∈ idxList s l}, j₁ ≠ j₂ →
                Disjoint (e S l j₁) (e S l j₂)) ∧
             Finset.univ.biUnion (e S l) = U l
          then ∏ j : {j : Fin s.length // j ∈ idxList s l}, cs j.1 (e S l j) else 0) =
        ∏ l : Fin 4, ∏ j : {j : Fin s.length // j ∈ idxList s l}, cs j.1 (S j.1) := by
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [if_pos (hP' l)]
      rfl
    rw [hprod_rhs, ← prod_sigma_eq (f := fun x : (Σ l : Fin 4, {j : Fin s.length // j ∈ idxList s l}) => cs x.2.1 (S x.2.1))]
    let eSig : (Σ l : Fin 4, {j : Fin s.length // j ∈ idxList s l}) ≃ Fin s.length :=
      { toFun := fun x => x.2.1
        invFun := fun j => ⟨s.get j, ⟨j, (mem_idxList s (s.get j) j).mpr rfl⟩⟩
        left_inv := fun ⟨l, ⟨j, hj⟩⟩ => by
          have hl : s.get j = l := (mem_idxList s l j).mp hj
          subst hl; rfl
        right_inv := fun _ => rfl }
    exact (Fintype.prod_equiv eSig _ _ (fun _ => rfl)).symm
  · rw [if_neg hP]
    have hnot : ¬ ∀ l : Fin 4,
        (∀ j₁ j₂ : {j : Fin s.length // j ∈ idxList s l}, j₁ ≠ j₂ →
          Disjoint (e S l j₁) (e S l j₂)) ∧
        Finset.univ.biUnion (e S l) = U l := fun h => hP (hcond.mpr h)
    push_neg at hnot
    rcases hnot with ⟨l₀, hl₀⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
    rw [if_neg]
    intro h
    exact hl₀ h.1 h.2

/-- Contraction of slot `k` by the degree-0 augmentation `aug` (summing over singletons `{x}`). -/
private def contractAug {n M : ℕ} (k : Fin (n + 1)) (w : TChain (n + 1) M) : TChain n M :=
  fun T => ∑ x : Fin M, w (Fin.insertNth k {x} T)

private lemma contractAug_sum {n M : ℕ} {ι : Type*} (t : Finset ι) (k : Fin (n + 1))
    (w : ι → TChain (n + 1) M) :
    contractAug k (fun S => ∑ i ∈ t, w i S) = fun T => ∑ i ∈ t, contractAug k (w i) T := by
  funext T
  simp only [contractAug]
  rw [Finset.sum_comm]

private lemma contractAug_const_mul {n M : ℕ} (k : Fin (n + 1)) (r : ZMod 2)
    (w : TChain (n + 1) M) :
    contractAug k (fun S => r * w S) = fun T => r * contractAug k w T := by
  funext T
  simp [contractAug, Finset.mul_sum]

private lemma contractAug_pureTensor {n M : ℕ} (k : Fin (n + 1)) (cs : Fin (n + 1) → Chain M) :
    contractAug k (pureTensor cs) =
      fun T => aug (cs k) * pureTensor (fun j : Fin n => cs (k.succAbove j)) T := by
  funext T
  unfold contractAug pureTensor aug
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.prod_univ_succAbove _ k]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private lemma dTensor_pureTensor {L M : ℕ} (cs : Fin L → Chain M) (S : Fin L → Finset (Fin M)) :
    dTensor L M (pureTensor cs) S =
      ∑ k : Fin L, pureTensor (Function.update cs k (bdry (cs k))) S := by
  unfold dTensor pureTensor
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hSk : S k = ∅
  · rw [if_pos hSk]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp [hSk, bdry]
  · rw [if_neg hSk]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [Function.update_self, bdry, if_neg hSk]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S k
    · simp [hx]
    · simp only [if_neg hx]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ k := (Finset.mem_erase.mp hj).1
      rw [Function.update_of_ne hne, Function.update_of_ne hne]

private lemma dTensor_sum {L M : ℕ} {ι : Type*} (t : Finset ι) (w : ι → TChain L M) :
    dTensor L M (fun S => ∑ i ∈ t, w i S) = fun S => ∑ i ∈ t, dTensor L M (w i) S := by
  funext S
  simp only [dTensor]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hSi : S i = ∅
  · simp [hSi]
  · simp only [if_neg hSi]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S i <;> simp [hx]

private lemma dTensor_const_mul {L M : ℕ} (r : ZMod 2) (w : TChain L M) :
    dTensor L M (fun S => r * w S) = fun S => r * dTensor L M w S := by
  funext S
  simp only [dTensor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hSi : S i = ∅
  · simp [hSi]
  · simp only [if_neg hSi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

/-! ### Relating `idxList (s.eraseIdx k)` to `idxList s` -/

private def castTChain {L₁ L₂ M : ℕ} (h : L₁ = L₂) (w : TChain L₁ M) : TChain L₂ M :=
  fun S => w (fun j => S (j.cast h))

private lemma length_eraseIdx_eq {n : ℕ} {s : List (Fin 4)} (hs : s.length = n + 1)
    (k : Fin (n + 1)) : (s.eraseIdx k.1).length = n := by
  rw [List.length_eraseIdx_of_lt (by omega), hs]
  rfl

private lemma idxList_map_eraseIdx_eq {n M : ℕ} (s : List (Fin 4)) (hs : s.length = n + 1)
    (k : Fin (n + 1)) (l : Fin 4) (cs : Fin (n + 1) → Chain M) :
    (idxList (s.eraseIdx k.1) l).map
        (fun j : Fin (s.eraseIdx k.1).length => cs (k.succAbove (j.cast (length_eraseIdx_eq hs k)))) =
      ((idxList s l).filter (fun j : Fin s.length => j ≠ k.cast hs.symm)).map
        (fun j : Fin s.length => cs (j.cast hs)) := by
  let s' := s.eraseIdx k.1
  have hs' : s'.length = n := length_eraseIdx_eq hs k
  have hget : ∀ j : Fin n, s'.get (j.cast hs'.symm) = s.get ((k.succAbove j).cast hs.symm) := by
    intro j
    simp only [s', List.get_eq_getElem, Fin.coe_cast, List.getElem_eraseIdx]
    by_cases hjk : j.1 < k.1
    · rw [dif_pos hjk]
      have hsucc : (k.succAbove j).1 = j.1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hjk])]
        simp
      simp [hsucc]
    · rw [dif_neg hjk]
      have hge : k.1 ≤ j.1 := Nat.le_of_not_lt hjk
      have hsucc : (k.succAbove j).1 = j.1 + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, hge])]
        simp
      simp [hsucc]
  have hperm :
      ((idxList s' l).map (fun j : Fin s'.length => k.succAbove (j.cast hs'))).Perm
      (((idxList s l).filter (fun j : Fin s.length => j ≠ k.cast hs.symm)).map
        (fun j : Fin s.length => j.cast hs)) := by
    apply (List.perm_ext_iff_of_nodup ?_ ?_).mpr
    · intro x
      simp only [List.mem_map, List.mem_filter, mem_idxList, decide_eq_true_eq]
      constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨(k.succAbove (j.cast hs')).cast hs.symm, ⟨?_, ?_⟩, by simp⟩
        · have := hget (j.cast hs')
          simpa using this.symm.trans hj
        · intro h
          rw [Fin.ext_iff, Fin.coe_cast, Fin.coe_cast] at h
          exact Fin.succAbove_ne k (j.cast hs') (Fin.ext h)
      · rintro ⟨j, ⟨hjl, hjne⟩, rfl⟩
        have hne' : j.cast hs ≠ k := by
          intro h
          rw [Fin.ext_iff, Fin.coe_cast] at h
          exact hjne (Fin.ext h)
        obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hne'
        refine ⟨j'.cast hs'.symm, ?_, by simp [hj']⟩
        have := hget j'
        rw [this]
        have hjeq : (k.succAbove j').cast hs.symm = j := Fin.ext (by simp [hj'])
        rw [hjeq]
        exact hjl
    · exact (nodup_idxList s' l).map (fun a b h => by
        have h' := Fin.succAbove_right_injective h
        rw [Fin.ext_iff, Fin.coe_cast, Fin.coe_cast] at h'
        exact Fin.ext h')
    · exact ((nodup_idxList s l).filter _).map (fun a b h => by
        rw [Fin.ext_iff, Fin.coe_cast, Fin.coe_cast] at h
        exact Fin.ext h)
  have hs1 : ((idxList s' l).map (fun j : Fin s'.length => k.succAbove (j.cast hs'))).Sorted (· < ·) := by
    have hfin : (List.finRange s'.length).Pairwise (· < ·) := List.pairwise_lt_finRange s'.length
    have hfilt : (idxList s' l).Pairwise (· < ·) := hfin.filter _
    exact List.pairwise_map.mpr (hfilt.imp (fun {a b} hab => by
      exact (Fin.succAbove_lt_succAbove_iff (p := k)).mpr (show a.cast hs' < b.cast hs' from hab)))
  have hs2 : (((idxList s l).filter (fun j : Fin s.length => j ≠ k.cast hs.symm)).map
      (fun j : Fin s.length => j.cast hs)).Sorted (· < ·) := by
    have hfin : (List.finRange s.length).Pairwise (· < ·) := List.pairwise_lt_finRange s.length
    have hfilt1 : (idxList s l).Pairwise (· < ·) := hfin.filter _
    have hfilt : ((idxList s l).filter (fun j : Fin s.length => j ≠ k.cast hs.symm)).Pairwise (· < ·) := hfilt1.filter _
    exact List.pairwise_map.mpr (hfilt.imp (fun {a b} hab => hab))
  have hidx := List.eq_of_perm_of_sorted hperm hs1 hs2
  have hmap := congrArg (List.map cs) hidx
  simpa only [List.map_map, Function.comp_def] using hmap

private lemma filter_ne_eq_eraseIdx {α : Type*} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ (r : Fin l.length),
      l.filter (fun x => x != l.get r) = l.eraseIdx r.1
  | [], _, r => nomatch r
  | a :: t, hnd, ⟨0, _⟩ => by
      rw [List.nodup_cons] at hnd
      change (a :: t).filter (fun x => x != a) = t
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [List.filter_eq_self]
      intro x hx
      rw [bne_iff_ne]
      intro h
      exact hnd.1 (h ▸ hx)
  | a :: t, hnd, ⟨r + 1, hr⟩ => by
      rw [List.nodup_cons] at hnd
      have hne : a ≠ t.get ⟨r, Nat.lt_of_succ_lt_succ hr⟩ :=
        fun h => hnd.1 (h ▸ List.get_mem t ⟨r, Nat.lt_of_succ_lt_succ hr⟩)
      change (a :: t).filter (fun x => x != t.get ⟨r, Nat.lt_of_succ_lt_succ hr⟩) =
        a :: t.eraseIdx r
      simp only [List.filter_cons, bne_iff_ne, ne_eq, hne, not_false_eq_true, decide_true,
        ↓reduceIte]
      congr 1
      exact filter_ne_eq_eraseIdx t hnd.2 ⟨r, Nat.lt_of_succ_lt_succ hr⟩

private lemma list_map_update_eq_set {α β : Type*} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ (r : Fin l.length) (f : α → β) (y : β),
      l.map (Function.update f (l.get r) y) = (l.map f).set r.1 y
  | [], _, r, _, _ => nomatch r
  | a :: t, hnd, ⟨0, _⟩, f, y => by
      rw [List.nodup_cons] at hnd
      change (a :: t).map (Function.update f a y) = y :: t.map f
      simp only [List.map_cons, Function.update_self]
      congr 1
      refine List.map_congr_left fun x hx => ?_
      rw [Function.update_of_ne (by intro h; exact hnd.1 (h ▸ hx))]
  | a :: t, hnd, ⟨r + 1, hr⟩, f, y => by
      rw [List.nodup_cons] at hnd
      have hne : a ≠ t.get ⟨r, Nat.lt_of_succ_lt_succ hr⟩ :=
        fun h => hnd.1 (h ▸ List.get_mem t ⟨r, Nat.lt_of_succ_lt_succ hr⟩)
      change (a :: t).map (Function.update f (t.get ⟨r, Nat.lt_of_succ_lt_succ hr⟩) y) =
        f a :: (t.map f).set r y
      simp only [List.map_cons, Function.update_of_ne hne]
      congr 1
      exact list_map_update_eq_set t hnd.2 ⟨r, Nat.lt_of_succ_lt_succ hr⟩ f y

private lemma dTensor_merge_pureTensor {n M : ℕ} (hJoin : JoinBoundaryStatement)
    (s : List (Fin 4)) (hs : s.length = n + 1)
    (cs : Fin s.length → Chain M) (hnorm : ∀ j, IsNorm (cs j))
    (U : Fin 4 → Finset (Fin M)) (hU : ∀ l : Fin 4, U l ≠ ∅) :
    dTensor 4 M (merge s (pureTensor cs)) U =
      merge s (dTensor s.length M (pureTensor cs)) U +
      ∑ k : Fin (n + 1),
        merge (s.eraseIdx k.1)
          (castTChain (length_eraseIdx_eq hs k).symm
            (contractAug k (castTChain hs (pureTensor cs)))) U := by
  have hmerge : merge s (pureTensor cs) =
      pureTensor (fun l : Fin 4 => convList ((idxList s l).map cs)) := by
    funext V
    exact merge_pureTensor s cs V
  rw [hmerge, dTensor_pureTensor]
  have hstep1 :
      (∑ l : Fin 4,
        pureTensor (Function.update (fun l' : Fin 4 => convList ((idxList s l').map cs)) l
          (bdry (convList ((idxList s l).map cs)))) U) =
      (∑ l : Fin 4, ∑ r : Fin (idxList s l).length,
        (∏ l' ∈ Finset.univ.erase l, convList ((idxList s l').map cs) (U l')) *
          convList (((idxList s l).map cs).set r.1
            (bdry (cs ((idxList s l).get r)))) (U l)) +
      (∑ l : Fin 4, ∑ r : Fin (idxList s l).length,
        (∏ l' ∈ Finset.univ.erase l, convList ((idxList s l').map cs) (U l')) *
          (aug (cs ((idxList s l).get r)) *
            convList (((idxList s l).map cs).eraseIdx r.1) (U l))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold pureTensor
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    simp only [Function.update_self]
    have hother :
        (∏ l' ∈ Finset.univ.erase l,
          Function.update (fun l'' : Fin 4 => convList ((idxList s l'').map cs)) l
            (bdry (convList ((idxList s l).map cs))) l' (U l')) =
        ∏ l' ∈ Finset.univ.erase l, convList ((idxList s l').map cs) (U l') := by
      refine Finset.prod_congr rfl fun l' hl' => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hl').1]
    rw [hother]
    have hnorm_l : ∀ c ∈ (idxList s l).map cs, IsNorm c := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
      exact hnorm j
    rw [bdry_convList hJoin ((idxList s l).map cs) hnorm_l (U l) (hU l)]
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Fintype.sum_equiv (finCongr (List.length_map _ _)) _ _ fun r => ?_
      simp only [finCongr_apply, List.get_eq_getElem, List.getElem_map, Fin.coe_cast]
      ring
    · refine Fintype.sum_equiv (finCongr (List.length_map _ _)) _ _ fun r => ?_
      simp only [finCongr_apply, List.get_eq_getElem, List.getElem_map, Fin.coe_cast]
      ring
  rw [hstep1]
  let eIdx : (Σ l : Fin 4, Fin (idxList s l).length) ≃ Fin s.length :=
    Equiv.ofBijective (fun x => (idxList s x.1).get x.2)
      ⟨by
        rintro ⟨l₁, r₁⟩ ⟨l₂, r₂⟩ h
        have hm₁ := (mem_idxList s l₁ _).mp (List.get_mem (idxList s l₁) r₁)
        have hm₂ := (mem_idxList s l₂ _).mp (List.get_mem (idxList s l₂) r₂)
        have hl : l₁ = l₂ := hm₁.symm.trans ((congrArg s.get h).trans hm₂)
        subst hl
        have hr : r₁ = r₂ := (List.nodup_iff_injective_get.mp (nodup_idxList s l₁)) h
        subst hr
        rfl,
       by
        intro k
        have hmem : k ∈ idxList s (s.get k) := (mem_idxList s (s.get k) k).mpr rfl
        rcases List.mem_iff_get.mp hmem with ⟨r, hr⟩
        exact ⟨⟨s.get k, r⟩, hr⟩⟩
  congr 1
  · have hd : dTensor s.length M (pureTensor cs) =
        fun S => ∑ k : Fin s.length, pureTensor (Function.update cs k (bdry (cs k))) S := by
      funext S; exact dTensor_pureTensor cs S
    rw [hd, merge_sum]
    dsimp only
    rw [← sum_sigma_eq (f := fun x : (Σ l : Fin 4, Fin (idxList s l).length) =>
      (∏ l' ∈ Finset.univ.erase x.1, convList ((idxList s l').map cs) (U l')) *
        convList (((idxList s x.1).map cs).set x.2.1 (bdry (cs ((idxList s x.1).get x.2)))) (U x.1))]
    refine Fintype.sum_equiv eIdx _ _ fun ⟨l, r⟩ => ?_
    let k := (idxList s l).get r
    change (∏ l' ∈ Finset.univ.erase l, convList ((idxList s l').map cs) (U l')) *
        convList (((idxList s l).map cs).set r.1 (bdry (cs k))) (U l) =
      merge s (pureTensor (Function.update cs k (bdry (cs k)))) U
    rw [merge_pureTensor]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    conv_rhs => rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun l' hl' => ?_
      have hne : l' ≠ l := (Finset.mem_erase.mp hl').1
      have hnotmem : k ∉ idxList s l' := by
        rw [mem_idxList]
        have hk : s.get k = l := (mem_idxList s l k).mp (List.get_mem (idxList s l) r)
        exact hk.symm ▸ hne.symm
      have hmap : (idxList s l').map (Function.update cs k (bdry (cs k))) =
          (idxList s l').map cs := by
        refine List.map_congr_left fun j hj => ?_
        rw [Function.update_of_ne (fun (h : j = k) => hnotmem (h ▸ hj))]
      rw [hmap]
    · rw [← list_map_update_eq_set (idxList s l) (nodup_idxList s l) r cs (bdry (cs k))]
  · rw [← sum_sigma_eq (f := fun x : (Σ l : Fin 4, Fin (idxList s l).length) =>
      (∏ l' ∈ Finset.univ.erase x.1, convList ((idxList s l').map cs) (U l')) *
        (aug (cs ((idxList s x.1).get x.2)) *
          convList (((idxList s x.1).map cs).eraseIdx x.2.1) (U x.1)))]
    let eIdx' : (Σ l : Fin 4, Fin (idxList s l).length) ≃ Fin (n + 1) :=
      eIdx.trans (finCongr hs)
    refine Fintype.sum_equiv eIdx' _ _ fun ⟨l, r⟩ => ?_
    let k0 : Fin s.length := (idxList s l).get r
    let k : Fin (n + 1) := k0.cast hs
    change (∏ l' ∈ Finset.univ.erase l, convList ((idxList s l').map cs) (U l')) *
        (aug (cs k0) * convList (((idxList s l).map cs).eraseIdx r.1) (U l)) =
      merge (s.eraseIdx k.1)
        (castTChain (length_eraseIdx_eq hs k).symm
          (contractAug k (castTChain hs (pureTensor cs)))) U
    have hhs' : (s.eraseIdx k.1).length = n := length_eraseIdx_eq hs k
    have hcast_pure : castTChain hs (pureTensor cs) = pureTensor (fun j : Fin (n + 1) => cs (j.cast hs.symm)) := by
      funext S
      unfold castTChain pureTensor
      exact Fintype.prod_equiv (finCongr hs) _ _ (fun j => by simp)
    rw [hcast_pure, contractAug_pureTensor]
    have hcast_back :
        castTChain hhs'.symm
          (fun T => aug (cs (k.cast hs.symm)) *
            pureTensor (fun j : Fin n => cs ((k.succAbove j).cast hs.symm)) T) =
        fun T => aug (cs k0) *
          pureTensor (fun j : Fin (s.eraseIdx k.1).length =>
            cs ((k.succAbove (j.cast hhs')).cast hs.symm)) T := by
      funext T
      unfold castTChain pureTensor
      dsimp only
      have hk0 : k.cast hs.symm = k0 := Fin.ext rfl
      rw [hk0]
      congr 1
      exact (Fintype.prod_equiv (finCongr hhs') _ _ (fun j => by simp)).symm
    rw [hcast_back, merge_const_mul]
    dsimp only
    rw [merge_pureTensor]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    have hother :
        (∏ l' ∈ Finset.univ.erase l,
          convList ((idxList (s.eraseIdx k.1) l').map
            (fun j : Fin (s.eraseIdx k.1).length =>
              cs ((k.succAbove (j.cast hhs')).cast hs.symm))) (U l')) =
        ∏ l' ∈ Finset.univ.erase l, convList ((idxList s l').map cs) (U l') := by
      refine Finset.prod_congr rfl fun l' hl' => ?_
      have hmap := idxList_map_eraseIdx_eq s hs k l' (fun j => cs (j.cast hs.symm))
      simp only [Fin.cast_trans, Fin.cast_refl, id_eq] at hmap
      rw [hmap]
      have hne : l' ≠ l := (Finset.mem_erase.mp hl').1
      have hnotmem : k.cast hs.symm ∉ idxList s l' := by
        rw [mem_idxList]
        have hk : s.get k0 = l := (mem_idxList s l k0).mp (List.get_mem (idxList s l) r)
        have hk' : k.cast hs.symm = k0 := Fin.ext rfl
        rw [hk', hk]
        exact hne.symm
      have hfilt : (idxList s l').filter (fun j : Fin s.length => j ≠ k.cast hs.symm) =
          idxList s l' := by
        rw [List.filter_eq_self]
        intro j hj
        simp only [decide_eq_true_eq]
        intro h
        exact hnotmem (h ▸ hj)
      rw [hfilt]
    rw [hother]
    have hsame :
        (idxList (s.eraseIdx k.1) l).map
          (fun j : Fin (s.eraseIdx k.1).length =>
            cs ((k.succAbove (j.cast hhs')).cast hs.symm)) =
        ((idxList s l).map cs).eraseIdx r.1 := by
      have hmap := idxList_map_eraseIdx_eq s hs k l (fun j => cs (j.cast hs.symm))
      simp only [Fin.cast_trans, Fin.cast_refl, id_eq] at hmap
      rw [hmap]
      have hk' : k.cast hs.symm = (idxList s l).get r := Fin.ext rfl
      have hfilt : (idxList s l).filter (fun j : Fin s.length => j ≠ k.cast hs.symm) =
          (idxList s l).eraseIdx r.1 := by
        rw [hk']
        convert filter_ne_eq_eraseIdx (idxList s l) (nodup_idxList s l) r using 2
        ext j
        by_cases h : j = (idxList s l).get r
        · subst h; simp
        · rw [decide_eq_true h, bne_iff_ne.mpr h]
      have hmap_erase : ∀ (xs : List (Fin s.length)) (i : ℕ),
          (xs.eraseIdx i).map cs = (xs.map cs).eraseIdx i := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons _ t ih =>
          intro i
          cases i with
          | zero => rfl
          | succ i => simp [List.eraseIdx_cons_succ, ih i]
      rw [hfilt]
      exact hmap_erase (idxList s l) r.1
    rw [hsame]
    ring

/-- Decompose a normalized tensor chain into basis pure tensors. -/
private def IsNormT {L M : ℕ} (w : TChain L M) : Prop :=
  ∀ S : Fin L → Finset (Fin M), (∃ j : Fin L, S j = ∅) → w S = 0

private lemma tchain_eq_sum_pureTensor {L M : ℕ} (w : TChain L M) (hw : IsNormT w) :
    w = fun S => ∑ T : Fin L → Finset (Fin M),
      if ∀ j : Fin L, T j ≠ ∅ then w T * pureTensor (fun j => ind (T j)) S else 0 := by
  funext S
  by_cases hS : ∀ j : Fin L, S j ≠ ∅
  · rw [Finset.sum_eq_single S]
    · simp [hS, pureTensor, ind]
    · intro T _ hTS
      split_ifs with hT
      · have hzero : pureTensor (fun j => ind (T j)) S = 0 := by
          have hex : ∃ j, S j ≠ T j := by
            by_contra hall
            push_neg at hall
            exact hTS (funext hall).symm
          rcases hex with ⟨j, hj⟩
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ind, hj])
        rw [hzero, mul_zero]
      · rfl
    · intro h; exact (h (Finset.mem_univ S)).elim
  · push_neg at hS
    rw [hw S hS]
    symm
    refine Finset.sum_eq_zero fun T _ => ?_
    split_ifs with hT
    · rcases hS with ⟨j, hj⟩
      have hzero : pureTensor (fun i => ind (T i)) S = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ind, hj, (hT j).symm])
      rw [hzero, mul_zero]
    · rfl

private lemma pair4_merge_dTensor_eq {n M : ℕ} (hJoin : JoinBoundaryStatement)
    {p q : ℕ} {a b : Chain M}
    (ha : IsCocycleData p M a) (hb : IsCocycleData q M b)
    (s : List (Fin 4)) (hs : s.length = n + 1)
    (w : TChain s.length M) (hw : IsNormT w) :
    pair4 (filtCoeff p q a b) (merge s (dTensor s.length M w)) =
      ∑ k : Fin (n + 1),
        pair4 (filtCoeff p q a b)
          (merge (s.eraseIdx k.1)
            (castTChain (length_eraseIdx_eq hs k).symm
              (contractAug k (castTChain hs w)))) := by
  have hpt : ∀ U : Fin 4 → Finset (Fin M), (∀ l : Fin 4, U l ≠ ∅) →
      dTensor 4 M (merge s w) U =
        merge s (dTensor s.length M w) U +
        ∑ k : Fin (n + 1),
          merge (s.eraseIdx k.1)
            (castTChain (length_eraseIdx_eq hs k).symm
              (contractAug k (castTChain hs w))) U := by
    intro U hU
    conv_lhs => rw [tchain_eq_sum_pureTensor w hw]
    conv_rhs => rw [tchain_eq_sum_pureTensor w hw]
    have hsum_cast : ∀ {L₁ L₂ : ℕ} (h : L₁ = L₂)
        (g : (Fin s.length → Finset (Fin M)) → TChain L₁ M),
        castTChain h (fun S => ∑ T : Fin s.length → Finset (Fin M), g T S) =
        fun S => ∑ T : Fin s.length → Finset (Fin M), castTChain h (g T) S :=
      fun _ _ => rfl
    rw [merge_sum, dTensor_sum, dTensor_sum, merge_sum]
    simp_rw [hsum_cast, contractAug_sum, hsum_cast, merge_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : ∀ j : Fin s.length, T j ≠ ∅
    · simp only [if_pos hT]
      have hcast_mul : ∀ {L₁ L₂ : ℕ} (h : L₁ = L₂) (r : ZMod 2) (v : TChain L₁ M),
          castTChain h (fun S => r * v S) = fun S => r * castTChain h v S :=
        fun _ _ _ => rfl
      rw [merge_const_mul, dTensor_const_mul, dTensor_const_mul, merge_const_mul]
      simp_rw [hcast_mul, contractAug_const_mul, hcast_mul, merge_const_mul]
      rw [← Finset.mul_sum, ← mul_add]
      congr 1
      exact dTensor_merge_pureTensor hJoin s hs (fun j => ind (T j))
        (fun j => isNorm_ind (hT j)) U hU
    · simp only [if_neg hT]
      have hz0 : merge s (0 : TChain s.length M) = 0 := by funext V; simp [merge]
      have hz1 : dTensor 4 M (0 : TChain 4 M) = 0 := by funext V; simp [dTensor]
      have hz2 : dTensor s.length M (0 : TChain s.length M) = 0 := by funext V; simp [dTensor]
      have hz3 : ∀ k : Fin (n + 1), contractAug k (0 : TChain (n + 1) M) = 0 := by
        intro k; funext V; simp [contractAug]
      change dTensor 4 M (merge s 0) U =
        merge s (dTensor s.length M 0) U +
        ∑ k : Fin (n + 1),
          merge (s.eraseIdx k.1)
            (castTChain (length_eraseIdx_eq hs k).symm
              (contractAug k (castTChain hs 0))) U
      have hcz : castTChain hs (0 : TChain s.length M) = 0 := rfl
      have hcz' : ∀ k : Fin (n + 1),
          castTChain (length_eraseIdx_eq hs k).symm (0 : TChain n M) = 0 := fun _ => rfl
      have hzm : ∀ k : Fin (n + 1), merge (s.eraseIdx k.1) (0 : TChain (s.eraseIdx k.1).length M) U = 0 := by
        intro k; simp [merge]
      simp only [hz0, hz1, hz2, hcz, hz3, hcz', hzm, Pi.zero_apply, Finset.sum_const_zero, add_zero]
  have hpair :
      pair4 (filtCoeff p q a b) (dTensor 4 M (merge s w)) =
      pair4 (filtCoeff p q a b) (merge s (dTensor s.length M w)) +
      ∑ k : Fin (n + 1),
        pair4 (filtCoeff p q a b)
          (merge (s.eraseIdx k.1)
            (castTChain (length_eraseIdx_eq hs k).symm
              (contractAug k (castTChain hs w)))) := by
    rw [← pair4_sum, ← pair4_add]
    unfold pair4
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases hU : ∀ l : Fin 4, U l ≠ ∅
    · rw [hpt U hU]
      rfl
    · push_neg at hU
      rcases hU with ⟨l₀, hl₀⟩
      have hprod0 : (∏ l : Fin 4, filtCoeff p q a b l (U l)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l₀) (by rw [hl₀, filtCoeff_empty])
      rw [hprod0, mul_zero, mul_zero]
  rw [pair4_dTensor_eq_zero ha hb] at hpair
  exact (zmod2_add_eq_zero_iff _ _).mp hpair.symm

/-! ### Section 5: Augmentation contraction of `cutDiag` -/

private lemma isCutTuple_iff_max_min {L M : ℕ} (S : Fin L → Finset (Fin M)) :
    IsCutTuple S ↔
      (∀ i, (S i).Nonempty) ∧
        ∀ i j : Fin L, i.val + 1 = j.val →
          ∀ (hi : (S i).Nonempty) (hj : (S j).Nonempty),
            (S i).max' hi = (S j).min' hj := by
  constructor
  · intro h
    refine ⟨h.1, fun i j hij hi hj => ?_⟩
    apply le_antisymm
    · exact Finset.max'_le _ hi _ (fun x hx => h.2.1 i j hij x hx _ (Finset.min'_mem _ hj))
    · obtain ⟨z, hz⟩ := h.2.2 i j hij
      rw [Finset.mem_inter] at hz
      exact le_trans (Finset.min'_le _ z hz.2) (Finset.le_max' _ z hz.1)
  · rintro ⟨hne, hm⟩
    refine ⟨hne, fun i j hij x hx y hy => ?_, fun i j hij => ?_⟩
    · exact le_trans (Finset.le_max' _ x hx)
        ((hm i j hij (hne i) (hne j)).le.trans (Finset.min'_le _ y hy))
    · refine ⟨(S i).max' (hne i), Finset.mem_inter.mpr ⟨Finset.max'_mem _ (hne i), ?_⟩⟩
      rw [hm i j hij (hne i) (hne j)]
      exact Finset.min'_mem _ (hne j)

private lemma isCutTuple_insertNth_singleton_iff {n M : ℕ} (hn : 0 < n)
    (k : Fin (n + 1)) (x : Fin M) (T : Fin n → Finset (Fin M)) :
    IsCutTuple (Fin.insertNth (α := fun _ => Finset (Fin M)) k {x} T) ↔
      IsCutTuple T ∧
        ∃ hT : ∀ i : Fin n, (T i).Nonempty,
          x = if hk : k.1 = 0 then (T ⟨0, hn⟩).min' (hT ⟨0, hn⟩)
              else (T ⟨k.1 - 1, by omega⟩).max' (hT ⟨k.1 - 1, by omega⟩) := by
  rw [isCutTuple_iff_max_min, isCutTuple_iff_max_min]
  constructor
  · rintro ⟨hne, hm⟩
    have hTne : ∀ i : Fin n, (T i).Nonempty := by
      intro i
      simpa [Fin.insertNth_apply_succAbove] using hne (k.succAbove i)
    have hTm : ∀ i j : Fin n, i.1 + 1 = j.1 →
        ∀ (hi : (T i).Nonempty) (hj : (T j).Nonempty), (T i).max' hi = (T j).min' hj := by
      intro i j hij hi hj
      by_cases hik : i.1 + 1 < k.1
      · have hi' : (k.succAbove i).1 = i.1 := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]; simp
        have hj' : (k.succAbove j).1 = j.1 := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]; simp
        have h := hm (k.succAbove i) (k.succAbove j) (by rw [hi', hj']; exact hij)
          (by simpa [Fin.insertNth_apply_succAbove] using hi)
          (by simpa [Fin.insertNth_apply_succAbove] using hj)
        simpa [Fin.insertNth_apply_succAbove] using h
      · by_cases hjk : k.1 ≤ i.1
        · have hi' : (k.succAbove i).1 = i.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; simp
          have hj' : (k.succAbove j).1 = j.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; simp
          have h := hm (k.succAbove i) (k.succAbove j) (by rw [hi', hj']; omega)
            (by simpa [Fin.insertNth_apply_succAbove] using hi)
            (by simpa [Fin.insertNth_apply_succAbove] using hj)
          simpa [Fin.insertNth_apply_succAbove] using h
        · have hk_eq : k.1 = i.1 + 1 := by omega
          have hi' : (k.succAbove i).1 = i.1 := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]; simp
          have hj' : (k.succAbove j).1 = j.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; simp
          have h1 := hm (k.succAbove i) k (by rw [hi']; omega)
            (by simpa [Fin.insertNth_apply_succAbove] using hi)
            (by simp [Fin.insertNth_apply_same])
          have h2 := hm k (k.succAbove j) (by rw [hj']; omega)
            (by simp [Fin.insertNth_apply_same])
            (by simpa [Fin.insertNth_apply_succAbove] using hj)
          simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same,
            Finset.min'_singleton, Finset.max'_singleton] at h1 h2
          exact h1.trans h2
    refine ⟨⟨hTne, hTm⟩, hTne, ?_⟩
    by_cases hk : k.1 = 0
    · rw [dif_pos hk]
      have h0 : (k.succAbove ⟨0, hn⟩).1 = 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, hk])]; simp
      have h := hm k (k.succAbove ⟨0, hn⟩) (by rw [h0, hk])
        (by simp [Fin.insertNth_apply_same])
        (by simpa [Fin.insertNth_apply_succAbove] using hTne ⟨0, hn⟩)
      simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using h
    · rw [dif_neg hk]
      have hp : (k.succAbove ⟨k.1 - 1, by omega⟩).1 = k.1 - 1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]; simp
      have h := hm (k.succAbove ⟨k.1 - 1, by omega⟩) k (by rw [hp]; omega)
        (by simpa [Fin.insertNth_apply_succAbove] using hTne ⟨k.1 - 1, by omega⟩)
        (by simp [Fin.insertNth_apply_same])
      simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using h.symm
  · rintro ⟨⟨hTne, hTm⟩, _, hx⟩
    have hne : ∀ i : Fin (n + 1),
        (Fin.insertNth (α := fun _ => Finset (Fin M)) k {x} T i).Nonempty := by
      intro i
      by_cases hi : i = k
      · subst hi; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simpa [Fin.insertNth_apply_succAbove] using hTne j
    refine ⟨hne, fun i j hij hi hj => ?_⟩
    by_cases hik : i = k
    · subst i
      have hjk : j ≠ k := by intro h; subst h; omega
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjk
      have hj'ge : k.1 ≤ j'.1 := by
        by_contra hlt
        push_neg at hlt
        have hval : (k.succAbove j').1 = j'.1 := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hlt])]; simp
        omega
      have hj'eq : j'.1 = k.1 := by
        have hval : (k.succAbove j').1 = j'.1 + 1 := by
          rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, hj'ge])]; simp
        omega
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Finset.max'_singleton]
      change x = (T j').min' (hTne j')
      by_cases hk0 : k.1 = 0
      · have hj'0 : j' = ⟨0, hn⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
        subst hj'0
        rw [hx, dif_pos hk0]
      · rw [hx, dif_neg hk0]
        exact hTm ⟨k.1 - 1, by omega⟩ j' (by simp only [Fin.val_mk]; omega) (hTne _) (hTne _)
    · by_cases hjk : j = k
      · subst j
        obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hik
        have hi'lt : i'.1 < k.1 := by
          by_contra hge
          push_neg at hge
          have hval : (k.succAbove i').1 = i'.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, hge])]; simp
          omega
        have hi'eq : i'.1 = k.1 - 1 := by
          have hval : (k.succAbove i').1 = i'.1 := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hi'lt])]; simp
          omega
        have hk0 : k.1 ≠ 0 := by omega
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Finset.min'_singleton]
        change (T i').max' (hTne i') = x
        rw [hx, dif_neg hk0]
        exact congrArg (fun idx => (T idx).max' (hTne idx)) (Fin.ext hi'eq)
      · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hik
        obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjk
        have hij' : i'.1 + 1 = j'.1 := by
          by_cases h1 : i'.1 < k.1 <;> by_cases h2 : j'.1 < k.1
          · have v1 : (k.succAbove i').1 = i'.1 := by
              rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, h1])]; simp
            have v2 : (k.succAbove j').1 = j'.1 := by
              rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, h2])]; simp
            omega
          · have v1 : (k.succAbove i').1 = i'.1 := by
              rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, h1])]; simp
            have v2 : (k.succAbove j').1 = j'.1 + 1 := by
              rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; simp
            omega
          · have v1 : (k.succAbove i').1 = i'.1 + 1 := by
              rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; simp
            have v2 : (k.succAbove j').1 = j'.1 := by
              rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, h2])]; simp
            omega
          · have v1 : (k.succAbove i').1 = i'.1 + 1 := by
              rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; simp
            have v2 : (k.succAbove j').1 = j'.1 + 1 := by
              rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; simp
            omega
        simpa [Fin.insertNth_apply_succAbove] using hTm i' j' hij' (hTne i') (hTne j')

private lemma biUnion_insertNth {n M : ℕ} (k : Fin (n + 1)) (A : Finset (Fin M))
    (T : Fin n → Finset (Fin M)) :
    Finset.univ.biUnion (Fin.insertNth k A T) = A ∪ Finset.univ.biUnion T := by
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hik : i = k
    · subst hik; exact Or.inl (by simpa using hi)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      exact Or.inr ⟨j, by simpa [Fin.insertNth_apply_succAbove] using hi⟩
  · rintro (hy | ⟨j, hy⟩)
    · exact ⟨k, by simpa using hy⟩
    · exact ⟨k.succAbove j, by simpa [Fin.insertNth_apply_succAbove] using hy⟩

private lemma contractAug_cutDiag {n M : ℕ} (hn : 0 < n) (k : Fin (n + 1)) (c : Chain M) :
    contractAug k (cutDiag (n + 1) M c) = cutDiag n M c := by
  funext T
  unfold contractAug cutDiag
  by_cases hT : IsCutTuple T
  · rw [if_pos hT]
    have hTne : ∀ i : Fin n, (T i).Nonempty := hT.1
    let x₀ : Fin M :=
      if hk : k.1 = 0 then (T ⟨0, hn⟩).min' (hTne ⟨0, hn⟩)
      else (T ⟨k.1 - 1, by omega⟩).max' (hTne ⟨k.1 - 1, by omega⟩)
    have hx₀_mem : x₀ ∈ Finset.univ.biUnion T := by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      by_cases hk : k.1 = 0
      · exact ⟨⟨0, hn⟩, by simpa [x₀, hk] using Finset.min'_mem (T ⟨0, hn⟩) (hTne ⟨0, hn⟩)⟩
      · exact ⟨⟨k.1 - 1, by omega⟩, by
          simpa [x₀, hk] using Finset.max'_mem (T ⟨k.1 - 1, by omega⟩) (hTne ⟨k.1 - 1, by omega⟩)⟩
    rw [Finset.sum_eq_single x₀]
    · have hcut : IsCutTuple (Fin.insertNth k {x₀} T) :=
        (isCutTuple_insertNth_singleton_iff hn k x₀ T).mpr ⟨hT, hTne, rfl⟩
      have hunion : {x₀} ∪ Finset.univ.biUnion T = Finset.univ.biUnion T := by
        ext y
        simp only [Finset.mem_union, Finset.mem_singleton]
        exact ⟨fun h => h.elim (fun hy => hy ▸ hx₀_mem) id, Or.inr⟩
      rw [if_pos hcut, biUnion_insertNth, hunion]
    · intro x _ hxne
      have hncut : ¬ IsCutTuple (Fin.insertNth k {x} T) := by
        intro h
        rcases (isCutTuple_insertNth_singleton_iff hn k x T).mp h with ⟨_, _, hx⟩
        exact hxne hx
      rw [if_neg hncut]
    · intro h; exact (h (Finset.mem_univ x₀)).elim
  · rw [if_neg hT]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hncut : ¬ IsCutTuple (Fin.insertNth k {x} T) := by
      intro h
      exact hT ((isCutTuple_insertNth_singleton_iff hn k x T).mp h).1
    rw [if_neg hncut]

/-! ### Section 6: Connecting `pair4 (merge s (cutDiag L M (ind W)))` to `wordAction` -/

private lemma cutInterval_isCutTuple {L M : ℕ} (hL : 0 < L) (hM : 0 < M)
    (t : Fin (L + 1) → Fin M) (hmono : Monotone t)
    (h0 : t ⟨0, Nat.succ_pos L⟩ = ⟨0, hM⟩)
    (hlast : t ⟨L, Nat.lt_succ_self L⟩ = ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩) :
    IsCutTuple (cutInterval t) ∧ Finset.univ.biUnion (cutInterval t) = Finset.univ := by
  have hne : ∀ i : Fin L, (cutInterval t i).Nonempty := fun i =>
    ⟨t (Fin.castSucc i), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_rfl, hmono (Fin.castSucc_le_succ i)⟩⟩
  refine ⟨⟨hne, ?_, ?_⟩, ?_⟩
  · intro i j hij x hx y hy
    have hx' := (Finset.mem_filter.mp hx).2.2
    have hy' := (Finset.mem_filter.mp hy).2.1
    have heq : Fin.succ i = Fin.castSucc j := Fin.ext hij
    rw [heq] at hx'
    exact le_trans hx' hy'
  · intro i j hij
    have heq : Fin.succ i = Fin.castSucc j := Fin.ext hij
    refine ⟨t (Fin.succ i), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono (Fin.castSucc_le_succ i), le_rfl⟩
    · rw [heq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hmono (Fin.castSucc_le_succ j)⟩
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have h0le : t ⟨0, Nat.succ_pos L⟩ ≤ x := by rw [h0]; exact Fin.le_def.mpr (Nat.zero_le x.1)
    have hlelast : x ≤ t ⟨L, Nat.lt_succ_self L⟩ := by
      rw [hlast]; exact Fin.le_def.mpr (Nat.le_sub_one_of_lt x.2)
    have hex : ∀ m : ℕ, ∀ (hm : m ≤ L), x ≤ t ⟨m, by omega⟩ →
        0 < m → ∃ j : Fin L, j.1 < m ∧ x ∈ cutInterval t j := by
      intro m
      induction m with
      | zero => intro _ _ hpos; omega
      | succ m ih =>
        intro hm hxm _
        by_cases hprev : t ⟨m, by omega⟩ ≤ x
        · refine ⟨⟨m, by omega⟩, Nat.lt_succ_self m, ?_⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev, hxm⟩
        · have hmpos : 0 < m := by
            by_contra h0m
            have : m = 0 := by omega
            subst this
            exact hprev h0le
          obtain ⟨j, hjm, hjx⟩ := ih (by omega) (le_of_not_ge hprev) hmpos
          exact ⟨j, by omega, hjx⟩
    obtain ⟨j, _, hjx⟩ := hex L le_rfl hlelast hL
    exact ⟨j, hjx⟩

private lemma cutTuple_eq_cutInterval {L M : ℕ} (hL : 0 < L) (hM : 0 < M)
    (S : Fin L → Finset (Fin M)) (hcut : IsCutTuple S)
    (huniv : Finset.univ.biUnion S = Finset.univ) :
    ∃! t : Fin (L + 1) → Fin M,
      Monotone t ∧
      t ⟨0, Nat.succ_pos L⟩ = ⟨0, hM⟩ ∧
      t ⟨L, Nat.lt_succ_self L⟩ = ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ ∧
      cutInterval t = S := by
  have hne := hcut.1
  have hm := (isCutTuple_iff_max_min S).mp hcut |>.2
  have hord_all : ∀ i j : Fin L, i < j → ∀ x ∈ S i, ∀ y ∈ S j, x ≤ y := by
    intro i j hij
    have hstep : ∀ d : ℕ, ∀ a b : Fin L, a.1 + d + 1 = b.1 →
        ∀ x ∈ S a, ∀ y ∈ S b, x ≤ y := by
      intro d
      induction d with
      | zero =>
        intro a b hab x hx y hy
        exact hcut.2.1 a b hab x hx y hy
      | succ d ih =>
        intro a b hab x hx y hy
        let c : Fin L := ⟨a.1 + 1, by omega⟩
        obtain ⟨z, hz⟩ := hne c
        exact le_trans (hcut.2.1 a c rfl x hx z hz)
          (ih c b (by simp only [c, Fin.val_mk]; omega) z hz y hy)
    exact hstep (j.1 - i.1 - 1) i j (by omega)
  let t0 : Fin (L + 1) → Fin M := fun i =>
    if h : i.1 < L then (S ⟨i.1, h⟩).min' (hne ⟨i.1, h⟩)
    else (S ⟨L - 1, by omega⟩).max' (hne ⟨L - 1, by omega⟩)
  have ht0_succ : ∀ j : Fin L, t0 (Fin.succ j) = (S j).max' (hne j) := by
    intro j
    by_cases h : j.1 + 1 < L
    · simp only [t0, Fin.val_succ, dif_pos h]
      exact (hm j ⟨j.1 + 1, h⟩ rfl (hne j) (hne ⟨j.1 + 1, h⟩)).symm
    · have hj : j = ⟨L - 1, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
      rw [hj]
      simp only [t0, Fin.val_succ, Fin.val_mk]
      rw [dif_neg (by omega)]
  have ht0_cast : ∀ j : Fin L, t0 (Fin.castSucc j) = (S j).min' (hne j) := by
    intro j
    simp [t0, j.2]
  have hmono : Monotone t0 := by
    intro a b hab
    have hstep : ∀ d : ℕ, ∀ i j : Fin (L + 1), i.1 + d = j.1 → t0 i ≤ t0 j := by
      intro d
      induction d with
      | zero =>
        intro i j hij
        have : i = j := Fin.ext (by omega)
        rw [this]
      | succ d ih =>
        intro i j hij
        have hi : i.1 < L := by omega
        let i' : Fin L := ⟨i.1, hi⟩
        have h1 : t0 i ≤ t0 (Fin.succ i') := by
          have : i = Fin.castSucc i' := Fin.ext rfl
          rw [this, ht0_cast, ht0_succ]
          exact Finset.min'_le _ _ (Finset.max'_mem _ (hne i'))
        exact le_trans h1 (ih (Fin.succ i') j (by simp [i']; omega))
    exact hstep (b.1 - a.1) a b (by omega)
  have h0 : t0 ⟨0, Nat.succ_pos L⟩ = ⟨0, hM⟩ := by
    apply le_antisymm _ (Fin.le_def.mpr (Nat.zero_le _))
    have hmem : (⟨0, hM⟩ : Fin M) ∈ Finset.univ.biUnion S := by rw [huniv]; exact Finset.mem_univ _
    rcases Finset.mem_biUnion.mp hmem with ⟨j, _, hj0⟩
    have h0eq : t0 ⟨0, Nat.succ_pos L⟩ = (S ⟨0, hL⟩).min' (hne ⟨0, hL⟩) := ht0_cast ⟨0, hL⟩
    rw [h0eq]
    by_cases hj : j = ⟨0, hL⟩
    · subst hj; exact Finset.min'_le _ _ hj0
    · have hlt : (⟨0, hL⟩ : Fin L) < j := Fin.lt_def.mpr (by have := Fin.val_ne_of_ne hj; simp only [Fin.val_mk] at this ⊢; omega)
      exact hord_all ⟨0, hL⟩ j hlt _ (Finset.min'_mem _ (hne ⟨0, hL⟩)) _ hj0
  have hlast : t0 ⟨L, Nat.lt_succ_self L⟩ = ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ := by
    apply le_antisymm (Fin.le_def.mpr (Nat.le_sub_one_of_lt (t0 ⟨L, Nat.lt_succ_self L⟩).2))
    have hmem : (⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ : Fin M) ∈ Finset.univ.biUnion S := by
      rw [huniv]; exact Finset.mem_univ _
    rcases Finset.mem_biUnion.mp hmem with ⟨j, _, hjM⟩
    have hle : t0 ⟨L, Nat.lt_succ_self L⟩ = (S ⟨L - 1, by omega⟩).max' (hne ⟨L - 1, by omega⟩) := by
      simp [t0]
    rw [hle]
    by_cases hj : j = ⟨L - 1, by omega⟩
    · rw [hj] at hjM; exact Finset.le_max' _ _ hjM
    · have hlt : j < ⟨L - 1, by omega⟩ := Fin.lt_def.mpr (by have := Fin.val_ne_of_ne hj; simp only [Fin.val_mk] at this ⊢; omega)
      exact hord_all j ⟨L - 1, by omega⟩ hlt _ hjM _ (Finset.max'_mem _ (hne ⟨L - 1, by omega⟩))
  have hcut_eq : cutInterval t0 = S := by
    funext j
    ext x
    simp only [cutInterval, Finset.mem_filter, Finset.mem_univ, true_and, ht0_cast, ht0_succ]
    constructor
    · rintro ⟨hmin, hmax⟩
      have hmem : x ∈ Finset.univ.biUnion S := by rw [huniv]; exact Finset.mem_univ x
      rcases Finset.mem_biUnion.mp hmem with ⟨k, _, hxk⟩
      rcases lt_trichotomy k j with hlt | rfl | hgt
      · have hle : x ≤ (S j).min' (hne j) :=
          hord_all k j hlt x hxk _ (Finset.min'_mem _ (hne j))
        have heq : x = (S j).min' (hne j) := le_antisymm hle hmin
        rw [heq]; exact Finset.min'_mem _ (hne j)
      · exact hxk
      · have hge : (S j).max' (hne j) ≤ x :=
          hord_all j k hgt _ (Finset.max'_mem _ (hne j)) x hxk
        have heq : x = (S j).max' (hne j) := le_antisymm hmax hge
        rw [heq]; exact Finset.max'_mem _ (hne j)
    · intro hx
      exact ⟨Finset.min'_le _ x hx, Finset.le_max' _ x hx⟩
  refine ⟨t0, ⟨hmono, h0, hlast, hcut_eq⟩, ?_⟩
  intro t ⟨htmono, _, _, htcut⟩
  funext i
  by_cases hi : i.1 < L
  · let j : Fin L := ⟨i.1, hi⟩
    have hi_eq : i = Fin.castSucc j := Fin.ext rfl
    rw [hi_eq, ht0_cast]
    have hSj : cutInterval t j = S j := congrFun htcut j
    apply le_antisymm
    · exact Finset.le_min' (S j) (hne j) _ fun x hx =>
        (Finset.mem_filter.mp (hSj.symm ▸ hx)).2.1
    · have hmem : t (Fin.castSucc j) ∈ S j := hSj ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_rfl, htmono (Fin.castSucc_le_succ j)⟩
      exact Finset.min'_le (S j) _ hmem
  · let jL : Fin L := ⟨L - 1, by omega⟩
    have hi_eq : i = Fin.succ jL := Fin.ext (by simp [jL]; omega)
    rw [hi_eq, ht0_succ]
    have hSj : cutInterval t jL = S jL := congrFun htcut jL
    apply le_antisymm
    · have hmem : t (Fin.succ jL) ∈ S jL := hSj ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, htmono (Fin.castSucc_le_succ jL), le_rfl⟩
      exact Finset.le_max' (S jL) _ hmem
    · exact Finset.max'_le (S jL) (hne jL) _ fun x hx =>
        (Finset.mem_filter.mp (hSj.symm ▸ hx)).2.2

private lemma wordUnion_eq_biUnion_cutInterval {M : ℕ} (w : List (Fin 4))
    (t : Fin (w.length + 1) → Fin M) (l : Fin 4) :
    wordUnion w t l = (Finset.univ.filter (fun j : Fin w.length => w.get j = l)).biUnion
      (cutInterval t) := by
  ext x
  simp [wordUnion, cutInterval]

private lemma pair4_merge_cutDiag_ind_univ {M : ℕ} (hM : 0 < M)
    (w : List (Fin 4)) (hw : 0 < w.length)
    (p q : ℕ) (a b : Chain M) :
    pair4 (filtCoeff p q a b) (merge w (cutDiag w.length M (ind Finset.univ))) =
      wordAction w p q M a b := by
  have hcollapse :
      pair4 (filtCoeff p q a b) (merge w (cutDiag w.length M (ind Finset.univ))) =
      ∑ S : Fin w.length → Finset (Fin M),
        if IsCutTuple S ∧ Finset.univ.biUnion S = Finset.univ ∧
           (∀ j j' : Fin w.length, j ≠ j' → w.get j = w.get j' → Disjoint (S j) (S j'))
        then ∏ l : Fin 4, filtCoeff p q a b l
          ((Finset.univ.filter (fun j : Fin w.length => w.get j = l)).biUnion S)
        else 0 := by
    unfold pair4 merge cutDiag ind
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    let U₀ : Fin 4 → Finset (Fin M) :=
      fun l => (Finset.univ.filter (fun j : Fin w.length => w.get j = l)).biUnion S
    rw [Finset.sum_eq_single U₀]
    · by_cases h1 : IsCutTuple S ∧ Finset.univ.biUnion S = Finset.univ ∧
          (∀ j j' : Fin w.length, j ≠ j' → w.get j = w.get j' → Disjoint (S j) (S j'))
      · simp [U₀, h1.1, h1.2.1, h1.2.2]
      · simp only [if_neg h1]
        split_ifs with ha hb hc
        · exact (h1 ⟨hb, hc, ha.1⟩).elim
        · simp
        · simp
        · simp
    · intro U _ hne
      have hnot : ¬ ∀ l : Fin 4, U₀ l = U l := fun h => hne (funext h).symm
      rw [if_neg (fun h => hnot h.2), zero_mul]
    · intro h; exact (h (Finset.mem_univ U₀)).elim
  rw [hcollapse]
  unfold wordAction
  simp only [dif_pos hM]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hRHS_eq :
      (∑ t ∈ Finset.univ.filter (fun t : Fin (w.length + 1) → Fin M =>
          Monotone t ∧
          t ⟨0, Nat.succ_pos w.length⟩ = ⟨0, hM⟩ ∧
          t ⟨w.length, Nat.lt_succ_self w.length⟩ = ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ ∧
          (∀ j j' : Fin w.length, j ≠ j' → w.get j = w.get j' →
            Disjoint (cutInterval t j) (cutInterval t j'))),
        ∏ l : Fin 4, filtCoeff p q a b l (wordUnion w t l)) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (w.length + 1) → Fin M =>
          Monotone t ∧
          t ⟨0, Nat.succ_pos w.length⟩ = ⟨0, hM⟩ ∧
          t ⟨w.length, Nat.lt_succ_self w.length⟩ = ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ ∧
          (∀ j j' : Fin w.length, j ≠ j' → w.get j = w.get j' →
            Disjoint (cutInterval t j) (cutInterval t j')) ∧
          (wordUnion w t f0).card = p + 1 ∧
          (wordUnion w t f1).card = p + 1 ∧
          (wordUnion w t f2).card = q + 1 ∧
          (wordUnion w t f3).card = q + 1),
        a (wordUnion w t f0) * a (wordUnion w t f1) *
          b (wordUnion w t f2) * b (wordUnion w t f3) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hprod4 :
        (∏ l : Fin 4, filtCoeff p q a b l (wordUnion w t l)) =
        if (wordUnion w t f0).card = p + 1 ∧
           (wordUnion w t f1).card = p + 1 ∧
           (wordUnion w t f2).card = q + 1 ∧
           (wordUnion w t f3).card = q + 1
        then a (wordUnion w t f0) * a (wordUnion w t f1) *
             b (wordUnion w t f2) * b (wordUnion w t f3)
        else 0 := by
      rw [Fin.prod_univ_four]
      change filtCoeff p q a b f0 (wordUnion w t f0) *
          filtCoeff p q a b f1 (wordUnion w t f1) *
          filtCoeff p q a b f2 (wordUnion w t f2) *
          filtCoeff p q a b f3 (wordUnion w t f3) = _
      unfold filtCoeff degOf coeffOf
      by_cases h0 : (wordUnion w t f0).card = p + 1 <;>
      by_cases h1 : (wordUnion w t f1).card = p + 1 <;>
      by_cases h2 : (wordUnion w t f2).card = q + 1 <;>
      by_cases h3 : (wordUnion w t f3).card = q + 1
      all_goals
        simp only [h0, h1, h2, h3, ↓reduceIte, and_self, and_false, false_and, mul_zero, zero_mul]
    rw [hprod4]
    by_cases hA : Monotone t ∧
        t ⟨0, Nat.succ_pos w.length⟩ = ⟨0, hM⟩ ∧
        t ⟨w.length, Nat.lt_succ_self w.length⟩ = ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ ∧
        (∀ j j' : Fin w.length, j ≠ j' → w.get j = w.get j' →
          Disjoint (cutInterval t j) (cutInterval t j'))
    · by_cases hB : (wordUnion w t f0).card = p + 1 ∧
          (wordUnion w t f1).card = p + 1 ∧
          (wordUnion w t f2).card = q + 1 ∧
          (wordUnion w t f3).card = q + 1
      · have hAB : Monotone t ∧
            t ⟨0, Nat.succ_pos w.length⟩ = ⟨0, hM⟩ ∧
            t ⟨w.length, Nat.lt_succ_self w.length⟩ = ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ ∧
            (∀ j j' : Fin w.length, j ≠ j' → w.get j = w.get j' →
              Disjoint (cutInterval t j) (cutInterval t j')) ∧
            (wordUnion w t f0).card = p + 1 ∧
            (wordUnion w t f1).card = p + 1 ∧
            (wordUnion w t f2).card = q + 1 ∧
            (wordUnion w t f3).card = q + 1 :=
          ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2⟩
        rw [if_pos hA, if_pos hB, if_pos hAB]
      · have hAB : ¬ (Monotone t ∧
            t ⟨0, Nat.succ_pos w.length⟩ = ⟨0, hM⟩ ∧
            t ⟨w.length, Nat.lt_succ_self w.length⟩ = ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ ∧
            (∀ j j' : Fin w.length, j ≠ j' → w.get j = w.get j' →
              Disjoint (cutInterval t j) (cutInterval t j')) ∧
            (wordUnion w t f0).card = p + 1 ∧
            (wordUnion w t f1).card = p + 1 ∧
            (wordUnion w t f2).card = q + 1 ∧
            (wordUnion w t f3).card = q + 1) := by
          rintro ⟨-, -, -, -, c0, c1, c2, c3⟩; exact hB ⟨c0, c1, c2, c3⟩
        rw [if_pos hA, if_neg hB, if_neg hAB]
    · have hAB : ¬ (Monotone t ∧
          t ⟨0, Nat.succ_pos w.length⟩ = ⟨0, hM⟩ ∧
          t ⟨w.length, Nat.lt_succ_self w.length⟩ = ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ ∧
          (∀ j j' : Fin w.length, j ≠ j' → w.get j = w.get j' →
            Disjoint (cutInterval t j) (cutInterval t j')) ∧
          (wordUnion w t f0).card = p + 1 ∧
          (wordUnion w t f1).card = p + 1 ∧
          (wordUnion w t f2).card = q + 1 ∧
          (wordUnion w t f3).card = q + 1) := by
        rintro ⟨h1, h2, h3, h4, -⟩; exact hA ⟨h1, h2, h3, h4⟩
      rw [if_neg hA, if_neg hAB]
  rw [← hRHS_eq]
  symm
  refine Finset.sum_bij (fun t _ => cutInterval t) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    obtain ⟨hcut, huniv⟩ := cutInterval_isCutTuple hw hM t ht.1 ht.2.1 ht.2.2.1
    exact ⟨hcut, huniv, ht.2.2.2⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    obtain ⟨hcut, huniv⟩ := cutInterval_isCutTuple hw hM t₁ ht₁.1 ht₁.2.1 ht₁.2.2.1
    obtain ⟨t₀, _, huniq⟩ := cutTuple_eq_cutInterval hw hM (cutInterval t₁) hcut huniv
    have h1 := huniq t₁ ⟨ht₁.1, ht₁.2.1, ht₁.2.2.1, rfl⟩
    have h2 := huniq t₂ ⟨ht₂.1, ht₂.2.1, ht₂.2.2.1, heq.symm⟩
    exact h1.trans h2.symm
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨t, ⟨hmono, h0, hlast, hcut_eq⟩, _⟩ :=
      cutTuple_eq_cutInterval hw hM S hS.1 hS.2.1
    refine ⟨t, ?_, hcut_eq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hmono, h0, hlast, hcut_eq.symm ▸ hS.2.2⟩
  · intro t _
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [wordUnion_eq_biUnion_cutInterval]

private lemma map_biUnion_eq {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (g : α → Finset β) (f : β ↪ γ) :
    (s.biUnion g).map f = s.biUnion (fun a => (g a).map f) := by
  ext y
  simp only [Finset.mem_map, Finset.mem_biUnion]
  exact ⟨fun ⟨a, ⟨i, hi, ha⟩, hfa⟩ => ⟨i, hi, a, ha, hfa⟩,
    fun ⟨i, hi, a, ha, hfa⟩ => ⟨a, ⟨i, hi, ha⟩, hfa⟩⟩

private lemma pair4_merge_cutDiag_ind_erase {N : ℕ} (hN : 0 < N)
    (s : List (Fin 4)) (hs : 0 < s.length)
    (p q : ℕ) (a b : Chain (N + 1)) (v : Fin (N + 1)) :
    pair4 (filtCoeff p q a b)
      (merge s (cutDiag s.length (N + 1) (ind (Finset.univ.erase v)))) =
      wordAction s p q N (restrictData v a) (restrictData v b) := by
  rw [← pair4_merge_cutDiag_ind_univ hN s hs p q (restrictData v a) (restrictData v b)]
  have hcollapse : ∀ {M : ℕ} (W : Finset (Fin M)) (a' b' : Chain M),
      pair4 (filtCoeff p q a' b') (merge s (cutDiag s.length M (ind W))) =
      ∑ S : Fin s.length → Finset (Fin M),
        if IsCutTuple S ∧ Finset.univ.biUnion S = W ∧
           (∀ j j' : Fin s.length, j ≠ j' → s.get j = s.get j' → Disjoint (S j) (S j'))
        then ∏ l : Fin 4, filtCoeff p q a' b' l
          ((Finset.univ.filter (fun j : Fin s.length => s.get j = l)).biUnion S)
        else 0 := by
    intro M W a' b'
    unfold pair4 merge cutDiag ind
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    let U₀ : Fin 4 → Finset (Fin M) :=
      fun l => (Finset.univ.filter (fun j : Fin s.length => s.get j = l)).biUnion S
    rw [Finset.sum_eq_single U₀]
    · by_cases h1 : IsCutTuple S ∧ Finset.univ.biUnion S = W ∧
          (∀ j j' : Fin s.length, j ≠ j' → s.get j = s.get j' → Disjoint (S j) (S j'))
      · simp [U₀, h1.1, h1.2.1, h1.2.2]
      · simp only [if_neg h1]
        split_ifs with ha hb hc
        · exact (h1 ⟨hb, hc, ha.1⟩).elim
        · simp
        · simp
        · simp
    · intro U _ hne
      have hnot : ¬ ∀ l : Fin 4, U₀ l = U l := fun h => hne (funext h).symm
      rw [if_neg (fun h => hnot h.2), zero_mul]
    · intro h; exact (h (Finset.mem_univ U₀)).elim
  rw [hcollapse, hcollapse, ← Finset.sum_filter, ← Finset.sum_filter]
  let emb := (Fin.succAboveOrderEmb v).toEmbedding
  have hemb_apply : ∀ y : Fin N, emb y = v.succAbove y := fun _ => rfl
  have hemb_range : Finset.univ.map emb = Finset.univ.erase v := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true, hemb_apply]
    constructor
    · rintro ⟨y, rfl⟩; exact Fin.succAbove_ne v y
    · intro hx; exact Fin.exists_succAbove_eq hx
  symm
  refine Finset.sum_bij (fun S _ => fun j => (S j).map emb) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    refine ⟨⟨fun i => (hS.1.1 i).map, ?_, ?_⟩, ?_, ?_⟩
    · intro i j hij x hx y hy
      rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
      rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
      exact (Fin.succAboveOrderEmb v).monotone (hS.1.2.1 i j hij x' hx' y' hy')
    · intro i j hij
      rcases hS.1.2.2 i j hij with ⟨z, hz⟩
      rw [Finset.mem_inter] at hz
      exact ⟨emb z, Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem emb hz.1, Finset.mem_map_of_mem emb hz.2⟩⟩
    · rw [← map_biUnion_eq, hS.2.1, hemb_range]
    · intro j j' hne hget
      exact (Finset.disjoint_map emb).mpr (hS.2.2 j j' hne hget)
  · intro S₁ _ S₂ _ heq
    funext j
    exact Finset.map_injective emb (congrFun heq j)
  · intro S' hS'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS'
    have hnotv : ∀ j : Fin s.length, v ∉ S' j := by
      intro j hv
      have hmem : v ∈ Finset.univ.biUnion S' :=
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hv⟩
      rw [hS'.2.1] at hmem
      exact (Finset.mem_erase.mp hmem).1 rfl
    let S : Fin s.length → Finset (Fin N) :=
      fun j => (S' j).preimage emb (fun a _ b _ h => emb.injective h)
    have hmapS : (fun j => (S j).map emb) = S' := by
      funext j
      ext x
      simp only [S, Finset.mem_map, Finset.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx
        have hne : x ≠ v := fun h => hnotv j (h ▸ hx)
        obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨y, hx, rfl⟩
    refine ⟨S, ?_, hmapS⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i
      rcases hS'.1.1 i with ⟨x, hx⟩
      have hne : x ≠ v := fun h => hnotv i (h ▸ hx)
      obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨y, Finset.mem_preimage.mpr hx⟩
    · intro i j hij x hx y hy
      have hle := hS'.1.2.1 i j hij (emb x) (Finset.mem_preimage.mp hx) (emb y) (Finset.mem_preimage.mp hy)
      exact (Fin.succAboveOrderEmb v).le_iff_le.mp hle
    · intro i j hij
      rcases hS'.1.2.2 i j hij with ⟨x, hx⟩
      rw [Finset.mem_inter] at hx
      have hne : x ≠ v := fun h => hnotv i (h ▸ hx.1)
      obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_preimage.mpr hx.1, Finset.mem_preimage.mpr hx.2⟩⟩
    · apply Finset.map_injective emb
      rw [map_biUnion_eq, hemb_range]
      convert hS'.2.1 using 1
      refine Finset.biUnion_congr rfl fun j _ => congrFun hmapS j
    · intro j j' hne hget
      rw [← Finset.disjoint_map emb]
      have h1 := congrFun hmapS j
      have h2 := congrFun hmapS j'
      rw [h1, h2]
      exact hS'.2.2 j j' hne hget
  · intro S _
    refine Finset.prod_congr rfl fun l _ => ?_
    dsimp only
    rw [← map_biUnion_eq]
    unfold filtCoeff
    rw [Finset.card_map]
    fin_cases l <;> rfl

/-! ### Section 7: Boundary of top simplex and final assembly -/

private lemma bdry_ind_univ {N : ℕ} (hN : 0 < N) :
    bdry (ind (Finset.univ : Finset (Fin (N + 1)))) =
      fun U => ∑ v : Fin (N + 1), ind (Finset.univ.erase v) U := by
  funext U
  by_cases hU : U = ∅
  · subst hU
    simp only [bdry, ↓reduceIte, ind]
    symm
    refine Finset.sum_eq_zero fun v _ => ?_
    have hne : (Finset.univ.erase v : Finset (Fin (N + 1))) ≠ ∅ := by
      intro h
      have hc := congrArg Finset.card h
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hc
      simp at hc
      omega
    simp [hne.symm]
  · simp only [bdry, if_neg hU, ind]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ U
    · rw [if_pos hv]
      have hne : U ≠ Finset.univ.erase v := fun h => (Finset.mem_erase.mp (h ▸ hv)).1 rfl
      rw [if_neg hne]
    · rw [if_neg hv]
      have hiff : insert v U = Finset.univ ↔ U = Finset.univ.erase v := by
        constructor
        · intro h
          ext x
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · intro hx; exact fun hxv => hv (hxv ▸ hx)
          · intro hxv
            have hmem : x ∈ insert v U := by rw [h]; exact Finset.mem_univ x
            exact (Finset.mem_insert.mp hmem).resolve_left hxv
        · intro h
          rw [h, Finset.insert_erase (Finset.mem_univ v)]
      by_cases h : insert v U = Finset.univ
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

private lemma cutDiag_sum {L M : ℕ} {ι : Type*} (t : Finset ι) (c : ι → Chain M) :
    cutDiag L M (fun U => ∑ i ∈ t, c i U) = fun S => ∑ i ∈ t, cutDiag L M (c i) S := by
  funext S
  unfold cutDiag
  by_cases h : IsCutTuple S <;> simp [h]

private lemma wordAction_eq_zero_of_lt_four {M : ℕ} (s : List (Fin 4)) (hs : s.length < 4)
    (p q : ℕ) (a b : Chain M) :
    wordAction s p q M a b = 0 := by
  have hex : ∃ l : Fin 4, l ∉ s := by
    by_contra hall
    push_neg at hall
    have hsub : (Finset.univ : Finset (Fin 4)) ⊆ s.toFinset := fun l _ => List.mem_toFinset.mpr (hall l)
    have hcard := Finset.card_le_card hsub
    have hle : s.toFinset.card ≤ s.length := List.toFinset_card_le s
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  rcases hex with ⟨l, hl⟩
  unfold wordAction
  refine Finset.sum_eq_zero fun t _ => ?_
  split_ifs with hM hcond
  · have hemp : wordUnion s t l = ∅ := by
      ext x
      simp only [wordUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty,
        iff_false, not_exists, not_and]
      intro j hj _ _
      exact hl (hj ▸ List.get_mem s j)
    rcases hcond with ⟨-, -, -, -, hc0, hc1, hc2, hc3⟩
    fin_cases l
    · rw [hemp] at hc0; simp at hc0
    · rw [hemp] at hc1; simp at hc1
    · rw [hemp] at hc2; simp at hc2
    · rw [hemp] at hc3; simp at hc3
  · rfl
  · rfl

private lemma boundaryAction_eq_sum_eraseIdx {M : ℕ} (s : List (Fin 4)) (p q : ℕ) (a b : Chain M) :
    boundaryAction s p q M a b =
      ∑ k : Fin s.length, wordAction (s.eraseIdx k.1) p q M a b := by
  unfold boundaryAction wordBoundary
  rw [List.map_map]
  simp only [Function.comp_def]
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.eraseIdx_eq_take_drop_succ]

/-- Main theorem (`M4C1A1C1`): positive-dimensional word-action coboundary identity
from `JoinBoundaryStatement` and `CutDiagonalChainMapStatement`. -/
theorem word_assemble_positive
    (hJoin : JoinBoundaryStatement)
    (hDiag : CutDiagonalChainMapStatement) :
    WordCoboundaryPositiveStatement := by
  intro s p q N hN a b ha hb
  by_cases hlen : s.length < 4
  · have hlhs : (∑ v : Fin (N + 1),
        wordAction s p q N (restrictData v a) (restrictData v b)) = 0 :=
      Finset.sum_eq_zero fun v _ => wordAction_eq_zero_of_lt_four s hlen p q _ _
    have hrhs : boundaryAction s p q (N + 1) a b = 0 := by
      rw [boundaryAction_eq_sum_eraseIdx]
      refine Finset.sum_eq_zero fun k _ => wordAction_eq_zero_of_lt_four _ ?_ p q a b
      rw [List.length_eraseIdx_of_lt k.2]
      omega
    rw [hlhs, hrhs]
  · have hge4 : 4 ≤ s.length := Nat.le_of_not_lt hlen
    let n := s.length - 1
    have hs : s.length = n + 1 := by omega
    have hn : 0 < n := by omega
    have hspos : 0 < s.length := by omega
    have hM : 0 < N + 1 := Nat.succ_pos N
    let f := filtCoeff p q a b
    let cTop : Chain (N + 1) := ind (Finset.univ : Finset (Fin (N + 1)))
    have hcTop_norm : IsNorm cTop := isNorm_ind Finset.univ_nonempty.ne_empty
    have hLHS :
        (∑ v : Fin (N + 1), wordAction s p q N (restrictData v a) (restrictData v b)) =
        pair4 f (merge s (cutDiag s.length (N + 1) (bdry cTop))) := by
      calc (∑ v : Fin (N + 1), wordAction s p q N (restrictData v a) (restrictData v b))
          = ∑ v : Fin (N + 1),
              pair4 f (merge s (cutDiag s.length (N + 1) (ind (Finset.univ.erase v)))) := by
            refine Finset.sum_congr rfl fun v _ =>
              (pair4_merge_cutDiag_ind_erase hN s hspos p q a b v).symm
        _ = pair4 f (merge s (cutDiag s.length (N + 1)
              (fun U => ∑ v : Fin (N + 1), ind (Finset.univ.erase v) U))) := by
            rw [cutDiag_sum, merge_sum, pair4_sum]
        _ = pair4 f (merge s (cutDiag s.length (N + 1) (bdry cTop))) := by
            rw [bdry_ind_univ hN]
    have hw_norm : IsNormT (cutDiag s.length (N + 1) cTop) := by
      intro S ⟨j, hj⟩
      unfold cutDiag
      rw [if_neg]
      intro hcut
      exact (Finset.nonempty_iff_ne_empty.mp (hcut.1 j)) hj
    rw [hLHS, ← hDiag s.length (N + 1) cTop hcTop_norm]
    rw [pair4_merge_dTensor_eq hJoin ha hb s hs (cutDiag s.length (N + 1) cTop) hw_norm]
    have hcast_cut : castTChain hs (cutDiag s.length (N + 1) cTop) = cutDiag (n + 1) (N + 1) cTop := by
      funext S
      unfold castTChain cutDiag
      have hcut_iff : IsCutTuple (fun j : Fin s.length => S (j.cast hs)) ↔ IsCutTuple S := by
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun i => by simpa using h1 (i.cast hs.symm),
            fun i j hij => by simpa using h2 (i.cast hs.symm) (j.cast hs.symm) hij,
            fun i j hij => by simpa using h3 (i.cast hs.symm) (j.cast hs.symm) hij⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun i => h1 (i.cast hs),
            fun i j hij => h2 (i.cast hs) (j.cast hs) hij,
            fun i j hij => h3 (i.cast hs) (j.cast hs) hij⟩
      have hbiU : Finset.univ.biUnion (fun j : Fin s.length => S (j.cast hs)) = Finset.univ.biUnion S := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj⟩ => ⟨j.cast hs, hj⟩, fun ⟨j, hj⟩ => ⟨j.cast hs.symm, by simpa using hj⟩⟩
      by_cases h : IsCutTuple S
      · rw [if_pos (hcut_iff.mpr h), if_pos h, hbiU]
      · rw [if_neg (fun h' => h (hcut_iff.mp h')), if_neg h]
    rw [hcast_cut]
    rw [boundaryAction_eq_sum_eraseIdx]
    refine Fintype.sum_equiv (finCongr hs.symm) _ _ fun k => ?_
    have hhs' : (s.eraseIdx k.1).length = n := length_eraseIdx_eq hs k
    rw [contractAug_cutDiag hn k cTop]
    have hcast_cut' : castTChain hhs'.symm (cutDiag n (N + 1) cTop) =
        cutDiag (s.eraseIdx k.1).length (N + 1) cTop := by
      funext S
      unfold castTChain cutDiag
      have hcut_iff : IsCutTuple (fun j : Fin n => S (j.cast hhs'.symm)) ↔ IsCutTuple S := by
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun i => by simpa using h1 (i.cast hhs'),
            fun i j hij => by simpa using h2 (i.cast hhs') (j.cast hhs') hij,
            fun i j hij => by simpa using h3 (i.cast hhs') (j.cast hhs') hij⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun i => h1 (i.cast hhs'.symm),
            fun i j hij => h2 (i.cast hhs'.symm) (j.cast hhs'.symm) hij,
            fun i j hij => h3 (i.cast hhs'.symm) (j.cast hhs'.symm) hij⟩
      have hbiU : Finset.univ.biUnion (fun j : Fin n => S (j.cast hhs'.symm)) = Finset.univ.biUnion S := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj⟩ => ⟨j.cast hhs'.symm, hj⟩, fun ⟨j, hj⟩ => ⟨j.cast hhs', by simpa using hj⟩⟩
      by_cases h : IsCutTuple S
      · rw [if_pos (hcut_iff.mpr h), if_pos h, hbiU]
      · rw [if_neg (fun h' => h (hcut_iff.mp h')), if_neg h]
    rw [hcast_cut']
    have hpos' : 0 < (s.eraseIdx k.1).length := by omega
    exact pair4_merge_cutDiag_ind_univ hM (s.eraseIdx k.1) hpos' p q a b

end

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary
