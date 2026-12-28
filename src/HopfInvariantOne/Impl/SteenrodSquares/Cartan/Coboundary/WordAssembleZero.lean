import HopfInvariantOne.Specs.WordCoboundarySplit

/-!
# Zero-vertex boundary case of the word-action coboundary identity (`M4C1A1C0`)

We prove `WordCoboundaryZeroStatement`: for any word `s : List (Fin 4)` and
degrees `p q : ℕ`, both sides of the `N = 0` word-action coboundary identity
vanish over `ZMod 2`:
- On the left, `wordAction s p q 0` is identically `0` because `¬ (0 < 0)`.
- On the right, for any word `w`, `wordAction w p q 1 a b` is non-zero only when
  `p = 0`, `q = 0`, `w.Nodup`, and every label `l : Fin 4` occurs in `w`, in
  which case its value is the word-independent constant
  `a Finset.univ * a Finset.univ * b Finset.univ * b Finset.univ`.
  In `wordBoundary s`, if any one-letter deletion `s.eraseIdx k₁` has `Nodup`
  and contains all labels, then `x := s.get k₁` occurs with multiplicity `2` in
  `s`, and the valid deletions are precisely the indices `k` with `s.get k = x`.
  Hence there are either `0` or `2` non-zero terms, so the sum vanishes in
  `ZMod 2`.
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary

open scoped BigOperators
open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.WordCoboundarySplit

private lemma wordAction_zero_vertices (s : List (Fin 4)) (p q : ℕ)
    (a b : Finset (Fin 0) → ZMod 2) :
    wordAction s p q 0 a b = 0 := by
  unfold wordAction
  simp

private lemma cutInterval_fin1 {L : ℕ} (t : Fin (L + 1) → Fin 1) (j : Fin L) :
    cutInterval t j = Finset.univ := by
  ext x
  simp [cutInterval, Subsingleton.elim (t _) (0 : Fin 1), Subsingleton.elim x (0 : Fin 1)]

private lemma wordUnion_fin1 (w : List (Fin 4)) (t : Fin (w.length + 1) → Fin 1) (l : Fin 4) :
    wordUnion w t l = if l ∈ w then Finset.univ else ∅ := by
  ext x
  simp only [wordUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  have hx : x = 0 := Subsingleton.elim x 0
  subst hx
  split_ifs with hl
  · simp only [Finset.mem_univ, iff_true]
    rw [List.mem_iff_get] at hl
    rcases hl with ⟨j, hj⟩
    refine ⟨j, hj, ?_, ?_⟩
    · simp [Subsingleton.elim (t _) (0 : Fin 1)]
    · simp [Subsingleton.elim (t _) (0 : Fin 1)]
  · simp only [Finset.not_mem_empty, iff_false]
    rintro ⟨j, hj, -, -⟩
    exact hl (hj ▸ List.get_mem w j)

private lemma wordUnion_fin1_card_eq (w : List (Fin 4)) (t : Fin (w.length + 1) → Fin 1)
    (l : Fin 4) (r : ℕ) :
    (wordUnion w t l).card = r + 1 ↔ r = 0 ∧ l ∈ w := by
  rw [wordUnion_fin1]
  split_ifs with hl
  · simp [hl]
  · simp [hl]

private lemma wordAction_one_vertex (w : List (Fin 4)) (p q : ℕ)
    (a b : Finset (Fin 1) → ZMod 2) :
    wordAction w p q 1 a b =
      if (p = 0 ∧ q = 0 ∧ w.Nodup ∧ ∀ l : Fin 4, l ∈ w) then
        a Finset.univ * a Finset.univ * b Finset.univ * b Finset.univ
      else 0 := by
  classical
  unfold wordAction
  have huniq : ∀ t : Fin (w.length + 1) → Fin 1, t = fun _ => 0 :=
    fun t => funext fun _ => Subsingleton.elim _ _
  rw [Fintype.sum_eq_single (fun _ : Fin (w.length + 1) => (0 : Fin 1))
    (fun t ht => (ht (huniq t)).elim)]
  have hpos : 0 < 1 := Nat.zero_lt_one
  rw [dif_pos hpos]
  let t0 : Fin (w.length + 1) → Fin 1 := fun _ => 0
  have hmono : Monotone t0 := fun _ _ _ => le_rfl
  have h0 : t0 ⟨0, Nat.succ_pos w.length⟩ = ⟨0, hpos⟩ := rfl
  have hlast : t0 ⟨w.length, Nat.lt_succ_self w.length⟩ = ⟨1 - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ :=
    rfl
  have hdisj :
      (∀ j j' : Fin w.length, j ≠ j' → w.get j = w.get j' →
        Disjoint (cutInterval t0 j) (cutInterval t0 j')) ↔ w.Nodup := by
    rw [List.nodup_iff_injective_get]
    constructor
    · intro h j j' hget
      by_contra hne
      have hd := h j j' hne hget
      rw [cutInterval_fin1, cutInterval_fin1] at hd
      exact Finset.disjoint_left.mp hd (Finset.mem_univ (0 : Fin 1)) (Finset.mem_univ (0 : Fin 1))
    · intro hinj j j' hne hget
      exact (hne (hinj hget)).elim
  have hcond :
      (Monotone t0 ∧
        t0 ⟨0, Nat.succ_pos w.length⟩ = ⟨0, hpos⟩ ∧
        t0 ⟨w.length, Nat.lt_succ_self w.length⟩ = ⟨1 - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ ∧
        (∀ j j' : Fin w.length, j ≠ j' → w.get j = w.get j' →
          Disjoint (cutInterval t0 j) (cutInterval t0 j')) ∧
        (wordUnion w t0 f0).card = p + 1 ∧
        (wordUnion w t0 f1).card = p + 1 ∧
        (wordUnion w t0 f2).card = q + 1 ∧
        (wordUnion w t0 f3).card = q + 1) ↔
      (p = 0 ∧ q = 0 ∧ w.Nodup ∧ ∀ l : Fin 4, l ∈ w) := by
    rw [hdisj, wordUnion_fin1_card_eq, wordUnion_fin1_card_eq,
      wordUnion_fin1_card_eq, wordUnion_fin1_card_eq]
    constructor
    · rintro ⟨-, -, -, hnd, ⟨hp, hf0⟩, ⟨-, hf1⟩, ⟨hq, hf2⟩, ⟨-, hf3⟩⟩
      refine ⟨hp, hq, hnd, fun l => ?_⟩
      fin_cases l <;> assumption
    · rintro ⟨hp, hq, hnd, hall⟩
      exact ⟨hmono, h0, hlast, hnd, ⟨hp, hall f0⟩, ⟨hp, hall f1⟩, ⟨hq, hall f2⟩, ⟨hq, hall f3⟩⟩
  by_cases hP : p = 0 ∧ q = 0 ∧ w.Nodup ∧ ∀ l : Fin 4, l ∈ w
  · rw [if_pos (hcond.mpr hP), if_pos hP]
    rcases hP with ⟨-, -, -, hall⟩
    simp [wordUnion_fin1, hall]
  · rw [if_neg (fun h => hP (hcond.mp h)), if_neg hP]

private lemma perm_cons_eraseIdx {α : Type*} (s : List α) (k : Fin s.length) :
    s.Perm (s.get k :: s.eraseIdx k.1) := by
  have hsplit : s = s.take k.1 ++ s.get k :: s.drop (k.1 + 1) := by
    have h1 := List.take_append_drop k.1 s
    have h2 : s.drop k.1 = s.get k :: s.drop (k.1 + 1) := List.drop_eq_getElem_cons k.2
    rw [← h2, h1]
  have herase : s.eraseIdx k.1 = s.take k.1 ++ s.drop (k.1 + 1) :=
    List.eraseIdx_eq_take_drop_succ s k.1
  rw [herase]
  conv_lhs => rw [hsplit]
  exact List.perm_middle

private lemma count_eq_card_filter_get {α : Type*} [DecidableEq α] (s : List α) (x : α) :
    s.count x = (Finset.univ.filter (fun k : Fin s.length => s.get k = x)).card := by
  induction s with
  | nil => simp
  | cons a t ih =>
    rw [List.count_cons, ih, Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert,
      Finset.filter_map]
    simp only [Function.comp_def, List.get_cons_zero]
    change (Finset.univ.filter (fun k : Fin t.length => t.get k = x)).card +
        (if (a == x) = true then 1 else 0) =
      (if a = x then
        insert 0 (Finset.map (Fin.succEmb t.length)
          (Finset.univ.filter fun k : Fin t.length => t.get k = x))
      else
        Finset.map (Fin.succEmb t.length)
          (Finset.univ.filter fun k : Fin t.length => t.get k = x)).card
    by_cases hax : a = x
    · subst hax
      have hnotmem : (0 : Fin (t.length + 1)) ∉
          Finset.map (Fin.succEmb t.length)
            (Finset.univ.filter fun k : Fin t.length => t.get k = a) := by
        simp [Fin.succ_ne_zero]
      rw [if_pos rfl, beq_self_eq_true, if_pos rfl, Finset.card_insert_of_not_mem hnotmem,
        Finset.card_map]
    · rw [if_neg hax, beq_eq_false_iff_ne.mpr hax, if_neg Bool.false_ne_true, Finset.card_map,
        Nat.add_zero]

private lemma boundaryAction_one_vertex (s : List (Fin 4)) (p q : ℕ)
    (a b : Finset (Fin 1) → ZMod 2) :
    boundaryAction s p q 1 a b = 0 := by
  classical
  unfold boundaryAction wordBoundary
  rw [List.map_map]
  simp only [Function.comp_def]
  have hsum :
      ((List.range s.length).map
          (fun k => wordAction (s.take k ++ s.drop (k + 1)) p q 1 a b)).sum =
        ∑ k : Fin s.length, wordAction (s.eraseIdx k.1) p q 1 a b := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [List.eraseIdx_eq_take_drop_succ]
  rw [hsum]
  let C : ZMod 2 := a Finset.univ * a Finset.univ * b Finset.univ * b Finset.univ
  have hterm :
      (∑ k : Fin s.length, wordAction (s.eraseIdx k.1) p q 1 a b) =
        ∑ k : Fin s.length,
          if (p = 0 ∧ q = 0 ∧ (s.eraseIdx k.1).Nodup ∧ ∀ l : Fin 4, l ∈ s.eraseIdx k.1)
          then C else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    exact wordAction_one_vertex (s.eraseIdx k.1) p q a b
  rw [hterm]
  by_cases hpq : p = 0 ∧ q = 0
  · rcases hpq with ⟨hp, hq⟩
    subst hp; subst hq
    let S : Finset (Fin s.length) :=
      Finset.univ.filter fun k : Fin s.length =>
        (s.eraseIdx k.1).Nodup ∧ ∀ l : Fin 4, l ∈ s.eraseIdx k.1
    have hSsum :
        (∑ k : Fin s.length,
            if (0 = 0 ∧ 0 = 0 ∧ (s.eraseIdx k.1).Nodup ∧ ∀ l : Fin 4, l ∈ s.eraseIdx k.1)
            then C else 0) = (S.card : ZMod 2) * C := by
      rw [← Finset.sum_filter]
      have hfilt :
          (Finset.univ.filter fun k : Fin s.length =>
              0 = 0 ∧ 0 = 0 ∧ (s.eraseIdx k.1).Nodup ∧ ∀ l : Fin 4, l ∈ s.eraseIdx k.1) = S := by
        ext k
        simp [S]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    rw [hSsum]
    by_cases hne : S.Nonempty
    · rcases hne with ⟨k₁, hk₁⟩
      have hk₁' : (s.eraseIdx k₁.1).Nodup ∧ ∀ l : Fin 4, l ∈ s.eraseIdx k₁.1 := by
        simpa [S] using hk₁
      let x : Fin 4 := s.get k₁
      have hx_mem : x ∈ s.eraseIdx k₁.1 := hk₁'.2 x
      have hx_cnt_erase : (s.eraseIdx k₁.1).count x = 1 :=
        List.count_eq_one_of_mem hk₁'.1 hx_mem
      have hx_cnt : s.count x = 2 := by
        have hperm := perm_cons_eraseIdx s k₁
        rw [hperm.count_eq, List.count_cons_self, hx_cnt_erase]
      have hSeq : S = Finset.univ.filter (fun k : Fin s.length => s.get k = x) := by
        ext k
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hnd, _⟩
          have hperm := perm_cons_eraseIdx s k
          have hcnt : s.count x = (s.eraseIdx k.1).count x + (if s.get k == x then 1 else 0) := by
            rw [hperm.count_eq, List.count_cons]
          have hle : (s.eraseIdx k.1).count x ≤ 1 := List.nodup_iff_count_le_one.mp hnd x
          by_contra hne_x
          have hbeq : (s.get k == x) = false := beq_eq_false_iff_ne.mpr hne_x
          rw [hbeq, if_neg Bool.false_ne_true, Nat.add_zero] at hcnt
          omega
        · intro hget
          have hperm1 := perm_cons_eraseIdx s k₁
          have hperm2 := perm_cons_eraseIdx s k
          rw [hget] at hperm2
          have hcons : (x :: s.eraseIdx k.1).Perm (x :: s.eraseIdx k₁.1) :=
            hperm2.symm.trans hperm1
          have herase : (s.eraseIdx k.1).Perm (s.eraseIdx k₁.1) := hcons.cons_inv
          exact ⟨herase.nodup_iff.mpr hk₁'.1, fun l => herase.mem_iff.mpr (hk₁'.2 l)⟩
      have hcard : S.card = 2 := by
        rw [hSeq, ← count_eq_card_filter_get, hx_cnt]
      rw [hcard]
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h2, zero_mul]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]
    rintro ⟨hp, hq, -, -⟩
    exact hpq ⟨hp, hq⟩

/-- Proof of `WordCoboundaryZeroStatement` (`M4C1A1C0`). -/
theorem word_assemble_zero : WordCoboundaryZeroStatement := by
  intro s p q a b _ _
  have hlhs :
      (∑ v : Fin 1, wordAction s p q 0 (restrictData v a) (restrictData v b)) = 0 := by
    simp [wordAction_zero_vertices]
  rw [hlhs, boundaryAction_one_vertex]

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary
