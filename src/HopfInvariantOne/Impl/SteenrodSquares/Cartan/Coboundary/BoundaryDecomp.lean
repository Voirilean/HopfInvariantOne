import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitnessAux

/-!
# Word-boundary decomposition for the explicit table-reduction Cartan witness (`M4C1A2A`)

We prove `boundary_decomp`: for all `p q K` with `K ≤ p + q`, `0 < p + q + K`,
and cochain data `a, b` on `Fin (p + q + K + 1)`,
```
((zWords (p + q - K)).map (fun s => boundaryAction s p q (p + q + K + 1) a b)).sum
  = trFSum p q K a b + concatSum p q K a b
```
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary

open scoped BigOperators
open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux

/-! ## Helper list sum lemmas -/

private lemma list_map_add_sum {α : Type*} (l : List α) (f g : α → ZMod 2) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

private lemma list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma list_sum_map_range {β : Type*} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

/-! ## Section 1: Symmetry and degeneracy of `wordAction` -/

private def swap01 (x : Fin 4) : Fin 4 :=
  if x = f0 then f1 else if x = f1 then f0 else x

private def swap23 (x : Fin 4) : Fin 4 :=
  if x = f2 then f3 else if x = f3 then f2 else x

private def swapBoth (x : Fin 4) : Fin 4 :=
  swap01 (swap23 x)

private lemma swap01_involutive : Function.Involutive swap01 := by
  intro x; fin_cases x <;> decide

private lemma swap23_involutive : Function.Involutive swap23 := by
  intro x; fin_cases x <;> decide

private lemma swap01_injective : Function.Injective swap01 := swap01_involutive.injective
private lemma swap23_injective : Function.Injective swap23 := swap23_involutive.injective

private lemma wordUnion_map_bij (s : List (Fin 4)) {N : ℕ} (f : Fin 4 → Fin 4)
    (hf : Function.Involutive f) (t : Fin ((s.map f).length + 1) → Fin N) (l : Fin 4) :
    wordUnion (s.map f) t l =
      wordUnion s (fun i => t (i.cast (by simp))) (f l) := by
  ext x
  simp only [wordUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    refine ⟨j.cast (by simp), ?_, h1, h2⟩
    have hj' : f (s.get (j.cast (by simp))) = l := by simpa using hj
    rw [← hj', hf]
  · rintro ⟨j, hj, h1, h2⟩
    refine ⟨j.cast (by simp), ?_, h1, h2⟩
    have hget : (s.map f).get (j.cast (by simp)) = f (s.get j) := by simp
    rw [hget, hj, hf]

private lemma wordAction_map_swap01 (s : List (Fin 4)) (p q N : ℕ)
    (a b : Finset (Fin N) → ZMod 2) :
    wordAction (s.map swap01) p q N a b = wordAction s p q N a b := by
  classical
  unfold wordAction
  have hlen : (s.map swap01).length = s.length := List.length_map _ _
  refine Fintype.sum_equiv
    (Equiv.arrowCongr (finCongr (by rw [hlen])) (Equiv.refl (Fin N))) _ _ fun t => ?_
  by_cases hN : 0 < N
  · rw [dif_pos hN, dif_pos hN]
    let t' : Fin (s.length + 1) → Fin N := fun i => t (i.cast (by rw [hlen]))
    have ht' : (Equiv.arrowCongr (finCongr (by rw [hlen])) (Equiv.refl (Fin N))) t = t' := by
      ext i; rfl
    rw [ht']
    have hU0 : wordUnion (s.map swap01) t f0 = wordUnion s t' f1 := by
      simpa [t', swap01] using wordUnion_map_bij s swap01 swap01_involutive t f0
    have hU1 : wordUnion (s.map swap01) t f1 = wordUnion s t' f0 := by
      simpa [t', swap01] using wordUnion_map_bij s swap01 swap01_involutive t f1
    have hU2 : wordUnion (s.map swap01) t f2 = wordUnion s t' f2 := by
      simpa [t', swap01] using wordUnion_map_bij s swap01 swap01_involutive t f2
    have hU3 : wordUnion (s.map swap01) t f3 = wordUnion s t' f3 := by
      simpa [t', swap01] using wordUnion_map_bij s swap01 swap01_involutive t f3
    have hmono : Monotone t ↔ Monotone t' := by
      constructor
      · intro h i j hij; exact h hij
      · intro h i j hij
        have := @h (i.cast (by rw [hlen])) (j.cast (by rw [hlen])) hij
        simpa [t'] using this
    have h0 : t ⟨0, Nat.succ_pos _⟩ = ⟨0, hN⟩ ↔ t' ⟨0, Nat.succ_pos _⟩ = ⟨0, hN⟩ := Iff.rfl
    have hlast :
        t ⟨(s.map swap01).length, Nat.lt_succ_self _⟩ = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ↔
        t' ⟨s.length, Nat.lt_succ_self _⟩ = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by
      simp [t', hlen]
    have hcut : ∀ j : Fin (s.map swap01).length,
        cutInterval t j = cutInterval t' (j.cast hlen) := by
      intro j; ext x; simp [cutInterval, t']
    have hdisj :
        (∀ j j' : Fin (s.map swap01).length, j ≠ j' → (s.map swap01).get j = (s.map swap01).get j' →
          Disjoint (cutInterval t j) (cutInterval t j')) ↔
        (∀ j j' : Fin s.length, j ≠ j' → s.get j = s.get j' →
          Disjoint (cutInterval t' j) (cutInterval t' j')) := by
      constructor
      · intro h j j' hne hget
        have hne' : j.cast hlen.symm ≠ j'.cast hlen.symm := fun heq =>
          hne (Fin.ext (by simpa using congrArg Fin.val heq))
        have hget' : (s.map swap01).get (j.cast hlen.symm) = (s.map swap01).get (j'.cast hlen.symm) := by
          simpa using congrArg swap01 hget
        have := h (j.cast hlen.symm) (j'.cast hlen.symm) hne' hget'
        simpa [hcut] using this
      · intro h j j' hne hget
        have hne' : j.cast hlen ≠ j'.cast hlen := fun heq =>
          hne (Fin.ext (by simpa using congrArg Fin.val heq))
        have hget' : s.get (j.cast hlen) = s.get (j'.cast hlen) :=
          swap01_injective (by simpa using hget)
        rw [hcut j, hcut j']
        exact h (j.cast hlen) (j'.cast hlen) hne' hget'
    rw [hU0, hU1, hU2, hU3]
    have hiff :
        (Monotone t ∧
          t ⟨0, Nat.succ_pos _⟩ = ⟨0, hN⟩ ∧
          t ⟨(s.map swap01).length, Nat.lt_succ_self _⟩ = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ∧
          (∀ j j' : Fin (s.map swap01).length, j ≠ j' →
            (s.map swap01).get j = (s.map swap01).get j' →
            Disjoint (cutInterval t j) (cutInterval t j')) ∧
          (wordUnion s t' f1).card = p + 1 ∧
          (wordUnion s t' f0).card = p + 1 ∧
          (wordUnion s t' f2).card = q + 1 ∧
          (wordUnion s t' f3).card = q + 1) ↔
        (Monotone t' ∧
          t' ⟨0, Nat.succ_pos _⟩ = ⟨0, hN⟩ ∧
          t' ⟨s.length, Nat.lt_succ_self _⟩ = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ∧
          (∀ j j' : Fin s.length, j ≠ j' → s.get j = s.get j' →
            Disjoint (cutInterval t' j) (cutInterval t' j')) ∧
          (wordUnion s t' f0).card = p + 1 ∧
          (wordUnion s t' f1).card = p + 1 ∧
          (wordUnion s t' f2).card = q + 1 ∧
          (wordUnion s t' f3).card = q + 1) := by
      rw [hmono, h0, hlast, hdisj]
      tauto
    by_cases hP :
        (Monotone t' ∧
          t' ⟨0, Nat.succ_pos _⟩ = ⟨0, hN⟩ ∧
          t' ⟨s.length, Nat.lt_succ_self _⟩ = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ∧
          (∀ j j' : Fin s.length, j ≠ j' → s.get j = s.get j' →
            Disjoint (cutInterval t' j) (cutInterval t' j')) ∧
          (wordUnion s t' f0).card = p + 1 ∧
          (wordUnion s t' f1).card = p + 1 ∧
          (wordUnion s t' f2).card = q + 1 ∧
          (wordUnion s t' f3).card = q + 1)
    · rw [if_pos (hiff.mpr hP), if_pos hP]; ring
    · rw [if_neg (fun h => hP (hiff.mp h)), if_neg hP]
  · rw [dif_neg hN, dif_neg hN]

private lemma wordAction_map_swap23 (s : List (Fin 4)) (p q N : ℕ)
    (a b : Finset (Fin N) → ZMod 2) :
    wordAction (s.map swap23) p q N a b = wordAction s p q N a b := by
  classical
  unfold wordAction
  have hlen : (s.map swap23).length = s.length := List.length_map _ _
  refine Fintype.sum_equiv
    (Equiv.arrowCongr (finCongr (by rw [hlen])) (Equiv.refl (Fin N))) _ _ fun t => ?_
  by_cases hN : 0 < N
  · rw [dif_pos hN, dif_pos hN]
    let t' : Fin (s.length + 1) → Fin N := fun i => t (i.cast (by rw [hlen]))
    have ht' : (Equiv.arrowCongr (finCongr (by rw [hlen])) (Equiv.refl (Fin N))) t = t' := by
      ext i; rfl
    rw [ht']
    have hU0 : wordUnion (s.map swap23) t f0 = wordUnion s t' f0 := by
      simpa [t', swap23] using wordUnion_map_bij s swap23 swap23_involutive t f0
    have hU1 : wordUnion (s.map swap23) t f1 = wordUnion s t' f1 := by
      simpa [t', swap23] using wordUnion_map_bij s swap23 swap23_involutive t f1
    have hU2 : wordUnion (s.map swap23) t f2 = wordUnion s t' f3 := by
      simpa [t', swap23] using wordUnion_map_bij s swap23 swap23_involutive t f2
    have hU3 : wordUnion (s.map swap23) t f3 = wordUnion s t' f2 := by
      simpa [t', swap23] using wordUnion_map_bij s swap23 swap23_involutive t f3
    have hmono : Monotone t ↔ Monotone t' := by
      constructor
      · intro h i j hij; exact h hij
      · intro h i j hij
        have := @h (i.cast (by rw [hlen])) (j.cast (by rw [hlen])) hij
        simpa [t'] using this
    have h0 : t ⟨0, Nat.succ_pos _⟩ = ⟨0, hN⟩ ↔ t' ⟨0, Nat.succ_pos _⟩ = ⟨0, hN⟩ := Iff.rfl
    have hlast :
        t ⟨(s.map swap23).length, Nat.lt_succ_self _⟩ = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ↔
        t' ⟨s.length, Nat.lt_succ_self _⟩ = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by
      simp [t', hlen]
    have hcut : ∀ j : Fin (s.map swap23).length,
        cutInterval t j = cutInterval t' (j.cast hlen) := by
      intro j; ext x; simp [cutInterval, t']
    have hdisj :
        (∀ j j' : Fin (s.map swap23).length, j ≠ j' → (s.map swap23).get j = (s.map swap23).get j' →
          Disjoint (cutInterval t j) (cutInterval t j')) ↔
        (∀ j j' : Fin s.length, j ≠ j' → s.get j = s.get j' →
          Disjoint (cutInterval t' j) (cutInterval t' j')) := by
      constructor
      · intro h j j' hne hget
        have hne' : j.cast hlen.symm ≠ j'.cast hlen.symm := fun heq =>
          hne (Fin.ext (by simpa using congrArg Fin.val heq))
        have hget' : (s.map swap23).get (j.cast hlen.symm) = (s.map swap23).get (j'.cast hlen.symm) := by
          simpa using congrArg swap23 hget
        have := h (j.cast hlen.symm) (j'.cast hlen.symm) hne' hget'
        simpa [hcut] using this
      · intro h j j' hne hget
        have hne' : j.cast hlen ≠ j'.cast hlen := fun heq =>
          hne (Fin.ext (by simpa using congrArg Fin.val heq))
        have hget' : s.get (j.cast hlen) = s.get (j'.cast hlen) :=
          swap23_injective (by simpa using hget)
        rw [hcut j, hcut j']
        exact h (j.cast hlen) (j'.cast hlen) hne' hget'
    rw [hU0, hU1, hU2, hU3]
    have hiff :
        (Monotone t ∧
          t ⟨0, Nat.succ_pos _⟩ = ⟨0, hN⟩ ∧
          t ⟨(s.map swap23).length, Nat.lt_succ_self _⟩ = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ∧
          (∀ j j' : Fin (s.map swap23).length, j ≠ j' →
            (s.map swap23).get j = (s.map swap23).get j' →
            Disjoint (cutInterval t j) (cutInterval t j')) ∧
          (wordUnion s t' f0).card = p + 1 ∧
          (wordUnion s t' f1).card = p + 1 ∧
          (wordUnion s t' f3).card = q + 1 ∧
          (wordUnion s t' f2).card = q + 1) ↔
        (Monotone t' ∧
          t' ⟨0, Nat.succ_pos _⟩ = ⟨0, hN⟩ ∧
          t' ⟨s.length, Nat.lt_succ_self _⟩ = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ∧
          (∀ j j' : Fin s.length, j ≠ j' → s.get j = s.get j' →
            Disjoint (cutInterval t' j) (cutInterval t' j')) ∧
          (wordUnion s t' f0).card = p + 1 ∧
          (wordUnion s t' f1).card = p + 1 ∧
          (wordUnion s t' f2).card = q + 1 ∧
          (wordUnion s t' f3).card = q + 1) := by
      rw [hmono, h0, hlast, hdisj]
      tauto
    by_cases hP :
        (Monotone t' ∧
          t' ⟨0, Nat.succ_pos _⟩ = ⟨0, hN⟩ ∧
          t' ⟨s.length, Nat.lt_succ_self _⟩ = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ∧
          (∀ j j' : Fin s.length, j ≠ j' → s.get j = s.get j' →
            Disjoint (cutInterval t' j) (cutInterval t' j')) ∧
          (wordUnion s t' f0).card = p + 1 ∧
          (wordUnion s t' f1).card = p + 1 ∧
          (wordUnion s t' f2).card = q + 1 ∧
          (wordUnion s t' f3).card = q + 1)
    · rw [if_pos (hiff.mpr hP), if_pos hP]; ring
    · rw [if_neg (fun h => hP (hiff.mp h)), if_neg hP]
  · rw [dif_neg hN, dif_neg hN]

private lemma wordAction_map_swapBoth (s : List (Fin 4)) (p q N : ℕ)
    (a b : Finset (Fin N) → ZMod 2) :
    wordAction (s.map swapBoth) p q N a b = wordAction s p q N a b := by
  have h : s.map swapBoth = (s.map swap23).map swap01 := by
    rw [List.map_map]; rfl
  rw [h, wordAction_map_swap01, wordAction_map_swap23]

private def HasAdjEq (s : List (Fin 4)) : Prop :=
  ∃ (j : ℕ) (hj : j + 1 < s.length), s[j]'(Nat.lt_of_succ_lt hj) = s[j + 1]'hj

private lemma hasAdjEq_append_left {u v : List (Fin 4)} (h : HasAdjEq u) :
    HasAdjEq (u ++ v) := by
  rcases h with ⟨j, hj, heq⟩
  refine ⟨j, by simp; omega, ?_⟩
  rw [List.getElem_append_left (Nat.lt_of_succ_lt hj), List.getElem_append_left hj]
  exact heq

private lemma hasAdjEq_append_right {u v : List (Fin 4)} (h : HasAdjEq v) :
    HasAdjEq (u ++ v) := by
  rcases h with ⟨j, hj, heq⟩
  refine ⟨u.length + j, by simp; omega, ?_⟩
  rw [List.getElem_append_right (Nat.le_add_right _ _),
    List.getElem_append_right (by omega)]
  simpa [Nat.add_sub_cancel_left, Nat.add_assoc] using heq

private lemma hasAdjEq_seam {u v : List (Fin 4)} {c : Fin 4}
    (hu : u.getLast? = some c) (hv : v.head? = some c) :
    HasAdjEq (u ++ v) := by
  rw [List.getLast?_eq_some_iff] at hu
  rcases hu with ⟨xs, rfl⟩
  cases v with
  | nil => simp at hv
  | cons b v' =>
    simp only [List.head?_cons, Option.some.injEq] at hv
    subst hv
    refine ⟨xs.length, by simp, ?_⟩
    simp only [List.append_assoc, List.singleton_append]
    rw [List.getElem_append_right (Nat.le_refl _), List.getElem_append_right (Nat.le_succ _)]
    simp

private lemma wordAction_eq_zero_of_hasAdjEq {s : List (Fin 4)} (h : HasAdjEq s)
    (p q N : ℕ) (a b : Finset (Fin N) → ZMod 2) :
    wordAction s p q N a b = 0 := by
  classical
  rcases h with ⟨j, hj, heq⟩
  unfold wordAction
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases hN : 0 < N
  · rw [dif_pos hN, if_neg]
    rintro ⟨hmono, -, -, hdisj, -⟩
    let j1 : Fin s.length := ⟨j, Nat.lt_of_succ_lt hj⟩
    let j2 : Fin s.length := ⟨j + 1, hj⟩
    have hne : j1 ≠ j2 := by intro h; have := congrArg Fin.val h; dsimp [j1, j2] at this; omega
    have hget : s.get j1 = s.get j2 := heq
    have hd := hdisj j1 j2 hne hget
    let x : Fin N := t (Fin.succ j1)
    have hx1 : x ∈ cutInterval t j1 := by
      simp only [cutInterval, Finset.mem_filter, Finset.mem_univ, true_and, x]
      exact ⟨hmono (Nat.le_succ j), le_rfl⟩
    have hx2 : x ∈ cutInterval t j2 := by
      simp only [cutInterval, Finset.mem_filter, Finset.mem_univ, true_and, x]
      have hcast : Fin.castSucc j2 = Fin.succ j1 := Fin.ext rfl
      rw [hcast]
      exact ⟨le_rfl, hmono (Nat.le_succ (j + 1))⟩
    exact Finset.disjoint_left.mp hd hx1 hx2
  · rw [dif_neg hN]

private lemma wordUnion_eq_empty_of_not_mem {s : List (Fin 4)} {N : ℕ}
    (t : Fin (s.length + 1) → Fin N) {l : Fin 4} (hl : l ∉ s) :
    wordUnion s t l = ∅ := by
  ext x
  simp only [wordUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty,
    iff_false]
  rintro ⟨j, hj, -, -⟩
  exact hl (hj ▸ List.get_mem s j)

private lemma wordAction_eq_zero_of_not_mem {s : List (Fin 4)} {l : Fin 4} (hl : l ∉ s)
    (p q N : ℕ) (a b : Finset (Fin N) → ZMod 2) :
    wordAction s p q N a b = 0 := by
  classical
  unfold wordAction
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases hN : 0 < N
  · rw [dif_pos hN, if_neg]
    rintro ⟨-, -, -, -, h0, h1, h2, h3⟩
    have hempty := wordUnion_eq_empty_of_not_mem t hl
    fin_cases l
    · rw [hempty] at h0; simp at h0
    · rw [hempty] at h1; simp at h1
    · rw [hempty] at h2; simp at h2
    · rw [hempty] at h3; simp at h3
  · rw [dif_neg hN]

/-! ## Section 2: Block-wise `wordBoundary` and `zWords` decomposition -/

private lemma wordBoundary_append (u v : List (Fin 4)) :
    wordBoundary (u ++ v) =
      (wordBoundary u).map (· ++ v) ++ (wordBoundary v).map (u ++ ·) := by
  unfold wordBoundary
  rw [List.length_append, List.range_add, List.map_append, List.map_map, List.map_map,
    List.map_map]
  congr 1
  · refine List.map_congr_left fun k hk => ?_
    rw [List.mem_range] at hk
    simp only [Function.comp_def]
    rw [List.take_append_of_le_length (Nat.le_of_lt hk),
      List.drop_append_of_le_length hk, List.append_assoc]
  · refine List.map_congr_left fun k hk => ?_
    rw [List.mem_range] at hk
    simp only [Function.comp_def]
    have h1 : (u ++ v).take (u.length + k) = u ++ v.take k := by
      rw [List.take_append_eq_append_take, List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
    have h2 : (u ++ v).drop (u.length + k + 1) = v.drop (k + 1) := by
      rw [Nat.add_assoc, List.drop_append_eq_append_drop,
        List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left]
    rw [h1, h2, List.append_assoc]

private lemma sum_wordBoundary_append (u v pre suf : List (Fin 4)) (p q N : ℕ)
    (a b : Finset (Fin N) → ZMod 2) :
    ((wordBoundary (u ++ v)).map (fun x => wordAction (pre ++ x ++ suf) p q N a b)).sum =
      ((wordBoundary u).map (fun x => wordAction (pre ++ x ++ (v ++ suf)) p q N a b)).sum +
      ((wordBoundary v).map (fun x => wordAction ((pre ++ u) ++ x ++ suf) p q N a b)).sum := by
  rw [wordBoundary_append, List.map_append, List.sum_append, List.map_map, List.map_map]
  congr 1
  · congr 1; apply List.map_congr_left; intro x _; simp [List.append_assoc]
  · congr 1; apply List.map_congr_left; intro x _; simp [List.append_assoc]

private lemma wordBoundary_singleton (c : Fin 4) :
    wordBoundary [c] = [[]] := rfl

private lemma wordBoundary_pair (c0 c1 : Fin 4) :
    wordBoundary [c0, c1] = [[c1], [c0]] := rfl

private lemma listPow_succ_left (l : List (Fin 4)) (k : ℕ) :
    listPow l (k + 1) = l ++ listPow l k := by
  induction k with
  | zero => simp [listPow]
  | succ k ih =>
    calc listPow l (k + 2)
        = listPow l (k + 1) ++ l := rfl
      _ = (l ++ listPow l k) ++ l := by rw [ih]
      _ = l ++ (listPow l k ++ l) := List.append_assoc _ _ _
      _ = l ++ listPow l (k + 1) := rfl

private lemma listPow_pair_head? (c0 c1 : Fin 4) (k : ℕ) :
    (listPow [c0, c1] (k + 1)).head? = some c0 := by
  rw [listPow_succ_left]; rfl

private lemma listPow_pair_drop_one (c0 c1 : Fin 4) (k : ℕ) :
    [c1] ++ listPow [c0, c1] k = listPow [c1, c0] k ++ [c1] := by
  induction k with
  | zero => simp [listPow]
  | succ k ih =>
    calc [c1] ++ listPow [c0, c1] (k + 1)
        = ([c1] ++ listPow [c0, c1] k) ++ [c0, c1] := by simp [listPow, List.append_assoc]
      _ = (listPow [c1, c0] k ++ [c1]) ++ [c0, c1] := by rw [ih]
      _ = listPow [c1, c0] (k + 1) ++ [c1] := by simp [listPow, List.append_assoc]

private lemma listPow_map (f : Fin 4 → Fin 4) (l : List (Fin 4)) (k : ℕ) :
    (listPow l k).map f = listPow (l.map f) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [listPow, ih]

private lemma sum_wordBoundary_listPow_pair (c0 c1 : Fin 4) (m : ℕ)
    (pre suf : List (Fin 4)) (p q N : ℕ) (a b : Finset (Fin N) → ZMod 2) :
    ((wordBoundary (listPow [c0, c1] (m + 1))).map
        (fun u => wordAction (pre ++ u ++ suf) p q N a b)).sum =
      wordAction (pre ++ ([c1] ++ listPow [c0, c1] m) ++ suf) p q N a b +
      wordAction (pre ++ (listPow [c0, c1] m ++ [c0]) ++ suf) p q N a b := by
  induction m generalizing pre with
  | zero =>
    change ((wordBoundary [c0, c1]).map _).sum = _
    simp [wordBoundary_pair, listPow]
  | succ m ih =>
    rw [listPow_succ_left, sum_wordBoundary_append]
    simp only [wordBoundary_pair, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    have hzero1 :
        wordAction (pre ++ [c0] ++ (listPow [c0, c1] (m + 1) ++ suf)) p q N a b = 0 := by
      refine wordAction_eq_zero_of_hasAdjEq ?_ p q N a b
      rw [List.append_assoc]
      apply hasAdjEq_append_right
      rw [← List.append_assoc]
      apply hasAdjEq_append_left
      exact hasAdjEq_seam (c := c0) rfl (listPow_pair_head? c0 c1 m)
    rw [hzero1, add_zero, ih (pre ++ [c0, c1])]
    have hzero2 :
        wordAction ((pre ++ [c0, c1]) ++ ([c1] ++ listPow [c0, c1] m) ++ suf) p q N a b = 0 := by
      refine wordAction_eq_zero_of_hasAdjEq ?_ p q N a b
      apply hasAdjEq_append_left
      exact hasAdjEq_seam (c := c1) (by simp) rfl
    rw [hzero2, zero_add]
    congr 1
    · congr 1; simp [listPow_succ_left, List.append_assoc]
    · congr 1; simp [listPow_succ_left, List.append_assoc]

private def tailChar (m : ℕ) : Fin 4 :=
  if m % 2 = 1 then f2 else f3

private def tailList (k i : ℕ) : List (Fin 4) :=
  (List.range (i - k)).map (fun t => tailChar (k + 1 + t))

private lemma tailList_self (k : ℕ) : tailList k k = [] := by
  simp [tailList]

private lemma tailList_succ_right {k i : ℕ} (h : k ≤ i) :
    tailList k (i + 1) = tailList k i ++ [tailChar (i + 1)] := by
  unfold tailList
  have hsub : i + 1 - k = (i - k) + 1 := by omega
  rw [hsub, List.range_succ, List.map_append, List.map_singleton]
  have hidx : k + 1 + (i - k) = i + 1 := by omega
  rw [hidx]

private lemma tailList_succ_left {k i : ℕ} (h : k < i) :
    tailList k i = tailChar (k + 1) :: tailList (k + 1) i := by
  unfold tailList
  have hsub : i - k = (i - (k + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_def]
  congr 1; omega

private lemma tailChar_swap23 (m : ℕ) : swap23 (tailChar m) = tailChar (m + 1) := by
  unfold tailChar swap23
  by_cases h : m % 2 = 1
  · have h' : (m + 1) % 2 ≠ 1 := by omega
    simp [h, h']
  · have h' : (m + 1) % 2 = 1 := by omega
    simp [h, h']

private lemma tailChar_swapBoth (m : ℕ) : swapBoth (tailChar m) = tailChar (m + 1) := by
  unfold swapBoth
  rw [tailChar_swap23]
  unfold tailChar
  split_ifs <;> decide

private lemma tailList_map_swap23 (k i : ℕ) :
    (tailList k i).map swap23 = tailList (k + 1) (i + 1) := by
  unfold tailList
  rw [List.map_map]
  have hsub : i + 1 - (k + 1) = i - k := by omega
  rw [hsub]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_def, tailChar_swap23]
  congr 1; omega

private lemma tailList_map_swapBoth (k i : ℕ) :
    (tailList k i).map swapBoth = tailList (k + 1) (i + 1) := by
  unfold tailList
  rw [List.map_map]
  have hsub : i + 1 - (k + 1) = i - k := by omega
  rw [hsub]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_def, tailChar_swapBoth]
  congr 1; omega

private lemma mem_tailList_f2_or_f3 {k i : ℕ} {x : Fin 4} (hx : x ∈ tailList k i) :
    x = f2 ∨ x = f3 := by
  unfold tailList at hx
  rw [List.mem_map] at hx
  rcases hx with ⟨t, -, rfl⟩
  unfold tailChar
  split_ifs <;> simp

private lemma zWords_eq_flatMap (i : ℕ) :
    zWords i = (List.range (i + 1)).flatMap (fun k => (newWords k).map (· ++ tailList k i)) := by
  induction i with
  | zero =>
    simp [zWords, tailList_self, List.range_succ]
  | succ i ih =>
    rw [zWords, ih]
    conv_rhs => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, tailList_self]
    simp only [List.append_nil, List.map_id']
    congr 1
    rw [List.map_flatMap]
    refine List.flatMap_congr fun k hk => ?_
    rw [List.mem_range] at hk
    rw [List.map_map]
    refine List.map_congr_left fun w _ => ?_
    simp only [Function.comp_def]
    rw [List.append_assoc, tailList_succ_right (Nat.lt_succ_iff.mp hk)]
    rfl

private lemma sum_wordBoundary_tailList (w : List (Fin 4)) (k i : ℕ)
    (hlast : w.getLast? = some (tailChar k)) (hle : k ≤ i)
    (p q N : ℕ) (a b : Finset (Fin N) → ZMod 2) :
    ((wordBoundary (tailList k i)).map
        (fun y => wordAction (w ++ y) p q N a b)).sum =
      if k < i then wordAction (w ++ tailList k (i - 1)) p q N a b else 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, i = k + d := ⟨i - k, by omega⟩
  clear hle
  induction d generalizing w k with
  | zero =>
    simp [tailList_self, wordBoundary]
  | succ d ih =>
    cases d with
    | zero =>
      have ht : tailList k (k + 1) = [tailChar (k + 1)] := by
        rw [tailList_succ_right le_rfl, tailList_self, List.nil_append]
      rw [ht, wordBoundary_singleton]
      simp [tailList_self]
    | succ d =>
      rw [tailList_succ_left (by omega)]
      have hcons : tailChar (k + 1) :: tailList (k + 1) (k + (d + 1 + 1)) =
          [tailChar (k + 1)] ++ tailList (k + 1) (k + (d + 1 + 1)) := rfl
      rw [hcons, wordBoundary_append, List.map_append, List.sum_append,
        List.map_map, List.map_map]
      simp only [Function.comp_def, wordBoundary_singleton, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.nil_append, add_zero]
      have hzero : wordAction (w ++ tailList (k + 1) (k + (d + 1 + 1))) p q N a b = 0 := by
        refine wordAction_eq_zero_of_hasAdjEq ?_ p q N a b
        have hhead : (tailList (k + 1) (k + (d + 1 + 1))).head? = some (tailChar k) := by
          rw [tailList_succ_left (by omega)]
          simp only [List.head?_cons, Option.some.injEq]
          unfold tailChar
          have : (k + 1 + 1) % 2 = k % 2 := by omega
          rw [this]
        exact hasAdjEq_seam hlast hhead
      rw [hzero, zero_add]
      have hrew :
          (List.map (fun x => wordAction (w ++ ([tailChar (k + 1)] ++ x)) p q N a b)
            (wordBoundary (tailList (k + 1) (k + (d + 1 + 1))))).sum =
          (List.map (fun y => wordAction ((w ++ [tailChar (k + 1)]) ++ y) p q N a b)
            (wordBoundary (tailList (k + 1) ((k + 1) + (d + 1))))).sum := by
        have hidx : k + (d + 1 + 1) = (k + 1) + (d + 1) := by omega
        rw [hidx]
        congr 1; apply List.map_congr_left; intro x _; simp [List.append_assoc]
      rw [hrew, ih (w ++ [tailChar (k + 1)]) (k + 1) (by simp)]
      have hlt1 : k + 1 < k + 1 + (d + 1) := by omega
      have hlt2 : k < k + (d + 1 + 1) := by omega
      rw [if_pos hlt1, if_pos hlt2]
      have hsub1 : k + 1 + (d + 1) - 1 = k + 1 + d := by omega
      have hsub2 : k + (d + 1 + 1) - 1 = k + 1 + d := by omega
      rw [hsub1, hsub2, List.append_assoc]
      congr 2
      conv_rhs => rw [tailList_succ_left (by omega)]
      rfl

/-! ## Section 3: Exact boundary of `newWords k` with `tailList k i` -/

private lemma not_mem_listPow_pair {c a b : Fin 4} (ha : c ≠ a) (hb : c ≠ b) (k : ℕ) :
    c ∉ listPow [a, b] k := by
  induction k with
  | zero => simp [listPow]
  | succ k ih => simp [listPow, ih, ha, hb]

private def famDWord (k a : ℕ) : List (Fin 4) :=
  let r := k / 2
  if k % 2 = 0 then
    listPow [f0, f1] a ++ [f0, f2] ++ listPow [f1, f2] (r - a) ++ [f1, f3]
  else
    listPow [f0, f1] (a + 1) ++ listPow [f3, f0] (r - a + 1) ++ [f2]

private lemma altPair_eq_listPow_even (c0 c1 : Fin 4) (r : ℕ) :
    altPair c0 c1 (2 * r) = listPow [c0, c1] (r + 1) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    unfold altPair
    have h1 : 2 * (r + 1) + 2 = (2 * r + 2) + 2 := by omega
    rw [h1, List.range_succ, List.range_succ, List.map_append, List.map_append,
      List.map_singleton, List.map_singleton, List.append_assoc]
    change altPair c0 c1 (2 * r) ++ _ = listPow [c0, c1] (r + 1) ++ [c0, c1]
    rw [ih]
    congr 1
    have he : (2 * r + 2) % 2 = 0 := by omega
    have ho : (2 * r + 2 + 1) % 2 ≠ 0 := by omega
    simp [he, ho]

private lemma altPair_eq_listPow_odd (c0 c1 : Fin 4) (r : ℕ) :
    altPair c0 c1 (2 * r + 1) = listPow [c0, c1] (r + 1) ++ [c0] := by
  unfold altPair
  have h1 : 2 * r + 1 + 2 = (2 * r + 2) + 1 := by omega
  rw [h1, List.range_succ, List.map_append, List.map_singleton]
  change altPair c0 c1 (2 * r) ++ _ = _
  rw [altPair_eq_listPow_even]
  have he : (2 * r + 2) % 2 = 0 := by omega
  simp [he]

private lemma alt23_eq_tail_even (r i : ℕ) (_h : 2 * r ≤ i) :
    alt23 (i - 2 * r) = [f2, f3] ++ tailList (2 * r) i := by
  apply List.ext_getElem
  · simp [alt23, altPair, tailList]
  · intro j h1 h2
    simp only [alt23, altPair, List.getElem_map, List.getElem_range]
    rcases j with _ | _ | j
    · rfl
    · rfl
    · rw [List.getElem_append_right (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel, tailList,
        List.getElem_map, List.getElem_range, tailChar]
      by_cases hp : j % 2 = 0
      · have h1' : (j + 2) % 2 = 0 := by omega
        have h2' : (2 * r + 1 + j) % 2 = 1 := by omega
        simp [h1', h2']
      · have h1' : (j + 2) % 2 ≠ 0 := by omega
        have h2' : (2 * r + 1 + j) % 2 ≠ 1 := by omega
        simp [h1', h2']

private lemma alt23_map_swap23_eq_tail_odd (r i : ℕ) (h : 2 * r + 1 ≤ i) :
    (alt23 (i - (2 * r + 1))).map swap23 = [f3, f2] ++ tailList (2 * r + 1) i := by
  have heq : alt23 (i - (2 * r + 1)) = [f2, f3] ++ tailList (2 * r) (i - 1) := by
    have hsub : i - (2 * r + 1) = (i - 1) - 2 * r := by omega
    rw [hsub]
    exact alt23_eq_tail_even r (i - 1) (by omega)
  rw [heq, List.map_append, tailList_map_swap23]
  have hi : i - 1 + 1 = i := by omega
  rw [hi]
  rfl

private lemma newWords_getLast? {k : ℕ} {w : List (Fin 4)} (hw : w ∈ newWords k) :
    w.getLast? = some (tailChar k) := by
  unfold newWords at hw
  split_ifs at hw with hk
  · rw [List.mem_map] at hw
    rcases hw with ⟨a, -, rfl⟩
    have htc : tailChar k = f3 := by unfold tailChar; rw [if_neg (by omega)]
    rw [htc, List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  · rw [List.mem_map] at hw
    rcases hw with ⟨a, -, rfl⟩
    have htc : tailChar k = f2 := by unfold tailChar; rw [if_pos (by omega)]
    rw [htc, List.getLast?_append_of_ne_nil _ (by simp)]
    rfl

private lemma swapBoth_newWords_odd (r a : ℕ) :
    (listPow [f0, f1] (a + 1) ++ listPow [f3, f0] (r - a + 1) ++ [f3, f2]).map swapBoth =
      ([f1] ++ listPow [f0, f1] a) ++ [f0, f2] ++ listPow [f1, f2] (r - a + 1) ++ [f3] := by
  simp only [List.map_append, listPow_map]
  have h01 : ([f0, f1] : List (Fin 4)).map swapBoth = [f1, f0] := by decide
  have h30 : ([f3, f0] : List (Fin 4)).map swapBoth = [f2, f1] := by decide
  have h32 : ([f3, f2] : List (Fin 4)).map swapBoth = [f2, f3] := by decide
  rw [h01, h30, h32]
  have hA : listPow [f1, f0] (a + 1) = [f1] ++ listPow [f0, f1] a ++ [f0] := by
    rw [listPow_pair_drop_one f0 f1 a]
    simp [listPow, List.append_assoc]
  have hB : listPow [f2, f1] (r - a + 1) ++ [f2, f3] =
      [f2] ++ listPow [f1, f2] (r - a + 1) ++ [f3] := by
    calc listPow [f2, f1] (r - a + 1) ++ [f2, f3]
        = (listPow [f2, f1] (r - a + 1) ++ [f2]) ++ [f3] := by simp [List.append_assoc]
      _ = ([f2] ++ listPow [f1, f2] (r - a + 1)) ++ [f3] := by
            rw [← listPow_pair_drop_one f1 f2 (r - a + 1)]
  rw [hA]
  calc ([f1] ++ listPow [f0, f1] a ++ [f0]) ++ listPow [f2, f1] (r - a + 1) ++ [f2, f3]
      = ([f1] ++ listPow [f0, f1] a ++ [f0]) ++ (listPow [f2, f1] (r - a + 1) ++ [f2, f3]) := by
          simp [List.append_assoc]
    _ = ([f1] ++ listPow [f0, f1] a ++ [f0]) ++ ([f2] ++ listPow [f1, f2] (r - a + 1) ++ [f3]) := by
          rw [hB]
    _ = _ := by simp [List.append_assoc]

private lemma swapBoth_newWords_even (r a : ℕ) :
    (listPow [f0, f1] a ++ [f0, f2] ++ listPow [f1, f2] (r - a + 1) ++ [f3]).map swapBoth =
      ([f1] ++ listPow [f0, f1] a) ++ listPow [f3, f0] (r - a + 1) ++ [f3, f2] := by
  simp only [List.map_append, listPow_map]
  have h01 : ([f0, f1] : List (Fin 4)).map swapBoth = [f1, f0] := by decide
  have h02 : ([f0, f2] : List (Fin 4)).map swapBoth = [f1, f3] := by decide
  have h12 : ([f1, f2] : List (Fin 4)).map swapBoth = [f0, f3] := by decide
  have h3 : ([f3] : List (Fin 4)).map swapBoth = [f2] := by decide
  rw [h01, h02, h12, h3]
  have hA : listPow [f1, f0] a ++ [f1] = [f1] ++ listPow [f0, f1] a :=
    (listPow_pair_drop_one f0 f1 a).symm
  have hB : [f3] ++ listPow [f0, f3] (r - a + 1) = listPow [f3, f0] (r - a + 1) ++ [f3] :=
    listPow_pair_drop_one f0 f3 (r - a + 1)
  calc listPow [f1, f0] a ++ [f1, f3] ++ listPow [f0, f3] (r - a + 1) ++ [f2]
      = (listPow [f1, f0] a ++ [f1]) ++ ([f3] ++ listPow [f0, f3] (r - a + 1)) ++ [f2] := by
          simp [List.append_assoc]
    _ = ([f1] ++ listPow [f0, f1] a) ++ (listPow [f3, f0] (r - a + 1) ++ [f3]) ++ [f2] := by
          rw [hA, hB]
    _ = ([f1] ++ listPow [f0, f1] a) ++ listPow [f3, f0] (r - a + 1) ++ [f3, f2] := by
          simp [List.append_assoc]

private lemma sum_wordBoundary_newWords_even (r i : ℕ) (hle : 2 * r ≤ i)
    (p q N : ℕ) (a b : Finset (Fin N) → ZMod 2) :
    ((newWords (2 * r)).map (fun w =>
        ((wordBoundary w).map (fun u => wordAction (u ++ tailList (2 * r) i) p q N a b)).sum)).sum =
      wordAction (alt01 (2 * r) ++ alt23 (i - 2 * r)) p q N a b +
      ((List.range (r + 1)).map (fun a0 =>
        wordAction (famDWord (2 * r) a0 ++ tailList (2 * r) i) p q N a b)).sum +
      (if 0 < r then
        ((newWords (2 * r - 1)).map (fun w =>
          wordAction (w.map swapBoth ++ tailList (2 * r) i) p q N a b)).sum
      else 0) := by
  let suf := tailList (2 * r) i
  let T : ℕ → ZMod 2 := fun a0 =>
    wordAction (listPow [f0, f1] a0 ++ [f2] ++ listPow [f1, f2] (r - a0 + 1) ++ [f3] ++ suf) p q N a b
  have hterm : ∀ a0 ∈ List.range (r + 1),
      ((wordBoundary (listPow [f0, f1] a0 ++ [f0, f2] ++ listPow [f1, f2] (r - a0 + 1) ++ [f3])).map
        (fun u => wordAction (u ++ suf) p q N a b)).sum =
      (if 0 < a0 then
        wordAction (([f1] ++ listPow [f0, f1] (a0 - 1)) ++ [f0, f2] ++
          listPow [f1, f2] (r - a0 + 1) ++ [f3] ++ suf) p q N a b
      else 0) +
      T a0 +
      (if a0 < r then T (a0 + 1)
        else wordAction (alt01 (2 * r) ++ alt23 (i - 2 * r)) p q N a b) +
      wordAction (famDWord (2 * r) a0 ++ suf) p q N a b := by
    intro a0 ha0
    rw [List.mem_range] at ha0
    have hpre0 :
        ((wordBoundary (listPow [f0, f1] a0 ++ [f0, f2] ++ listPow [f1, f2] (r - a0 + 1) ++ [f3])).map
          (fun u => wordAction (u ++ suf) p q N a b)).sum =
        ((wordBoundary (listPow [f0, f1] a0 ++ [f0, f2] ++ listPow [f1, f2] (r - a0 + 1) ++ [f3])).map
          (fun u => wordAction ([] ++ u ++ suf) p q N a b)).sum := rfl
    rw [hpre0, sum_wordBoundary_append, sum_wordBoundary_append, sum_wordBoundary_append]
    -- Block D = [f3]
    have hD :
        ((wordBoundary [f3]).map (fun x =>
          wordAction (([] ++ (listPow [f0, f1] a0 ++ [f0, f2] ++ listPow [f1, f2] (r - a0 + 1))) ++
            x ++ suf) p q N a b)).sum = 0 := by
      simp only [wordBoundary_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.nil_append, List.append_nil, add_zero]
      by_cases hlt : 2 * r < i
      · refine wordAction_eq_zero_of_hasAdjEq ?_ p q N a b
        have hlast : (listPow [f0, f1] a0 ++ [f0, f2] ++ listPow [f1, f2] (r - a0 + 1)).getLast? =
            some f2 := by
          rw [List.getLast?_append_of_ne_nil _ (by simp [listPow])]
          simp [listPow]
        have hhead : suf.head? = some f2 := by
          dsimp [suf]; rw [tailList_succ_left hlt]
          have : (2 * r + 1) % 2 = 1 := by omega
          simp [tailChar, this]
        exact hasAdjEq_seam hlast hhead
      · have heq : i = 2 * r := by omega
        have hsuf : suf = [] := by dsimp [suf]; rw [heq, tailList_self]
        rw [hsuf, List.append_nil]
        refine wordAction_eq_zero_of_not_mem (l := f3) ?_ p q N a b
        have h1 : f3 ∉ listPow [f0, f1] a0 := not_mem_listPow_pair (by decide) (by decide) a0
        have h2 : f3 ∉ listPow [f1, f2] (r - a0 + 1) :=
          not_mem_listPow_pair (by decide) (by decide) (r - a0 + 1)
        have h30 : f3 ≠ f0 := by decide
        have h32 : f3 ≠ f2 := by decide
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or,
          h1, h2, h30, h32, not_false_eq_true, and_self]
    -- Block C = listPow [f1, f2] (r - a0 + 1)
    have hC :
        ((wordBoundary (listPow [f1, f2] (r - a0 + 1))).map (fun x =>
          wordAction (([] ++ (listPow [f0, f1] a0 ++ [f0, f2])) ++ x ++ ([f3] ++ suf))
            p q N a b)).sum =
        wordAction (famDWord (2 * r) a0 ++ suf) p q N a b := by
      rw [sum_wordBoundary_listPow_pair f1 f2 (r - a0)]
      have hz :
          wordAction (([] ++ (listPow [f0, f1] a0 ++ [f0, f2])) ++
            ([f2] ++ listPow [f1, f2] (r - a0)) ++ ([f3] ++ suf)) p q N a b = 0 := by
        refine wordAction_eq_zero_of_hasAdjEq ?_ p q N a b
        apply hasAdjEq_append_left
        exact hasAdjEq_seam (c := f2) (by simp) rfl
      rw [hz, zero_add]
      have hfam : famDWord (2 * r) a0 =
          listPow [f0, f1] a0 ++ [f0, f2] ++ listPow [f1, f2] (r - a0) ++ [f1, f3] := by
        unfold famDWord; simp
      rw [hfam]; simp [List.append_assoc]
    -- Block B = [f0, f2]
    have hB :
        ((wordBoundary [f0, f2]).map (fun x =>
          wordAction (([] ++ listPow [f0, f1] a0) ++ x ++
            (listPow [f1, f2] (r - a0 + 1) ++ ([f3] ++ suf))) p q N a b)).sum =
        T a0 + (if a0 < r then T (a0 + 1)
          else wordAction (alt01 (2 * r) ++ alt23 (i - 2 * r)) p q N a b) := by
      simp only [wordBoundary_pair, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.nil_append, add_zero]
      congr 1
      · dsimp [T]; simp [List.append_assoc]
      · split_ifs with hlt
        · dsimp [T]
          have hsub : r - a0 + 1 = (r - (a0 + 1) + 1) + 1 := by omega
          rw [hsub, listPow_succ_left]
          simp [listPow, List.append_assoc]
        · have har : a0 = r := by omega
          subst a0
          rw [alt01, altPair_eq_listPow_even, alt23_eq_tail_even r i hle]
          dsimp [suf]
          simp [listPow, List.append_assoc]
    -- Block A = listPow [f0, f1] a0
    have hA :
        ((wordBoundary (listPow [f0, f1] a0)).map (fun x =>
          wordAction ([] ++ x ++ ([f0, f2] ++ (listPow [f1, f2] (r - a0 + 1) ++ ([f3] ++ suf))))
            p q N a b)).sum =
        if 0 < a0 then
          wordAction (([f1] ++ listPow [f0, f1] (a0 - 1)) ++ [f0, f2] ++
            listPow [f1, f2] (r - a0 + 1) ++ [f3] ++ suf) p q N a b
        else 0 := by
      cases a0 with
      | zero => simp [listPow, wordBoundary]
      | succ m =>
        rw [if_pos (Nat.succ_pos m), Nat.add_sub_cancel, sum_wordBoundary_listPow_pair f0 f1 m]
        have hz :
            wordAction ([] ++ (listPow [f0, f1] m ++ [f0]) ++
              ([f0, f2] ++ (listPow [f1, f2] (r - (m + 1) + 1) ++ ([f3] ++ suf)))) p q N a b = 0 := by
          refine wordAction_eq_zero_of_hasAdjEq ?_ p q N a b
          exact hasAdjEq_seam (c := f0) (by simp) rfl
        rw [hz, add_zero]
        simp [List.append_assoc]
    rw [hD, add_zero, hC, hB, hA]
    ring
  have hnw : newWords (2 * r) = (List.range (r + 1)).map (fun a0 =>
      listPow [f0, f1] a0 ++ [f0, f2] ++ listPow [f1, f2] (r - a0 + 1) ++ [f3]) := by
    unfold newWords; simp
  rw [hnw, List.map_map]
  simp only [Function.comp_def]
  rw [List.map_congr_left hterm]
  simp only [list_map_add_sum]
  have hT0 : T 0 = 0 := by
    dsimp [T]
    refine wordAction_eq_zero_of_not_mem (l := f0) ?_ p q N a b
    have h2 : f0 ∉ listPow [f1, f2] (r - 0 + 1) :=
      not_mem_listPow_pair (by decide) (by decide) (r - 0 + 1)
    have hsuf : f0 ∉ suf := fun h => by
      rcases mem_tailList_f2_or_f3 h with h | h <;> exact absurd h (by decide)
    have h02 : f0 ≠ f2 := by decide
    have h03 : f0 ≠ f3 := by decide
    change f0 ∉ [] ++ [f2] ++ listPow [f1, f2] (r - 0 + 1) ++ [f3] ++ suf
    simp only [List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or,
      h2, hsuf, h02, h03, not_false_eq_true, and_self]
  have htele :
      ((List.range (r + 1)).map T).sum +
      ((List.range (r + 1)).map (fun a0 =>
        if a0 < r then T (a0 + 1)
        else wordAction (alt01 (2 * r) ++ alt23 (i - 2 * r)) p q N a b)).sum =
      wordAction (alt01 (2 * r) ++ alt23 (i - 2 * r)) p q N a b := by
    have hL : ((List.range (r + 1)).map T).sum = ((List.range r).map (T ∘ Nat.succ)).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, hT0, zero_add, List.map_map]
    have hR : ((List.range (r + 1)).map (fun a0 =>
        if a0 < r then T (a0 + 1)
        else wordAction (alt01 (2 * r) ++ alt23 (i - 2 * r)) p q N a b)).sum =
        ((List.range r).map (T ∘ Nat.succ)).sum +
        wordAction (alt01 (2 * r) ++ alt23 (i - 2 * r)) p q N a b := by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        if_neg (Nat.lt_irrefl r)]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun a0 ha0 => ?_)
      rw [List.mem_range] at ha0
      simp [ha0]
    rw [hL, hR]
    set S := ((List.range r).map (T ∘ Nat.succ)).sum
    have h2S : S + S = 0 := CharTwo.add_self_eq_zero S
    calc S + (S + wordAction (alt01 (2 * r) ++ alt23 (i - 2 * r)) p q N a b)
        = (S + S) + wordAction (alt01 (2 * r) ++ alt23 (i - 2 * r)) p q N a b := by ring
      _ = wordAction (alt01 (2 * r) ++ alt23 (i - 2 * r)) p q N a b := by rw [h2S, zero_add]
  have hBsum :
      ((List.range (r + 1)).map (fun a0 =>
        if 0 < a0 then
          wordAction (([f1] ++ listPow [f0, f1] (a0 - 1)) ++ [f0, f2] ++
            listPow [f1, f2] (r - a0 + 1) ++ [f3] ++ suf) p q N a b
        else 0)).sum =
      if 0 < r then
        ((newWords (2 * r - 1)).map (fun w =>
          wordAction (w.map swapBoth ++ suf) p q N a b)).sum
      else 0 := by
    cases r with
    | zero => simp [List.range_succ]
    | succ m =>
      rw [if_pos (Nat.succ_pos m), List.range_succ_eq_map, List.map_cons, List.sum_cons,
        if_neg (Nat.lt_irrefl 0), zero_add, List.map_map]
      have hnw_odd : newWords (2 * (m + 1) - 1) = (List.range (m + 1)).map (fun a0 =>
          listPow [f0, f1] (a0 + 1) ++ listPow [f3, f0] (m - a0 + 1) ++ [f3, f2]) := by
        unfold newWords
        have hodd : (2 * (m + 1) - 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * (m + 1) - 1) / 2 = m := by omega
        simp [hodd, hdiv]
      rw [hnw_odd, List.map_map]
      congr 1
      refine List.map_congr_left fun a0 ha0 => ?_
      rw [List.mem_range] at ha0
      simp only [Function.comp_def, Nat.succ_pos, ↓reduceIte, Nat.succ_sub_one]
      have hsub : m + 1 - (a0 + 1) = m - a0 := by omega
      rw [hsub, swapBoth_newWords_odd m a0]
  rw [hBsum]
  calc (if 0 < r then ((newWords (2 * r - 1)).map (fun w =>
            wordAction (w.map swapBoth ++ suf) p q N a b)).sum else 0) +
          ((List.range (r + 1)).map T).sum +
          ((List.range (r + 1)).map (fun a0 =>
            if a0 < r then T (a0 + 1)
            else wordAction (alt01 (2 * r) ++ alt23 (i - 2 * r)) p q N a b)).sum +
          ((List.range (r + 1)).map (fun a0 =>
            wordAction (famDWord (2 * r) a0 ++ suf) p q N a b)).sum
      = (((List.range (r + 1)).map T).sum +
          ((List.range (r + 1)).map (fun a0 =>
            if a0 < r then T (a0 + 1)
            else wordAction (alt01 (2 * r) ++ alt23 (i - 2 * r)) p q N a b)).sum) +
          ((List.range (r + 1)).map (fun a0 =>
            wordAction (famDWord (2 * r) a0 ++ suf) p q N a b)).sum +
          (if 0 < r then ((newWords (2 * r - 1)).map (fun w =>
            wordAction (w.map swapBoth ++ suf) p q N a b)).sum else 0) := by ring
    _ = _ := by rw [htele]

private lemma sum_wordBoundary_newWords_odd (r i : ℕ) (hle : 2 * r + 1 ≤ i)
    (p q N : ℕ) (a b : Finset (Fin N) → ZMod 2) :
    ((newWords (2 * r + 1)).map (fun w =>
        ((wordBoundary w).map (fun u => wordAction (u ++ tailList (2 * r + 1) i) p q N a b)).sum)).sum =
      wordAction (alt01 (2 * r + 1) ++ alt23 (i - (2 * r + 1))) p q N a b +
      ((List.range (r + 1)).map (fun a0 =>
        wordAction (famDWord (2 * r + 1) a0 ++ tailList (2 * r + 1) i) p q N a b)).sum +
      ((newWords (2 * r)).map (fun w =>
        wordAction (w.map swapBoth ++ tailList (2 * r + 1) i) p q N a b)).sum := by
  let suf := tailList (2 * r + 1) i
  let T : ℕ → ZMod 2 := fun a0 =>
    wordAction (listPow [f0, f1] a0 ++ [f0] ++ listPow [f3, f0] (r - a0 + 1) ++ [f3, f2] ++ suf)
      p q N a b
  have hterm : ∀ a0 ∈ List.range (r + 1),
      ((wordBoundary (listPow [f0, f1] (a0 + 1) ++ listPow [f3, f0] (r - a0 + 1) ++ [f3, f2])).map
        (fun u => wordAction (u ++ suf) p q N a b)).sum =
      wordAction (([f1] ++ listPow [f0, f1] a0) ++ listPow [f3, f0] (r - a0 + 1) ++ [f3, f2] ++ suf)
        p q N a b +
      T a0 +
      (if a0 < r then T (a0 + 1)
        else wordAction (alt01 (2 * r + 1) ++ alt23 (i - (2 * r + 1))) p q N a b) +
      wordAction (famDWord (2 * r + 1) a0 ++ suf) p q N a b := by
    intro a0 ha0
    rw [List.mem_range] at ha0
    have hpre0 :
        ((wordBoundary (listPow [f0, f1] (a0 + 1) ++ listPow [f3, f0] (r - a0 + 1) ++ [f3, f2])).map
          (fun u => wordAction (u ++ suf) p q N a b)).sum =
        ((wordBoundary (listPow [f0, f1] (a0 + 1) ++ listPow [f3, f0] (r - a0 + 1) ++ [f3, f2])).map
          (fun u => wordAction ([] ++ u ++ suf) p q N a b)).sum := rfl
    rw [hpre0, sum_wordBoundary_append, sum_wordBoundary_append]
    -- Block C = [f3, f2]
    have hC :
        ((wordBoundary [f3, f2]).map (fun x =>
          wordAction (([] ++ (listPow [f0, f1] (a0 + 1) ++ listPow [f3, f0] (r - a0 + 1))) ++
            x ++ suf) p q N a b)).sum =
        wordAction (famDWord (2 * r + 1) a0 ++ suf) p q N a b := by
      simp only [wordBoundary_pair, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.nil_append, add_zero]
      have hz :
          wordAction ((listPow [f0, f1] (a0 + 1) ++ listPow [f3, f0] (r - a0 + 1)) ++ [f3] ++ suf)
            p q N a b = 0 := by
        by_cases hlt : 2 * r + 1 < i
        · refine wordAction_eq_zero_of_hasAdjEq ?_ p q N a b
          have hhead : suf.head? = some f3 := by
            dsimp [suf]; rw [tailList_succ_left hlt]
            have : (2 * r + 1 + 1) % 2 ≠ 1 := by omega
            simp [tailChar, this]
          exact hasAdjEq_seam (c := f3) (by simp) hhead
        · have heq : i = 2 * r + 1 := by omega
          have hsuf : suf = [] := by dsimp [suf]; rw [heq, tailList_self]
          rw [hsuf, List.append_nil]
          refine wordAction_eq_zero_of_not_mem (l := f2) ?_ p q N a b
          have h1 : f2 ∉ listPow [f0, f1] (a0 + 1) :=
            not_mem_listPow_pair (by decide) (by decide) (a0 + 1)
          have h2 : f2 ∉ listPow [f3, f0] (r - a0 + 1) :=
            not_mem_listPow_pair (by decide) (by decide) (r - a0 + 1)
          have h23 : f2 ≠ f3 := by decide
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or,
            h1, h2, h23, not_false_eq_true, and_self]
      rw [hz, add_zero]
      have hfam : famDWord (2 * r + 1) a0 =
          listPow [f0, f1] (a0 + 1) ++ listPow [f3, f0] (r - a0 + 1) ++ [f2] := by
        unfold famDWord
        have hodd : (2 * r + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * r + 1) / 2 = r := by omega
        simp [hodd, hdiv]
      rw [hfam]
    -- Block B = listPow [f3, f0] (r - a0 + 1)
    have hB :
        ((wordBoundary (listPow [f3, f0] (r - a0 + 1))).map (fun x =>
          wordAction (([] ++ listPow [f0, f1] (a0 + 1)) ++ x ++ ([f3, f2] ++ suf))
            p q N a b)).sum =
        if a0 < r then T (a0 + 1)
        else wordAction (alt01 (2 * r + 1) ++ alt23 (i - (2 * r + 1))) p q N a b := by
      rw [sum_wordBoundary_listPow_pair f3 f0 (r - a0)]
      have hz :
          wordAction (([] ++ listPow [f0, f1] (a0 + 1)) ++
            (listPow [f3, f0] (r - a0) ++ [f3]) ++ ([f3, f2] ++ suf)) p q N a b = 0 := by
        refine wordAction_eq_zero_of_hasAdjEq ?_ p q N a b
        exact hasAdjEq_seam (c := f3) (by simp) rfl
      rw [hz, add_zero]
      split_ifs with hlt
      · dsimp [T]
        have hsub : r - a0 = r - (a0 + 1) + 1 := by omega
        rw [hsub]; simp [List.append_assoc]
      · have har : a0 = r := by omega
        subst a0
        rw [← wordAction_map_swap23 (alt01 (2 * r + 1) ++ alt23 (i - (2 * r + 1)))]
        rw [List.map_append, alt23_map_swap23_eq_tail_odd r i hle]
        have h01 : (alt01 (2 * r + 1)).map swap23 = listPow [f0, f1] (r + 1) ++ [f0] := by
          rw [alt01, altPair_eq_listPow_odd, List.map_append, listPow_map]
          have h1 : ([f0, f1] : List (Fin 4)).map swap23 = [f0, f1] := by decide
          have h2 : ([f0] : List (Fin 4)).map swap23 = [f0] := by decide
          rw [h1, h2]
        rw [h01]; dsimp [suf]; simp [listPow, List.append_assoc]
    -- Block A = listPow [f0, f1] (a0 + 1)
    have hA :
        ((wordBoundary (listPow [f0, f1] (a0 + 1))).map (fun x =>
          wordAction ([] ++ x ++ (listPow [f3, f0] (r - a0 + 1) ++ ([f3, f2] ++ suf)))
            p q N a b)).sum =
        wordAction (([f1] ++ listPow [f0, f1] a0) ++ listPow [f3, f0] (r - a0 + 1) ++ [f3, f2] ++ suf)
          p q N a b + T a0 := by
      rw [sum_wordBoundary_listPow_pair f0 f1 a0]
      dsimp [T]; simp [List.append_assoc]
    rw [hC, hB, hA]
  have hnw : newWords (2 * r + 1) = (List.range (r + 1)).map (fun a0 =>
      listPow [f0, f1] (a0 + 1) ++ listPow [f3, f0] (r - a0 + 1) ++ [f3, f2]) := by
    unfold newWords
    have hodd : (2 * r + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * r + 1) / 2 = r := by omega
    simp [hodd, hdiv]
  rw [hnw, List.map_map]
  simp only [Function.comp_def]
  rw [List.map_congr_left hterm]
  simp only [list_map_add_sum]
  have hT0 : T 0 = 0 := by
    dsimp [T]
    refine wordAction_eq_zero_of_not_mem (l := f1) ?_ p q N a b
    have h2 : f1 ∉ listPow [f3, f0] (r - 0 + 1) :=
      not_mem_listPow_pair (by decide) (by decide) (r - 0 + 1)
    have hsuf : f1 ∉ suf := fun h => by
      rcases mem_tailList_f2_or_f3 h with h | h <;> exact absurd h (by decide)
    have h10 : f1 ≠ f0 := by decide
    have h12 : f1 ≠ f2 := by decide
    have h13 : f1 ≠ f3 := by decide
    change f1 ∉ [] ++ [f0] ++ listPow [f3, f0] (r - 0 + 1) ++ [f3, f2] ++ suf
    simp only [List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or,
      h2, hsuf, h10, h12, h13, not_false_eq_true, and_self]
  have htele :
      ((List.range (r + 1)).map T).sum +
      ((List.range (r + 1)).map (fun a0 =>
        if a0 < r then T (a0 + 1)
        else wordAction (alt01 (2 * r + 1) ++ alt23 (i - (2 * r + 1))) p q N a b)).sum =
      wordAction (alt01 (2 * r + 1) ++ alt23 (i - (2 * r + 1))) p q N a b := by
    have hL : ((List.range (r + 1)).map T).sum = ((List.range r).map (T ∘ Nat.succ)).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, hT0, zero_add, List.map_map]
    have hR : ((List.range (r + 1)).map (fun a0 =>
        if a0 < r then T (a0 + 1)
        else wordAction (alt01 (2 * r + 1) ++ alt23 (i - (2 * r + 1))) p q N a b)).sum =
        ((List.range r).map (T ∘ Nat.succ)).sum +
        wordAction (alt01 (2 * r + 1) ++ alt23 (i - (2 * r + 1))) p q N a b := by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        if_neg (Nat.lt_irrefl r)]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun a0 ha0 => ?_)
      rw [List.mem_range] at ha0
      simp [ha0]
    rw [hL, hR]
    set S := ((List.range r).map (T ∘ Nat.succ)).sum
    have h2S : S + S = 0 := CharTwo.add_self_eq_zero S
    calc S + (S + wordAction (alt01 (2 * r + 1) ++ alt23 (i - (2 * r + 1))) p q N a b)
        = (S + S) + wordAction (alt01 (2 * r + 1) ++ alt23 (i - (2 * r + 1))) p q N a b := by ring
      _ = wordAction (alt01 (2 * r + 1) ++ alt23 (i - (2 * r + 1))) p q N a b := by rw [h2S, zero_add]
  have hBsum :
      ((List.range (r + 1)).map (fun a0 =>
        wordAction (([f1] ++ listPow [f0, f1] a0) ++ listPow [f3, f0] (r - a0 + 1) ++ [f3, f2] ++
          suf) p q N a b)).sum =
      ((newWords (2 * r)).map (fun w =>
        wordAction (w.map swapBoth ++ suf) p q N a b)).sum := by
    have hnw_even : newWords (2 * r) = (List.range (r + 1)).map (fun a0 =>
        listPow [f0, f1] a0 ++ [f0, f2] ++ listPow [f1, f2] (r - a0 + 1) ++ [f3]) := by
      unfold newWords; simp
    rw [hnw_even, List.map_map]
    congr 1
    refine List.map_congr_left fun a0 ha0 => ?_
    rw [List.mem_range] at ha0
    simp only [Function.comp_def]
    rw [swapBoth_newWords_even r a0]
  rw [hBsum]
  calc ((newWords (2 * r)).map (fun w => wordAction (w.map swapBoth ++ suf) p q N a b)).sum +
          ((List.range (r + 1)).map T).sum +
          ((List.range (r + 1)).map (fun a0 =>
            if a0 < r then T (a0 + 1)
            else wordAction (alt01 (2 * r + 1) ++ alt23 (i - (2 * r + 1))) p q N a b)).sum +
          ((List.range (r + 1)).map (fun a0 =>
            wordAction (famDWord (2 * r + 1) a0 ++ suf) p q N a b)).sum
      = (((List.range (r + 1)).map T).sum +
          ((List.range (r + 1)).map (fun a0 =>
            if a0 < r then T (a0 + 1)
            else wordAction (alt01 (2 * r + 1) ++ alt23 (i - (2 * r + 1))) p q N a b)).sum) +
          ((List.range (r + 1)).map (fun a0 =>
            wordAction (famDWord (2 * r + 1) a0 ++ suf) p q N a b)).sum +
          ((newWords (2 * r)).map (fun w => wordAction (w.map swapBoth ++ suf) p q N a b)).sum := by
        ring
    _ = _ := by rw [htele]

private def famDWords (i : ℕ) : List (List (Fin 4)) :=
  (List.range (i + 1)).flatMap (fun k =>
    (List.range (k / 2 + 1)).map (fun a0 => famDWord k a0 ++ tailList k i))

private lemma zWords_boundary_eq_famD_add_concat (i p q N : ℕ)
    (a b : Finset (Fin N) → ZMod 2) :
    ((zWords i).map (fun s => boundaryAction s p q N a b)).sum =
      ((famDWords i).map (fun w => wordAction w p q N a b)).sum +
      ((concatWords i).map (fun w => wordAction w p q N a b)).sum := by
  rw [zWords_eq_flatMap, List.map_flatMap, list_sum_flatMap]
  let A : ℕ → ZMod 2 := fun k =>
    if k < i then
      ((newWords k).map (fun w => wordAction (w ++ tailList k (i - 1)) p q N a b)).sum
    else 0
  let B : ℕ → ZMod 2 := fun k =>
    if 0 < k then
      ((newWords (k - 1)).map (fun w => wordAction (w.map swapBoth ++ tailList k i) p q N a b)).sum
    else 0
  let C : ℕ → ZMod 2 := fun k =>
    wordAction (alt01 k ++ alt23 (i - k)) p q N a b
  let D : ℕ → ZMod 2 := fun k =>
    ((List.range (k / 2 + 1)).map (fun a0 =>
      wordAction (famDWord k a0 ++ tailList k i) p q N a b)).sum
  have hk_term : ∀ k ∈ List.range (i + 1),
      (((newWords k).map (· ++ tailList k i)).map (fun s => boundaryAction s p q N a b)).sum =
        C k + D k + B k + A k := by
    intro k hk
    rw [List.mem_range] at hk
    have hle : k ≤ i := Nat.lt_succ_iff.mp hk
    rw [List.map_map]
    simp only [Function.comp_def, boundaryAction]
    have hsplit :
        ((newWords k).map (fun w =>
          ((wordBoundary (w ++ tailList k i)).map (fun t => wordAction t p q N a b)).sum)) =
        (newWords k).map (fun w =>
          ((wordBoundary w).map (fun u => wordAction (u ++ tailList k i) p q N a b)).sum +
          (if k < i then wordAction (w ++ tailList k (i - 1)) p q N a b else 0)) := by
      refine List.map_congr_left fun w hw => ?_
      rw [wordBoundary_append, List.map_append, List.sum_append, List.map_map, List.map_map]
      simp only [Function.comp_def]
      rw [sum_wordBoundary_tailList w k i (newWords_getLast? hw) hle p q N a b]
    rw [hsplit, list_map_add_sum]
    have hAeq :
        ((newWords k).map (fun w =>
          if k < i then wordAction (w ++ tailList k (i - 1)) p q N a b else 0)).sum = A k := by
      dsimp [A]
      split_ifs
      · rfl
      · simp
    rw [hAeq]
    congr 1
    by_cases hev : k % 2 = 0
    · obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
      rw [sum_wordBoundary_newWords_even r i hle p q N a b]
      dsimp [C, D, B]
      have hpos : (0 < r) ↔ (0 < 2 * r) := by omega
      have hdiv : 2 * r / 2 = r := by omega
      simp only [hpos, hdiv]
    · obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
      rw [sum_wordBoundary_newWords_odd r i hle p q N a b]
      dsimp [C, D, B]
      have hdiv : (2 * r + 1) / 2 = r := by omega
      have hpos : 0 < 2 * r + 1 := by omega
      have hsub : 2 * r + 1 - 1 = 2 * r := by omega
      simp only [hdiv, hpos, ↓reduceIte, hsub]
  rw [List.map_congr_left hk_term]
  simp only [list_map_add_sum]
  have hAB : ((List.range (i + 1)).map B).sum + ((List.range (i + 1)).map A).sum = 0 := by
    have hB0 : B 0 = 0 := by simp [B]
    have hAi : A i = 0 := by simp [A]
    have hL : ((List.range (i + 1)).map B).sum = ((List.range i).map (B ∘ Nat.succ)).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, hB0, zero_add, List.map_map]
    have hR : ((List.range (i + 1)).map A).sum = ((List.range i).map A).sum := by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        hAi, add_zero]
    rw [hL, hR]
    have heq : (List.range i).map (B ∘ Nat.succ) = (List.range i).map A := by
      refine List.map_congr_left fun k hk => ?_
      rw [List.mem_range] at hk
      simp only [Function.comp_def, B, A, Nat.succ_pos, ↓reduceIte, Nat.succ_sub_one, hk]
      congr 1
      refine List.map_congr_left fun w _ => ?_
      rw [← wordAction_map_swapBoth (w ++ tailList k (i - 1))]
      rw [List.map_append, tailList_map_swapBoth]
      have hi : i - 1 + 1 = i := by omega
      rw [hi]
    rw [heq]
    exact CharTwo.add_self_eq_zero _
  have hCeq : ((List.range (i + 1)).map C).sum =
      ((concatWords i).map (fun w => wordAction w p q N a b)).sum := by
    unfold concatWords; rw [List.map_map]; rfl
  have hDeq : ((List.range (i + 1)).map D).sum =
      ((famDWords i).map (fun w => wordAction w p q N a b)).sum := by
    unfold famDWords; rw [List.map_flatMap, list_sum_flatMap]
    congr 1; apply List.map_congr_left; intro k _; rw [List.map_map]; rfl
  calc ((List.range (i + 1)).map C).sum + ((List.range (i + 1)).map D).sum +
        ((List.range (i + 1)).map B).sum + ((List.range (i + 1)).map A).sum
      = ((List.range (i + 1)).map D).sum + ((List.range (i + 1)).map C).sum +
        (((List.range (i + 1)).map B).sum + ((List.range (i + 1)).map A).sum) := by ring
    _ = ((famDWords i).map (fun w => wordAction w p q N a b)).sum +
        ((concatWords i).map (fun w => wordAction w p q N a b)).sum := by
      rw [hAB, add_zero, hCeq, hDeq]

/-! ## Section 4: Bijection between `trFWords i` and `famDWords i` -/

private def trFold (bits : List Bool) (start : ℕ) (st : Finset (Fin 4) × List (Fin 4)) :
    Finset (Fin 4) × List (Fin 4) :=
  (((List.range bits.length).map (start + ·)).zip bits).foldl
    (fun (st : Finset (Fin 4) × List (Fin 4)) (jb : ℕ × Bool) =>
      trStep jb.1 st.1 st.2 jb.2) st

private lemma trFold_nil (start : ℕ) (st : Finset (Fin 4) × List (Fin 4)) :
    trFold [] start st = st := rfl

private lemma trFold_cons (b : Bool) (bs : List Bool) (start : ℕ)
    (st : Finset (Fin 4) × List (Fin 4)) :
    trFold (b :: bs) start st = trFold bs (start + 1) (trStep start st.1 st.2 b) := by
  unfold trFold
  simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, Nat.add_zero,
    List.zip_cons_cons, List.foldl_cons, List.map_map]
  congr 1
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_def]; omega

private lemma trFold_append (bs1 bs2 : List Bool) (start : ℕ)
    (st : Finset (Fin 4) × List (Fin 4)) :
    trFold (bs1 ++ bs2) start st = trFold bs2 (start + bs1.length) (trFold bs1 start st) := by
  induction bs1 generalizing start st with
  | nil => simp [trFold_nil]
  | cons b bs1 ih =>
    rw [List.cons_append, trFold_cons, trFold_cons, ih]
    have h : start + 1 + bs1.length = start + (b :: bs1).length := by simp; omega
    rw [h]

private lemma trStep_false (j : ℕ) (rem : Finset (Fin 4)) (acc : List (Fin 4)) :
    trStep j rem acc false = (rem, acc ++ (trFiltered j rem).take 1) := rfl

private lemma trStep_true (j : ℕ) (rem : Finset (Fin 4)) (acc : List (Fin 4)) :
    trStep j rem acc true =
      (rem ∪ ((trFiltered j rem).take 1).toFinset, acc ++ (trFiltered j rem).take 2) := rfl

private lemma trFWord_eq_trFold (bits : List Bool) :
    let st := trFold bits 0 (∅, [])
    trFWord bits = st.2 ++ (trFiltered bits.length st.1).take (4 - (bits.filter (fun b => b)).length) := by
  unfold trFWord trFold
  have h : (List.range bits.length).map (0 + ·) = List.range bits.length := by
    simp
  rw [h]

private lemma trFiltered_empty_even {j : ℕ} (h : j % 2 = 0) :
    trFiltered j ∅ = [f0, f2, f1, f3] := by
  simp [trFiltered, trRow, h]

private lemma trFiltered_empty_odd {j : ℕ} (h : j % 2 = 1) :
    trFiltered j ∅ = [f1, f3, f0, f2] := by
  have h' : j % 2 ≠ 0 := by omega
  simp [trFiltered, trRow, h']

private lemma trFiltered_f0_even {j : ℕ} (h : j % 2 = 0) :
    trFiltered j {f0} = [f2, f1, f3] := by
  unfold trFiltered trRow; simp [h]; decide

private lemma trFiltered_f0_odd {j : ℕ} (h : j % 2 = 1) :
    trFiltered j {f0} = [f1, f3, f2] := by
  have h' : j % 2 ≠ 0 := by omega
  unfold trFiltered trRow; simp [h']; decide

private lemma trFiltered_f1_even {j : ℕ} (h : j % 2 = 0) :
    trFiltered j {f1} = [f0, f2, f3] := by
  unfold trFiltered trRow; simp [h]; decide

private lemma trFiltered_f1_odd {j : ℕ} (h : j % 2 = 1) :
    trFiltered j {f1} = [f3, f0, f2] := by
  have h' : j % 2 ≠ 0 := by omega
  unfold trFiltered trRow; simp [h']; decide

private lemma trFiltered_f01_even {j : ℕ} (h : j % 2 = 0) :
    trFiltered j ({f0, f1} : Finset (Fin 4)) = [f2, f3] := by
  unfold trFiltered trRow; simp [h]; decide

private lemma trFiltered_f01_odd {j : ℕ} (h : j % 2 = 1) :
    trFiltered j ({f0, f1} : Finset (Fin 4)) = [f3, f2] := by
  have h' : j % 2 ≠ 0 := by omega
  unfold trFiltered trRow; simp [h']; decide

private lemma trFold_false_empty (n : ℕ) (acc : List (Fin 4)) :
    trFold (List.replicate (2 * n) false) 0 (∅, acc) = (∅, acc ++ listPow [f0, f1] n) := by
  induction n generalizing acc with
  | zero => simp [trFold_nil, listPow]
  | succ n ih =>
    have hrep : List.replicate (2 * (n + 1)) false =
        List.replicate (2 * n) false ++ [false, false] := by
      have : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [this, List.replicate_add]; rfl
    rw [hrep, trFold_append, ih, List.length_replicate, trFold_cons, trStep_false,
      trFiltered_empty_even (by omega), trFold_cons, trStep_false,
      trFiltered_empty_odd (by omega), trFold_nil]
    simp [listPow, List.append_assoc]

private lemma trFold_false_f0 (start n : ℕ) (hstart : start % 2 = 1) (acc : List (Fin 4)) :
    trFold (List.replicate (2 * n) false) start ({f0}, acc) =
      ({f0}, acc ++ listPow [f1, f2] n) := by
  induction n generalizing acc with
  | zero => simp [trFold_nil, listPow]
  | succ n ih =>
    have hrep : List.replicate (2 * (n + 1)) false =
        List.replicate (2 * n) false ++ [false, false] := by
      have : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [this, List.replicate_add]; rfl
    rw [hrep, trFold_append, ih, List.length_replicate, trFold_cons, trStep_false,
      trFiltered_f0_odd (by omega), trFold_cons, trStep_false,
      trFiltered_f0_even (by omega), trFold_nil]
    simp [listPow, List.append_assoc]

private lemma trFold_false_f1 (start n : ℕ) (hstart : start % 2 = 0) (acc : List (Fin 4)) :
    trFold (List.replicate (2 * n) false) start ({f1}, acc) =
      ({f1}, acc ++ listPow [f0, f3] n) := by
  induction n generalizing acc with
  | zero => simp [trFold_nil, listPow]
  | succ n ih =>
    have hrep : List.replicate (2 * (n + 1)) false =
        List.replicate (2 * n) false ++ [false, false] := by
      have : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [this, List.replicate_add]; rfl
    rw [hrep, trFold_append, ih, List.length_replicate, trFold_cons, trStep_false,
      trFiltered_f1_even (by omega), trFold_cons, trStep_false,
      trFiltered_f1_odd (by omega), trFold_nil]
    simp [listPow, List.append_assoc]

private lemma trFold_false_f01 (start len : ℕ) (acc : List (Fin 4)) :
    trFold (List.replicate len false) start ({f0, f1}, acc) =
      ({f0, f1}, acc ++ (List.range len).map (fun t => tailChar (start + t + 1))) := by
  induction len generalizing start acc with
  | zero => simp [trFold_nil]
  | succ len ih =>
    rw [List.replicate_succ, trFold_cons, trStep_false]
    have hstep : (trFiltered start ({f0, f1} : Finset (Fin 4))).take 1 = [tailChar (start + 1)] := by
      by_cases h : start % 2 = 0
      · rw [trFiltered_f01_even h]
        have h' : (start + 1) % 2 = 1 := by omega
        simp [tailChar, h']
      · have h1 : start % 2 = 1 := by omega
        rw [trFiltered_f01_odd h1]
        have h' : (start + 1) % 2 ≠ 1 := by omega
        simp [tailChar, h']
    rw [hstep, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, Nat.add_zero, List.append_assoc, List.singleton_append]
    congr 2
    congr 1
    refine List.map_congr_left fun t _ => ?_
    congr 1; omega

private lemma trFWord_zero (i : ℕ) :
    trFWord (List.replicate i false) = famDWord i (i / 2) ++ tailList i i := by
  rw [tailList_self, List.append_nil, trFWord_eq_trFold]
  have hfilt : ((List.replicate i false).filter (fun b => b)).length = 0 := by
    induction i with | zero => rfl | succ i ih => simp [List.replicate_succ, ih]
  rw [List.length_replicate, hfilt, Nat.sub_zero]
  by_cases hev : i % 2 = 0
  · obtain ⟨r, rfl⟩ : ∃ r, i = 2 * r := ⟨i / 2, by omega⟩
    rw [trFold_false_empty r []]
    simp only [List.nil_append]
    rw [trFiltered_empty_even (by omega)]
    unfold famDWord
    simp [listPow]
  · obtain ⟨r, rfl⟩ : ∃ r, i = 2 * r + 1 := ⟨i / 2, by omega⟩
    have hrep : List.replicate (2 * r + 1) false = List.replicate (2 * r) false ++ [false] := by
      rw [List.replicate_add]; rfl
    rw [hrep, trFold_append, trFold_false_empty r [], List.length_replicate, trFold_cons,
      trStep_false, trFiltered_empty_even (by omega), trFold_nil]
    simp only [List.nil_append]
    rw [trFiltered_empty_odd (by omega)]
    unfold famDWord
    have hodd : (2 * r + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * r + 1) / 2 = r := by omega
    simp [hodd, hdiv, listPow, List.append_assoc]

private lemma singleBits_eq (i p : ℕ) (hp : p < i) :
    (List.range i).map (fun j : ℕ => j == p) =
      List.replicate p false ++ [true] ++ List.replicate (i - p - 1) false := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    by_cases hlt : j < p
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_replicate]
      have : j ≠ p := by omega
      simp [this]
    · by_cases heq : j = p
      · subst heq
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        simp [heq]

private lemma pairBits_eq (i p q : ℕ) (hpq : p < q) (hqi : q < i) :
    (List.range i).map (fun j : ℕ => j == p || j == q) =
      List.replicate p false ++ [true] ++ List.replicate (q - p - 1) false ++
        [true] ++ List.replicate (i - q - 1) false := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    by_cases h1p : j < p
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_replicate]
      have hnp : j ≠ p := by omega
      have hnq : j ≠ q := by omega
      simp [hnp, hnq]
    · by_cases h2p : j = p
      · subst h2p
        rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp),
          List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      · by_cases h3q : j < q
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega), List.getElem_replicate]
          have hnq : j ≠ q := by omega
          simp [h2p, hnq]
        · by_cases h4q : j = q
          · subst h4q
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
            simp
          · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
            simp [h2p, h4q]

private lemma filter_replicate_false (n : ℕ) :
    (List.replicate n false).filter (fun b => b) = [] := by
  induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, ih]

private lemma trFWord_single_even (i p : ℕ) (hp : p < i) (hpe : p % 2 = 0) :
    trFWord ((List.range i).map (fun j : ℕ => j == p)) =
      if i % 2 = 0 then famDWord i (p / 2) ++ tailList i i
      else famDWord (i - 1) (p / 2) ++ tailList (i - 1) i := by
  obtain ⟨a, rfl⟩ : ∃ a, p = 2 * a := ⟨p / 2, by omega⟩
  rw [singleBits_eq i (2 * a) hp, trFWord_eq_trFold]
  have hlen : (List.replicate (2 * a) false ++ [true] ++ List.replicate (i - 2 * a - 1) false).length = i := by
    simp; omega
  have hcnt : ((List.replicate (2 * a) false ++ [true] ++
      List.replicate (i - 2 * a - 1) false).filter (fun b => b)).length = 1 := by
    simp [List.filter_append, filter_replicate_false]
  rw [hlen, hcnt]
  rw [trFold_append, trFold_append, trFold_false_empty a [], List.length_replicate,
    trFold_cons, trStep_true, trFiltered_empty_even (by omega), trFold_nil]
  have hrem : (∅ : Finset (Fin 4)) ∪ ([f0, f2, f1, f3].take 1).toFinset = {f0} := by decide
  simp only [List.nil_append, hrem, List.length_append, List.length_replicate,
    List.length_singleton, Nat.zero_add]
  by_cases hi : i % 2 = 0
  · rw [if_pos hi, tailList_self, List.append_nil]
    obtain ⟨r, rfl⟩ : ∃ r, i = 2 * r := ⟨i / 2, by omega⟩
    have hsub : 2 * r - 2 * a - 1 = 2 * (r - a - 1) + 1 := by omega
    have hrep : List.replicate (2 * r - 2 * a - 1) false =
        List.replicate (2 * (r - a - 1)) false ++ [false] := by
      rw [hsub, List.replicate_add]; rfl
    rw [hrep, trFold_append, trFold_false_f0 (2 * a + 1) (r - a - 1) (by omega),
      List.length_replicate, trFold_cons, trStep_false,
      trFiltered_f0_odd (by omega), trFold_nil]
    rw [trFiltered_f0_even (by omega)]
    unfold famDWord
    have hdiv1 : 2 * a / 2 = a := by omega
    have hdiv2 : 2 * r / 2 = r := by omega
    have hsub2 : r - a = (r - a - 1) + 1 := by omega
    simp only [Nat.mul_mod_right, ↓reduceIte, hdiv1, hdiv2, List.take_succ_cons, List.take_zero]
    rw [hsub2]
    simp [listPow, List.append_assoc]
  · rw [if_neg hi]
    obtain ⟨r, rfl⟩ : ∃ r, i = 2 * r + 1 := ⟨i / 2, by omega⟩
    have hsub : 2 * r + 1 - 2 * a - 1 = 2 * (r - a) := by omega
    rw [hsub, trFold_false_f0 (2 * a + 1) (r - a) (by omega)]
    rw [trFiltered_f0_odd (by omega)]
    have htail : tailList (2 * r + 1 - 1) (2 * r + 1) = [f2] := by
      have h1 : 2 * r + 1 - 1 = 2 * r := by omega
      rw [h1, tailList_succ_right le_rfl, tailList_self, List.nil_append]
      have : (2 * r + 1) % 2 = 1 := by omega
      simp [tailChar, this]
    rw [htail]
    unfold famDWord
    have h1 : 2 * r + 1 - 1 = 2 * r := by omega
    rw [h1]
    simp [List.append_assoc]

private lemma trFWord_single_odd (i p : ℕ) (hp : p < i) (hpo : p % 2 = 1) :
    trFWord ((List.range i).map (fun j : ℕ => j == p)) =
      if i % 2 = 1 then famDWord i (p / 2) ++ tailList i i
      else famDWord (i - 1) (p / 2) ++ tailList (i - 1) i := by
  obtain ⟨a, rfl⟩ : ∃ a, p = 2 * a + 1 := ⟨p / 2, by omega⟩
  rw [singleBits_eq i (2 * a + 1) hp, trFWord_eq_trFold]
  have hlen : (List.replicate (2 * a + 1) false ++ [true] ++
      List.replicate (i - (2 * a + 1) - 1) false).length = i := by
    simp; omega
  have hcnt : ((List.replicate (2 * a + 1) false ++ [true] ++
      List.replicate (i - (2 * a + 1) - 1) false).filter (fun b => b)).length = 1 := by
    simp [List.filter_append, filter_replicate_false]
  rw [hlen, hcnt]
  have hrep1 : List.replicate (2 * a + 1) false = List.replicate (2 * a) false ++ [false] := by
    rw [List.replicate_add]; rfl
  have hstep0 : trFold (List.replicate (2 * a + 1) false) 0 (∅, []) =
      (∅, listPow [f0, f1] a ++ [f0]) := by
    rw [hrep1, trFold_append, trFold_false_empty a [], List.length_replicate,
      trFold_cons, trStep_false, trFiltered_empty_even (by omega), trFold_nil]
    simp
  have hstep1 : trFold [true] (2 * a + 1) (∅, listPow [f0, f1] a ++ [f0]) =
      ({f1}, listPow [f0, f1] (a + 1) ++ [f3]) := by
    rw [trFold_cons, trStep_true, trFiltered_empty_odd (by omega), trFold_nil]
    have hrem : (∅ : Finset (Fin 4)) ∪ ([f1, f3, f0, f2].take 1).toFinset = {f1} := by decide
    rw [hrem]
    simp only [List.take_succ_cons, List.take_zero, Prod.mk.injEq, true_and]
    simp [listPow, List.append_assoc]
  rw [trFold_append, trFold_append, hstep0]
  simp only [List.length_append, List.length_replicate, List.length_singleton, Nat.zero_add]
  rw [hstep1]
  by_cases hi : i % 2 = 1
  · rw [if_pos hi, tailList_self, List.append_nil]
    obtain ⟨r, rfl⟩ : ∃ r, i = 2 * r + 1 := ⟨i / 2, by omega⟩
    have hsub : 2 * r + 1 - (2 * a + 1) - 1 = 2 * (r - a - 1) + 1 := by omega
    have hrep2 : List.replicate (2 * r + 1 - (2 * a + 1) - 1) false =
        List.replicate (2 * (r - a - 1)) false ++ [false] := by
      rw [hsub, List.replicate_add]; rfl
    rw [hrep2, trFold_append, trFold_false_f1 (2 * a + 1 + 1) (r - a - 1) (by omega),
      List.length_replicate, trFold_cons, trStep_false, trFiltered_f1_even (by omega), trFold_nil]
    rw [trFiltered_f1_odd (by omega)]
    unfold famDWord
    have hodd : (2 * r + 1) % 2 ≠ 0 := by omega
    have hdiv1 : (2 * a + 1) / 2 = a := by omega
    have hdiv2 : (2 * r + 1) / 2 = r := by omega
    have hsub2 : r - a + 1 = (r - a - 1 + 1) + 1 := by omega
    simp only [hodd, ↓reduceIte, hdiv1, hdiv2, List.take_succ_cons, List.take_zero]
    have hcomb : [f3] ++ listPow [f0, f3] (r - a - 1) ++ [f0] ++ [f3, f0, f2] =
        listPow [f3, f0] (r - a + 1) ++ [f2] := by
      have hdrop := listPow_pair_drop_one f0 f3 (r - a - 1)
      rw [hsub2]
      calc [f3] ++ listPow [f0, f3] (r - a - 1) ++ [f0] ++ [f3, f0, f2]
          = ([f3] ++ listPow [f0, f3] (r - a - 1)) ++ [f0, f3, f0, f2] := by
              simp [List.append_assoc]
        _ = (listPow [f3, f0] (r - a - 1) ++ [f3]) ++ [f0, f3, f0, f2] := by rw [hdrop]
        _ = listPow [f3, f0] (r - a - 1 + 1 + 1) ++ [f2] := by simp [listPow, List.append_assoc]
    simpa [List.append_assoc] using congrArg (listPow [f0, f1] (a + 1) ++ ·) hcomb
  · rw [if_neg hi]
    obtain ⟨r, rfl⟩ : ∃ r, i = 2 * r := ⟨i / 2, by omega⟩
    have hsub : 2 * r - (2 * a + 1) - 1 = 2 * (r - a - 1) := by omega
    rw [hsub, trFold_false_f1 (2 * a + 1 + 1) (r - a - 1) (by omega)]
    rw [trFiltered_f1_even (by omega)]
    have htail : tailList (2 * r - 1) (2 * r) = [f3] := by
      have hle : 2 * r - 1 ≤ 2 * r - 1 := le_rfl
      have hr : 2 * r = (2 * r - 1) + 1 := by omega
      conv_lhs => arg 2; rw [hr]
      rw [tailList_succ_right hle, tailList_self, List.nil_append]
      have : (2 * r - 1 + 1) % 2 ≠ 1 := by omega
      simp [tailChar, this]
    rw [htail]
    unfold famDWord
    have hodd : (2 * r - 1) % 2 ≠ 0 := by omega
    have hdiv1 : (2 * a + 1) / 2 = a := by omega
    have hdiv2 : (2 * r - 1) / 2 = r - 1 := by omega
    simp only [hodd, ↓reduceIte, hdiv1, hdiv2, List.take_succ_cons, List.take_zero]
    have hcomb : [f3] ++ listPow [f0, f3] (r - a - 1) ++ [f0, f2, f3] =
        listPow [f3, f0] (r - 1 - a + 1) ++ [f2, f3] := by
      have hdrop := listPow_pair_drop_one f0 f3 (r - a - 1)
      have hsub2 : r - 1 - a + 1 = (r - a - 1) + 1 := by omega
      rw [hsub2]
      calc [f3] ++ listPow [f0, f3] (r - a - 1) ++ [f0, f2, f3]
          = (listPow [f3, f0] (r - a - 1) ++ [f3]) ++ [f0, f2, f3] := by rw [hdrop]
        _ = listPow [f3, f0] (r - a - 1 + 1) ++ [f2, f3] := by simp [listPow, List.append_assoc]
    simpa [List.append_assoc] using congrArg (listPow [f0, f1] (a + 1) ++ ·) hcomb

private lemma trFWord_pair (i p q : ℕ) (hpq : p < q) (hqi : q < i) (hpar : (p + q) % 2 = 1) :
    trFWord ((List.range i).map (fun j : ℕ => j == p || j == q)) =
      famDWord (q - 1) (p / 2) ++ tailList (q - 1) i := by
  rw [pairBits_eq i p q hpq hqi, trFWord_eq_trFold]
  have hlen : (List.replicate p false ++ [true] ++ List.replicate (q - p - 1) false ++
      [true] ++ List.replicate (i - q - 1) false).length = i := by
    simp; omega
  have hcnt : ((List.replicate p false ++ [true] ++ List.replicate (q - p - 1) false ++
      [true] ++ List.replicate (i - q - 1) false).filter (fun b => b)).length = 2 := by
    simp [List.filter_append, filter_replicate_false]
  rw [hlen, hcnt]
  have htail_tail :
      (List.range (i - q - 1)).map (fun t => tailChar (q + 1 + t + 1)) ++
        (trFiltered i ({f0, f1} : Finset (Fin 4))).take 2 =
      tailList (q - 1) i := by
    have hlast2 : (trFiltered i ({f0, f1} : Finset (Fin 4))).take 2 =
        [tailChar (i - 1), tailChar i] := by
      by_cases hi : i % 2 = 0
      · rw [trFiltered_f01_even hi]
        have h1 : (i - 1) % 2 = 1 := by omega
        have h2 : i % 2 ≠ 1 := by omega
        simp [tailChar, h1, h2]
      · have hi1 : i % 2 = 1 := by omega
        rw [trFiltered_f01_odd hi1]
        have h1 : (i - 1) % 2 ≠ 1 := by omega
        simp [tailChar, h1, hi1]
    rw [hlast2]
    apply List.ext_getElem
    · simp [tailList]; omega
    · intro j h1 h2
      simp only [tailList, List.getElem_map, List.getElem_range]
      by_cases hlt : j < i - q - 1
      · rw [List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range]
        unfold tailChar
        have : (q + 1 + j + 1) % 2 = (q - 1 + 1 + j) % 2 := by omega
        rw [this]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_range]
        by_cases heq : j = i - q - 1
        · subst heq
          simp only [Nat.sub_self, List.getElem_cons_zero]
          congr 1; omega
        · have hj : j = (i - q - 1) + 1 := by simp at h1; omega
          subst hj
          simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
          congr 1; omega
  by_cases hpe : p % 2 = 0
  · obtain ⟨a, rfl⟩ : ∃ a, p = 2 * a := ⟨p / 2, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 1 := ⟨q / 2, by omega⟩
    have hst1 : trFold (List.replicate (2 * a) false ++ [true]) 0 (∅, []) =
        ({f0}, listPow [f0, f1] a ++ [f0, f2]) := by
      rw [trFold_append, trFold_false_empty a [], List.length_replicate,
        trFold_cons, trStep_true, trFiltered_empty_even (by omega), trFold_nil]
      have hrem1 : (∅ : Finset (Fin 4)) ∪ ([f0, f2, f1, f3].take 1).toFinset = {f0} := by decide
      rw [hrem1]
      simp [List.take_succ_cons, List.take_zero]
    have hsub : 2 * r + 1 - 2 * a - 1 = 2 * (r - a) := by omega
    have hst2 : trFold (List.replicate (2 * r + 1 - 2 * a - 1) false ++ [true]) (2 * a + 1)
        ({f0}, listPow [f0, f1] a ++ [f0, f2]) =
        ({f0, f1}, listPow [f0, f1] a ++ [f0, f2] ++ listPow [f1, f2] (r - a) ++ [f1, f3]) := by
      rw [trFold_append, hsub, trFold_false_f0 (2 * a + 1) (r - a) (by omega),
        List.length_replicate]
      have hstart : 2 * a + 1 + 2 * (r - a) = 2 * r + 1 := by omega
      rw [hstart, trFold_cons, trStep_true, trFiltered_f0_odd (by omega), trFold_nil]
      have hrem2 : ({f0} : Finset (Fin 4)) ∪ ([f1, f3, f2].take 1).toFinset = {f0, f1} := by decide
      rw [hrem2]
      simp [List.take_succ_cons, List.take_zero, List.append_assoc]
    have hassoc :
        List.replicate (2 * a) false ++ [true] ++ List.replicate (2 * r + 1 - 2 * a - 1) false ++
          [true] ++ List.replicate (i - (2 * r + 1) - 1) false =
        (List.replicate (2 * a) false ++ [true]) ++
          ((List.replicate (2 * r + 1 - 2 * a - 1) false ++ [true]) ++
            List.replicate (i - (2 * r + 1) - 1) false) := by
      simp [List.append_assoc]
    rw [hassoc, trFold_append, hst1]
    have hlen1 : 0 + (List.replicate (2 * a) false ++ [true]).length = 2 * a + 1 := by simp
    rw [hlen1, trFold_append, hst2]
    have hlen2 : 2 * a + 1 + (List.replicate (2 * r + 1 - 2 * a - 1) false ++ [true]).length =
        2 * r + 1 + 1 := by simp; omega
    rw [hlen2, trFold_false_f01]
    have h42 : 4 - 2 = 2 := rfl
    rw [h42]
    have htail_eq :
        (List.range (i - (2 * r + 1) - 1)).map (fun t => tailChar (2 * r + 1 + 1 + t + 1)) ++
          (trFiltered i ({f0, f1} : Finset (Fin 4))).take 2 =
        tailList (2 * r + 1 - 1) i := htail_tail
    simp only [List.append_assoc]
    rw [htail_eq]
    unfold famDWord
    have h1 : 2 * r + 1 - 1 = 2 * r := by omega
    rw [h1]
    simp [List.append_assoc]
  · obtain ⟨a, rfl⟩ : ∃ a, p = 2 * a + 1 := ⟨p / 2, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r := ⟨q / 2, by omega⟩
    have hrep1 : List.replicate (2 * a + 1) false = List.replicate (2 * a) false ++ [false] := by
      rw [List.replicate_add]; rfl
    have hst0 : trFold (List.replicate (2 * a + 1) false) 0 (∅, []) =
        (∅, listPow [f0, f1] a ++ [f0]) := by
      rw [hrep1, trFold_append, trFold_false_empty a [], List.length_replicate,
        trFold_cons, trStep_false, trFiltered_empty_even (by omega), trFold_nil]
      simp
    have hst1 : trFold (List.replicate (2 * a + 1) false ++ [true]) 0 (∅, []) =
        ({f1}, listPow [f0, f1] (a + 1) ++ [f3]) := by
      rw [trFold_append, hst0, List.length_replicate, Nat.zero_add,
        trFold_cons, trStep_true, trFiltered_empty_odd (by omega), trFold_nil]
      have hrem1 : (∅ : Finset (Fin 4)) ∪ ([f1, f3, f0, f2].take 1).toFinset = {f1} := by decide
      rw [hrem1]
      simp only [List.take_succ_cons, List.take_zero, Prod.mk.injEq, true_and]
      simp [listPow, List.append_assoc]
    have hsub : 2 * r - (2 * a + 1) - 1 = 2 * (r - a - 1) := by omega
    have hst2 : trFold (List.replicate (2 * r - (2 * a + 1) - 1) false ++ [true]) (2 * a + 1 + 1)
        ({f1}, listPow [f0, f1] (a + 1) ++ [f3]) =
        ({f0, f1}, listPow [f0, f1] (a + 1) ++ [f3] ++ listPow [f0, f3] (r - a - 1) ++ [f0, f2]) := by
      rw [trFold_append, hsub, trFold_false_f1 (2 * a + 1 + 1) (r - a - 1) (by omega),
        List.length_replicate]
      have hstart : 2 * a + 1 + 1 + 2 * (r - a - 1) = 2 * r := by omega
      rw [hstart, trFold_cons, trStep_true, trFiltered_f1_even (by omega), trFold_nil]
      have hrem2 : ({f1} : Finset (Fin 4)) ∪ ([f0, f2, f3].take 1).toFinset = {f0, f1} := by decide
      rw [hrem2]
      simp [List.take_succ_cons, List.take_zero, List.append_assoc]
    have hassoc :
        List.replicate (2 * a + 1) false ++ [true] ++ List.replicate (2 * r - (2 * a + 1) - 1) false ++
          [true] ++ List.replicate (i - 2 * r - 1) false =
        (List.replicate (2 * a + 1) false ++ [true]) ++
          ((List.replicate (2 * r - (2 * a + 1) - 1) false ++ [true]) ++
            List.replicate (i - 2 * r - 1) false) := by
      simp [List.append_assoc]
    rw [hassoc, trFold_append, hst1]
    have hlen1 : 0 + (List.replicate (2 * a + 1) false ++ [true]).length = 2 * a + 1 + 1 := by simp
    rw [hlen1, trFold_append, hst2]
    have hlen2 : 2 * a + 1 + 1 + (List.replicate (2 * r - (2 * a + 1) - 1) false ++ [true]).length =
        2 * r + 1 := by simp; omega
    rw [hlen2, trFold_false_f01]
    have h42 : 4 - 2 = 2 := rfl
    rw [h42]
    have htail_eq :
        (List.range (i - 2 * r - 1)).map (fun t => tailChar (2 * r + 1 + t + 1)) ++
          (trFiltered i ({f0, f1} : Finset (Fin 4))).take 2 =
        tailList (2 * r - 1) i := htail_tail
    simp only [List.append_assoc]
    rw [htail_eq]
    unfold famDWord
    have hodd : (2 * r - 1) % 2 ≠ 0 := by omega
    have hdiv1 : (2 * a + 1) / 2 = a := by omega
    have hdiv2 : (2 * r - 1) / 2 = r - 1 := by omega
    simp only [hodd, ↓reduceIte, hdiv1, hdiv2]
    have hcomb : [f3] ++ listPow [f0, f3] (r - a - 1) ++ [f0, f2] =
        listPow [f3, f0] (r - 1 - a + 1) ++ [f2] := by
      have hdrop := listPow_pair_drop_one f0 f3 (r - a - 1)
      have hsub2 : r - 1 - a + 1 = (r - a - 1) + 1 := by omega
      rw [hsub2]
      calc [f3] ++ listPow [f0, f3] (r - a - 1) ++ [f0, f2]
          = (listPow [f3, f0] (r - a - 1) ++ [f3]) ++ [f0, f2] := by rw [hdrop]
        _ = listPow [f3, f0] (r - a - 1 + 1) ++ [f2] := by simp [listPow, List.append_assoc]
    calc listPow [f0, f1] (a + 1) ++ ([f3] ++ (listPow [f0, f3] (r - a - 1) ++
          ([f0, f2] ++ tailList (2 * r - 1) i)))
        = listPow [f0, f1] (a + 1) ++ ([f3] ++ listPow [f0, f3] (r - a - 1) ++ [f0, f2]) ++
          tailList (2 * r - 1) i := by simp [List.append_assoc]
      _ = listPow [f0, f1] (a + 1) ++ (listPow [f3, f0] (r - 1 - a + 1) ++ [f2]) ++
          tailList (2 * r - 1) i := by rw [hcomb]
      _ = _ := by simp [List.append_assoc]

private lemma trFWords_sum_eq_famDWords_sum (i : ℕ) (f : List (Fin 4) → ZMod 2) :
    ((trFWords i).map f).sum = ((famDWords i).map f).sum := by
  let g : ℕ × ℕ → ZMod 2 := fun ka => f (famDWord ka.1 ka.2 ++ tailList ka.1 i)
  let S : Finset (ℕ × ℕ) :=
    (Finset.range (i + 1)).biUnion (fun k => (Finset.range (k / 2 + 1)).map
      ⟨fun a => (k, a), fun _ _ h => (Prod.mk.inj h).2⟩)
  have hRHS : ((famDWords i).map f).sum = ∑ ka ∈ S, g ka := by
    unfold famDWords
    rw [List.map_flatMap, list_sum_flatMap, Finset.sum_biUnion]
    · rw [list_sum_map_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [List.map_map, Finset.sum_map, list_sum_map_range]
      rfl
    · intro k1 _ k2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ka h1 h2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  unfold trFWords trFGoodBits
  simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append]
  rw [trFWord_zero, hRHS]
  have hsingles :
      ((((List.range i).map (fun p : ℕ =>
          (List.range i).map (fun j : ℕ => j == p))).map trFWord).map f).sum =
      ∑ p ∈ Finset.range i,
        g (if p % 2 = i % 2 then (i, p / 2) else (i - 1, p / 2)) := by
    rw [List.map_map, List.map_map, list_sum_map_range]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_range] at hp
    simp only [Function.comp_def, g]
    by_cases hpe : p % 2 = 0
    · rw [trFWord_single_even i p hp hpe]
      by_cases hi : i % 2 = 0
      · simp [hpe, hi]
      · have hne : 0 ≠ i % 2 := Ne.symm hi
        simp [hpe, hi, hne]
    · have hpo : p % 2 = 1 := by omega
      rw [trFWord_single_odd i p hp hpo]
      by_cases hi : i % 2 = 1
      · simp [hpo, hi]
      · have hne : 1 ≠ i % 2 := Ne.symm hi
        simp [hpo, hi, hne]
  have hpairs :
      ((((List.range i).flatMap (fun p : ℕ =>
          (List.range i).filterMap (fun q : ℕ =>
            if p < q ∧ (p + q) % 2 = 1 then
              some ((List.range i).map (fun j : ℕ => j == p || j == q))
            else none))).map trFWord).map f).sum =
      ∑ p ∈ Finset.range i, ∑ q ∈ (Finset.range i).filter (fun q => p < q ∧ (p + q) % 2 = 1),
        g (q - 1, p / 2) := by
    rw [List.map_flatMap, List.map_flatMap, list_sum_flatMap, list_sum_map_range]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_range] at hp
    rw [List.map_map, Finset.sum_filter]
    have hinner : ∀ l : List ℕ, (∀ q ∈ l, q < i) →
        ((l.filterMap (fun q =>
          if p < q ∧ (p + q) % 2 = 1 then
            some ((List.range i).map (fun j : ℕ => j == p || j == q))
          else none)).map (f ∘ trFWord)).sum =
        (l.map (fun q => if p < q ∧ (p + q) % 2 = 1 then g (q - 1, p / 2) else 0)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons q qs ih =>
        have hqi : q < i := hl q (List.mem_cons_self _ _)
        have hqs : ∀ x ∈ qs, x < i := fun x hx => hl x (List.mem_cons_of_mem _ hx)
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        split_ifs with hcond
        · simp only [List.map_cons, List.sum_cons]
          rw [ih hqs]
          dsimp only [Function.comp_def, g]
          rw [trFWord_pair i p q hcond.1 hqi hcond.2]
        · rw [ih hqs, zero_add]
    rw [hinner (List.range i) (fun q hq => List.mem_range.mp hq), list_sum_map_range]
  rw [hsingles, hpairs]
  let S0 : Finset (ℕ × ℕ) := {(i, i / 2)}
  let S1 : Finset (ℕ × ℕ) :=
    (Finset.range i).image (fun p => if p % 2 = i % 2 then (i, p / 2) else (i - 1, p / 2))
  let S2 : Finset (ℕ × ℕ) :=
    ((Finset.range i).biUnion (fun p =>
      ((Finset.range i).filter (fun q => p < q ∧ (p + q) % 2 = 1)).map
        ⟨fun q => (p, q), fun _ _ h => (Prod.mk.inj h).2⟩)).image
      (fun pq => (pq.2 - 1, pq.1 / 2))
  have hS1_sum :
      ∑ p ∈ Finset.range i, g (if p % 2 = i % 2 then (i, p / 2) else (i - 1, p / 2)) =
        ∑ ka ∈ S1, g ka := by
    symm
    refine Finset.sum_image fun p1 hp1 p2 hp2 heq => ?_
    rw [Finset.mem_range] at hp1 hp2
    by_cases h1 : p1 % 2 = i % 2 <;> by_cases h2 : p2 % 2 = i % 2
    · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq; omega
    · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq; omega
    · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq; omega
    · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq; omega
  have hS2_sum :
      ∑ p ∈ Finset.range i, ∑ q ∈ (Finset.range i).filter (fun q => p < q ∧ (p + q) % 2 = 1),
        g (q - 1, p / 2) = ∑ ka ∈ S2, g ka := by
    symm
    rw [Finset.sum_image]
    · rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_map]; rfl
      · intro p1 _ p2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro pq h1 h2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩
        rcases h2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    · intro pq1 h1 pq2 h2 heq
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, Finset.mem_filter,
        Function.Embedding.coeFn_mk] at h1 h2
      rcases h1 with ⟨p1, hp1, q1, ⟨hq1, hpq1, hpar1⟩, rfl⟩
      rcases h2 with ⟨p2, hp2, q2, ⟨hq2, hpq2, hpar2⟩, rfl⟩
      simp only [Prod.mk.injEq] at heq
      ext <;> omega
  rw [hS1_sum, hS2_sum]
  have hmemS : ∀ ka : ℕ × ℕ, ka ∈ S ↔ ka.1 ≤ i ∧ ka.2 ≤ ka.1 / 2 := by
    intro ⟨k, a⟩
    simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map,
      Function.Embedding.coeFn_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨k', hk', a', ha', rfl, rfl⟩; omega
    · rintro ⟨hk, ha⟩; exact ⟨k, by omega, a, by omega, rfl, rfl⟩
  have hdisj01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro ka h0 h1
    simp only [S0, Finset.mem_singleton] at h0; subst h0
    simp only [S1, Finset.mem_image, Finset.mem_range] at h1
    rcases h1 with ⟨p, hp, heq⟩
    by_cases hpar : p % 2 = i % 2 <;> simp only [hpar, ↓reduceIte, Prod.mk.injEq] at heq <;> omega
  have hdisj02 : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]
    intro ka h0 h2
    simp only [S0, Finset.mem_singleton] at h0; subst h0
    simp only [S2, Finset.mem_image, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map,
      Finset.mem_filter, Function.Embedding.coeFn_mk] at h2
    rcases h2 with ⟨pq, ⟨p, _, q, ⟨hq, _, _⟩, rfl⟩, heq⟩
    simp only [Prod.mk.injEq] at heq; omega
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro ka h1 h2
    simp only [S1, Finset.mem_image, Finset.mem_range] at h1
    simp only [S2, Finset.mem_image, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map,
      Finset.mem_filter, Function.Embedding.coeFn_mk] at h2
    rcases h1 with ⟨p1, hp1, rfl⟩
    rcases h2 with ⟨pq, ⟨p2, _, q2, ⟨hq2, _, _⟩, rfl⟩, heq⟩
    by_cases hpar : p1 % 2 = i % 2 <;> simp only [hpar, ↓reduceIte, Prod.mk.injEq] at heq <;> omega
  have hunion : S = S0 ∪ S1 ∪ S2 := by
    ext ⟨k, a⟩
    rw [hmemS, Finset.mem_union, Finset.mem_union]
    constructor
    · rintro ⟨hk, ha⟩
      by_cases hki : k = i
      · subst hki
        by_cases hai : a = k / 2
        · left; left; simp [S0, hai]
        · left; right
          simp only [S1, Finset.mem_image, Finset.mem_range]
          refine ⟨2 * a + k % 2, by omega, ?_⟩
          have hpar : (2 * a + k % 2) % 2 = k % 2 := by omega
          have hdiv : (2 * a + k % 2) / 2 = a := by omega
          simp [hpar, hdiv]
      · by_cases hki1 : k = i - 1
        · subst hki1
          left; right
          simp only [S1, Finset.mem_image, Finset.mem_range]
          refine ⟨2 * a + (i - 1) % 2, by omega, ?_⟩
          have hpar : (2 * a + (i - 1) % 2) % 2 ≠ i % 2 := by omega
          have hdiv : (2 * a + (i - 1) % 2) / 2 = a := by omega
          rw [if_neg hpar, hdiv]
        · right
          simp only [S2, Finset.mem_image, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map,
            Finset.mem_filter, Function.Embedding.coeFn_mk]
          refine ⟨(2 * a + k % 2, k + 1), ⟨2 * a + k % 2, by omega, k + 1,
            ⟨by omega, by omega, by omega⟩, rfl⟩, ?_⟩
          simp only [Prod.mk.injEq]
          omega
    · rintro ((h0 | h1) | h2)
      · simp only [S0, Finset.mem_singleton, Prod.mk.injEq] at h0
        omega
      · simp only [S1, Finset.mem_image, Finset.mem_range] at h1
        rcases h1 with ⟨p, hp, heq⟩
        by_cases hpar : p % 2 = i % 2 <;> simp only [hpar, ↓reduceIte, Prod.mk.injEq] at heq <;> omega
      · simp only [S2, Finset.mem_image, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map,
          Finset.mem_filter, Function.Embedding.coeFn_mk] at h2
        rcases h2 with ⟨pq, ⟨p, _, q, ⟨hq, hpq, hpar⟩, rfl⟩, heq⟩
        simp only [Prod.mk.injEq] at heq; omega
  rw [hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
    Finset.sum_union hdisj01]
  simp only [S0, Finset.sum_singleton, g]
  ring

/-! ## Section 5: Main theorem (`M4C1A2A`) -/

/-- Word-boundary decomposition for the explicit table-reduction Cartan witness (`M4C1A2A`). -/
theorem boundary_decomp :
    ∀ (p q K : ℕ) (_hK : K ≤ p + q) (_hpos : 0 < p + q + K)
      (a b : Finset (Fin (p + q + K + 1)) → ZMod 2),
      IsCocycleData p (p + q + K + 1) a →
      IsCocycleData q (p + q + K + 1) b →
      ((zWords (p + q - K)).map
          (fun s => boundaryAction s p q (p + q + K + 1) a b)).sum
        = trFSum p q K a b + concatSum p q K a b := by
  intro p q K _ _ a b _ _
  rw [zWords_boundary_eq_famD_add_concat]
  unfold trFSum concatSum
  rw [trFWords_sum_eq_famDWords_sum]

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary
