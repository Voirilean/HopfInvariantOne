import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReduction
import HopfInvariantOne.Specs.SteenrodSquaresCartanWordStructure

/-!
# Every valid indexed table cut yields a compatible Cartan quadruple

This file proves the validity half of Medina-Mardones, arXiv:1907.12113, Lemma 4,
equation (7): assuming the word-structure bundle `WordBundle`, every valid indexed cut
of a table-reduction word produces a compatible quadruple of faces
(`tableRedCutQuadruple_valid`).

The proof uses two ingredients:
* the structural description of `niceWord` (positions of the four labels, the two change
  points `q0, q1`, and the parity of the number of transitions before an index);
* interval combinatorics for a monotone cut: the intersection of the two outer faces is
  exactly the set of transition boundary values, and the inner `f0/f2` and `f1/f3`
  intersections are singletons at `q0` and `q1`.
-/

open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableExpansion
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction
open HopfInvariantOne.Specs.CartanWordTools

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Valid

attribute [local instance] Classical.propDecidable

def side (l : Fin 4) : Bool := decide (l = f0 ∨ l = f2)

@[simp] theorem side_true_iff (l : Fin 4) : side l = true ↔ l = f0 ∨ l = f2 := by
  simp [side]

theorem side_f0 : side f0 = true := by decide
theorem side_f1 : side f1 = false := by decide
theorem side_f2 : side f2 = true := by decide
theorem side_f3 : side f3 = false := by decide

private theorem nw_get (i q0 q1 k : ℕ) (hk : k < i + 4) :
    (niceWord i q0 q1)[k]'(by simpa using hk) =
      if (k - (if q0 ≤ k then 1 else 0) - (if q1 ≤ k then 1 else 0)) % 2 = 0 then
        (if k < q0 then f0 else f2)
      else
        (if k < q1 then f1 else f3) := by
  exact niceWord_getElem i q0 q1 k hk

private theorem nw_eq_f0_iff (i q0 q1 k : ℕ) (hk : k < i + 4) :
    (niceWord i q0 q1)[k]'(by simpa using hk) = f0 ↔
      k < q0 ∧ (k - (if q0 ≤ k then 1 else 0) - (if q1 ≤ k then 1 else 0)) % 2 = 0 := by
  rw [nw_get i q0 q1 k hk]
  by_cases hpar : (k - (if q0 ≤ k then 1 else 0) - (if q1 ≤ k then 1 else 0)) % 2 = 0
  · by_cases hlt : k < q0
    · simp [hpar, hlt]
    · rw [if_pos hpar, if_neg hlt]
      constructor
      · intro h; exact absurd h (by decide : f2 ≠ f0)
      · intro h; exact absurd h.1 hlt
  · by_cases hlt : k < q1
    · rw [if_neg hpar, if_pos hlt]
      constructor
      · intro h; exact absurd h (by decide : f1 ≠ f0)
      · intro h; exact absurd h.2 hpar
    · rw [if_neg hpar, if_neg hlt]
      constructor
      · intro h; exact absurd h (by decide : f3 ≠ f0)
      · intro h; exact absurd h.2 hpar

private theorem nw_eq_f2_iff (i q0 q1 k : ℕ) (hk : k < i + 4) :
    (niceWord i q0 q1)[k]'(by simpa using hk) = f2 ↔
      ¬ k < q0 ∧ (k - (if q0 ≤ k then 1 else 0) - (if q1 ≤ k then 1 else 0)) % 2 = 0 := by
  rw [nw_get i q0 q1 k hk]
  by_cases hpar : (k - (if q0 ≤ k then 1 else 0) - (if q1 ≤ k then 1 else 0)) % 2 = 0
  · by_cases hlt : k < q0
    · rw [if_pos hpar, if_pos hlt]
      constructor
      · intro h; exact absurd h (by decide : f0 ≠ f2)
      · intro h; exact absurd hlt h.1
    · simp [hpar, hlt]
  · by_cases hlt : k < q1
    · rw [if_neg hpar, if_pos hlt]
      constructor
      · intro h; exact absurd h (by decide : f1 ≠ f2)
      · intro h; exact absurd h.2 hpar
    · rw [if_neg hpar, if_neg hlt]
      constructor
      · intro h; exact absurd h (by decide : f3 ≠ f2)
      · intro h; exact absurd h.2 hpar

private theorem nw_eq_f1_iff (i q0 q1 k : ℕ) (hk : k < i + 4) :
    (niceWord i q0 q1)[k]'(by simpa using hk) = f1 ↔
      k < q1 ∧ ¬ ((k - (if q0 ≤ k then 1 else 0) - (if q1 ≤ k then 1 else 0)) % 2 = 0) := by
  rw [nw_get i q0 q1 k hk]
  by_cases hpar : (k - (if q0 ≤ k then 1 else 0) - (if q1 ≤ k then 1 else 0)) % 2 = 0
  · by_cases hlt : k < q0
    · rw [if_pos hpar, if_pos hlt]
      constructor
      · intro h; exact absurd h (by decide : f0 ≠ f1)
      · intro h; exact absurd hpar h.2
    · rw [if_pos hpar, if_neg hlt]
      constructor
      · intro h; exact absurd h (by decide : f2 ≠ f1)
      · intro h; exact absurd hpar h.2
  · by_cases hlt : k < q1
    · simp [hpar, hlt]
    · rw [if_neg hpar, if_neg hlt]
      constructor
      · intro h; exact absurd h (by decide : f3 ≠ f1)
      · intro h; exact absurd h.1 hlt

private theorem nw_eq_f3_iff (i q0 q1 k : ℕ) (hk : k < i + 4) :
    (niceWord i q0 q1)[k]'(by simpa using hk) = f3 ↔
      ¬ k < q1 ∧ ¬ ((k - (if q0 ≤ k then 1 else 0) - (if q1 ≤ k then 1 else 0)) % 2 = 0) := by
  rw [nw_get i q0 q1 k hk]
  by_cases hpar : (k - (if q0 ≤ k then 1 else 0) - (if q1 ≤ k then 1 else 0)) % 2 = 0
  · by_cases hlt : k < q0
    · rw [if_pos hpar, if_pos hlt]
      constructor
      · intro h; exact absurd h (by decide : f0 ≠ f3)
      · intro h; exact absurd hpar h.2
    · rw [if_pos hpar, if_neg hlt]
      constructor
      · intro h; exact absurd h (by decide : f2 ≠ f3)
      · intro h; exact absurd hpar h.2
  · by_cases hlt : k < q1
    · rw [if_neg hpar, if_pos hlt]
      constructor
      · intro h; exact absurd h (by decide : f1 ≠ f3)
      · intro h; exact absurd hlt h.1
    · simp [hpar, hlt]

private theorem nw_side_get (i q0 q1 k : ℕ) (hk : k < i + 4) :
    side ((niceWord i q0 q1)[k]'(by simpa using hk)) =
      decide ((k - (if q0 ≤ k then 1 else 0) - (if q1 ≤ k then 1 else 0)) % 2 = 0) := by
  rw [nw_get i q0 q1 k hk]
  by_cases hpar : (k - (if q0 ≤ k then 1 else 0) - (if q1 ≤ k then 1 else 0)) % 2 = 0
  · rw [if_pos hpar]
    by_cases hlt : k < q0
    · rw [if_pos hlt]
      rw [side_f0]
      exact (decide_eq_true_eq.mpr hpar).symm
    · rw [if_neg hlt]
      rw [side_f2]
      exact (decide_eq_true_eq.mpr hpar).symm
  · rw [if_neg hpar]
    by_cases hlt : k < q1
    · rw [if_pos hlt]
      rw [side_f1]
      exact (decide_eq_false_iff_not.mpr hpar).symm
    · rw [if_neg hlt]
      rw [side_f3]
      exact (decide_eq_false_iff_not.mpr hpar).symm

/-! ### Structural properties of `niceWord` for a `goodCandidate` -/

private theorem nw_gc_bounds {i q0 q1 : ℕ} (hgc : goodCandidate i q0 q1) :
    1 ≤ q0 ∧ 1 ≤ q1 ∧ q0 ≤ i + 3 ∧ q1 ≤ i + 3 := by
  unfold goodCandidate at hgc
  omega

private theorem nw_gc_cases {i q0 q1 : ℕ} (hgc : goodCandidate i q0 q1) :
    (q0 < q1 ∧ q0 % 2 = 1 ∧ q1 % 2 = 1) ∨ (q1 < q0 ∧ q0 % 2 = 0 ∧ q1 % 2 = 0) := by
  unfold goodCandidate at hgc
  omega

private theorem nw_zero (i q0 q1 : ℕ) (hq0 : 1 ≤ q0) (hq1 : 1 ≤ q1) :
    (niceWord i q0 q1)[0]'(by simp [niceWord_length]) = f0 := by
  have h := nw_get i q0 q1 0 (by omega)
  rw [h]
  have h1 : ¬ q0 ≤ 0 := by omega
  have h2 : ¬ q1 ≤ 0 := by omega
  have h3 : 0 < q0 := hq0
  simp [h1, h2, h3]

private theorem nw_f0_before_f2 (i q0 q1 a b : ℕ) (ha : a < i + 4) (hb : b < i + 4)
    (h1 : (niceWord i q0 q1)[a]'(by simpa using ha) = f0)
    (h2 : (niceWord i q0 q1)[b]'(by simpa using hb) = f2) : a < b := by
  have hlt_a : a < q0 := ((nw_eq_f0_iff i q0 q1 a ha).mp h1).1
  have hge_b : ¬ b < q0 := ((nw_eq_f2_iff i q0 q1 b hb).mp h2).1
  omega

private theorem nw_f1_before_f3 (i q0 q1 a b : ℕ) (ha : a < i + 4) (hb : b < i + 4)
    (h1 : (niceWord i q0 q1)[a]'(by simpa using ha) = f1)
    (h2 : (niceWord i q0 q1)[b]'(by simpa using hb) = f3) : a < b := by
  have hlt_a : a < q1 := ((nw_eq_f1_iff i q0 q1 a ha).mp h1).1
  have hge_b : ¬ b < q1 := ((nw_eq_f3_iff i q0 q1 b hb).mp h2).1
  omega

private theorem nw_label_q0 (i q0 q1 : ℕ) (hgc : goodCandidate i q0 q1) :
    (niceWord i q0 q1)[q0]'(by
      have := nw_gc_bounds hgc; simp [niceWord_length]; omega) = f2 := by
  have hb := nw_gc_bounds hgc
  have hcases := nw_gc_cases hgc
  have hq : q0 < i + 4 := by omega
  have hpar : (q0 - (if q0 ≤ q0 then 1 else 0) - (if q1 ≤ q0 then 1 else 0)) % 2 = 0 := by
    rcases hcases with ⟨hlt, h0, h1⟩ | ⟨hlt, h0, h1⟩
    · have hnot : ¬ q1 ≤ q0 := by omega
      rw [if_pos (le_refl q0), if_neg hnot]
      omega
    · have hyes : q1 ≤ q0 := by omega
      rw [if_pos (le_refl q0), if_pos hyes]
      omega
  exact (nw_eq_f2_iff i q0 q1 q0 hq).mpr ⟨by omega, hpar⟩

private theorem nw_label_q0_pred (i q0 q1 : ℕ) (hgc : goodCandidate i q0 q1) :
    (niceWord i q0 q1)[q0 - 1]'(by
      have := nw_gc_bounds hgc; simp [niceWord_length]; omega) = f0 := by
  have hb := nw_gc_bounds hgc
  have hcases := nw_gc_cases hgc
  have hq : q0 - 1 < i + 4 := by omega
  have hpar : (q0 - 1 - (if q0 ≤ q0 - 1 then 1 else 0) - (if q1 ≤ q0 - 1 then 1 else 0)) % 2 = 0 := by
    rcases hcases with ⟨hlt, h0, h1⟩ | ⟨hlt, h0, h1⟩
    · have hnot : ¬ q0 ≤ q0 - 1 := by omega
      have hnot1 : ¬ q1 ≤ q0 - 1 := by omega
      rw [if_neg hnot, if_neg hnot1]
      omega
    · have hnot : ¬ q0 ≤ q0 - 1 := by omega
      have hyes : q1 ≤ q0 - 1 := by omega
      rw [if_neg hnot, if_pos hyes]
      omega
  exact (nw_eq_f0_iff i q0 q1 (q0 - 1) hq).mpr ⟨by omega, hpar⟩

private theorem nw_label_q1 (i q0 q1 : ℕ) (hgc : goodCandidate i q0 q1) :
    (niceWord i q0 q1)[q1]'(by
      have := nw_gc_bounds hgc; simp [niceWord_length]; omega) = f3 := by
  have hb := nw_gc_bounds hgc
  have hcases := nw_gc_cases hgc
  have hq : q1 < i + 4 := by omega
  have hpar : ¬ (q1 - (if q0 ≤ q1 then 1 else 0) - (if q1 ≤ q1 then 1 else 0)) % 2 = 0 := by
    rcases hcases with ⟨hlt, h0, h1⟩ | ⟨hlt, h0, h1⟩
    · have hyes : q0 ≤ q1 := by omega
      rw [if_pos hyes, if_pos (le_refl q1)]
      omega
    · have hnot : ¬ q0 ≤ q1 := by omega
      rw [if_neg hnot, if_pos (le_refl q1)]
      omega
  exact (nw_eq_f3_iff i q0 q1 q1 hq).mpr ⟨by omega, hpar⟩

private theorem nw_label_q1_pred (i q0 q1 : ℕ) (hgc : goodCandidate i q0 q1) :
    (niceWord i q0 q1)[q1 - 1]'(by
      have := nw_gc_bounds hgc; simp [niceWord_length]; omega) = f1 := by
  have hb := nw_gc_bounds hgc
  have hcases := nw_gc_cases hgc
  have hq : q1 - 1 < i + 4 := by omega
  have hpar : ¬ (q1 - 1 - (if q0 ≤ q1 - 1 then 1 else 0) - (if q1 ≤ q1 - 1 then 1 else 0)) % 2 = 0 := by
    rcases hcases with ⟨hlt, h0, h1⟩ | ⟨hlt, h0, h1⟩
    · have hyes : q0 ≤ q1 - 1 := by omega
      have hnot : ¬ q1 ≤ q1 - 1 := by omega
      rw [if_pos hyes, if_neg hnot]
      omega
    · have hnot : ¬ q0 ≤ q1 - 1 := by omega
      have hnot1 : ¬ q1 ≤ q1 - 1 := by omega
      rw [if_neg hnot, if_neg hnot1]
      omega
  exact (nw_eq_f1_iff i q0 q1 (q1 - 1) hq).mpr ⟨by omega, hpar⟩

/-- The parity argument of `niceWord`: the number of strict predecessors of `k` among the two
change positions `q0, q1`. -/
private def nwPar (q0 q1 k : ℕ) : ℕ :=
  k - (if q0 ≤ k then 1 else 0) - (if q1 ≤ k then 1 else 0)

private theorem nw_side_get_par (i q0 q1 k : ℕ) (hk : k < i + 4) :
    side ((niceWord i q0 q1)[k]'(by simpa using hk)) = decide (nwPar q0 q1 k % 2 = 0) := by
  rw [nw_side_get i q0 q1 k hk]
  rfl

private theorem pred_indicator {q m : ℕ} (hm : 1 ≤ m) (hne : q ≠ m) :
    (if q ≤ m then (1:ℕ) else 0) = (if q ≤ m - 1 then 1 else 0) := by
  by_cases h : q ≤ m
  · have hlt : q < m := lt_of_le_of_ne h hne
    rw [if_pos h, if_pos (by omega)]
  · have h' : ¬ q ≤ m - 1 := by omega
    rw [if_neg h, if_neg h']

private theorem decide_parity_succ_ne (A : ℕ) :
    decide (A % 2 = 0) ≠ decide ((A + 1) % 2 = 0) := by
  have hA1 : (A + 1) % 2 = (A % 2 + 1) % 2 := by
    rw [Nat.add_mod]
  have hA := Nat.mod_two_eq_zero_or_one A
  by_cases h : A % 2 = 0
  · have h1 : (A % 2 + 1) % 2 = 1 := by rw [h]
    rw [hA1, h1]
    simp [h]
  · have h2 : A % 2 = 1 := by omega
    have h1 : (A % 2 + 1) % 2 = 0 := by rw [h2]
    rw [hA1, h1]
    simp [h2]


private theorem nat_le_pred_of_le_ne {a b : ℕ} (h : a ≤ b) (hne : a ≠ b) : a ≤ b - 1 := by
  omega

private theorem nat_not_le_pred {m : ℕ} (hm : 1 ≤ m) : ¬ m ≤ m - 1 := by
  omega

private theorem nw_trans_iff (i q0 q1 m : ℕ) (hgc : goodCandidate i q0 q1)
    (hm1 : 1 ≤ m) (hm2 : m < i + 4) :
    side ((niceWord i q0 q1)[m - 1]'(by simp [niceWord_length]; omega)) ≠
      side ((niceWord i q0 q1)[m]'(by simp [niceWord_length]; omega)) ↔
      m ≠ q0 ∧ m ≠ q1 := by
  have hb := nw_gc_bounds hgc
  have hcases := nw_gc_cases hgc
  have hq01 : q0 ≠ q1 := by
    rcases hcases with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
  have hlt1 : m - 1 < i + 4 := by omega
  rw [nw_side_get_par i q0 q1 (m - 1) hlt1, nw_side_get_par i q0 q1 m hm2]
  by_cases h0 : m = q0
  · subst h0
    have hq1m : q1 ≠ m := fun h => hq01 h.symm
    have hpar : nwPar m q1 (m - 1) = nwPar m q1 m := by
      unfold nwPar
      rw [if_pos (le_refl m), if_neg (nat_not_le_pred hm1)]
      by_cases hle : q1 ≤ m
      · rw [if_pos hle, if_pos (nat_le_pred_of_le_ne hle hq1m)]; rfl
      · have hlt : ¬ q1 ≤ m - 1 := fun h => hle (le_trans h (Nat.sub_le m 1))
        rw [if_neg hle, if_neg (by omega)]; rfl
    rw [hpar]
    simp
  · by_cases h1 : m = q1
    · subst h1
      have hq0m : q0 ≠ m := fun h => hq01 h
      have hpar : nwPar q0 m (m - 1) = nwPar q0 m m := by
        unfold nwPar
        rw [if_pos (le_refl m), if_neg (nat_not_le_pred hm1)]
        by_cases hle : q0 ≤ m
        · rw [if_pos hle, if_pos (nat_le_pred_of_le_ne hle hq0m)]; rfl
        · have hlt : ¬ q0 ≤ m - 1 := fun h => hle (le_trans h (Nat.sub_le m 1))
          rw [if_neg hle, if_neg hlt]; rfl
      rw [hpar]
      simp
    · have h0' : q0 ≠ m := fun h => h0 h.symm
      have h1' : q1 ≠ m := fun h => h1 h.symm
      have hind0 := pred_indicator hm1 h0'
      have hind1 := pred_indicator hm1 h1'
      have hsucc : nwPar q0 q1 m = nwPar q0 q1 (m - 1) + 1 := by
        unfold nwPar
        rw [← hind0, ← hind1]
        have hbc : (if q0 ≤ m then (1:ℕ) else 0) + (if q1 ≤ m then 1 else 0) ≤ m - 1 := by
          by_cases hc0 : q0 ≤ m <;> by_cases hc1 : q1 ≤ m
          · have hq0lt : q0 < m := lt_of_le_of_ne hc0 h0'
            have hq1lt : q1 < m := lt_of_le_of_ne hc1 h1'
            rw [if_pos hc0, if_pos hc1]; omega
          · have hq0lt : q0 < m := lt_of_le_of_ne hc0 h0'
            rw [if_pos hc0, if_neg hc1]; omega
          · have hq1lt : q1 < m := lt_of_le_of_ne hc1 h1'
            rw [if_neg hc0, if_pos hc1]; omega
          · rw [if_neg hc0, if_neg hc1]; omega
        omega
      rw [hsucc]
      have hne := decide_parity_succ_ne (nwPar q0 q1 (m - 1))
      constructor
      · intro _; exact ⟨h0, h1⟩
      · intro _; exact hne

/-! ### Interval and transition lemmas for arbitrary words and cuts -/

section IntervalLemmas

variable {N : ℕ} {s : List (Fin 4)} {t : Fin (s.length + 1) → Fin N}

private theorem side_false_iff (l : Fin 4) : side l = false ↔ l = f1 ∨ l = f3 := by
  fin_cases l <;> decide

private theorem mem_wordUnion {l : Fin 4} {x : Fin N} :
    x ∈ wordUnion s t l ↔
      ∃ j : Fin s.length, s.get j = l ∧ t j.castSucc ≤ x ∧ x ≤ t j.succ := by
  simp [wordUnion]

private theorem mem_cutInterval {L : ℕ} {t : Fin (L + 1) → Fin N} {j : Fin L} {x : Fin N} :
    x ∈ cutInterval t j ↔ t j.castSucc ≤ x ∧ x ≤ t j.succ := by
  simp [cutInterval]

private theorem mem_W0_iff {x : Fin N} :
    x ∈ wordUnion s t f0 ∪ wordUnion s t f2 ↔
      ∃ j : Fin s.length, side (s.get j) = true ∧ t j.castSucc ≤ x ∧ x ≤ t j.succ := by
  rw [Finset.mem_union, mem_wordUnion, mem_wordUnion]
  constructor
  · rintro (⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩)
    · exact ⟨j, by rw [hj, side_f0], h1, h2⟩
    · exact ⟨j, by rw [hj, side_f2], h1, h2⟩
  · rintro ⟨j, hs, h1, h2⟩
    rcases (side_true_iff (s.get j)).mp hs with h | h
    · exact Or.inl ⟨j, h, h1, h2⟩
    · exact Or.inr ⟨j, h, h1, h2⟩

private theorem mem_W1_iff {x : Fin N} :
    x ∈ wordUnion s t f1 ∪ wordUnion s t f3 ↔
      ∃ j : Fin s.length, side (s.get j) = false ∧ t j.castSucc ≤ x ∧ x ≤ t j.succ := by
  rw [Finset.mem_union, mem_wordUnion, mem_wordUnion]
  constructor
  · rintro (⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩)
    · exact ⟨j, by rw [hj, side_f1], h1, h2⟩
    · exact ⟨j, by rw [hj, side_f3], h1, h2⟩
  · rintro ⟨j, hs, h1, h2⟩
    rcases (side_false_iff (s.get j)).mp hs with h | h
    · exact Or.inl ⟨j, h, h1, h2⟩
    · exact Or.inr ⟨j, h, h1, h2⟩

private theorem exists_interval_cover {L N : ℕ} (t : Fin (L + 1) → Fin N) (hL : 0 < L)
    (hmono : Monotone t)
    (h0 : (t ⟨0, Nat.succ_pos L⟩).val = 0)
    (hlast : (t ⟨L, Nat.lt_succ_self L⟩).val = N - 1) (x : Fin N) :
    ∃ j : Fin L, t j.castSucc ≤ x ∧ x ≤ t j.succ := by
  let S : Finset (Fin L) := Finset.univ.filter (fun j => t j.castSucc ≤ x)
  have hne : S.Nonempty := by
    refine ⟨⟨0, hL⟩, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcast : (Fin.castSucc (⟨0, hL⟩ : Fin L)) = (⟨0, Nat.succ_pos L⟩ : Fin (L+1)) := Fin.ext rfl
    rw [hcast]
    exact Fin.le_def.mpr (by rw [h0]; exact Nat.zero_le x.val)
  let j : Fin L := S.max' hne
  have hjS : t j.castSucc ≤ x := (Finset.mem_filter.mp (S.max'_mem hne)).2
  refine ⟨j, hjS, ?_⟩
  by_cases hlastj : j.val + 1 = L
  · have hjs : j.succ = (⟨L, Nat.lt_succ_self L⟩ : Fin (L+1)) := Fin.ext hlastj
    rw [hjs]
    exact Fin.le_def.mpr (by rw [hlast]; have := x.isLt; omega)
  · have hlt : j.val + 1 < L := by have := j.isLt; omega
    let j' : Fin L := ⟨j.val + 1, hlt⟩
    have hnotS : j' ∉ S := by
      intro hmem
      have hle := S.le_max' j' hmem
      have hval : j'.val ≤ j.val := hle
      simp only [j'] at hval
      omega
    have hxj' : ¬ t j'.castSucc ≤ x := by
      intro hle
      exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    have hxlt : x < t j'.castSucc := lt_of_not_ge hxj'
    have hjs : j.succ = j'.castSucc := Fin.ext rfl
    rw [hjs]
    exact le_of_lt hxlt

private theorem W_union_univ (hL : 0 < s.length) (hmono : Monotone t)
    (h0 : (t ⟨0, Nat.succ_pos s.length⟩).val = 0)
    (hlast : (t ⟨s.length, Nat.lt_succ_self s.length⟩).val = N - 1) :
    wordUnion s t f0 ∪ wordUnion s t f2 ∪ (wordUnion s t f1 ∪ wordUnion s t f3)
      = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨j, h1, h2⟩ := exists_interval_cover t hL hmono h0 hlast x
  cases hs : side (s.get j) with
  | true => exact Finset.mem_union.mpr (Or.inl (mem_W0_iff.mpr ⟨j, hs, h1, h2⟩))
  | false => exact Finset.mem_union.mpr (Or.inr (mem_W1_iff.mpr ⟨j, hs, h1, h2⟩))

private def isTrans (s : List (Fin 4)) (j : Fin s.length) : Prop :=
  ∃ h2 : j.val + 1 < s.length, side (s.get j) ≠ side (s.get ⟨j.val + 1, h2⟩)

private noncomputable def transIdx (s : List (Fin 4)) : Finset (Fin s.length) :=
  Finset.univ.filter (fun j : Fin s.length => isTrans s j)

private theorem mem_transIdx {j : Fin s.length} :
    j ∈ transIdx s ↔ isTrans s j := by
  simp [transIdx]

private noncomputable def transSet (s : List (Fin 4)) {N : ℕ}
    (t : Fin (s.length + 1) → Fin N) : Finset (Fin N) :=
  (transIdx s).image (fun j : Fin s.length => t j.succ)

private theorem mem_transSet {x : Fin N} :
    x ∈ transSet s t ↔ ∃ j ∈ transIdx s, t j.succ = x := by
  simp [transSet]

private theorem exists_trans_between_aux (hmono : Monotone t)
    {j0 j1 : Fin s.length} (hlt : j0.val < j1.val) (b : Bool)
    (hs0 : side (s.get j0) = b) (hs1 : side (s.get j1) = !b)
    {x : Fin N}
    (hx0a : t j0.castSucc ≤ x) (hx0b : x ≤ t j0.succ)
    (hx1a : t j1.castSucc ≤ x) (hx1b : x ≤ t j1.succ) :
    ∃ j : Fin s.length, j ∈ transIdx s ∧ t j.succ = x := by
  let A : Finset (Fin s.length) :=
    Finset.univ.filter (fun k : Fin s.length =>
      j0.val < k.val ∧ k.val ≤ j1.val ∧ side (s.get k) = !b)
  have hAne : A.Nonempty := by
    refine ⟨j1, ?_⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hlt, le_rfl, hs1⟩
  let k : Fin s.length := A.min' hAne
  have hkA : j0.val < k.val ∧ k.val ≤ j1.val ∧ side (s.get k) = !b :=
    (Finset.mem_filter.mp (Finset.min'_mem A hAne)).2
  have hkgt : j0.val < k.val := hkA.1
  have hkle : k.val ≤ j1.val := hkA.2.1
  have hkside : side (s.get k) = !b := hkA.2.2
  let km : Fin s.length := ⟨k.val - 1, by have := k.isLt; omega⟩
  have hkm_val : km.val = k.val - 1 := rfl
  have hkm_true : side (s.get km) = b := by
    by_cases hje : km.val = j0.val
    · have hkm_eq : km = j0 := Fin.ext hje
      rw [hkm_eq, hs0]
    · have hgt : j0.val < km.val := by omega
      have hnotA : km ∉ A := by
        intro hmem
        have hle := A.min'_le km hmem
        have hval : k.val ≤ km.val := Fin.le_def.mp hle
        omega
      have hle1 : km.val ≤ j1.val := by omega
      have hside : side (s.get km) ≠ !b := by
        intro hfalse
        exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hle1, hfalse⟩)
      cases hb : side (s.get km) with
      | true =>
        cases b with
        | true => rfl
        | false => exact absurd hb hside
      | false =>
        cases b with
        | true => exact absurd hb hside
        | false => rfl
  have hk1 : km.val + 1 = k.val := by simp only [km]; omega
  have htrans : isTrans s km := by
    refine ⟨by omega, ?_⟩
    have hkeq : (⟨km.val + 1, by omega⟩ : Fin s.length) = k := by
      apply Fin.ext
      simp only [km]
      omega
    show side (s.get km) ≠ side (s.get ⟨km.val + 1, _⟩)
    rw [hkeq, hkm_true, hkside]
    cases b <;> decide
  refine ⟨km, mem_transIdx.mpr htrans, ?_⟩
  have hkm_succ_eq : km.succ = k.castSucc := by
    apply Fin.ext
    show km.val + 1 = k.val
    omega
  show t km.succ = x
  rw [hkm_succ_eq]
  apply le_antisymm
  · exact (hmono (Fin.le_def.mpr (show k.val ≤ j1.val by omega))).trans hx1a
  · exact hx0b.trans (hmono (Fin.le_def.mpr (show j0.val + 1 ≤ k.val by omega)))

private theorem W_inter_eq_transSet (hL : 0 < s.length) (hmono : Monotone t)
    (h0 : (t ⟨0, Nat.succ_pos s.length⟩).val = 0)
    (hlast : (t ⟨s.length, Nat.lt_succ_self s.length⟩).val = N - 1) :
    (wordUnion s t f0 ∪ wordUnion s t f2) ∩ (wordUnion s t f1 ∪ wordUnion s t f3)
      = transSet s t := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_inter, mem_W0_iff, mem_W1_iff] at hx
    obtain ⟨⟨j0, hs0, h10, h20⟩, ⟨j1, hs1, h11, h21⟩⟩ := hx
    have hjne : j0 ≠ j1 := by
      intro h; subst h; rw [hs0] at hs1; exact Bool.noConfusion hs1
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · obtain ⟨j, hj, hjx⟩ :=
        exists_trans_between_aux hmono (show j0.val < j1.val from hlt) true hs0 (by simpa using hs1)
          h10 h20 h11 h21
      exact mem_transSet.mpr ⟨j, hj, hjx⟩
    · obtain ⟨j, hj, hjx⟩ :=
        exists_trans_between_aux hmono (show j1.val < j0.val from hgt) false (by simpa using hs1)
          (by simpa using hs0) h11 h21 h10 h20
      exact mem_transSet.mpr ⟨j, hj, hjx⟩
  · intro hx
    rw [mem_transSet] at hx
    obtain ⟨j, hj, hjx⟩ := hx
    obtain ⟨h2, hne⟩ := mem_transIdx.mp hj
    let jn : Fin s.length := ⟨j.val + 1, h2⟩
    have hjs : j.succ = jn.castSucc := Fin.ext rfl
    have hx_eq : x = t jn.castSucc := by rw [← hjx, hjs]
    have hmemj0 : t j.castSucc ≤ x := by
      rw [hx_eq]
      exact hmono (Fin.le_def.mpr (show j.val ≤ jn.val by simp only [jn]; omega))
    have hmemj1 : x ≤ t j.succ := by rw [hjx]
    have hmemjna : t jn.castSucc ≤ x := by rw [hx_eq]
    have hmemjnb : x ≤ t jn.succ := by
      have hle : t jn.castSucc ≤ t jn.succ := hmono (Fin.castSucc_le_succ jn)
      rw [hx_eq]; exact hle
    cases hs : side (s.get j) with
    | true =>
      have hjn_false : side (s.get jn) = false := by
        cases h : side (s.get jn) with
        | false => rfl
        | true => exact absurd (by rw [hs, h]) hne
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · exact mem_W0_iff.mpr ⟨j, hs, hmemj0, hmemj1⟩
      · exact mem_W1_iff.mpr ⟨jn, hjn_false, hmemjna, hmemjnb⟩
    | false =>
      have hjn_true : side (s.get jn) = true := by
        cases h : side (s.get jn) with
        | true => rfl
        | false => exact absurd (by rw [hs, h]) hne
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · exact mem_W0_iff.mpr ⟨jn, hjn_true, hmemjna, hmemjnb⟩
      · exact mem_W1_iff.mpr ⟨j, hs, hmemj0, hmemj1⟩

end IntervalLemmas

/-! ### Singleton intersections of the two inner faces -/

private theorem inter_singleton_and_cmp {N : ℕ} {s : List (Fin 4)} {t : Fin (s.length + 1) → Fin N}
    (hmono : Monotone t) {a0 a2 : Fin 4} {b : Fin s.length}
    (horder : ∀ x y : Fin s.length, s.get x = a0 → s.get y = a2 → x.val < y.val)
    (hb : s.get b = a2) (hbpos : 0 < b.val)
    (hbpred : s.get ⟨b.val - 1, by omega⟩ = a0) :
    wordUnion s t a0 ∩ wordUnion s t a2 = {t b.castSucc} ∧
    ∀ x, x ∈ wordUnion s t a0 ∪ wordUnion s t a2 → x ≠ t b.castSucc →
      (x ∈ wordUnion s t a0 ↔ x < t b.castSucc) := by
  have horder' : ∀ a c : Fin s.length, s.get a = a0 → s.get c = a2 →
      a.val < b.val ∧ b.val ≤ c.val := by
    intro a c ha hc
    constructor
    · exact horder a b ha hb
    · by_contra hlt
      have hc' : c.val < b.val := by omega
      let bm : Fin s.length := ⟨b.val - 1, by omega⟩
      have hh : bm.val < c.val := horder bm c hbpred hc
      have hbm : bm.val = b.val - 1 := rfl
      have hb1 : 1 ≤ b.val := hbpos
      omega
  constructor
  · ext x
    constructor
    · intro hx
      rw [Finset.mem_inter, mem_wordUnion, mem_wordUnion] at hx
      obtain ⟨⟨a, ha, ha1, ha2⟩, ⟨c, hc, hc1, hc2⟩⟩ := hx
      have hkey := horder' a c ha hc
      simp only [Finset.mem_singleton]
      apply le_antisymm
      · have h1 : t a.succ ≤ t b.castSucc :=
          hmono (Fin.le_def.mpr (by simpa using hkey.1))
        exact ha2.trans h1
      · have h1 : t b.castSucc ≤ t c.castSucc :=
          hmono (Fin.le_def.mpr (by simpa using hkey.2))
        exact h1.trans hc1
    · intro hx
      rw [Finset.mem_singleton] at hx
      subst hx
      rw [Finset.mem_inter, mem_wordUnion, mem_wordUnion]
      constructor
      · refine Exists.intro (⟨b.val - 1, by omega⟩ : Fin s.length) ?_
        refine ⟨hbpred, ?_, ?_⟩
        · exact hmono (Fin.le_def.mpr (by simp))
        · have hsucc : (⟨b.val - 1, by omega⟩ : Fin s.length).succ = b.castSucc := by
            apply Fin.ext
            show b.val - 1 + 1 = b.val
            omega
          rw [hsucc]
      · refine Exists.intro b ?_
        refine ⟨hb, ?_, ?_⟩
        · exact hmono (Fin.le_def.mpr (by simp))
        · exact hmono (Fin.castSucc_le_succ b)
  · intro x hxW hxne
    rw [Finset.mem_union, mem_wordUnion, mem_wordUnion] at hxW
    constructor
    · intro hxU
      rw [mem_wordUnion] at hxU
      obtain ⟨a, ha, ha1, ha2⟩ := hxU
      have hab : a.val < b.val := horder a b ha hb
      have h1 : t a.succ ≤ t b.castSucc :=
        hmono (Fin.le_def.mpr (by simpa using hab))
      exact lt_of_le_of_ne (ha2.trans h1) hxne
    · intro hxlt
      rcases hxW with hU | hU2
      · exact mem_wordUnion.mpr hU
      · exfalso
        obtain ⟨c, hc, hc1, hc2⟩ := hU2
        have hb_le_c : b.val ≤ c.val := by
          have hh := horder ⟨b.val - 1, by omega⟩ c hbpred hc
          have hbm : (⟨b.val - 1, by omega⟩ : Fin s.length).val = b.val - 1 := rfl
          have hb1 : 1 ≤ b.val := hbpos
          omega
        have h1 : t b.castSucc ≤ t c.castSucc :=
          hmono (Fin.le_def.mpr (by simpa using hb_le_c))
        exact (not_lt_of_ge (h1.trans hc1)) hxlt

private theorem isRegularPair_zero_of_singleton {N : ℕ} {s : List (Fin 4)}
    {t : Fin (s.length + 1) → Fin N} {a0 a2 : Fin 4} {b : Fin s.length}
    (hinter : wordUnion s t a0 ∩ wordUnion s t a2 = {t b.castSucc})
    (hcmp : ∀ x, x ∈ wordUnion s t a0 ∪ wordUnion s t a2 → x ≠ t b.castSucc →
      (x ∈ wordUnion s t a0 ↔ x < t b.castSucc)) :
    IsRegularPair 0 (wordUnion s t a0 ∪ wordUnion s t a2)
      (wordUnion s t a0) (wordUnion s t a2) := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [hinter, Finset.card_singleton]
  · intro x hxW hxnot
    have hxne : x ≠ t b.castSucc := by
      intro h; exact hxnot (hinter ▸ Finset.mem_singleton.mpr h)
    rw [hinter, hcmp x hxW hxne]
    have hcard : (({t b.castSucc} : Finset (Fin N)).filter (· < x)).card =
        if t b.castSucc < x then 1 else 0 := by
      by_cases h : t b.castSucc < x
      · have hfil : ({t b.castSucc} : Finset (Fin N)).filter (· < x) = {t b.castSucc} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl, _⟩; rfl
          · intro hy; subst hy; exact ⟨rfl, h⟩
        rw [hfil, if_pos h, Finset.card_singleton]
      · have hfil : ({t b.castSucc} : Finset (Fin N)).filter (· < x) = ∅ := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.not_mem_empty, iff_false,
            not_and]
          intro hy hlt; subst hy; exact h hlt
        rw [hfil, if_neg h]
        simp
    rw [hcard]
    by_cases h : t b.castSucc < x
    · rw [if_pos h]
      have hxnot' : ¬ x < t b.castSucc := not_lt.mpr (le_of_lt h)
      have heven1 : ¬ Even (1:ℕ) := by rintro ⟨k, hk⟩; omega
      simp [hxnot', h, heven1]
    · rw [if_neg h]
      have hxp : x < t b.castSucc := lt_of_le_of_ne (not_lt.mp h) hxne
      simp [hxp, h]

/-! ### Cardinalities of the outer faces for `niceWord` -/

private theorem nw_inter02_card {N : ℕ} (i q0 q1 : ℕ)
    {t : Fin ((niceWord i q0 q1).length + 1) → Fin N}
    (hgc : goodCandidate i q0 q1) (hmono : Monotone t) :
    (wordUnion (niceWord i q0 q1) t f0 ∩ wordUnion (niceWord i q0 q1) t f2).card = 1 := by
  have hslen : (niceWord i q0 q1).length = i + 4 := by simp [niceWord_length]
  have hb := nw_gc_bounds hgc
  have hord : ∀ x y : Fin (niceWord i q0 q1).length,
      (niceWord i q0 q1).get x = f0 → (niceWord i q0 q1).get y = f2 → x.val < y.val := by
    intro x y hx hy
    exact nw_f0_before_f2 i q0 q1 x.val y.val (by omega) (by omega) (by simpa using hx) (by simpa using hy)
  let b : Fin (niceWord i q0 q1).length := ⟨q0, by simp [niceWord_length]; omega⟩
  have hb2 : (niceWord i q0 q1).get b = f2 := by
    have h := nw_label_q0 i q0 q1 hgc
    simpa [b] using h
  have hbpos : 0 < b.val := by simp [b]; omega
  have hbpred : (niceWord i q0 q1).get ⟨b.val - 1, by omega⟩ = f0 := by
    have h := nw_label_q0_pred i q0 q1 hgc
    have hidx : (⟨b.val - 1, by omega⟩ : Fin (niceWord i q0 q1).length) =
        ⟨q0 - 1, by simp [niceWord_length]; omega⟩ := by
      apply Fin.ext; simp [b]
    rw [hidx]
    simpa using h
  obtain ⟨hinter, _⟩ := inter_singleton_and_cmp hmono hord hb2 hbpos hbpred
  rw [hinter, Finset.card_singleton]

private theorem nw_inter13_card {N : ℕ} (i q0 q1 : ℕ)
    {t : Fin ((niceWord i q0 q1).length + 1) → Fin N}
    (hgc : goodCandidate i q0 q1) (hmono : Monotone t) :
    (wordUnion (niceWord i q0 q1) t f1 ∩ wordUnion (niceWord i q0 q1) t f3).card = 1 := by
  have hslen : (niceWord i q0 q1).length = i + 4 := by simp [niceWord_length]
  have hb := nw_gc_bounds hgc
  have hord : ∀ x y : Fin (niceWord i q0 q1).length,
      (niceWord i q0 q1).get x = f1 → (niceWord i q0 q1).get y = f3 → x.val < y.val := by
    intro x y hx hy
    exact nw_f1_before_f3 i q0 q1 x.val y.val (by omega) (by omega) (by simpa using hx) (by simpa using hy)
  let b : Fin (niceWord i q0 q1).length := ⟨q1, by simp [niceWord_length]; omega⟩
  have hb3 : (niceWord i q0 q1).get b = f3 := by
    have h := nw_label_q1 i q0 q1 hgc
    simpa [b] using h
  have hbpos : 0 < b.val := by simp [b]; omega
  have hbpred : (niceWord i q0 q1).get ⟨b.val - 1, by omega⟩ = f1 := by
    have h := nw_label_q1_pred i q0 q1 hgc
    have hidx : (⟨b.val - 1, by omega⟩ : Fin (niceWord i q0 q1).length) =
        ⟨q1 - 1, by simp [niceWord_length]; omega⟩ := by
      apply Fin.ext; simp [b]
    rw [hidx]
    simpa using h
  obtain ⟨hinter, _⟩ := inter_singleton_and_cmp hmono hord hb3 hbpos hbpred
  rw [hinter, Finset.card_singleton]

private theorem card_outer_inter {N : ℕ} {s : List (Fin 4)} {t : Fin (s.length + 1) → Fin N}
    {p q K i : ℕ} (hK : K ≤ p + q) (hi : i = p + q - K) (hN : N = p + q + K + 1)
    (hcard0 : (wordUnion s t f0).card = p + 1)
    (hcard1 : (wordUnion s t f1).card = p + 1)
    (hcard2 : (wordUnion s t f2).card = q + 1)
    (hcard3 : (wordUnion s t f3).card = q + 1)
    (hinter02 : (wordUnion s t f0 ∩ wordUnion s t f2).card = 1)
    (hinter13 : (wordUnion s t f1 ∩ wordUnion s t f3).card = 1)
    (hunion : wordUnion s t f0 ∪ wordUnion s t f2 ∪ (wordUnion s t f1 ∪ wordUnion s t f3)
      = Finset.univ) :
    (wordUnion s t f0 ∪ wordUnion s t f2).card = p + q + 1 ∧
    (wordUnion s t f1 ∪ wordUnion s t f3).card = p + q + 1 ∧
    ((wordUnion s t f0 ∪ wordUnion s t f2) ∩
      (wordUnion s t f1 ∪ wordUnion s t f3)).card = i + 1 := by
  have hW0 : (wordUnion s t f0 ∪ wordUnion s t f2).card = p + q + 1 := by
    have h := Finset.card_union_add_card_inter (wordUnion s t f0) (wordUnion s t f2)
    omega
  have hW1 : (wordUnion s t f1 ∪ wordUnion s t f3).card = p + q + 1 := by
    have h := Finset.card_union_add_card_inter (wordUnion s t f1) (wordUnion s t f3)
    omega
  have hUniv : (wordUnion s t f0 ∪ wordUnion s t f2 ∪
      (wordUnion s t f1 ∪ wordUnion s t f3)).card = N := by
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  have hinter := Finset.card_union_add_card_inter
    (wordUnion s t f0 ∪ wordUnion s t f2) (wordUnion s t f1 ∪ wordUnion s t f3)
  refine ⟨hW0, hW1, ?_⟩
  omega

set_option maxHeartbeats 1000000 in
private theorem nw_transIdx_card_le (i q0 q1 : ℕ) (hgc : goodCandidate i q0 q1) :
    (transIdx (niceWord i q0 q1)).card ≤ i + 1 := by
  have hslen : (niceWord i q0 q1).length = i + 4 := by simp [niceWord_length]
  have hb := nw_gc_bounds hgc
  have hcases := nw_gc_cases hgc
  have hq01 : q0 ≠ q1 := by rcases hcases with ⟨h,_,_⟩ | ⟨h,_,_⟩ <;> omega
  let last : Fin (niceWord i q0 q1).length := ⟨i+3, by omega⟩
  let p0 : Fin (niceWord i q0 q1).length := ⟨q0-1, by omega⟩
  let p1 : Fin (niceWord i q0 q1).length := ⟨q1-1, by omega⟩
  have hlast_not : last ∉ transIdx (niceWord i q0 q1) := by
    rw [mem_transIdx]
    rintro ⟨h2, _⟩
    simp only [last] at h2
    omega
  have hp0_not : p0 ∉ transIdx (niceWord i q0 q1) := by
    rw [mem_transIdx]
    rintro ⟨h2, hne⟩
    have hidx : (⟨p0.val + 1, h2⟩ : Fin (niceWord i q0 q1).length) =
        ⟨q0, by omega⟩ := by
      apply Fin.ext; simp only [p0]; omega
    have hs0 : side ((niceWord i q0 q1).get p0) = true := by
      have h := nw_label_q0_pred i q0 q1 hgc
      have hpeq : (niceWord i q0 q1).get p0 = f0 := h
      rw [hpeq]; exact side_f0
    have hs1 : side ((niceWord i q0 q1).get (⟨q0, by omega⟩ : Fin (niceWord i q0 q1).length)) = true := by
      have h := nw_label_q0 i q0 q1 hgc
      have hpeq : (niceWord i q0 q1).get (⟨q0, by omega⟩ : Fin (niceWord i q0 q1).length) = f2 := h
      rw [hpeq]; exact side_f2
    exact hne (hs0.trans (hs1.symm.trans (by rw [hidx])))
  have hp1_not : p1 ∉ transIdx (niceWord i q0 q1) := by
    rw [mem_transIdx]
    rintro ⟨h2, hne⟩
    have hidx : (⟨p1.val + 1, h2⟩ : Fin (niceWord i q0 q1).length) =
        ⟨q1, by omega⟩ := by
      apply Fin.ext; simp only [p1]; omega
    have hs0 : side ((niceWord i q0 q1).get p1) = false := by
      have h := nw_label_q1_pred i q0 q1 hgc
      have hpeq : (niceWord i q0 q1).get p1 = f1 := h
      rw [hpeq]; exact side_f1
    have hs1 : side ((niceWord i q0 q1).get (⟨q1, by omega⟩ : Fin (niceWord i q0 q1).length)) = false := by
      have h := nw_label_q1 i q0 q1 hgc
      have hpeq : (niceWord i q0 q1).get (⟨q1, by omega⟩ : Fin (niceWord i q0 q1).length) = f3 := h
      rw [hpeq]; exact side_f3
    exact hne (hs0.trans (hs1.symm.trans (by rw [hidx])))
  let bad : Finset (Fin (niceWord i q0 q1).length) := {last, p0, p1}
  have hlastp0 : last ≠ p0 := by
    intro h; have hv := congrArg Fin.val h; simp only [last, p0] at hv; omega
  have hlastp1 : last ≠ p1 := by
    intro h; have hv := congrArg Fin.val h; simp only [last, p1] at hv; omega
  have hp0p1 : p0 ≠ p1 := by
    intro h; have hv := congrArg Fin.val h; simp only [p0, p1] at hv; omega
  have hbad_card : bad.card = 3 := by
    simp only [bad]
    rw [Finset.card_insert_of_not_mem, Finset.card_insert_of_not_mem, Finset.card_singleton]
    · simpa using hp0p1
    · simp [hlastp0, hlastp1]
  have hsub : transIdx (niceWord i q0 q1) ⊆ Finset.univ \ bad := by
    intro j hj
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ j, ?_⟩
    intro hmem
    simp only [bad, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    exacts [hlast_not hj, hp0_not hj, hp1_not hj]
  calc (transIdx (niceWord i q0 q1)).card ≤ (Finset.univ \ bad).card := Finset.card_le_card hsub
    _ = Finset.univ.card - bad.card := Finset.card_sdiff (Finset.subset_univ bad)
    _ = i + 1 := by
        rw [Finset.card_univ, Fintype.card_fin, hbad_card]
        omega

set_option maxHeartbeats 1000000 in
private theorem nw_transSet_inj {N : ℕ} (i q0 q1 : ℕ)
    {t : Fin ((niceWord i q0 q1).length + 1) → Fin N}
    (hgc : goodCandidate i q0 q1) (p q K : ℕ) (hK : K ≤ p + q)
    (hi : i = p + q - K) (hN : N = p + q + K + 1)
    (hcard0 : (wordUnion (niceWord i q0 q1) t f0).card = p + 1)
    (hcard1 : (wordUnion (niceWord i q0 q1) t f1).card = p + 1)
    (hcard2 : (wordUnion (niceWord i q0 q1) t f2).card = q + 1)
    (hcard3 : (wordUnion (niceWord i q0 q1) t f3).card = q + 1)
    (hmono : Monotone t)
    (h0 : (t ⟨0, Nat.succ_pos (niceWord i q0 q1).length⟩).val = 0)
    (hlast : (t ⟨(niceWord i q0 q1).length, Nat.lt_succ_self _⟩).val = N - 1) :
    ∀ j1 j2 : Fin (niceWord i q0 q1).length,
      j1 ∈ transIdx (niceWord i q0 q1) → j2 ∈ transIdx (niceWord i q0 q1) →
        t j1.succ = t j2.succ → j1 = j2 := by
  have hslen : (niceWord i q0 q1).length = i + 4 := by simp [niceWord_length]
  have hL : 0 < (niceWord i q0 q1).length := by omega
  have hin02 := nw_inter02_card i q0 q1 hgc hmono
  have hin13 := nw_inter13_card i q0 q1 hgc hmono
  have hunion := W_union_univ (s := niceWord i q0 q1) hL hmono h0 hlast
  have houter := card_outer_inter hK hi hN hcard0 hcard1 hcard2 hcard3 hin02 hin13 hunion
  have hinter_c : ((wordUnion (niceWord i q0 q1) t f0 ∪
      wordUnion (niceWord i q0 q1) t f2) ∩
      (wordUnion (niceWord i q0 q1) t f1 ∪ wordUnion (niceWord i q0 q1) t f3)).card = i + 1 :=
    houter.2.2
  have hWInter := W_inter_eq_transSet (s := niceWord i q0 q1) hL hmono h0 hlast
  have hcardT : (transSet (niceWord i q0 q1) t).card = i + 1 := by
    rw [← hWInter]; exact hinter_c
  have hcardIdx := nw_transIdx_card_le i q0 q1 hgc
  have hle : (transSet (niceWord i q0 q1) t).card ≤ (transIdx (niceWord i q0 q1)).card :=
    Finset.card_image_le
  have heq_card : (transSet (niceWord i q0 q1) t).card =
      (transIdx (niceWord i q0 q1)).card := by omega
  have hinj := Finset.card_image_iff.mp heq_card
  intro j1 j2 hj1 hj2 heq
  exact hinj (Finset.mem_coe.mpr hj1) (Finset.mem_coe.mpr hj2) heq

/-! ### Parity of the number of transitions before an index -/

private theorem even_succ_iff_not (c : ℕ) : Even (c + 1) ↔ ¬ Even c := by
  rw [Nat.even_iff, Nat.even_iff]
  have h1 : (c + 1) % 2 = (c % 2 + 1) % 2 := by rw [Nat.add_mod]
  by_cases h : c % 2 = 0
  · have h2 : (c % 2 + 1) % 2 = 1 := by rw [h]
    rw [h1, h2]; simp [h]
  · have hc : c % 2 = 1 := by omega
    have h2 : (c % 2 + 1) % 2 = 0 := by rw [hc]
    rw [h1, h2]; simp [h]

private def isTransF {L : ℕ} (f : Fin L → Bool) (j : Fin L) : Prop :=
  ∃ h2 : j.val + 1 < L, f j ≠ f ⟨j.val + 1, h2⟩

private noncomputable def transIdxF {L : ℕ} (f : Fin L → Bool) : Finset (Fin L) :=
  Finset.univ.filter (fun j : Fin L => isTransF f j)

private theorem pre_succ {L : ℕ} (f : Fin L → Bool) (n : ℕ) (hn : n < L) :
    (transIdxF f).filter (fun j : Fin L => j.val < n + 1)
      = if isTransF f ⟨n, hn⟩ then
          insert ⟨n, hn⟩ ((transIdxF f).filter (fun j : Fin L => j.val < n))
        else (transIdxF f).filter (fun j : Fin L => j.val < n) := by
  by_cases htr : isTransF f ⟨n, hn⟩
  · rw [if_pos htr]
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hjM, hjlt⟩
      by_cases hje : j.val = n
      · left; exact Fin.ext hje
      · right; exact ⟨hjM, by omega⟩
    · rintro (hje | ⟨hjM, hjlt⟩)
      · subst hje
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩, Nat.lt_succ_self n⟩
      · exact ⟨hjM, by omega⟩
  · rw [if_neg htr]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hjtr, hjlt⟩
      have hne : j.val ≠ n := by
        intro heq
        have hjeq : j = ⟨n, hn⟩ := Fin.ext heq
        rw [hjeq] at hjtr
        exact htr (Finset.mem_filter.mp hjtr).2
      exact ⟨hjtr, by omega⟩
    · rintro ⟨hjtr, hjlt⟩
      exact ⟨hjtr, by omega⟩

private theorem card_pre_succ {L : ℕ} (f : Fin L → Bool) (n : ℕ) (hn : n < L) :
    ((transIdxF f).filter (fun j : Fin L => j.val < n + 1)).card
      = ((transIdxF f).filter (fun j : Fin L => j.val < n)).card
        + (if isTransF f ⟨n, hn⟩ then 1 else 0) := by
  rw [pre_succ f n hn]
  by_cases htr : isTransF f ⟨n, hn⟩
  · rw [if_pos htr]
    have hnotmem : (⟨n, hn⟩ : Fin L) ∉ (transIdxF f).filter (fun j : Fin L => j.val < n) := by
      intro hmem
      have h := (Finset.mem_filter.mp hmem).2
      simp at h
    rw [Finset.card_insert_of_not_mem hnotmem, if_pos htr]
  · rw [if_neg htr, if_neg htr]
    simp

set_option maxHeartbeats 1000000 in
private theorem flip_parity_even {L : ℕ} (hL : 0 < L) (f : Fin L → Bool)
    (hf0 : f ⟨0, hL⟩ = true) :
    ∀ a : Fin L,
      (f a = true ↔
        Even ((transIdxF f).filter (fun j : Fin L => j.val < a.val)).card) := by
  have key : ∀ (n : ℕ) (hn : n < L),
      (f ⟨n, hn⟩ = true ↔
        Even ((transIdxF f).filter (fun j : Fin L => j.val < n)).card) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hempty : (transIdxF f).filter (fun j : Fin L => j.val < 0) = ∅ := by
        ext j; simp
      rw [hempty, Finset.card_empty]
      have htrue : (⟨0, hn⟩ : Fin L) = ⟨0, hL⟩ := Fin.ext rfl
      rw [htrue, hf0]
      have hEv : Even 0 := ⟨0, rfl⟩
      simp [hEv]
    | succ n ih =>
      intro hn
      have hnL : n < L := by omega
      have ih' := ih hnL
      have hcard := card_pre_succ f n hnL
      let bn : Fin L := ⟨n, hnL⟩
      have htrans : isTransF f bn ↔ f bn ≠ f ⟨n + 1, hn⟩ := by
        constructor
        · rintro ⟨h2, hne⟩
          intro heq
          exact hne heq
        · intro hne
          exact ⟨by simp only [bn]; exact hn, hne⟩
      by_cases hflip : f bn ≠ f ⟨n + 1, hn⟩
      · have htr : isTransF f bn := htrans.mpr hflip
        rw [hcard, if_pos htr]
        have hb : (f (⟨n + 1, hn⟩ : Fin L) = true) ↔ ¬ (f bn = true) := by
          have hne1 : f (⟨n + 1, hn⟩ : Fin L) ≠ f bn := fun h => hflip h.symm
          cases h1 : f bn <;> cases h2 : f (⟨n + 1, hn⟩ : Fin L) <;> simp_all
        rw [even_succ_iff_not]
        rw [← ih']
        exact hb
      · have htr : ¬ isTransF f bn := fun h => hflip (htrans.mp h)
        rw [hcard, if_neg htr]
        simp only [Nat.add_zero]
        have heq : f (⟨n + 1, hn⟩ : Fin L) = f bn := by
          by_contra hne
          exact hflip (Ne.symm hne)
        rw [heq]
        exact ih'
  intro a
  exact key a.val a.isLt

/-! ### The outer regular pair for a valid cut of `niceWord` -/

private theorem filter_inter_eq_trans {N : ℕ} {s : List (Fin 4)}
    {t : Fin (s.length + 1) → Fin N} (hmono : Monotone t) (hL : 0 < s.length)
    (h0 : (t ⟨0, Nat.succ_pos s.length⟩).val = 0)
    (hlast : (t ⟨s.length, Nat.lt_succ_self s.length⟩).val = N - 1)
    {x : Fin N} (a : Fin s.length)
    (ha1 : t a.castSucc ≤ x) (ha2 : x ≤ t a.succ)
    (hxnot : x ∉ (wordUnion s t f0 ∪ wordUnion s t f2) ∩
      (wordUnion s t f1 ∪ wordUnion s t f3)) :
    ((wordUnion s t f0 ∪ wordUnion s t f2) ∩
        (wordUnion s t f1 ∪ wordUnion s t f3)).filter (· < x)
      = ((transIdx s).filter (fun j : Fin s.length => j.val < a.val)).image
          (fun j : Fin s.length => t j.succ) := by
  rw [W_inter_eq_transSet hL hmono h0 hlast]
  ext y
  constructor
  · intro hy
    rw [Finset.mem_filter] at hy
    obtain ⟨hyT, hyx⟩ := hy
    rw [mem_transSet] at hyT
    obtain ⟨j, hj, rfl⟩ := hyT
    rw [Finset.mem_image]
    refine ⟨j, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨hj, ?_⟩
    by_contra hge
    have hge' : a.val ≤ j.val := by omega
    have hle1 : a.succ ≤ j.succ := Fin.le_def.mpr (by show a.val + 1 ≤ j.val + 1; omega)
    have hle2 : t a.succ ≤ t j.succ := hmono hle1
    have : x ≤ t j.succ := ha2.trans hle2
    exact (not_lt_of_ge this) hyx
  · intro hy
    rw [Finset.mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [Finset.mem_filter] at hj
    obtain ⟨hjT, hjlt⟩ := hj
    apply Finset.mem_filter.mpr
    constructor
    · rw [mem_transSet]
      exact ⟨j, hjT, rfl⟩
    · have hle : j.succ ≤ a.castSucc := Fin.le_def.mpr (by show j.val + 1 ≤ a.val; omega)
      have hsum : t j.succ ≤ x := (hmono hle).trans ha1
      refine lt_of_le_of_ne hsum ?_
      intro heq
      apply hxnot
      rw [W_inter_eq_transSet hL hmono h0 hlast]
      rw [mem_transSet]
      exact ⟨j, hjT, heq⟩

set_option maxHeartbeats 1000000 in
private theorem nw_outer_regularPair {N : ℕ} (i q0 q1 : ℕ)
    {t : Fin ((niceWord i q0 q1).length + 1) → Fin N}
    (hgc : goodCandidate i q0 q1) (p q K : ℕ) (hK : K ≤ p + q)
    (hi : i = p + q - K) (hN : N = p + q + K + 1)
    (hcard0 : (wordUnion (niceWord i q0 q1) t f0).card = p + 1)
    (hcard1 : (wordUnion (niceWord i q0 q1) t f1).card = p + 1)
    (hcard2 : (wordUnion (niceWord i q0 q1) t f2).card = q + 1)
    (hcard3 : (wordUnion (niceWord i q0 q1) t f3).card = q + 1)
    (hmono : Monotone t)
    (h0 : (t ⟨0, Nat.succ_pos (niceWord i q0 q1).length⟩).val = 0)
    (hlast : (t ⟨(niceWord i q0 q1).length, Nat.lt_succ_self _⟩).val = N - 1) :
    IsRegularPair i Finset.univ
      (wordUnion (niceWord i q0 q1) t f0 ∪ wordUnion (niceWord i q0 q1) t f2)
      (wordUnion (niceWord i q0 q1) t f1 ∪ wordUnion (niceWord i q0 q1) t f3) := by
  have hslen : (niceWord i q0 q1).length = i + 4 := by simp [niceWord_length]
  have hL : 0 < (niceWord i q0 q1).length := by omega
  have hb := nw_gc_bounds hgc
  have hin02 := nw_inter02_card i q0 q1 hgc hmono
  have hin13 := nw_inter13_card i q0 q1 hgc hmono
  have hunion := W_union_univ (s := niceWord i q0 q1) hL hmono h0 hlast
  have houter := card_outer_inter hK hi hN hcard0 hcard1 hcard2 hcard3 hin02 hin13 hunion
  obtain ⟨_, _, hInterCard⟩ := houter
  have hinj := nw_transSet_inj i q0 q1 hgc p q K hK hi hN
    hcard0 hcard1 hcard2 hcard3 hmono h0 hlast
  have hf0 : side ((niceWord i q0 q1).get ⟨0, hL⟩) = true := by
    have hz := nw_zero i q0 q1 (by omega) (by omega)
    have hpeq : (niceWord i q0 q1).get ⟨0, hL⟩ = f0 := hz
    rw [hpeq]; exact side_f0
  refine ⟨hunion, hInterCard, ?_⟩
  intro x _ hxnot
  let J : Finset (Fin (niceWord i q0 q1).length) :=
    Finset.univ.filter (fun j => t j.castSucc ≤ x ∧ x ≤ t j.succ)
  have hJne : J.Nonempty := by
    obtain ⟨j, h1, h2⟩ := exists_interval_cover t hL hmono h0 hlast x
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
  let a : Fin (niceWord i q0 q1).length := J.min' hJne
  have haJ : a ∈ J := Finset.min'_mem J hJne
  have ha1 : t a.castSucc ≤ x := (Finset.mem_filter.mp haJ).2.1
  have ha2 : x ≤ t a.succ := (Finset.mem_filter.mp haJ).2.2
  have hside_all : ∀ j : Fin (niceWord i q0 q1).length,
      t j.castSucc ≤ x → x ≤ t j.succ →
        side ((niceWord i q0 q1).get j) = side ((niceWord i q0 q1).get a) := by
    intro j h1 h2
    by_contra hne
    have hmem : x ∈ (wordUnion (niceWord i q0 q1) t f0 ∪
        wordUnion (niceWord i q0 q1) t f2) ∩
        (wordUnion (niceWord i q0 q1) t f1 ∪ wordUnion (niceWord i q0 q1) t f3) := by
      rw [Finset.mem_inter]
      constructor
      · cases hsj : side ((niceWord i q0 q1).get j) with
        | true => exact mem_W0_iff.mpr ⟨j, hsj, h1, h2⟩
        | false =>
            have hsa : side ((niceWord i q0 q1).get a) = true := by
              have hh := hne
              rw [hsj] at hh
              cases h : side ((niceWord i q0 q1).get a) <;> simp_all
            exact mem_W0_iff.mpr ⟨a, hsa, ha1, ha2⟩
      · cases hsj : side ((niceWord i q0 q1).get j) with
        | false => exact mem_W1_iff.mpr ⟨j, hsj, h1, h2⟩
        | true =>
            have hsa : side ((niceWord i q0 q1).get a) = false := by
              have hh := hne
              rw [hsj] at hh
              cases h : side ((niceWord i q0 q1).get a) <;> simp_all
            exact mem_W1_iff.mpr ⟨a, hsa, ha1, ha2⟩
    exact hxnot hmem
  have hxW0_iff : x ∈ (wordUnion (niceWord i q0 q1) t f0 ∪
        wordUnion (niceWord i q0 q1) t f2) ↔
      side ((niceWord i q0 q1).get a) = true := by
    constructor
    · intro hx
      rw [mem_W0_iff] at hx
      obtain ⟨j, hsj, h1, h2⟩ := hx
      rw [← hside_all j h1 h2]
      exact hsj
    · intro hsa
      exact mem_W0_iff.mpr ⟨a, hsa, ha1, ha2⟩
  have hfilter := filter_inter_eq_trans (s := niceWord i q0 q1) (t := t) hmono hL h0 hlast a ha1 ha2 hxnot
  have hcardEq :
      (((wordUnion (niceWord i q0 q1) t f0 ∪ wordUnion (niceWord i q0 q1) t f2) ∩
        (wordUnion (niceWord i q0 q1) t f1 ∪ wordUnion (niceWord i q0 q1) t f3)).filter (· < x)).card
        = ((transIdx (niceWord i q0 q1)).filter (fun j => j.val < a.val)).card := by
    rw [hfilter]
    apply Finset.card_image_of_injOn
    intro j1 hj1 j2 hj2 heq
    rw [Finset.mem_coe] at hj1 hj2
    have hj1' : j1 ∈ transIdx (niceWord i q0 q1) := (Finset.mem_filter.mp hj1).1
    have hj2' : j2 ∈ transIdx (niceWord i q0 q1) := (Finset.mem_filter.mp hj2).1
    exact hinj j1 j2 hj1' hj2' heq
  have hflip := flip_parity_even hL
    (fun j : Fin (niceWord i q0 q1).length => side ((niceWord i q0 q1).get j)) hf0 a
  have hidxF : transIdxF (fun j : Fin (niceWord i q0 q1).length =>
      side ((niceWord i q0 q1).get j)) = transIdx (niceWord i q0 q1) := rfl
  rw [hxW0_iff, hflip, hidxF, hcardEq]

/-! ### The inner `0`-regular pairs for a `niceWord` -/

private theorem nw_regularPair_zero_f0f2 {N : ℕ} (i q0 q1 : ℕ)
    {t : Fin ((niceWord i q0 q1).length + 1) → Fin N}
    (hgc : goodCandidate i q0 q1) (hmono : Monotone t) :
    IsRegularPair 0
      (wordUnion (niceWord i q0 q1) t f0 ∪ wordUnion (niceWord i q0 q1) t f2)
      (wordUnion (niceWord i q0 q1) t f0)
      (wordUnion (niceWord i q0 q1) t f2) := by
  have hslen : (niceWord i q0 q1).length = i + 4 := by simp [niceWord_length]
  have hb := nw_gc_bounds hgc
  have hord : ∀ x y : Fin (niceWord i q0 q1).length,
      (niceWord i q0 q1).get x = f0 → (niceWord i q0 q1).get y = f2 → x.val < y.val := by
    intro x y hx hy
    exact nw_f0_before_f2 i q0 q1 x.val y.val (by omega) (by omega) (by simpa using hx) (by simpa using hy)
  let b : Fin (niceWord i q0 q1).length := ⟨q0, by simp [niceWord_length]; omega⟩
  have hb2 : (niceWord i q0 q1).get b = f2 := by
    have h := nw_label_q0 i q0 q1 hgc
    simpa [b] using h
  have hbpos : 0 < b.val := by simp [b]; omega
  have hbpred : (niceWord i q0 q1).get ⟨b.val - 1, by omega⟩ = f0 := by
    have h := nw_label_q0_pred i q0 q1 hgc
    have hidx : (⟨b.val - 1, by omega⟩ : Fin (niceWord i q0 q1).length) =
        ⟨q0 - 1, by simp [niceWord_length]; omega⟩ := by
      apply Fin.ext; simp [b]
    rw [hidx]
    simpa using h
  obtain ⟨hinter, hcmp⟩ := inter_singleton_and_cmp hmono hord hb2 hbpos hbpred
  exact isRegularPair_zero_of_singleton hinter hcmp

private theorem nw_regularPair_zero_f1f3 {N : ℕ} (i q0 q1 : ℕ)
    {t : Fin ((niceWord i q0 q1).length + 1) → Fin N}
    (hgc : goodCandidate i q0 q1) (hmono : Monotone t) :
    IsRegularPair 0
      (wordUnion (niceWord i q0 q1) t f1 ∪ wordUnion (niceWord i q0 q1) t f3)
      (wordUnion (niceWord i q0 q1) t f1)
      (wordUnion (niceWord i q0 q1) t f3) := by
  have hslen : (niceWord i q0 q1).length = i + 4 := by simp [niceWord_length]
  have hb := nw_gc_bounds hgc
  have hord : ∀ x y : Fin (niceWord i q0 q1).length,
      (niceWord i q0 q1).get x = f1 → (niceWord i q0 q1).get y = f3 → x.val < y.val := by
    intro x y hx hy
    exact nw_f1_before_f3 i q0 q1 x.val y.val (by omega) (by omega) (by simpa using hx) (by simpa using hy)
  let b : Fin (niceWord i q0 q1).length := ⟨q1, by simp [niceWord_length]; omega⟩
  have hb3 : (niceWord i q0 q1).get b = f3 := by
    have h := nw_label_q1 i q0 q1 hgc
    simpa [b] using h
  have hbpos : 0 < b.val := by simp [b]; omega
  have hbpred : (niceWord i q0 q1).get ⟨b.val - 1, by omega⟩ = f1 := by
    have h := nw_label_q1_pred i q0 q1 hgc
    have hidx : (⟨b.val - 1, by omega⟩ : Fin (niceWord i q0 q1).length) =
        ⟨q1 - 1, by simp [niceWord_length]; omega⟩ := by
      apply Fin.ext; simp [b]
    rw [hidx]
    simpa using h
  obtain ⟨hinter, hcmp⟩ := inter_singleton_and_cmp hmono hord hb3 hbpos hbpred
  exact isRegularPair_zero_of_singleton hinter hcmp

/-! ### Main theorem: every valid indexed table cut yields a compatible quadruple -/


private theorem cutValid_transport {s₁ s₂ : List (Fin 4)} {N p q : ℕ}
    (hseq : s₁ = s₂) {t : Fin (s₁.length + 1) → Fin N}
    (ht : tableRedCutValid p q N s₁ t) :
    tableRedCutValid p q N s₂
      (fun k => t ⟨k.val, by have hlen := congrArg List.length hseq; have := k.isLt; omega⟩) := by
  cases hseq
  exact ht

private theorem wordUnion_transport {s₁ s₂ : List (Fin 4)} {N : ℕ}
    (hseq : s₁ = s₂) (t : Fin (s₁.length + 1) → Fin N) (l : Fin 4) :
    wordUnion s₂ (fun k => t ⟨k.val, by have hlen := congrArg List.length hseq; have := k.isLt; omega⟩) l
      = wordUnion s₁ t l := by
  cases hseq
  rfl

set_option maxHeartbeats 2000000 in
theorem tableRedCutQuadruple_valid (hb : WordBundle) (p q K : ℕ)
    (hK : K ≤ p + q) (hpos : 0 < p + q + K) :
    ∀ d : TableRedCutData p q K,
      tableRedQuadrupleValid p q K (tableRedCutQuadruple p q K d) := by
  intro d
  rcases d with ⟨j, tt⟩
  rcases tt with ⟨t, ht⟩
  let i := p + q - K
  have hjlen : j.val < (trFGoodBits i).length := by
    have := j.isLt
    simpa [i, trFWords] using this
  let bits := (trFGoodBits i).get ⟨j.val, hjlen⟩
  have hbits : bits ∈ trFGoodBits i := List.get_mem _ _
  have htable : tableRedWord p q K j = trFWord bits := by
    show ((trFGoodBits i).map trFWord).get j = trFWord bits
    rw [List.get_map]
  obtain ⟨q0, q1, hgc, hword⟩ := hb.goodWord i bits hbits
  have hs : tableRedWord p q K j = niceWord i q0 q1 := htable.trans hword
  let t₂ : Fin ((niceWord i q0 q1).length + 1) → Fin (p + q + K + 1) :=
    fun k => t ⟨k.val, by have hlen := congrArg List.length hs; have := k.isLt; omega⟩
  have ht₂ : tableRedCutValid p q (p + q + K + 1) (niceWord i q0 q1) t₂ :=
    cutValid_transport (p := p) (q := q) hs ht
  obtain ⟨hmono, h0v, hlastv, hdisj, hc0, hc1, hc2, hc3⟩ := ht₂
  have hreg02 := nw_regularPair_zero_f0f2 i q0 q1 hgc hmono
  have hreg13 := nw_regularPair_zero_f1f3 i q0 q1 hgc hmono
  have houter := nw_outer_regularPair i q0 q1 hgc p q K hK rfl rfl hc0 hc1 hc2 hc3 hmono h0v hlastv
  have hunion := W_union_univ (s := niceWord i q0 q1)
    (by simp [niceWord_length]) hmono h0v hlastv
  have hcards := card_outer_inter (s := niceWord i q0 q1) (t := t₂)
    (p := p) (q := q) (K := K) (i := i) hK rfl rfl hc0 hc1 hc2 hc3
    (nw_inter02_card i q0 q1 hgc hmono) (nw_inter13_card i q0 q1 hgc hmono) hunion
  obtain ⟨hW0card, hW1card, _⟩ := hcards
  unfold tableRedQuadrupleValid tableRedCutQuadruple CartanQuadrupleValid
  dsimp only
  rw [← wordUnion_transport hs t f0,
      ← wordUnion_transport hs t f1,
      ← wordUnion_transport hs t f2,
      ← wordUnion_transport hs t f3]
  refine ⟨hW0card, hW1card, hc0, hc1, hc2, hc3, hreg02, hreg13, houter⟩

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Valid







