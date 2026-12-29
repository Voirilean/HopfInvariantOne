import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReduction
import HopfInvariantOne.Specs.SteenrodSquaresCartanWordStructure

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Injective

open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction
open HopfInvariantOne.Specs.CartanWordTools

/-! ## Part 1: `trFWords i` has no duplicates -/

private def firstIdx (a : Fin 4) : List (Fin 4) → ℕ
  | [] => 0
  | x :: xs => if x = a then 0 else firstIdx a xs + 1

private lemma firstIdx_eq_of_getElem (l : List (Fin 4)) (a : Fin 4) (k : ℕ) (hk : k < l.length)
    (heq : l[k] = a) (hprev : ∀ m : ℕ, (hm : m < k) → l[m]'(by omega) ≠ a) :
    firstIdx a l = k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at heq
      simp [firstIdx, heq]
    | succ k' =>
      have hne : x ≠ a := by simpa using hprev 0 (Nat.zero_lt_succ k')
      simp only [firstIdx, if_neg hne]
      congr 1
      apply ih k' (by simpa using hk)
      · simpa using heq
      · intro m hm
        simpa using hprev (m + 1) (Nat.succ_lt_succ hm)

private lemma parSeq_ne {start len : ℕ} {a b c : Fin 4}
    (hac : a ≠ c) (hbc : b ≠ c) (m : ℕ) (hm : m < (parSeq start len a b).length) :
    (parSeq start len a b)[m] ≠ c := by
  rw [parSeq_length] at hm
  rw [parSeq_getElem start len a b m hm]
  split_ifs <;> assumption

private lemma trFWordMap_false_firstIdx (i : ℕ) :
    firstIdx f2 (trFWordMap i (fun _ => false)) = (if i % 2 = 0 then i + 1 else i + 3) ∧
    firstIdx f3 (trFWordMap i (fun _ => false)) = (if i % 2 = 0 then i + 3 else i + 1) := by
  rw [trFWordMap_false]
  by_cases hi : i % 2 = 0
  · rw [if_pos hi, if_pos hi, trRow_even i hi]
    constructor
    · apply firstIdx_eq_of_getElem _ f2 (i + 1) (by simp [parSeq_length])
      · rw [List.getElem_append_right (by simp [parSeq_length])]
        simp [parSeq_length]
      · intro m hm
        by_cases hmi : m < i
        · rw [List.getElem_append_left (by simp [parSeq_length, hmi])]
          exact parSeq_ne (by decide) (by decide) m (by simp [parSeq_length, hmi])
        · have hmeq : m = i := by omega
          subst hmeq
          rw [List.getElem_append_right (by simp [parSeq_length])]
          simp [parSeq_length]; decide
    · apply firstIdx_eq_of_getElem _ f3 (i + 3) (by simp [parSeq_length])
      · rw [List.getElem_append_right (by simp [parSeq_length])]
        simp [parSeq_length]
      · intro m hm
        by_cases hmi : m < i
        · rw [List.getElem_append_left (by simp [parSeq_length, hmi])]
          exact parSeq_ne (by decide) (by decide) m (by simp [parSeq_length, hmi])
        · rw [List.getElem_append_right (by simp [parSeq_length]; omega)]
          simp only [parSeq_length]
          have hcase : m - i = 0 ∨ m - i = 1 ∨ m - i = 2 := by omega
          rcases hcase with h | h | h <;> simp [h] <;> decide
  · rw [if_neg hi, if_neg hi, trRow_odd i hi]
    constructor
    · apply firstIdx_eq_of_getElem _ f2 (i + 3) (by simp [parSeq_length])
      · rw [List.getElem_append_right (by simp [parSeq_length])]
        simp [parSeq_length]
      · intro m hm
        by_cases hmi : m < i
        · rw [List.getElem_append_left (by simp [parSeq_length, hmi])]
          exact parSeq_ne (by decide) (by decide) m (by simp [parSeq_length, hmi])
        · rw [List.getElem_append_right (by simp [parSeq_length]; omega)]
          simp only [parSeq_length]
          have hcase : m - i = 0 ∨ m - i = 1 ∨ m - i = 2 := by omega
          rcases hcase with h | h | h <;> simp [h] <;> decide
    · apply firstIdx_eq_of_getElem _ f3 (i + 1) (by simp [parSeq_length])
      · rw [List.getElem_append_right (by simp [parSeq_length])]
        simp [parSeq_length]
      · intro m hm
        by_cases hmi : m < i
        · rw [List.getElem_append_left (by simp [parSeq_length, hmi])]
          exact parSeq_ne (by decide) (by decide) m (by simp [parSeq_length, hmi])
        · have hmeq : m = i := by omega
          subst hmeq
          rw [List.getElem_append_right (by simp [parSeq_length])]
          simp [parSeq_length]; decide

private lemma trFWordMap_single_firstIdx (i p : ℕ) (hp : p < i) :
    firstIdx f2 (trFWordMap i (fun j => j == p)) =
      (if p % 2 = 0 then p + 1 else if i % 2 = 0 then i + 2 else i + 3) ∧
    firstIdx f3 (trFWordMap i (fun j => j == p)) =
      (if p % 2 = 0 then if i % 2 = 0 then i + 3 else i + 2 else p + 1) := by
  rw [trFWordMap_single i p hp]
  have hlen12 : (parSeq 0 p f0 f1 ++ rowTwoStep p).length = p + 2 := by
    simp [parSeq_length, rowTwoStep_length]
  have hlen123 : ((parSeq 0 p f0 f1 ++ rowTwoStep p) ++ midSingle i p).length = i + 1 := by
    rw [List.length_append, hlen12, midSingle_length]; omega
  have hlenAll : (((parSeq 0 p f0 f1 ++ rowTwoStep p) ++ midSingle i p) ++ tailSingle i p).length =
      i + 4 := by
    rw [List.length_append, hlen123, tailSingle_length]
  by_cases hp2 : p % 2 = 0
  · rw [if_pos hp2, if_pos hp2]
    have hrow : rowTwoStep p = [f0, f2] := by simp [rowTwoStep, hp2]
    have hmid : midSingle i p = parSeq (p + 1) (i - (p + 1)) f2 f1 := by simp [midSingle, hp2]
    constructor
    · apply firstIdx_eq_of_getElem _ f2 (p + 1) (by omega)
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_right (by simp [parSeq_length])]
        simp only [parSeq_length, hrow, show p + 1 - p = 1 by omega]; rfl
      · intro m hm
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        by_cases hmp : m < p
        · rw [List.getElem_append_left (by simp [parSeq_length, hmp])]
          exact parSeq_ne (by decide) (by decide) m (by simp [parSeq_length, hmp])
        · have hmeq : m = p := by omega
          subst hmeq
          rw [List.getElem_append_right (by simp [parSeq_length])]
          simp only [parSeq_length, hrow, Nat.sub_self, List.getElem_cons_zero]; decide
    · have hprev_i1 : ∀ m : ℕ, (hm : m < i + 1) →
          (((parSeq 0 p f0 f1 ++ rowTwoStep p) ++ midSingle i p) ++ tailSingle i p)[m]'(by omega) ≠ f3 := by
        intro m hm
        rw [List.getElem_append_left (by omega)]
        by_cases hm2 : m < p + 2
        · rw [List.getElem_append_left (by omega)]
          by_cases hmp : m < p
          · rw [List.getElem_append_left (by simp [parSeq_length, hmp])]
            exact parSeq_ne (by decide) (by decide) m (by simp [parSeq_length, hmp])
          · rw [List.getElem_append_right (by simp [parSeq_length]; omega)]
            simp only [parSeq_length, hrow]
            have hcase : m - p = 0 ∨ m - p = 1 := by omega
            rcases hcase with h | h <;> simp only [h, List.getElem_cons_zero, List.getElem_cons_succ] <;> decide
        · rw [List.getElem_append_right (by omega)]
          simp only [hlen12, hmid]
          exact parSeq_ne (by decide) (by decide) (m - (p + 2)) (by simp [parSeq_length]; omega)
      by_cases hi : i % 2 = 0
      · rw [if_pos hi]
        have htail : tailSingle i p = [f2, f1, f3] := by simp [tailSingle, hp2, hi]
        apply firstIdx_eq_of_getElem _ f3 (i + 3) (by omega)
        · rw [List.getElem_append_right (by omega)]
          simp only [hlen123, htail, show i + 3 - (i + 1) = 2 by omega]; rfl
        · intro m hm
          by_cases hm1 : m < i + 1
          · exact hprev_i1 m hm1
          · rw [List.getElem_append_right (by omega)]
            simp only [hlen123, htail]
            have hcase : m - (i + 1) = 0 ∨ m - (i + 1) = 1 := by omega
            rcases hcase with h | h <;> simp only [h, List.getElem_cons_zero, List.getElem_cons_succ] <;> decide
      · rw [if_neg hi]
        have htail : tailSingle i p = [f1, f3, f2] := by simp [tailSingle, hp2, hi]
        apply firstIdx_eq_of_getElem _ f3 (i + 2) (by omega)
        · rw [List.getElem_append_right (by omega)]
          simp only [hlen123, htail, show i + 2 - (i + 1) = 1 by omega]; rfl
        · intro m hm
          by_cases hm1 : m < i + 1
          · exact hprev_i1 m hm1
          · have hmeq : m = i + 1 := by omega
            subst hmeq
            rw [List.getElem_append_right (by omega)]
            simp only [hlen123, htail, Nat.sub_self, List.getElem_cons_zero]; decide
  · rw [if_neg hp2, if_neg hp2]
    have hrow : rowTwoStep p = [f1, f3] := by simp [rowTwoStep, hp2]
    have hmid : midSingle i p = parSeq (p + 1) (i - (p + 1)) f0 f3 := by simp [midSingle, hp2]
    constructor
    · have hprev_i1 : ∀ m : ℕ, (hm : m < i + 1) →
          (((parSeq 0 p f0 f1 ++ rowTwoStep p) ++ midSingle i p) ++ tailSingle i p)[m]'(by omega) ≠ f2 := by
        intro m hm
        rw [List.getElem_append_left (by omega)]
        by_cases hm2 : m < p + 2
        · rw [List.getElem_append_left (by omega)]
          by_cases hmp : m < p
          · rw [List.getElem_append_left (by simp [parSeq_length, hmp])]
            exact parSeq_ne (by decide) (by decide) m (by simp [parSeq_length, hmp])
          · rw [List.getElem_append_right (by simp [parSeq_length]; omega)]
            simp only [parSeq_length, hrow]
            have hcase : m - p = 0 ∨ m - p = 1 := by omega
            rcases hcase with h | h <;> simp only [h, List.getElem_cons_zero, List.getElem_cons_succ] <;> decide
        · rw [List.getElem_append_right (by omega)]
          simp only [hlen12, hmid]
          exact parSeq_ne (by decide) (by decide) (m - (p + 2)) (by simp [parSeq_length]; omega)
      by_cases hi : i % 2 = 0
      · rw [if_pos hi]
        have htail : tailSingle i p = [f0, f2, f3] := by simp [tailSingle, hp2, hi]
        apply firstIdx_eq_of_getElem _ f2 (i + 2) (by omega)
        · rw [List.getElem_append_right (by omega)]
          simp only [hlen123, htail, show i + 2 - (i + 1) = 1 by omega]; rfl
        · intro m hm
          by_cases hm1 : m < i + 1
          · exact hprev_i1 m hm1
          · have hmeq : m = i + 1 := by omega
            subst hmeq
            rw [List.getElem_append_right (by omega)]
            simp only [hlen123, htail, Nat.sub_self, List.getElem_cons_zero]; decide
      · rw [if_neg hi]
        have htail : tailSingle i p = [f3, f0, f2] := by simp [tailSingle, hp2, hi]
        apply firstIdx_eq_of_getElem _ f2 (i + 3) (by omega)
        · rw [List.getElem_append_right (by omega)]
          simp only [hlen123, htail, show i + 3 - (i + 1) = 2 by omega]; rfl
        · intro m hm
          by_cases hm1 : m < i + 1
          · exact hprev_i1 m hm1
          · rw [List.getElem_append_right (by omega)]
            simp only [hlen123, htail]
            have hcase : m - (i + 1) = 0 ∨ m - (i + 1) = 1 := by omega
            rcases hcase with h | h <;> simp only [h, List.getElem_cons_zero, List.getElem_cons_succ] <;> decide
    · apply firstIdx_eq_of_getElem _ f3 (p + 1) (by omega)
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_right (by simp [parSeq_length])]
        simp only [parSeq_length, hrow, show p + 1 - p = 1 by omega]; rfl
      · intro m hm
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        by_cases hmp : m < p
        · rw [List.getElem_append_left (by simp [parSeq_length, hmp])]
          exact parSeq_ne (by decide) (by decide) m (by simp [parSeq_length, hmp])
        · have hmeq : m = p := by omega
          subst hmeq
          rw [List.getElem_append_right (by simp [parSeq_length])]
          simp only [parSeq_length, hrow, Nat.sub_self, List.getElem_cons_zero]; decide

private lemma trFWordMap_pair_firstIdx (i p q : ℕ) (hpq : p < q) (hqi : q < i) (hpar : p % 2 ≠ q % 2) :
    firstIdx f2 (trFWordMap i (fun j => (j == p) || (j == q))) =
      (if p % 2 = 0 then p + 1 else q + 2) ∧
    firstIdx f3 (trFWordMap i (fun j => (j == p) || (j == q))) =
      (if p % 2 = 0 then q + 2 else p + 1) := by
  rw [trFWordMap_pair i p q hpq hqi hpar]
  have hlen12 : (parSeq 0 p f0 f1 ++ rowTwoStep p).length = p + 2 := by
    simp [parSeq_length, rowTwoStep_length]
  have hlen123 : ((parSeq 0 p f0 f1 ++ rowTwoStep p) ++ midPair i p q).length = q + 1 := by
    rw [List.length_append, hlen12, midPair_length]; omega
  have hlen1234 : (((parSeq 0 p f0 f1 ++ rowTwoStep p) ++ midPair i p q) ++ rowTwoStep q).length =
      q + 3 := by
    rw [List.length_append, hlen123, rowTwoStep_length]
  have hlen12345 :
      ((((parSeq 0 p f0 f1 ++ rowTwoStep p) ++ midPair i p q) ++ rowTwoStep q) ++ afterPair i q).length =
        i + 2 := by
    rw [List.length_append, hlen1234, afterPair_length]; omega
  have hlenAll :
      (((((parSeq 0 p f0 f1 ++ rowTwoStep p) ++ midPair i p q) ++ rowTwoStep q) ++ afterPair i q) ++
        tailPair i).length = i + 4 := by
    rw [List.length_append, hlen12345, tailPair_length]
  by_cases hp2 : p % 2 = 0
  · have hq2 : q % 2 ≠ 0 := by omega
    rw [if_pos hp2, if_pos hp2]
    have hrowP : rowTwoStep p = [f0, f2] := by simp [rowTwoStep, hp2]
    have hrowQ : rowTwoStep q = [f1, f3] := by simp [rowTwoStep, hq2]
    have hmid : midPair i p q = parSeq (p + 1) (q - (p + 1)) f2 f1 := by simp [midPair, hp2]
    constructor
    · apply firstIdx_eq_of_getElem _ f2 (p + 1) (by omega)
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_right (by simp [parSeq_length])]
        simp only [parSeq_length, hrowP, show p + 1 - p = 1 by omega]; rfl
      · intro m hm
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        by_cases hmp : m < p
        · rw [List.getElem_append_left (by simp [parSeq_length, hmp])]
          exact parSeq_ne (by decide) (by decide) m (by simp [parSeq_length, hmp])
        · have hmeq : m = p := by omega
          subst hmeq
          rw [List.getElem_append_right (by simp [parSeq_length])]
          simp only [parSeq_length, hrowP, Nat.sub_self, List.getElem_cons_zero]; decide
    · apply firstIdx_eq_of_getElem _ f3 (q + 2) (by omega)
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_right (by omega)]
        simp only [hlen123, hrowQ, show q + 2 - (q + 1) = 1 by omega]; rfl
      · intro m hm
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        by_cases hmq1 : m < q + 1
        · rw [List.getElem_append_left (by omega)]
          by_cases hmp2 : m < p + 2
          · rw [List.getElem_append_left (by omega)]
            by_cases hmp : m < p
            · rw [List.getElem_append_left (by simp [parSeq_length, hmp])]
              exact parSeq_ne (by decide) (by decide) m (by simp [parSeq_length, hmp])
            · rw [List.getElem_append_right (by simp [parSeq_length]; omega)]
              simp only [parSeq_length, hrowP]
              have hcase : m - p = 0 ∨ m - p = 1 := by omega
              rcases hcase with h | h <;> simp only [h, List.getElem_cons_zero, List.getElem_cons_succ] <;> decide
          · rw [List.getElem_append_right (by omega)]
            simp only [hlen12, hmid]
            exact parSeq_ne (by decide) (by decide) (m - (p + 2)) (by simp [parSeq_length]; omega)
        · have hmeq : m = q + 1 := by omega
          subst hmeq
          rw [List.getElem_append_right (by omega)]
          simp only [hlen123, hrowQ, Nat.sub_self, List.getElem_cons_zero]; decide
  · have hq2 : q % 2 = 0 := by omega
    rw [if_neg hp2, if_neg hp2]
    have hrowP : rowTwoStep p = [f1, f3] := by simp [rowTwoStep, hp2]
    have hrowQ : rowTwoStep q = [f0, f2] := by simp [rowTwoStep, hq2]
    have hmid : midPair i p q = parSeq (p + 1) (q - (p + 1)) f0 f3 := by simp [midPair, hp2]
    constructor
    · apply firstIdx_eq_of_getElem _ f2 (q + 2) (by omega)
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_right (by omega)]
        simp only [hlen123, hrowQ, show q + 2 - (q + 1) = 1 by omega]; rfl
      · intro m hm
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        by_cases hmq1 : m < q + 1
        · rw [List.getElem_append_left (by omega)]
          by_cases hmp2 : m < p + 2
          · rw [List.getElem_append_left (by omega)]
            by_cases hmp : m < p
            · rw [List.getElem_append_left (by simp [parSeq_length, hmp])]
              exact parSeq_ne (by decide) (by decide) m (by simp [parSeq_length, hmp])
            · rw [List.getElem_append_right (by simp [parSeq_length]; omega)]
              simp only [parSeq_length, hrowP]
              have hcase : m - p = 0 ∨ m - p = 1 := by omega
              rcases hcase with h | h <;> simp only [h, List.getElem_cons_zero, List.getElem_cons_succ] <;> decide
          · rw [List.getElem_append_right (by omega)]
            simp only [hlen12, hmid]
            exact parSeq_ne (by decide) (by decide) (m - (p + 2)) (by simp [parSeq_length]; omega)
        · have hmeq : m = q + 1 := by omega
          subst hmeq
          rw [List.getElem_append_right (by omega)]
          simp only [hlen123, hrowQ, Nat.sub_self, List.getElem_cons_zero]; decide
    · apply firstIdx_eq_of_getElem _ f3 (p + 1) (by omega)
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_right (by simp [parSeq_length])]
        simp only [parSeq_length, hrowP, show p + 1 - p = 1 by omega]; rfl
      · intro m hm
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        by_cases hmp : m < p
        · rw [List.getElem_append_left (by simp [parSeq_length, hmp])]
          exact parSeq_ne (by decide) (by decide) m (by simp [parSeq_length, hmp])
        · have hmeq : m = p := by omega
          subst hmeq
          rw [List.getElem_append_right (by simp [parSeq_length])]
          simp only [parSeq_length, hrowP, Nat.sub_self, List.getElem_cons_zero]; decide

private lemma trFWord_zero_firstIdx (i : ℕ) :
    firstIdx f2 (trFWord (List.replicate i false)) = (if i % 2 = 0 then i + 1 else i + 3) ∧
    firstIdx f3 (trFWord (List.replicate i false)) = (if i % 2 = 0 then i + 3 else i + 1) := by
  have hrep : List.replicate i false = (List.range i).map (fun _ => false) := by
    apply List.ext_getElem <;> simp
  rw [hrep, trFWord_range]
  exact trFWordMap_false_firstIdx i

private lemma trFWord_single_firstIdx (i p : ℕ) (hp : p < i) :
    firstIdx f2 (trFWord ((List.range i).map (fun j => j == p))) =
      (if p % 2 = 0 then p + 1 else if i % 2 = 0 then i + 2 else i + 3) ∧
    firstIdx f3 (trFWord ((List.range i).map (fun j => j == p))) =
      (if p % 2 = 0 then if i % 2 = 0 then i + 3 else i + 2 else p + 1) := by
  rw [trFWord_range]
  exact trFWordMap_single_firstIdx i p hp

private lemma trFWord_pair_firstIdx (i p q : ℕ) (hpq : p < q) (hqi : q < i) (hpar : (p + q) % 2 = 1) :
    firstIdx f2 (trFWord ((List.range i).map (fun j => j == p || j == q))) =
      (if p % 2 = 0 then p + 1 else q + 2) ∧
    firstIdx f3 (trFWord ((List.range i).map (fun j => j == p || j == q))) =
      (if p % 2 = 0 then q + 2 else p + 1) := by
  rw [trFWord_range]
  exact trFWordMap_pair_firstIdx i p q hpq hqi (by omega)

private lemma nodup_filterMap_of_inj_on {α β : Type*} (f : α → Option β) (l : List α)
    (hl : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, ∀ c, f a = some c → f b = some c → a = b) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.filterMap_cons]
    cases hx : f x with
    | none =>
      exact ih hl.2 (fun a ha b hb c h1 h2 =>
        hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) c h1 h2)
    | some y =>
      rw [List.nodup_cons]
      refine ⟨?_, ih hl.2 (fun a ha b hb c h1 h2 =>
        hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) c h1 h2)⟩
      intro hmem
      rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨z, hz, hfz⟩
      have hxz := hinj x (by simp) z (List.mem_cons_of_mem x hz) y hx hfz
      exact hl.1 (hxz ▸ hz)

private lemma trFWords_nodup (i : ℕ) : (trFWords i).Nodup := by
  unfold trFWords trFGoodBits
  simp only [List.map_cons, List.map_append, List.map_map, List.map_flatMap, List.nodup_cons,
    List.nodup_append]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- zero word not in singles ++ pairs
    intro hmem
    have h0 := trFWord_zero_firstIdx i
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_filterMap, Function.comp_apply] at hmem
    rcases hmem with ⟨p, hp, hpeq⟩ | ⟨p, hp, b, ⟨q, hq, hcond⟩, hpqeq⟩
    · have h1 := trFWord_single_firstIdx i p hp
      rw [hpeq] at h1
      split_ifs at h0 h1 <;> omega
    · by_cases hc : p < q ∧ (p + q) % 2 = 1
      · simp only [if_pos hc, Option.some.injEq] at hcond
        subst hcond
        have h2 := trFWord_pair_firstIdx i p q hc.1 hq hc.2
        rw [hpqeq] at h2
        split_ifs at h0 h2 <;> omega
      · simp [if_neg hc] at hcond
  · -- singles nodup
    rw [List.nodup_map_iff_inj_on (List.nodup_range i)]
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [List.mem_range] at hp₁ hp₂
    simp only [Function.comp_apply] at heq
    have h1 := trFWord_single_firstIdx i p₁ hp₁
    have h2 := trFWord_single_firstIdx i p₂ hp₂
    rw [heq] at h1
    split_ifs at h1 h2 <;> omega
  · -- pairs nodup
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [List.mem_range] at hp
      have hfm : ((List.range i).filterMap (fun q =>
          if p < q ∧ (p + q) % 2 = 1 then
            some ((List.range i).map (fun j => j == p || j == q))
          else none)).map trFWord =
        (List.range i).filterMap (fun q =>
          if p < q ∧ (p + q) % 2 = 1 then
            some (trFWord ((List.range i).map (fun j => j == p || j == q)))
          else none) := by
        rw [List.map_filterMap]
        congr 1; funext q; split_ifs <;> rfl
      rw [hfm]
      apply nodup_filterMap_of_inj_on _ _ (List.nodup_range i)
      intro q₁ hq₁m q₂ hq₂m w hq₁ hq₂
      simp only [List.mem_range] at hq₁m hq₂m
      by_cases hc1 : p < q₁ ∧ (p + q₁) % 2 = 1
      · simp only [if_pos hc1, Option.some.injEq] at hq₁
        by_cases hc2 : p < q₂ ∧ (p + q₂) % 2 = 1
        · simp only [if_pos hc2, Option.some.injEq] at hq₂
          have ha := trFWord_pair_firstIdx i p q₁ hc1.1 hq₁m hc1.2
          have hb := trFWord_pair_firstIdx i p q₂ hc2.1 hq₂m hc2.2
          rw [hq₁, ← hq₂] at ha
          split_ifs at ha hb <;> omega
        · simp [if_neg hc2] at hq₂
      · simp [if_neg hc1] at hq₁
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [List.getElem_range]
      intro w hw₁ hw₂
      simp only [List.mem_map, List.mem_filterMap, List.mem_range] at hw₁ hw₂
      rcases hw₁ with ⟨b₁, ⟨q₁, hq₁, hc₁⟩, rfl⟩
      rcases hw₂ with ⟨b₂, ⟨q₂, hq₂, hc₂⟩, heq⟩
      by_cases h1 : a < q₁ ∧ (a + q₁) % 2 = 1
      · simp only [if_pos h1, Option.some.injEq] at hc₁
        subst hc₁
        by_cases h2 : b < q₂ ∧ (b + q₂) % 2 = 1
        · simp only [if_pos h2, Option.some.injEq] at hc₂
          subst hc₂
          have ha' := trFWord_pair_firstIdx i a q₁ h1.1 hq₁ h1.2
          have hb' := trFWord_pair_firstIdx i b q₂ h2.1 hq₂ h2.2
          rw [← heq] at ha'
          split_ifs at ha' hb' <;> omega
        · simp [if_neg h2] at hc₂
      · simp [if_neg h1] at hc₁
  · -- singles disjoint from pairs
    intro w hw₁ hw₂
    simp only [List.mem_map, List.mem_range, Function.comp_apply] at hw₁
    simp only [List.mem_flatMap, List.mem_map, List.mem_filterMap, List.mem_range] at hw₂
    rcases hw₁ with ⟨p₁, hp₁, rfl⟩
    rcases hw₂ with ⟨p₂, hp₂, b₂, ⟨q₂, hq₂, hc₂⟩, heq⟩
    by_cases h2 : p₂ < q₂ ∧ (p₂ + q₂) % 2 = 1
    · simp only [if_pos h2, Option.some.injEq] at hc₂
      subst hc₂
      have h1 := trFWord_single_firstIdx i p₁ hp₁
      have h2' := trFWord_pair_firstIdx i p₂ q₂ h2.1 hq₂ h2.2
      rw [heq] at h2'
      split_ifs at h1 h2' <;> omega
    · simp [if_neg h2] at hc₂

/-! ## Part 2: Structural lemmas for `niceWord i q0 q1` under `goodCandidate i q0 q1` -/

private def nwG (q0 q1 k : ℕ) : ℕ :=
  k - (if q0 ≤ k then 1 else 0) - (if q1 ≤ k then 1 else 0)

private def nwM0 (q0 q1 : ℕ) : ℕ :=
  if q0 < q1 then q0 - 1 else q0 - 2

private def nwM1 (q0 q1 : ℕ) : ℕ :=
  if q0 < q1 then q1 - 2 else q1 - 1

private def nwK (q0 q1 r : ℕ) : ℕ :=
  r + 1 + (if nwM0 q0 q1 ≤ r then 1 else 0) + (if nwM1 q0 q1 ≤ r then 1 else 0)

private lemma goodCandidate_sep {i q0 q1 : ℕ} (h : goodCandidate i q0 q1) :
    (q0 + 2 ≤ q1 ∧ q0 % 2 = 1 ∧ q1 % 2 = 1) ∨
    (q1 + 2 ≤ q0 ∧ q0 % 2 = 0 ∧ q1 % 2 = 0) := by
  rcases h with ⟨_, _, _, _, ⟨hlt, h0, h1⟩ | ⟨hlt, h0, h1⟩⟩
  · left; exact ⟨by omega, h0, h1⟩
  · right; exact ⟨by omega, h0, h1⟩

private lemma goodCandidate_ne {i q0 q1 : ℕ} (h : goodCandidate i q0 q1) : q0 ≠ q1 := by
  rcases goodCandidate_sep h with ⟨hsep, _, _⟩ | ⟨hsep, _, _⟩ <;> omega

private lemma nwM0_even {i q0 q1 : ℕ} (h : goodCandidate i q0 q1) :
    nwM0 q0 q1 % 2 = 0 := by
  unfold nwM0
  rcases goodCandidate_sep h with ⟨hsep, h0, _⟩ | ⟨hsep, h0, _⟩
  · rw [if_pos (by omega)]; omega
  · rw [if_neg (by omega)]; have := h.1; omega

private lemma nwM1_odd {i q0 q1 : ℕ} (h : goodCandidate i q0 q1) :
    nwM1 q0 q1 % 2 = 1 := by
  unfold nwM1
  rcases goodCandidate_sep h with ⟨hsep, _, h1⟩ | ⟨hsep, _, h1⟩
  · rw [if_pos (by omega)]; have := h.2.1; omega
  · rw [if_neg (by omega)]; have := h.2.1; omega

private lemma nwM0_lt_nwM1_iff {i q0 q1 : ℕ} (h : goodCandidate i q0 q1) :
    nwM0 q0 q1 < nwM1 q0 q1 ↔ q0 < q1 := by
  unfold nwM0 nwM1
  rcases goodCandidate_sep h with ⟨hsep, _, _⟩ | ⟨hsep, _, _⟩
  · rw [if_pos (by omega), if_pos (by omega)]; omega
  · rw [if_neg (by omega), if_neg (by omega)]; omega

private lemma q0_q1_eq_of_nwM {i q0₁ q1₁ q0₂ q1₂ : ℕ}
    (h1 : goodCandidate i q0₁ q1₁) (h2 : goodCandidate i q0₂ q1₂)
    (hm0 : nwM0 q0₁ q1₁ = nwM0 q0₂ q1₂) (hm1 : nwM1 q0₁ q1₁ = nwM1 q0₂ q1₂) :
    q0₁ = q0₂ ∧ q1₁ = q1₂ := by
  have hlt : q0₁ < q1₁ ↔ q0₂ < q1₂ := by
    rw [← nwM0_lt_nwM1_iff h1, ← nwM0_lt_nwM1_iff h2, hm0, hm1]
  unfold nwM0 at hm0
  unfold nwM1 at hm1
  rcases goodCandidate_sep h1 with ⟨hs1, _, _⟩ | ⟨hs1, _, _⟩ <;>
  rcases goodCandidate_sep h2 with ⟨hs2, _, _⟩ | ⟨hs2, _, _⟩
  · rw [if_pos (by omega), if_pos (by omega)] at hm0 hm1
    have := h1.1; have := h2.1; have := h1.2.1; have := h2.2.1; omega
  · exfalso; have := hlt.mp (by omega); omega
  · exfalso; have := hlt.mpr (by omega); omega
  · rw [if_neg (by omega), if_neg (by omega)] at hm0 hm1
    have := h1.1; have := h2.1; have := h1.2.1; have := h2.2.1; omega

private lemma nwK_strictMono (q0 q1 : ℕ) : StrictMono (nwK q0 q1) := by
  intro a b hab
  unfold nwK
  split_ifs <;> omega

private lemma nwK_bounds {i q0 q1 : ℕ} {r : ℕ} (hr : r < i + 1) :
    1 ≤ nwK q0 q1 r ∧ nwK q0 q1 r ≤ i + 3 := by
  unfold nwK
  split_ifs <;> omega

private lemma nwK_lt_q0_iff {i q0 q1 : ℕ} (h : goodCandidate i q0 q1) (r : ℕ) :
    nwK q0 q1 r < q0 ↔ r < nwM0 q0 q1 := by
  have := h.1; have := h.2.1
  rcases goodCandidate_sep h with ⟨hsep, _, _⟩ | ⟨hsep, _, _⟩
  · have hlt : q0 < q1 := by omega
    simp only [nwK, nwM0, nwM1, if_pos hlt]; split_ifs <;> omega
  · have hlt : ¬ q0 < q1 := by omega
    simp only [nwK, nwM0, nwM1, if_neg hlt]; split_ifs <;> omega

private lemma nwK_gt_q0_iff {i q0 q1 : ℕ} (h : goodCandidate i q0 q1) (r : ℕ) :
    q0 < nwK q0 q1 r ↔ nwM0 q0 q1 ≤ r := by
  have := h.1; have := h.2.1
  rcases goodCandidate_sep h with ⟨hsep, _, _⟩ | ⟨hsep, _, _⟩
  · have hlt : q0 < q1 := by omega
    simp only [nwK, nwM0, nwM1, if_pos hlt]; split_ifs <;> omega
  · have hlt : ¬ q0 < q1 := by omega
    simp only [nwK, nwM0, nwM1, if_neg hlt]; split_ifs <;> omega

private lemma nwK_lt_q1_iff {i q0 q1 : ℕ} (h : goodCandidate i q0 q1) (r : ℕ) :
    nwK q0 q1 r < q1 ↔ r < nwM1 q0 q1 := by
  have := h.1; have := h.2.1
  rcases goodCandidate_sep h with ⟨hsep, _, _⟩ | ⟨hsep, _, _⟩
  · have hlt : q0 < q1 := by omega
    simp only [nwK, nwM0, nwM1, if_pos hlt]; split_ifs <;> omega
  · have hlt : ¬ q0 < q1 := by omega
    simp only [nwK, nwM0, nwM1, if_neg hlt]; split_ifs <;> omega

private lemma nwK_gt_q1_iff {i q0 q1 : ℕ} (h : goodCandidate i q0 q1) (r : ℕ) :
    q1 < nwK q0 q1 r ↔ nwM1 q0 q1 ≤ r := by
  have := h.1; have := h.2.1
  rcases goodCandidate_sep h with ⟨hsep, _, _⟩ | ⟨hsep, _, _⟩
  · have hlt : q0 < q1 := by omega
    simp only [nwK, nwM0, nwM1, if_pos hlt]; split_ifs <;> omega
  · have hlt : ¬ q0 < q1 := by omega
    simp only [nwK, nwM0, nwM1, if_neg hlt]; split_ifs <;> omega

private lemma nwG_nwK_pred {i q0 q1 : ℕ} (h : goodCandidate i q0 q1) (r : ℕ) :
    nwG q0 q1 (nwK q0 q1 r - 1) = r := by
  have h0 : q0 ≤ nwK q0 q1 r - 1 ↔ nwM0 q0 q1 ≤ r := by
    have hgt := nwK_gt_q0_iff h r
    have hpos : 1 ≤ nwK q0 q1 r := by unfold nwK; omega
    omega
  have h1 : q1 ≤ nwK q0 q1 r - 1 ↔ nwM1 q0 q1 ≤ r := by
    have hgt := nwK_gt_q1_iff h r
    have hpos : 1 ≤ nwK q0 q1 r := by unfold nwK; omega
    omega
  unfold nwG
  rw [if_congr h0 rfl rfl, if_congr h1 rfl rfl]
  unfold nwK
  split_ifs <;> omega

private lemma nwG_nwK {i q0 q1 : ℕ} (h : goodCandidate i q0 q1) (r : ℕ) :
    nwG q0 q1 (nwK q0 q1 r) = r + 1 := by
  have h0 : q0 ≤ nwK q0 q1 r ↔ nwM0 q0 q1 ≤ r := by
    have hlt := nwK_lt_q0_iff h r
    omega
  have h1 : q1 ≤ nwK q0 q1 r ↔ nwM1 q0 q1 ≤ r := by
    have hlt := nwK_lt_q1_iff h r
    omega
  unfold nwG
  rw [if_congr h0 rfl rfl, if_congr h1 rfl rfl]
  unfold nwK
  split_ifs <;> omega

private lemma nwG_mono {q0 q1 : ℕ} (hne : q0 ≠ q1) : Monotone (nwG q0 q1) := by
  intro a b hab
  unfold nwG
  by_cases ha0 : q0 ≤ a <;> by_cases hb0 : q0 ≤ b <;>
  by_cases ha1 : q1 ≤ a <;> by_cases hb1 : q1 ≤ b <;>
    simp only [ha0, hb0, ha1, hb1, ↓reduceIte] <;> omega

private lemma nwG_le_succ_i {i q0 q1 : ℕ} (h : goodCandidate i q0 q1) {k : ℕ} (hk : k < i + 4) :
    nwG q0 q1 k ≤ i + 1 := by
  have hle : k ≤ i + 3 := by omega
  have hm := nwG_mono (goodCandidate_ne h) hle
  have htop : nwG q0 q1 (i + 3) = i + 1 := by
    unfold nwG
    have h0 : q0 ≤ i + 3 := h.2.2.1
    have h1 : q1 ≤ i + 3 := h.2.2.2.1
    rw [if_pos h0, if_pos h1]; omega
  omega

private lemma niceWord_getElem_eq (i q0 q1 k : ℕ) (hk : k < i + 4) :
    (niceWord i q0 q1)[k]'(by simpa using hk) =
      if nwG q0 q1 k % 2 = 0 then
        if k < q0 then f0 else f2
      else
        if k < q1 then f1 else f3 := by
  rw [niceWord_getElem i q0 q1 k hk]; rfl

private lemma niceWord_eq_f0_iff {i q0 q1 k : ℕ} (hk : k < i + 4) :
    (niceWord i q0 q1)[k]'(by simpa using hk) = f0 ↔ nwG q0 q1 k % 2 = 0 ∧ k < q0 := by
  rw [niceWord_getElem_eq i q0 q1 k hk]
  by_cases hg : nwG q0 q1 k % 2 = 0 <;> by_cases h0 : k < q0 <;> by_cases h1' : k < q1 <;>
    simp only [hg, h0, h1', ↓reduceIte, true_and, false_and, and_true, and_false, iff_true, iff_false] <;>
    decide

private lemma niceWord_eq_f2_iff {i q0 q1 k : ℕ} (hk : k < i + 4) :
    (niceWord i q0 q1)[k]'(by simpa using hk) = f2 ↔ nwG q0 q1 k % 2 = 0 ∧ q0 ≤ k := by
  rw [niceWord_getElem_eq i q0 q1 k hk]
  by_cases hg : nwG q0 q1 k % 2 = 0 <;> by_cases h0 : k < q0 <;> by_cases h1' : k < q1
  · simp only [hg, h0, ↓reduceIte, true_and]; exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · simp only [hg, h0, ↓reduceIte, true_and]; exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · simp only [hg, h0, ↓reduceIte, true_and]; exact ⟨fun _ => by omega, fun _ => trivial⟩
  · simp only [hg, h0, ↓reduceIte, true_and]; exact ⟨fun _ => by omega, fun _ => trivial⟩
  · simp only [hg, h1', ↓reduceIte, false_and, iff_false]; decide
  · simp only [hg, h1', ↓reduceIte, false_and, iff_false]; decide
  · simp only [hg, h1', ↓reduceIte, false_and, iff_false]; decide
  · simp only [hg, h1', ↓reduceIte, false_and, iff_false]; decide

private lemma niceWord_eq_f1_iff {i q0 q1 k : ℕ} (hk : k < i + 4) :
    (niceWord i q0 q1)[k]'(by simpa using hk) = f1 ↔ nwG q0 q1 k % 2 = 1 ∧ k < q1 := by
  rw [niceWord_getElem_eq i q0 q1 k hk]
  by_cases hg : nwG q0 q1 k % 2 = 0 <;> by_cases h0 : k < q0 <;> by_cases h1' : k < q1
  · simp only [hg, h0, ↓reduceIte]; exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · simp only [hg, h0, ↓reduceIte]; exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · simp only [hg, h0, ↓reduceIte]; exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · simp only [hg, h0, ↓reduceIte]; exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · simp only [hg, h1', ↓reduceIte, and_true]; exact ⟨fun _ => by omega, fun _ => trivial⟩
  · simp only [hg, h1', ↓reduceIte, and_false, iff_false]; decide
  · simp only [hg, h1', ↓reduceIte, and_true]; exact ⟨fun _ => by omega, fun _ => trivial⟩
  · simp only [hg, h1', ↓reduceIte, and_false, iff_false]; decide

private lemma niceWord_eq_f3_iff {i q0 q1 k : ℕ} (hk : k < i + 4) :
    (niceWord i q0 q1)[k]'(by simpa using hk) = f3 ↔ nwG q0 q1 k % 2 = 1 ∧ q1 ≤ k := by
  rw [niceWord_getElem_eq i q0 q1 k hk]
  by_cases hg : nwG q0 q1 k % 2 = 0 <;> by_cases h0 : k < q0 <;> by_cases h1' : k < q1
  · simp only [hg, h0, ↓reduceIte]; exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · simp only [hg, h0, ↓reduceIte]; exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · simp only [hg, h0, ↓reduceIte]; exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · simp only [hg, h0, ↓reduceIte]; exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · simp only [hg, h1', ↓reduceIte]; exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · simp only [hg, h1', ↓reduceIte]; exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => trivial⟩
  · simp only [hg, h1', ↓reduceIte]; exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · simp only [hg, h1', ↓reduceIte]; exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => trivial⟩

private lemma niceWord_q0_pred {i q0 q1 : ℕ} (h : goodCandidate i q0 q1) :
    (niceWord i q0 q1)[q0 - 1]'(by simp; have := h.2.2.1; omega) = f0 := by
  rw [niceWord_eq_f0_iff (by have := h.2.2.1; omega)]
  refine ⟨?_, by have := h.1; omega⟩
  unfold nwG
  rcases goodCandidate_sep h with ⟨hsep, h0, _⟩ | ⟨hsep, h0, _⟩
  · rw [if_neg (by have := h.1; omega), if_neg (by omega)]; have := h.1; omega
  · rw [if_neg (by have := h.1; omega), if_pos (by omega)]; have := h.1; omega

private lemma niceWord_q0 {i q0 q1 : ℕ} (h : goodCandidate i q0 q1) :
    (niceWord i q0 q1)[q0]'(by simp; have := h.2.2.1; omega) = f2 := by
  rw [niceWord_eq_f2_iff (by have := h.2.2.1; omega)]
  refine ⟨?_, le_rfl⟩
  unfold nwG
  rcases goodCandidate_sep h with ⟨hsep, h0, _⟩ | ⟨hsep, h0, _⟩
  · rw [if_pos le_rfl, if_neg (by omega)]; have := h.1; omega
  · rw [if_pos le_rfl, if_pos (by omega)]; have := h.1; omega

private lemma niceWord_q1_pred {i q0 q1 : ℕ} (h : goodCandidate i q0 q1) :
    (niceWord i q0 q1)[q1 - 1]'(by simp; have := h.2.2.2.1; omega) = f1 := by
  rw [niceWord_eq_f1_iff (by have := h.2.2.2.1; omega)]
  refine ⟨?_, by have := h.2.1; omega⟩
  unfold nwG
  rcases goodCandidate_sep h with ⟨hsep, _, h1⟩ | ⟨hsep, _, h1⟩
  · rw [if_pos (by omega), if_neg (by have := h.2.1; omega)]; have := h.2.1; omega
  · rw [if_neg (by omega), if_neg (by have := h.2.1; omega)]; have := h.2.1; omega

private lemma niceWord_q1 {i q0 q1 : ℕ} (h : goodCandidate i q0 q1) :
    (niceWord i q0 q1)[q1]'(by simp; have := h.2.2.2.1; omega) = f3 := by
  rw [niceWord_eq_f3_iff (by have := h.2.2.2.1; omega)]
  refine ⟨?_, le_rfl⟩
  unfold nwG
  rcases goodCandidate_sep h with ⟨hsep, _, h1⟩ | ⟨hsep, _, h1⟩
  · rw [if_pos (by omega), if_pos le_rfl]; have := h.2.1; omega
  · rw [if_neg (by omega), if_pos le_rfl]; have := h.2.1; omega

private lemma niceWord_nwK_same_letter {i q0 q1 : ℕ} (h : goodCandidate i q0 q1)
    {r : ℕ} (hr : r < i) :
    (niceWord i q0 q1)[nwK q0 q1 r - 1]'(by
      simp; have := (@nwK_bounds i q0 q1 r (by omega)).2; omega) =
    (niceWord i q0 q1)[nwK q0 q1 (r + 1)]'(by
      simp; have := (@nwK_bounds i q0 q1 (r + 1) (by omega)).2; omega) := by
  have hb1 := @nwK_bounds i q0 q1 r (by omega)
  have hb2 := @nwK_bounds i q0 q1 (r + 1) (by omega)
  rw [niceWord_getElem_eq i q0 q1 (nwK q0 q1 r - 1) (by omega),
      niceWord_getElem_eq i q0 q1 (nwK q0 q1 (r + 1)) (by omega)]
  rw [nwG_nwK_pred h r, nwG_nwK h (r + 1)]
  have hmod : (r + 1 + 1) % 2 = r % 2 := by omega
  rw [hmod]
  by_cases hr2 : r % 2 = 0
  · rw [if_pos hr2, if_pos hr2]
    have hlt1 : nwK q0 q1 r - 1 < q0 ↔ r < nwM0 q0 q1 := by
      have := nwK_gt_q0_iff h r; omega
    have hlt2 : nwK q0 q1 (r + 1) < q0 ↔ r + 1 < nwM0 q0 q1 := nwK_lt_q0_iff h (r + 1)
    have hm0 := nwM0_even h
    have heqv : (r < nwM0 q0 q1) ↔ (r + 1 < nwM0 q0 q1) := by omega
    rw [if_congr (hlt1.trans (heqv.trans hlt2.symm)) rfl rfl]
  · rw [if_neg hr2, if_neg hr2]
    have hlt1 : nwK q0 q1 r - 1 < q1 ↔ r < nwM1 q0 q1 := by
      have := nwK_gt_q1_iff h r; omega
    have hlt2 : nwK q0 q1 (r + 1) < q1 ↔ r + 1 < nwM1 q0 q1 := nwK_lt_q1_iff h (r + 1)
    have hm1 := nwM1_odd h
    have heqv : (r < nwM1 q0 q1) ↔ (r + 1 < nwM1 q0 q1) := by omega
    rw [if_congr (hlt1.trans (heqv.trans hlt2.symm)) rfl rfl]

private lemma exists_nwK_of_ne {i q0 q1 : ℕ} (h : goodCandidate i q0 q1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ i + 3) (h0 : k ≠ q0) (h1 : k ≠ q1) :
    ∃ r : ℕ, r < i + 1 ∧ nwK q0 q1 r = k := by
  have hq0_pos := h.1; have hq1_pos := h.2.1
  have hq0_le := h.2.2.1; have hq1_le := h.2.2.2.1
  refine ⟨nwG q0 q1 (k - 1), ?_, ?_⟩
  · unfold nwG
    rcases goodCandidate_sep h with ⟨hsep, _, _⟩ | ⟨hsep, _, _⟩ <;>
      by_cases ha : q0 ≤ k - 1 <;> by_cases hb : q1 ≤ k - 1 <;>
      simp only [ha, hb, ↓reduceIte] <;> omega
  · rcases goodCandidate_sep h with ⟨hsep, _, _⟩ | ⟨hsep, _, _⟩
    · have hlt : q0 < q1 := by omega
      simp only [nwK, nwG, nwM0, nwM1, if_pos hlt]
      by_cases ha : q0 ≤ k - 1 <;> by_cases hb : q1 ≤ k - 1 <;>
        simp only [ha, hb, ↓reduceIte] <;> split_ifs <;> omega
    · have hlt : ¬ q0 < q1 := by omega
      simp only [nwK, nwG, nwM0, nwM1, if_neg hlt]
      by_cases ha : q0 ≤ k - 1 <;> by_cases hb : q1 ≤ k - 1 <;>
        simp only [ha, hb, ↓reduceIte] <;> split_ifs <;> omega

/-! ## Part 3: Cut-vector recovery for `niceWord i q0 q1` -/

private lemma mem_wordUnion_iff {s : List (Fin 4)} {N : ℕ}
    {t : Fin (s.length + 1) → Fin N} {l : Fin 4} {x : Fin N} :
    x ∈ wordUnion s t l ↔
      ∃ j : Fin s.length, s[j.val] = l ∧ t (Fin.castSucc j) ≤ x ∧ x ≤ t (Fin.succ j) := by
  simp [wordUnion]

private lemma inter_f0_f2_eq {i q0 q1 p q N : ℕ} (h : goodCandidate i q0 q1)
    (t : Fin ((niceWord i q0 q1).length + 1) → Fin N)
    (hv : tableRedCutValid p q N (niceWord i q0 q1) t) :
    wordUnion (niceWord i q0 q1) t f0 ∩ wordUnion (niceWord i q0 q1) t f2 =
      {t ⟨q0, by simp; have := h.2.2.1; omega⟩} := by
  have hmono := hv.1
  have hq0_le : q0 ≤ i + 3 := h.2.2.1
  have hq0_pos : 1 ≤ q0 := h.1
  ext x
  simp only [Finset.mem_inter, Finset.mem_singleton, mem_wordUnion_iff]
  constructor
  · rintro ⟨⟨j0, hj0, _, hx0⟩, ⟨j2, hj2, hx2, _⟩⟩
    have hj0_lt : j0.val < q0 := ((niceWord_eq_f0_iff (by simpa using j0.isLt)).mp hj0).2
    have hj2_ge : q0 ≤ j2.val := ((niceWord_eq_f2_iff (by simpa using j2.isLt)).mp hj2).2
    have hle1 : x ≤ t ⟨q0, by simp; omega⟩ :=
      le_trans hx0 (hmono (show Fin.succ j0 ≤ ⟨q0, by simp; omega⟩ by simp [Fin.le_def]; omega))
    have hle2 : t ⟨q0, by simp; omega⟩ ≤ x :=
      le_trans (hmono (show ⟨q0, by simp; omega⟩ ≤ Fin.castSucc j2 by simp [Fin.le_def]; omega)) hx2
    exact le_antisymm hle1 hle2
  · rintro rfl
    refine ⟨?_, ?_⟩
    · refine ⟨⟨q0 - 1, by simp; omega⟩, niceWord_q0_pred h, ?_, ?_⟩
      · exact hmono (by simp [Fin.le_def])
      · exact le_of_eq (congrArg t (Fin.ext (by simp; omega)))
    · refine ⟨⟨q0, by simp; omega⟩, niceWord_q0 h, le_rfl, ?_⟩
      exact hmono (by simp [Fin.le_def])

private lemma inter_f1_f3_eq {i q0 q1 p q N : ℕ} (h : goodCandidate i q0 q1)
    (t : Fin ((niceWord i q0 q1).length + 1) → Fin N)
    (hv : tableRedCutValid p q N (niceWord i q0 q1) t) :
    wordUnion (niceWord i q0 q1) t f1 ∩ wordUnion (niceWord i q0 q1) t f3 =
      {t ⟨q1, by simp; have := h.2.2.2.1; omega⟩} := by
  have hmono := hv.1
  have hq1_le : q1 ≤ i + 3 := h.2.2.2.1
  have hq1_pos : 1 ≤ q1 := h.2.1
  ext x
  simp only [Finset.mem_inter, Finset.mem_singleton, mem_wordUnion_iff]
  constructor
  · rintro ⟨⟨j1, hj1, _, hx1⟩, ⟨j3, hj3, hx3, _⟩⟩
    have hj1_lt : j1.val < q1 := ((niceWord_eq_f1_iff (by simpa using j1.isLt)).mp hj1).2
    have hj3_ge : q1 ≤ j3.val := ((niceWord_eq_f3_iff (by simpa using j3.isLt)).mp hj3).2
    have hle1 : x ≤ t ⟨q1, by simp; omega⟩ :=
      le_trans hx1 (hmono (show Fin.succ j1 ≤ ⟨q1, by simp; omega⟩ by simp [Fin.le_def]; omega))
    have hle2 : t ⟨q1, by simp; omega⟩ ≤ x :=
      le_trans (hmono (show ⟨q1, by simp; omega⟩ ≤ Fin.castSucc j3 by simp [Fin.le_def]; omega)) hx3
    exact le_antisymm hle1 hle2
  · rintro rfl
    refine ⟨?_, ?_⟩
    · refine ⟨⟨q1 - 1, by simp; omega⟩, niceWord_q1_pred h, ?_, ?_⟩
      · exact hmono (by simp [Fin.le_def])
      · exact le_of_eq (congrArg t (Fin.ext (by simp; omega)))
    · refine ⟨⟨q1, by simp; omega⟩, niceWord_q1 h, le_rfl, ?_⟩
      exact hmono (by simp [Fin.le_def])

private lemma t_nwK_strictMono {i q0 q1 p q N : ℕ} (h : goodCandidate i q0 q1)
    (t : Fin ((niceWord i q0 q1).length + 1) → Fin N)
    (hv : tableRedCutValid p q N (niceWord i q0 q1) t) :
    StrictMono (fun r : Fin (i + 1) =>
      t ⟨nwK q0 q1 r.val, by simp; have := (@nwK_bounds i q0 q1 r.val r.isLt).2; omega⟩) := by
  have hstep : ∀ (r : ℕ) (hr : r < i),
      t ⟨nwK q0 q1 r, by simp; have := (@nwK_bounds i q0 q1 r (by omega)).2; omega⟩ <
      t ⟨nwK q0 q1 (r + 1), by simp; have := (@nwK_bounds i q0 q1 (r + 1) (by omega)).2; omega⟩ := by
    intro r hr
    have hb1 := @nwK_bounds i q0 q1 r (by omega)
    have hb2 := @nwK_bounds i q0 q1 (r + 1) (by omega)
    have hlt_k : nwK q0 q1 r < nwK q0 q1 (r + 1) := nwK_strictMono q0 q1 (Nat.lt_succ_self r)
    have hle : t ⟨nwK q0 q1 r, by simp; omega⟩ ≤ t ⟨nwK q0 q1 (r + 1), by simp; omega⟩ :=
      hv.1 (by simp [Fin.le_def]; omega)
    apply lt_of_le_of_ne hle
    intro heq
    let j1 : Fin (niceWord i q0 q1).length := ⟨nwK q0 q1 r - 1, by simp; omega⟩
    let j2 : Fin (niceWord i q0 q1).length := ⟨nwK q0 q1 (r + 1), by simp; omega⟩
    have hjne : j1 ≠ j2 := by intro h'; simp [j1, j2] at h'; omega
    have hsame : (niceWord i q0 q1).get j1 = (niceWord i q0 q1).get j2 :=
      niceWord_nwK_same_letter h hr
    have hdisj := hv.2.2.2.1 j1 j2 hjne hsame
    have hm1 : t ⟨nwK q0 q1 r, by simp; omega⟩ ∈ cutInterval t j1 := by
      simp only [cutInterval, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hv.1 (by simp [j1, Fin.le_def]), ?_⟩
      exact le_of_eq (congrArg t (Fin.ext (by simp [j1]; omega)))
    have hm2 : t ⟨nwK q0 q1 r, by simp; omega⟩ ∈ cutInterval t j2 := by
      rw [heq]
      simp only [cutInterval, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨le_rfl, hv.1 (by simp [j2, Fin.le_def])⟩
    exact Finset.disjoint_left.mp hdisj hm1 hm2
  intro a b hab
  have hrec : ∀ d : ℕ, ∀ (ha : a.val + d + 1 < i + 1),
      t ⟨nwK q0 q1 a.val, by simp; have := (@nwK_bounds i q0 q1 a.val a.isLt).2; omega⟩ <
      t ⟨nwK q0 q1 (a.val + d + 1), by simp; have := (@nwK_bounds i q0 q1 (a.val + d + 1) ha).2; omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro ha
      simpa using hstep a.val (by omega)
    | succ d' ih =>
      intro ha
      exact lt_trans (ih (by omega)) (by simpa [Nat.add_assoc] using hstep (a.val + d' + 1) (by omega))
  have hb_eq : b.val = a.val + (b.val - a.val - 1) + 1 := by omega
  have hres := hrec (b.val - a.val - 1) (by omega)
  convert hres using 2
  exact Fin.ext (congrArg (nwK q0 q1) hb_eq)

private lemma mem_U_iff {i q0 q1 N : ℕ}
    (t : Fin ((niceWord i q0 q1).length + 1) → Fin N) (x : Fin N) :
    x ∈ wordUnion (niceWord i q0 q1) t f0 ∪ wordUnion (niceWord i q0 q1) t f2 ↔
      ∃ j : Fin (niceWord i q0 q1).length,
        nwG q0 q1 j.val % 2 = 0 ∧ t (Fin.castSucc j) ≤ x ∧ x ≤ t (Fin.succ j) := by
  simp only [Finset.mem_union, mem_wordUnion_iff]
  constructor
  · rintro (⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩)
    · exact ⟨j, ((niceWord_eq_f0_iff (by simpa using j.isLt)).mp hj).1, h1, h2⟩
    · exact ⟨j, ((niceWord_eq_f2_iff (by simpa using j.isLt)).mp hj).1, h1, h2⟩
  · rintro ⟨j, hg, h1, h2⟩
    by_cases h0 : j.val < q0
    · left
      exact ⟨j, (niceWord_eq_f0_iff (by simpa using j.isLt)).mpr ⟨hg, h0⟩, h1, h2⟩
    · right
      exact ⟨j, (niceWord_eq_f2_iff (by simpa using j.isLt)).mpr ⟨hg, by omega⟩, h1, h2⟩

private lemma mem_V_iff {i q0 q1 N : ℕ}
    (t : Fin ((niceWord i q0 q1).length + 1) → Fin N) (x : Fin N) :
    x ∈ wordUnion (niceWord i q0 q1) t f1 ∪ wordUnion (niceWord i q0 q1) t f3 ↔
      ∃ j : Fin (niceWord i q0 q1).length,
        nwG q0 q1 j.val % 2 = 1 ∧ t (Fin.castSucc j) ≤ x ∧ x ≤ t (Fin.succ j) := by
  simp only [Finset.mem_union, mem_wordUnion_iff]
  constructor
  · rintro (⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩)
    · exact ⟨j, ((niceWord_eq_f1_iff (by simpa using j.isLt)).mp hj).1, h1, h2⟩
    · exact ⟨j, ((niceWord_eq_f3_iff (by simpa using j.isLt)).mp hj).1, h1, h2⟩
  · rintro ⟨j, hg, h1, h2⟩
    by_cases h1' : j.val < q1
    · left
      exact ⟨j, (niceWord_eq_f1_iff (by simpa using j.isLt)).mpr ⟨hg, h1'⟩, h1, h2⟩
    · right
      exact ⟨j, (niceWord_eq_f3_iff (by simpa using j.isLt)).mpr ⟨hg, by omega⟩, h1, h2⟩

private lemma inter_U_V_eq_image {i q0 q1 p q N : ℕ} (h : goodCandidate i q0 q1)
    (t : Fin ((niceWord i q0 q1).length + 1) → Fin N)
    (hv : tableRedCutValid p q N (niceWord i q0 q1) t) :
    (wordUnion (niceWord i q0 q1) t f0 ∪ wordUnion (niceWord i q0 q1) t f2) ∩
    (wordUnion (niceWord i q0 q1) t f1 ∪ wordUnion (niceWord i q0 q1) t f3) =
      Finset.univ.image (fun r : Fin (i + 1) =>
        t ⟨nwK q0 q1 r.val, by simp; have := (@nwK_bounds i q0 q1 r.val r.isLt).2; omega⟩) := by
  have hne_q := goodCandidate_ne h
  ext x
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, mem_U_iff, mem_V_iff]
  constructor
  · rintro ⟨⟨jU, hgU, hxU1, hxU2⟩, ⟨jV, hgV, hxV1, hxV2⟩⟩
    have hne : jU.val ≠ jV.val := by intro heq; rw [heq] at hgU; omega
    by_cases hlt : jU.val < jV.val
    · have hleUV : t (Fin.succ jU) ≤ t (Fin.castSucc jV) :=
        hv.1 (by simp [Fin.le_def]; omega)
      have hx_eq1 : t (Fin.succ jU) = x := le_antisymm (le_trans hleUV hxV1) hxU2
      have hx_eq2 : t (Fin.castSucc jV) = x := le_antisymm hxV1 (le_trans hxU2 hleUV)
      have hglt : nwG q0 q1 jU.val < nwG q0 q1 jV.val := by
        have hgm := nwG_mono hne_q (le_of_lt hlt)
        omega
      have hgv_le := nwG_le_succ_i h (by simpa using jV.isLt)
      let rv := nwG q0 q1 jU.val
      have hrv_lt : rv < i + 1 := by omega
      refine ⟨⟨rv, hrv_lt⟩, ?_⟩
      have hkr1 : jU.val + 1 ≤ nwK q0 q1 rv := by
        by_contra hcon
        have hle : nwK q0 q1 rv ≤ jU.val := by omega
        have hgm := nwG_mono hne_q hle
        rw [nwG_nwK h rv] at hgm
        omega
      have hkr2 : nwK q0 q1 rv ≤ jV.val := by
        by_contra hcon
        have hle : jV.val ≤ nwK q0 q1 rv - 1 := by
          have := (@nwK_bounds i q0 q1 rv hrv_lt).1; omega
        have hgm := nwG_mono hne_q hle
        rw [nwG_nwK_pred h rv] at hgm
        omega
      have h1 : x ≤ t ⟨nwK q0 q1 rv, by simp; have := (@nwK_bounds i q0 q1 rv hrv_lt).2; omega⟩ := by
        rw [← hx_eq1]; exact hv.1 (by simp [Fin.le_def]; omega)
      have h2 : t ⟨nwK q0 q1 rv, by simp; have := (@nwK_bounds i q0 q1 rv hrv_lt).2; omega⟩ ≤ x := by
        rw [← hx_eq2]; exact hv.1 (by simp [Fin.le_def]; omega)
      exact le_antisymm h2 h1
    · have hlt' : jV.val < jU.val := by omega
      have hleVU : t (Fin.succ jV) ≤ t (Fin.castSucc jU) :=
        hv.1 (by simp [Fin.le_def]; omega)
      have hx_eq1 : t (Fin.succ jV) = x := le_antisymm (le_trans hleVU hxU1) hxV2
      have hx_eq2 : t (Fin.castSucc jU) = x := le_antisymm hxU1 (le_trans hxV2 hleVU)
      have hglt : nwG q0 q1 jV.val < nwG q0 q1 jU.val := by
        have hgm := nwG_mono hne_q (le_of_lt hlt')
        omega
      have hgu_le := nwG_le_succ_i h (by simpa using jU.isLt)
      let rv := nwG q0 q1 jV.val
      have hrv_lt : rv < i + 1 := by omega
      refine ⟨⟨rv, hrv_lt⟩, ?_⟩
      have hkr1 : jV.val + 1 ≤ nwK q0 q1 rv := by
        by_contra hcon
        have hle : nwK q0 q1 rv ≤ jV.val := by omega
        have hgm := nwG_mono hne_q hle
        rw [nwG_nwK h rv] at hgm
        omega
      have hkr2 : nwK q0 q1 rv ≤ jU.val := by
        by_contra hcon
        have hle : jU.val ≤ nwK q0 q1 rv - 1 := by
          have := (@nwK_bounds i q0 q1 rv hrv_lt).1; omega
        have hgm := nwG_mono hne_q hle
        rw [nwG_nwK_pred h rv] at hgm
        omega
      have h1 : x ≤ t ⟨nwK q0 q1 rv, by simp; have := (@nwK_bounds i q0 q1 rv hrv_lt).2; omega⟩ := by
        rw [← hx_eq1]; exact hv.1 (by simp [Fin.le_def]; omega)
      have h2 : t ⟨nwK q0 q1 rv, by simp; have := (@nwK_bounds i q0 q1 rv hrv_lt).2; omega⟩ ≤ x := by
        rw [← hx_eq2]; exact hv.1 (by simp [Fin.le_def]; omega)
      exact le_antisymm h2 h1
  · rintro ⟨r, rfl⟩
    have hb := @nwK_bounds i q0 q1 r.val r.isLt
    let j1 : Fin (niceWord i q0 q1).length := ⟨nwK q0 q1 r.val - 1, by simp; omega⟩
    let j2 : Fin (niceWord i q0 q1).length := ⟨nwK q0 q1 r.val, by simp; omega⟩
    have h1a : t (Fin.castSucc j1) ≤ t ⟨nwK q0 q1 r.val, by simp; omega⟩ :=
      hv.1 (by simp [j1, Fin.le_def])
    have h1b : t ⟨nwK q0 q1 r.val, by simp; omega⟩ ≤ t (Fin.succ j1) :=
      le_of_eq (congrArg t (Fin.ext (by simp [j1]; omega)))
    have h2a : t (Fin.castSucc j2) ≤ t ⟨nwK q0 q1 r.val, by simp; omega⟩ := le_rfl
    have h2b : t ⟨nwK q0 q1 r.val, by simp; omega⟩ ≤ t (Fin.succ j2) :=
      hv.1 (by simp [j2, Fin.le_def])
    have hg1 : nwG q0 q1 j1.val = r.val := nwG_nwK_pred h r.val
    have hg2 : nwG q0 q1 j2.val = r.val + 1 := nwG_nwK h r.val
    by_cases hr2 : r.val % 2 = 0
    · exact ⟨⟨j1, by omega, h1a, h1b⟩, ⟨j2, by omega, h2a, h2b⟩⟩
    · exact ⟨⟨j2, by omega, h2a, h2b⟩, ⟨j1, by omega, h1a, h1b⟩⟩

private lemma filter_card_of_strictMono_bound {n N : ℕ} (f : Fin n → Fin N)
    (hf : StrictMono f) (v : Fin N) (m : ℕ) (hm : m ≤ n)
    (hlo : ∀ r : Fin n, r.val + 1 < m → f r < v)
    (hhi : ∀ r : Fin n, m ≤ r.val → ¬ f r < v) :
    ((Finset.univ.image f).filter (fun x => x < v)).card = m ∨
    (0 < m ∧ ((Finset.univ.image f).filter (fun x => x < v)).card = m - 1) := by
  have himg : ((Finset.univ.image f).filter (fun x => x < v)).card =
      (Finset.univ.filter (fun r : Fin n => f r < v)).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hf.injective]
  rw [himg]
  by_cases hm0 : m = 0
  · left
    subst hm0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _
    exact hhi r (Nat.zero_le _)
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    by_cases hlast : f ⟨m - 1, by omega⟩ < v
    · left
      have hset : Finset.univ.filter (fun r : Fin n => f r < v) =
          Finset.univ.filter (fun r : Fin n => r.val < m) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hlt
          by_contra hge
          exact hhi r (by omega) hlt
        · intro hlt
          by_cases heq : r.val = m - 1
          · convert hlast using 2; exact Fin.ext heq
          · exact hlo r (by omega)
      rw [hset]
      have hcard : (Finset.univ.filter (fun r : Fin n => r.val < m)).card =
          (Finset.range m).card := by
        apply Finset.card_bij (fun r _ => r.val)
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact Finset.mem_range.mpr hr
        · intro a _ b _ hab; exact Fin.ext hab
        · intro k hk
          have hkm : k < m := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, rfl⟩
      rw [hcard, Finset.card_range]
    · right
      refine ⟨hmpos, ?_⟩
      have hset : Finset.univ.filter (fun r : Fin n => f r < v) =
          Finset.univ.filter (fun r : Fin n => r.val < m - 1) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hlt
          by_contra hge
          by_cases heq : r.val = m - 1
          · exact hlast (by convert hlt using 2; exact Fin.ext heq.symm)
          · exact hhi r (by omega) hlt
        · intro hlt
          exact hlo r (by omega)
      rw [hset]
      have hcard : (Finset.univ.filter (fun r : Fin n => r.val < m - 1)).card =
          (Finset.range (m - 1)).card := by
        apply Finset.card_bij (fun r _ => r.val)
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact Finset.mem_range.mpr hr
        · intro a _ b _ hab; exact Fin.ext hab
        · intro k hk
          have hkm : k < m - 1 := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, rfl⟩
      rw [hcard, Finset.card_range]

private lemma nwM0_eq_of_UV {i q0 q1 p q N : ℕ} (h : goodCandidate i q0 q1)
    (t : Fin ((niceWord i q0 q1).length + 1) → Fin N)
    (hv : tableRedCutValid p q N (niceWord i q0 q1) t) :
    let UV := (wordUnion (niceWord i q0 q1) t f0 ∪ wordUnion (niceWord i q0 q1) t f2) ∩
              (wordUnion (niceWord i q0 q1) t f1 ∪ wordUnion (niceWord i q0 q1) t f3)
    let c := (UV.filter (fun x => x < t ⟨q0, by simp; have := h.2.2.1; omega⟩)).card
    nwM0 q0 q1 = c + c % 2 := by
  intro UV c
  have hUV : UV = Finset.univ.image (fun r : Fin (i + 1) =>
      t ⟨nwK q0 q1 r.val, by simp; have := (@nwK_bounds i q0 q1 r.val r.isLt).2; omega⟩) :=
    inter_U_V_eq_image h t hv
  have hsm := t_nwK_strictMono h t hv
  have hm0_le : nwM0 q0 q1 ≤ i + 1 := by
    unfold nwM0; have := h.2.2.1; have := h.2.2.2.1
    rcases goodCandidate_sep h with ⟨hsep, _, _⟩ | ⟨hsep, _, _⟩ <;> split_ifs <;> omega
  have hdisj := filter_card_of_strictMono_bound _ hsm
    (t ⟨q0, by simp; have := h.2.2.1; omega⟩) (nwM0 q0 q1) hm0_le
    (fun r hr => by
      have hlt_r : r < ⟨nwM0 q0 q1 - 1, by omega⟩ := by simp [Fin.lt_def]; omega
      have h1 := hsm hlt_r
      have h2 : t ⟨nwK q0 q1 (nwM0 q0 q1 - 1), by simp; have := (@nwK_bounds i q0 q1 (nwM0 q0 q1 - 1) (by omega)).2; omega⟩ ≤
          t ⟨q0, by simp; have := h.2.2.1; omega⟩ := by
        apply hv.1
        have hlt_q0 := (nwK_lt_q0_iff h (nwM0 q0 q1 - 1)).mpr (by omega)
        simp [Fin.le_def]; omega
      exact lt_of_lt_of_le h1 h2)
    (fun r hr => by
      have hgt := (nwK_gt_q0_iff h r.val).mpr hr
      have hle : t ⟨q0, by simp; have := h.2.2.1; omega⟩ ≤
          t ⟨nwK q0 q1 r.val, by simp; have := (@nwK_bounds i q0 q1 r.val r.isLt).2; omega⟩ :=
        hv.1 (by simp [Fin.le_def]; omega)
      exact not_lt.mpr hle)
  have hc_eq : c = ((Finset.univ.image (fun r : Fin (i + 1) =>
      t ⟨nwK q0 q1 r.val, by simp; have := (@nwK_bounds i q0 q1 r.val r.isLt).2; omega⟩)).filter
      (fun x => x < t ⟨q0, by simp; have := h.2.2.1; omega⟩)).card := by
    simp only [c, hUV]
  rw [← hc_eq] at hdisj
  have hev := nwM0_even h
  rcases hdisj with h1 | ⟨hpos, h2⟩ <;> omega

private lemma nwM1_eq_of_UV {i q0 q1 p q N : ℕ} (h : goodCandidate i q0 q1)
    (t : Fin ((niceWord i q0 q1).length + 1) → Fin N)
    (hv : tableRedCutValid p q N (niceWord i q0 q1) t) :
    let UV := (wordUnion (niceWord i q0 q1) t f0 ∪ wordUnion (niceWord i q0 q1) t f2) ∩
              (wordUnion (niceWord i q0 q1) t f1 ∪ wordUnion (niceWord i q0 q1) t f3)
    let c := (UV.filter (fun x => x < t ⟨q1, by simp; have := h.2.2.2.1; omega⟩)).card
    nwM1 q0 q1 = c + (1 - c % 2) := by
  intro UV c
  have hUV : UV = Finset.univ.image (fun r : Fin (i + 1) =>
      t ⟨nwK q0 q1 r.val, by simp; have := (@nwK_bounds i q0 q1 r.val r.isLt).2; omega⟩) :=
    inter_U_V_eq_image h t hv
  have hsm := t_nwK_strictMono h t hv
  have hm1_le : nwM1 q0 q1 ≤ i + 1 := by
    unfold nwM1; have := h.2.2.1; have := h.2.2.2.1
    rcases goodCandidate_sep h with ⟨hsep, _, _⟩ | ⟨hsep, _, _⟩ <;> split_ifs <;> omega
  have hdisj := filter_card_of_strictMono_bound _ hsm
    (t ⟨q1, by simp; have := h.2.2.2.1; omega⟩) (nwM1 q0 q1) hm1_le
    (fun r hr => by
      have hlt_r : r < ⟨nwM1 q0 q1 - 1, by omega⟩ := by simp [Fin.lt_def]; omega
      have h1 := hsm hlt_r
      have h2 : t ⟨nwK q0 q1 (nwM1 q0 q1 - 1), by simp; have := (@nwK_bounds i q0 q1 (nwM1 q0 q1 - 1) (by omega)).2; omega⟩ ≤
          t ⟨q1, by simp; have := h.2.2.2.1; omega⟩ := by
        apply hv.1
        have hlt_q1 := (nwK_lt_q1_iff h (nwM1 q0 q1 - 1)).mpr (by omega)
        simp [Fin.le_def]; omega
      exact lt_of_lt_of_le h1 h2)
    (fun r hr => by
      have hgt := (nwK_gt_q1_iff h r.val).mpr hr
      have hle : t ⟨q1, by simp; have := h.2.2.2.1; omega⟩ ≤
          t ⟨nwK q0 q1 r.val, by simp; have := (@nwK_bounds i q0 q1 r.val r.isLt).2; omega⟩ :=
        hv.1 (by simp [Fin.le_def]; omega)
      exact not_lt.mpr hle)
  have hc_eq : c = ((Finset.univ.image (fun r : Fin (i + 1) =>
      t ⟨nwK q0 q1 r.val, by simp; have := (@nwK_bounds i q0 q1 r.val r.isLt).2; omega⟩)).filter
      (fun x => x < t ⟨q1, by simp; have := h.2.2.2.1; omega⟩)).card := by
    simp only [c, hUV]
  rw [← hc_eq] at hdisj
  have hodd := nwM1_odd h
  rcases hdisj with h1 | ⟨hpos, h2⟩ <;> omega

/-! ## Part 4: Main theorem -/

private lemma strictMono_eq_of_image_eq {m N : ℕ} {f g : Fin m → Fin N}
    (hf : StrictMono f) (hg : StrictMono g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hcard : ∀ (h : Fin m → Fin N), StrictMono h → ∀ r : Fin m,
      ((Finset.univ.image h).filter (fun x => x < h r)).card = r.val := by
    intro h hh r
    rw [Finset.filter_image, Finset.card_image_of_injective _ hh.injective]
    have hset : Finset.univ.filter (fun s : Fin m => h s < h r) =
        Finset.univ.filter (fun s : Fin m => s.val < r.val) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hh.lt_iff_lt, Fin.lt_def]
    rw [hset]
    have hbij : (Finset.univ.filter (fun s : Fin m => s.val < r.val)).card =
        (Finset.range r.val).card := by
      apply Finset.card_bij (fun s _ => s.val)
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact Finset.mem_range.mpr hs
      · intro a _ b _ hab; exact Fin.ext hab
      · intro k hk
        have hkr : k < r.val := Finset.mem_range.mp hk
        exact ⟨⟨k, lt_trans hkr r.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr⟩, rfl⟩
    rw [hbij, Finset.card_range]
  funext r
  have hmem : f r ∈ Finset.univ.image g := by
    rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ r)
  rcases Finset.mem_image.mp hmem with ⟨r', _, hr'⟩
  have heq_idx : r.val = r'.val := by
    have h1 := hcard f hf r
    have h2 := hcard g hg r'
    rw [← himg, hr'] at h2
    exact h1.symm.trans h2
  have hr_eq : r' = r := Fin.ext heq_idx.symm
  rw [← hr', hr_eq]

private lemma word_from_bundle (hb : WordBundle) (p q K : ℕ)
    (j : Fin (trFWords (p + q - K)).length) :
    ∃ q0 q1, goodCandidate (p + q - K) q0 q1 ∧
      tableRedWord p q K j = niceWord (p + q - K) q0 q1 := by
  have hmem : tableRedWord p q K j ∈ trFWords (p + q - K) := List.get_mem _ _
  unfold trFWords at hmem
  rcases List.mem_map.mp hmem with ⟨bits, hbits, hword⟩
  rcases hb.goodWord (p + q - K) bits hbits with ⟨q0, q1, hgc, hnw⟩
  exact ⟨q0, q1, hgc, hword.symm.trans hnw⟩

private lemma transport_valid {s₁ s₂ : List (Fin 4)} (hs : s₁ = s₂)
    {p q N : ℕ} (t : Fin (s₁.length + 1) → Fin N)
    (hv : tableRedCutValid p q N s₁ t) :
    let hlen : s₁.length = s₂.length := congrArg List.length hs
    let t' : Fin (s₂.length + 1) → Fin N := fun k => t ⟨k.val, by omega⟩
    (∀ l, wordUnion s₂ t' l = wordUnion s₁ t l) ∧
    tableRedCutValid p q N s₂ t' := by
  subst hs
  refine ⟨fun _ => rfl, hv⟩

private lemma niceWord_cut_eq {i q0₁ q1₁ q0₂ q1₂ p q N : ℕ}
    (hgc₁ : goodCandidate i q0₁ q1₁) (hgc₂ : goodCandidate i q0₂ q1₂)
    (t₁ : Fin ((niceWord i q0₁ q1₁).length + 1) → Fin N)
    (t₂ : Fin ((niceWord i q0₂ q1₂).length + 1) → Fin N)
    (hv₁ : tableRedCutValid p q N (niceWord i q0₁ q1₁) t₁)
    (hv₂ : tableRedCutValid p q N (niceWord i q0₂ q1₂) t₂)
    (hA0 : wordUnion (niceWord i q0₁ q1₁) t₁ f0 = wordUnion (niceWord i q0₂ q1₂) t₂ f0)
    (hA1 : wordUnion (niceWord i q0₁ q1₁) t₁ f1 = wordUnion (niceWord i q0₂ q1₂) t₂ f1)
    (hB0 : wordUnion (niceWord i q0₁ q1₁) t₁ f2 = wordUnion (niceWord i q0₂ q1₂) t₂ f2)
    (hB1 : wordUnion (niceWord i q0₁ q1₁) t₁ f3 = wordUnion (niceWord i q0₂ q1₂) t₂ f3) :
    q0₁ = q0₂ ∧ q1₁ = q1₂ ∧
    ∀ k : ℕ, (hk₁ : k < (niceWord i q0₁ q1₁).length + 1) →
      (hk₂ : k < (niceWord i q0₂ q1₂).length + 1) →
      t₁ ⟨k, hk₁⟩ = t₂ ⟨k, hk₂⟩ := by
  have htq0 : t₁ ⟨q0₁, by simp; have := hgc₁.2.2.1; omega⟩ =
      t₂ ⟨q0₂, by simp; have := hgc₂.2.2.1; omega⟩ := by
    have h1 := inter_f0_f2_eq hgc₁ t₁ hv₁
    have h2 := inter_f0_f2_eq hgc₂ t₂ hv₂
    rw [hA0, hB0] at h1
    exact Finset.singleton_injective (h1.symm.trans h2)
  have htq1 : t₁ ⟨q1₁, by simp; have := hgc₁.2.2.2.1; omega⟩ =
      t₂ ⟨q1₂, by simp; have := hgc₂.2.2.2.1; omega⟩ := by
    have h1 := inter_f1_f3_eq hgc₁ t₁ hv₁
    have h2 := inter_f1_f3_eq hgc₂ t₂ hv₂
    rw [hA1, hB1] at h1
    exact Finset.singleton_injective (h1.symm.trans h2)
  have hUV :
      (wordUnion (niceWord i q0₁ q1₁) t₁ f0 ∪ wordUnion (niceWord i q0₁ q1₁) t₁ f2) ∩
      (wordUnion (niceWord i q0₁ q1₁) t₁ f1 ∪ wordUnion (niceWord i q0₁ q1₁) t₁ f3) =
      (wordUnion (niceWord i q0₂ q1₂) t₂ f0 ∪ wordUnion (niceWord i q0₂ q1₂) t₂ f2) ∩
      (wordUnion (niceWord i q0₂ q1₂) t₂ f1 ∪ wordUnion (niceWord i q0₂ q1₂) t₂ f3) := by
    rw [hA0, hA1, hB0, hB1]
  have hm0 : nwM0 q0₁ q1₁ = nwM0 q0₂ q1₂ := by
    rw [nwM0_eq_of_UV hgc₁ t₁ hv₁, nwM0_eq_of_UV hgc₂ t₂ hv₂, hUV, htq0]
  have hm1 : nwM1 q0₁ q1₁ = nwM1 q0₂ q1₂ := by
    rw [nwM1_eq_of_UV hgc₁ t₁ hv₁, nwM1_eq_of_UV hgc₂ t₂ hv₂, hUV, htq1]
  rcases q0_q1_eq_of_nwM hgc₁ hgc₂ hm0 hm1 with ⟨hq0_eq, hq1_eq⟩
  subst hq0_eq
  subst hq1_eq
  refine ⟨rfl, rfl, ?_⟩
  have himg := (inter_U_V_eq_image hgc₁ t₁ hv₁).symm.trans
    (hUV.trans (inter_U_V_eq_image hgc₂ t₂ hv₂))
  have hf_eq := strictMono_eq_of_image_eq
    (t_nwK_strictMono hgc₁ t₁ hv₁) (t_nwK_strictMono hgc₂ t₂ hv₂) himg
  intro k hk₁ hk₂
  have hk_lt : k < i + 5 := by simpa [niceWord_length] using hk₁
  by_cases hk0 : k = 0
  · subst hk0
    exact Fin.ext (hv₁.2.1.trans hv₂.2.1.symm)
  · by_cases hkend : k = i + 4
    · subst hkend
      have hidx : (⟨i + 4, hk₁⟩ : Fin ((niceWord i q0₁ q1₁).length + 1)) =
          Fin.last (niceWord i q0₁ q1₁).length :=
        Fin.ext (niceWord_length i q0₁ q1₁).symm
      rw [hidx]
      exact Fin.ext (hv₁.2.2.1.trans hv₂.2.2.1.symm)
    · by_cases hkq0 : k = q0₁
      · subst hkq0; exact htq0
      · by_cases hkq1 : k = q1₁
        · subst hkq1; exact htq1
        · rcases exists_nwK_of_ne hgc₁ (by omega) (by omega) hkq0 hkq1 with ⟨r, hr, hkr⟩
          have := congrFun hf_eq ⟨r, hr⟩
          simpa [hkr] using this

theorem tableRedCutQuadruple_injective (hb : WordBundle) (p q K : ℕ)
    (_hK : K ≤ p + q) (_hpos : 0 < p + q + K) :
    Function.Injective (tableRedCutQuadruple p q K) := by
  rintro ⟨j₁, ⟨t₁, hv₁⟩⟩ ⟨j₂, ⟨t₂, hv₂⟩⟩ hquad
  simp only [tableRedCutQuadruple, Prod.mk.injEq] at hquad
  rcases hquad with ⟨_, _, hA0, hA1, hB0, hB1⟩
  rcases word_from_bundle hb p q K j₁ with ⟨q0₁, q1₁, hgc₁, hs₁⟩
  rcases word_from_bundle hb p q K j₂ with ⟨q0₂, q1₂, hgc₂, hs₂⟩
  have htr₁ := transport_valid hs₁ t₁ hv₁
  have htr₂ := transport_valid hs₂ t₂ hv₂
  have hA0' : wordUnion (niceWord (p + q - K) q0₁ q1₁) (fun k => t₁ ⟨k.val, by rw [congrArg List.length hs₁]; exact k.isLt⟩) f0 =
      wordUnion (niceWord (p + q - K) q0₂ q1₂) (fun k => t₂ ⟨k.val, by rw [congrArg List.length hs₂]; exact k.isLt⟩) f0 := by
    rw [htr₁.1, htr₂.1, hA0]
  have hA1' : wordUnion (niceWord (p + q - K) q0₁ q1₁) (fun k => t₁ ⟨k.val, by rw [congrArg List.length hs₁]; exact k.isLt⟩) f1 =
      wordUnion (niceWord (p + q - K) q0₂ q1₂) (fun k => t₂ ⟨k.val, by rw [congrArg List.length hs₂]; exact k.isLt⟩) f1 := by
    rw [htr₁.1, htr₂.1, hA1]
  have hB0' : wordUnion (niceWord (p + q - K) q0₁ q1₁) (fun k => t₁ ⟨k.val, by rw [congrArg List.length hs₁]; exact k.isLt⟩) f2 =
      wordUnion (niceWord (p + q - K) q0₂ q1₂) (fun k => t₂ ⟨k.val, by rw [congrArg List.length hs₂]; exact k.isLt⟩) f2 := by
    rw [htr₁.1, htr₂.1, hB0]
  have hB1' : wordUnion (niceWord (p + q - K) q0₁ q1₁) (fun k => t₁ ⟨k.val, by rw [congrArg List.length hs₁]; exact k.isLt⟩) f3 =
      wordUnion (niceWord (p + q - K) q0₂ q1₂) (fun k => t₂ ⟨k.val, by rw [congrArg List.length hs₂]; exact k.isLt⟩) f3 := by
    rw [htr₁.1, htr₂.1, hB1]
  rcases niceWord_cut_eq hgc₁ hgc₂ _ _ htr₁.2 htr₂.2 hA0' hA1' hB0' hB1' with ⟨hq0, hq1, hteq⟩
  have hs_eq : tableRedWord p q K j₁ = tableRedWord p q K j₂ := by
    rw [hs₁, hs₂, hq0, hq1]
  have hj_eq : j₁ = j₂ := (List.Nodup.get_inj_iff (trFWords_nodup (p + q - K))).mp hs_eq
  have hval_eq : ∀ k : ℕ, (hk₁ : k < (tableRedWord p q K j₁).length + 1) →
      (hk₂ : k < (tableRedWord p q K j₂).length + 1) →
      t₁ ⟨k, hk₁⟩ = t₂ ⟨k, hk₂⟩ := by
    intro k hk₁ hk₂
    have hk₁' : k < (niceWord (p + q - K) q0₁ q1₁).length + 1 := by
      rw [← congrArg List.length hs₁]; exact hk₁
    have hk₂' : k < (niceWord (p + q - K) q0₂ q1₂).length + 1 := by
      rw [← congrArg List.length hs₂]; exact hk₂
    exact hteq k hk₁' hk₂'
  clear htr₁ htr₂ hA0' hA1' hB0' hB1' hteq hs_eq hs₁ hs₂ hgc₁ hgc₂ hq0 hq1 hA0 hA1 hB0 hB1
  subst hj_eq
  congr 1
  apply Subtype.ext
  funext k
  exact hval_eq k.val k.isLt k.isLt

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Injective
