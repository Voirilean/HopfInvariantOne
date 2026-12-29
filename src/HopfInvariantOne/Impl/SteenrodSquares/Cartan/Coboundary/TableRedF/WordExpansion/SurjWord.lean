import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReductionSurj

/-!
# Block expansion of the candidate table-reduction word and cut values (`M4C1A2B2CC`)

Proves `SurjWord p q K Q` from `SurjStructure p q K Q` and `SurjBlock p q K Q`.
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjWordPart

open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReductionSurj

/-! ## Section 1: Monotonicity of `bnd` and block lengths -/

private lemma bnd_mono_proof (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    Monotone (bnd p q K Q) := by
  intro i j hij
  unfold bnd
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact le_rfl
  · exact Fin.zero_le _
  · exact Fin.zero_le _
  · omega
  · exact (interEmb p q K Q).monotone (by simp only [Fin.le_def]; omega)
  · simp only [Fin.le_def]; have := (interEmb p q K Q ⟨i.val - 1, by omega⟩).isLt; omega
  · omega
  · omega
  · exact le_rfl

private lemma blockLetters_len_proof (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hB : SurjBlock p q K Q) (t : Fin (DD p q K + 2)) :
    (blockLetters p q K Q t).length =
      1 + (if t = splitBlock0 p q K Q then 1 else 0) +
        (if t = splitBlock1 p q K Q then 1 else 0) := by
  have hs0 := hB.s0_par
  have hs1 := hB.s1_par
  unfold blockLetters
  by_cases hpar : t.val % 2 = 0
  · have hne1 : t ≠ splitBlock1 p q K Q := fun h => by rw [h] at hpar; omega
    simp only [hpar, ↓reduceIte, hne1, add_zero]
    by_cases hlt : t.val < (splitBlock0 p q K Q).val
    · have hne0 : t ≠ splitBlock0 p q K Q := fun h => by rw [h] at hlt; omega
      simp [hlt, hne0]
    · by_cases heq : t.val = (splitBlock0 p q K Q).val
      · have heq' : t = splitBlock0 p q K Q := Fin.ext heq
        simp [hlt, heq, heq']
      · have hne0 : t ≠ splitBlock0 p q K Q := fun h => heq (congrArg Fin.val h)
        simp [hlt, heq, hne0]
  · have hne0 : t ≠ splitBlock0 p q K Q := fun h => by rw [h] at hpar; omega
    simp only [hpar, ↓reduceIte, hne0, add_zero]
    by_cases hlt : t.val < (splitBlock1 p q K Q).val
    · have hne1 : t ≠ splitBlock1 p q K Q := fun h => by rw [h] at hlt; omega
      simp [hlt, hne1]
    · by_cases heq : t.val = (splitBlock1 p q K Q).val
      · have heq' : t = splitBlock1 p q K Q := Fin.ext heq
        simp [hlt, heq, heq']
      · have hne1 : t ≠ splitBlock1 p q K Q := fun h => heq (congrArg Fin.val h)
        simp [hlt, heq, hne1]

/-! ## Section 2: Exact evaluation of `candWord = blockWord` -/

private lemma trFiltered_eval (j : ℕ) (rem : Finset (Fin 4)) :
    trFiltered j rem = (trRow j).filter (fun x => x ∉ rem) := rfl

private lemma trStep_eval_even (j : ℕ) (hj : j % 2 = 0) (s0 s1 : ℕ)
    (hs0p : s0 % 2 = 0) (hs1p : s1 % 2 = 1) (acc : List (Fin 4)) :
    let rem : Finset (Fin 4) := (if s0 < j then {f0} else ∅) ∪ (if s1 < j then {f1} else ∅)
    let rem' : Finset (Fin 4) :=
      (if s0 < j + 1 then {f0} else ∅) ∪ (if s1 < j + 1 then {f1} else ∅)
    let b : Bool := decide (j = s0 ∨ j = s1)
    let blk : List (Fin 4) :=
      if j < s0 then [f0] else if j = s0 then [f0, f2] else [f2]
    trStep j rem acc b = (rem', acc ++ blk) := by
  intro rem rem' b blk
  have hne1 : j ≠ s1 := by omega
  have h1iff : (s1 < j + 1) ↔ (s1 < j) := by omega
  have hrow : trRow j = [f0, f2, f1, f3] := by unfold trRow; simp [hj]
  by_cases hlt : j < s0
  · have h0a : ¬(s0 < j) := by omega
    have h0b : ¬(s0 < j + 1) := by omega
    have hb : b = false := by dsimp [b]; simp [show j ≠ s0 by omega, hne1]
    have hblk : blk = [f0] := by dsimp [blk]; simp [hlt]
    have hrem : rem' = rem := by dsimp [rem, rem']; simp [h0a, h0b, h1iff]
    rw [hrem, hblk, hb]
    unfold trStep trFiltered
    rw [hrow]
    by_cases h1 : s1 < j
    · have hrem_eq : rem = {f1} := by dsimp [rem]; simp [h0a, h1]
      rw [hrem_eq]
      have hf : ([f0, f2, f1, f3].filter (fun x => decide (x ∉ ({f1} : Finset (Fin 4))))) =
          [f0, f2, f3] := by decide
      simp [hf]
    · have hrem_eq : rem = ∅ := by dsimp [rem]; simp [h0a, h1]
      rw [hrem_eq]
      have hf : ([f0, f2, f1, f3].filter (fun x => decide (x ∉ (∅ : Finset (Fin 4))))) =
          [f0, f2, f1, f3] := by decide
      simp [hf]
  · by_cases heq : j = s0
    · have h0a : ¬(s0 < j) := by omega
      have h0b : s0 < j + 1 := by omega
      have hb : b = true := by dsimp [b]; simp [heq]
      have hblk : blk = [f0, f2] := by dsimp [blk]; simp [hlt, heq]
      rw [hblk, hb]
      unfold trStep trFiltered
      rw [hrow]
      by_cases h1 : s1 < j
      · have hrem_eq : rem = {f1} := by dsimp [rem]; simp [h0a, h1]
        have hrem'_eq : rem' = {f0, f1} := by
          dsimp [rem']; simp [h0b, h1iff.mpr h1]; ext x; simp
        rw [hrem_eq, hrem'_eq]
        have hf : ([f0, f2, f1, f3].filter (fun x => decide (x ∉ ({f1} : Finset (Fin 4))))) =
            [f0, f2, f3] := by decide
        have hu : ({f1} : Finset (Fin 4)) ∪ ([f0, f2, f3].take 1).toFinset = {f0, f1} := by decide
        dsimp only; rw [hf, hu]; rfl
      · have hrem_eq : rem = ∅ := by dsimp [rem]; simp [h0a, h1]
        have hrem'_eq : rem' = {f0} := by
          dsimp [rem']; simp [h0b, show ¬(s1 < j + 1) by omega]
        rw [hrem_eq, hrem'_eq]
        have hf : ([f0, f2, f1, f3].filter (fun x => decide (x ∉ (∅ : Finset (Fin 4))))) =
            [f0, f2, f1, f3] := by decide
        have hu : (∅ : Finset (Fin 4)) ∪ ([f0, f2, f1, f3].take 1).toFinset = {f0} := by decide
        dsimp only; rw [hf, hu]; rfl
    · have h0a : s0 < j := by omega
      have h0b : s0 < j + 1 := by omega
      have hb : b = false := by dsimp [b]; simp [heq, hne1]
      have hblk : blk = [f2] := by dsimp [blk]; simp [hlt, heq]
      have hrem : rem' = rem := by dsimp [rem, rem']; simp [h0a, h0b, h1iff]
      rw [hrem, hblk, hb]
      unfold trStep trFiltered
      rw [hrow]
      by_cases h1 : s1 < j
      · have hrem_eq : rem = {f0, f1} := by
          dsimp [rem]; simp [h0a, h1]; ext x; simp
        rw [hrem_eq]
        have hf : ([f0, f2, f1, f3].filter (fun x => decide (x ∉ ({f0, f1} : Finset (Fin 4))))) =
            [f2, f3] := by decide
        dsimp only; rw [hf]; rfl
      · have hrem_eq : rem = {f0} := by dsimp [rem]; simp [h0a, h1]
        rw [hrem_eq]
        have hf : ([f0, f2, f1, f3].filter (fun x => decide (x ∉ ({f0} : Finset (Fin 4))))) =
            [f2, f1, f3] := by decide
        dsimp only; rw [hf]; rfl

private lemma trStep_eval_odd (j : ℕ) (hj : j % 2 ≠ 0) (s0 s1 : ℕ)
    (hs0p : s0 % 2 = 0) (hs1p : s1 % 2 = 1) (acc : List (Fin 4)) :
    let rem : Finset (Fin 4) := (if s0 < j then {f0} else ∅) ∪ (if s1 < j then {f1} else ∅)
    let rem' : Finset (Fin 4) :=
      (if s0 < j + 1 then {f0} else ∅) ∪ (if s1 < j + 1 then {f1} else ∅)
    let b : Bool := decide (j = s0 ∨ j = s1)
    let blk : List (Fin 4) :=
      if j < s1 then [f1] else if j = s1 then [f1, f3] else [f3]
    trStep j rem acc b = (rem', acc ++ blk) := by
  intro rem rem' b blk
  have hne0 : j ≠ s0 := by omega
  have h0iff : (s0 < j + 1) ↔ (s0 < j) := by omega
  have hrow : trRow j = [f1, f3, f0, f2] := by unfold trRow; simp [hj]
  by_cases hlt : j < s1
  · have h1a : ¬(s1 < j) := by omega
    have h1b : ¬(s1 < j + 1) := by omega
    have hb : b = false := by dsimp [b]; simp [hne0, show j ≠ s1 by omega]
    have hblk : blk = [f1] := by dsimp [blk]; simp [hlt]
    have hrem : rem' = rem := by dsimp [rem, rem']; simp [h1a, h1b, h0iff]
    rw [hrem, hblk, hb]
    unfold trStep trFiltered
    rw [hrow]
    by_cases h0 : s0 < j
    · have hrem_eq : rem = {f0} := by dsimp [rem]; simp [h0, h1a]
      rw [hrem_eq]
      have hf : ([f1, f3, f0, f2].filter (fun x => decide (x ∉ ({f0} : Finset (Fin 4))))) =
          [f1, f3, f2] := by decide
      simp [hf]
    · have hrem_eq : rem = ∅ := by dsimp [rem]; simp [h0, h1a]
      rw [hrem_eq]
      have hf : ([f1, f3, f0, f2].filter (fun x => decide (x ∉ (∅ : Finset (Fin 4))))) =
          [f1, f3, f0, f2] := by decide
      simp [hf]
  · by_cases heq : j = s1
    · have h1a : ¬(s1 < j) := by omega
      have h1b : s1 < j + 1 := by omega
      have hb : b = true := by dsimp [b]; simp [heq]
      have hblk : blk = [f1, f3] := by dsimp [blk]; simp [hlt, heq]
      rw [hblk, hb]
      unfold trStep trFiltered
      rw [hrow]
      by_cases h0 : s0 < j
      · have hrem_eq : rem = {f0} := by dsimp [rem]; simp [h0, h1a]
        have hrem'_eq : rem' = {f0, f1} := by
          dsimp [rem']; simp [h0iff.mpr h0, h1b]; ext x; simp
        rw [hrem_eq, hrem'_eq]
        have hf : ([f1, f3, f0, f2].filter (fun x => decide (x ∉ ({f0} : Finset (Fin 4))))) =
            [f1, f3, f2] := by decide
        have hu : ({f0} : Finset (Fin 4)) ∪ ([f1, f3, f2].take 1).toFinset = {f0, f1} := by decide
        dsimp only; rw [hf, hu]; rfl
      · have hrem_eq : rem = ∅ := by dsimp [rem]; simp [h0, h1a]
        have hrem'_eq : rem' = {f1} := by
          dsimp [rem']; simp [show ¬(s0 < j + 1) by omega, h1b]
        rw [hrem_eq, hrem'_eq]
        have hf : ([f1, f3, f0, f2].filter (fun x => decide (x ∉ (∅ : Finset (Fin 4))))) =
            [f1, f3, f0, f2] := by decide
        have hu : (∅ : Finset (Fin 4)) ∪ ([f1, f3, f0, f2].take 1).toFinset = {f1} := by decide
        dsimp only; rw [hf, hu]; rfl
    · have h1a : s1 < j := by omega
      have h1b : s1 < j + 1 := by omega
      have hb : b = false := by dsimp [b]; simp [hne0, heq]
      have hblk : blk = [f3] := by dsimp [blk]; simp [hlt, heq]
      have hrem : rem' = rem := by dsimp [rem, rem']; simp [h1a, h1b, h0iff]
      rw [hrem, hblk, hb]
      unfold trStep trFiltered
      rw [hrow]
      by_cases h0 : s0 < j
      · have hrem_eq : rem = {f0, f1} := by
          dsimp [rem]; simp [h0, h1a]; ext x; simp
        rw [hrem_eq]
        have hf : ([f1, f3, f0, f2].filter (fun x => decide (x ∉ ({f0, f1} : Finset (Fin 4))))) =
            [f3, f2] := by decide
        dsimp only; rw [hf]; rfl
      · have hrem_eq : rem = {f1} := by dsimp [rem]; simp [h0, h1a]
        rw [hrem_eq]
        have hf : ([f1, f3, f0, f2].filter (fun x => decide (x ∉ ({f1} : Finset (Fin 4))))) =
            [f3, f0, f2] := by decide
        dsimp only; rw [hf]; rfl

private lemma finRange_take_succ {n k : ℕ} (hk : k < n) :
    (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk⟩] := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.getElem_take, List.getElem_finRange]
    by_cases hjk : j < k
    · rw [List.getElem_append_left (by simp; omega)]
      simp [List.getElem_take, List.getElem_finRange]
    · have hj : j = k := by simp at h1; omega
      subst hj
      rw [List.getElem_append_right (by simp)]
      have hlen : ((List.finRange n).take j).length = j := by simp; omega
      simp [hlen]

private lemma bits_zip_eq (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    (List.range (bits p q K Q).length).zip (bits p q K Q) =
      (List.range (DD p q K)).map (fun j =>
        (j, decide (j = (splitBlock0 p q K Q).val ∨ j = (splitBlock1 p q K Q).val))) := by
  have hlen : (bits p q K Q).length = DD p q K := by simp [bits]
  rw [hlen]
  apply List.ext_getElem
  · simp [bits]
  · intro j h1 h2
    simp [bits]

private lemma bits_filter_len (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hB : SurjBlock p q K Q) :
    ((bits p q K Q).filter (fun b => b)).length =
      (if (splitBlock0 p q K Q).val < DD p q K then 1 else 0) +
        (if (splitBlock1 p q K Q).val < DD p q K then 1 else 0) := by
  set s0 := (splitBlock0 p q K Q).val
  set s1 := (splitBlock1 p q K Q).val
  have hne : s0 ≠ s1 := by have := hB.s0_par; have := hB.s1_par; omega
  have hbits : bits p q K Q = (List.range (DD p q K)).map
      (fun j => decide (j = s0 ∨ j = s1)) := by
    apply List.ext_getElem
    · simp [bits]
    · intro j h1 h2; simp [bits, s0, s1]
  rw [hbits]
  suffices ∀ n : ℕ,
      (((List.range n).map (fun j => decide (j = s0 ∨ j = s1))).filter (fun b => b)).length =
        (if s0 < n then 1 else 0) + (if s1 < n then 1 else 0) from this (DD p q K)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.filter_append,
      List.length_append, ih]
    by_cases h0 : n = s0
    · have h1 : n ≠ s1 := by omega
      have h0a : ¬(s0 < n) := by omega
      have h0b : s0 < n + 1 := by omega
      have h1iff : (s1 < n + 1) ↔ (s1 < n) := by omega
      have hdec : decide (n = s0 ∨ n = s1) = true := by simp [h0]
      rw [hdec]
      simp only [List.filter_cons, List.filter_nil, List.length_cons, List.length_nil,
        h0a, h0b, h1iff, ↓reduceIte]
      omega
    · by_cases h1 : n = s1
      · have h1a : ¬(s1 < n) := by omega
        have h1b : s1 < n + 1 := by omega
        have h0iff : (s0 < n + 1) ↔ (s0 < n) := by omega
        have hdec : decide (n = s0 ∨ n = s1) = true := by simp [h1]
        rw [hdec]
        simp only [List.filter_cons, List.filter_nil, List.length_cons, List.length_nil,
          h1a, h1b, h0iff, ↓reduceIte]
      · have h0iff : (s0 < n + 1) ↔ (s0 < n) := by omega
        have h1iff : (s1 < n + 1) ↔ (s1 < n) := by omega
        have hdec : decide (n = s0 ∨ n = s1) = false := by simp [h0, h1]
        rw [hdec]
        simp [h0iff, h1iff]

private lemma foldl_bits_prefix (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hB : SurjBlock p q K Q) (k : ℕ) (hk : k ≤ DD p q K) :
    ((List.range k).map (fun j =>
        (j, decide (j = (splitBlock0 p q K Q).val ∨ j = (splitBlock1 p q K Q).val)))).foldl
      (fun (st : Finset (Fin 4) × List (Fin 4)) (jb : ℕ × Bool) =>
        trStep jb.1 st.1 st.2 jb.2) (∅, []) =
      ((if (splitBlock0 p q K Q).val < k then {f0} else ∅) ∪
          (if (splitBlock1 p q K Q).val < k then {f1} else ∅),
        ((List.finRange (DD p q K + 2)).take k).flatMap (fun t => blockLetters p q K Q t)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih (by omega), finRange_take_succ (by omega), List.flatMap_append,
      List.flatMap_singleton]
    by_cases hpar : k % 2 = 0
    · have hst := trStep_eval_even k hpar (splitBlock0 p q K Q).val (splitBlock1 p q K Q).val
        hB.s0_par hB.s1_par
        (((List.finRange (DD p q K + 2)).take k).flatMap (fun t => blockLetters p q K Q t))
      simpa [blockLetters, hpar] using hst
    · have hst := trStep_eval_odd k hpar (splitBlock0 p q K Q).val (splitBlock1 p q K Q).val
        hB.s0_par hB.s1_par
        (((List.finRange (DD p q K + 2)).take k).flatMap (fun t => blockLetters p q K Q t))
      simpa [blockLetters, hpar] using hst

private lemma tail_blockLetters_eq (d s0 s1 : ℕ)
    (hs0_lt : s0 < d + 2) (hs1_lt : s1 < d + 2)
    (hs0_par : s0 % 2 = 0) (hs1_par : s1 % 2 = 1) :
    (trFiltered d ((if s0 < d then ({f0} : Finset (Fin 4)) else ∅) ∪
        (if s1 < d then {f1} else ∅))).take
      (4 - ((if s0 < d then 1 else 0) + (if s1 < d then 1 else 0))) =
      (if d % 2 = 0 then
          if d < s0 then [f0] else if d = s0 then [f0, f2] else [f2]
        else
          if d < s1 then [f1] else if d = s1 then [f1, f3] else [f3]) ++
      (if (d + 1) % 2 = 0 then
          if d + 1 < s0 then [f0] else if d + 1 = s0 then [f0, f2] else [f2]
        else
          if d + 1 < s1 then [f1] else if d + 1 = s1 then [f1, f3] else [f3]) := by
  by_cases hd : d % 2 = 0
  · have hd1 : (d + 1) % 2 ≠ 0 := by omega
    have hrow : trRow d = [f0, f2, f1, f3] := by unfold trRow; simp [hd]
    by_cases h0 : s0 < d
    · by_cases h1 : s1 < d
      · have hrem : ((if s0 < d then ({f0} : Finset (Fin 4)) else ∅) ∪
            (if s1 < d then {f1} else ∅)) = {f0, f1} := by simp [h0, h1]; ext x; simp
        rw [hrem]
        simp only [h0, h1, ↓reduceIte, trFiltered, hrow, hd, hd1]
        simp only [show ¬(d < s0) by omega, show d ≠ s0 by omega,
          show ¬(d + 1 < s1) by omega, show d + 1 ≠ s1 by omega, ↓reduceIte]
        decide
      · have hrem : ((if s0 < d then ({f0} : Finset (Fin 4)) else ∅) ∪
            (if s1 < d then {f1} else ∅)) = {f0} := by simp [h0, h1]
        rw [hrem]
        simp only [h0, h1, ↓reduceIte, trFiltered, hrow, hd, hd1]
        simp only [show ¬(d < s0) by omega, show d ≠ s0 by omega,
          show ¬(d + 1 < s1) by omega, eq_true (show d + 1 = s1 by omega), ↓reduceIte]
        decide
    · by_cases h1 : s1 < d
      · have hrem : ((if s0 < d then ({f0} : Finset (Fin 4)) else ∅) ∪
            (if s1 < d then {f1} else ∅)) = {f1} := by simp [h0, h1]
        rw [hrem]
        simp only [h0, h1, ↓reduceIte, trFiltered, hrow, hd, hd1]
        simp only [show ¬(d < s0) by omega, eq_true (show d = s0 by omega),
          show ¬(d + 1 < s1) by omega, show d + 1 ≠ s1 by omega, ↓reduceIte]
        decide
      · have hrem : ((if s0 < d then ({f0} : Finset (Fin 4)) else ∅) ∪
            (if s1 < d then {f1} else ∅)) = ∅ := by simp [h0, h1]
        rw [hrem]
        simp only [h0, h1, ↓reduceIte, trFiltered, hrow, hd, hd1]
        simp only [show ¬(d < s0) by omega, eq_true (show d = s0 by omega),
          show ¬(d + 1 < s1) by omega, eq_true (show d + 1 = s1 by omega), ↓reduceIte]
        decide
  · have hd1 : (d + 1) % 2 = 0 := by omega
    have hrow : trRow d = [f1, f3, f0, f2] := by unfold trRow; simp [hd]
    by_cases h0 : s0 < d
    · by_cases h1 : s1 < d
      · have hrem : ((if s0 < d then ({f0} : Finset (Fin 4)) else ∅) ∪
            (if s1 < d then {f1} else ∅)) = {f0, f1} := by simp [h0, h1]; ext x; simp
        rw [hrem]
        simp only [h0, h1, ↓reduceIte, trFiltered, hrow, hd, hd1]
        simp only [show ¬(d < s1) by omega, show d ≠ s1 by omega,
          show ¬(d + 1 < s0) by omega, show d + 1 ≠ s0 by omega, ↓reduceIte]
        decide
      · have hrem : ((if s0 < d then ({f0} : Finset (Fin 4)) else ∅) ∪
            (if s1 < d then {f1} else ∅)) = {f0} := by simp [h0, h1]
        rw [hrem]
        simp only [h0, h1, ↓reduceIte, trFiltered, hrow, hd, hd1]
        simp only [show ¬(d < s1) by omega, eq_true (show d = s1 by omega),
          show ¬(d + 1 < s0) by omega, show d + 1 ≠ s0 by omega, ↓reduceIte]
        decide
    · by_cases h1 : s1 < d
      · have hrem : ((if s0 < d then ({f0} : Finset (Fin 4)) else ∅) ∪
            (if s1 < d then {f1} else ∅)) = {f1} := by simp [h0, h1]
        rw [hrem]
        simp only [h0, h1, ↓reduceIte, trFiltered, hrow, hd, hd1]
        simp only [show ¬(d < s1) by omega, show d ≠ s1 by omega,
          show ¬(d + 1 < s0) by omega, eq_true (show d + 1 = s0 by omega), ↓reduceIte]
        decide
      · have hrem : ((if s0 < d then ({f0} : Finset (Fin 4)) else ∅) ∪
            (if s1 < d then {f1} else ∅)) = ∅ := by simp [h0, h1]
        rw [hrem]
        simp only [h0, h1, ↓reduceIte, trFiltered, hrow, hd, hd1]
        simp only [show ¬(d < s1) by omega, eq_true (show d = s1 by omega),
          show ¬(d + 1 < s0) by omega, eq_true (show d + 1 = s0 by omega), ↓reduceIte]
        decide

private lemma blockWord_eq_proof (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hB : SurjBlock p q K Q) :
    candWord p q K Q = blockWord p q K Q := by
  unfold candWord trFWord
  dsimp only
  rw [bits_zip_eq, foldl_bits_prefix p q K Q hB (DD p q K) le_rfl]
  have hlen_bits : (bits p q K Q).length = DD p q K := by simp [bits]
  rw [hlen_bits, bits_filter_len p q K Q hB]
  have hfr : List.finRange (DD p q K + 2) =
      (List.finRange (DD p q K + 2)).take (DD p q K) ++ [⟨DD p q K, by omega⟩] ++
        [⟨DD p q K + 1, by omega⟩] := by
    have h1 := finRange_take_succ (n := DD p q K + 2) (k := DD p q K + 1) (by omega)
    have h2 := finRange_take_succ (n := DD p q K + 2) (k := DD p q K) (by omega)
    rw [List.take_of_length_le (by simp)] at h1
    calc List.finRange (DD p q K + 2)
        = (List.finRange (DD p q K + 2)).take (DD p q K + 1) ++ [⟨DD p q K + 1, by omega⟩] := h1
      _ = (List.finRange (DD p q K + 2)).take (DD p q K) ++ [⟨DD p q K, by omega⟩] ++
            [⟨DD p q K + 1, by omega⟩] := by rw [h2]
  conv_rhs =>
    unfold blockWord
    rw [hfr, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_singleton, List.append_assoc]
  dsimp only
  congr 1
  exact tail_blockLetters_eq (DD p q K) (splitBlock0 p q K Q).val (splitBlock1 p q K Q).val
    (splitBlock0 p q K Q).isLt (splitBlock1 p q K Q).isLt hB.s0_par hB.s1_par

/-! ## Section 3: Block positions, lookup, and cut values -/

private lemma blockPos_succ (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) (t : ℕ) :
    blockPos p q K Q (t + 1) =
      blockPos p q K Q t + 1 +
        (if t = (splitBlock0 p q K Q).val then 1 else 0) +
        (if t = (splitBlock1 p q K Q).val then 1 else 0) := by
  unfold blockPos
  split_ifs <;> omega

private lemma blockPos_strictMono (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    StrictMono (blockPos p q K Q) := by
  intro a b hab
  unfold blockPos
  split_ifs <;> omega

private lemma take_flatMap_length (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hB : SurjBlock p q K Q) (k : ℕ) (hk : k ≤ DD p q K + 2) :
    (((List.finRange (DD p q K + 2)).take k).flatMap (fun t => blockLetters p q K Q t)).length =
      blockPos p q K Q k := by
  induction k with
  | zero => simp [blockPos]
  | succ k ih =>
    rw [finRange_take_succ (by omega), List.flatMap_append, List.flatMap_singleton,
      List.length_append, ih (by omega), blockLetters_len_proof p q K Q hB ⟨k, by omega⟩,
      blockPos_succ]
    have h0 : (⟨k, by omega⟩ = splitBlock0 p q K Q) ↔ (k = (splitBlock0 p q K Q).val) :=
      ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    have h1 : (⟨k, by omega⟩ = splitBlock1 p q K Q) ↔ (k = (splitBlock1 p q K Q).val) :=
      ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    simp only [h0, h1]
    omega

private lemma block_get_proof (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hB : SurjBlock p q K Q)
    (t : Fin (DD p q K + 2)) (r : Fin (blockLetters p q K Q t).length) :
    (candWord p q K Q).get? (blockPos p q K Q t.val + r.val) =
      (blockLetters p q K Q t).get? r.val := by
  rw [blockWord_eq_proof p q K Q hB]
  unfold blockWord
  have hsplit : List.finRange (DD p q K + 2) =
      (List.finRange (DD p q K + 2)).take t.val ++ [t] ++
        (List.finRange (DD p q K + 2)).drop (t.val + 1) := by
    have h1 := (List.take_append_drop (t.val + 1) (List.finRange (DD p q K + 2))).symm
    rw [finRange_take_succ t.isLt] at h1
    exact h1
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  set pref := ((List.finRange (DD p q K + 2)).take t.val).flatMap (blockLetters p q K Q)
  set suff := ((List.finRange (DD p q K + 2)).drop (t.val + 1)).flatMap (blockLetters p q K Q)
  have hplen : pref.length = blockPos p q K Q t.val :=
    take_flatMap_length p q K Q hB t.val (by omega)
  simp only [List.get?_eq_getElem?]
  rw [List.getElem?_append_left (by simp [hplen]),
    List.getElem?_append_right (by omega)]
  simp [hplen]

private lemma cut_blockStart_proof (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (t : Fin (DD p q K + 2)) :
    candCutVal p q K Q (blockPos p q K Q t.val) = blockStart p q K Q t := by
  unfold candCutVal
  have hex : ∃ t' : Fin (DD p q K + 2), blockPos p q K Q t.val = blockPos p q K Q t'.val :=
    ⟨t, rfl⟩
  rw [dif_pos hex]
  have hch : hex.choose.val = t.val :=
    (blockPos_strictMono p q K Q).injective hex.choose_spec.symm
  unfold blockStart
  congr 1
  exact Fin.ext hch

private lemma not_mem_blockPos_s0_succ (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    ¬∃ t : Fin (DD p q K + 2),
      blockPos p q K Q (splitBlock0 p q K Q).val + 1 = blockPos p q K Q t.val := by
  rintro ⟨t, ht⟩
  by_cases hle : t.val ≤ (splitBlock0 p q K Q).val
  · have := (blockPos_strictMono p q K Q).monotone hle
    omega
  · have hge : (splitBlock0 p q K Q).val + 1 ≤ t.val := by omega
    have h1 := (blockPos_strictMono p q K Q).monotone hge
    have h2 := blockPos_succ p q K Q (splitBlock0 p q K Q).val
    simp only [↓reduceIte] at h2
    omega

private lemma not_mem_blockPos_s1_succ (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    ¬∃ t : Fin (DD p q K + 2),
      blockPos p q K Q (splitBlock1 p q K Q).val + 1 = blockPos p q K Q t.val := by
  rintro ⟨t, ht⟩
  by_cases hle : t.val ≤ (splitBlock1 p q K Q).val
  · have := (blockPos_strictMono p q K Q).monotone hle
    omega
  · have hge : (splitBlock1 p q K Q).val + 1 ≤ t.val := by omega
    have h1 := (blockPos_strictMono p q K Q).monotone hge
    have h2 := blockPos_succ p q K Q (splitBlock1 p q K Q).val
    simp only [↓reduceIte] at h2
    omega

private lemma cut_s0_proof (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    candCutVal p q K Q (blockPos p q K Q (splitBlock0 p q K Q).val + 1) =
      firstSplit p q K Q := by
  unfold candCutVal
  rw [dif_neg (not_mem_blockPos_s0_succ p q K Q), if_pos rfl]

private lemma cut_s1_proof (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hB : SurjBlock p q K Q) :
    candCutVal p q K Q (blockPos p q K Q (splitBlock1 p q K Q).val + 1) =
      secondSplit p q K Q := by
  unfold candCutVal
  rw [dif_neg (not_mem_blockPos_s1_succ p q K Q)]
  have hne : blockPos p q K Q (splitBlock1 p q K Q).val + 1 ≠
      blockPos p q K Q (splitBlock0 p q K Q).val + 1 := by
    intro h
    have h1 := (blockPos_strictMono p q K Q).injective (Nat.succ.inj h)
    have := hB.s0_par
    have := hB.s1_par
    omega
  rw [if_neg hne, if_pos rfl]

private lemma cut_last_proof (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    candCutVal p q K Q (DD p q K + 4) =
      blockEnd p q K Q ⟨DD p q K + 1, by omega⟩ := by
  have hbp : blockPos p q K Q (DD p q K + 2) = DD p q K + 4 := by
    unfold blockPos
    have h0 := (splitBlock0 p q K Q).isLt
    have h1 := (splitBlock1 p q K Q).isLt
    simp [h0, h1]
  have hnot_t : ¬∃ t : Fin (DD p q K + 2), DD p q K + 4 = blockPos p q K Q t.val := by
    rintro ⟨t, ht⟩
    have := blockPos_strictMono p q K Q t.isLt
    omega
  have hne0 : DD p q K + 4 ≠ blockPos p q K Q (splitBlock0 p q K Q).val + 1 := by
    have h1 := (blockPos_strictMono p q K Q).monotone
      (show (splitBlock0 p q K Q).val + 1 ≤ DD p q K + 2 by
        have := (splitBlock0 p q K Q).isLt; omega)
    have h2 := blockPos_succ p q K Q (splitBlock0 p q K Q).val
    simp only [↓reduceIte] at h2
    omega
  have hne1 : DD p q K + 4 ≠ blockPos p q K Q (splitBlock1 p q K Q).val + 1 := by
    have h1 := (blockPos_strictMono p q K Q).monotone
      (show (splitBlock1 p q K Q).val + 1 ≤ DD p q K + 2 by
        have := (splitBlock1 p q K Q).isLt; omega)
    have h2 := blockPos_succ p q K Q (splitBlock1 p q K Q).val
    simp only [↓reduceIte] at h2
    omega
  unfold candCutVal
  rw [dif_neg hnot_t, if_neg hne0, if_neg hne1, if_pos hbp.symm]
  unfold blockEnd bnd
  simp

/-! ## Section 4: Main theorem -/

theorem surj_word (p q K : ℕ) (_hK : K ≤ p + q) (_hpos : 0 < p + q + K)
    (Q : CartanQuadrupleData (NN p q K))
    (_hQ : tableRedQuadrupleValid p q K Q)
    (_hA : SurjStructure p q K Q) (hB : SurjBlock p q K Q) :
    SurjWord p q K Q where
  bnd_mono := bnd_mono_proof p q K Q
  blockLetters_len := blockLetters_len_proof p q K Q hB
  blockWord_eq := blockWord_eq_proof p q K Q hB
  block_get := block_get_proof p q K Q hB
  cut_blockStart := cut_blockStart_proof p q K Q
  cut_s0 := cut_s0_proof p q K Q
  cut_s1 := cut_s1_proof p q K Q hB
  cut_last := cut_last_proof p q K Q

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjWordPart
