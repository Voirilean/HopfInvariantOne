import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitnessAux
import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReduction
import Mathlib.Data.Fintype.BigOperators

open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux

namespace HopfInvariantOne.Specs.CartanWordTools

private theorem trStep_false (j : ℕ) (rem : Finset (Fin 4)) (acc : List (Fin 4)) :
    trStep j rem acc false = (rem, acc ++ (trFiltered j rem).take 1) := rfl

private theorem take1_empty (j : ℕ) :
    (trFiltered j (∅ : Finset (Fin 4))).take 1 =
      if j % 2 = 0 then [f0] else [f1] := by
  unfold trFiltered trRow
  by_cases h : j % 2 = 0 <;> simp [h, f0, f1, f2, f3]

private theorem take1_f0 (j : ℕ) :
    (trFiltered j ({f0} : Finset (Fin 4))).take 1 =
      if j % 2 = 0 then [f2] else [f1] := by
  unfold trFiltered trRow
  by_cases h : j % 2 = 0 <;> simp [h, f0, f1, f2, f3]

private theorem take1_f1 (j : ℕ) :
    (trFiltered j ({f1} : Finset (Fin 4))).take 1 =
      if j % 2 = 0 then [f0] else [f3] := by
  unfold trFiltered trRow
  by_cases h : j % 2 = 0 <;> simp [h, f0, f1, f2, f3]

private theorem take1_f01 (j : ℕ) :
    (trFiltered j ({f0, f1} : Finset (Fin 4))).take 1 =
      if j % 2 = 0 then [f2] else [f3] := by
  unfold trFiltered trRow
  by_cases h : j % 2 = 0 <;> simp [h, f0, f1, f2, f3]

def parSeq (start len : ℕ) (a b : Fin 4) : List (Fin 4) :=
  (List.range len).map (fun k => if (start + k) % 2 = 0 then a else b)

@[simp] theorem parSeq_length (start len : ℕ) (a b : Fin 4) :
    (parSeq start len a b).length = len := by simp [parSeq]

theorem parSeq_getElem (start len : ℕ) (a b : Fin 4) (i : ℕ) (hi : i < len) :
    (parSeq start len a b)[i]'(by simpa using hi) =
      if (start + i) % 2 = 0 then a else b := by
  simp [parSeq]

def trFWordMap (i : ℕ) (b : ℕ → Bool) : List (Fin 4) :=
  let st := (List.range i).foldl (fun (st : Finset (Fin 4) × List (Fin 4)) (j : ℕ) =>
      trStep j st.1 st.2 (b j)) (∅, [])
  let f := trFiltered i st.1
  st.2 ++ f.take (4 - ((List.range i).filter (fun j => b j)).length)

theorem foldl_pair_map {α : Type*} (l : List α) (f : α → ℕ) (g : α → Bool)
    (init : Finset (Fin 4) × List (Fin 4)) :
    List.foldl (fun (st : Finset (Fin 4) × List (Fin 4)) (jb : ℕ × Bool) =>
      trStep jb.1 st.1 st.2 jb.2) init (l.map (fun a => (f a, g a))) =
    List.foldl (fun (st : Finset (Fin 4) × List (Fin 4)) (a : α) =>
      trStep (f a) st.1 st.2 (g a)) init l := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih => simp [ih]

theorem filter_map_bool_length (i : ℕ) (b : ℕ → Bool) :
    (((List.range i).map b).filter (fun x => x)).length =
      ((List.range i).filter (fun j => b j)).length := by
  induction (List.range i) with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.filter_cons]
    cases b a <;> simp [ih]

theorem trFWord_range (i : ℕ) (b : ℕ → Bool) :
    trFWord ((List.range i).map b) = trFWordMap i b := by
  simp only [trFWord, trFWordMap, List.length_map, List.length_range]
  have hzip : (List.range i).zip ((List.range i).map b) =
      (List.range i).map (fun j => (j, b j)) := by
    induction (List.range i) with
    | nil => simp
    | cons a tl ih => simp [ih]
  rw [hzip]
  simp only [foldl_pair_map, filter_map_bool_length]

private theorem flatten_singleton_map {α : Type*} (l : List α) (g : α → Fin 4) :
    (l.map (fun x => [g x])).flatten = l.map g := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]

theorem fold_false_range (j0 len : ℕ) (rem : Finset (Fin 4)) (acc : List (Fin 4))
    (a b : Fin 4)
    (h : ∀ j : ℕ, (trFiltered j rem).take 1 = if j % 2 = 0 then [a] else [b]) :
    (List.range len).foldl (fun (st : Finset (Fin 4) × List (Fin 4)) (k : ℕ) =>
        trStep (j0 + k) st.1 st.2 false) (rem, acc) =
      (rem, acc ++ parSeq j0 len a b) := by
  have hstep : ∀ (r : Finset (Fin 4)) (acc' : List (Fin 4)) (k : ℕ),
      r = rem →
      trStep (j0 + k) r acc' false =
        (rem, acc' ++ [if (j0 + k) % 2 = 0 then a else b]) := by
    rintro r acc' k rfl
    rw [trStep_false, h (j0+k)]
    by_cases hk : (j0 + k) % 2 = 0 <;> simp [hk]
  have key : ∀ (l : List ℕ) (acc' : List (Fin 4)),
      List.foldl (fun (st : Finset (Fin 4) × List (Fin 4)) (k : ℕ) =>
        trStep (j0 + k) st.1 st.2 false) (rem, acc') l =
      (rem, acc' ++ (l.map (fun k => [if (j0 + k) % 2 = 0 then a else b])).flatten) := by
    intro l
    induction l with
    | nil => intro acc'; simp
    | cons k tl ih =>
      intro acc'
      simp only [List.foldl_cons]
      rw [hstep rem acc' k rfl]
      rw [ih (acc' ++ [if (j0 + k) % 2 = 0 then a else b])]
      simp [List.append_assoc]
  rw [key (List.range len) acc]
  congr 1
  rw [flatten_singleton_map]
  rfl


theorem trRow_length (i : ℕ) : (trRow i).length = 4 := by
  unfold trRow
  by_cases h : i % 2 = 0 <;> simp [h, f0, f1, f2, f3]

theorem trFiltered_empty (i : ℕ) : trFiltered i (∅ : Finset (Fin 4)) = trRow i := by
  simp [trFiltered]

theorem trFWordMap_false (i : ℕ) :
    trFWordMap i (fun _ => false) = parSeq 0 i f0 f1 ++ trRow i := by
  unfold trFWordMap
  simp only [Bool.false_eq_true, List.filter_false, List.length_nil, Nat.sub_zero]
  have hfold : (List.range i).foldl (fun (st : Finset (Fin 4) × List (Fin 4)) (j : ℕ) =>
      trStep j st.1 st.2 false) (∅, []) =
      (∅, parSeq 0 i f0 f1) := by
    simpa using fold_false_range 0 i ∅ [] f0 f1 take1_empty
  rw [hfold]
  simp only [trFiltered_empty, List.nil_append]
  have htake : (trRow i).take 4 = trRow i := by
    have h := List.take_length (l := trRow i)
    rw [trRow_length i] at h
    exact h
  rw [htake]


def runRange (j0 len : ℕ) (b : ℕ → Bool) (init : Finset (Fin 4) × List (Fin 4)) :
    Finset (Fin 4) × List (Fin 4) :=
  (List.range len).foldl (fun (st : Finset (Fin 4) × List (Fin 4)) (k : ℕ) =>
    trStep (j0 + k) st.1 st.2 (b (j0 + k))) init

theorem runRange_zero (i : ℕ) (b : ℕ → Bool) (init : Finset (Fin 4) × List (Fin 4)) :
    runRange 0 i b init =
      (List.range i).foldl (fun (st : Finset (Fin 4) × List (Fin 4)) (j : ℕ) =>
        trStep j st.1 st.2 (b j)) init := by
  simp [runRange]

private theorem foldl_map_index {β : Type*} (l : List ℕ) (g : ℕ → ℕ)
    (F : ℕ → β → β) (init : β) :
    List.foldl (fun st x => F x st) init (l.map g) =
      List.foldl (fun st y => F (g y) st) init l := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih => simp [ih]

theorem runRange_split (j0 a b : ℕ) (f : ℕ → Bool)
    (init : Finset (Fin 4) × List (Fin 4)) :
    runRange j0 (a + b) f init = runRange (j0 + a) b f (runRange j0 a f init) := by
  unfold runRange
  rw [List.range_add, List.foldl_append]
  let initL := List.foldl (fun (st : Finset (Fin 4) × List (Fin 4)) (k : ℕ) =>
      trStep (j0 + k) st.1 st.2 (f (j0 + k))) init (List.range a)
  change List.foldl (fun st x => trStep (j0 + x) st.1 st.2 (f (j0 + x))) initL
      (List.map (fun x => a + x) (List.range b)) =
    List.foldl (fun st k => trStep ((j0 + a) + k) st.1 st.2 (f ((j0 + a) + k))) initL
      (List.range b)
  let F : ℕ → Finset (Fin 4) × List (Fin 4) → Finset (Fin 4) × List (Fin 4) :=
    fun y st => trStep (j0 + y) st.1 st.2 (f (j0 + y))
  change List.foldl (fun st x => F x st) initL (List.map (fun x => a + x) (List.range b)) =
    List.foldl (fun st k => trStep ((j0 + a) + k) st.1 st.2 (f ((j0 + a) + k))) initL
      (List.range b)
  rw [foldl_map_index]
  congr 1
  funext st y
  dsimp [F]
  have h : j0 + (a + y) = (j0 + a) + y := by omega
  rw [h]


theorem runRange_succ (j0 n : ℕ) (b : ℕ → Bool)
    (init : Finset (Fin 4) × List (Fin 4)) :
    runRange j0 (n + 1) b init =
      let st := runRange j0 n b init
      trStep (j0 + n) st.1 st.2 (b (j0 + n)) := by
  unfold runRange
  rw [List.range_succ, List.foldl_append]
  rfl

theorem runRange_congr (j0 len : ℕ) {b b' : ℕ → Bool}
    (h : ∀ k < len, b (j0 + k) = b' (j0 + k))
    (init : Finset (Fin 4) × List (Fin 4)) :
    runRange j0 len b init = runRange j0 len b' init := by
  induction len generalizing init with
  | zero => simp [runRange]
  | succ n ih =>
    rw [runRange_succ, runRange_succ]
    have hprev := ih (fun k hk => h k (Nat.lt_succ_of_lt hk)) init
    have hlast : b (j0 + n) = b' (j0 + n) := h n (Nat.lt_succ_self n)
    rw [hprev, hlast]

theorem runRange_false (j0 len : ℕ) (rem : Finset (Fin 4)) (acc : List (Fin 4))
    (a b : Fin 4)
    (h : ∀ j : ℕ, (trFiltered j rem).take 1 = if j % 2 = 0 then [a] else [b]) :
    runRange j0 len (fun _ => false) (rem, acc) =
      (rem, acc ++ parSeq j0 len a b) := by
  simpa [runRange] using fold_false_range j0 len rem acc a b h

private theorem range_one_eq : List.range 1 = [0] := rfl

theorem runRange_one_true (j0 : ℕ) (b : ℕ → Bool) (h : b j0 = true)
    (rem : Finset (Fin 4)) (acc : List (Fin 4)) :
    runRange j0 1 b (rem, acc) = trStep j0 rem acc true := by
  unfold runRange
  rw [range_one_eq]
  simp only [List.foldl_cons, List.foldl_nil, Nat.add_zero]
  simp [h]

theorem runRange_one_false (j0 : ℕ) (b : ℕ → Bool) (h : b j0 = false)
    (rem : Finset (Fin 4)) (acc : List (Fin 4)) :
    runRange j0 1 b (rem, acc) = (rem, acc ++ (trFiltered j0 rem).take 1) := by
  unfold runRange
  rw [range_one_eq]
  simp only [List.foldl_cons, List.foldl_nil, Nat.add_zero]
  simp [h, trStep]

def rowTwoStep (j : ℕ) : List (Fin 4) :=
  if j % 2 = 0 then [f0, f2] else [f1, f3]

def remStep (j : ℕ) : Finset (Fin 4) :=
  if j % 2 = 0 then {f0} else {f1}

def midSingle (i p : ℕ) : List (Fin 4) :=
  if p % 2 = 0 then parSeq (p + 1) (i - (p + 1)) f2 f1
  else parSeq (p + 1) (i - (p + 1)) f0 f3

def tailSingle (i p : ℕ) : List (Fin 4) :=
  if p % 2 = 0 then
    (if i % 2 = 0 then [f2, f1, f3] else [f1, f3, f2])
  else
    (if i % 2 = 0 then [f0, f2, f3] else [f3, f0, f2])

theorem trStep_true_eq (j : ℕ) (acc : List (Fin 4)) :
    trStep j ∅ acc true = (remStep j, acc ++ rowTwoStep j) := by
  unfold trStep trFiltered remStep rowTwoStep
  by_cases h : j % 2 = 0 <;>
    simp [h, trRow, f0, f1, f2, f3]

private theorem filter_range_eq (i p : ℕ) :
    (List.range i).filter (fun j => j == p) = if p < i then [p] else [] := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases hpn : p < n
    · have hne : ¬ (n = p) := by omega
      have hbeq : (n == p) = false := by simp [beq_iff_eq, hne]
      simp [hpn, Nat.lt_succ_of_lt hpn, hbeq]
    · by_cases hpe : p = n
      · subst hpe
        simp [Nat.lt_irrefl]
      · have hgt : n < p := by omega
        have hne : ¬ (n = p) := by omega
        have hbeq : (n == p) = false := by simp [beq_iff_eq, hne]
        have hnot : ¬ p < n + 1 := by omega
        simp [hpn, hpe, hnot, hbeq]

private theorem filter_range_eq_length_single (i p : ℕ) (hp : p < i) :
    ((List.range i).filter (fun j => j == p)).length = 1 := by
  rw [filter_range_eq, if_pos hp]
  rfl

private theorem trFiltered_remStep_tail (i p : ℕ) :
    (trFiltered i (remStep p)).take 3 = tailSingle i p := by
  unfold trFiltered remStep tailSingle trRow
  by_cases hp : p % 2 = 0 <;> by_cases hi : i % 2 = 0 <;>
    simp [hp, hi, f0, f1, f2, f3]

theorem trFWordMap_eq_runRange (i : ℕ) (b : ℕ → Bool) :
    trFWordMap i b =
      (runRange 0 i b (∅, [])).2 ++
        (trFiltered i (runRange 0 i b (∅, [])).1).take
          (4 - ((List.range i).filter (fun j => b j)).length) := by
  unfold trFWordMap
  rw [← runRange_zero i b (∅, [])]

theorem trFWordMap_single (i p : ℕ) (hp : p < i) :
    trFWordMap i (fun j => j == p) =
      parSeq 0 p f0 f1 ++ rowTwoStep p ++ midSingle i p ++ tailSingle i p := by
  have hfilt : ((List.range i).filter (fun j => j == p)).length = 1 :=
    filter_range_eq_length_single i p hp
  let rest := i - (p + 1)
  have hpre : runRange 0 p (fun j => j == p) (∅, []) = (∅, parSeq 0 p f0 f1) := by
    rw [runRange_congr 0 p (b' := fun _ => false)]
    · exact runRange_false 0 p ∅ [] f0 f1 take1_empty
    · intro k hk
      have hkp : k ≠ p := by omega
      simp [beq_iff_eq, hkp]
  have hstep : runRange p 1 (fun j => j == p) (∅, parSeq 0 p f0 f1) =
      (remStep p, parSeq 0 p f0 f1 ++ rowTwoStep p) := by
    have hb : (p == p) = true := by simp
    rw [runRange_one_true p (fun j => j == p) hb]
    rw [trStep_true_eq]
  have hsuf : runRange (p + 1) rest (fun j => j == p)
        (remStep p, parSeq 0 p f0 f1 ++ rowTwoStep p) =
      (remStep p, parSeq 0 p f0 f1 ++ rowTwoStep p ++ midSingle i p) := by
    rw [runRange_congr (p + 1) rest (b' := fun _ => false)]
    · by_cases hp2 : p % 2 = 0
      · have hrem : remStep p = {f0} := by simp [remStep, hp2]
        rw [hrem]
        have hmid : midSingle i p = parSeq (p + 1) rest f2 f1 := by
          simp [midSingle, hp2, rest]
        rw [hmid]
        have hres := runRange_false (p + 1) rest {f0}
          (parSeq 0 p f0 f1 ++ rowTwoStep p) f2 f1 take1_f0
        simpa [List.append_assoc] using hres
      · have hrem : remStep p = {f1} := by simp [remStep, hp2]
        rw [hrem]
        have hmid : midSingle i p = parSeq (p + 1) rest f0 f3 := by
          simp [midSingle, hp2, rest]
        rw [hmid]
        have hres := runRange_false (p + 1) rest {f1}
          (parSeq 0 p f0 f1 ++ rowTwoStep p) f0 f3 take1_f1
        simpa [List.append_assoc] using hres
    · intro k hk
      have hkp : p + 1 + k ≠ p := by omega
      simp [beq_iff_eq, hkp]
  have hrun : runRange 0 i (fun j => j == p) (∅, []) =
      (remStep p, parSeq 0 p f0 f1 ++ rowTwoStep p ++ midSingle i p) := by
    rw [show i = p + (1 + rest) by omega]
    rw [runRange_split 0 p (1 + rest)]
    simp only [Nat.zero_add]
    rw [hpre, runRange_split p 1 rest, hstep, hsuf]
    rw [show p + (1 + rest) = i by omega]
  rw [trFWordMap_eq_runRange, hrun]
  simp only [hfilt, Nat.sub_self, Nat.sub_zero]
  -- now take (4-1)
  rw [show (4 - 1 : ℕ) = 3 by norm_num, trFiltered_remStep_tail]


theorem trStep_true_after (p q : ℕ) (hpar : p % 2 ≠ q % 2) (acc : List (Fin 4)) :
    trStep q (remStep p) acc true = (({f0, f1} : Finset (Fin 4)), acc ++ rowTwoStep q) := by
  unfold trStep trFiltered remStep rowTwoStep trRow
  have hp2 := Nat.mod_two_eq_zero_or_one p
  have hq2 := Nat.mod_two_eq_zero_or_one q
  by_cases hp : p % 2 = 0
  · have hq : q % 2 = 1 := by omega
    simp [hp, hq, f0, f1, f2, f3]
    ext x
    fin_cases x <;> simp [f0, f1, f2, f3]
  · have hq : q % 2 = 0 := by omega
    simp [hp, hq, f0, f1, f2, f3]
    ext x
    fin_cases x <;> simp [f0, f1, f2, f3]

def tailPair (i : ℕ) : List (Fin 4) :=
  if i % 2 = 0 then [f2, f3] else [f3, f2]

def midPair (i p q : ℕ) : List (Fin 4) :=
  if p % 2 = 0 then parSeq (p + 1) (q - (p + 1)) f2 f1
  else parSeq (p + 1) (q - (p + 1)) f0 f3

def afterPair (i q : ℕ) : List (Fin 4) :=
  parSeq (q + 1) (i - (q + 1)) f2 f3

private theorem trFiltered_f01_tail (i : ℕ) :
    (trFiltered i ({f0, f1} : Finset (Fin 4))).take 2 = tailPair i := by
  unfold trFiltered tailPair trRow
  by_cases hi : i % 2 = 0 <;> simp [hi, f0, f1, f2, f3]

private theorem filter_range_or_eq (i p q : ℕ) (hpq : p < q) :
    (List.range i).filter (fun j => (j == p) || (j == q)) =
      if q < i then [p, q] else if p < i then [p] else [] := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases hq : q < n
    · have hp : p < n := by omega
      have hnp : ¬ (n = p) := by omega
      have hnq : ¬ (n = q) := by omega
      have hbeq : ((n == p) || (n == q)) = false := by
        simp [beq_iff_eq, hnp, hnq]
      simp [hq, hp, Nat.lt_succ_of_lt hq, hbeq]
    · by_cases hqe : q = n
      · have hp : p < n := by omega
        have hnp : ¬ (n = p) := by omega
        have hnq : (n == q) = true := by rw [hqe]; simp
        have hbeq : ((n == p) || (n == q)) = true := by simp [hnq]
        have hqlt : q < n + 1 := by omega
        have hp_succ : p < n + 1 := by omega
        simp [hq, hqlt, hp, hp_succ, hbeq, hqe]
      · have hqgt : n < q := by omega
        have hnq : ¬ (n = q) := by omega
        by_cases hp : p < n
        · have hnp : ¬ (n = p) := by omega
          have hbeq : ((n == p) || (n == q)) = false := by
            simp [beq_iff_eq, hnp, hnq]
          have hnotq : ¬ q < n + 1 := by omega
          have hp_succ : p < n + 1 := by omega
          simp [hq, hp, hnotq, hp_succ, hbeq]
        · by_cases hpe : p = n
          · have hnp : (n == p) = true := by
              rw [← hpe]; simp
            have hbeq : ((n == p) || (n == q)) = true := by simp [hnp]
            have hnotq : ¬ q < n + 1 := by omega
            have hp_succ : p < n + 1 := by omega
            simp [hq, hp, hnotq, hp_succ, hbeq, hpe]
          · have hnp : n < p := by omega
            have hbeq : ((n == p) || (n == q)) = false := by
              have h1 : ¬ (n = p) := by omega
              have h2 : ¬ (n = q) := by omega
              simp [beq_iff_eq, h1, h2]
            have hnotq : ¬ q < n + 1 := by omega
            have hnotp : ¬ p < n + 1 := by omega
            simp [hq, hp, hnotq, hnotp, hbeq]

private theorem filter_range_or_length (i p q : ℕ) (hpq : p < q) (hqi : q < i) :
    ((List.range i).filter (fun j => (j == p) || (j == q))).length = 2 := by
  rw [filter_range_or_eq i p q hpq, if_pos hqi]
  rfl

theorem trFWordMap_pair (i p q : ℕ) (hpq : p < q) (hqi : q < i) (hpar : p % 2 ≠ q % 2) :
    trFWordMap i (fun j => (j == p) || (j == q)) =
      parSeq 0 p f0 f1 ++ rowTwoStep p ++ midPair i p q ++ rowTwoStep q ++
        afterPair i q ++ tailPair i := by
  have hfilt : ((List.range i).filter (fun j => (j == p) || (j == q))).length = 2 :=
    filter_range_or_length i p q hpq hqi
  let rest1 := q - (p + 1)
  let rest2 := i - (q + 1)
  have hpre : runRange 0 p (fun j => (j == p) || (j == q)) (∅, []) =
      (∅, parSeq 0 p f0 f1) := by
    rw [runRange_congr 0 p (b' := fun _ => false)]
    · exact runRange_false 0 p ∅ [] f0 f1 take1_empty
    · intro k hk
      have hkp : k ≠ p := by omega
      have hkq : k ≠ q := by omega
      simp [beq_iff_eq, hkp, hkq]
  have hstepP : runRange p 1 (fun j => (j == p) || (j == q))
        (∅, parSeq 0 p f0 f1) =
      (remStep p, parSeq 0 p f0 f1 ++ rowTwoStep p) := by
    have hb : ((p == p) || (p == q)) = true := by simp
    rw [runRange_one_true p (fun j => (j == p) || (j == q)) hb]
    rw [trStep_true_eq]
  have hmid : runRange (p + 1) rest1 (fun j => (j == p) || (j == q))
        (remStep p, parSeq 0 p f0 f1 ++ rowTwoStep p) =
      (remStep p, parSeq 0 p f0 f1 ++ rowTwoStep p ++ midPair i p q) := by
    rw [runRange_congr (p + 1) rest1 (b' := fun _ => false)]
    · by_cases hp2 : p % 2 = 0
      · have hrem : remStep p = {f0} := by simp [remStep, hp2]
        rw [hrem]
        have hmid' : midPair i p q = parSeq (p + 1) rest1 f2 f1 := by
          simp [midPair, hp2, rest1]
        rw [hmid']
        have hres := runRange_false (p + 1) rest1 {f0}
          (parSeq 0 p f0 f1 ++ rowTwoStep p) f2 f1 take1_f0
        simpa [List.append_assoc] using hres
      · have hrem : remStep p = {f1} := by simp [remStep, hp2]
        rw [hrem]
        have hmid' : midPair i p q = parSeq (p + 1) rest1 f0 f3 := by
          simp [midPair, hp2, rest1]
        rw [hmid']
        have hres := runRange_false (p + 1) rest1 {f1}
          (parSeq 0 p f0 f1 ++ rowTwoStep p) f0 f3 take1_f1
        simpa [List.append_assoc] using hres
    · intro k hk
      have hkp : p + 1 + k ≠ p := by omega
      have hkq : p + 1 + k ≠ q := by
        have hk' : k < rest1 := hk
        dsimp [rest1] at hk'
        omega
      simp [beq_iff_eq, hkp, hkq]
  have hstepQ : runRange q 1 (fun j => (j == p) || (j == q))
        (remStep p, parSeq 0 p f0 f1 ++ rowTwoStep p ++ midPair i p q) =
      ({f0, f1}, parSeq 0 p f0 f1 ++ rowTwoStep p ++ midPair i p q ++ rowTwoStep q) := by
    have hb : ((q == p) || (q == q)) = true := by
      have hqp : ¬ q = p := by omega
      have hbeq : (q == p) = false := by simp [beq_iff_eq, hqp]
      simp [hbeq]
    rw [runRange_one_true q (fun j => (j == p) || (j == q)) hb]
    rw [trStep_true_after p q hpar]
  have hsuf : runRange (q + 1) rest2 (fun j => (j == p) || (j == q))
        ({f0, f1}, parSeq 0 p f0 f1 ++ rowTwoStep p ++ midPair i p q ++ rowTwoStep q) =
      ({f0, f1}, parSeq 0 p f0 f1 ++ rowTwoStep p ++ midPair i p q ++ rowTwoStep q ++
        afterPair i q) := by
    rw [runRange_congr (q + 1) rest2 (b' := fun _ => false)]
    · have hres := runRange_false (q + 1) rest2 {f0, f1}
        (parSeq 0 p f0 f1 ++ rowTwoStep p ++ midPair i p q ++ rowTwoStep q) f2 f3 take1_f01
      have hlast : afterPair i q = parSeq (q + 1) rest2 f2 f3 := by
        simp [afterPair, rest2]
      rw [hlast]
      simpa [List.append_assoc] using hres
    · intro k hk
      have hkp : q + 1 + k ≠ p := by omega
      have hkq : q + 1 + k ≠ q := by omega
      simp [beq_iff_eq, hkp, hkq]
  have hrun : runRange 0 i (fun j => (j == p) || (j == q)) (∅, []) =
      (({f0, f1} : Finset (Fin 4)), parSeq 0 p f0 f1 ++ rowTwoStep p ++ midPair i p q ++ rowTwoStep q ++
        afterPair i q) := by
    have hi : i = p + (1 + (rest1 + (1 + rest2))) := by
      dsimp [rest1, rest2]
      omega
    have hqeq : p + 1 + rest1 = q := by dsimp [rest1]; omega
    conv_lhs => rw [hi]
    rw [runRange_split 0 p (1 + (rest1 + (1 + rest2)))]
    simp only [Nat.zero_add]
    rw [hpre, runRange_split p 1 (rest1 + (1 + rest2)), hstepP,
      runRange_split (p + 1) rest1 (1 + rest2), hmid, hqeq,
      runRange_split q 1 rest2, hstepQ, hsuf]
  rw [trFWordMap_eq_runRange, hrun]
  simp only [hfilt]
  rw [show (4 - 2 : ℕ) = 2 by norm_num, trFiltered_f01_tail]


def niceWord (i q0 q1 : ℕ) : List (Fin 4) :=
  List.ofFn (fun k : Fin (i + 4) =>
    let kk := k.val
    if (kk - (if q0 ≤ kk then 1 else 0) - (if q1 ≤ kk then 1 else 0)) % 2 = 0 then
      if kk < q0 then f0 else f2
    else
      if kk < q1 then f1 else f3)

@[simp] theorem niceWord_length (i q0 q1 : ℕ) :
    (niceWord i q0 q1).length = i + 4 := by simp [niceWord]

theorem niceWord_getElem (i q0 q1 k : ℕ) (hk : k < i + 4) :
    (niceWord i q0 q1)[k]'(by simpa using hk) =
      let kk := k
      if (kk - (if q0 ≤ kk then 1 else 0) - (if q1 ≤ kk then 1 else 0)) % 2 = 0 then
        if kk < q0 then f0 else f2
      else
        if kk < q1 then f1 else f3 := by
  unfold niceWord
  rw [List.getElem_ofFn]

def goodCandidate (i q0 q1 : ℕ) : Prop :=
  1 ≤ q0 ∧ 1 ≤ q1 ∧ q0 ≤ i + 3 ∧ q1 ≤ i + 3 ∧
    ((q0 < q1 ∧ q0 % 2 = 1 ∧ q1 % 2 = 1) ∨
      (q1 < q0 ∧ q0 % 2 = 0 ∧ q1 % 2 = 0))


theorem trRow_even (i : ℕ) (hi : i % 2 = 0) : trRow i = [f0, f2, f1, f3] := by
  simp [trRow, hi]

theorem trRow_odd (i : ℕ) (hi : i % 2 ≠ 0) : trRow i = [f1, f3, f0, f2] := by
  have hi1 : i % 2 = 1 := by
    have := Nat.mod_two_eq_zero_or_one i
    omega
  simp [trRow, hi1]

theorem niceWord_zero_even (i : ℕ) (hi : i % 2 = 0) :
    niceWord i (i + 1) (i + 3) = parSeq 0 i f0 f1 ++ trRow i := by
  apply List.ext_getElem
  · simp [niceWord_length, parSeq_length, trRow_length]
  · intro k hk1 hk2
    have hk : k < i + 4 := by simpa [niceWord_length] using hk1
    rw [niceWord_getElem i (i + 1) (i + 3) k hk]
    by_cases hki : k < i
    · rw [List.getElem_append_left (by simpa [parSeq_length] using hki)]
      rw [parSeq_getElem 0 i f0 f1 k hki]
      have h1 : ¬ i + 1 ≤ k := by omega
      have h2 : ¬ i + 3 ≤ k := by omega
      have h3 : k < i + 1 := by omega
      have h4 : k < i + 3 := by omega
      simp [h1, h2, h3, h4]
    · have hle : (parSeq 0 i f0 f1).length ≤ k := by rw [parSeq_length]; omega
      rw [List.getElem_append_right hle]
      simp only [parSeq_length, trRow_even i hi]
      have hkcase : k = i ∨ k = i + 1 ∨ k = i + 2 ∨ k = i + 3 := by omega
      rcases hkcase with rfl | rfl | rfl | rfl
      · simp [hi, f0, f1, f2, f3]
      · simp [hi, f0, f1, f2, f3]
      · have ha : i + 1 ≤ i + 2 := by omega
        have hb : ¬ i + 3 ≤ i + 2 := by omega
        have hsub : i + 2 - (if i + 1 ≤ i + 2 then 1 else 0) -
            (if i + 3 ≤ i + 2 then 1 else 0) = i + 1 := by
          rw [if_pos ha, if_neg hb]; omega
        have hpar : (i + 1) % 2 = 1 := by omega
        simp [hsub, hpar, f0, f1, f2, f3]
      · have ha : i + 1 ≤ i + 3 := by omega
        have hb : i + 3 ≤ i + 3 := by omega
        have hsub : i + 3 - (if i + 1 ≤ i + 3 then 1 else 0) -
            (if i + 3 ≤ i + 3 then 1 else 0) = i + 1 := by
          rw [if_pos ha, if_pos hb]; omega
        have hpar : (i + 1) % 2 = 1 := by omega
        simp [hsub, hpar, f0, f1, f2, f3]

theorem niceWord_zero_odd (i : ℕ) (hi : i % 2 ≠ 0) :
    niceWord i (i + 3) (i + 1) = parSeq 0 i f0 f1 ++ trRow i := by
  have hi1 : i % 2 = 1 := by
    have h := Nat.mod_two_eq_zero_or_one i
    omega
  apply List.ext_getElem
  · simp [niceWord_length, parSeq_length, trRow_length]
  · intro k hk1 hk2
    have hk : k < i + 4 := by simpa [niceWord_length] using hk1
    rw [niceWord_getElem i (i + 3) (i + 1) k hk]
    by_cases hki : k < i
    · rw [List.getElem_append_left (by simpa [parSeq_length] using hki)]
      rw [parSeq_getElem 0 i f0 f1 k hki]
      have h1 : ¬ i + 3 ≤ k := by omega
      have h2 : ¬ i + 1 ≤ k := by omega
      have h3 : k < i + 3 := by omega
      have h4 : k < i + 1 := by omega
      simp [h1, h2, h3, h4]
    · have hle : (parSeq 0 i f0 f1).length ≤ k := by rw [parSeq_length]; omega
      rw [List.getElem_append_right hle]
      simp only [parSeq_length, trRow_odd i hi]
      have hkcase : k = i ∨ k = i + 1 ∨ k = i + 2 ∨ k = i + 3 := by omega
      rcases hkcase with rfl | rfl | rfl | rfl
      · simp [hi1, f0, f1, f2, f3]
      · have ha : ¬ i + 3 ≤ i + 1 := by omega
        have hb : i + 1 ≤ i + 1 := by omega
        have hsub : i + 1 - (if i + 3 ≤ i + 1 then 1 else 0) -
            (if i + 1 ≤ i + 1 then 1 else 0) = i := by
          rw [if_neg ha, if_pos hb]; omega
        have hpar : i % 2 = 1 := by omega
        simp [hsub, hpar, f0, f1, f2, f3]
      · have ha : ¬ i + 3 ≤ i + 2 := by omega
        have hb : i + 1 ≤ i + 2 := by omega
        have hsub : i + 2 - (if i + 3 ≤ i + 2 then 1 else 0) -
            (if i + 1 ≤ i + 2 then 1 else 0) = i + 1 := by
          rw [if_neg ha, if_pos hb]; omega
        have hpar : (i + 1) % 2 = 0 := by omega
        simp [hsub, hpar, f0, f1, f2, f3]
      · have ha : i + 3 ≤ i + 3 := by omega
        have hb : i + 1 ≤ i + 3 := by omega
        have hsub : i + 3 - (if i + 3 ≤ i + 3 then 1 else 0) -
            (if i + 1 ≤ i + 3 then 1 else 0) = i + 1 := by
          rw [if_pos ha, if_pos hb]; omega
        have hpar : (i + 1) % 2 = 0 := by omega
        simp [hsub, hpar, f0, f1, f2, f3]


@[simp] theorem rowTwoStep_length (j : ℕ) : (rowTwoStep j).length = 2 := by
  unfold rowTwoStep; split_ifs <;> simp

@[simp] theorem midSingle_length (i p : ℕ) : (midSingle i p).length = i - (p + 1) := by
  unfold midSingle; split_ifs <;> simp

@[simp] theorem tailSingle_length (i p : ℕ) : (tailSingle i p).length = 3 := by
  unfold tailSingle; split_ifs <;> simp

@[simp] theorem tailPair_length (i : ℕ) : (tailPair i).length = 2 := by
  unfold tailPair; split_ifs <;> simp

@[simp] theorem midPair_length (i p q : ℕ) : (midPair i p q).length = q - (p + 1) := by
  unfold midPair; split_ifs <;> simp

@[simp] theorem afterPair_length (i q : ℕ) : (afterPair i q).length = i - (q + 1) := by
  unfold afterPair; simp

theorem rowTwoStep_get0_even (p : ℕ) (hp2 : p % 2 = 0) :
    (rowTwoStep p)[0]'(by simp) = f0 := by simp [rowTwoStep, hp2]

theorem rowTwoStep_get1_even (p : ℕ) (hp2 : p % 2 = 0) :
    (rowTwoStep p)[1]'(by simp) = f2 := by simp [rowTwoStep, hp2]

theorem rowTwoStep_get0_odd (p : ℕ) (hp2 : p % 2 ≠ 0) :
    (rowTwoStep p)[0]'(by simp) = f1 := by
  have hp1 : p % 2 = 1 := by
    have h := Nat.mod_two_eq_zero_or_one p; omega
  simp [rowTwoStep, hp1]

theorem rowTwoStep_get1_odd (p : ℕ) (hp2 : p % 2 ≠ 0) :
    (rowTwoStep p)[1]'(by simp) = f3 := by
  have hp1 : p % 2 = 1 := by
    have h := Nat.mod_two_eq_zero_or_one p; omega
  simp [rowTwoStep, hp1]

private theorem mod2_add_one_of_zero (i : ℕ) (h : i % 2 = 0) : (i + 1) % 2 = 1 := by
  rw [Nat.add_mod]; simp [h]

private theorem mod2_add_one_of_one (i : ℕ) (h : i % 2 = 1) : (i + 1) % 2 = 0 := by
  rw [Nat.add_mod]; simp [h]

theorem niceWord_single_even_even (i p : ℕ) (hp : p < i) (hp2 : p % 2 = 0) (hi2 : i % 2 = 0) :
    niceWord i (p + 1) (i + 3) =
      (((parSeq 0 p f0 f1 ++ rowTwoStep p) ++ midSingle i p) ++ tailSingle i p) := by
  simp only [midSingle, tailSingle, rowTwoStep, if_pos hp2, if_pos hi2]
  apply List.ext_getElem
  · simp only [niceWord_length, List.length_append, List.length_cons, List.length_nil, parSeq_length]
    omega
  · intro k hk1 hk2
    have hk : k < i + 4 := by simpa [niceWord_length] using hk1
    rw [niceWord_getElem i (p + 1) (i + 3) k hk]
    by_cases hkp : k < p
    · have h1 : k < (((parSeq 0 p f0 f1 ++ [f0, f2]) ++
          parSeq (p + 1) (i - (p + 1)) f2 f1)).length := by
        simp [parSeq_length]; omega
      have h2 : k < (parSeq 0 p f0 f1 ++ [f0, f2]).length := by
        simp [parSeq_length]; omega
      have h3 : k < (parSeq 0 p f0 f1).length := by simp [parSeq_length, hkp]
      rw [List.getElem_append_left h1, List.getElem_append_left h2,
        List.getElem_append_left h3]
      rw [parSeq_getElem 0 p f0 f1 k hkp]
      have ha : ¬ p + 1 ≤ k := by omega
      have hb : ¬ i + 3 ≤ k := by omega
      have hc : k < p + 1 := by omega
      have hd : k < i + 3 := by omega
      simp [ha, hb, hc, hd]
    · by_cases hkp1 : k = p
      · subst k
        have h1 : p < (((parSeq 0 p f0 f1 ++ [f0, f2]) ++
            parSeq (p + 1) (i - (p + 1)) f2 f1)).length := by
          simp [parSeq_length]
        have h2 : p < (parSeq 0 p f0 f1 ++ [f0, f2]).length := by
          simp [parSeq_length]
        rw [List.getElem_append_left h1, List.getElem_append_left h2]
        rw [List.getElem_append_right (by simp [parSeq_length])]
        simp only [parSeq_length]
        simp only [show p - p = 0 by omega]
        have hq0 : ¬ p + 1 ≤ p := by omega
        have hq1 : ¬ i + 3 ≤ p := by omega
        have hlt : p < p + 1 := by omega
        simp [hq0, hq1, hlt, hp2, hi2, f0, f1, f2, f3]
      · by_cases hkp2 : k = p + 1
        · subst k
          have h1 : p + 1 < (((parSeq 0 p f0 f1 ++ [f0, f2]) ++
              parSeq (p + 1) (i - (p + 1)) f2 f1)).length := by
            simp [parSeq_length]
          have h2 : p + 1 < (parSeq 0 p f0 f1 ++ [f0, f2]).length := by
            simp [parSeq_length]
          rw [List.getElem_append_left h1, List.getElem_append_left h2]
          rw [List.getElem_append_right (by simp [parSeq_length])]
          simp only [parSeq_length]
          simp only [show p + 1 - p = 1 by omega]
          have hsub : p + 1 - (if p + 1 ≤ p + 1 then 1 else 0) -
              (if i + 3 ≤ p + 1 then 1 else 0) = p := by
            rw [if_pos (by omega), if_neg (by omega)]; omega
          have hq1 : ¬ i + 3 ≤ p + 1 := by omega
          have hq0le : p + 1 ≤ p + 1 := by omega
          have hnlt : ¬ p + 1 < p + 1 := by omega
          simp [hsub, hq1, hq0le, hnlt, hp2, f0, f1, f2, f3]
        · by_cases hkmid : k < i + 1
          · have hkpge : p + 2 ≤ k := by omega
            have h1 : k < (((parSeq 0 p f0 f1 ++ [f0, f2]) ++
                parSeq (p + 1) (i - (p + 1)) f2 f1)).length := by
              simp [parSeq_length]; omega
            have h2 : (parSeq 0 p f0 f1 ++ [f0, f2]).length ≤ k := by
              simp [parSeq_length]; omega
            rw [List.getElem_append_left h1, List.getElem_append_right h2]
            simp only [List.length_append, List.length_cons, List.length_nil,
              parSeq_length]
            have hsub0 : k - (p + 2) = k - (p + 2) := rfl
            -- rewrite index arithmetic in parSeq_getElem
            have hidx : k - (p + 2) < i - (p + 1) := by omega
            rw [parSeq_getElem (p + 1) (i - (p + 1)) f2 f1 (k - (p + 2)) hidx]
            have hsub : (p + 1) + (k - (p + 2)) = k - 1 := by omega
            simp only [hsub]
            have ha : p + 1 ≤ k := by omega
            have hb : ¬ i + 3 ≤ k := by omega
            have hq0 : ¬ k < p + 1 := by omega
            have hq1 : k < i + 3 := by omega
            by_cases hkpar : (k - 1) % 2 = 0
            · have hkmod : k % 2 = 1 := by omega
              simp [ha, hb, hq0, hq1, hkpar, hkmod, f0, f1, f2, f3]
            · have hkpar1 : (k - 1) % 2 = 1 := by
                have h := Nat.mod_two_eq_zero_or_one (k - 1); omega
              have hkmod : k % 2 = 0 := by omega
              simp [ha, hb, hq0, hq1, hkpar, hkpar1, hkmod, f0, f1, f2, f3]
          · have hge : i + 1 ≤ k := by omega
            have h1 : (((parSeq 0 p f0 f1 ++ [f0, f2]) ++
                parSeq (p + 1) (i - (p + 1)) f2 f1)).length ≤ k := by
              simp [parSeq_length]; omega
            rw [List.getElem_append_right h1]
            simp only [List.length_append, List.length_cons, List.length_nil,
              parSeq_length]
            have hoff : k - (p + 2 + (i - (p + 1))) = k - (i + 1) := by omega
            simp only [hoff]
            have hkcase : k = i + 1 ∨ k = i + 2 ∨ k = i + 3 := by omega
            rcases hkcase with rfl | rfl | rfl
            · have hp1le : p + 1 ≤ i + 1 := by omega
              have hq1le : ¬ i + 3 ≤ i + 1 := by omega
              have hltq0 : ¬ i + 1 < p + 1 := by omega
              have hltq1 : i + 1 < i + 3 := by omega
              have hpar : (i + 1 - (if p + 1 ≤ i + 1 then 1 else 0) -
                  (if i + 3 ≤ i + 1 then 1 else 0)) % 2 = 0 := by
                rw [if_pos hp1le, if_neg hq1le]; simpa using hi2
              simp [hpar, hi2, hp1le, hq1le, hltq0, hltq1, f0, f1, f2, f3]
            · have hp1le : p + 1 ≤ i + 2 := by omega
              have hq1le : ¬ i + 3 ≤ i + 2 := by omega
              have hltq0 : ¬ i + 2 < p + 1 := by omega
              have hltq1 : i + 2 < i + 3 := by omega
              have hpar : (i + 2 - (if p + 1 ≤ i + 2 then 1 else 0) -
                  (if i + 3 ≤ i + 2 then 1 else 0)) % 2 = 1 := by
                rw [if_pos hp1le, if_neg hq1le]
                have hthis : (i + 2 - 1 - 0) = i + 1 := by omega
                rw [hthis]
                exact mod2_add_one_of_zero i hi2
              have hi1 : (i + 1) % 2 = 1 := mod2_add_one_of_zero i hi2
              simp [hpar, hi1, hp1le, hq1le, hltq0, hltq1, f0, f1, f2, f3]
            · have hp1le : p + 1 ≤ i + 3 := by omega
              have hq1le : i + 3 ≤ i + 3 := by omega
              have hltq0 : ¬ i + 3 < p + 1 := by omega
              have hltq1 : ¬ i + 3 < i + 3 := by omega
              have hpar : (i + 3 - (if p + 1 ≤ i + 3 then 1 else 0) -
                  (if i + 3 ≤ i + 3 then 1 else 0)) % 2 = 1 := by
                rw [if_pos hp1le, if_pos hq1le]
                have hthis : (i + 3 - 1 - 1) = i + 1 := by omega
                rw [hthis]
                exact mod2_add_one_of_zero i hi2
              have hi1 : (i + 1) % 2 = 1 := mod2_add_one_of_zero i hi2
              simp [hpar, hi1, hp1le, hq1le, hltq0, hltq1, f0, f1, f2, f3]


/-- Bundled word-structure statement: every good table-reduction bit string
maps to the canonical `niceWord` determined by its two non-change cut positions. -/
structure WordBundle : Prop where
  goodWord : ∀ (i : ℕ) (bits : List Bool), bits ∈ trFGoodBits i →
    ∃ q0 q1, goodCandidate i q0 q1 ∧ trFWord bits = niceWord i q0 q1

end HopfInvariantOne.Specs.CartanWordTools
