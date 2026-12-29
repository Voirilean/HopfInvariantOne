import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReduction
import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitnessAux
import Mathlib.Data.Finset.Sort

open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableExpansion

namespace HopfInvariantOne.Specs.SteenrodSquares.CartanTableReductionSurj

abbrev NN (p q K : ℕ) : ℕ := p + q + K + 1
abbrev DD (p q K : ℕ) : ℕ := p + q - K

noncomputable def interFaces (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    Finset (Fin (NN p q K)) :=
  Q.1 ∩ Q.2.1

noncomputable def interEmb (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    Fin (DD p q K + 1) ↪o Fin (NN p q K) :=
  if h : (interFaces p q K Q).card = DD p q K + 1 then
    (interFaces p q K Q).orderEmbOfFin h
  else
    Fin.castLEOrderEmb (by simp only [NN, DD]; omega)

noncomputable def bnd (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (s : Fin (DD p q K + 3)) : Fin (NN p q K) :=
  if _hs : s.val = 0 then ⟨0, by simp only [NN]; omega⟩
  else if hs2 : s.val < DD p q K + 2 then
    interEmb p q K Q ⟨s.val - 1, by omega⟩
  else ⟨NN p q K - 1, by simp only [NN]; omega⟩

noncomputable def blockStart (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (t : Fin (DD p q K + 2)) : Fin (NN p q K) :=
  bnd p q K Q ⟨t.val, by omega⟩

noncomputable def blockEnd (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (t : Fin (DD p q K + 2)) : Fin (NN p q K) :=
  bnd p q K Q ⟨t.val + 1, by omega⟩

noncomputable def firstSplit (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    Fin (NN p q K) :=
  if h : ∃ x : Fin (NN p q K), x ∈ Q.2.2.1 ∩ Q.2.2.2.2.1 then h.choose
  else ⟨0, by simp only [NN]; omega⟩

noncomputable def secondSplit (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    Fin (NN p q K) :=
  if h : ∃ x : Fin (NN p q K), x ∈ Q.2.2.2.1 ∩ Q.2.2.2.2.2 then h.choose
  else ⟨0, by simp only [NN]; omega⟩

noncomputable def splitBlock0 (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    Fin (DD p q K + 2) :=
  if h : ∃ t : Fin (DD p q K + 2),
      t.val % 2 = 0 ∧ blockStart p q K Q t ≤ firstSplit p q K Q ∧
        firstSplit p q K Q ≤ blockEnd p q K Q t then h.choose
  else ⟨0, by omega⟩

noncomputable def splitBlock1 (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    Fin (DD p q K + 2) :=
  if h : ∃ t : Fin (DD p q K + 2),
      t.val % 2 = 1 ∧ blockStart p q K Q t ≤ secondSplit p q K Q ∧
        secondSplit p q K Q ≤ blockEnd p q K Q t then h.choose
  else ⟨1, by omega⟩

noncomputable def bits (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) : List Bool :=
  List.ofFn (fun j : Fin (DD p q K) =>
    decide (j.val = (splitBlock0 p q K Q).val ∨ j.val = (splitBlock1 p q K Q).val))

noncomputable def candWord (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) : List (Fin 4) :=
  trFWord (bits p q K Q)

noncomputable def blockLetters (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (t : Fin (DD p q K + 2)) : List (Fin 4) :=
  if t.val % 2 = 0 then
    if t.val < (splitBlock0 p q K Q).val then [f0]
    else if t.val = (splitBlock0 p q K Q).val then [f0, f2]
    else [f2]
  else
    if t.val < (splitBlock1 p q K Q).val then [f1]
    else if t.val = (splitBlock1 p q K Q).val then [f1, f3]
    else [f3]

noncomputable def blockWord (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) : List (Fin 4) :=
  (List.finRange (DD p q K + 2)).flatMap (fun t => blockLetters p q K Q t)

noncomputable def blockPos (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) (t : ℕ) : ℕ :=
  t + (if (splitBlock0 p q K Q).val < t then 1 else 0) +
    (if (splitBlock1 p q K Q).val < t then 1 else 0)

lemma trFGoodBits_length_pos (i : ℕ) : 0 < (trFGoodBits i).length := by
  simp [trFGoodBits]

lemma trFWords_length_pos (i : ℕ) : 0 < (trFWords i).length := by
  unfold trFWords
  rw [List.length_map]
  exact trFGoodBits_length_pos i

noncomputable def wordIdx (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    Fin (trFWords (DD p q K)).length :=
  if h : ∃ j : Fin (trFWords (DD p q K)).length,
      (trFWords (DD p q K)).get j = candWord p q K Q then h.choose
  else ⟨0, trFWords_length_pos (DD p q K)⟩

noncomputable def candCutVal (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) (k : ℕ) :
    Fin (NN p q K) :=
  if h : ∃ t : Fin (DD p q K + 2), k = blockPos p q K Q t.val then
    bnd p q K Q ⟨h.choose.val, by omega⟩
  else if k = blockPos p q K Q (splitBlock0 p q K Q).val + 1 then
    firstSplit p q K Q
  else if k = blockPos p q K Q (splitBlock1 p q K Q).val + 1 then
    secondSplit p q K Q
  else if k = blockPos p q K Q (DD p q K + 2) then
    ⟨NN p q K - 1, by simp only [NN]; omega⟩
  else ⟨0, by simp only [NN]; omega⟩

noncomputable def tableCutCand (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    Fin ((tableRedWord p q K (wordIdx p q K Q)).length + 1) → Fin (NN p q K) :=
  fun j => candCutVal p q K Q j.val

structure SurjStructure (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) : Prop where
  card_inter : (interFaces p q K Q).card = DD p q K + 1
  first_mem : firstSplit p q K Q ∈ Q.1
  second_mem : secondSplit p q K Q ∈ Q.2.1
  mem_U : ∀ x : Fin (NN p q K),
    x ∈ Q.1 ↔ x ∈ interFaces p q K Q ∨
      Even ((interFaces p q K Q).filter (fun y => y < x)).card
  mem_V : ∀ x : Fin (NN p q K),
    x ∈ Q.2.1 ↔ x ∈ interFaces p q K Q ∨
      Odd ((interFaces p q K Q).filter (fun y => y < x)).card
  mem_A0 : ∀ x : Fin (NN p q K), x ∈ Q.2.2.1 ↔ x ∈ Q.1 ∧ x ≤ firstSplit p q K Q
  mem_B0 : ∀ x : Fin (NN p q K),
    x ∈ Q.2.2.2.2.1 ↔ x ∈ Q.1 ∧ firstSplit p q K Q ≤ x
  mem_A1 : ∀ x : Fin (NN p q K), x ∈ Q.2.2.2.1 ↔ x ∈ Q.2.1 ∧ x ≤ secondSplit p q K Q
  mem_B1 : ∀ x : Fin (NN p q K),
    x ∈ Q.2.2.2.2.2 ↔ x ∈ Q.2.1 ∧ secondSplit p q K Q ≤ x
  inter_A0B0 : Q.2.2.1 ∩ Q.2.2.2.2.1 = {firstSplit p q K Q}
  inter_A1B1 : Q.2.2.2.1 ∩ Q.2.2.2.2.2 = {secondSplit p q K Q}
  union_A0B0 : Q.2.2.1 ∪ Q.2.2.2.2.1 = Q.1
  union_A1B1 : Q.2.2.2.1 ∪ Q.2.2.2.2.2 = Q.2.1
  card_U : Q.1.card = p + q + 1
  card_V : Q.2.1.card = p + q + 1
  card_A0 : Q.2.2.1.card = p + 1
  card_A1 : Q.2.2.2.1.card = p + 1
  card_B0 : Q.2.2.2.2.1.card = q + 1
  card_B1 : Q.2.2.2.2.2.card = q + 1

structure SurjBlock (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) : Prop where
  s0_par : (splitBlock0 p q K Q).val % 2 = 0
  s1_par : (splitBlock1 p q K Q).val % 2 = 1
  s0_mem : blockStart p q K Q (splitBlock0 p q K Q) ≤ firstSplit p q K Q ∧
    firstSplit p q K Q ≤ blockEnd p q K Q (splitBlock0 p q K Q)
  s1_mem : blockStart p q K Q (splitBlock1 p q K Q) ≤ secondSplit p q K Q ∧
    secondSplit p q K Q ≤ blockEnd p q K Q (splitBlock1 p q K Q)
  bits_good : bits p q K Q ∈ trFGoodBits (DD p q K)
  wordIdx_get : tableRedWord p q K (wordIdx p q K Q) = candWord p q K Q
  candWord_len : (candWord p q K Q).length = DD p q K + 4

structure SurjWord (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) : Prop where
  bnd_mono : Monotone (bnd p q K Q)
  blockLetters_len : ∀ t : Fin (DD p q K + 2),
    (blockLetters p q K Q t).length =
      1 + (if t = splitBlock0 p q K Q then 1 else 0) +
        (if t = splitBlock1 p q K Q then 1 else 0)
  blockWord_eq : candWord p q K Q = blockWord p q K Q
  block_get : ∀ (t : Fin (DD p q K + 2)) (r : Fin (blockLetters p q K Q t).length),
    (candWord p q K Q).get? (blockPos p q K Q t.val + r.val) =
      (blockLetters p q K Q t).get? r.val
  cut_blockStart : ∀ t : Fin (DD p q K + 2),
    candCutVal p q K Q (blockPos p q K Q t.val) = blockStart p q K Q t
  cut_s0 : candCutVal p q K Q (blockPos p q K Q (splitBlock0 p q K Q).val + 1) =
    firstSplit p q K Q
  cut_s1 : candCutVal p q K Q (blockPos p q K Q (splitBlock1 p q K Q).val + 1) =
    secondSplit p q K Q
  cut_last : candCutVal p q K Q (DD p q K + 4) =
    blockEnd p q K Q ⟨DD p q K + 1, by omega⟩

def CutValidClaim (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) : Prop :=
  tableRedCutValid p q (NN p q K) (tableRedWord p q K (wordIdx p q K Q)) (tableCutCand p q K Q)

def FacesClaim (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) : Prop :=
  wordUnion (tableRedWord p q K (wordIdx p q K Q)) (tableCutCand p q K Q) f0 = Q.2.2.1 ∧
  wordUnion (tableRedWord p q K (wordIdx p q K Q)) (tableCutCand p q K Q) f1 = Q.2.2.2.1 ∧
  wordUnion (tableRedWord p q K (wordIdx p q K Q)) (tableCutCand p q K Q) f2 = Q.2.2.2.2.1 ∧
  wordUnion (tableRedWord p q K (wordIdx p q K Q)) (tableCutCand p q K Q) f3 = Q.2.2.2.2.2 ∧
  (wordUnion (tableRedWord p q K (wordIdx p q K Q)) (tableCutCand p q K Q) f0 ∪
      wordUnion (tableRedWord p q K (wordIdx p q K Q)) (tableCutCand p q K Q) f2) = Q.1 ∧
  (wordUnion (tableRedWord p q K (wordIdx p q K Q)) (tableCutCand p q K Q) f1 ∪
      wordUnion (tableRedWord p q K (wordIdx p q K Q)) (tableCutCand p q K Q) f3) = Q.2.1

end HopfInvariantOne.Specs.SteenrodSquares.CartanTableReductionSurj
