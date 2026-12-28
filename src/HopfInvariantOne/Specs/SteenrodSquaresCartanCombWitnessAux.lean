import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitness

/-!
# Auxiliary definitions for the explicit table-reduction Cartan witness

These definitions split the proof of
`HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness.BoundaryWitnessStatement`
(Medina-Mardones, arXiv:1907.12113, Theorem 10 and Appendix A) into three
independent statements: a word-boundary decomposition and the evaluation of
the two table-reduction parts, following Lemmas 4, 11 and 13 of the paper.
-/

namespace HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux

open scoped BigOperators
open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness

/-- The alternating word on two letters `c₀, c₁` of length `d + 2`. -/
def altPair (c₀ c₁ : Fin 4) (d : ℕ) : List (Fin 4) :=
  (List.range (d + 2)).map (fun j => if j % 2 = 0 then c₀ else c₁)

/-- The alternating word `0101...` of length `d + 2`. -/
def alt01 (d : ℕ) : List (Fin 4) := altPair f0 f1 d

/-- The alternating word `2323...` of length `d + 2`. -/
def alt23 (d : ℕ) : List (Fin 4) := altPair f2 f3 d

/-- Concatenations of the two alternating words, summing to `i + 4` letters. -/
def concatWords (i : ℕ) : List (List (Fin 4)) :=
  (List.range (i + 1)).map (fun d => alt01 d ++ alt23 (i - d))

/-- Evaluation of the sum over concatenated alternating words. -/
noncomputable def concatSum (p q K : ℕ)
    (a b : Finset (Fin (p + q + K + 1)) → ZMod 2) : ZMod 2 :=
  ((concatWords (p + q - K)).map
    (fun s => wordAction s p q (p + q + K + 1) a b)).sum

/-- The two rows of the table of `(23)F(x̃_i)` (in `0`-based labels):
`(23) = 0213` and `(23)f((12)) = 1302`. -/
def trRow (j : ℕ) : List (Fin 4) :=
  if j % 2 = 0 then [f0, f2, f1, f3] else [f1, f3, f0, f2]

/-- Entries of the row `j` that have not been removed yet. -/
def trFiltered (j : ℕ) (removed : Finset (Fin 4)) : List (Fin 4) :=
  (trRow j).filter (fun x => x ∉ removed)

/-- One table-reduction step: the bit `true` takes two letters and removes
the first of them, the bit `false` takes one letter. -/
def trStep (j : ℕ) (removed : Finset (Fin 4)) (acc : List (Fin 4)) (b : Bool) :
    Finset (Fin 4) × List (Fin 4) :=
  let f := trFiltered j removed
  if b then
    (removed ∪ (f.take 1).toFinset, acc ++ f.take 2)
  else
    (removed, acc ++ f.take 1)

/-- Table-reduction word attached to a bit string (the first `i` blocks have
length `1 + bit`, the last row absorbs the remaining letters). -/
def trFWord (bits : List Bool) : List (Fin 4) :=
  let i := bits.length
  let st := ((List.range i).zip bits).foldl
    (fun (st : Finset (Fin 4) × List (Fin 4)) (jb : ℕ × Bool) =>
      trStep jb.1 st.1 st.2 jb.2) (∅, [])
  let f := trFiltered i st.1
  st.2 ++ f.take (4 - (bits.filter (fun b => b)).length)

/-- Bit strings giving nondegenerate table-reduction words: at most two
`true` entries, and two `true` entries at positions of opposite parity. -/
def trFGoodBits (i : ℕ) : List (List Bool) :=
  let zero := List.replicate i false
  let singles := (List.range i).map (fun p : ℕ =>
    (List.range i).map (fun j : ℕ => j == p))
  let pairs := (List.range i).flatMap (fun p : ℕ =>
    (List.range i).filterMap (fun q : ℕ =>
      if p < q ∧ (p + q) % 2 = 1 then
        some ((List.range i).map (fun j : ℕ => j == p || j == q))
      else none))
  zero :: (singles ++ pairs)

/-- The words of the table reduction of `(23)F(x̃_i)`. -/
def trFWords (i : ℕ) : List (List (Fin 4)) :=
  (trFGoodBits i).map trFWord

/-- Evaluation of the sum over the table-reduction words. -/
noncomputable def trFSum (p q K : ℕ)
    (a b : Finset (Fin (p + q + K + 1)) → ZMod 2) : ZMod 2 :=
  ((trFWords (p + q - K)).map
    (fun s => wordAction s p q (p + q + K + 1) a b)).sum

/-- First summand of `cartanDefectComb`: the outer `cupIComb` applied to the
cup product `a ⌣ b`. -/
noncomputable def cartanTerm1 (p q K : ℕ)
    (a b : Finset (Fin (p + q + K + 1)) → ZMod 2) : ZMod 2 := by
  classical
  exact cupIComb (p + q - K) (p + q) (p + q)
    (fun A => cupIComb 0 p q a b A) (fun A => cupIComb 0 p q a b A) Finset.univ

/-- Second summand of `cartanDefectComb`: the sum over the cuts of the
front/back faces. -/
noncomputable def cartanTerm2 (p q K : ℕ)
    (a b : Finset (Fin (p + q + K + 1)) → ZMod 2) : ZMod 2 := by
  classical
  exact ∑ t ∈ Finset.range (K + 1),
    if ht : t ≤ p ∧ K - t ≤ q then
      cupIComb (p - t) p p a a
          (Finset.univ.filter (fun x : Fin (p + q + K + 1) => x.val ≤ p + t)) *
        cupIComb (q - (K - t)) q q b b
          (Finset.univ.filter (fun x : Fin (p + q + K + 1) => p + t ≤ x.val))
    else 0

/-- Decomposition of the Cartan defect into its two summands. -/
theorem cartanDefectComb_eq_terms (p q K : ℕ) (hK : K ≤ p + q)
    (a b : Finset (Fin (p + q + K + 1)) → ZMod 2) :
    cartanDefectComb p q K hK a b = cartanTerm1 p q K a b + cartanTerm2 p q K a b := by
  rfl

end HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux
