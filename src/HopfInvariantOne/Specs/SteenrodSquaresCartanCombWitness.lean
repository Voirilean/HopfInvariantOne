import HopfInvariantOne.Specs.SteenrodSquaresCartanComb

/-!
# Explicit word action model for the combinatorial Cartan witness

Shared definitions for splitting the combinatorial core of the cochain-level
Cartan formula (Medina-Mardones, arXiv:1907.12113, Theorem 10 and Appendix A).
-/

namespace HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness

open scoped BigOperators
open HopfInvariantOne.Specs.SteenrodSquares.CartanComb

abbrev f0 : Fin 4 := ⟨0, by decide⟩
abbrev f1 : Fin 4 := ⟨1, by decide⟩
abbrev f2 : Fin 4 := ⟨2, by decide⟩
abbrev f3 : Fin 4 := ⟨3, by decide⟩

/-- Concatenate `k` copies of a list. -/
def listPow (l : List (Fin 4)) : ℕ → List (Fin 4)
  | 0 => []
  | k + 1 => listPow l k ++ l

/-- The set of vertices in the `j`-th interval of a cut vector `t`. -/
noncomputable def cutInterval {L N : ℕ} (t : Fin (L + 1) → Fin N) (j : Fin L) :
    Finset (Fin N) :=
  Finset.univ.filter (fun x : Fin N => t (Fin.castSucc j) ≤ x ∧ x ≤ t (Fin.succ j))

/-- Union of all intervals of a cut vector carrying the label `l`. -/
noncomputable def wordUnion (s : List (Fin 4)) {N : ℕ}
    (t : Fin (s.length + 1) → Fin N) (l : Fin 4) : Finset (Fin N) :=
  Finset.univ.filter (fun x : Fin N =>
    ∃ j : Fin s.length, s.get j = l ∧ t (Fin.castSucc j) ≤ x ∧ x ≤ t (Fin.succ j))

/-- Action of a word `s : List (Fin 4)` (a surjection in the surjection operad
after quotient) on a pair of coefficient functions for labels `0,1` (first
argument) and `2,3` (second argument), on the simplex with vertex set `Fin N`,
with degree guards `p` and `q`. -/
noncomputable def wordAction (s : List (Fin 4)) (p q N : ℕ)
    (a b : Finset (Fin N) → ZMod 2) : ZMod 2 := by
  classical
  exact ∑ t : Fin (s.length + 1) → Fin N,
    if hN : 0 < N then
      if (Monotone t ∧
          t ⟨0, Nat.succ_pos s.length⟩ = ⟨0, hN⟩ ∧
          t ⟨s.length, Nat.lt_succ_self s.length⟩ =
            ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ∧
          (∀ j j' : Fin s.length, j ≠ j' → s.get j = s.get j' →
            Disjoint (cutInterval t j) (cutInterval t j')) ∧
          (wordUnion s t f0).card = p + 1 ∧
          (wordUnion s t f1).card = p + 1 ∧
          (wordUnion s t f2).card = q + 1 ∧
          (wordUnion s t f3).card = q + 1)
      then a (wordUnion s t f0) * a (wordUnion s t f1) *
            b (wordUnion s t f2) * b (wordUnion s t f3)
      else 0
    else 0

/-- Boundary of a word in the surjection operad: sum over all one-letter deletions. -/
def wordBoundary (s : List (Fin 4)) : List (List (Fin 4)) :=
  (List.range s.length).map (fun k => s.take k ++ s.drop (k + 1))

/-- Action of the boundary of a word. -/
noncomputable def boundaryAction (s : List (Fin 4)) (p q N : ℕ)
    (a b : Finset (Fin N) → ZMod 2) : ZMod 2 :=
  ((wordBoundary s).map (fun t => wordAction t p q N a b)).sum

/-- New words appearing at step `i` in the explicit table-reduction family. -/
def newWords (i : ℕ) : List (List (Fin 4)) :=
  if i % 2 = 0 then
    let r := i / 2
    (List.range (r + 1)).map (fun a =>
      listPow [f0, f1] a ++ [f0, f2] ++
        listPow [f1, f2] (r - a + 1) ++ [f3])
  else
    let r := i / 2
    (List.range (r + 1)).map (fun a =>
      listPow [f0, f1] (a + 1) ++
        listPow [f3, f0] (r - a + 1) ++ [f3, f2])

/-- Explicit table-reduction word family `zWords i = TR(H1 + H2)(x̃_i)`
(Medina-Mardones, arXiv:1907.12113, Appendix A). -/
def zWords : ℕ → List (List (Fin 4))
  | 0 => newWords 0
  | k + 1 =>
      (zWords k).map (fun w => w ++ [if (k + 1) % 2 = 1 then f2 else f3]) ++ newWords (k + 1)

/-- The surjection boundary of the word action of `s` equals the word action
of the surjection boundary of `s`, on cocycle data (Leibniz rule for the
Sur-algebra action on normalized cochains, MM arXiv:1907.12113, §4.3). -/
def WordCoboundaryStatement : Prop :=
  ∀ (s : List (Fin 4)) (p q N : ℕ)
    (a b : Finset (Fin (N + 1)) → ZMod 2),
    IsCocycleData p (N + 1) a →
    IsCocycleData q (N + 1) b →
    (∑ v : Fin (N + 1),
        wordAction s p q N (restrictData v a) (restrictData v b))
      = boundaryAction s p q (N + 1) a b

/-- Explicit combinatorial Cartan identity for the table-reduction word family
`zWords (p + q - K)` (MM arXiv:1907.12113, Theorem 10 and Appendix A). -/
def BoundaryWitnessStatement : Prop :=
  ∀ (p q K : ℕ) (hK : K ≤ p + q) (hpos : 0 < p + q + K)
    (a b : Finset (Fin (p + q + K + 1)) → ZMod 2),
    IsCocycleData p (p + q + K + 1) a →
    IsCocycleData q (p + q + K + 1) b →
    ((zWords (p + q - K)).map
        (fun s => boundaryAction s p q (p + q + K + 1) a b)).sum
      = cartanDefectComb p q K hK a b

end HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
