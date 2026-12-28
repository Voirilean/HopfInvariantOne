import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitnessAux
import HopfInvariantOne.Specs.SteenrodSquaresCartanTableExpansion

/-! Shared finite-data interface for reindexing the table-reduction word sum. -/
namespace HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction

open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableExpansion

/-- The word at a specified occurrence in the table-reduction list.  The index,
rather than membership in the list, preserves multiplicities in the sum. -/
def tableRedWord (p q K : ℕ)
    (j : Fin (trFWords (p + q - K)).length) : List (Fin 4) :=
  (trFWords (p + q - K)).get j

/-- The cut-vector side conditions occurring in `wordAction`. -/
def tableRedCutValid (p q N : ℕ) (s : List (Fin 4))
    (t : Fin (s.length + 1) → Fin N) : Prop :=
  Monotone t ∧
  (t ⟨0, by omega⟩).val = 0 ∧
  (t ⟨s.length, by omega⟩).val = N - 1 ∧
  (∀ j j' : Fin s.length, j ≠ j' → s.get j = s.get j' →
    Disjoint (cutInterval t j) (cutInterval t j')) ∧
  (wordUnion s t f0).card = p + 1 ∧
  (wordUnion s t f1).card = p + 1 ∧
  (wordUnion s t f2).card = q + 1 ∧
  (wordUnion s t f3).card = q + 1

/-- A table word together with one of its valid cut vectors. -/
abbrev TableRedCutData (p q K : ℕ) :=
  Σ j : Fin (trFWords (p + q - K)).length,
    {t : Fin ((tableRedWord p q K j).length + 1) → Fin (p + q + K + 1) //
      tableRedCutValid p q (p + q + K + 1) (tableRedWord p q K j) t}

/-- Six faces, in the order used by `CartanQuadrupleValid`. -/
abbrev CartanQuadrupleData (N : ℕ) :=
  Finset (Fin N) × Finset (Fin N) × Finset (Fin N) ×
    Finset (Fin N) × Finset (Fin N) × Finset (Fin N)

/-- Faces determined by the labels in a table-reduction word and its cuts. -/
noncomputable def tableRedCutQuadruple (p q K : ℕ) (d : TableRedCutData p q K) :
    CartanQuadrupleData (p + q + K + 1) :=
  let s := tableRedWord p q K d.1
  let t := d.2.1
  (wordUnion s t f0 ∪ wordUnion s t f2,
   wordUnion s t f1 ∪ wordUnion s t f3,
   wordUnion s t f0, wordUnion s t f1, wordUnion s t f2, wordUnion s t f3)

/-- Compatibility predicate on a tuple of six faces. -/
def tableRedQuadrupleValid (p q K : ℕ)
    (Q : CartanQuadrupleData (p + q + K + 1)) : Prop :=
  CartanQuadrupleValid (p + q - K) p q Q.1 Q.2.1 Q.2.2.1
    Q.2.2.2.1 Q.2.2.2.2.1 Q.2.2.2.2.2

/-- The coefficient attached to compatible four-face data. -/
def tableRedQuadrupleWeight (p q K : ℕ)
    (a b : Finset (Fin (p + q + K + 1)) → ZMod 2)
    (Q : CartanQuadrupleData (p + q + K + 1)) : ZMod 2 :=
  a Q.2.2.1 * a Q.2.2.2.1 * b Q.2.2.2.2.1 * b Q.2.2.2.2.2

/-- Sum the table-word coefficients over indexed valid cut vectors. -/
noncomputable def tableRedCutSum (p q K : ℕ)
    (a b : Finset (Fin (p + q + K + 1)) → ZMod 2) : ZMod 2 := by
  classical
  exact ∑ d : TableRedCutData p q K,
    tableRedQuadrupleWeight p q K a b (tableRedCutQuadruple p q K d)

end HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction
