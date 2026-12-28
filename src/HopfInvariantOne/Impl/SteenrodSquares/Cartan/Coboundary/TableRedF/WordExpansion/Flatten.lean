import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitnessAux
import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReduction
import Mathlib.Data.Fintype.BigOperators

/-!
# Flatten table-word actions into indexed valid cuts

This file proves that the list sum `trFSum` over the table-reduction words is
exactly the finite sum over indexed table-reduction words and their valid cut
vectors (`tableRedCutSum`), preserving list multiplicities. This is the
finite-sum expansion stage for Medina-Mardones, arXiv:1907.12113, Lemma 4,
equation (7).
-/

open scoped BigOperators
open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Flatten

attribute [local instance] Classical.propDecidable

/-- A list sum of a mapped list is the corresponding sum over the indices of
the list; list positions index duplicates separately. -/
private theorem list_sum_map_eq_fin_sum {α M : Type*} [AddCommMonoid M] (l : List α) (g : α → M) :
    (l.map g).sum = ∑ j : Fin l.length, g (l.get j) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    change g a + (List.map g tl).sum = ∑ j : Fin (tl.length + 1), g ((a :: tl).get j)
    rw [Fin.sum_univ_succ, ih]
    congr 1

/-- A sum of an `if`-guarded function over a finite type equals the sum over
the corresponding subtype. -/
private theorem sum_ite_eq_subtype {α M : Type*} [Fintype α] [AddCommMonoid M]
    (P : α → Prop) [DecidablePred P] (w : α → M) :
    (∑ a : α, if P a then w a else 0) = ∑ a : {x // P x}, w a := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

/-- The Fintype version of the sigma sum rule. -/
private theorem fintype_sum_sigma {ι : Type*} {α : ι → Type*} [Fintype ι]
    [∀ i, Fintype (α i)] {M : Type*} [AddCommMonoid M] (f : Sigma α → M) :
    (∑ x : Sigma α, f x) = ∑ i, ∑ y : α i, f ⟨i, y⟩ := by
  rw [← Finset.univ_sigma_univ (ι := ι) (κ := α)]
  rw [Finset.sum_sigma]

/-- Unfolding `wordAction` as a sum over the valid cut vectors of the word. -/
private theorem wordAction_eq (p q K : ℕ) (s : List (Fin 4))
    (a b : Finset (Fin (p + q + K + 1)) → ZMod 2) :
    wordAction s p q (p + q + K + 1) a b =
      ∑ t : Fin (s.length + 1) → Fin (p + q + K + 1),
        if tableRedCutValid p q (p + q + K + 1) s t then
          a (wordUnion s t f0) * a (wordUnion s t f1) *
            b (wordUnion s t f2) * b (wordUnion s t f3)
        else 0 := by
  classical
  unfold wordAction
  have hN : 0 < p + q + K + 1 := Nat.succ_pos _
  simp only [dif_pos hN]
  apply Finset.sum_congr rfl
  intro t _
  have hiff : (Monotone t ∧
        t ⟨0, Nat.succ_pos s.length⟩ = (⟨0, hN⟩ : Fin (p + q + K + 1)) ∧
        t ⟨s.length, Nat.lt_succ_self s.length⟩ =
          ⟨(p + q + K + 1) - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ∧
        (∀ j j' : Fin s.length, j ≠ j' → s.get j = s.get j' →
          Disjoint (cutInterval t j) (cutInterval t j')) ∧
        (wordUnion s t f0).card = p + 1 ∧
        (wordUnion s t f1).card = p + 1 ∧
        (wordUnion s t f2).card = q + 1 ∧
        (wordUnion s t f3).card = q + 1) ↔
      tableRedCutValid p q (p + q + K + 1) s t := by
    simp only [tableRedCutValid, Fin.ext_iff]
  simp only [hiff]

/-- The list sum `trFSum` over table-reduction words is the finite sum over
indexed table-reduction words and their valid cut vectors, preserving list
multiplicities. -/
theorem trFSum_eq_tableRedCutSum (p q K : ℕ)
    (a b : Finset (Fin (p + q + K + 1)) → ZMod 2) :
    trFSum p q K a b = tableRedCutSum p q K a b := by
  classical
  unfold trFSum tableRedCutSum
  rw [list_sum_map_eq_fin_sum]
  simp_rw [wordAction_eq]
  simp_rw [sum_ite_eq_subtype]
  rw [fintype_sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  dsimp only [tableRedWord, tableRedCutQuadruple, tableRedQuadrupleWeight]

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Flatten
