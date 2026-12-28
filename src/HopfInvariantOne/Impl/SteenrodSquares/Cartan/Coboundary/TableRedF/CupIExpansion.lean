import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitnessAux
import HopfInvariantOne.Specs.SteenrodSquaresCartanTableExpansion

open scoped BigOperators
open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableExpansion

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.CupIExpansion

attribute [local instance] Classical.propDecidable

private theorem if_sum {α M : Type*} [Fintype α] [AddCommMonoid M]
    (P : Prop) [Decidable P] (f : α → M) :
    (if P then ∑ x, f x else 0) = ∑ x, if P then f x else 0 := by
  by_cases h : P <;> simp [h]

private theorem if_product_expand (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R]
    (x y : ZMod 2) :
    (if P then (if Q then x else 0) * (if R then y else 0) else 0) =
      if P ∧ Q ∧ R then x * y else 0 := by
  by_cases hp : P <;> by_cases hq : Q <;> by_cases hr : R <;> simp [hp, hq, hr]

private theorem quadrupleValid_iff (p q K : ℕ)
    (U V A0 A1 B0 B1 : Finset (Fin (p + q + K + 1))) :
    CartanQuadrupleValid (p + q - K) p q U V A0 A1 B0 B1 ↔
      (IsRegularPair (p + q - K) Finset.univ U V ∧
        U.card = p + q + 1 ∧ V.card = p + q + 1) ∧
      (IsRegularPair 0 U A0 B0 ∧ A0.card = p + 1 ∧ B0.card = q + 1) ∧
      (IsRegularPair 0 V A1 B1 ∧ A1.card = p + 1 ∧ B1.card = q + 1) := by
  unfold CartanQuadrupleValid
  constructor
  · rintro ⟨hU, hV, hA0, hA1, hB0, hB1, h0, h1, houter⟩
    exact ⟨⟨houter, hU, hV⟩, ⟨h0, hA0, hB0⟩, ⟨h1, hA1, hB1⟩⟩
  · rintro ⟨⟨houter, hU, hV⟩, ⟨h0, hA0, hB0⟩, ⟨h1, hA1, hB1⟩⟩
    exact ⟨hU, hV, hA0, hA1, hB0, hB1, h0, h1, houter⟩

private theorem summand_eq (p q K : ℕ)
    (a b : Finset (Fin (p + q + K + 1)) → ZMod 2)
    (U V A0 A1 B0 B1 : Finset (Fin (p + q + K + 1))) :
    (if IsRegularPair (p + q - K) Finset.univ U V ∧
          U.card = p + q + 1 ∧ V.card = p + q + 1 then
        (if IsRegularPair 0 U A0 B0 ∧ A0.card = p + 1 ∧ B0.card = q + 1 then
            a A0 * b B0 else 0) *
          (if IsRegularPair 0 V A1 B1 ∧ A1.card = p + 1 ∧ B1.card = q + 1 then
            a A1 * b B1 else 0)
      else 0) =
      (if CartanQuadrupleValid (p + q - K) p q U V A0 A1 B0 B1 then
        a A0 * a A1 * b B0 * b B1 else 0) := by
  classical
  rw [if_product_expand,
    quadrupleValid_iff p q K U V A0 A1 B0 B1]
  by_cases h :
      (IsRegularPair (p + q - K) Finset.univ U V ∧
        U.card = p + q + 1 ∧ V.card = p + q + 1) ∧
      (IsRegularPair 0 U A0 B0 ∧ A0.card = p + 1 ∧ B0.card = q + 1) ∧
      (IsRegularPair 0 V A1 B1 ∧ A1.card = p + 1 ∧ B1.card = q + 1)
  · simp [h, mul_assoc, mul_left_comm, mul_comm]
  · simp [h]

/-- Expanding the two inner cup-0 sums in the outer cup-i sum gives the
compatible quadruple-face sum. This is the finite-sum expansion in
Medina-Mardones, arXiv:1907.12113, Lemma 4, equation (7). -/
theorem cartanTerm1_eq_quadrupleSum (p q K : ℕ)
    (a b : Finset (Fin (p + q + K + 1)) → ZMod 2) :
    cartanTerm1 p q K a b = cartanQuadrupleSum p q K a b := by
  classical
  simp only [cartanTerm1, cartanQuadrupleSum, cupIComb, Fintype.sum_mul_sum]
  simp_rw [if_sum]
  simp_rw [summand_eq]

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.CupIExpansion
