import HopfInvariantOne.Specs.SteenrodSquaresCartanComb

open scoped BigOperators
open HopfInvariantOne.Specs.SteenrodSquares.CartanComb

namespace HopfInvariantOne.Specs.SteenrodSquares.CartanTableExpansion

/-- Compatible four-face data for expanding the outer cup-i of two cup-0 products. -/
def CartanQuadrupleValid {n : ℕ} (i p q : ℕ)
    (U V A0 A1 B0 B1 : Finset (Fin n)) : Prop :=
  U.card = p + q + 1 ∧ V.card = p + q + 1 ∧
  A0.card = p + 1 ∧ A1.card = p + 1 ∧
  B0.card = q + 1 ∧ B1.card = q + 1 ∧
  IsRegularPair 0 U A0 B0 ∧ IsRegularPair 0 V A1 B1 ∧
  IsRegularPair i Finset.univ U V

/-- Sum over compatible outer faces and their two inner cup-0 face pairs. -/
noncomputable def cartanQuadrupleSum (p q K : ℕ)
    (a b : Finset (Fin (p + q + K + 1)) → ZMod 2) : ZMod 2 := by
  classical
  exact ∑ U : Finset (Fin (p + q + K + 1)),
    ∑ V : Finset (Fin (p + q + K + 1)),
      ∑ A0 : Finset (Fin (p + q + K + 1)),
        ∑ A1 : Finset (Fin (p + q + K + 1)),
          ∑ B0 : Finset (Fin (p + q + K + 1)),
            ∑ B1 : Finset (Fin (p + q + K + 1)),
              if CartanQuadrupleValid (p + q - K) p q U V A0 A1 B0 B1 then
                a A0 * a A1 * b B0 * b B1 else 0

end HopfInvariantOne.Specs.SteenrodSquares.CartanTableExpansion
