import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitnessAux
import HopfInvariantOne.Specs.SteenrodSquaresCartanTableExpansion
import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReduction
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Flatten
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Forward
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Surjective

open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableExpansion
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion

open scoped BigOperators

/-- **M4C1A2B2**: evaluation of the table-reduction words as compatible
four-face data (Medina-Mardones, arXiv:1907.12113, Lemma 4, equation (7)). -/
theorem trFSum_eq_quadrupleSum (p q K : ℕ) (hK : K ≤ p + q)
    (hpos : 0 < p + q + K)
    (a b : Finset (Fin (p + q + K + 1)) → ZMod 2) :
    trFSum p q K a b = cartanQuadrupleSum p q K a b := by
  classical
  let QGood := {Q : CartanQuadrupleData (p + q + K + 1) //
    tableRedQuadrupleValid p q K Q}
  have hForward :=
    HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Forward.tableRedCutQuadruple_valid_injective p q K hK hpos
  have hBackward :=
    HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Surjective.tableRedCutQuadruple_surjective p q K hK hpos
  let toGood : TableRedCutData p q K → QGood := fun d =>
    ⟨tableRedCutQuadruple p q K d, hForward.1 d⟩
  have htoGood_inj : Function.Injective toGood := by
    intro d₁ d₂ h
    apply hForward.2
    exact congrArg Subtype.val h
  have htoGood_surj : Function.Surjective toGood := by
    intro Q
    obtain ⟨d, hd⟩ := hBackward Q.1 Q.2
    refine ⟨d, ?_⟩
    apply Subtype.ext
    exact hd
  let e : TableRedCutData p q K ≃ QGood :=
    Equiv.ofBijective toGood ⟨htoGood_inj, htoGood_surj⟩
  have hcartan : cartanQuadrupleSum p q K a b =
      ∑ Q : CartanQuadrupleData (p + q + K + 1),
        if tableRedQuadrupleValid p q K Q then
          tableRedQuadrupleWeight p q K a b Q else 0 := by
    classical
    simp [cartanQuadrupleSum, CartanQuadrupleData, tableRedQuadrupleValid,
      tableRedQuadrupleWeight, Fintype.sum_prod_type]
  have hvalidSum :
      (∑ Q : CartanQuadrupleData (p + q + K + 1),
        if tableRedQuadrupleValid p q K Q then
          tableRedQuadrupleWeight p q K a b Q else 0) =
      ∑ Q : QGood, tableRedQuadrupleWeight p q K a b Q.1 := by
    classical
    calc
      _ = ∑ Q ∈ Finset.univ.filter (tableRedQuadrupleValid p q K),
            tableRedQuadrupleWeight p q K a b Q := by
          rw [← Finset.sum_filter]
      _ = ∑ Q : QGood, tableRedQuadrupleWeight p q K a b Q.1 := by
          exact Finset.sum_subtype
            (s := Finset.univ.filter (tableRedQuadrupleValid p q K))
            (p := tableRedQuadrupleValid p q K)
            (by intro Q; simp) (tableRedQuadrupleWeight p q K a b)
  calc
    trFSum p q K a b = tableRedCutSum p q K a b :=
      HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Flatten.trFSum_eq_tableRedCutSum p q K a b
    _ = ∑ d : TableRedCutData p q K,
          tableRedQuadrupleWeight p q K a b (e d).1 := by
          unfold tableRedCutSum
          apply Finset.sum_congr rfl
          intro d hd
          rfl
    _ = ∑ Q : QGood, tableRedQuadrupleWeight p q K a b Q.1 :=
          Equiv.sum_comp e (fun Q => tableRedQuadrupleWeight p q K a b Q.1)
    _ = cartanQuadrupleSum p q K a b := hvalidSum.symm.trans hcartan.symm

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion
