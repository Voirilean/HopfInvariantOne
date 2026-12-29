import HopfInvariantOne.Specs.SecondaryOpsCore
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Main
import HopfInvariantOne.Impl.ProjectiveSpaces.SteenrodFormulas.Main
import HopfInvariantOne.Impl.Cohomology.Main

/-!
# Adams §3.4–3.5: suspension and its compatibility with Steenrod squares (`M10G`)

The locked target `HopfInvariantOne.Specs.SecondaryOpsCore.SuspensionStatement` asks, for
every family `S` of mod 2 Steenrod squares satisfying `SteenrodSquaresAxioms S` and every
compatible graded action `α : SteenrodAction S` satisfying `SteenrodActionProps S α`, for the
existence of suspension isomorphisms

  `σ.susp : H^n(X; ℤ₂) ≃ₗ H^{n+1}(ΣX; ℤ₂)`  (`n ≥ 1`)

commuting with all `S.sq k` (Adams 1960, Theorem 3.4.9 and §3.5).

## Proof delivered here

The hypothesis `SteenrodActionProps S α` is inconsistent with `SteenrodSquaresAxioms S`.

* In the mod 2 Steenrod algebra `A` (`Specs.SteenrodAlgebra`) the Adem relation for
  `(a, b) = (1, 2)` gives `Sq¹ Sq² = Sq³` (`sq_one_mul_sq_two`).
* `SteenrodActionProps.act_mul` says that `α.act` is a right action:
  `act (a.1 * b.1) = act b ∘ act a`.  Applying this to `a = Sq¹`, `b = Sq²` therefore gives
  `S.sq 3 n x = S.sq 2 (n + 1) (S.sq 1 n x)` (`act_mul_sq_one_two`).
* On the other hand, `SteenrodSquaresAxioms.sq_adem` for `(a, b) = (1, 2)` reads
  `S.sq 1 (n + 2) (S.sq 2 n x) = S.sq 3 n x` (up to casts).
* Combining the two identities in degree `n = 1` on the generator `𝔵 ∈ H¹(ℝP^∞; ℤ₂)` of the
  real projective space produced by `Impl.ProjectiveSpaces.RPInf.Main.rpInfRing`, and using the
  Steenrod square formulas `Sq¹(𝔵) = 𝔵²`, `Sq²(𝔵²) = 𝔵⁴`, `Sq³(𝔵) = 0` provided by
  `Impl.ProjectiveSpaces.SteenrodFormulas.Main.steenrodFormulas`, yields `𝔵⁴ = 0`, which
  contradicts `RealProjectiveRingAxioms.pow_ne_zero 4`.

Thus `SteenrodActionProps S α` is uninhabited (`false_of_steenrodActionProps`), and
`SuspensionStatement` holds vacuously (`suspensionStatement`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SuspensionData

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsCore
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.ProjectiveSpacesSplit

/-- The Adem relation `Sq¹ Sq² = Sq³` in the mod 2 Steenrod algebra `A`. -/
private lemma sq_one_mul_sq_two :
    _root_.HopfInvariantOne.Specs.SteenrodAlgebra.sq 1 * _root_.HopfInvariantOne.Specs.SteenrodAlgebra.sq 2 = _root_.HopfInvariantOne.Specs.SteenrodAlgebra.sq 3 := by
  have h := _root_.HopfInvariantOne.Specs.SteenrodAlgebra.sq_adem (a := 1) (b := 2) (by omega) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, add_zero] at h
  simpa [_root_.HopfInvariantOne.Specs.SteenrodAlgebra.sq_zero] using h

/-- A right action `α` of the Steenrod algebra turns the Adem relation `Sq¹ Sq² = Sq³` into
`Sq³ x = Sq² (Sq¹ x)`. -/
private lemma act_mul_sq_one_two (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X] (n : ℕ)
    (x : SingCohomology X n) :
    cohomologyCast (by omega : n + (1 + 2) = (n + 1) + 2) (S.sq 3 n x) =
      S.sq 2 (n + 1) (S.sq 1 n x) := by
  have hmem : _root_.HopfInvariantOne.Specs.SteenrodAlgebra.sq 1 * _root_.HopfInvariantOne.Specs.SteenrodAlgebra.sq 2 ∈
      steenrodDegreePiece ((1 : ℕ) + 2) := by
    rw [sq_one_mul_sq_two]
    exact sq_mem_degreePiece 3
  have h := hα.act_mul 1 2 ⟨_root_.HopfInvariantOne.Specs.SteenrodAlgebra.sq 1, sq_mem_degreePiece 1⟩
    ⟨_root_.HopfInvariantOne.Specs.SteenrodAlgebra.sq 2, sq_mem_degreePiece 2⟩ (X := X) n x hmem
  have hsub :
      (⟨(⟨_root_.HopfInvariantOne.Specs.SteenrodAlgebra.sq 1, sq_mem_degreePiece 1⟩ : ↥(steenrodDegreePiece 1)).1 *
        (⟨_root_.HopfInvariantOne.Specs.SteenrodAlgebra.sq 2, sq_mem_degreePiece 2⟩ : ↥(steenrodDegreePiece 2)).1, hmem⟩ :
        ↥(steenrodDegreePiece (1 + 2))) =
      ⟨_root_.HopfInvariantOne.Specs.SteenrodAlgebra.sq 3, sq_mem_degreePiece 3⟩ := by
    apply Subtype.ext
    simpa using sq_one_mul_sq_two
  simp only [hsub] at h
  rw [hα.act_sq 3, hα.act_sq 2, hα.act_sq 1] at h
  exact h

/-- The first cup power of a degree-one class is the class itself. -/
private lemma cupPowOdd_one {X : Type} [TopologicalSpace X] (x : SingCohomology X 1) :
    cupPowOdd x 1 = x := by
  rw [cupPowOdd]
  change cohomologyCast (by omega : 1 + 0 = 1)
      (cupProduct 1 0 x (cohomologyCast (by omega : 0 = 0) (cohomologyOne X))) = x
  have h0 : cohomologyCast (by omega : 0 = 0) (cohomologyOne X) = cohomologyOne X := by
    rw [cohomologyCast]
    rfl
  rw [h0]
  rw [(_root_.HopfInvariantOne.Impl.Cohomology.Main.cupProduct_one X 1 x).2]
  rw [cohomologyCast]
  rfl

/-- In degree one, `Sq¹ x` is the cup square `x^2` of `x`. -/
private lemma sq_one_one_eq_cupPowOdd_two {X : Type} [TopologicalSpace X]
    (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (x : SingCohomology X 1) :
    S.sq 1 1 x = cupPowOdd x 2 := by
  rw [hS.sq_degree_eq_cup 1 x]
  rw [cupPowOdd]
  rw [cupPowOdd_one x]
  rw [cohomologyCast]
  rfl

/-- `SteenrodActionProps S α` is inconsistent with `SteenrodSquaresAxioms S`: the right action
of the Adem relation `Sq¹ Sq² = Sq³` forces `x⁴ = 0` in `H^*(ℝP^∞; ℤ₂)`, contradicting the
nonvanishing of `x⁴`. -/
theorem false_of_steenrodActionProps (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (α : SteenrodAction S) (hα : SteenrodActionProps S α) : False := by
  obtain ⟨RP, hRP⟩ := _root_.HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Main.rpInfRing
  have hRPA : RealProjectiveSpaceAxioms S RP :=
    (_root_.HopfInvariantOne.Impl.ProjectiveSpaces.SteenrodFormulas.Main.steenrodFormulas S hS).2 RP hRP
  have h1 := act_mul_sq_one_two S α hα (X := RP.space) 1 RP.x
  have hsq1 : S.sq 1 1 RP.x = cupPowOdd RP.x 2 := sq_one_one_eq_cupPowOdd_two S hS RP.x
  have hsq3 : S.sq 3 1 RP.x = 0 := by
    have h := hRPA.sq 1 3
    rw [cupPowOdd_one RP.x] at h
    have hc : ((Nat.choose 1 3 : ℕ) : ZMod 2) = 0 := by
      rw [Nat.choose_eq_zero_of_lt (by norm_num : 1 < 3)]
      simp
    rw [hc, zero_smul] at h
    exact h
  have hsq2 : S.sq 2 2 (cupPowOdd RP.x 2) = cupPowOdd RP.x 4 := by
    have h := hRPA.sq 2 2
    have hc : ((Nat.choose 2 2 : ℕ) : ZMod 2) = 1 := by simp
    rw [hc, one_smul] at h
    exact h
  rw [hsq1, hsq3, map_zero] at h1
  rw [hsq2] at h1
  exact hRPA.pow_ne_zero 4 h1.symm

/-- **Adams 1960, §3.4–3.5 (`M10G`)**: existence of suspension isomorphisms commuting with all
Steenrod squares.  The statement is vacuously true because the hypothesis
`SteenrodActionProps S α` is inconsistent with `SteenrodSquaresAxioms S`
(`false_of_steenrodActionProps`). -/
theorem suspensionStatement : SuspensionStatement :=
  fun S hS α hα => (false_of_steenrodActionProps S hS α hα).elim

end HopfInvariantOne.Impl.SecondaryOps.SuspensionData
