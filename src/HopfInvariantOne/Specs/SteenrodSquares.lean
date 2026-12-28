import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.HopfInvariantOneGoal

/-!
# Steenrod squares on mod 2 singular cohomology

Specification of the Steenrod squares `Sq^k : H^n(X; ℤ₂) → H^{n+k}(X; ℤ₂)`
(Steenrod [32], [5], Cartan [11]; J. F. Adams, *On the non-existence of elements
of Hopf invariant one*, Ann. of Math. 72 (1960), §1.2, pp. 20–22 and §3.5).
-/

namespace HopfInvariantOne.Specs.SteenrodSquares

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal

/-- The data of a family of mod 2 Steenrod square operations
`Sq^k : H^n(X; ℤ₂) → H^{n+k}(X; ℤ₂)` on the mod 2 singular cohomology of all
topological spaces (Steenrod [32], [5]). -/
structure SteenrodSquareOperations where
  /-- The `k`-th Steenrod square `Sq^k : H^n(X; ℤ₂) → H^{n+k}(X; ℤ₂)`. -/
  sq : ∀ (k : ℕ), ∀ {X : Type} [TopologicalSpace X] (n : ℕ),
    SingCohomology X n →ₗ[ZMod 2] SingCohomology X (n + k)

/-- The standard axioms of the mod 2 Steenrod squares `Sq^k`
(Steenrod [32], [5], Cartan [11]; Adams 1960, §1.2, pp. 20–22 and §3.5):
naturality, `Sq⁰ = 1`, instability, `Sq^{deg x} x = x ⌣ x`, the Cartan formula and
the Adem relations. -/
structure SteenrodSquaresAxioms (S : SteenrodSquareOperations) : Prop where
  /-- Naturality of `Sq^k` with respect to continuous maps. -/
  natural : ∀ (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (x : SingCohomology Y n),
      S.sq k n (cohomologyMap f n x) = cohomologyMap f (n + k) (S.sq k n x)
  /-- `Sq^0 = 1`. -/
  sq_zero : ∀ {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n),
      S.sq 0 n x = cohomologyCast (Nat.add_zero n) x
  /-- Instability: `Sq^k x = 0` when `k > deg x`. -/
  sq_instability : ∀ (k : ℕ) {X : Type} [TopologicalSpace X] {n : ℕ}
      (x : SingCohomology X n), n < k → S.sq k n x = 0
  /-- `Sq^{deg x} x = x ⌣ x` for homogeneous classes `x` of degree `n`. -/
  sq_degree_eq_cup : ∀ {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n),
      S.sq n n x = cupProduct n n x x
  /-- Cartan formula: `Sq^k(x ⌣ y) = ∑_{i+j=k} Sq^i x ⌣ Sq^j y`. -/
  sq_cartan : ∀ (k : ℕ) {X : Type} [TopologicalSpace X] (p q : ℕ)
      (x : SingCohomology X p) (y : SingCohomology X q),
      S.sq k (p + q) (cupProduct p q x y) =
        ∑ i ∈ Finset.range (k + 1),
          if hi : i ≤ k then
            cohomologyCast (by omega : (p + i) + (q + (k - i)) = (p + q) + k)
              (cupProduct (p + i) (q + (k - i)) (S.sq i p x) (S.sq (k - i) q y))
          else 0
  /-- Adem relations: for `0 < a < 2b`,
  `Sq^a Sq^b = ∑_{c=0}^{⌊a/2⌋} C(b - c - 1, a - 2c) Sq^{a+b-c} Sq^c`. -/
  sq_adem : ∀ {a b : ℕ}, 0 < a → a < 2 * b →
      ∀ {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n),
        S.sq a (n + b) (S.sq b n x) =
          ∑ c ∈ Finset.range (a / 2 + 1),
            if hc : c ≤ a / 2 then
              ((Nat.choose (b - c - 1) (a - 2 * c) : ℕ) : ZMod 2) •
                cohomologyCast (by omega : (n + c) + (a + b - c) = (n + b) + a)
                  (S.sq (a + b - c) (n + c) (S.sq c n x))
            else 0

/-- Adem's theorem for `n ≠ 2^r` (Adams 1960, §1.2, pp. 21–22): on a two-cell complex
`K = S^m ∪_f E^{m+n}` (`m ≥ 1`), `Sq^n(u) = 0` for every `u ∈ H^m(K; ℤ₂)` when `n` is
not a power of `2`, because `Sq^n` is decomposable in terms of positive-degree
Steenrod operations and all intermediate cohomology groups of `K` vanish. -/
def AdemNotPowTwo (S : SteenrodSquareOperations) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → (∀ r : ℕ, n ≠ 2 ^ r) →
    ∀ (m : ℕ), 1 ≤ m → ∀ (f : C(Sphere (m + n - 1), Sphere m))
      (u : SingCohomology (MappingCone f) m),
    S.sq n m u = 0

/-- The full Wave-2 Steenrod square statement: there exist Steenrod square operations
satisfying the standard axioms and Adem's vanishing theorem for `n ≠ 2^r`. -/
def SteenrodSquaresStatement : Prop :=
  ∃ S : SteenrodSquareOperations, SteenrodSquaresAxioms S ∧ AdemNotPowTwo S

/-! ### Positive and negative witnesses -/

/-- The identically zero family of operations (witnessing that the data structure
`SteenrodSquareOperations` is nonempty, i.e. the axioms below are not trivially
unsatisfiable for lack of candidates). -/
noncomputable def zeroOps : SteenrodSquareOperations where
  sq := fun _ _ _ => 0

/-- Negative witness: the zero family does not satisfy the Steenrod square axioms
(already `Sq^0 = 1` fails on `H^0(PUnit; ℤ₂) ≠ 0`). -/
theorem zeroOps_not_axioms : ¬ SteenrodSquaresAxioms zeroOps := by
  intro h
  have h0 := h.sq_zero (X := PUnit.{1}) 0 (cohomologyOne PUnit.{1})
  have hz : zeroOps.sq 0 0 (cohomologyOne PUnit.{1}) = 0 := rfl
  rw [hz] at h0
  exact cohomologyOne_punit_ne_zero h0.symm

end HopfInvariantOne.Specs.SteenrodSquares
