import HopfInvariantOne.Specs.SteenrodAlgebra
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Shared fact bundles for the Steenrod algebra (card `M1` and its flat children)

Immutable contracts shared by the flat child cards `M1A`–`M1F` of milestone `M1`
(J. F. Adams, *On the non-existence of elements of Hopf invariant one*,
Ann. of Math. (2) **72** (1960), 20–104, §1.2 and §2.4).  Each bundle is proved by one
child card; the parent's reduction file `Impl/SteenrodMilnor/Main.lean` assembles them
into the obligations of `src/Targets/M1.lean`.
-/

namespace HopfInvariantOne.Specs.SteenrodMilnorFacts

open HopfInvariantOne.Specs.SteenrodAlgebra

/-- Grading bundle for the mod 2 Steenrod algebra `A` (Adams 1960, §2.4, p. 42):
`A` is a connected graded algebra, i.e. `A = ⊕_n A_n` and `A_m · A_n ⊆ A_{m+n}`. -/
structure SteenrodGrading : Prop where
  /-- The degree pieces `A_n = steenrodDegreePiece n` decompose `A` as a direct sum. -/
  directSum : Nonempty (DirectSum.Decomposition steenrodDegreePiece)
  /-- Multiplication respects the grading: `A_m · A_n ⊆ A_{m+n}`. -/
  mul_mem : ∀ {m n : ℕ} {x y : SteenrodAlgebra},
      x ∈ steenrodDegreePiece m → y ∈ steenrodDegreePiece n →
      x * y ∈ steenrodDegreePiece (m + n)

/-- Compatibility bundle for a Milnor pairing `P : A* →ₗ A →ₗ ℤ₂`
(Adams 1960, Theorem 2.4.1, p. 43). -/
structure MilnorPairingProps
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2) : Prop where
  /-- Degree orthogonality: `P` vanishes on `A*_m × A_n` unless `m = n`. -/
  graded : ∀ m n : ℕ, m ≠ n → ∀ p ∈ milnorDegreePiece m, ∀ a ∈ steenrodDegreePiece n, P p a = 0
  /-- Compatibility with the Milnor coproduct `φ*` (Adams 1960, Theorem 2.4.1(ii)). -/
  coprod : ∀ (p : MilnorDual) (a b : SteenrodAlgebra),
      P p (a * b) = evalTensorPairing P a b (milnorComul p)
  /-- The coproduct of `Sq^k` is `∑_{i+j=k} Sq^i ⊗ Sq^j`. -/
  sq_prod : ∀ (p q : MilnorDual) (k : ℕ),
      P (p * q) (sq k) = ∑ i ∈ Finset.range (k + 1), P p (sq i) * P q (sq (k - i))
  /-- Adams 1960, Theorem 2.4.1(iii): `ξ₁^k` takes the value `1` on `Sq^k`, and every other
  monomial in the `ξ_i` vanishes on `Sq^k`. -/
  monomial_sq : ∀ (m : ℕ+ →₀ ℕ) (k : ℕ),
      P (MvPolynomial.monomial m 1) (sq k) =
        if m = Finsupp.single (1 : ℕ+) k then 1 else 0

end HopfInvariantOne.Specs.SteenrodMilnorFacts
