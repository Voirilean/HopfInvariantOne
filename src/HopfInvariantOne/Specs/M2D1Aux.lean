import HopfInvariantOne.Specs.CobarComplex

/-!
# Shared interfaces for `M2D1` (nonvanishing of `h_j h_i` in `H²(A)`)

This file contains the shared definitions used by the flat split of card `M2D1`
(nonvanishing of `h_j h_i` for `j ≥ i`, `j ≠ i + 1` in `H²(A) = CobarCohomology 2`).

* `cobarVec n b` is the coefficient vector of `t^{2b}(1+t)^{n-3b}` (the coefficients of
  the cobar coboundary `δ[ξ₁^a ξ₂^b] = ∑_{r ⊆ a} [ξ₁^{2b+r} | ξ₁^{b+a-r}]` in the pure
  `ξ₁`-tower).
* `PolyNonMem i j` is the polynomial non-membership statement
  `t^{2^j} ∉ span{t^{2b}(1+t)^{n-3b} : 3b ≤ n} + span{1, t^n}` in `F₂[t]/(t^{n+1})`.
* `HasGoodF i j` is the existence of a weight function `f : ℕ → ZMod 2` with the dual
  coboundary constraints and `f (2^j) = 1`.
* `HasGoodB i j` is the existence of a bilinear pairing `B` on the augmentation ideal
  `Ā*` vanishing on all `milnorBarComul a` with `B ξ₁^{2^j} ξ₁^{2^i} = 1`.
-/

namespace HopfInvariantOne.Specs.M2D1Aux

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SteenrodAlgebra
open scoped TensorProduct BigOperators

/-- The `k`-th standard basis vector of `ZMod 2`-valued functions on `{0, …, n}`. -/
def e (n k : ℕ) : Fin (n + 1) → ZMod 2 :=
  fun t => if (t : ℕ) = k then 1 else 0

/-- Coefficient vector of the polynomial `t^{2b}(1+t)^{n-3b}` (degree `≤ n` when `3b ≤ n`),
indexed by `k ∈ {0, …, n}`. -/
def cobarVec (n b : ℕ) : Fin (n + 1) → ZMod 2 :=
  fun k => if 2 * b ≤ (k : ℕ) then (Nat.choose (n - 3 * b) ((k : ℕ) - 2 * b) : ZMod 2) else 0

/-- The subspace of `ZMod 2`-valued functions on `{0, …, n}` spanned by `1`, `t^n` and all
`t^{2b}(1+t)^{n-3b}` with `3b ≤ n`. -/
def polySpan (n : ℕ) : Submodule (ZMod 2) (Fin (n + 1) → ZMod 2) :=
  Submodule.span (ZMod 2)
    ({e n 0, e n n} ∪ {v : Fin (n + 1) → ZMod 2 | ∃ b : ℕ, 3 * b ≤ n ∧ v = cobarVec n b})

/-- Polynomial non-membership underlying the nonvanishing of `h_j h_i`:
`t^{2^j} ∉ span{t^{2b}(1+t)^{n-3b} : 3b ≤ n} + span{1, t^n}` for `n = 2^j + 2^i`. -/
def PolyNonMem (i j : ℕ) : Prop :=
  e (2 ^ j + 2 ^ i) (2 ^ j) ∉ polySpan (2 ^ j + 2 ^ i)

/-- Data for the arithmetic ("weight function") input of the nonvanishing proof:
`f : ℕ → ZMod 2` with `f 0 = f n = 0`, `f (2^j) = 1` (`n = 2^j + 2^i`) and the dual
coboundary constraints `∑_{r ⊆ a} f (2b + r) = 0` whenever `a + 3b = n`
(`r ⊆ a` expressed by `Nat.choose a r` mod `2`). -/
structure GoodFData (i j : ℕ) where
  f : ℕ → ZMod 2
  f_zero : f 0 = 0
  f_top : f (2 ^ j + 2 ^ i) = 0
  f_target : f (2 ^ j) = 1
  constraints : ∀ a b : ℕ, a + 3 * b = 2 ^ j + 2 ^ i →
    (∑ r ∈ Finset.range (a + 1), (Nat.choose a r : ZMod 2) * f (2 * b + r)) = 0

/-- `HasGoodF i j` asserts the existence of a good weight function. -/
def HasGoodF (i j : ℕ) : Prop := Nonempty (GoodFData i j)

/-- Data for the bilinear pairing on the augmentation ideal `Ā*` of the Milnor dual
vanishing on all reduced coboundaries `milnorBarComul a` and normalized on
`ξ₁^{2^j} ⊗ ξ₁^{2^i}`. -/
structure GoodBData (i j : ℕ) where
  Bmap : milnorAugIdeal →ₗ[ZMod 2] (milnorAugIdeal →ₗ[ZMod 2] ZMod 2)
  B_barComul : ∀ a : milnorAugIdeal, (TensorProduct.lift Bmap) (milnorBarComul a) = 0
  B_target : Bmap (xiOnePowTwo j) (xiOnePowTwo i) = 1

/-- `HasGoodB i j` asserts the existence of a good bilinear pairing. -/
def HasGoodB (i j : ℕ) : Prop := Nonempty (GoodBData i j)

end HopfInvariantOne.Specs.M2D1Aux
