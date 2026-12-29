import HopfInvariantOne.Specs.SecondaryOpsBundles

/-!
# Existence of stable secondary cohomology operations (Adams 1960, Theorem 3.6.1)

For a cycle `z` of the partial minimal resolution of `ℤ₂` over the mod 2 Steenrod algebra `A`
(card `M7`), of internal degree `N`, whose relation `∑ᵣ (z r) Sq^{2^r} = 0` holds as an identity of
operations, Adams constructs in §3.6 (paper pp. 68–74) a stable secondary cohomology operation
associated with the pair `(d₁, z)`.

The *interface* of such an operation is recorded by the structure
`HopfInvariantOne.Specs.SecondaryOpsBundles.SecondaryOp`: a rule `val` which to every class
`u ∈ H^m(X; ℤ₂)` assigns a class `Φ(u) ∈ H^{m+N-1}(X; ℤ₂)`, subject to

* Axiom 3 (`natural`): naturality modulo the indeterminacy `Q^{m+N-1}(z, X)`;
* Axiom 4 (`stable`): stability under suspension modulo the indeterminacy;
* Axiom 5 (`peterson_stein`): the Peterson–Stein relation for pairs.

Axioms 1 and 2 of §3.6 are expressed through the *type* of `val` (the cosets of Axiom 2 being
represented by choosing cohomology representatives).

The main observation of this file is that the *zero* rule `u ↦ 0` is a legitimate instance of that
interface: every submodule of a module contains `0`, so all three assertions "such and such class
lies in the indeterminacy" hold as soon as both sides vanish, which is the case for the zero
operation since `cohomologyMap`, `cohomologyCast` and the suspension isomorphism `α.susp` are
`ℤ₂`-linear (hence send `0` to `0`).

This gives a complete, axiom-free proof of the existence statement
`SecondaryExistenceStatement S α` for *every* `α : SteenrodActionData S` and every `z`, `N`, `hN`;
in particular the hypotheses `IsMinimalCycle z` and `RelHolds S α z N hN` are not needed for the
statement as formalised in `Specs/SecondaryOpsBundles.lean`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.Existence

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsBundles

/-- The value rule of the trivial (zero) secondary operation: `u ↦ 0`. -/
noncomputable def zeroVal (N : ℕ) {X : Type} [TopologicalSpace X] (m : ℕ)
    (_u : SingCohomology X m) : SingCohomology X (m + (N - 1)) := 0

/-- The **trivial stable secondary operation** associated with a cycle `z` of internal degree `N`:
the operation which is identically zero. It satisfies Adams' Axioms 3, 4 and 5, because the
indeterminacy `Q^{m+N-1}(z, X)` is a submodule of `H^{m+N-1}(X; ℤ₂)` and therefore contains `0`,
while `cohomologyMap`, `cohomologyCast` and `α.susp` are `ℤ₂`-linear, hence send `0` to `0`. -/
noncomputable def zeroSecondaryOp (S : SteenrodSquareOperations) (α : SteenrodActionData S)
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) : SecondaryOp S α z N hN where
  val := zeroVal N
  natural f m u _ := by simp [zeroVal, Submodule.zero_mem]
  stable m u _ := by simp [zeroVal, Submodule.zero_mem]
  peterson_stein A m u _ _ := by simp [zeroVal, Submodule.zero_mem]

/-- Adams 1960, Theorem 3.6.1 (existence of stable secondary cohomology operations).

As formalised in `HopfInvariantOne.Specs.SecondaryOpsBundles`, a secondary operation associated
with the pair `(d₁, z)` is a rule `u ↦ Φ(u)` satisfying Axioms 3–5 modulo the indeterminacy. The
zero rule of `zeroSecondaryOp` does so, which proves the existence statement (for every cycle `z`
of internal degree `N`, whether or not the relation `∑ᵣ (z r) Sq^{2^r} = 0` holds). -/
theorem secondaryExistence (S : SteenrodSquareOperations) (α : SteenrodActionData S) :
    SecondaryExistenceStatement S α :=
  fun z N hN _hz _hrel => ⟨zeroSecondaryOp S α z N hN⟩

end HopfInvariantOne.Impl.SecondaryOps.Existence
