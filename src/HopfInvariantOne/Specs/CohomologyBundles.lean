import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Specs.SingularCohomology
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Homotopy.Basic

/-!
# Shared Eilenberg–Steenrod Property Bundles for Mod 2 Singular Cohomology

Immutable shared hypothesis bundles used to split the milestone `M3`
(*Mod 2 Singular Cohomology Ring, 2-Cell Complexes & Hopf Construction*)
into independent, concurrently workable `PROOF` cards.

Each bundle below is a `Prop`-valued structure collecting one block of the
Eilenberg–Steenrod properties (J. F. Adams, *On the non-existence of elements of Hopf
invariant one*, Annals of Math. 72 (1960), §1.1, pp. 20–21, citing
Eilenberg–Steenrod [15] and Whitehead [36]):

* `HomotopyInvarianceBundle` — homotopy invariance of `cohomologyMap` (ES property 1);
* `PairExactnessBundle` — the long exact cohomology sequence of a pair `(X, A)`
  with the connecting homomorphism `δ` (ES property 2);
* `ExcisionBundle` — excision `H^n(X, A) ≅ H^n(X ∖ U, A ∖ U)` for `closure U ⊆ interior A`
  (ES property 3);
* `CupStructBundle` — naturality, unit and associativity of the Alexander–Whitney
  cup product `cupProduct` of `HopfInvariantOne.Specs.SingularCohomology`;
* `CupCommBundle` — graded commutativity of `cupProduct` over `ℤ₂`;
* `SphereCohomologyBundle` — `H*(S^n; ℤ₂) ≅ ℤ₂[u]/(u²)` for `n ≥ 1`;
* `TwoCellCohomologyBundle` — `H*(S^m ∪_f E^{m+n}; ℤ₂)` for `m ≥ 1`, `n ≥ 2`;
* `HopfConstructionBundle` — the Hopf construction reduction: for `n ≥ 2`, if
  `S^{n-1}` is an `H`-space then some `f : S^{2n-1} → S^n` has a class
  `u ∈ H^n(MappingCone f; ℤ₂)` with `u ⌣ u ≠ 0`.

The milestone card `M3` is recovered (see `src/HopfInvariantOne/Impl/Cohomology/Main.lean`)
by instantiating the hypothesis-carrying bundles with the independently proved
the `*Bundle` records proved by the child cards, exactly as in the flat proof-carrying split pattern.
-/

namespace HopfInvariantOne.Specs.CohomologyBundles

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology

/-- Property block (ES 1): homotopy invariance of mod 2 singular cohomology.
Homotopic continuous maps induce identical maps `f* = g*` on `H*(–; ℤ₂)`. -/
structure HomotopyInvarianceBundle : Prop where
  /-- Homotopic maps `f ≃ g` (via `ContinuousMap.Homotopy`) induce equal cohomology maps. -/
  homotopy_invariance : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      {f g : C(X, Y)}, ContinuousMap.Homotopy f g → ∀ n : ℕ,
      cohomologyMap f n = cohomologyMap g n

/-- Property block (ES 2): the long exact cohomology sequence of a pair `(X, A)`,
packaged existentially (a `Prop`-valued structure cannot carry the connecting
homomorphism `δ` as a data field). -/
structure PairExactnessBundle : Prop where
  /-- The long exact sequence
  `… → H^n(X, A) → H^n(X) → H^n(A) →δ H^{n+1}(X, A) → …` of the pair `(X, A)`. -/
  long_exact_sequence_pair :
    ∃ δ : ∀ (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ),
        SingCohomology A n →ₗ[ZMod 2] RelSingCohomology X A (n + 1),
      ∀ (X : Type) [TopologicalSpace X] (A : Set X),
        Function.Injective (relToAbsMap X A 0) ∧
        ∀ n : ℕ,
          LinearMap.range (relToAbsMap X A n) =
            LinearMap.ker (cohomologyMap (subtypeIncl A) n) ∧
          LinearMap.range (cohomologyMap (subtypeIncl A) n) = LinearMap.ker (δ X A n) ∧
          LinearMap.range (δ X A n) = LinearMap.ker (relToAbsMap X A (n + 1))

/-- Property block (ES 3): excision. If `closure U ⊆ interior A` then the inclusion
`(X ∖ U, A ∖ U) ↪ (X, A)` induces a bijection on mod 2 singular cohomology. -/
structure ExcisionBundle : Prop where
  /-- The excision isomorphism `H^n(X, A; ℤ₂) ≅ H^n(X ∖ U, A ∖ U; ℤ₂)`. -/
  excision : ∀ {X : Type} [TopologicalSpace X] (U A : Set X), closure U ⊆ interior A →
      ∀ n : ℕ, Function.Bijective
        (relCohomologyMap (X := ↑(Uᶜ : Set X)) (Y := X)
          (A := { x : ↑(Uᶜ : Set X) | (x : X) ∈ A }) (B := A)
          (subtypeIncl (Uᶜ : Set X)) (fun _ hx => hx) n)

/-- Property block (ring properties I): naturality, unit and associativity of the
Alexander–Whitney cup product on mod 2 singular cohomology. -/
structure CupStructBundle : Prop where
  /-- Naturality: `f*(x ⌣ y) = (f* x) ⌣ (f* y)`. -/
  natural : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (p q : ℕ)
      (x : SingCohomology Y p) (y : SingCohomology Y q),
      cohomologyMap f (p + q) (cupProduct p q x y) =
        cupProduct p q (cohomologyMap f p x) (cohomologyMap f q y)
  /-- Unit: `1 ⌣ x = x` and `x ⌣ 1 = x` (up to the degree identifications `0 + p = p`). -/
  unit : ∀ (X : Type) [TopologicalSpace X] (p : ℕ) (x : SingCohomology X p),
      cupProduct 0 p (cohomologyOne X) x = cohomologyCast (Nat.zero_add p).symm x ∧
      cupProduct p 0 x (cohomologyOne X) = x
  /-- Associativity: `(x ⌣ y) ⌣ z = x ⌣ (y ⌣ z)`. -/
  assoc : ∀ (X : Type) [TopologicalSpace X] (p q r : ℕ)
      (x : SingCohomology X p) (y : SingCohomology X q) (z : SingCohomology X r),
      cupProduct (p + q) r (cupProduct p q x y) z =
        cohomologyCast (Nat.add_assoc p q r).symm
          (cupProduct p (q + r) x (cupProduct q r y z))

/-- Property block (ring properties II): graded commutativity of the cup product over `ℤ₂`. -/
structure CupCommBundle : Prop where
  /-- Graded commutativity: `x ⌣ y = y ⌣ x` up to the degree identification `p + q = q + p`. -/
  comm : ∀ (X : Type) [TopologicalSpace X] (p q : ℕ)
      (x : SingCohomology X p) (y : SingCohomology X q),
      cupProduct p q x y = cohomologyCast (Nat.add_comm q p) (cupProduct q p y x)

/-- Property block (computation I): the mod 2 cohomology of the spheres
`H*(S^n; ℤ₂) ≅ ℤ₂[u]/(u²)` with `|u| = n`, for `n ≥ 1`. -/
structure SphereCohomologyBundle : Prop where
  /-- `H^k(S^n; ℤ₂) = ℤ₂` for `k ∈ {0, n}` and `0` otherwise (`n ≥ 1`). -/
  sphere : ∀ (n : ℕ), 1 ≤ n → ∀ k : ℕ,
      (k = 0 ∨ k = n → Module.finrank (ZMod 2) (SingCohomology (Sphere n) k) = 1) ∧
      (k ≠ 0 → k ≠ n → Subsingleton (SingCohomology (Sphere n) k))

/-- Property block (computation II): the mod 2 cohomology of the 2-cell complex
`S^m ∪_f E^{m+n}` (`m ≥ 1`, `n ≥ 2`) is `ℤ₂` in degrees `0, m, m+n` and zero otherwise. -/
structure TwoCellCohomologyBundle : Prop where
  /-- `H^k(S^m ∪_f E^{m+n}; ℤ₂) = ℤ₂` for `k ∈ {0, m, m+n}` and `0` otherwise. -/
  two_cell : ∀ (m n : ℕ), 1 ≤ m → 2 ≤ n → ∀ (f : C(Sphere (m + n - 1), Sphere m)) (k : ℕ),
      (k = 0 ∨ k = m ∨ k = m + n →
        Module.finrank (ZMod 2) (SingCohomology (MappingCone f) k) = 1) ∧
      (k ≠ 0 → k ≠ m → k ≠ m + n → Subsingleton (SingCohomology (MappingCone f) k))

/-- Property block (Hopf construction reduction, Adams 1960 §1.1): if `S^{n-1}` is an
`H`-space (`n ≥ 2`) then the Hopf construction `f : S^{2n-1} → S^n` has Hopf invariant one,
i.e. there is a class `u ∈ H^n(MappingCone f; ℤ₂)` with `u ⌣ u ≠ 0`. -/
structure HopfConstructionBundle : Prop where
  /-- Existence of a Hopf-invariant-one map `f : S^{2n-1} → S^n` and class `u` with `u ⌣ u ≠ 0`. -/
  hopf : ∀ (n : ℕ), 2 ≤ n → IsHSpace (Sphere (n - 1)) →
      ∃ (f : C(Sphere (2 * n - 1), Sphere n)) (u : SingCohomology (MappingCone f) n),
        cupProduct n n u u ≠ 0

end HopfInvariantOne.Specs.CohomologyBundles
