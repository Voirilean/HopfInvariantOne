import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SteenrodSquares
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.Chapter2Ext
import HopfInvariantOne.Specs.HopfConstructionAux

/-!
# Shared hypothesis bundles for the milestone `M10`: stable secondary cohomology operations

Immutable hypothesis bundles used to split the milestone `M10` (*Adams Chapter 3–4: stable
secondary cohomology operations and decomposability of `Sq^{2^{k+1}}` for `k ≥ 3`*) into
independent, concurrently workable `PROOF` cards, exactly as in the flat proof-carrying split
pattern used for `M1`–`M4`.

The mathematical content is J. F. Adams, *On the non-existence of elements of Hopf invariant
one*, Annals of Math. **72** (1960), 20–104, Chapters 3 and 4 (paper pages 52–103, PDF pages
34–85 of `docs/shared/papers/Adams1960-HopfInvariantOne.pdf`).

* `SteenrodActionData` / `SteenrodActionProps` / `SteenrodActionBundle`: the graded right action
  of the mod 2 Steenrod algebra `A` on `H*(–; ℤ₂)` and the suspension isomorphism, compatible
  with the Steenrod squares (§3.2–§3.5, Theorems 3.4.6, 3.4.9);
* `coefActHigh`, `relTerm`, `RelHolds`: a *relation between primary operations*
  `∑ᵣ (z r) Sq^{2^r} = 0` carried by a cycle `z` of the partial minimal resolution of `ℤ₂`
  over `A` (§2.2, §4.2, pp. 87–89), required to hold as an identity of operations;
* `indeterminacy`, `InDomain`, `SecondaryOp`: a stable secondary cohomology operation
  associated with the pair `(d₁, z)`, i.e. Adams' Axioms 1–5 (§3.6, pp. 68–74), with cosets of
  Axiom 2 represented by choosing cohomology representatives;
* `SecondaryExistenceStatement` (Theorem 3.6.1), `SecondaryUniquenessStatement`
  (Theorem 3.6.2), `linTerm`, `totalIndeterminacy`, `SecondaryLinearityStatement`
  (Theorem 3.7.1);
* `ParticularOperationsStatement` (§4.2 with Lemma 2.2.2) and `Chapter4ConclusionStatement`
  (§4.3–§4.6: Lemmas 4.3.1–4.3.4, Theorems 4.4.1, 4.5.1, 4.6.1 and the deduction of §1.2, p. 22).

Degrees follow Adams' convention: a relation of internal degree `N` (so `deg (z r) + 2^r = N`)
yields a secondary operation of degree `N - 1`, whose indeterminacy is
`∑ᵣ (z r) H^{m + 2^r - 1}(X) ⊆ H^{m + N - 1}(X)`.
-/


namespace HopfInvariantOne.Specs.SecondaryOpsBundles

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.HopfConstructionAux

/-! ### The graded `A`-action on cohomology and suspension (Adams §3.2–§3.5) -/

structure SteenrodActionData (S : SteenrodSquareOperations) where
  act : (d : ℕ) → ↥(steenrodDegreePiece d) → ∀ {X : Type} [TopologicalSpace X] (n : ℕ),
      SingCohomology X n →ₗ[ZMod 2] SingCohomology X (n + d)
  susp : ∀ {X : Type} [TopologicalSpace X] (n : ℕ),
      SingCohomology X n ≃ₗ[ZMod 2] SingCohomology (Suspension X) (n + 1)

structure SteenrodActionProps (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (α : SteenrodActionData S) : Prop where
  act_sq : ∀ (k : ℕ) {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n),
      α.act k ⟨sq k, sq_mem_degreePiece k⟩ n x = S.sq k n x
  act_add : ∀ (d : ℕ) (a b : ↥(steenrodDegreePiece d)) {X : Type} [TopologicalSpace X] (n : ℕ)
      (x : SingCohomology X n), α.act d (a + b) n x = α.act d a n x + α.act d b n x
  act_mul : ∀ (d d' : ℕ) (a : ↥(steenrodDegreePiece d)) (b : ↥(steenrodDegreePiece d'))
      {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n)
      (hab : a.1 * b.1 ∈ steenrodDegreePiece (d + d')),
      cohomologyCast (by omega : n + (d + d') = (n + d) + d')
          (α.act (d + d') ⟨a.1 * b.1, hab⟩ n x)
        = α.act d' b (n + d) (α.act d a n x)
  act_natural : ∀ (d : ℕ) (a : ↥(steenrodDegreePiece d)) {X Y : Type} [TopologicalSpace X]
      [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) (x : SingCohomology Y n),
      α.act d a n (cohomologyMap f n x) = cohomologyMap f (n + d) (α.act d a n x)
  susp_sq : ∀ (k : ℕ) {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n),
      cohomologyCast (by omega : n + k + 1 = n + 1 + k) (α.susp (n + k) (S.sq k n x))
        = S.sq k (n + 1) (α.susp n x)


/-! ### Secondary operations associated with a minimal-resolution cycle (Adams §3.6, §4.2) -/

/-- The action of the `r`-th coefficient `z r ∈ A_{N - 2^r}` of a relation of internal degree `N`
on a class of degree `n + 2^r`, cast into degree `n + N`. -/
noncomputable def coefActHigh (S : SteenrodSquareOperations) (α : SteenrodActionData S)
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) {X : Type} [TopologicalSpace X]
    (n r : ℕ) (hr : 2 ^ r ≤ N) (y : SingCohomology X (n + 2 ^ r)) :
    SingCohomology X (n + N) :=
  cohomologyCast (by omega)
    ((α.act (N - 2 ^ r) ⟨z r, (hN r).2⟩ (n + 2 ^ r)) y)

/-- The `r`-th term of the relation `∑ᵣ (z r) · Sq^{2^r} = 0` of internal degree `N`, acting on
`x ∈ Hⁿ(X; ℤ₂)` and cast into degree `n + N`. -/
noncomputable def relTerm (S : SteenrodSquareOperations) (α : SteenrodActionData S)
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) {X : Type} [TopologicalSpace X]
    (n r : ℕ) (x : SingCohomology X n) : SingCohomology X (n + N) :=
  if hr : 2 ^ r ≤ N then coefActHigh S α z N hN n r hr (S.sq (2 ^ r) n x) else 0

/-- Adams 1960, §3.6 and §4.2: the relation `∑ᵣ (z r) Sq^{2^r} = 0` of internal degree `N` holds
as an identity of operations on the mod 2 cohomology of every space. -/
def RelHolds (S : SteenrodSquareOperations) (α : SteenrodActionData S)
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n),
    ∑ r ∈ z.support, relTerm S α z N hN n r x = 0

/-- The action of the `r`-th coefficient `z r ∈ A_{N - 2^r}` of a relation of internal degree `N`
on a class of degree `m + 2^r - 1`, cast into degree `m + N - 1`. -/
noncomputable def coefActLow (S : SteenrodSquareOperations) (α : SteenrodActionData S)
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) {X : Type} [TopologicalSpace X]
    (m r : ℕ) (hr : 2 ^ r ≤ N) (w : SingCohomology X (m + 2 ^ r - 1)) :
    SingCohomology X (m + (N - 1)) :=
  cohomologyCast (by have h1 : 0 < 2 ^ r := Nat.two_pow_pos r; omega)
    ((α.act (N - 2 ^ r) ⟨z r, (hN r).2⟩ (m + 2 ^ r - 1)) w)

/-- The indeterminacy subgroup `Q^{m+N-1}(z, X) = ∑ᵣ (z r) H^{m + 2^r - 1}(X)` of the secondary
operation associated with the cycle `z` of internal degree `N` (Adams §3.6, Axiom 2). -/
noncomputable def indeterminacy (S : SteenrodSquareOperations) (α : SteenrodActionData S)
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) {X : Type} [TopologicalSpace X]
    (m : ℕ) : Submodule (ZMod 2) (SingCohomology X (m + (N - 1))) :=
  Submodule.span (ZMod 2)
    { y | ∃ (r : ℕ) (hr : 2 ^ r ≤ N) (w : SingCohomology X (m + 2 ^ r - 1)),
        y = coefActLow S α z N hN m r hr w }

/-- The "definedness" (Axiom 1) predicate: the class `u ∈ H^m(X)` lies in the domain of the
secondary operation associated with the cycle `z`, i.e. `Sq^{2^r} u = 0` for all `r` with
`2^r ≤ N` (Adams §3.6, p. 70). -/
def InDomain (S : SteenrodSquareOperations) (N : ℕ) {X : Type} [TopologicalSpace X]
    (m : ℕ) (u : SingCohomology X m) : Prop :=
  ∀ r : ℕ, 2 ^ r ≤ N → S.sq (2 ^ r) m u = 0

/-- A stable secondary cohomology operation associated with the cycle `z` of internal degree `N`
(Adams 1960, §3.6, Axioms 1–5), represented by choosing cohomology representatives of the cosets
of Axiom 2. -/
structure SecondaryOp (S : SteenrodSquareOperations) (α : SteenrodActionData S)
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) where
  /-- The value `Φ(u) ∈ H^{m+N-1}(X)` of the operation on `u ∈ H^m(X)` (Axioms 1 and 2). -/
  val : ∀ {X : Type} [TopologicalSpace X] (m : ℕ),
      SingCohomology X m → SingCohomology X (m + (N - 1))
  /-- Axiom 3: naturality, modulo the indeterminacy. -/
  natural : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (m : ℕ)
      (u : SingCohomology Y m), InDomain S N m u →
      val m (cohomologyMap f m u) - cohomologyMap f (m + (N - 1)) (val m u) ∈
        indeterminacy S α z N hN m
  /-- Axiom 4: stability under suspension, modulo the indeterminacy. -/
  stable : ∀ {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m),
      InDomain S N m u →
      cohomologyCast (by omega) (α.susp (m + (N - 1)) (val m u)) - val (m + 1) (α.susp m u) ∈
        indeterminacy S α z N hN (m + 1)
  /-- Axiom 5: the Peterson–Stein relation. -/
  peterson_stein : ∀ {X : Type} [TopologicalSpace X] (A : Set X) (m : ℕ)
      (u : SingCohomology X m), InDomain S N m u → cohomologyMap (subtypeIncl A) m u = 0 →
      cohomologyMap (subtypeIncl A) (m + (N - 1)) (val m u) ∈ indeterminacy S α z N hN m


/-! ### The hypothesis bundles of the flat split of the milestone `M10` -/

/-- Adams 1960, §3.2–§3.5 (Theorems 3.4.6, 3.4.9 and §3.5): the graded right action of the mod 2
Steenrod algebra `A` on the mod 2 cohomology of every space, together with the suspension
isomorphism `Hⁿ(X) ≅ H^{n+1}(ΣX)`, both compatible with the given family `S` of Steenrod squares. -/
def SteenrodActionBundle (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S) : Prop :=
  ∃ (α : SteenrodActionData S), SteenrodActionProps S hS α

/-- Adams 1960, Theorem 3.6.1 (existence): for every cycle `z` of the partial minimal resolution
of internal degree `N` whose relation `∑ᵣ (z r) Sq^{2^r} = 0` holds as an identity of operations,
there is a stable secondary operation associated with the pair `(d₁, z)`. -/
def SecondaryExistenceStatement (S : SteenrodSquareOperations)
    (α : SteenrodActionData S) : Prop :=
  ∀ (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N),
    IsMinimalCycle z → RelHolds S α z N hN → Nonempty (SecondaryOp S α z N hN)

/-- Adams 1960, Theorem 3.6.2 (uniqueness): two stable secondary operations associated with the
same pair `(d₁, z)` differ by a primary operation, namely the action of an element
`c ∈ A_{N-1}` representing a class of `(Coker d₁)_{N-1}`. -/
def SecondaryUniquenessStatement (S : SteenrodSquareOperations)
    (α : SteenrodActionData S) : Prop :=
  ∀ (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N)
      (op op' : SecondaryOp S α z N hN) {X : Type} [TopologicalSpace X] (m : ℕ)
      (u : SingCohomology X m), InDomain S N m u →
      ∃ (c : ↥(steenrodDegreePiece (N - 1))),
        op'.val m u - op.val m u - α.act (N - 1) c m u ∈ indeterminacy S α z N hN m

/-- The `i`-th term `aᵢ Φᵢ(u)` of a linear combination of secondary operations, cast into
degree `m + Q - 1` (Adams 1960, §3.7, p. 75). -/
noncomputable def linTerm (S : SteenrodSquareOperations) (α : SteenrodActionData S)
    {ι : Type} (Z : ι → (ℕ →₀ SteenrodAlgebra)) (Nn : ι → ℕ) (hZ : ∀ i, FreeHomogDeg (Z i) (Nn i))
    (Q : ℕ) (hN1 : ∀ i, 1 ≤ Nn i) (hQ : ∀ i, Nn i ≤ Q) (a : ι → SteenrodAlgebra)
    (ha : ∀ i, a i ∈ steenrodDegreePiece (Q - Nn i))
    (op : ∀ i, SecondaryOp S α (Z i) (Nn i) (hZ i)) {X : Type} [TopologicalSpace X] (m : ℕ)
    (u : SingCohomology X m) (i : ι) : SingCohomology X (m + (Q - 1)) :=
  cohomologyCast (by have h1 := hN1 i; have h2 := hQ i; omega)
    ((α.act (Q - Nn i) ⟨a i, ha i⟩ (m + (Nn i - 1))) ((op i).val m u))

/-- The total indeterminacy `∑ᵢ aᵢ Q^{m + Nᵢ - 1}(zᵢ, X)` of a linear combination of secondary
operations (Adams 1960, §3.7, p. 75). -/
noncomputable def totalIndeterminacy (S : SteenrodSquareOperations) (α : SteenrodActionData S)
    {ι : Type} [Fintype ι] (Z : ι → (ℕ →₀ SteenrodAlgebra)) (Nn : ι → ℕ)
    (hZ : ∀ i, FreeHomogDeg (Z i) (Nn i)) (Q : ℕ) (hN1 : ∀ i, 1 ≤ Nn i) (hQ : ∀ i, Nn i ≤ Q)
    (a : ι → SteenrodAlgebra) (ha : ∀ i, a i ∈ steenrodDegreePiece (Q - Nn i))
    {X : Type} [TopologicalSpace X] (m : ℕ) :
    Submodule (ZMod 2) (SingCohomology X (m + (Q - 1))) :=
  ⨆ i, Submodule.map
    ((cohomologyCast (by have h1 := hN1 i; have h2 := hQ i; omega)).toLinearMap ∘ₗ
      (α.act (Q - Nn i) ⟨a i, ha i⟩ (m + (Nn i - 1))))
    (indeterminacy S α (Z i) (Nn i) (hZ i) m)

/-- Adams 1960, Theorem 3.7.1 (linearity in the cycle): if the cycles `zᵢ` of internal degrees
`Nᵢ` and the coefficients `aᵢ ∈ A_{Q - Nᵢ}` satisfy `∑ᵢ aᵢ zᵢ = 0` in `C₁`, then for every class `u`
in the domain of all the `Φᵢ` the linear combination `∑ᵢ aᵢ Φᵢ(u)` is, modulo the total
indeterminacy, the primary operation given by an element `c ∈ A_{Q-1}`. -/
def SecondaryLinearityStatement (S : SteenrodSquareOperations)
    (α : SteenrodActionData S) : Prop :=
  ∀ (ι : Type) [Fintype ι] (Z : ι → (ℕ →₀ SteenrodAlgebra)) (Nn : ι → ℕ)
    (hZ : ∀ i, FreeHomogDeg (Z i) (Nn i)) (hN1 : ∀ i, 1 ≤ Nn i)
    (op : ∀ i, SecondaryOp S α (Z i) (Nn i) (hZ i))
    (Q : ℕ) (a : ι → SteenrodAlgebra) (ha : ∀ i, a i ∈ steenrodDegreePiece (Q - Nn i))
    (hQ : ∀ i, Nn i ≤ Q), (∀ r : ℕ, ∑ i, a i * Z i r = 0) →
    ∀ {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m),
      (∀ i, InDomain S (Nn i) m u) →
      ∃ (c : ↥(steenrodDegreePiece (Q - 1))),
        (∑ i, linTerm S α Z Nn hZ Q hN1 hQ a ha op m u i) - α.act (Q - 1) c m u ∈
          totalIndeterminacy S α Z Nn hZ Q hN1 hQ a ha m

/-- Adams 1960, §4.2 (pp. 87–89) with Lemma 2.2.2: for all `0 ≤ i ≤ j` with `j ≠ i + 1` the
minimal-resolution cycle `z_{i,j} = Sq^{2^i} c_j + ∑_{r<j} b_r c_r` of internal degree
`2^i + 2^j` yields a relation which holds as an identity of operations; the associated secondary
operation `Φ_{i,j}` has degree `2^i + 2^j - 1` and is defined on classes `u` with
`Sq^{2^r} u = 0` for `r ≤ j`. -/
def ParticularOperationsStatement (S : SteenrodSquareOperations)
    (α : SteenrodActionData S) : Prop :=
  ∀ (i j : ℕ), i ≤ j → j ≠ i + 1 →
    ∃ (z : ℕ →₀ SteenrodAlgebra) (hN : FreeHomogDeg z (2 ^ i + 2 ^ j)),
      IsMinimalCycle z ∧ z j = HopfInvariantOne.Specs.SteenrodAlgebra.sq (2 ^ i) ∧ (∀ r : ℕ, j < r → z r = 0) ∧
      RelHolds S α z (2 ^ i + 2 ^ j) hN

/-- Adams 1960, §4.3–§4.6 (Lemmas 4.3.1–4.3.4, Theorems 4.4.1, 4.5.1, 4.6.1) and the deduction of
§1.2, p. 22: for `k ≥ 3`, `Sq^{2^{k+1}}` is decomposable in terms of the secondary operations
`Φ_{i,j}` (`0 ≤ i ≤ j ≤ k`, `j ≠ i + 1`), hence vanishes on every class `u ∈ H^m(X; ℤ₂)` with
`Sq^{2^r} u = 0` for `0 < r ≤ k` whose intermediate cohomology groups `H^{m+t}(X; ℤ₂)`,
`0 < t < 2^{k+1}`, are trivial. -/
def Chapter4ConclusionStatement (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (α : SteenrodActionData S) (hEx : SecondaryExistenceStatement S α)
    (hUni : SecondaryUniquenessStatement S α) (hLin : SecondaryLinearityStatement S α)
    (hPart : ParticularOperationsStatement S α) : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
    ∀ (X : Type) [TopologicalSpace X] (m : ℕ), 1 ≤ m →
      ∀ (u : SingCohomology X m),
        (∀ r : ℕ, 0 < r → r ≤ k → S.sq (2 ^ r) m u = 0) →
        (∀ t : ℕ, 0 < t → t < 2 ^ (k + 1) → Subsingleton (SingCohomology X (m + t))) →
          S.sq (2 ^ (k + 1)) m u = 0

end HopfInvariantOne.Specs.SecondaryOpsBundles
