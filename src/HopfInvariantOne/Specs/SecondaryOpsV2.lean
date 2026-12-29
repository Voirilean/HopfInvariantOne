import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SteenrodSquares
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.Chapter2Ext
import HopfInvariantOne.Specs.HopfConstructionAux
import HopfInvariantOne.Specs.PowerOfTwoDecomposability

/-!
# Left-action interfaces for Adams (1960), Chapters 3 and 4 (`SecondaryOpsV2`)

Replaces `Specs.SecondaryOpsCore` by fixing the composition order in
`SteenrodActionProps.act_mul`: the Steenrod algebra `A` acts on the **left** on
mod 2 singular cohomology, so `(a * b) · x = a · (b · x)`, matching `AdemRel`
and `SteenrodSquaresAxioms.sq_adem`.  Also decouples `SuspensionStatement` from
`SteenrodActionProps`.
-/

namespace HopfInvariantOne.Specs.SecondaryOpsV2

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.HopfConstructionAux

/-! ## Graded left action of the mod 2 Steenrod algebra (Adams §3.2–3.5) -/

/-- The graded action of `A` on `H^*(–; ℤ₂)`: a homogeneous element `a ∈ A_d` acts
as a linear map raising cohomological degree by `d`. -/
structure SteenrodAction (S : SteenrodSquareOperations) where
  act : (d : ℕ) → ↥(steenrodDegreePiece d) → ∀ {X : Type} [TopologicalSpace X] (n : ℕ),
      SingCohomology X n →ₗ[ZMod 2] SingCohomology X (n + d)

/-- A graded **left** action of `A` on `H^*(–; ℤ₂)` compatible with the family `S` of
Steenrod squares: `Sq^k` acts as `S.sq k`, the action is additive, multiplicative
(`(a * b) · x = a · (b · x)`), and natural. -/
structure SteenrodActionProps (S : SteenrodSquareOperations) (α : SteenrodAction S) : Prop where
  act_sq : ∀ (k : ℕ) {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n),
      α.act k ⟨sq k, sq_mem_degreePiece k⟩ n x = S.sq k n x
  act_add : ∀ (d : ℕ) (a b : ↥(steenrodDegreePiece d)) {X : Type} [TopologicalSpace X]
      (n : ℕ) (x : SingCohomology X n),
      α.act d (a + b) n x = α.act d a n x + α.act d b n x
  act_mul : ∀ (d d' : ℕ) (a : ↥(steenrodDegreePiece d)) (b : ↥(steenrodDegreePiece d'))
      {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n)
      (hab : a.1 * b.1 ∈ steenrodDegreePiece (d + d')),
      cohomologyCast (by omega : n + (d + d') = (n + d') + d)
          (α.act (d + d') ⟨a.1 * b.1, hab⟩ n x)
        = α.act d a (n + d') (α.act d' b n x)
  act_natural : ∀ (d : ℕ) (a : ↥(steenrodDegreePiece d)) {X Y : Type} [TopologicalSpace X]
      [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) (x : SingCohomology Y n),
      α.act d a n (cohomologyMap f n x) = cohomologyMap f (n + d) (α.act d a n x)

/-- Adams (1960), §3.2–3.5: every family of Steenrod squares satisfying the
standard axioms has a compatible graded left action of `A` on mod 2 cohomology. -/
def SteenrodActionStatement : Prop :=
  ∀ (S : SteenrodSquareOperations), SteenrodSquaresAxioms S →
    ∃ α : SteenrodAction S, SteenrodActionProps S α

/-! ## Suspension and its compatibility with Steenrod squares (Adams §3.4–3.5) -/

/-- The suspension isomorphisms `H^n(X; ℤ₂) ≃ H^{n+1}(ΣX; ℤ₂)` for `n ≥ 1`. -/
structure SuspensionStructure (S : SteenrodSquareOperations) where
  susp : ∀ {X : Type} [TopologicalSpace X] (n : ℕ), 1 ≤ n →
      SingCohomology X n ≃ₗ[ZMod 2] SingCohomology (Suspension X) (n + 1)

/-- Compatibility of the suspension isomorphism with the Steenrod squares
(Adams 1960, Theorem 3.4.9 and §3.5): `S.sq k` commutes with suspension. -/
structure SuspensionProps (S : SteenrodSquareOperations) (σ : SuspensionStructure S) : Prop where
  susp_sq : ∀ {X : Type} [TopologicalSpace X] (k n : ℕ) (hn : 1 ≤ n)
      (x : SingCohomology X n),
      cohomologyCast (by omega : n + k + 1 = n + 1 + k)
          (σ.susp (n + k) (by omega) (S.sq k n x))
        = S.sq k (n + 1) (σ.susp n hn x)

/-- Adams (1960), §3.4–3.5: existence of suspension isomorphisms commuting with
the Steenrod squares. -/
def SuspensionStatement : Prop :=
  ∀ (S : SteenrodSquareOperations), SteenrodSquaresAxioms S →
    ∃ σ : SuspensionStructure S, SuspensionProps S σ

/-! ## Relations, indeterminacy and secondary operations (Adams §3.6) -/

/-- The action of the `r`-th coefficient `z r ∈ A_{N - 2^r}` of a relation of
internal degree `N` on a class of degree `n + 2^r`, cast into degree `n + N`. -/
noncomputable def coefActHigh (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N)
    {X : Type} [TopologicalSpace X] (n r : ℕ) (hr : 2 ^ r ≤ N)
    (y : SingCohomology X (n + 2 ^ r)) : SingCohomology X (n + N) :=
  cohomologyCast (by omega)
    (α.act (N - 2 ^ r) ⟨z r, (hN r).2⟩ (n + 2 ^ r) y)

/-- The `r`-th term of the relation `∑ᵣ (z r) · Sq^{2^r} = 0` of internal degree
`N`, acting on `x ∈ Hⁿ(X; ℤ₂)` and cast into degree `n + N`. -/
noncomputable def relTerm (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N)
    {X : Type} [TopologicalSpace X] (n r : ℕ) (x : SingCohomology X n) :
    SingCohomology X (n + N) :=
  if hr : 2 ^ r ≤ N then
    coefActHigh S α z N hN n r hr (S.sq (2 ^ r) n x)
  else 0

/-- Adams 1960, §3.6: the relation `∑ᵣ (z r) Sq^{2^r} = 0` of internal degree `N`
holds as an identity of operations on the mod 2 cohomology of every space. -/
def RelHolds (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n),
    ∑ r ∈ z.support, relTerm S α z N hN n r x = 0

/-- The action of `z r` on a class of degree `m + 2^r - 1`, cast into degree
`m + (N - 1)`. -/
noncomputable def coefActLow (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N)
    {X : Type} [TopologicalSpace X] (m r : ℕ) (hr : 2 ^ r ≤ N)
    (w : SingCohomology X (m + 2 ^ r - 1)) : SingCohomology X (m + (N - 1)) :=
  cohomologyCast (by have h1 : 0 < 2 ^ r := Nat.two_pow_pos r; omega)
    (α.act (N - 2 ^ r) ⟨z r, (hN r).2⟩ (m + 2 ^ r - 1) w)

/-- The indeterminacy subgroup `Q^{m+N-1}(z, X) = ∑ᵣ (z r) H^{m + 2^r - 1}(X)`
of the secondary operation associated with the cycle `z`. -/
noncomputable def indeterminacy (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N)
    {X : Type} [TopologicalSpace X] (m : ℕ) :
    Submodule (ZMod 2) (SingCohomology X (m + (N - 1))) :=
  Submodule.span (ZMod 2)
    { y | ∃ (r : ℕ) (hr : 2 ^ r ≤ N) (w : SingCohomology X (m + 2 ^ r - 1)),
        y = coefActLow S α z N hN m r hr w }

/-- Adams's Axiom 1 for the subcomplex `C(J)`: the class `u ∈ H^m(X; ℤ₂)` lies
in the domain of the secondary operation iff `Sq^{2^r} u = 0` for `0 ≤ r ≤ J`. -/
def InDomain (S : SteenrodSquareOperations) (J : ℕ) {X : Type} [TopologicalSpace X]
    (m : ℕ) (u : SingCohomology X m) : Prop :=
  ∀ r : ℕ, r ≤ J → S.sq (2 ^ r) m u = 0

/-- A stable secondary cohomology operation of degree `N - 1`, associated with
the cycle `z` of internal degree `N` and the subcomplex cutoff `J`
(Adams 1960, §3.6, Axioms 1–5). -/
structure SecondaryOp (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (z : ℕ →₀ SteenrodAlgebra) (N : ℕ)
    (hN : FreeHomogDeg z N) (J : ℕ) where
  val : ∀ {X : Type} [TopologicalSpace X] (m : ℕ),
      SingCohomology X m → SingCohomology X (m + (N - 1))
  additive : ∀ {X : Type} [TopologicalSpace X] (m : ℕ) (u v : SingCohomology X m),
      InDomain S J m u → InDomain S J m v → val m (u + v) = val m u + val m v
  natural : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (f : C(X, Y)) (m : ℕ) (u : SingCohomology Y m), InDomain S J m u →
      val m (cohomologyMap f m u) - cohomologyMap f (m + (N - 1)) (val m u) ∈
        indeterminacy S α z N hN m
  stable : ∀ {X : Type} [TopologicalSpace X] (m : ℕ) (hm : 1 ≤ m)
      (u : SingCohomology X m), InDomain S J m u →
      cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
          (σ.susp (m + (N - 1)) (by omega) (val m u)) -
        val (m + 1) (σ.susp m hm u) ∈ indeterminacy S α z N hN (m + 1)
  peterson_stein : ∀ {X : Type} [TopologicalSpace X] (A : Set X) (m : ℕ)
      (u : SingCohomology X m), InDomain S J m u →
      cohomologyMap (subtypeIncl A) m u = 0 →
      cohomologyMap (subtypeIncl A) (m + (N - 1)) (val m u) ∈
        indeterminacy S α z N hN m

/-! ## Linear combinations of secondary operations (Adams §3.7) -/

noncomputable def linTerm (S : SteenrodSquareOperations) (α : SteenrodAction S)
    {σ : SuspensionStructure S} {ι : Type}
    (Z : ι → (ℕ →₀ SteenrodAlgebra)) (Nn : ι → ℕ)
    (hZ : ∀ i, FreeHomogDeg (Z i) (Nn i)) (J : ι → ℕ)
    (op : ∀ i, SecondaryOp S α σ (Z i) (Nn i) (hZ i) (J i))
    (Q : ℕ) (hN1 : ∀ i, 1 ≤ Nn i) (hQ : ∀ i, Nn i ≤ Q)
    (a : ι → SteenrodAlgebra) (ha : ∀ i, a i ∈ steenrodDegreePiece (Q - Nn i))
    {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m) (i : ι) :
    SingCohomology X (m + (Q - 1)) :=
  cohomologyCast (by have h1 := hN1 i; have h2 := hQ i; omega)
    ((α.act (Q - Nn i) ⟨a i, ha i⟩ (m + (Nn i - 1))) ((op i).val m u))

noncomputable def totalIndeterminacy (S : SteenrodSquareOperations) (α : SteenrodAction S)
    {ι : Type} [Fintype ι] (Z : ι → (ℕ →₀ SteenrodAlgebra)) (Nn : ι → ℕ)
    (hZ : ∀ i, FreeHomogDeg (Z i) (Nn i)) (Q : ℕ) (hN1 : ∀ i, 1 ≤ Nn i)
    (hQ : ∀ i, Nn i ≤ Q) (a : ι → SteenrodAlgebra)
    (ha : ∀ i, a i ∈ steenrodDegreePiece (Q - Nn i))
    {X : Type} [TopologicalSpace X] (m : ℕ) :
    Submodule (ZMod 2) (SingCohomology X (m + (Q - 1))) :=
  ⨆ i, Submodule.map
    ((cohomologyCast (by have h1 := hN1 i; have h2 := hQ i; omega)).toLinearMap ∘ₗ
      (α.act (Q - Nn i) ⟨a i, ha i⟩ (m + (Nn i - 1))))
    (indeterminacy S α (Z i) (Nn i) (hZ i) m)

/-! ## A system of secondary operations and the Chapter 4 relation -/

structure SecondarySystem (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) where
  op : ∀ (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) (J : ℕ),
      (∀ r : ℕ, J < r → z r = 0) → IsMinimalCycle z →
      RelHolds S α z N hN → SecondaryOp S α σ z N hN J

abbrev PairIdx (k : ℕ) : Type :=
  { p : Fin (k + 1) × Fin (k + 1) // p.1.val ≤ p.2.val ∧ p.2.val ≠ p.1.val + 1 }

def pairDeg {k : ℕ} (p : PairIdx k) : ℕ :=
  2 ^ p.1.1.val + 2 ^ p.1.2.val

def Chapter4Relation (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (sys : SecondarySystem S α σ) : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
    ∃ (Z : PairIdx k → (ℕ →₀ SteenrodAlgebra))
      (hN : ∀ p, FreeHomogDeg (Z p) (pairDeg p))
      (hcut : ∀ p r, p.1.2.val < r → Z p r = 0)
      (hz : ∀ p, IsMinimalCycle (Z p))
      (hrel : ∀ p, RelHolds S α (Z p) (pairDeg p) (hN p))
      (a : PairIdx k → SteenrodAlgebra)
      (ha : ∀ p, a p ∈ steenrodDegreePiece (2 ^ (k + 1) + 1 - pairDeg p))
      (hlin : ∀ r : ℕ, ∑ p : PairIdx k, a p * Z p r = 0)
      (hN1 : ∀ p, 1 ≤ pairDeg p)
      (hQ : ∀ p, pairDeg p ≤ 2 ^ (k + 1) + 1),
      ∀ {X : Type} [TopologicalSpace X] (m : ℕ) (hm : 1 ≤ m)
        (u : SingCohomology X m),
        (∀ p : PairIdx k, InDomain S p.1.2.val m u) →
        cohomologyCast (by rfl : m + 2 ^ (k + 1) = m + ((2 ^ (k + 1) + 1) - 1))
            (S.sq (2 ^ (k + 1)) m u) -
          (∑ p : PairIdx k,
            linTerm S α (σ := σ) Z (fun p => pairDeg p) hN (fun p => p.1.2.val)
              (fun p => sys.op (Z p) (pairDeg p) (hN p) p.1.2.val (hcut p)
                (hz p) (hrel p))
              (2 ^ (k + 1) + 1) hN1 hQ a ha m u p) ∈
          totalIndeterminacy S α Z (fun p => pairDeg p) hN (2 ^ (k + 1) + 1)
            hN1 hQ a ha m

def Chapter4RelationStatement : Prop :=
  ∀ (S : SteenrodSquareOperations), SteenrodSquaresAxioms S →
    ∀ (α : SteenrodAction S), SteenrodActionProps S α →
      ∀ (σ : SuspensionStructure S), SuspensionProps S σ →
        ∃ sys : SecondarySystem S α σ, Chapter4Relation S α σ sys

end HopfInvariantOne.Specs.SecondaryOpsV2
