import HopfInvariantOne.Specs.SingularCohomology
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic

/-!
# Combinatorial model of the cochain-level Cartan defect

This file isolates the purely combinatorial content of the cochain-level
Cartan coboundary theorem for Steenrod's cup-`i` products
(`HopfInvariantOne.Specs.SteenrodSquares.CartanCoboundaryStatement`).

On a finite vertex set `Fin n` we consider arbitrary coefficient functions
`a, b : Finset (Fin n) → ZMod 2` subject to the simplicial cocycle relations
`IsCocycleData`.  The `i`-regular pairs of Steenrod's cup-`i` formula are
encoded by the set-theoretic predicate `IsRegularPair` (Steenrod 1947, p. 293;
Medina-Mardones, arXiv:1810.06505, §9.1; cf. the characterization of
`i`-regular pairs in `Impl.SteenrodSquares.Coboundary`).

`cartanDefectComb` is the resulting combinatorial Cartan defect in degree
`p + q + K`, and `CombCartanWitnessStatement` asserts that this finite
defect is a coboundary in the sense that it admits a *local witness*: a
function of the cocycle data on a single `(p+q+K-1)`-simplex whose alternating
sum over the faces of a `(p+q+K)`-simplex equals the defect.  This is the
combinatorial core of the effective Cartan formula of A. M. Medina-Mardones
(`arXiv:1907.12113`, Theorem 10).
-/

namespace HopfInvariantOne.Specs.SteenrodSquares.CartanComb

open scoped BigOperators

/-- Simplicial cocycle relations for `m`-cochain data on the vertex set `Fin n`:
the alternating sum over the faces of every `(m+1)`-simplex vanishes. -/
def IsCocycleData (m n : ℕ) (a : Finset (Fin n) → ZMod 2) : Prop :=
  ∀ U : Finset (Fin n), U.card = m + 2 → (∑ x ∈ U, a (U.erase x)) = 0

/-- Set-theoretic characterization of an `i`-regular pair `(A, B)` inside a
face `W`: `A ∪ B = W`, `|A ∩ B| = i + 1`, and on `W \ (A ∩ B)` membership
alternates with the parity of the number of intersection points below. -/
def IsRegularPair {n : ℕ} (i : ℕ) (W A B : Finset (Fin n)) : Prop :=
  A ∪ B = W ∧ (A ∩ B).card = i + 1 ∧
    ∀ x ∈ W, x ∉ A ∩ B → (x ∈ A ↔ Even (((A ∩ B).filter (· < x)).card))

/-- Combinatorial expansion of the `i`-th cup product of two coefficient
functions on a face `W`: sum over `i`-regular pairs `(A, B)` spanning `W`
with `|A| = r + 1` and `|B| = s + 1` of `f A * g B`. -/
noncomputable def cupIComb {n : ℕ} (i r s : ℕ)
    (f g : Finset (Fin n) → ZMod 2) (W : Finset (Fin n)) : ZMod 2 := by
  classical
  exact ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
    if IsRegularPair i W A B ∧ A.card = r + 1 ∧ B.card = s + 1
    then f A * g B else 0

/-- The combinatorial Cartan defect in degree `p + q + K` on the vertex set
`Fin (p + q + K + 1)`: the cup-`(p+q-K)` square of `a ⌣ b` plus the sum over
`t = 0, …, K` of `(a ⌣_{p-t} a) ⌣ (b ⌣_{q-(K-t)} b)` evaluated on the
front and back faces of the simplex. -/
noncomputable def cartanDefectComb (p q K : ℕ) (hK : K ≤ p + q)
    (a b : Finset (Fin (p + q + K + 1)) → ZMod 2) : ZMod 2 := by
  classical
  exact cupIComb (p + q - K) (p + q) (p + q)
      (fun A => cupIComb 0 p q a b A) (fun A => cupIComb 0 p q a b A) Finset.univ +
    ∑ t ∈ Finset.range (K + 1),
      if ht : t ≤ p ∧ K - t ≤ q then
        cupIComb (p - t) p p a a
            (Finset.univ.filter (fun x : Fin (p + q + K + 1) => x.val ≤ p + t)) *
          cupIComb (q - (K - t)) q q b b
            (Finset.univ.filter (fun x : Fin (p + q + K + 1) => p + t ≤ x.val))
      else 0

/-- Restriction of vertex data along the face omitting the vertex `v`. -/
noncomputable def restrictData {N : ℕ} (v : Fin (N + 1))
    (a : Finset (Fin (N + 1)) → ZMod 2) : Finset (Fin N) → ZMod 2 :=
  fun S => a (S.map (Fin.succAboveOrderEmb v).toEmbedding)

/-- **Combinatorial core of the cochain-level Cartan formula**: for every
`p, q, K` with `K ≤ p + q` and `p + q + K > 0`, the combinatorial Cartan
defect on `Fin (p + q + K + 1)` admits a local witness function `F` of the
cocycle data on a single `(p + q + K - 1)`-simplex. -/
def CombCartanWitnessStatement : Prop :=
  ∀ (p q K : ℕ) (hK : K ≤ p + q) (hpos : 0 < p + q + K),
    ∃ F : (Finset (Fin (p + q + K)) → ZMod 2) ×
        (Finset (Fin (p + q + K)) → ZMod 2) → ZMod 2,
      ∀ (a b : Finset (Fin (p + q + K + 1)) → ZMod 2),
        IsCocycleData p (p + q + K + 1) a →
        IsCocycleData q (p + q + K + 1) b →
          (∑ v : Fin (p + q + K + 1), F (restrictData v a, restrictData v b))
            = cartanDefectComb p q K hK a b

end HopfInvariantOne.Specs.SteenrodSquares.CartanComb
