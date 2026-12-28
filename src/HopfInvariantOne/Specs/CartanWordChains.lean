import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Chain algebra for the Surjection word action on mod 2 cocycle data

Shared definitions and interface lemmas for the Leibniz rule of the explicit
Surjection-operad word action `wordAction` on cocycle data
(`HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness.WordCoboundaryStatement`).

The proof of the Leibniz rule follows the chain-level boundary computation of
McClure–Smith, *Multivariable cochain operations and little `n`-cubes*
(Proposition 2.18) and Berger–Fresse, *Combinatorial operad actions on cochains*
(§2.2, interval cut operations):

* `Chain M` is the `F₂`-vector space of chains on the full `(M-1)`-simplex
  (`Finset (Fin M)` indexes the simplices by their vertex sets).
* `conv p q` is the disjoint-union convolution (the simplicial join `∗` of
  McClure–Smith), and `bdry` is the simplicial boundary operator.
* `JoinBoundaryStatement` is the join boundary formula
  `∂(p ∗ q) = ∂p ∗ q + p ∗ ∂q + ε(p)·q + p·ε(q)`.
* `cutDiag L c` is the `L`-fold interval-cut coproduct (`AW(u)` of
  Berger–Fresse for a word with `L` letters), and `dTensor` is the tensor-product
  boundary operator; `CutDiagonalChainMapStatement` asserts that `cutDiag L` is
  a chain map.
-/

namespace HopfInvariantOne.Specs.CartanWordChains

open scoped BigOperators

/-- `M`-vertex chains over `F₂`, indexed by the vertex subsets of `Fin M`. -/
abbrev Chain (M : ℕ) : Type := Finset (Fin M) → ZMod 2

/-- Normalized chains vanish on the empty simplex. -/
def IsNorm {M : ℕ} (c : Chain M) : Prop := c ∅ = 0

/-- Boundary operator on normalized chains:
`(∂c)(U) = ∑_{x ∉ U} c(U ∪ {x})` for `U ≠ ∅`, and `(∂c)(∅) = 0`. -/
noncomputable def bdry {M : ℕ} (c : Chain M) : Chain M := by
  classical
  exact fun U => if U = ∅ then 0 else ∑ x : Fin M, if x ∈ U then 0 else c (insert x U)

/-- Disjoint-union convolution (simplicial join) of chains:
`(p ∗ q)(U) = ∑_{A ⊆ U} p A * q (U \ A)`. -/
noncomputable def conv {M : ℕ} (p q : Chain M) : Chain M := by
  classical
  exact fun U => ∑ A ∈ U.powerset, p A * q (U \ A)

/-- Degree-zero augmentation: the sum of the vertex coefficients of a chain. -/
noncomputable def aug {M : ℕ} (c : Chain M) : ZMod 2 :=
  ∑ x : Fin M, c {x}

/-- `L`-fold tensor chains on the vertex set `Fin M`. -/
abbrev TChain (L M : ℕ) : Type := (Fin L → Finset (Fin M)) → ZMod 2

/-- A tuple of vertex subsets is a cut tuple if all pieces are nonempty,
consecutive pieces are ordered (`x ≤ y` for `x ∈ S i`, `y ∈ S (i+1)`), and
consecutive pieces meet (`max (S i) = min (S (i+1))`). -/
def IsCutTuple {L M : ℕ} (S : Fin L → Finset (Fin M)) : Prop :=
  (∀ i, (S i).Nonempty) ∧
    (∀ i j : Fin L, i.val + 1 = j.val → ∀ x ∈ S i, ∀ y ∈ S j, x ≤ y) ∧
    (∀ i j : Fin L, i.val + 1 = j.val → (S i ∩ S j).Nonempty)

/-- The `L`-fold interval-cut diagonal of a chain: sum over all cuts of a
simplex into `L` ordered pieces. -/
noncomputable def cutDiag (L M : ℕ) (c : Chain M) : TChain L M := by
  classical
  exact fun S => if IsCutTuple S then c (Finset.univ.biUnion S) else 0

/-- The tensor-product boundary operator on `L`-fold tensor chains. -/
noncomputable def dTensor (L M : ℕ) (w : TChain L M) : TChain L M := by
  classical
  exact fun S => ∑ i : Fin L,
    if S i = ∅ then 0
    else ∑ x : Fin M,
      if x ∈ S i then 0 else w (Function.update S i (insert x (S i)))

/-- **Join boundary formula** (McClure–Smith, Proposition 2.18, and the
simplicial join boundary formula of Brumfiel–Medina-Mardones–Morgan §1.1.5):
for normalized chains `p`, `q` on the `(M-1)`-simplex,
`∂(p ∗ q) = ∂p ∗ q + p ∗ ∂q + ε(p)·q + p·ε(q)` over `F₂`. -/
def JoinBoundaryStatement : Prop :=
  ∀ (M : ℕ) (p q : Chain M), IsNorm p → IsNorm q →
    bdry (conv p q) =
      conv (bdry p) q + conv p (bdry q) + (fun U => aug p * q U) + (fun U => p U * aug q)

/-- **Chain map property of the interval-cut diagonal** (Berger–Fresse,
Lemma 2.2.7): the `L`-fold interval-cut coproduct `cutDiag L` commutes with the
chain boundary and the tensor-product boundary. -/
def CutDiagonalChainMapStatement : Prop :=
  ∀ (L M : ℕ) (c : Chain M), IsNorm c → dTensor L M (cutDiag L M c) = cutDiag L M (bdry c)

end HopfInvariantOne.Specs.CartanWordChains
