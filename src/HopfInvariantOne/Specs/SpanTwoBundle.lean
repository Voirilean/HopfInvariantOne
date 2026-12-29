import HopfInvariantOne.Specs.Chapter2ExtBundles

/-!
# Cohomological input bundles for `M8G` (spanning of `Ext_A^{2,t}(M(k), ℤ₂)`)

Two cohomological statements on the cobar complex `F(A*)` of the Milnor dual Steenrod
algebra, isolated as the flat split inputs of the card `M8G` (Adams 1960, Theorem 2.6.2,
pp. 51–52):

* `H2SpanStatement k`: graded spanning of `H²(A)` by the cocycles `h_i h_l`
  (`i ≤ l`, `l ≠ i+1`) at the cochain level, given `Basic k` and `Grading k`;
* `H3KernelStatement k`: the kernel computation in `H³(A)` for the `M₂*`/`M₃*` summands
  of the coefficient cobar complex `C^*(M(k)*)` (Adams 1960, Theorem 2.5.1(3)).
-/

namespace HopfInvariantOne.Specs.SpanTwoBundle

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.Chapter2ExtBundles

abbrev AdmPair : Type := { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≠ p.1 + 1 }

def H2SpanStatement (k : ℕ) : Prop :=
  ∀ (hB : Basic k) (hG : Grading k) (s : ℕ) (w : CobarTerm 2),
    w ∈ cobarDegreePiece 2 s → cobarDiff 2 w = 0 →
    ∃ (c : AdmPair →₀ ZMod 2) (b : CobarTerm 1),
      (∀ p ∈ c.support, 2 ^ p.1.1 + 2 ^ p.1.2 = s) ∧
      b ∈ cobarDegreePiece 1 s ∧
      w = c.sum (fun p r => r • hPairCocycle p.1.1 p.1.2) + cobarDiff 1 b

def H3KernelStatement (k : ℕ) : Prop :=
  ∀ (sX sY : ℕ), sX < 2 ^ (k + 1) → sY < 2 ^ k →
    ∀ (c d : AdmPair →₀ ZMod 2) (u : CobarTerm 2),
      (∀ p ∈ c.support, 2 ^ p.1.1 + 2 ^ p.1.2 = sX) →
      (∀ p ∈ d.support, 2 ^ p.1.1 + 2 ^ p.1.2 = sY) →
      cobarDiff 2 u =
          c.sum (fun p r => r • hPairCocycle p.1.1 p.1.2) ⊗ₜ[ZMod 2] xiOnePowTwo k +
            d.sum (fun p r => r • hPairCocycle p.1.1 p.1.2) ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1) →
      d = 0 ∧ ∀ p ∈ c.support, p.1.2 = k - 1 ∨ (p.1.1 = k - 2 ∧ p.1.2 = k)

end HopfInvariantOne.Specs.SpanTwoBundle
