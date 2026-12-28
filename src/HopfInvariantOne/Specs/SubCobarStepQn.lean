import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Specs.TripleIndex

/-!
# Intermediate contracts for the Adams §2.5 inductive step `Q_n → Q_{n+1}`

These propositions package Adams (1960), Lemmas 2.5.2–2.5.6 (pp. 45–49),
for the flat split of card `M2E5C`. They are shared by the child cards and
by the parent reduction `SubCobarStepQn.theorem_step_qn`.
-/

open scoped TensorProduct

namespace HopfInvariantOne.Specs.SubCobarStepQn

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams
open HopfInvariantOne.Specs.TripleIndex

/-- Adams (1960), Lemma 2.5.2 (pp. 45–46): the transgressive cochains
`g_{n,i}` and `f_{n,i}` are cocycles in the sub-cobar complexes of
`A_n^* = ℤ₂[ξ₁, …, ξ_n]`, and the named `H²`/`H³` representatives of
`AdamsQnInvariant` likewise lie in those subcomplexes for `n ≥ 1`. -/
structure AdamsTransgressiveCocycles : Prop where
  g_mem : ∀ n i : ℕ, 1 ≤ n → gCocycle n i ∈ subCobar2 n
  f_mem : ∀ n i : ℕ, 1 ≤ n → fCocycle n i ∈ subCobar3 n
  g_cocycle : ∀ n i : ℕ, cobarDiff 2 (gCocycle n i) = 0
  f_cocycle : ∀ n i : ℕ, cobarDiff 3 (fCocycle n i) = 0
  hPair_mem : ∀ n i j : ℕ, 1 ≤ n → hPairCocycle i j ∈ subCobar2 n
  hTriple_mem :
    ∀ n : ℕ, ∀ t : TripleIdx, 1 ≤ n →
      hTripleCocycle t.1.1 t.1.2.1 t.1.2.2 ∈ subCobar3 n
  gH_mem : ∀ n j i : ℕ, 1 ≤ n → gHCocycle n j i ∈ subCobar3 n
  hPair_cocycle : ∀ i j : ℕ, cobarDiff 2 (hPairCocycle i j) = 0
  gH_cocycle : ∀ n j i : ℕ, cobarDiff 3 (gHCocycle n j i) = 0

/-- Adams (1960), Lemma 2.5.3(iii)–(iv) (pp. 46–47), inductive step:
from `AdamsQnInvariant n` one obtains `H¹` spanning and `H²` independence
for `Q_{n+1}`. -/
def AdamsStepH1H2Indep : Prop :=
  ∀ n : ℕ, 1 ≤ n → AdamsQnInvariant n → AdamsTransgressiveCocycles →
    (∀ z ∈ subCobar1 (n + 1), cobarDiff 1 z = 0 →
      ∃ s : Finset ℕ,
        z = ∑ i ∈ s, ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 1)) ∧
    (∀ s : Finset AdamsH2Idx, s.Nonempty →
      (∑ x ∈ s, adamsH2Cocycle (n + 1) x) ∉
        (cobarDiff 1) '' (subCobar1 (n + 1) : Set (CobarTerm 1)))

/-- Adams (1960), Lemma 2.5.4 (pp. 47–48): vanishing of `h_{i+1} h_i` in
`H²(Q_n)` for `n ≥ 2`, and the `n = 2` identity
`g_{2,i} h_{i+1} = h_{i+2}² h_i` in `H³(Q₂)` used in Lemma 2.5.6. -/
structure AdamsQnRelations : Prop where
  hSucc_h_coboundary :
    ∀ n i : ℕ, 2 ≤ n →
      ∃ u ∈ subCobar1 n, hPairCocycle i (i + 1) = cobarDiff 1 u
  g2_h_eq_triple :
    ∀ i : ℕ,
      ∃ u ∈ subCobar2 2,
        gHCocycle 2 i (i + 1) + hTripleCocycle i (i + 2) (i + 2) =
          cobarDiff 2 u

/-- Adams (1960), Lemma 2.5.6(ii) (pp. 48–49), inductive step: `H²(Q_{n+1})`
is spanned by `{g_{n+1,i}}` and `{h_j h_i | i ≤ j, j ≠ i+1}`. -/
def AdamsStepH2Span : Prop :=
  ∀ n : ℕ, 1 ≤ n → AdamsQnInvariant n →
    AdamsTransgressiveCocycles → AdamsQnRelations →
    ∀ z ∈ subCobar2 (n + 1), cobarDiff 2 z = 0 →
      ∃ s : Finset AdamsH2Idx, ∃ u ∈ subCobar1 (n + 1),
        z = (∑ x ∈ s, adamsH2Cocycle (n + 1) x) + cobarDiff 1 u

/-- Adams (1960), Lemmas 2.5.5–2.5.6(i) (pp. 48–49), inductive step:
linear independence in `H³(Q_{n+1})` of `{f_{n+1,i}}`,
`{g_{n+1,j} h_i | j ≠ i+1}`, and the surviving triple products. -/
def AdamsStepH3Indep : Prop :=
  ∀ n : ℕ, 1 ≤ n → AdamsQnInvariant n →
    AdamsTransgressiveCocycles → AdamsQnRelations →
    ∀ s : Finset AdamsH3Idx, s.Nonempty →
      (∑ x ∈ s, adamsH3Cocycle (n + 1) x) ∉
        (cobarDiff 2) '' (subCobar2 (n + 1) : Set (CobarTerm 2))

/-- Positive witness: the zero 2-cochain lies in every `subCobar2 n`. -/
theorem zero_mem_subCobar2 (n : ℕ) : (0 : CobarTerm 2) ∈ subCobar2 n :=
  Submodule.zero_mem _

/-- Negative witness: `AdamsH2Idx` is inhabited, so `h2_indep` is not vacuous. -/
theorem adamsH2Idx_nonempty : Nonempty AdamsH2Idx :=
  ⟨.g 0⟩

end HopfInvariantOne.Specs.SubCobarStepQn
