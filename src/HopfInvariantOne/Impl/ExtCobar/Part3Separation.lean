import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.TripleIndex
import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Impl.ExtCobar.SubCobarExhaustion
import HopfInvariantOne.Impl.ExtCobar.SubCobarBaseQ1
import HopfInvariantOne.Impl.ExtCobar.SubCobarStepQn

/-!
# Separation of Surviving Triple Products in `H^3(A)` (`M2E5`)

Assembles `M2E5A` (cobar exhaustion `F²(A*) = ⋃_{n ≥ 1} F²(A_n*)`),
`M2E5B` (base case `AdamsQnInvariant 1`), and `M2E5C` (inductive step
`AdamsQnInvariant n → AdamsQnInvariant (n + 1)`) to prove that distinct
surviving triple products `s ≠ t` have distinct classes in `H^3(A)`
(Adams 1960, Theorem 2.5.1(3), p. 45).
-/

namespace HopfInvariantOne.Impl.ExtCobar.Part3Separation

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.TripleIndex
open HopfInvariantOne.Specs.SubCobarAdams

private lemma sub_eq_add_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have hy : y + y = 0 := by
    have h2 : (2 : ZMod 2) • y = 0 := by rw [h2z, zero_smul]
    rwa [two_smul] at h2
  have hneg : -y = y := (eq_neg_of_add_eq_zero_left hy).symm
  rw [sub_eq_add_neg, hneg]

private lemma adamsQnInvariant_all : ∀ n : ℕ, 1 ≤ n → AdamsQnInvariant n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    cases k with
    | zero => exact HopfInvariantOne.Impl.ExtCobar.SubCobarBaseQ1.theorem_base_q1
    | succ m =>
      exact HopfInvariantOne.Impl.ExtCobar.SubCobarStepQn.theorem_step_qn
        (m + 1) (by omega) (ih (by omega))

/-- Adams (1960), Theorem 2.5.1(3): distinct surviving triple products of equal weight
have distinct classes in `H^3(A)`. -/
theorem theorem_separation :
    ∀ s t : TripleIdx, s ≠ t → tripleWeight s = tripleWeight t →
      tripleClass s ≠ tripleClass t := by
  intro s t hne _ heq
  have hquot :
      (Submodule.Quotient.mk (⟨hTripleCocycle s.1.1 s.1.2.1 s.1.2.2,
          hTripleCocycle_isCocycle s.1.1 s.1.2.1 s.1.2.2⟩ : LinearMap.ker (cobarDiff 3)) :
        CobarCohomology 3) =
      Submodule.Quotient.mk (⟨hTripleCocycle t.1.1 t.1.2.1 t.1.2.2,
          hTripleCocycle_isCocycle t.1.1 t.1.2.1 t.1.2.2⟩ : LinearMap.ker (cobarDiff 3)) := by
    simpa [tripleClass, hClass, cobarCup, cobarMul, hTripleCocycle] using heq
  rw [Submodule.Quotient.eq] at hquot
  rcases hquot with ⟨u, hu⟩
  have hdiff : cobarDiff 2 u =
      hTripleCocycle s.1.1 s.1.2.1 s.1.2.2 + hTripleCocycle t.1.1 t.1.2.1 t.1.2.2 := by
    have hval := congrArg Subtype.val hu
    change cobarDiff 2 u =
      hTripleCocycle s.1.1 s.1.2.1 s.1.2.2 - hTripleCocycle t.1.1 t.1.2.1 t.1.2.2 at hval
    rwa [sub_eq_add_zmod2] at hval
  obtain ⟨n, hn1, hun⟩ :=
    HopfInvariantOne.Impl.ExtCobar.SubCobarExhaustion.theorem_exhaustion u
  have hinv := adamsQnInvariant_all n hn1
  classical
  have hidx_ne : AdamsH3Idx.triple s ≠ AdamsH3Idx.triple t := by
    intro h
    exact hne (AdamsH3Idx.triple.inj h)
  let S : Finset AdamsH3Idx := {AdamsH3Idx.triple s, AdamsH3Idx.triple t}
  have hSne : S.Nonempty := ⟨AdamsH3Idx.triple s, by simp [S]⟩
  have hsum : (∑ x ∈ S, adamsH3Cocycle n x) =
      hTripleCocycle s.1.1 s.1.2.1 s.1.2.2 + hTripleCocycle t.1.1 t.1.2.1 t.1.2.2 := by
    simp [S, Finset.sum_pair hidx_ne, adamsH3Cocycle]
  have hmem : (∑ x ∈ S, adamsH3Cocycle n x) ∈
      (cobarDiff 2) '' (subCobar2 n : Set (CobarTerm 2)) := by
    refine ⟨u, hun, ?_⟩
    rw [hdiff, hsum]
  exact hinv.h3_indep S hSne hmem

end HopfInvariantOne.Impl.ExtCobar.Part3Separation
