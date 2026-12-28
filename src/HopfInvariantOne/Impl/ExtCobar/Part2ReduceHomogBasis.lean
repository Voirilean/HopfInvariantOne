import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.SubCobarAdams

/-!
# Reduction of Adams `H²(Q_{n+1})` basis cocycles to `F²(A_n*)` (`M2D3ABBB`)

Given `AdamsQnInvariant (n + 1)` for `1 ≤ n`, every `2`-cocycle `z ∈ subCobar2 (n + 1)`
expands modulo `δ¹(F¹(A_{n+1}*))` into a finite sum of `g_{n+1, i} = δ¹[ξ_{n+2}^{2^i}]`
and `h_j h_i = [ξ₁^{2^j} | ξ₁^{2^i}]`. Absorbing the `g_{n+1, i}` terms into a coboundary
in `F¹(A*)` leaves a sum of `hPairCocycle i j ∈ subCobar2 n`.
-/

open scoped TensorProduct

namespace HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomogBasis

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams

private lemma xiOnePowTwo_mem_milnorSubalg {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (xiOnePowTwo k).1 ∈ milnorSubalg n := by
  have hxi1 : xi 1 ∈ milnorSubalg n :=
    Algebra.subset_adjoin ⟨1, le_rfl, hn, rfl⟩
  exact Subalgebra.pow_mem (milnorSubalg n) hxi1 (2 ^ k)

private lemma hPairCocycle_mem_subCobar2 {n : ℕ} (hn : 1 ≤ n) (i j : ℕ) :
    hPairCocycle i j ∈ subCobar2 n :=
  Submodule.subset_span
    ⟨xiOnePowTwo j, xiOnePowTwo i,
      xiOnePowTwo_mem_milnorSubalg hn j,
      xiOnePowTwo_mem_milnorSubalg hn i, rfl⟩

/-- Given `AdamsQnInvariant (n + 1)` (`1 ≤ n`), every `2`-cocycle in `subCobar2 (n + 1)`
is cohomologous in `F(A*)` to an element of `subCobar2 n`. -/
theorem basis_reduce_subCobar2 :
    ∀ n : ℕ, 1 ≤ n →
      AdamsQnInvariant (n + 1) →
      ∀ z : CobarTerm 2, z ∈ subCobar2 (n + 1) → cobarDiff 2 z = 0 →
        ∃ w : CobarTerm 1, z - cobarDiff 1 w ∈ subCobar2 n := by
  intro n hn hinv z hz hdz
  obtain ⟨s, u, _, hzu⟩ := hinv.h2_span z hz hdz
  let gWit : AdamsH2Idx → CobarTerm 1
    | .g i => ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo (n + 1) i : CobarTerm 1)
    | .hh _ _ _ _ => 0
  let hhPart : AdamsH2Idx → CobarTerm 2
    | .g _ => 0
    | .hh i j _ _ => hPairCocycle i j
  have hsplit : ∀ x : AdamsH2Idx,
      adamsH2Cocycle (n + 1) x = hhPart x + cobarDiff 1 (gWit x) := by
    intro x
    cases x with
    | g i =>
      change gCocycle (n + 1) i = 0 + gCocycle (n + 1) i
      rw [zero_add]
    | hh i j _ _ =>
      change hPairCocycle i j = hPairCocycle i j + cobarDiff 1 0
      rw [map_zero, add_zero]
  refine ⟨u + ∑ x ∈ s, gWit x, ?_⟩
  have heq : z - cobarDiff 1 (u + ∑ x ∈ s, gWit x) = ∑ x ∈ s, hhPart x := by
    rw [hzu, map_add, map_sum]
    have hsum : ∑ x ∈ s, adamsH2Cocycle (n + 1) x =
        (∑ x ∈ s, hhPart x) + ∑ x ∈ s, cobarDiff 1 (gWit x) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => hsplit x)
    rw [hsum]
    abel
  rw [heq]
  apply Submodule.sum_mem
  intro x _
  cases x with
  | g _ =>
    exact Submodule.zero_mem _
  | hh i j _ _ =>
    exact hPairCocycle_mem_subCobar2 hn i j

end HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomogBasis
