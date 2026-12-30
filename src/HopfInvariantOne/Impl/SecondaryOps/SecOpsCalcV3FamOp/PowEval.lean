import HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux

/-!
# Adams §4.5 (Theorem 4.5.1): from the full power formula on `ℂP^∞` to `OpEvalStd`

We prove `HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux.PowEvalStatement`: for every
family `S` of Steenrod squares satisfying the Steenrod square conditions, every compatible action
`α`, every suspension structure `σ`, every `k ≥ 3`, every standard cycle
`d : StdCycle S α k` and every operation `op : SecondaryOp S α σ d.z d.N d.hN d.J`, the
full power formula `PowFormula` (Adams 1960, Theorem 4.5.1:
`op(y^{2^k t}) = t · y^{2^k t + 2^{k-1}}` for every `t ≥ 1`) implies the evaluation
conditions `OpEvalStd`:

* the value clause is the case `t = 1`;
* for the vanishing clause with `k' > k`, we take `t = 2^{k'-k}`, which is even, so
  `t = 0` in `ℤ/2` and `op(y^{2^{k'}}) = 0`.

The only bookkeeping is arithmetic: the degree indices `2 * (2^k * 1)` and `2 * 2^k`
(respectively `2 * (2^k * 2^{k'-k})` and `2 * 2^{k'}`) are propositionally, but not
definitionally, equal.  We therefore state the power formula as a predicate `P m` of a
variable degree `m : ℕ > 0` and transport along the arithmetic equality using
`congrArg`, rather than rewriting inside the dependent application `op.val`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.PowEval

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux

/-- `cohomologyCast` does not depend on the chosen proof of the degree equality
(all proofs of a natural-number equality are definitionally equal). -/
private lemma cohomologyCast_congr {X : Type} [TopologicalSpace X] {m n : ℕ}
    (h₁ h₂ : m = n) (y : SingCohomology X m) :
    cohomologyCast h₁ y = cohomologyCast h₂ y := rfl

/-- In `ℤ/2`, the integer `2` is zero. -/
private lemma nat_two_cast_zmod2 : ((2 : ℕ) : ZMod 2) = 0 := by decide

/-- Adams 1960, §4.5 (Theorem 4.5.1): the full power formula on `ℂP^∞` implies all the
`OpEvalStd` evaluation clauses (value at `t = 1` and vanishing for `k' > k`). -/
theorem powEval : PowEvalStatement := by
  intro S α σ _hS _hα _hσ k hk d op hpow
  refine ⟨?_, ?_⟩
  · -- Value clause: evaluate `PowFormula` at `t = 1`.
    intro hNk hJk CP hCP
    -- The degree equality appearing in the power formula, uniformly in the degree `m`.
    have hcast : ∀ m : ℕ, 2 * (m + 2 ^ (k - 1)) = 2 * m + (d.N - 1) := by
      intro m
      have h1 : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← Nat.pow_succ]; congr 1; omega
      have hN : d.N - 1 = 2 ^ k := by rw [d.hNk]; simp
      rw [hN, ← h1]
      ring
    let P : ℕ → Prop := fun m =>
      op.val (2 * m) (cupPowEven CP.y m) =
        cohomologyCast (hcast m) (cupPowEven CP.y (m + 2 ^ (k - 1)))
    have hP1 : P (2 ^ k * 1) := by
      have hv := hpow CP hCP 1 (le_refl 1)
      simpa only [Nat.cast_one, one_smul] using hv
    have hgoal : P (2 ^ k) := by
      rw [show 2 ^ k = 2 ^ k * 1 from (Nat.mul_one _).symm]
      exact hP1
    exact hgoal
  · -- Vanishing clause: take `t = 2^{k' - k}`, which is even.
    intro hNk hJk k' _hk0 hk' hkk' CP hCP
    let t := 2 ^ (k' - k)
    have ht : 1 ≤ t := by
      dsimp [t]
      exact Nat.one_le_two_pow
    have hpow_eq : 2 ^ k * t = 2 ^ k' := by
      dsimp [t]
      rw [← Nat.pow_add]
      congr 1
      omega
    have ht_zero : ((t : ZMod 2)) = 0 := by
      obtain ⟨r, hr⟩ : ∃ r, k' - k = r + 1 := ⟨k' - k - 1, by omega⟩
      dsimp [t]
      rw [hr, pow_succ, Nat.cast_mul, nat_two_cast_zmod2, mul_zero]
    let P : ℕ → Prop := fun m => op.val (2 * m) (cupPowEven CP.y m) = 0
    have hPt : P (2 ^ k * t) := by
      dsimp only [P]
      have hv := hpow CP hCP t ht
      rw [ht_zero, zero_smul] at hv
      rw [hv]
      exact (cohomologyCast _).map_zero
    have hgoal : P (2 ^ k') := by
      rw [← hpow_eq]
      exact hPt
    exact hgoal

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.PowEval
