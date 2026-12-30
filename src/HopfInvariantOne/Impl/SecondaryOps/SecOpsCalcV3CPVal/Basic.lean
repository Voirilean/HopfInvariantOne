import HopfInvariantOne.Specs.SecOpsCalcV3Std

/-!
# Adams §4.5: `CPValue` from the per-cycle Theorem 4.5.1 evaluations (`M10M_SYS_CPV`)

Let `sys : SecondarySystem S α σ` be an arbitrary system of stable secondary cohomology
operations carrying the Adams (1960) Theorem 4.5.1 evaluations on the *standard* cycles
`z` of internal degree `2^k + 1` cut off at `J = k` with top coefficient `z k = Sq^1`
(the predicate `FamilyEvalStd S α σ sys`).  We verify the `CPValue` contract of
`Chapter4V2SecOpsAux` for `sys`, i.e. the values of Theorem 4.5.1 on `y^{2^k} ∈ ℂP^∞`
for every syzygy `d : SyzygyData S α k` of standard cycles.

Write `p = (i,j) ∈ PairIdx k` (so `i ≤ j`, `j ≠ i + 1`), `N = pairDeg p = 2^i + 2^j`
and `J = j`.  There are three cases.

* `i = 0`, `j = k`: the cycle `d.Z p` has internal degree `2^k + 1`, cut-off `J = k` and
  top coefficient `d.Z p k = Sq^{2^0} = Sq^1`, so `cp_value` gives
  `Φ_{0,k}(y^{2^k}) = y^{2^k + 2^{k-1}}`, the non-zero branch of `CPValue`.
* `i = 0`, `j ≠ k` (hence `j < k`): the cycle `d.Z p` has internal degree
  `2^j + 1`, cut-off `J = j` and top coefficient `d.Z p j = Sq^1`, and `j ≠ 1` because
  `j ≠ i + 1`; so `cp_vanish` (with `k := j`, `k' := k`) gives `Φ_{0,j}(y^{2^k}) = 0`.
  Note that this also covers the pairs `(0,0)` and `(0,2)`, for which no `3 ≤ j`
  hypothesis is available.
* `i ≥ 1`: then `2^i` and `2^j` are both even, so `N = pairDeg p` is even and the value
  of the operation on `y^{2^k}` lies in the odd cohomological degree
  `2·2^k + (N - 1)`, which is trivial by `ComplexProjectiveSpaceAxioms.odd_subsingleton`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3CPVal

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.Chapter4V2SecOpsAux
open HopfInvariantOne.Specs.SecOpsCalcV3Std

/-- A class of odd cohomological degree `2 * m + 1` on a space whose mod 2 cohomology
vanishes in that degree is zero (the degree `n` is transported along `hdeg`). -/
private theorem eq_zero_of_odd {X : Type} [TopologicalSpace X] {n m : ℕ} (hdeg : n = 2 * m + 1)
    (hsub : Subsingleton (SingCohomology X (2 * m + 1))) (x : SingCohomology X n) : x = 0 := by
  subst hdeg
  exact Subsingleton.elim x 0

/-- Adams 1960, §4.5: a system `sys` carrying the Theorem 4.5.1 evaluations on the standard
cycles of internal degree `2^k + 1` satisfies the `CPValue` contract of
`Chapter4V2SecOpsAux`. -/
theorem cpValueFromEvalStatement : CPValueFromEvalStatement := by
  intro P hP S hS α hα σ hσ sys hsys
  intro k hk d hstd hmil hrel CP hCP p
  -- The order relation `i ≤ j` and the exclusion `j ≠ i + 1` of `PairIdx k`.
  have hij : p.1.1.val ≤ p.1.2.val := p.2.1
  have hne : p.1.2.val ≠ p.1.1.val + 1 := p.2.2
  split_ifs with hcond
  · -- The pair `p = (0, k)`: Adams Theorem 4.5.1 gives the non-zero value.
    obtain ⟨hi0, hjk⟩ := hcond
    have hNk : pairDeg p = 2 ^ k + 1 := by
      simp only [pairDeg]
      rw [hi0, hjk, Nat.pow_zero]
      omega
    have hzp : d.Z p k = HopfInvariantOne.Specs.SteenrodAlgebra.sq 1 := by
      have h := hstd p
      rw [hjk, hi0, Nat.pow_zero] at h
      exact h
    exact hsys.cp_value k hk (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p)
      (hrel p) hNk hjk hzp CP hCP
  · by_cases hi : p.1.1.val = 0
    · -- The pair `p = (0, j)` with `j < k`: the vanishing clause of Theorem 4.5.1.
      have hjk : p.1.2.val ≠ k := fun h => hcond ⟨hi, h⟩
      have hjlt : p.1.2.val < k := by
        have h := p.1.2.isLt
        omega
      have hne1 : p.1.2.val ≠ 1 := by
        intro h
        apply hne
        omega
      have hNk : pairDeg p = 2 ^ p.1.2.val + 1 := by
        simp only [pairDeg]
        rw [hi, Nat.pow_zero]
        omega
      have hzp : d.Z p p.1.2.val = HopfInvariantOne.Specs.SteenrodAlgebra.sq 1 := by
        have h := hstd p
        rw [hi, Nat.pow_zero] at h
        exact h
      exact hsys.cp_vanish p.1.2.val k hne1 hk hjlt (d.Z p) (pairDeg p) (d.hN p) p.1.2.val
        (d.hcut p) (d.hz p) (hrel p) hNk rfl hzp CP hCP
    · -- The case `i ≥ 1`: `pairDeg p` is even and the value lies in odd degree.
      have hi1 : 1 ≤ p.1.1.val := by omega
      have hj1 : 1 ≤ p.1.2.val := by omega
      have hipow : 2 ^ p.1.1.val = 2 ^ (p.1.1.val - 1) * 2 := by
        rw [← Nat.pow_succ]
        congr 1
        omega
      have hjpow : 2 ^ p.1.2.val = 2 ^ (p.1.2.val - 1) * 2 := by
        rw [← Nat.pow_succ]
        congr 1
        omega
      have hpd : pairDeg p = 2 * (2 ^ (p.1.1.val - 1) + 2 ^ (p.1.2.val - 1)) := by
        simp only [pairDeg]
        rw [hipow, hjpow]
        ring
      have hcpos : 1 ≤ 2 ^ (p.1.1.val - 1) + 2 ^ (p.1.2.val - 1) := by
        have h1 := Nat.two_pow_pos (p.1.1.val - 1)
        have h2 := Nat.two_pow_pos (p.1.2.val - 1)
        omega
      have hdeg : 2 * 2 ^ k + (pairDeg p - 1)
          = 2 * (2 ^ k + (2 ^ (p.1.1.val - 1) + 2 ^ (p.1.2.val - 1)) - 1) + 1 := by
        rw [hpd]
        omega
      exact eq_zero_of_odd hdeg
        (hCP.odd_subsingleton (2 ^ k + (2 ^ (p.1.1.val - 1) + 2 ^ (p.1.2.val - 1)) - 1)) _

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3CPVal
