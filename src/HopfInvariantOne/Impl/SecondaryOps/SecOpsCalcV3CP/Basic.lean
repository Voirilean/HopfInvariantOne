import HopfInvariantOne.Specs.SecOpsCalcV3Aux

/-!
# Adams §4.5: `CPValue` for the assembled system (`M10M_SYS_CP`)

Given a family `f : PhiFamily S α σ` of particular stable secondary operations
`Φ_{0,k}` together with the `FamilyProps` evaluations of Adams (1960), Theorem 4.5.1
(`cp_value`: `Φ_{0,k}(y^{2^k}) = y^{2^k + 2^{k-1}}`; `cp_vanish`: `Φ_{0,k}(y^{2^{k'}}) = 0`
for `k' > k`), we verify the `CPValue` contract for the system `assembleSystem S α σ f`
assembled from `f` (Adams 1960, §4.5, Theorem 4.5.1).

For `p = (i,j) ∈ PairIdx k` one has `pairDeg p = 2^i + 2^j` and the cut-off `J = j`.
The assembled operation is the particular operation `Φ_{0,j}` exactly when `3 ≤ j` and
`pairDeg p = 2^j + 1`, i.e. exactly when `i = 0` and `3 ≤ j`; it is the zero operation
otherwise.  The pair `(0,k)` is handled by `cp_value`, the pairs `(0,j)` with
`3 ≤ j < k` by `cp_vanish`, and every other pair by the vanishing of the zero operation.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3CP

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.Chapter4V2SecOpsAux
open HopfInvariantOne.Specs.SecOpsCalcV3Aux

/-- The system `assembleSystem S α σ f` assembled from a family `f` satisfying the Adams
Theorem 4.5.1 evaluations satisfies the `CPValue` contract. -/
theorem cpStatement : CPStatement := by
  intro P hP S hS α hα σ hσ f hf
  intro k hk d hstd hmil hrel CP hCP p
  -- Write `p = (i, j)` with `i, j : Fin (k+1)` and destruct the `Fin` values.
  obtain ⟨⟨i, j⟩, hij, hne⟩ := p
  obtain ⟨iv, hiv⟩ := i
  obtain ⟨jv, hjv⟩ := j
  simp only [assembleSystem]
  split_ifs
  · rename_i hJ hif
    -- particular operation branch, `p = (0, k)`: `cp_value`
    obtain ⟨h3j, hNj⟩ := hJ
    obtain ⟨hi0, hjk⟩ := hif
    subst jv
    let q : PairIdx k := ⟨(⟨iv, hiv⟩, ⟨k, hjv⟩), hij, hne⟩
    have hNk : pairDeg q = 2 ^ k + 1 := hNj
    have hval := hf.cp_value k hk (d.Z q) (pairDeg q) (d.hN q) k
      (d.hcut q) (d.hz q) (hrel q) hNk rfl CP hCP
    exact hval
  · rename_i hJ hif
    -- particular operation branch, `p = (iv, jv)` with `3 ≤ jv < k`: `cp_vanish`
    obtain ⟨h3j, hNj⟩ := hJ
    have hpow : 2 ^ iv = 1 := by
      have hNj' := hNj
      simp only [pairDeg] at hNj'
      omega
    have hi0 : iv = 0 :=
      Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by simpa using hpow)
    have hjne : jv ≠ k := fun h => hif ⟨hi0, h⟩
    have hjlt : jv < k := by
      have := hjv
      omega
    exact hf.cp_vanish jv k h3j hjlt (d.Z ⟨(⟨iv, hiv⟩, ⟨jv, hjv⟩), hij, hne⟩)
      (pairDeg ⟨(⟨iv, hiv⟩, ⟨jv, hjv⟩), hij, hne⟩)
      (d.hN ⟨(⟨iv, hiv⟩, ⟨jv, hjv⟩), hij, hne⟩)
      jv (d.hcut ⟨(⟨iv, hiv⟩, ⟨jv, hjv⟩), hij, hne⟩)
      (d.hz ⟨(⟨iv, hiv⟩, ⟨jv, hjv⟩), hij, hne⟩)
      (hrel ⟨(⟨iv, hiv⟩, ⟨jv, hjv⟩), hij, hne⟩) hNj rfl CP hCP
  · rename_i hJ hif
    -- zero operation branch, `p = (0, k)`: impossible, the assumption `hJ` would hold
    exfalso
    obtain ⟨hi0, hjk⟩ := hif
    subst iv
    subst jv
    apply hJ
    constructor
    · exact hk
    · simp only [pairDeg]
      omega
  · -- zero operation branch, `p ≠ (0, k)`: both sides vanish
    rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3CP
