import HopfInvariantOne.Specs.SecondaryOpsCore

/-!
# Deduction of `PowerOfTwoDecomposable` from Adams's Theorem 4.6.1

Formalises Adams (1960), §1.2, p. 22: given the Chapter 4 relation
(`Chapter4Relation S α σ sys`) for `k ≥ 3`, if `u ∈ H^m(X; ℤ₂)` (`m ≥ 1`)
lives in a space whose intermediate cohomology groups `H^{m+t}(X; ℤ₂)`
(`0 < t < 2^{k+1}`) are trivial, then:

1. `u` lies in the common domain `InDomain S j m u` for every pair
   `p = (i, j) : PairIdx k`, since `0 < 2^r < 2^{k+1}` for `r ≤ j ≤ k`;
2. every secondary operation value `Φ_{i,j}(u)` lies in
   `H^{m + (2^i + 2^j - 1)}(X; ℤ₂)`, which is a subsingleton because
   `0 < 2^i + 2^j - 1 < 2^{k+1}`, so every `linTerm` vanishes;
3. the indeterminacy `indeterminacy S α (Z p) (pairDeg p) (hN p) m` is a
   submodule of the same subsingleton group, hence equals `⊥`, so the
   `totalIndeterminacy` is `⊥`;
4. Theorem 4.6.1 therefore yields `Sq^{2^{k+1}} u = 0`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.FinalDeduction

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsCore
open HopfInvariantOne.Specs.PowerOfTwoDecomposability

private lemma pairDeg_sub_one_bounds {k : ℕ} (p : PairIdx k) :
    0 < pairDeg p - 1 ∧ pairDeg p - 1 < 2 ^ (k + 1) := by
  have hi_pos : 1 ≤ 2 ^ p.1.1.val := Nat.one_le_two_pow
  have hj_pos : 1 ≤ 2 ^ p.1.2.val := Nat.one_le_two_pow
  have hi_le : 2 ^ p.1.1.val ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp p.1.1.isLt)
  have hj_le : 2 ^ p.1.2.val ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp p.1.2.isLt)
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
    rw [pow_succ, mul_two]
  unfold pairDeg
  omega

/-- Adams (1960), §1.2, p. 22: deduction of `PowerOfTwoDecomposable S` from
`Chapter4Relation S α σ sys`. -/
theorem finalDeductionStatement : FinalDeductionStatement := by
  intro S _hS α σ sys hch4 k hk X _hX m hm u htriv
  obtain ⟨Z, hN, hcut, hz, hrel, a, ha, _hlin, hN1, hQ, hcong⟩ := hch4 k hk
  -- 1. `u` lies in the common domain of all secondary operations `Φ_{i,j}` (`j ≤ k`).
  have hdom : ∀ p : PairIdx k, InDomain S p.1.2.val m u := by
    intro p r hr
    have hrk : r ≤ k := le_trans hr (Nat.lt_succ_iff.mp p.1.2.isLt)
    have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
    have hlt : 2 ^ r < 2 ^ (k + 1) :=
      Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_of_le hrk)
    haveI : Subsingleton (SingCohomology X (m + 2 ^ r)) := htriv (2 ^ r) hpos hlt
    exact Subsingleton.elim _ _
  -- Specialise Theorem 4.6.1 to `u`.
  have hmem := hcong m hm u hdom
  -- 2. Every `linTerm` vanishes because `Φ_{i,j}(u)` lies in a trivial intermediate group.
  have hsum_zero :
      (∑ p : PairIdx k,
        linTerm S α (σ := σ) Z (fun p => pairDeg p) hN (fun p => p.1.2.val)
          (fun p => sys.op (Z p) (pairDeg p) (hN p) p.1.2.val (hcut p) (hz p) (hrel p))
          (2 ^ (k + 1) + 1) hN1 hQ a ha m u p) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have ⟨hpos, hlt⟩ := pairDeg_sub_one_bounds p
    haveI : Subsingleton (SingCohomology X (m + (pairDeg p - 1))) :=
      htriv (pairDeg p - 1) hpos hlt
    unfold linTerm
    have hval0 :
        (sys.op (Z p) (pairDeg p) (hN p) p.1.2.val (hcut p) (hz p) (hrel p)).val m u = 0 :=
      Subsingleton.elim _ _
    rw [hval0, map_zero, map_zero]
  -- 3. The total indeterminacy is `⊥` because each `indeterminacy` lives in a trivial group.
  have hind_bot :
      totalIndeterminacy S α Z (fun p => pairDeg p) hN (2 ^ (k + 1) + 1) hN1 hQ a ha (X := X) m = ⊥ := by
    unfold totalIndeterminacy
    rw [iSup_eq_bot]
    intro p
    have ⟨hpos, hlt⟩ := pairDeg_sub_one_bounds p
    haveI : Subsingleton (SingCohomology X (m + (pairDeg p - 1))) :=
      htriv (pairDeg p - 1) hpos hlt
    have hsub : indeterminacy S α (Z p) (pairDeg p) (hN p) (X := X) m = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x _
      exact Subsingleton.elim _ _
    rw [hsub, Submodule.map_bot]
  -- 4. Combine to deduce `Sq^{2^{k+1}} u = 0`.
  rw [hsum_zero, sub_zero, hind_bot, Submodule.mem_bot] at hmem
  exact (cohomologyCast (by rfl : m + 2 ^ (k + 1) = m + ((2 ^ (k + 1) + 1) - 1))).injective
    (by rw [map_zero]; exact hmem)

end HopfInvariantOne.Impl.SecondaryOps.FinalDeduction
