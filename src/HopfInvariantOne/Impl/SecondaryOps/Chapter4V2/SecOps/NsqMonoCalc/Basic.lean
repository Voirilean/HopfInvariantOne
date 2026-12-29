import HopfInvariantOne.Specs.SecOpsAlgSpanNsqPlan

/-!
# Monomial calculus of the dual contractions on the Milnor dual `A*`

This file proves `HopfInvariantOne.Specs.SecOpsAlgSpan.MonoCalc` from the divided-power
calculus `HopfInvariantOne.Specs.SecOpsAlgSpan.DualCalc`:

`∂^k(ξ_j^m) = C(m,k) · ξ_j^(m-k) · ξ_(j-1)^(2k)` for `j ≥ 1` (with `ξ_0 = 1`).

The proof is by induction on `m`, using the Leibniz rule `hc.mul_apply` and the values on
the Milnor generators `hc.xi_apply`.  (Adams 1960, Theorem 2.4.1(ii) and §4.2 pp. 87–89.)
-/

set_option linter.dupNamespace false

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqMonoCalc

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SecOpsAlgSpan

/-- The contraction `∂^k` kills `1` for `k ≥ 1`. -/
private lemma dualContraction_one_eq_zero (k : ℕ) (hk : 1 ≤ k) :
    dualContraction k (1 : MilnorDual) = 0 := by
  unfold dualContraction
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one]
  rw [Algebra.TensorProduct.one_def, TensorProduct.map_tmul]
  change (TensorProduct.rid (ZMod 2) MilnorDual)
      ((1 : MilnorDual) ⊗ₜ[ZMod 2] (xiOneCoeff k (1 : MilnorDual))) = 0
  rw [TensorProduct.rid_tmul]
  rw [show xiOneCoeff k (1 : MilnorDual) =
      MvPolynomial.coeff (Finsupp.single (1 : ℕ+) k) 1 from rfl]
  rw [MvPolynomial.coeff_one]
  have hne : (0 : ℕ+ →₀ ℕ) ≠ Finsupp.single (1 : ℕ+) k := by
    intro h
    have hval := congrArg (fun f : ℕ+ →₀ ℕ => f 1) h
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same] at hval
    omega
  simp [hne]

/-- Associativity helper: `(a^p * b^q) * a = a^(p+1) * b^q`. -/
private lemma mul_pow_succ_right_assoc (a b : MilnorDual) (p q : ℕ) :
    (a ^ p * b ^ q) * a = a ^ (p + 1) * b ^ q := by
  rw [mul_assoc, mul_comm (b ^ q) a, ← mul_assoc, ← pow_succ]

/-- Combining the second exponent: `b^(2(k-1)) * b^2 = b^(2k)` for `k ≥ 1`. -/
private lemma pow_two_mul_pred_mul (b : MilnorDual) {k : ℕ} (hk : 1 ≤ k) :
    b ^ (2 * (k - 1)) * b ^ 2 = b ^ (2 * k) := by
  rw [← pow_add]
  congr 1
  omega

/-- Monomial calculus of the contractions `∂^k` on a single Milnor generator power. -/
private theorem xi_pow_apply_of_dualCalc (hc : DualCalc) (j : ℕ) (hj : 1 ≤ j) :
    ∀ (m k : ℕ),
      dualContraction k ((xi j) ^ m) =
        (Nat.choose m k : ZMod 2) • ((xi j) ^ (m - k) * (xi (j - 1)) ^ (2 * k)) := by
  intro m
  induction m with
  | zero =>
      intro k
      rw [pow_zero]
      by_cases hk : k = 0
      · subst hk
        simp [hc.zero_apply]
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
        rw [Nat.choose_eq_zero_of_lt hkpos, Nat.cast_zero, zero_smul]
        exact dualContraction_one_eq_zero k (by omega)
  | succ m ih =>
      intro k
      rw [pow_succ, hc.mul_apply]
      by_cases hk0 : k = 0
      · subst hk0
        simp [hc.zero_apply, pow_succ]
      · have hk : 1 ≤ k := by omega
        have hxi : ∀ i ∈ Finset.range (k + 1),
            dualContraction i ((xi j) ^ m) * dualContraction (k - i) (xi j) =
              if k - i = 0 then dualContraction i ((xi j) ^ m) * xi j
              else if k - i = 1 then
                dualContraction i ((xi j) ^ m) * (xi (j - 1)) ^ 2
              else 0 := by
          intro i _
          rw [hc.xi_apply j (k - i) hj]
          by_cases h0 : k - i = 0
          · simp [h0]
          · by_cases h1 : k - i = 1
            · simp [h0, h1]
            · simp [h0, h1]
        rw [Finset.sum_congr rfl hxi]
        have hsub : ({k - 1, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]
          rcases hx with rfl | rfl <;> omega
        have hcollapse :
            ∑ x ∈ Finset.range (k + 1),
                (if k - x = 0 then dualContraction x ((xi j) ^ m) * xi j
                 else if k - x = 1 then
                   dualContraction x ((xi j) ^ m) * (xi (j - 1)) ^ 2
                 else 0)
              = ∑ x ∈ ({k - 1, k} : Finset ℕ),
                (if k - x = 0 then dualContraction x ((xi j) ^ m) * xi j
                 else if k - x = 1 then
                   dualContraction x ((xi j) ^ m) * (xi (j - 1)) ^ 2
                 else 0) := by
          symm
          refine Finset.sum_subset hsub ?_
          intro x hxrange hxnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
          obtain ⟨hx1, hx2⟩ := hxnot
          have hxle : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hxrange)
          have hne0 : k - x ≠ 0 := by omega
          have hne1 : k - x ≠ 1 := by omega
          simp [hne0, hne1]
        rw [hcollapse, Finset.sum_pair (by omega : k - 1 ≠ k)]
        have hk1 : k - (k - 1) = 1 := by omega
        simp only [Nat.sub_self, if_true, hk1, show (1 : ℕ) ≠ 0 by norm_num, if_false]
        rw [ih (k - 1), ih k]
        by_cases hle : k ≤ m
        · have hT2 : ((Nat.choose m (k - 1) : ZMod 2) •
              ((xi j) ^ (m - (k - 1)) * (xi (j - 1)) ^ (2 * (k - 1)))) *
              (xi (j - 1)) ^ 2
            = (Nat.choose m (k - 1) : ZMod 2) •
              ((xi j) ^ (m + 1 - k) * (xi (j - 1)) ^ (2 * k)) := by
            rw [smul_mul_assoc, mul_assoc, pow_two_mul_pred_mul (xi (j - 1)) hk]
            rw [show m - (k - 1) = m + 1 - k by omega]
          have hT1 : ((Nat.choose m k : ZMod 2) •
              ((xi j) ^ (m - k) * (xi (j - 1)) ^ (2 * k))) * xi j
            = (Nat.choose m k : ZMod 2) •
              ((xi j) ^ (m + 1 - k) * (xi (j - 1)) ^ (2 * k)) := by
            rw [smul_mul_assoc, mul_pow_succ_right_assoc]
            rw [show m - k + 1 = m + 1 - k by omega]
          rw [hT2, hT1, ← add_smul]
          have hnat : Nat.choose m (k - 1) + Nat.choose m k = Nat.choose (m + 1) k := by
            have h := Nat.choose_succ_succ m (k - 1)
            have hk1' : k - 1 + 1 = k := by omega
            simp only [Nat.succ_eq_add_one] at h
            rw [hk1'] at h
            exact h.symm
          have hcast : (Nat.choose m (k - 1) : ZMod 2) + (Nat.choose m k : ZMod 2)
              = (Nat.choose (m + 1) k : ZMod 2) := by
            rw [← Nat.cast_add, hnat]
          rw [hcast]
        · have hkm : m < k := Nat.lt_of_not_le hle
          have hc1 : Nat.choose m k = 0 := Nat.choose_eq_zero_of_lt hkm
          rw [hc1, Nat.cast_zero, zero_smul, zero_mul, add_zero]
          by_cases hkeq : k = m + 1
          · rw [hkeq]
            have hc2 : Nat.choose m (m + 1 - 1) = 1 := by
              rw [Nat.add_sub_cancel]
              exact Nat.choose_self m
            rw [hc2]
            have hexp : m - (m + 1 - 1) = 0 := by omega
            rw [hexp]
            rw [show 2 * (m + 1 - 1) = 2 * m by omega]
            rw [show 2 * (m + 1) = 2 * m + 2 by omega]
            rw [pow_add]
            simp
          · have hk2 : m + 1 < k := by omega
            have hc2 : Nat.choose m (k - 1) = 0 :=
              Nat.choose_eq_zero_of_lt (by omega : m < k - 1)
            have hc3 : Nat.choose (m + 1) k = 0 := Nat.choose_eq_zero_of_lt hk2
            rw [hc2, hc3]
            simp

/-- **Card `M10L_SECOPS_ALG_SPAN_P2D_NSQ_MONO`**: the monomial calculus of the dual
contractions `∂^k = dualContraction k` on the Milnor dual `A* = ℤ₂[ξ₁, ξ₂, …]`,
derived from the divided-power calculus `DualCalc` (Adams 1960, Theorem 2.4.1(ii)
and §4.2 pp. 87–89). -/
theorem ofDualCalc (hc : DualCalc) : MonoCalc where
  xi_pow_apply := fun j m k hj => xi_pow_apply_of_dualCalc hc j hj m k

end HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqMonoCalc
