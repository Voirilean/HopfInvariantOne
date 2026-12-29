import HopfInvariantOne.Specs.SecOpsAlgSpan
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum

/-!
# Milnor pairing normalization of expansions of `Sq^{2^k+1}` (`M10L_SECOPS_ALG_NORM`)

Proves `HopfInvariantOne.Specs.SecOpsAlgSpan.PairNormIdentity`
(Adams 1960, §4.2, Lemma 2.2.2 and §4.6, p. 99).

If `Sq^{2^k+1}` is expanded through the powers `Sq^{2^i}` for `0 ≤ i ≤ k-2`
with coefficients `a i ∈ A_{2^k+1-2^i}`, then the coefficient `a 0` has Milnor
pairing `1` against `ξ₁^{2^k}`.

The proof pairs the expansion with `ξ₁^{2^k+1}` (degree `2^k+1`) instead of
`ξ₁^{2^k}`: by the Milnor coproduct and the binomial formula
`P(ξ₁^N, a * Sq^m) = C(N, N-m) P(ξ₁^{N-m}, a)`, all terms with `i ≥ 1` carry
an even binomial coefficient `C(2^k+1, 2^k+1-2^i) ≡ 0 (mod 2)`, while the
`i = 0` term carries `C(2^k+1, 2^k) = 2^k+1 ≡ 1 (mod 2)`.
-/

set_option linter.dupNamespace false

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgNorm

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts

/-- `ξ₁^n` is the Milnor monomial of exponent `n` at the variable `ξ₁`. -/
private lemma xi1_pow_eq (n : ℕ) : (xi 1 : MilnorDual) ^ n =
    MvPolynomial.monomial (Finsupp.single (1 : ℕ+) n) 1 := by
  rw [show (xi 1 : MilnorDual) = MvPolynomial.X (1 : ℕ+) from xi_pos Nat.one_pos]
  rw [MvPolynomial.X_pow_eq_monomial]

/-- Coproduct expansion of `ξ₁^N`:
`φ(ξ₁^N) = ∑_{j=0}^N C(N,j) ξ₁^j ⊗ ξ₁^{N-j}`. -/
private lemma milnorComul_xi1_pow (N : ℕ) :
    milnorComul ((xi 1 : MilnorDual) ^ N) =
      ∑ j ∈ Finset.range (N + 1),
        (((xi 1 : MilnorDual) ^ j) ⊗ₜ[ZMod 2] ((xi 1 : MilnorDual) ^ (N - j))) *
          (Nat.choose N j : TensorProduct (ZMod 2) MilnorDual MilnorDual) := by
  rw [map_pow, milnorComul_xi_one]
  rw [add_pow ((xi 1 : MilnorDual) ⊗ₜ[ZMod 2] (1 : MilnorDual))
    (1 ⊗ₜ[ZMod 2] (xi 1 : MilnorDual)) N]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_mul_tmul]
  simp only [one_pow, mul_one, one_mul]

private lemma evalTensorPairing_tmul
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (a b : SteenrodAlgebra) (p q : MilnorDual) :
    evalTensorPairing P a b (p ⊗ₜ[ZMod 2] q) = P p a * P q b := rfl

private lemma evalTensorPairing_mul_natCast
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (a b : SteenrodAlgebra)
    (x : TensorProduct (ZMod 2) MilnorDual MilnorDual) (c : ℕ) :
    evalTensorPairing P a b
        (x * (c : TensorProduct (ZMod 2) MilnorDual MilnorDual)) =
      (c : ZMod 2) • evalTensorPairing P a b x := by
  have hcast : (c : TensorProduct (ZMod 2) MilnorDual MilnorDual) =
      algebraMap (ZMod 2) _ (c : ZMod 2) := by
    rw [map_natCast]
  rw [hcast, mul_comm, ← Algebra.smul_def, map_smul]

/-- The Milnor dual evaluation on `Sq^m`: `P(ξ₁^r, Sq^m) = 1` iff `r = m`. -/
private lemma P_xi1_pow_sq (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (r m : ℕ) :
    P ((xi 1 : MilnorDual) ^ r) (HopfInvariantOne.Specs.SteenrodAlgebra.sq m) =
      if r = m then 1 else 0 := by
  rw [xi1_pow_eq r, hP.monomial_sq]
  by_cases h : r = m
  · subst h; simp
  · simp only [h, if_false]
    refine if_neg ?_
    intro hh
    exact h (by
      have := congrArg (fun f : ℕ+ →₀ ℕ => f 1) hh
      simpa using this)

/-- The Milnor pairing binomial formula: for `m ≤ N`,
`P(ξ₁^N, a * Sq^m) = C(N, N-m) · P(ξ₁^{N-m}, a)`. -/
private lemma P_xi1_pow_mul_sq
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (N m : ℕ) (hm : m ≤ N) (a : SteenrodAlgebra) :
    P ((xi 1 : MilnorDual) ^ N)
        (a * HopfInvariantOne.Specs.SteenrodAlgebra.sq m) =
      (Nat.choose N (N - m) : ZMod 2) • P ((xi 1 : MilnorDual) ^ (N - m)) a := by
  have hcop := hP.coprod ((xi 1 : MilnorDual) ^ N) a
    (HopfInvariantOne.Specs.SteenrodAlgebra.sq m)
  rw [milnorComul_xi1_pow N] at hcop
  rw [hcop]
  rw [map_sum]
  have hterm : ∀ j ∈ Finset.range (N + 1),
      evalTensorPairing P a (HopfInvariantOne.Specs.SteenrodAlgebra.sq m)
          ((((xi 1 : MilnorDual) ^ j) ⊗ₜ[ZMod 2] ((xi 1 : MilnorDual) ^ (N - j))) *
            (Nat.choose N j : TensorProduct (ZMod 2) MilnorDual MilnorDual)) =
        (Nat.choose N j : ZMod 2) •
          (P ((xi 1 : MilnorDual) ^ j) a *
            P ((xi 1 : MilnorDual) ^ (N - j))
              (HopfInvariantOne.Specs.SteenrodAlgebra.sq m)) := by
    intro j hj
    rw [evalTensorPairing_mul_natCast, evalTensorPairing_tmul]
  rw [Finset.sum_congr rfl hterm]
  have hterm2 : ∀ j ∈ Finset.range (N + 1),
      (Nat.choose N j : ZMod 2) •
          (P ((xi 1 : MilnorDual) ^ j) a *
            P ((xi 1 : MilnorDual) ^ (N - j))
              (HopfInvariantOne.Specs.SteenrodAlgebra.sq m)) =
        (Nat.choose N j : ZMod 2) •
          (P ((xi 1 : MilnorDual) ^ j) a * (if N - j = m then 1 else 0)) := by
    intro j hj
    rw [P_xi1_pow_sq P hP (N - j) m]
  rw [Finset.sum_congr rfl hterm2]
  rw [Finset.sum_eq_single (N - m)]
  · have hsub : N - (N - m) = m := by omega
    rw [hsub, if_pos rfl, mul_one]
  · intro j hj hjne
    have hjlt : j < N + 1 := Finset.mem_range.mp hj
    have hjm : N - j ≠ m := by omega
    rw [if_neg hjm, mul_zero, smul_zero]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_range]
    omega

/-- In `(ℤ/2)[X]`, `p + p = 0`. -/
private lemma poly_add_self (p : Polynomial (ZMod 2)) : p + p = 0 := by
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
  exact (by decide : ∀ z : ZMod 2, z + z = 0) _

/-- Frobenius in `(ℤ/2)[X]`: `(X + 1)^{2^i} = X^{2^i} + 1`. -/
private lemma X_add_one_pow_two_pow (i : ℕ) :
    (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ i) = Polynomial.X ^ (2 ^ i) + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, pow_two]
    let q : Polynomial (ZMod 2) := Polynomial.X ^ (2 ^ i)
    have h1 : (q + 1) * (q + 1) = q * q + (q + q) + 1 := by ring
    change (q + 1) * (q + 1) = Polynomial.X ^ (2 ^ i * 2) + 1
    rw [h1, poly_add_self q, add_zero]
    dsimp only [q]
    rw [← pow_add, mul_two]

private lemma X_add_one_pow_two_pow_add_one (k : ℕ) :
    (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ k + 1) =
      Polynomial.X ^ (2 ^ k + 1) + Polynomial.X ^ (2 ^ k) + Polynomial.X + 1 := by
  rw [pow_add, X_add_one_pow_two_pow, pow_one]
  rw [add_mul, mul_add, mul_one, one_mul]
  rw [show Polynomial.X ^ (2 ^ k) * Polynomial.X = Polynomial.X ^ (2 ^ k + 1) from by
    rw [← pow_succ Polynomial.X (2 ^ k)]]
  ring

/-- `C(2^k+1, 2^k) = 2^k+1 ≡ 1 (mod 2)` for `k ≥ 1`. -/
private lemma choose_two_pow_add_one_eq_one {k : ℕ} (hk : 1 ≤ k) :
    (Nat.choose (2 ^ k + 1) (2 ^ k) : ZMod 2) = 1 := by
  have hcoeff := congrArg (fun p : Polynomial (ZMod 2) => p.coeff (2 ^ k))
    (X_add_one_pow_two_pow_add_one k)
  dsimp only at hcoeff
  rw [Polynomial.coeff_X_add_one_pow] at hcoeff
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h2k_gt1 : 2 ^ k ≠ 1 := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have : (2 : ℕ) = 2 ^ 1 := by norm_num
    omega
  have hne_succ : 2 ^ k ≠ 2 ^ k + 1 := by omega
  have hne0 : 2 ^ k ≠ 0 := ne_of_gt h2k_pos
  have h1ne : 1 ≠ 2 ^ k := h2k_gt1.symm
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_one] at hcoeff
  rw [if_neg hne_succ] at hcoeff
  rw [if_neg h1ne] at hcoeff
  rw [if_neg hne0] at hcoeff
  simp only [if_true, zero_add, add_zero] at hcoeff
  exact hcoeff

/-- For `1 ≤ i ≤ k-2`, `C(2^k+1, 2^k+1-2^i) ≡ 0 (mod 2)`. -/
private lemma choose_two_pow_add_one_sub_eq_zero {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k - 2) :
    (Nat.choose (2 ^ k + 1) (2 ^ k + 1 - 2 ^ i) : ZMod 2) = 0 := by
  have hk3 : 3 ≤ k := by omega
  have hcoeff := congrArg (fun p : Polynomial (ZMod 2) => p.coeff (2 ^ k + 1 - 2 ^ i))
    (X_add_one_pow_two_pow_add_one k)
  dsimp only at hcoeff
  rw [Polynomial.coeff_X_add_one_pow] at hcoeff
  have h2i_pos : 0 < 2 ^ i := Nat.two_pow_pos i
  have h2i_ge2 : 2 ≤ 2 ^ i := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi1
  have hle : 2 ^ i ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) hik
  have hlt_k2 : 2 ^ (k - 2) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlt : 2 ^ i < 2 ^ k := lt_of_le_of_lt hle hlt_k2
  have hr_ne0 : 2 ^ k + 1 - 2 ^ i ≠ 0 := by omega
  have hr_ne1 : 2 ^ k + 1 - 2 ^ i ≠ 1 := by omega
  have hr_rev1 : 1 ≠ 2 ^ k + 1 - 2 ^ i := hr_ne1.symm
  have hr_nek : 2 ^ k + 1 - 2 ^ i ≠ 2 ^ k := by omega
  have hr_neks : 2 ^ k + 1 - 2 ^ i ≠ 2 ^ k + 1 := by omega
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_one] at hcoeff
  rw [if_neg hr_neks] at hcoeff
  rw [if_neg hr_nek] at hcoeff
  rw [if_neg hr_rev1] at hcoeff
  rw [if_neg hr_ne0] at hcoeff
  simp only [zero_add, add_zero] at hcoeff
  exact hcoeff

/-- Proof of `HopfInvariantOne.Specs.SecOpsAlgSpan.PairNormIdentity`. -/
theorem pairNormIdentity :
    HopfInvariantOne.Specs.SecOpsAlgSpan.PairNormIdentity := by
  intro P hP k hk a ha hsum
  have hsqN : P ((xi 1 : MilnorDual) ^ (2 ^ k + 1))
      (HopfInvariantOne.Specs.SteenrodAlgebra.sq (2 ^ k + 1)) = 1 := by
    have h := P_xi1_pow_sq P hP (2 ^ k + 1) (2 ^ k + 1)
    simpa using h
  have hsum' : P ((xi 1 : MilnorDual) ^ (2 ^ k + 1))
      (∑ i ∈ Finset.range (k - 1), a i * HopfInvariantOne.Specs.SteenrodAlgebra.sq (2 ^ i)) =
      P ((xi 1 : MilnorDual) ^ (2 ^ k + 1))
        (HopfInvariantOne.Specs.SteenrodAlgebra.sq (2 ^ k + 1)) := by
    rw [hsum]
  rw [hsqN] at hsum'
  rw [map_sum] at hsum'
  have hterm : ∀ i ∈ Finset.range (k - 1),
      P ((xi 1 : MilnorDual) ^ (2 ^ k + 1))
          (a i * HopfInvariantOne.Specs.SteenrodAlgebra.sq (2 ^ i)) =
        (Nat.choose (2 ^ k + 1) (2 ^ k + 1 - 2 ^ i) : ZMod 2) •
          P ((xi 1 : MilnorDual) ^ (2 ^ k + 1 - 2 ^ i)) (a i) := by
    intro i hi
    have hilt : i < k - 1 := Finset.mem_range.mp hi
    have hle : 2 ^ i ≤ 2 ^ k + 1 := by
      have h1 : 2 ^ i ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    exact P_xi1_pow_mul_sq P hP (2 ^ k + 1) (2 ^ i) hle (a i)
  rw [Finset.sum_congr rfl hterm] at hsum'
  have hcollapse : (∑ i ∈ Finset.range (k - 1),
        (Nat.choose (2 ^ k + 1) (2 ^ k + 1 - 2 ^ i) : ZMod 2) •
          P ((xi 1 : MilnorDual) ^ (2 ^ k + 1 - 2 ^ i)) (a i)) =
      (Nat.choose (2 ^ k + 1) (2 ^ k + 1 - 2 ^ 0) : ZMod 2) •
        P ((xi 1 : MilnorDual) ^ (2 ^ k + 1 - 2 ^ 0)) (a 0) := by
    refine Finset.sum_eq_single 0 ?_ ?_
    · intro i hi hne
      have hilt : i < k - 1 := Finset.mem_range.mp hi
      have hi1 : 1 ≤ i := by omega
      have hik : i ≤ k - 2 := by omega
      have hzero := choose_two_pow_add_one_sub_eq_zero (k := k) (i := i) hi1 hik
      rw [hzero, zero_smul]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega
  rw [hcollapse] at hsum'
  have hpow0 : (2 : ℕ) ^ 0 = 1 := by norm_num
  have hNsub : 2 ^ k + 1 - 2 ^ 0 = 2 ^ k := by
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    rw [hpow0]; omega
  rw [hNsub] at hsum'
  have hch := choose_two_pow_add_one_eq_one (k := k) (by omega)
  rw [hch, one_smul] at hsum'
  rw [xi1_pow_eq (2 ^ k)] at hsum'
  exact hsum'

end HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgNorm
