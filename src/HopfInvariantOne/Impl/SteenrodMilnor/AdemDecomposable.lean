import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Basic
import HopfInvariantOne.Specs.SteenrodAlgebra

/-!
# Adem Decomposability of `Sqⁿ` for Non-Powers of Two (`M1F`)

Proves Adams (1960), §1.2 (pp. 21–22): for every `n ≥ 1` that is not a power of `2`,
`Sqⁿ` belongs to `steenrodDecomposable n`.

## Proof Outline
1. Let `i = Nat.log 2 n`. Since `n ≥ 1` and `n ≠ 2^i`, we have `2^i < n < 2^(i+1)`.
2. Put `b = 2^i` and `a = n - 2^i`, so `0 < a < b < 2b` and `a + b = n`.
3. In `Polynomial (ZMod 2)`, `(X + 1)^(2^i) = X^(2^i) + 1`, whence
   `(Nat.choose (2^i) k : ZMod 2) = 0` for all `0 < k < 2^i`. By Pascal's identity
   and induction on `a < 2^i`, `(Nat.choose (2^i - 1) a : ZMod 2) = 1`.
4. Applying `sq_adem` to `(a, b)` gives
   `sq a * sq b = (∑_{c=1}^{a/2} ...) + (Nat.choose (b - 1) a : ZMod 2) • (sq n * sq 0)`,
   so `sq n = sq a * sq b - ∑_{c=1}^{a/2} C(b - c - 1, a - 2c) • (sq (n - c) * sq c)`.
   Every term on the right lies in `steenrodDecomposable n`.
-/

namespace HopfInvariantOne.Impl.SteenrodMilnor.AdemDecomposable

open HopfInvariantOne.Specs.SteenrodAlgebra

private lemma zmod2_add_self (x : Polynomial (ZMod 2)) : x + x = 0 := by
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h _

private lemma X_add_one_pow_two_pow (i : ℕ) :
    (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ i) = Polynomial.X ^ (2 ^ i) + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, pow_two]
    let q : Polynomial (ZMod 2) := Polynomial.X ^ (2 ^ i)
    have h1 : (q + 1) * (q + 1) = q * q + (q + q) + 1 := by ring
    change (q + 1) * (q + 1) = Polynomial.X ^ (2 ^ i * 2) + 1
    rw [h1, zmod2_add_self q, add_zero]
    dsimp only [q]
    rw [← pow_add, mul_two]

private lemma choose_two_pow_cast_zmod2 {i k : ℕ} (hk0 : 0 < k) (hki : k < 2 ^ i) :
    (Nat.choose (2 ^ i) k : ZMod 2) = 0 := by
  have hcoeff := congrArg (fun p : Polynomial (ZMod 2) => p.coeff k) (X_add_one_pow_two_pow i)
  dsimp only at hcoeff
  rw [Polynomial.coeff_X_add_one_pow] at hcoeff
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one] at hcoeff
  have h1 : k ≠ 2 ^ i := Nat.ne_of_lt hki
  have h2 : k ≠ 0 := Nat.ne_of_gt hk0
  simp [h1, h2, h2.symm] at hcoeff
  exact hcoeff

private lemma choose_two_pow_sub_one_cast_zmod2 {i a : ℕ} (ha : a < 2 ^ i) :
    (Nat.choose (2 ^ i - 1) a : ZMod 2) = 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have ha_lt : a < 2 ^ i := Nat.lt_of_succ_lt ha
    have hprev : (Nat.choose (2 ^ i - 1) a : ZMod 2) = 1 := ih ha_lt
    have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hpascal : Nat.choose (2 ^ i) (a + 1) =
        Nat.choose (2 ^ i - 1) a + Nat.choose (2 ^ i - 1) (a + 1) := by
      have h : Nat.choose (2 ^ i - 1 + 1) (a + 1) =
          Nat.choose (2 ^ i - 1) a + Nat.choose (2 ^ i - 1) (a + 1) :=
        Nat.choose_succ_succ (2 ^ i - 1) a
      rwa [Nat.sub_add_cancel hpos] at h
    have hzero : (Nat.choose (2 ^ i) (a + 1) : ZMod 2) = 0 :=
      choose_two_pow_cast_zmod2 (Nat.succ_pos a) ha
    rw [hpascal, Nat.cast_add, hprev] at hzero
    have h1 : (Nat.choose (2 ^ i - 1) (a + 1) : ZMod 2) = -1 := eq_neg_of_add_eq_zero_right hzero
    simpa using h1

private lemma sq_mul_sq_mem_decomposable {a b n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = n) :
    Specs.SteenrodAlgebra.sq a * Specs.SteenrodAlgebra.sq b ∈ steenrodDecomposable n :=
  Submodule.subset_span ⟨a, b, ha, hb, hab, Specs.SteenrodAlgebra.sq a, sq_mem_degreePiece a, rfl⟩

/-- `Sqⁿ` is decomposable for every `n ≥ 1` that is not a power of `2`
(Adams 1960, §1.2, pp. 21–22). -/
theorem sq_mem_decomposable_of_not_pow_two (n : ℕ) (hn : 1 ≤ n) (hpow : ∀ r : ℕ, n ≠ 2 ^ r) :
    Specs.SteenrodAlgebra.sq n ∈ steenrodDecomposable n := by
  let i := Nat.log 2 n
  have hle : 2 ^ i ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt_succ : n < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hlt : 2 ^ i < n := lt_of_le_of_ne hle (Ne.symm (hpow i))
  let b := 2 ^ i
  let a := n - 2 ^ i
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := Nat.two_pow_pos i
  have hab_eq : a + b = n := by omega
  have ha_lt_b : a < b := by
    have h2 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
    omega
  have ha_lt_2b : a < 2 * b := by omega
  have hadem := sq_adem ha_pos ha_lt_2b
  rw [Finset.sum_range_succ'] at hadem
  simp only [Nat.sub_zero, Nat.mul_zero, sq_zero, mul_one, hab_eq] at hadem
  have hcoeff : (Nat.choose (b - 1) a : ZMod 2) = 1 :=
    choose_two_pow_sub_one_cast_zmod2 ha_lt_b
  rw [hcoeff, one_smul] at hadem
  have hsqn : Specs.SteenrodAlgebra.sq n =
      Specs.SteenrodAlgebra.sq a * Specs.SteenrodAlgebra.sq b -
      ∑ k ∈ Finset.range (a / 2),
        (Nat.choose (b - (k + 1) - 1) (a - 2 * (k + 1)) : ZMod 2) •
          (Specs.SteenrodAlgebra.sq (n - (k + 1)) * Specs.SteenrodAlgebra.sq (k + 1)) := by
    rw [hadem, add_sub_cancel_left]
  rw [hsqn]
  refine Submodule.sub_mem _ (sq_mul_sq_mem_decomposable ha_pos hb_pos hab_eq) ?_
  refine Submodule.sum_mem _ ?_
  intro k hk
  rw [Finset.mem_range] at hk
  refine Submodule.smul_mem _ _ ?_
  exact sq_mul_sq_mem_decomposable (by omega) (Nat.succ_pos k) (by omega)

end HopfInvariantOne.Impl.SteenrodMilnor.AdemDecomposable
