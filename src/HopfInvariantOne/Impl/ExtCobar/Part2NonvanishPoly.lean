import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.M2D1Aux
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Definitions
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Nat.Choose.Sum

namespace HopfInvariantOne.Impl.ExtCobar.Part2NonvanishPoly

open HopfInvariantOne.Specs.M2D1Aux
open Polynomial

/-! ### Homogenized Evaluation Linear Map `evalHom` and Difference Map `diffEval` -/

private lemma poly_add_self (P : Polynomial (ZMod 2)) : P + P = 0 := by
  ext k
  rw [Polynomial.coeff_add, Polynomial.coeff_zero, CharTwo.add_self_eq_zero]

private noncomputable def evalHom (n : ℕ) (p q : Polynomial (ZMod 2)) :
    (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] Polynomial (ZMod 2) where
  toFun v := ∑ k : Fin (n + 1), C (v k) * p ^ (k : ℕ) * (q + p) ^ (n - (k : ℕ))
  map_add' v w := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
    rw [← Finset.mul_sum, Polynomial.C_mul']

private lemma evalHom_e (n k : ℕ) (hk : k ≤ n) (p q : Polynomial (ZMod 2)) :
    evalHom n p q (e n k) = p ^ k * (q + p) ^ (n - k) := by
  change ∑ t : Fin (n + 1), C (e n k t) * p ^ (t : ℕ) * (q + p) ^ (n - (t : ℕ)) = _
  rw [Finset.sum_eq_single (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1))]
  · simp [e]
  · intro t _ ht
    have hne : (t : ℕ) ≠ k := fun h => ht (Fin.ext h)
    simp [e, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma evalHom_cobarVec (n b : ℕ) (hb : 3 * b ≤ n) (p q : Polynomial (ZMod 2)) :
    evalHom n p q (cobarVec n b) = (p ^ 2 * (q + p)) ^ b * q ^ (n - 3 * b) := by
  let a := n - 3 * b
  have hna : a + 3 * b = n := Nat.sub_add_cancel hb
  change ∑ k : Fin (n + 1), C (cobarVec n b k) * p ^ (k : ℕ) * (q + p) ^ (n - (k : ℕ)) = _
  have hsum :
      (∑ k : Fin (n + 1), C (cobarVec n b k) * p ^ (k : ℕ) * (q + p) ^ (n - (k : ℕ))) =
      ∑ r ∈ Finset.range (a + 1),
        C (Nat.choose a r : ZMod 2) * p ^ (2 * b + r) * (q + p) ^ (b + (a - r)) := by
    refine Finset.sum_bij_ne_zero
      (fun k _ _ => (k : ℕ) - 2 * b)
      ?_ ?_ ?_ ?_
    · intro k _ hk
      have hge : 2 * b ≤ (k : ℕ) := by
        by_contra hlt
        simp [cobarVec, hlt] at hk
      have hle : (k : ℕ) - 2 * b ≤ a := by
        by_contra hgt
        have hch : Nat.choose a ((k : ℕ) - 2 * b) = 0 :=
          Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hgt)
        simp [cobarVec, hge, a, hch] at hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    · intro k₁ _ hk₁ k₂ _ hk₂ heq
      dsimp at heq
      have hge₁ : 2 * b ≤ (k₁ : ℕ) := by
        by_contra hlt; simp [cobarVec, hlt] at hk₁
      have hge₂ : 2 * b ≤ (k₂ : ℕ) := by
        by_contra hlt; simp [cobarVec, hlt] at hk₂
      apply Fin.ext
      omega
    · intro r hr hne
      have hra : r ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hlt : 2 * b + r < n + 1 := by omega
      refine ⟨⟨2 * b + r, hlt⟩, Finset.mem_univ _, ?_, ?_⟩
      · intro h0
        apply hne
        have hsub : n - (2 * b + r) = b + (a - r) := by omega
        simpa [cobarVec, a, hsub] using h0
      · dsimp; omega
    · intro k _ hk
      have hge : 2 * b ≤ (k : ℕ) := by
        by_contra hlt; simp [cobarVec, hlt] at hk
      have hle : (k : ℕ) - 2 * b ≤ a := by
        by_contra hgt
        have hch : Nat.choose a ((k : ℕ) - 2 * b) = 0 :=
          Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hgt)
        simp [cobarVec, hge, a, hch] at hk
      have hk1 : 2 * b + ((k : ℕ) - 2 * b) = (k : ℕ) := by omega
      have hk2 : b + (a - ((k : ℕ) - 2 * b)) = n - (k : ℕ) := by omega
      simp only [cobarVec, hge, ↓reduceIte, a, hk1, hk2]
  rw [hsum]
  have hfactor :
      (∑ r ∈ Finset.range (a + 1),
        C (Nat.choose a r : ZMod 2) * p ^ (2 * b + r) * (q + p) ^ (b + (a - r))) =
      (p ^ 2 * (q + p)) ^ b *
        ∑ r ∈ Finset.range (a + 1),
          p ^ r * (q + p) ^ (a - r) * (Nat.choose a r : Polynomial (ZMod 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_natCast, pow_add, pow_add, mul_pow, ← pow_mul]
    ring
  rw [hfactor, ← add_pow]
  have hqp : p + (q + p) = q := by
    have hself : p + p = 0 := poly_add_self p
    calc p + (q + p) = (p + p) + q := by abel
      _ = q := by rw [hself, zero_add]
  rw [hqp]

private noncomputable def Dpoly : Polynomial (ZMod 2) :=
  X ^ 2 + X + 1

private noncomputable def diffEval (n : ℕ) :
    (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] Polynomial (ZMod 2) :=
  evalHom n X Dpoly + evalHom n (X + 1) Dpoly

private lemma Dpoly_add_X : Dpoly + X = X ^ 2 + 1 := by
  unfold Dpoly
  have h1 : (X : Polynomial (ZMod 2)) + X = 0 := poly_add_self X
  calc (X : Polynomial (ZMod 2)) ^ 2 + X + 1 + X = X ^ 2 + (X + X) + 1 := by abel
    _ = X ^ 2 + 1 := by rw [h1, add_zero]

private lemma Dpoly_add_X_add_one : Dpoly + (X + 1) = X ^ 2 := by
  unfold Dpoly
  have h1 : (X : Polynomial (ZMod 2)) + X = 0 := poly_add_self X
  have h2 : (1 : Polynomial (ZMod 2)) + 1 = 0 := poly_add_self 1
  calc (X : Polynomial (ZMod 2)) ^ 2 + X + 1 + (X + 1) = X ^ 2 + (X + X) + (1 + 1) := by abel
    _ = X ^ 2 := by rw [h1, h2, add_zero, add_zero]

private lemma diffEval_cobarVec (n b : ℕ) (hb : 3 * b ≤ n) :
    diffEval n (cobarVec n b) = 0 := by
  simp only [diffEval, LinearMap.add_apply, evalHom_cobarVec n b hb]
  have hbase : X ^ 2 * (Dpoly + X) = (X + 1) ^ 2 * (Dpoly + (X + 1)) := by
    have h1 : (X : Polynomial (ZMod 2)) + X = 0 := poly_add_self X
    have hsq : (X + 1 : Polynomial (ZMod 2)) ^ 2 = X ^ 2 + 1 := by
      calc (X + 1 : Polynomial (ZMod 2)) ^ 2 = X ^ 2 + (X + X) + 1 := by ring
        _ = X ^ 2 + 1 := by rw [h1, add_zero]
    rw [Dpoly_add_X, Dpoly_add_X_add_one, hsq, mul_comm]
  rw [hbase]
  exact poly_add_self _

private lemma add_pow_two_pow (a b : Polynomial (ZMod 2)) (k : ℕ) :
    (a + b) ^ (2 ^ k) = a ^ (2 ^ k) + b ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_mul, ih]
      have h2 : ∀ x y : Polynomial (ZMod 2), (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
        have hxy : x * y + x * y = 0 := poly_add_self _
        calc (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by ring
          _ = x ^ 2 + y ^ 2 := by rw [hxy, add_zero]
      rw [h2, ← pow_mul, ← pow_mul]

private lemma diffEval_e_zero (i j : ℕ) :
    diffEval (2 ^ j + 2 ^ i) (e (2 ^ j + 2 ^ i) 0) =
      X ^ (2 ^ (j + 1)) + X ^ (2 ^ (i + 1)) + 1 := by
  simp only [diffEval, LinearMap.add_apply, evalHom_e _ 0 (Nat.zero_le _), pow_zero, one_mul,
    Nat.sub_zero, Dpoly_add_X, Dpoly_add_X_add_one]
  rw [pow_add ((X : Polynomial (ZMod 2)) ^ 2 + 1), pow_add ((X : Polynomial (ZMod 2)) ^ 2),
    add_pow_two_pow, add_pow_two_pow, one_pow, one_pow]
  have hp : ∀ k : ℕ, (X ^ 2 : Polynomial (ZMod 2)) ^ (2 ^ k) = X ^ (2 ^ (k + 1)) := fun k => by
    rw [← pow_mul, pow_succ']
  rw [hp j, hp i]
  have hself :
      (X : Polynomial (ZMod 2)) ^ (2 ^ (j + 1)) * X ^ (2 ^ (i + 1)) +
      X ^ (2 ^ (j + 1)) * X ^ (2 ^ (i + 1)) = 0 := poly_add_self _
  calc ((X : Polynomial (ZMod 2)) ^ (2 ^ (j + 1)) + 1) * (X ^ (2 ^ (i + 1)) + 1) +
        X ^ (2 ^ (j + 1)) * X ^ (2 ^ (i + 1))
      = (X ^ (2 ^ (j + 1)) * X ^ (2 ^ (i + 1)) + X ^ (2 ^ (j + 1)) * X ^ (2 ^ (i + 1))) +
          (X ^ (2 ^ (j + 1)) + X ^ (2 ^ (i + 1)) + 1) := by ring
    _ = X ^ (2 ^ (j + 1)) + X ^ (2 ^ (i + 1)) + 1 := by rw [hself, zero_add]

private lemma diffEval_e_top (i j : ℕ) :
    diffEval (2 ^ j + 2 ^ i) (e (2 ^ j + 2 ^ i) (2 ^ j + 2 ^ i)) =
      X ^ (2 ^ j) + X ^ (2 ^ i) + 1 := by
  simp only [diffEval, LinearMap.add_apply, evalHom_e _ _ le_rfl, Nat.sub_self, pow_zero, mul_one]
  rw [pow_add (X : Polynomial (ZMod 2)), pow_add ((X : Polynomial (ZMod 2)) + 1),
    add_pow_two_pow, add_pow_two_pow, one_pow, one_pow]
  have hself :
      (X : Polynomial (ZMod 2)) ^ (2 ^ j) * X ^ (2 ^ i) +
      X ^ (2 ^ j) * X ^ (2 ^ i) = 0 := poly_add_self _
  calc (X : Polynomial (ZMod 2)) ^ (2 ^ j) * X ^ (2 ^ i) +
        (X ^ (2 ^ j) + 1) * (X ^ (2 ^ i) + 1)
      = (X ^ (2 ^ j) * X ^ (2 ^ i) + X ^ (2 ^ j) * X ^ (2 ^ i)) +
          (X ^ (2 ^ j) + X ^ (2 ^ i) + 1) := by ring
    _ = X ^ (2 ^ j) + X ^ (2 ^ i) + 1 := by rw [hself, zero_add]

private lemma diffEval_e_target (i j : ℕ) :
    diffEval (2 ^ j + 2 ^ i) (e (2 ^ j + 2 ^ i) (2 ^ j)) =
      X ^ (2 ^ j) + X ^ (2 ^ (i + 1)) := by
  have hle : 2 ^ j ≤ 2 ^ j + 2 ^ i := Nat.le_add_right _ _
  simp only [diffEval, LinearMap.add_apply, evalHom_e _ _ hle, Nat.add_sub_cancel_left,
    Dpoly_add_X, Dpoly_add_X_add_one]
  rw [add_pow_two_pow, add_pow_two_pow, one_pow, one_pow]
  have hp : (X ^ 2 : Polynomial (ZMod 2)) ^ (2 ^ i) = X ^ (2 ^ (i + 1)) := by
    rw [← pow_mul, pow_succ']
  rw [hp]
  have hself :
      (X : Polynomial (ZMod 2)) ^ (2 ^ j) * X ^ (2 ^ (i + 1)) +
      X ^ (2 ^ j) * X ^ (2 ^ (i + 1)) = 0 := poly_add_self _
  calc (X : Polynomial (ZMod 2)) ^ (2 ^ j) * (X ^ (2 ^ (i + 1)) + 1) +
        (X ^ (2 ^ j) + 1) * X ^ (2 ^ (i + 1))
      = (X ^ (2 ^ j) * X ^ (2 ^ (i + 1)) + X ^ (2 ^ j) * X ^ (2 ^ (i + 1))) +
          (X ^ (2 ^ j) + X ^ (2 ^ (i + 1))) := by ring
    _ = X ^ (2 ^ j) + X ^ (2 ^ (i + 1)) := by rw [hself, zero_add]

private lemma X_pow_add_eq_zero_iff (a b : ℕ) :
    (X ^ a + X ^ b : Polynomial (ZMod 2)) = 0 → a = b := by
  intro h
  have heq : (X ^ a : Polynomial (ZMod 2)) = X ^ b := by
    have hself : (X ^ b : Polynomial (ZMod 2)) + X ^ b = 0 := poly_add_self _
    calc (X ^ a : Polynomial (ZMod 2))
        = (X ^ a + X ^ b) + X ^ b := by rw [add_assoc, hself, add_zero]
      _ = X ^ b := by rw [h, zero_add]
  have hdeg := congrArg Polynomial.natDegree heq
  simpa [Polynomial.natDegree_X_pow] using hdeg

/-- Main theorem for `M2D1A`: for all `i ≤ j` with `j ≠ i + 1`, `PolyNonMem i j` holds. -/
theorem poly_nonmem : ∀ i j : ℕ, i ≤ j → j ≠ i + 1 → PolyNonMem i j := by
  intro i j hij hne hmem
  let n := 2 ^ j + 2 ^ i
  have hspan :
      diffEval n (e n (2 ^ j)) ∈
        Submodule.span (ZMod 2)
          ({diffEval n (e n 0), diffEval n (e n n)} : Set (Polynomial (ZMod 2))) := by
    have hmap : diffEval n (e n (2 ^ j)) ∈ Submodule.map (diffEval n) (polySpan n) :=
      ⟨e n (2 ^ j), hmem, rfl⟩
    rw [polySpan, Submodule.map_span] at hmap
    refine (Submodule.span_le.mpr ?_) hmap
    rintro _ ⟨v, hv, rfl⟩
    rcases hv with (rfl | rfl) | ⟨b, hb, rfl⟩
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · rw [diffEval_cobarVec n b hb]
      exact Submodule.zero_mem _
  have hlin : ∃ ε δ : ZMod 2,
      diffEval n (e n (2 ^ j)) = ε • diffEval n (e n 0) + δ • diffEval n (e n n) := by
    rw [Submodule.mem_span_pair] at hspan
    rcases hspan with ⟨ε, δ, h⟩
    exact ⟨ε, δ, h.symm⟩
  rcases hlin with ⟨ε, δ, hlin⟩
  rw [diffEval_e_target, diffEval_e_zero, diffEval_e_top] at hlin
  have hpow_pos : ∀ k : ℕ, 2 ^ k ≠ 0 := fun k => pow_ne_zero k (by decide)
  have hε : ε = 0 ∨ ε = 1 := by fin_cases ε <;> simp
  have hδ : δ = 0 ∨ δ = 1 := by fin_cases δ <;> simp
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl
  · -- (0, 0): X^(2^j) + X^(2^(i+1)) = 0
    simp only [zero_smul, add_zero] at hlin
    have heq := X_pow_add_eq_zero_iff (2 ^ j) (2 ^ (i + 1)) hlin
    have hji : j = i + 1 := Nat.pow_right_injective (by decide : 1 < 2) heq
    exact hne hji
  · -- (0, 1): eval at 0 gives 0 = 1
    simp only [zero_smul, one_smul, zero_add] at hlin
    have h0 := congrArg (Polynomial.eval 0) hlin
    simp [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      zero_pow (hpow_pos j), zero_pow (hpow_pos (i + 1)), zero_pow (hpow_pos i)] at h0
  · -- (1, 0): eval at 0 gives 0 = 1
    simp only [one_smul, zero_smul, add_zero] at hlin
    have h0 := congrArg (Polynomial.eval 0) hlin
    simp [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      zero_pow (hpow_pos j), zero_pow (hpow_pos (i + 1)), zero_pow (hpow_pos (j + 1))] at h0
  · -- (1, 1): X^(2^(j+1)) + X^(2^i) = 0
    simp only [one_smul] at hlin
    have hcancel : (X ^ (2 ^ (j + 1)) + X ^ (2 ^ i) : Polynomial (ZMod 2)) = 0 := by
      have h1 : (1 : Polynomial (ZMod 2)) + 1 = 0 := poly_add_self 1
      have h2 : (X ^ (2 ^ j) + X ^ (2 ^ (i + 1)) : Polynomial (ZMod 2)) +
          (X ^ (2 ^ j) + X ^ (2 ^ (i + 1))) = 0 := poly_add_self _
      calc (X ^ (2 ^ (j + 1)) + X ^ (2 ^ i) : Polynomial (ZMod 2))
          = (X ^ (2 ^ (j + 1)) + X ^ (2 ^ i)) +
              ((X ^ (2 ^ j) + X ^ (2 ^ (i + 1))) + (X ^ (2 ^ j) + X ^ (2 ^ (i + 1)))) +
              (1 + 1) := by rw [h2, h1, add_zero, add_zero]
        _ = (X ^ (2 ^ j) + X ^ (2 ^ (i + 1))) +
              ((X ^ (2 ^ (j + 1)) + X ^ (2 ^ (i + 1)) + 1) +
                (X ^ (2 ^ j) + X ^ (2 ^ i) + 1)) := by abel
        _ = (X ^ (2 ^ j) + X ^ (2 ^ (i + 1))) + (X ^ (2 ^ j) + X ^ (2 ^ (i + 1))) := by
              rw [← hlin]
        _ = 0 := h2
    have heq := X_pow_add_eq_zero_iff (2 ^ (j + 1)) (2 ^ i) hcancel
    have hji : j + 1 = i := Nat.pow_right_injective (by decide : 1 < 2) heq
    omega

end HopfInvariantOne.Impl.ExtCobar.Part2NonvanishPoly
