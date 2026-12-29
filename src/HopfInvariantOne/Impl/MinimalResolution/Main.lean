import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Basic
import HopfInvariantOne.Specs.Chapter2Ext
import HopfInvariantOne.Impl.MinimalResolution.Basic

/-!
# The minimal resolution cycles `z_{i,j}` of `ℤ₂` over the Steenrod algebra (card `M7`)

J. F. Adams, *On the non-existence of elements of Hopf invariant one*,
Annals of Mathematics **72** (1960), §2.2 (Lemmas 2.2.1–2.2.2, pp. 28–32) and §4.2 (pp. 87–89).

Let `C₁ = ⊕_r A·c_r` be free on generators `c_r` of internal degree `2^r`, with
`d₁ c_r = Sq^{2^r}`, and `C₀ = A` with `d₀ = ε`.  For `0 ≤ i ≤ j` with `j ≠ i + 1` we
construct a minimal cycle `z_{i,j} ∈ C₁` of internal degree `2^i + 2^j` with
`z_{i,j} = Sq^{2^i} c_j + ∑_{r<j} b_r c_r`.

## Proof (Adams 1960, §4.2, pp. 88–89)

Writing `N = 2^i + 2^j`, we have to express `Sq^{2^i} Sq^{2^j}` as `∑_{r<j} b_r Sq^{2^r}`
with `b_r ∈ A_{N - 2^r}`.

* If `i = j`, the Adem relation for `Sq^{2^i} Sq^{2^i}` reads
  `Sq^{2^i} Sq^{2^i} = ∑_{1 ≤ c ≤ 2^{i-1}} λ_c Sq^{2^{i+1}-c} Sq^c` (the `c = 0` coefficient
  `C(2^i - 1, 2^i)` vanishes), and every right factor has degree `c ≤ 2^{i-1} = 2^{j-1}`.
* If `i < j` (so `i ≤ j - 2`), the Adem relations for `Sq^{2^i} Sq^{2^j}` and for
  `Sq^{2^{j-1}} Sq^{2^i + 2^{j-1}}` both contain the term `Sq^{2^i + 2^j}` with
  coefficient `C(2^j - 1, 2^i) = C(2^i + 2^{j-1} - 1, 2^{j-1}) = 1`; adding them cancels
  the leading term.  All remaining right factors have degree `< 2^j`.

In both cases every right factor `Sq^m` has `m < 2^j`, so the expansion theorem
`mul_sq_mem_expandMod` rewrites them through the powers `Sq^{2^r}` with `2^r ≤ 2^{j-1}`,
i.e. `r < j`.  Setting `z := b + Sq^{2^i} c_j` gives
`d₁ z = Sq^{2^i} Sq^{2^j} + Sq^{2^i} Sq^{2^j} = 0`.
-/

namespace HopfInvariantOne.Impl.MinimalResolution.Main

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Impl.MinimalResolution.Basic

/-- The mod 2 Steenrod square `Sq^k ∈ A` (local notation avoiding the clash with
Mathlib's `sq : a ^ 2 = a * a`). -/
local notation "Sq" k:max => Specs.SteenrodAlgebra.sq k

/-! ### Characteristic two helpers -/

private lemma steenrod_add_self (x : SteenrodAlgebra) : x + x = 0 := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have h : (1 + 1 : ZMod 2) • x = x + x := by rw [add_smul, one_smul]
  rw [← h, h11, zero_smul]

private lemma poly_add_self (x : Polynomial (ZMod 2)) : x + x = 0 := by
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h _

/-! ### Binomial coefficients modulo 2 -/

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

/-- Lucas' theorem for `a < 2^i`: `C(2^i - 1, a)` is odd (Adams 1960, §1.2). -/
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

/-- If `m < 2^k` then `C(m + 2^k, 2^k)` is odd. -/
private lemma choose_add_two_pow_cast_zmod2 {m k : ℕ} (hm : m < 2 ^ k) :
    (Nat.choose (m + 2 ^ k) (2 ^ k) : ZMod 2) = 1 := by
  have h : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (m + 2 ^ k)) =
      (Polynomial.X + 1) ^ m * Polynomial.X ^ (2 ^ k) + (Polynomial.X + 1) ^ m := by
    rw [pow_add, X_add_one_pow_two_pow]; ring
  have hcoeff := congrArg (fun p : Polynomial (ZMod 2) => p.coeff (0 + 2 ^ k)) h
  dsimp only at hcoeff
  rw [Polynomial.coeff_add, Polynomial.coeff_mul_X_pow] at hcoeff
  simp only [Nat.zero_add, Polynomial.coeff_X_add_one_pow, Nat.choose_eq_zero_of_lt hm,
    Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, add_zero] at hcoeff
  exact hcoeff

private lemma lt_of_two_pow_lt_two_pow {a b : ℕ} (h : 2 ^ a < 2 ^ b) : a < b := by
  by_contra hcon
  push_neg at hcon
  have hle : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hcon
  omega

private lemma two_pow_div_two_eq {i : ℕ} (hi : 1 ≤ i) : 2 ^ i / 2 = 2 ^ (i - 1) := by
  have h : 2 ^ (i - 1) * 2 = 2 ^ i := by rw [← Nat.pow_succ]; congr 1; omega
  omega

/-! ### The key relation: `Sq^{2^i} Sq^{2^j}` expands through `Sq^{2^r}`, `r < j` -/

/-- **Key relation** (Adams 1960, §4.2, pp. 88–89).  For `0 ≤ i ≤ j` with `j ≠ i + 1`
the product `Sq^{2^i} Sq^{2^j}` lies in `expandMod (2^i + 2^j) (2^{j-1})`, i.e. it can be
written as `∑_{r<j} b_r Sq^{2^r}` with `b_r ∈ A_{2^i + 2^j - 2^r}`. -/
theorem sq_pow_mul_sq_pow_mem_expandMod {i j : ℕ} (hij : i ≤ j) (hne : j ≠ i + 1) :
    Sq (2 ^ i) * Sq (2 ^ j) ∈ expandMod (2 ^ i + 2 ^ j) (2 ^ (j - 1)) := by
  by_cases hij_eq : i = j
  · have hmain : Sq (2 ^ i) * Sq (2 ^ i) ∈ expandMod (2 ^ i + 2 ^ i) (2 ^ (i - 1)) := by
      have hpow : 0 < 2 ^ i := Nat.two_pow_pos i
      have hadem := sq_adem (a := 2 ^ i) (b := 2 ^ i) hpow (by omega)
      rw [hadem]
      refine Submodule.sum_mem _ fun c hc => ?_
      rw [Finset.mem_range] at hc
      by_cases hc0 : c = 0
      · subst hc0
        simp only [Nat.sub_zero, Nat.mul_zero]
        have h0 : (Nat.choose (2 ^ i - 1) (2 ^ i) : ℕ) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        rw [h0]
        simp
      · refine Submodule.smul_mem _ _ ?_
        have hc1 : 1 ≤ c := by omega
        have hi1 : 1 ≤ i := by
          by_contra h0i
          push_neg at h0i
          have hdiv0 : 2 ^ i / 2 = 0 := by rw [show i = 0 by omega]; norm_num
          omega
        have hdiv : 2 ^ i / 2 = 2 ^ (i - 1) := two_pow_div_two_eq hi1
        have hB : ∀ r : ℕ, 2 ^ r ≤ c → 2 ^ r ≤ 2 ^ (i - 1) := by
          intro r hr
          calc 2 ^ r ≤ c := hr
            _ ≤ 2 ^ i / 2 := by omega
            _ = 2 ^ (i - 1) := hdiv
        have hsum : 2 ^ i + 2 ^ i - c + c = 2 ^ i + 2 ^ i := by omega
        have hrec := mul_sq_mem_expandMod c (2 ^ i + 2 ^ i - c) (2 ^ (i - 1)) hc1 hB
          (Sq (2 ^ i + 2 ^ i - c)) (sq_mem_degreePiece _)
        rwa [hsum] at hrec
    rw [← hij_eq]
    exact hmain
  · have hlt : i < j := lt_of_le_of_ne hij hij_eq
    have hj1 : 1 ≤ j := by omega
    have hpowi : 0 < 2 ^ i := Nat.two_pow_pos i
    have hpowj : 0 < 2 ^ j := Nat.two_pow_pos j
    have hpowj1 : 0 < 2 ^ (j - 1) := Nat.two_pow_pos (j - 1)
    have hpow_lt : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right (by omega) hlt
    have hpowj_eq : 2 ^ (j - 1) * 2 = 2 ^ j := by rw [← Nat.pow_succ]; congr 1; omega
    have hpowj1_eq : 2 ^ (j - 2) * 2 = 2 ^ (j - 1) := by
      rw [← Nat.pow_succ]; congr 1; omega
    -- Adem relation (A) for `Sq^{2^i} Sq^{2^j}`
    have hademA := sq_adem (a := 2 ^ i) (b := 2 ^ j) hpowi (by omega)
    rw [Finset.sum_range_succ'] at hademA
    simp only [Nat.sub_zero, Nat.mul_zero] at hademA
    have hκ0 : ((Nat.choose (2 ^ j - 1) (2 ^ i) : ZMod 2)) = 1 :=
      choose_two_pow_sub_one_cast_zmod2 hpow_lt
    rw [hκ0, one_smul, Specs.SteenrodAlgebra.sq_zero, mul_one] at hademA
    -- Adem relation (B) for `Sq^{2^{j-1}} Sq^{2^i + 2^{j-1}}`
    have hademB := sq_adem (a := 2 ^ (j - 1)) (b := 2 ^ i + 2 ^ (j - 1)) hpowj1 (by omega)
    rw [Finset.sum_range_succ'] at hademB
    simp only [Nat.sub_zero, Nat.mul_zero] at hademB
    have hN : 2 ^ (j - 1) + (2 ^ i + 2 ^ (j - 1)) = 2 ^ i + 2 ^ j := by omega
    rw [hN] at hademB
    have hκ'0 : ((Nat.choose (2 ^ i + 2 ^ (j - 1) - 1) (2 ^ (j - 1)) : ZMod 2)) = 1 := by
      have h1 : 2 ^ i - 1 < 2 ^ (j - 1) := by
        have hle : 2 ^ i ≤ 2 ^ (j - 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have hlt2 : 2 ^ (j - 2) < 2 ^ (j - 1) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      have h2 : 2 ^ i - 1 + 2 ^ (j - 1) = 2 ^ i + 2 ^ (j - 1) - 1 := by omega
      rw [← h2]
      exact choose_add_two_pow_cast_zmod2 h1
    rw [hκ'0, one_smul, Specs.SteenrodAlgebra.sq_zero, mul_one] at hademB
    -- The `c ≥ 1` terms of (A)
    have hsumA : (∑ c ∈ Finset.range (2 ^ i / 2),
        ((Nat.choose (2 ^ j - (c + 1) - 1) (2 ^ i - 2 * (c + 1)) : ZMod 2) •
          (Sq (2 ^ i + 2 ^ j - (c + 1)) * Sq (c + 1)))) ∈
        expandMod (2 ^ i + 2 ^ j) (2 ^ (j - 1)) := by
      refine Submodule.sum_mem _ fun c hc => ?_
      rw [Finset.mem_range] at hc
      refine Submodule.smul_mem _ _ ?_
      have hB : ∀ r : ℕ, 2 ^ r ≤ c + 1 → 2 ^ r ≤ 2 ^ (j - 1) := by
        intro r hr
        calc 2 ^ r ≤ c + 1 := hr
          _ ≤ 2 ^ i / 2 := by omega
          _ ≤ 2 ^ i := Nat.div_le_self _ _
          _ ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hsum : 2 ^ i + 2 ^ j - (c + 1) + (c + 1) = 2 ^ i + 2 ^ j := by omega
      have hrec := mul_sq_mem_expandMod (c + 1) (2 ^ i + 2 ^ j - (c + 1)) (2 ^ (j - 1))
        (by omega) hB (Sq (2 ^ i + 2 ^ j - (c + 1))) (sq_mem_degreePiece _)
      rwa [hsum] at hrec
    -- The `c ≥ 1` terms of (B)
    have hsumB : (∑ c ∈ Finset.range (2 ^ (j - 1) / 2),
        ((Nat.choose (2 ^ i + 2 ^ (j - 1) - (c + 1) - 1) (2 ^ (j - 1) - 2 * (c + 1)) : ZMod 2) •
          (Sq (2 ^ i + 2 ^ j - (c + 1)) * Sq (c + 1)))) ∈
        expandMod (2 ^ i + 2 ^ j) (2 ^ (j - 1)) := by
      refine Submodule.sum_mem _ fun c hc => ?_
      rw [Finset.mem_range] at hc
      refine Submodule.smul_mem _ _ ?_
      have hB : ∀ r : ℕ, 2 ^ r ≤ c + 1 → 2 ^ r ≤ 2 ^ (j - 1) := by
        intro r hr
        calc 2 ^ r ≤ c + 1 := hr
          _ ≤ 2 ^ (j - 1) / 2 := by omega
          _ ≤ 2 ^ (j - 1) := Nat.div_le_self _ _
      have hsum : 2 ^ i + 2 ^ j - (c + 1) + (c + 1) = 2 ^ i + 2 ^ j := by omega
      have hrec := mul_sq_mem_expandMod (c + 1) (2 ^ i + 2 ^ j - (c + 1)) (2 ^ (j - 1))
        (by omega) hB (Sq (2 ^ i + 2 ^ j - (c + 1))) (sq_mem_degreePiece _)
      rwa [hsum] at hrec
    -- The mixed term `Sq^{2^{j-1}} Sq^{2^i + 2^{j-1}}`
    have hX : Sq (2 ^ (j - 1)) * Sq (2 ^ i + 2 ^ (j - 1)) ∈
        expandMod (2 ^ i + 2 ^ j) (2 ^ (j - 1)) := by
      have h1 : 1 ≤ 2 ^ i + 2 ^ (j - 1) := by omega
      have h2 : ∀ r : ℕ, 2 ^ r ≤ 2 ^ i + 2 ^ (j - 1) → 2 ^ r ≤ 2 ^ (j - 1) := by
        intro r hr
        have hle : 2 ^ i ≤ 2 ^ (j - 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have hlt2 : 2 ^ (j - 2) < 2 ^ (j - 1) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        have hrj : r < j := by
          by_contra hcon
          push_neg at hcon
          have hle' : 2 ^ j ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hcon
          omega
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hrec := mul_sq_mem_expandMod (2 ^ i + 2 ^ (j - 1)) (2 ^ (j - 1)) (2 ^ (j - 1))
        h1 h2 (Sq (2 ^ (j - 1))) (sq_mem_degreePiece _)
      rwa [show 2 ^ (j - 1) + (2 ^ i + 2 ^ (j - 1)) = 2 ^ i + 2 ^ j from by omega] at hrec
    -- Combine (A) and (B): the leading terms `Sq^{2^i+2^j}` cancel
    have hcomb : Sq (2 ^ i) * Sq (2 ^ j) +
        (Sq (2 ^ (j - 1)) * Sq (2 ^ i + 2 ^ (j - 1))) =
        (∑ c ∈ Finset.range (2 ^ i / 2),
            ((Nat.choose (2 ^ j - (c + 1) - 1) (2 ^ i - 2 * (c + 1)) : ZMod 2) •
              (Sq (2 ^ i + 2 ^ j - (c + 1)) * Sq (c + 1)))) +
        (∑ c ∈ Finset.range (2 ^ (j - 1) / 2),
            ((Nat.choose (2 ^ i + 2 ^ (j - 1) - (c + 1) - 1) (2 ^ (j - 1) - 2 * (c + 1)) :
              ZMod 2) • (Sq (2 ^ i + 2 ^ j - (c + 1)) * Sq (c + 1)))) := by
      rw [hademA, hademB, add_add_add_comm, steenrod_add_self, add_zero]
    have hEq : Sq (2 ^ i) * Sq (2 ^ j) =
        ((Sq (2 ^ i) * Sq (2 ^ j) + Sq (2 ^ (j - 1)) * Sq (2 ^ i + 2 ^ (j - 1))) +
          Sq (2 ^ (j - 1)) * Sq (2 ^ i + 2 ^ (j - 1))) := by
      rw [add_assoc, steenrod_add_self, add_zero]
    rw [hEq, hcomb]
    exact Submodule.add_mem _ (Submodule.add_mem _ hsumA hsumB) hX

/-! ### The cycles `z_{i,j}` of the partial minimal resolution -/

/-- **Adams 1960, §2.2 (Lemmas 2.2.1–2.2.2) and §4.2 (pp. 87–89).**
For all `i ≤ j` with `j ≠ i + 1` there is a minimal cycle `z ∈ C₁` of internal degree
`2^i + 2^j` in the partial minimal resolution `C₁ = ⊕_r A·c_r` of `ℤ₂` over the mod 2
Steenrod algebra (`d₁ c_r = Sq^{2^r}`), with `z j = Sq^{2^i}` and `z r = 0` for `r > j`. -/
theorem partialMinimalResolution :
    HopfInvariantOne.Specs.Chapter2Ext.PartialMinimalResolutionStatement := by
  intro i j hij hne
  by_cases hj : j = 0
  · -- the case `i = j = 0`: `z = Sq¹ c₀` and `Sq¹ Sq¹ = 0`
    subst hj
    have hi : i = 0 := Nat.le_zero.mp hij
    subst hi
    refine ⟨Finsupp.single 0 (Sq 1), ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [d1Free_single]
      simp [Specs.SteenrodAlgebra.sq_one_mul_sq_one]
    · intro r
      by_cases hr : r = 0
      · subst hr
        simp [steenrodAugmentation_sq, Nat.one_ne_zero]
      · rw [single_apply_ne (by omega)]
        simp
    · intro r
      constructor
      · intro hgt
        by_cases hr : r = 0
        · subst hr; norm_num at hgt
        · rw [single_apply_ne (by omega)]
      · by_cases hr : r = 0
        · subst hr
          rw [single_apply_self]
          norm_num [Nat.pow_zero]
          exact sq_mem_degreePiece 1
        · rw [single_apply_ne (by omega)]
          exact Submodule.zero_mem _
    · rw [single_apply_self]; simp
    · intro r hr
      rw [single_apply_ne (by omega)]
  · -- the case `j ≥ 1`
    have hj1 : 1 ≤ j := by omega
    have hpowi : 0 < 2 ^ i := Nat.two_pow_pos i
    have hpowj : 0 < 2 ^ j := Nat.two_pow_pos j
    have hpowj1 : 0 < 2 ^ (j - 1) := Nat.two_pow_pos (j - 1)
    have hpow_lt : 2 ^ (j - 1) < 2 ^ j :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    obtain ⟨b, hb, hdb⟩ :=
      (mem_expandMod_iff.1 (sq_pow_mul_sq_pow_mem_expandMod hij hne))
    have hbv : ∀ r : ℕ, 2 ^ (j - 1) < 2 ^ r → b r = 0 := hb.2
    have hbj : b j = 0 := hbv j hpow_lt
    refine ⟨b + Finsupp.single j (Sq (2 ^ i)), ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · -- `d₁ z = Sq^{2^i} Sq^{2^j} + Sq^{2^i} Sq^{2^j} = 0`
      rw [map_add, d1Free_single, hdb]
      exact steenrod_add_self _
    · -- every coefficient lies in the augmentation ideal
      intro r
      rw [Finsupp.add_apply]
      by_cases hrj : j = r
      · subst hrj
        rw [single_apply_self, hbj, zero_add]
        simp [steenrodAugmentation_sq, Nat.pos_iff_ne_zero.mp hpowi]
      · rw [single_apply_ne hrj, add_zero]
        by_cases hrB : 2 ^ r ≤ 2 ^ (j - 1)
        · exact steenrodAugmentation_eq_zero_of_pos (n := 2 ^ i + 2 ^ j - 2 ^ r)
            (by omega) (hb.1 r hrB)
        · rw [hbv r (by omega)]; simp
    · -- internal degree `2^i + 2^j`
      intro r
      constructor
      · intro hgt
        have h1 : 2 ^ j < 2 ^ r := by omega
        have h2 : j < r := lt_of_two_pow_lt_two_pow h1
        rw [Finsupp.add_apply, single_apply_ne (by omega), add_zero]
        exact hbv r (by omega)
      · by_cases hrj : j = r
        · subst hrj
          rw [Finsupp.add_apply, single_apply_self, hbj, zero_add]
          rw [show 2 ^ i + 2 ^ j - 2 ^ j = 2 ^ i from by omega]
          exact sq_mem_degreePiece (2 ^ i)
        · rw [Finsupp.add_apply, single_apply_ne hrj, add_zero]
          by_cases hrB : 2 ^ r ≤ 2 ^ (j - 1)
          · exact hb.1 r hrB
          · rw [hbv r (by omega)]; exact Submodule.zero_mem _
    · -- the leading coefficient
      rw [Finsupp.add_apply, single_apply_self, hbj, zero_add]
    · -- vanishing above `j`
      intro r hr
      have h1 : 2 ^ j < 2 ^ r := Nat.pow_lt_pow_right (by omega) hr
      rw [Finsupp.add_apply, single_apply_ne (by omega), add_zero]
      exact hbv r (by omega)

end HopfInvariantOne.Impl.MinimalResolution.Main
