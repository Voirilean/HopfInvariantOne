import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.CobarPart2
import Mathlib.Data.Nat.Choose.Sum

/-!
# Spanning of pure `ξ₁`-pair cocycles by `h_j h_i` in `H²(A)` (Adams 1960, Theorem 2.5.1(2))

Proves `xi1_spanning`: every 2-cocycle `y ∈ pureXi1Pair ⊆ F²(A*)` represents a class in `H²(A)`
lying in `Submodule.span (ZMod 2) (Set.range (fun q : ℕ × ℕ => cobarCup 1 1 (hClass q.2) (hClass q.1)))`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.Part2SpanningXi1

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.CobarPart2

/-! ### Section 1: Characteristic-2 arithmetic and Lucas's theorem mod 2 -/

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  have h1 := congrArg (· + y) h
  simpa [add_assoc, zmod2_add_self] using h1

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma choose_zmod2_div_two : ∀ (n k : ℕ),
    (Nat.choose n k : ZMod 2) =
      (Nat.choose (n % 2) (k % 2) : ZMod 2) * (Nat.choose (n / 2) (k / 2) : ZMod 2)
  | 0, 0 => by simp
  | 0, k + 1 => by
    have hk : (k + 1) % 2 = 1 ∨ 1 ≤ (k + 1) / 2 := by omega
    rcases hk with h | h
    · simp [h]
    · simp [Nat.choose_eq_zero_of_lt h]
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
    rw [Nat.choose_succ_succ, Nat.cast_add, choose_zmod2_div_two n k, choose_zmod2_div_two n (k + 1)]
    have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
    have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hn with hr | hr <;> rcases hk with hs | hs
    · have h1 : (n + 1) % 2 = 1 := by omega
      have h2 : (k + 1) % 2 = 1 := by omega
      have h3 : (n + 1) / 2 = n / 2 := by omega
      have h4 : (k + 1) / 2 = k / 2 := by omega
      simp [hr, hs, h1, h2, h3, h4]
    · have h1 : (n + 1) % 2 = 1 := by omega
      have h2 : (k + 1) % 2 = 0 := by omega
      have h3 : (n + 1) / 2 = n / 2 := by omega
      have h4 : (k + 1) / 2 = k / 2 + 1 := by omega
      simp [hr, hs, h1, h2, h3, h4]
    · have h1 : (n + 1) % 2 = 0 := by omega
      have h2 : (k + 1) % 2 = 1 := by omega
      have h3 : (n + 1) / 2 = n / 2 + 1 := by omega
      have h4 : (k + 1) / 2 = k / 2 := by omega
      simp [hr, hs, h1, h2, h3, h4, zmod2_add_self]
    · have h1 : (n + 1) % 2 = 0 := by omega
      have h2 : (k + 1) % 2 = 0 := by omega
      have h3 : (n + 1) / 2 = n / 2 + 1 := by omega
      have h4 : (k + 1) / 2 = k / 2 + 1 := by omega
      simp [hr, hs, h1, h2, h3, h4, Nat.choose_succ_succ]

private lemma choose_zmod2_eq_one_iff : ∀ (n k : ℕ),
    (Nat.choose n k : ZMod 2) = 1 ↔
      (∀ b : ℕ, k.testBit b = true → n.testBit b = true) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k
    by_cases hn : n = 0
    · subst hn
      by_cases hk : k = 0
      · subst hk; simp
      · constructor
        · intro h
          rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk), Nat.cast_zero] at h
          exact absurd h (by decide)
        · intro hall
          exfalso
          apply hk
          apply Nat.eq_of_testBit_eq
          intro b
          cases hkb : k.testBit b
          · simp
          · exfalso; have := hall b hkb; simp at this
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      rw [choose_zmod2_div_two n k]
      have hbit0 : (Nat.choose (n % 2) (k % 2) : ZMod 2) = 1 ↔
          (k.testBit 0 = true → n.testBit 0 = true) := by
        simp only [Nat.testBit_zero]
        have h1 : n % 2 = 0 ∨ n % 2 = 1 := by omega
        have h2 : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
      have hprod : ∀ x y : ZMod 2, x * y = 1 ↔ x = 1 ∧ y = 1 := by
        intro x y; fin_cases x <;> fin_cases y <;> simp
      rw [hprod, hbit0, ih (n / 2) hlt (k / 2)]
      constructor
      · rintro ⟨h0, hs⟩ b hb
        cases b with
        | zero => exact h0 hb
        | succ b' =>
          rw [Nat.testBit_succ] at hb ⊢
          exact hs b' hb
      · intro hall
        refine ⟨hall 0, fun b hb => ?_⟩
        have := hall (b + 1)
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        exact this hb

private lemma choose_zmod2_eq_zero_iff (n k : ℕ) :
    (Nat.choose n k : ZMod 2) = 0 ↔
      ¬ (∀ b : ℕ, k.testBit b = true → n.testBit b = true) := by
  rw [← choose_zmod2_eq_one_iff]
  rcases zmod2_eq_zero_or_one (Nat.choose n k : ZMod 2) with h | h <;> simp [h]

private lemma choose_zmod2_two_pow_eq_zero {r m : ℕ} (hrm : r < m) :
    (Nat.choose (2 ^ m) (2 ^ r) : ZMod 2) = 0 := by
  rw [choose_zmod2_eq_zero_iff]
  intro h
  have h1 := h r (by simp [Nat.testBit_two_pow])
  simp [Nat.testBit_two_pow] at h1
  omega

private lemma choose_zmod2_two_pow_eq_one {n r : ℕ} (hr : n.testBit r = true) :
    (Nat.choose n (2 ^ r) : ZMod 2) = 1 := by
  rw [choose_zmod2_eq_one_iff]
  intro b hb
  rw [Nat.testBit_two_pow] at hb
  have hbr : r = b := of_decide_eq_true hb
  subst hbr
  exact hr

private lemma testBit_sub_two_pow_of_ne {N r s : ℕ} (hrs : r ≠ s)
    (hr : N.testBit r = true) (hs : N.testBit s = true) :
    (N - 2 ^ r).testBit s = true := by
  have hdiv_r : N / 2 ^ r % 2 = 1 := by
    simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hr
  have hdiv_s : N / 2 ^ s % 2 = 1 := by
    simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hs
  have hge_r : 2 ^ r ≤ N := by
    by_contra hlt; push_neg at hlt
    have := Nat.div_eq_of_lt hlt; omega
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rcases Nat.lt_or_gt_of_ne hrs with hlt | hgt
  · have hmod : 2 ^ r ≤ N % 2 ^ s := by
      have hpow : 2 ^ s = 2 ^ r * 2 ^ (s - r) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
      have h2div : 2 ∣ 2 ^ (s - r) := dvd_pow_self 2 (by omega)
      have hq : N / 2 ^ r = (N / 2 ^ s) * 2 ^ (s - r) + (N % 2 ^ s) / 2 ^ r := by
        have h1 : N = 2 ^ s * (N / 2 ^ s) + N % 2 ^ s := (Nat.div_add_mod N (2 ^ s)).symm
        calc N / 2 ^ r
            = (2 ^ r * (2 ^ (s - r) * (N / 2 ^ s)) + N % 2 ^ s) / 2 ^ r := by
                congr 1; rw [← mul_assoc, ← hpow, ← h1]
          _ = 2 ^ (s - r) * (N / 2 ^ s) + (N % 2 ^ s) / 2 ^ r :=
                Nat.mul_add_div (by positivity) _ _
          _ = (N / 2 ^ s) * 2 ^ (s - r) + (N % 2 ^ s) / 2 ^ r := by ring
      have hpos : (N % 2 ^ s) / 2 ^ r % 2 = 1 := by
        rcases h2div with ⟨t, ht⟩
        rw [hq, ht] at hdiv_r
        have hmul : (N / 2 ^ s) * (2 * t) = 2 * ((N / 2 ^ s) * t) := by ring
        rw [hmul] at hdiv_r
        omega
      by_contra hsmall; push_neg at hsmall
      rw [Nat.div_eq_of_lt hsmall] at hpos; omega
    have hdiv_eq : (N - 2 ^ r) / 2 ^ s = N / 2 ^ s := by
      have hdm : 2 ^ s * (N / 2 ^ s) + N % 2 ^ s = N := Nat.div_add_mod N (2 ^ s)
      have h1 : N - 2 ^ r = 2 ^ s * (N / 2 ^ s) + (N % 2 ^ s - 2 ^ r) := by
        rw [← Nat.add_sub_assoc hmod, hdm]
      have hlt_rem : N % 2 ^ s - 2 ^ r < 2 ^ s :=
        lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt N (by positivity))
      rw [h1, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt_rem, add_zero]
    rw [hdiv_eq]
    simp [hdiv_s]
  · have hpow : 2 ^ r = 2 ^ s * 2 ^ (r - s) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hgt)]
    have hdiv_eq : (N - 2 ^ r) / 2 ^ s = N / 2 ^ s - 2 ^ (r - s) := by
      rw [hpow, Nat.sub_mul_div _ _ _ (hpow ▸ hge_r)]
    have h2div : 2 ∣ 2 ^ (r - s) := dvd_pow_self 2 (by omega)
    have hle : 2 ^ (r - s) ≤ N / 2 ^ s := by
      rw [Nat.le_div_iff_mul_le (by positivity), mul_comm, ← hpow]
      exact hge_r
    rcases h2div with ⟨t, ht⟩
    rw [hdiv_eq, ht]
    have hmod1 : (N / 2 ^ s - 2 * t) % 2 = 1 := by omega
    simp [hmod1]

private lemma testBit_two_pow_add_two_pow {r s : ℕ} (hrs : r ≠ s) :
    (2 ^ r + 2 ^ s).testBit r = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rcases Nat.lt_or_gt_of_ne hrs with hlt | hgt
  · have hpow : 2 ^ s = 2 ^ r * 2 ^ (s - r) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
    have hdiv : (2 ^ r + 2 ^ s) / 2 ^ r = 2 ^ (s - r) + 1 := by
      rw [hpow, add_comm, Nat.mul_add_div (by positivity), Nat.div_self (by positivity)]
    have h2div : 2 ∣ 2 ^ (s - r) := dvd_pow_self 2 (by omega)
    rcases h2div with ⟨t, ht⟩
    rw [hdiv, ht]
    simp [show (2 * t + 1) % 2 = 1 by omega]
  · have hdiv : (2 ^ r + 2 ^ s) / 2 ^ r = 1 := by
      rw [Nat.add_div_left _ (by positivity),
        Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) hgt), zero_add]
    rw [hdiv]; decide

private lemma choose_zmod2_sub_gap {N r m : ℕ} (hrm : r < m)
    (hm : N.testBit m = true)
    (hgap : ∀ b, r ≤ b → b < m → N.testBit b = false) :
    (Nat.choose (N - 2 ^ r) (2 ^ m - 2 ^ r) : ZMod 2) = 1 := by
  rw [choose_zmod2_eq_one_iff]
  intro b hb
  have hlt_m : b < m := by
    by_contra hge; push_neg at hge
    have hlt : 2 ^ m - 2 ^ r < 2 ^ b := by
      have h1 : 2 ^ m ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hge
      have h2 : 0 < 2 ^ r := by positivity
      have h3 : 2 ^ r ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hrm)
      omega
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt] at hb
    simp at hb
  have hge_r : r ≤ b := by
    by_contra hlt; push_neg at hlt
    have hpow1 : 2 ^ m = 2 ^ (m - b) * 2 ^ b := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hpow2 : 2 ^ r = 2 ^ (r - b) * 2 ^ b := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (2 ^ m - 2 ^ r) / 2 ^ b = 2 ^ (m - b) - 2 ^ (r - b) := by
      rw [hpow1, hpow2, ← Nat.sub_mul, Nat.mul_div_cancel _ (by positivity)]
    have h1 : 2 ∣ 2 ^ (m - b) := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2 ^ (r - b) := dvd_pow_self 2 (by omega)
    rcases h1 with ⟨t1, ht1⟩; rcases h2 with ⟨t2, ht2⟩
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, ht1, ht2] at hb
    have h0 : (2 * t1 - 2 * t2) % 2 = 0 := by omega
    simp [h0] at hb
  have hgap_mod : N % 2 ^ m < 2 ^ r := by
    by_contra hge; push_neg at hge
    have hpos : 0 < (N % 2 ^ m) / 2 ^ r := Nat.div_pos hge (by positivity)
    have hne : (N % 2 ^ m) / 2 ^ r ≠ 0 := Nat.ne_of_gt hpos
    have hex : ∃ j, ((N % 2 ^ m) / 2 ^ r).testBit j = true := by
      by_contra hall; push_neg at hall
      apply hne; apply Nat.eq_of_testBit_eq; intro j; simp [hall j]
    rcases hex with ⟨j, hj⟩
    have hj_lt : j < m - r := by
      by_contra hjge; push_neg at hjge
      have hbound : (N % 2 ^ m) / 2 ^ r < 2 ^ j := by
        calc (N % 2 ^ m) / 2 ^ r < 2 ^ m / 2 ^ r := by
              rw [Nat.div_lt_iff_lt_mul (by positivity)]
              have hlt' := Nat.mod_lt N (show 0 < 2 ^ m by positivity)
              have hmul : 2 ^ m / 2 ^ r * 2 ^ r = 2 ^ m :=
                Nat.div_mul_cancel (Nat.pow_dvd_pow 2 (Nat.le_of_lt hrm))
              rw [hmul]; exact hlt'
          _ = 2 ^ (m - r) := by rw [Nat.pow_div (Nat.le_of_lt hrm) (by decide)]
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hjge
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hbound] at hj
      simp at hj
    have hbit : N.testBit (r + j) = true := by
      have h1 : (N % 2 ^ m).testBit (r + j) = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul]
        simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hj
      rw [Nat.testBit_mod_two_pow] at h1
      simpa [show r + j < m by omega] using h1
    have hfalse := hgap (r + j) (by omega) (by omega)
    rw [hbit] at hfalse; simp at hfalse
  have hdiv_m_odd : N / 2 ^ m % 2 = 1 := by
    simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hm
  have hN_eq : N - 2 ^ r = (N / 2 ^ m - 1) * 2 ^ m + ((2 ^ m - 2 ^ r) + N % 2 ^ m) := by
    have hdm := Nat.div_add_mod N (2 ^ m)
    have hge1 : 1 ≤ N / 2 ^ m :=
      Nat.pos_of_ne_zero (fun hz => by rw [hz] at hdiv_m_odd; simp at hdiv_m_odd)
    have hr_le_m : 2 ^ r ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hrm)
    have hsplit : 2 ^ m * (N / 2 ^ m) = (N / 2 ^ m - 1) * 2 ^ m + 2 ^ m := by
      calc 2 ^ m * (N / 2 ^ m) = (N / 2 ^ m) * 2 ^ m := mul_comm _ _
        _ = ((N / 2 ^ m - 1) + 1) * 2 ^ m := by rw [Nat.sub_add_cancel hge1]
        _ = (N / 2 ^ m - 1) * 2 ^ m + 2 ^ m := by rw [add_mul, one_mul]
    conv_lhs => rw [← hdm, hsplit]
    omega
  have hdiv_b : (N - 2 ^ r) / 2 ^ b =
      (N / 2 ^ m - 1) * 2 ^ (m - b) + ((2 ^ m - 2 ^ r) + N % 2 ^ m) / 2 ^ b := by
    have hpow : 2 ^ m = 2 ^ b * 2 ^ (m - b) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt_m)]
    have h1 : (N / 2 ^ m - 1) * 2 ^ m = 2 ^ b * ((N / 2 ^ m - 1) * 2 ^ (m - b)) := by
      rw [hpow]; ring
    rw [hN_eq, h1, Nat.mul_add_div (by positivity)]
  have hrem_div : ((2 ^ m - 2 ^ r) + N % 2 ^ m) / 2 ^ b = 2 ^ (m - b) - 1 := by
    have hpow_mb : 2 ^ m = 2 ^ (m - b) * 2 ^ b := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt_m)]
    have hlt_b : N % 2 ^ m < 2 ^ b := lt_of_lt_of_le hgap_mod (Nat.pow_le_pow_right (by decide) hge_r)
    have hpow_br : 2 ^ r ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hge_r
    have hlo : (2 ^ (m - b) - 1) * 2 ^ b ≤ (2 ^ m - 2 ^ r) + N % 2 ^ m := by
      rw [Nat.sub_mul, one_mul, ← hpow_mb]; omega
    have hhi : (2 ^ m - 2 ^ r) + N % 2 ^ m < (2 ^ (m - b)) * 2 ^ b := by
      rw [← hpow_mb]; omega
    have hge_q : 2 ^ (m - b) - 1 ≤ ((2 ^ m - 2 ^ r) + N % 2 ^ m) / 2 ^ b := by
      rw [Nat.le_div_iff_mul_le (by positivity)]; exact hlo
    have hlt_q : ((2 ^ m - 2 ^ r) + N % 2 ^ m) / 2 ^ b < 2 ^ (m - b) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact hhi
    omega
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv_b, hrem_div]
  have h2div : 2 ∣ 2 ^ (m - b) := dvd_pow_self 2 (by omega)
  rcases h2div with ⟨t, ht⟩
  have htpos : 1 ≤ t := by
    have : 2 ≤ 2 ^ (m - b) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m - b) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [ht]
  have hmul : (N / 2 ^ m - 1) * (2 * t) = 2 * ((N / 2 ^ m - 1) * t) := by ring
  rw [hmul]
  have hodd : (2 * ((N / 2 ^ m - 1) * t) + (2 * t - 1)) % 2 = 1 := by omega
  simp [hodd]

/-! ### Section 2: Reduced coproduct on `ξ₁^{m+1}` and 3-fold coefficient functional -/

private lemma milnorBarComul_xi1Pow (m : ℕ) :
    milnorBarComul (xi1Pow m) =
      ∑ j ∈ Finset.range m,
        (Nat.choose (m + 1) (j + 1) : ZMod 2) •
          (xi1Pow j ⊗ₜ[ZMod 2] xi1Pow (m - 1 - j)) := by
  simp only [milnorBarComul, LinearMap.comp_apply, Submodule.coe_subtype,
    AlgHom.toLinearMap_apply, xi1Pow]
  rw [map_pow, milnorComul_xi_one, add_pow]
  simp only [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul, map_sum]
  have hterm : ∀ k : ℕ,
      (TensorProduct.map augProj augProj)
        (((xi 1 ^ k) ⊗ₜ[ZMod 2] (xi 1 ^ (m + 1 - k))) * (Nat.choose (m + 1) k : _)) =
      (Nat.choose (m + 1) k : ZMod 2) •
        (augProj (xi 1 ^ k) ⊗ₜ[ZMod 2] augProj (xi 1 ^ (m + 1 - k))) := by
    intro k
    have hsmul :
        (((xi 1 ^ k) ⊗ₜ[ZMod 2] (xi 1 ^ (m + 1 - k)) :
            TensorProduct (ZMod 2) MilnorDual MilnorDual) *
          (Nat.choose (m + 1) k : TensorProduct (ZMod 2) MilnorDual MilnorDual)) =
        (Nat.choose (m + 1) k : ZMod 2) •
          ((xi 1 ^ k) ⊗ₜ[ZMod 2] (xi 1 ^ (m + 1 - k))) := by
      rw [mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
    rw [hsmul, LinearMap.map_smul, TensorProduct.map_tmul]
  simp_rw [hterm]
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, augProj_one, TensorProduct.tmul_zero,
    smul_zero, add_zero]
  rw [Finset.sum_range_succ', pow_zero, augProj_one, TensorProduct.zero_tmul,
    smul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hsub : m + 1 - (j + 1) = (m - 1 - j) + 1 := by omega
  rw [hsub]
  congr 1
  congr 1
  · exact augProj_subtype (xi1Pow j)
  · exact augProj_subtype (xi1Pow (m - 1 - j))

private noncomputable def e1 (a : ℕ) : CobarTerm 1 :=
  (1 : ZMod 2) ⊗ₜ[ZMod 2] xi1Pow a

private noncomputable def e2 (a b : ℕ) : CobarTerm 2 :=
  e1 a ⊗ₜ[ZMod 2] xi1Pow b

private noncomputable def e3 (a b c : ℕ) : CobarTerm 3 :=
  e2 a b ⊗ₜ[ZMod 2] xi1Pow c

private lemma cobarDiff_e1 (m : ℕ) :
    cobarDiff 1 (e1 m) =
      ∑ j ∈ Finset.range m,
        (Nat.choose (m + 1) (j + 1) : ZMod 2) • e2 j (m - 1 - j) := by
  let fAssoc := (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] xi1Pow m : CobarTerm 2) +
    fAssoc ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xi1Pow m)) = _
  rw [TensorProduct.zero_tmul, zero_add, milnorBarComul_xi1Pow, TensorProduct.tmul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [TensorProduct.tmul_smul, LinearMap.map_smul]
  change (Nat.choose (m + 1) (j + 1) : ZMod 2) •
    ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] (xi1Pow j ⊗ₜ[ZMod 2] xi1Pow (m - 1 - j)))) = _
  rw [TensorProduct.assoc_symm_tmul]
  rfl

private lemma cobarDiff_e2 (a b : ℕ) :
    cobarDiff 2 (e2 a b) =
      (∑ j ∈ Finset.range a,
        (Nat.choose (a + 1) (j + 1) : ZMod 2) • e3 j (a - 1 - j) b) +
      (∑ k ∈ Finset.range b,
        (Nat.choose (b + 1) (k + 1) : ZMod 2) • e3 a k (b - 1 - k)) := by
  let fAssoc := (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
  change ((cobarDiff 1 (e1 a)) ⊗ₜ[ZMod 2] xi1Pow b : CobarTerm 3) +
    fAssoc (e1 a ⊗ₜ[ZMod 2] milnorBarComul (xi1Pow b)) = _
  rw [cobarDiff_e1, TensorProduct.sum_tmul, milnorBarComul_xi1Pow, TensorProduct.tmul_sum, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [TensorProduct.tmul_smul, LinearMap.map_smul]
  change (Nat.choose (b + 1) (k + 1) : ZMod 2) •
    ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
      (e1 a ⊗ₜ[ZMod 2] (xi1Pow k ⊗ₜ[ZMod 2] xi1Pow (b - 1 - k)))) = _
  rw [TensorProduct.assoc_symm_tmul]
  rfl

private noncomputable def xi1Coeff (m : ℕ) : milnorAugIdeal →ₗ[ZMod 2] ZMod 2 :=
  (MvPolynomial.lcoeff (ZMod 2) (Finsupp.single (1 : ℕ+) (m + 1))).comp milnorAugIdeal.subtype

private lemma xi1Coeff_xi1Pow (m k : ℕ) :
    xi1Coeff m (xi1Pow k) = if k = m then 1 else 0 := by
  simp only [xi1Coeff, LinearMap.comp_apply, Submodule.coe_subtype,
    MvPolynomial.lcoeff_apply, xi1Pow]
  rw [xi_pos Nat.one_pos]
  change MvPolynomial.coeff (Finsupp.single (1 : ℕ+) (m + 1))
      ((MvPolynomial.X (1 : ℕ+) : MilnorDual) ^ (k + 1)) = _
  have hmon : (MvPolynomial.X (1 : ℕ+) : MilnorDual) ^ (k + 1) =
      MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (k + 1)) (1 : ZMod 2) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  rw [hmon, MvPolynomial.coeff_monomial]
  have hiff : Finsupp.single (1 : ℕ+) (k + 1) = Finsupp.single (1 : ℕ+) (m + 1) ↔ k = m := by
    constructor
    · intro h
      have := congrArg (fun f : ℕ+ →₀ ℕ => f 1) h
      simp at this
      omega
    · intro h; subst h; rfl
  by_cases h : k = m
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun heq => h (hiff.mp heq)), if_neg h]

private noncomputable def eval1 (u : ℕ) : CobarTerm 1 →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun (c : ZMod 2) (x : milnorAugIdeal) => c * xi1Coeff u x)
      (fun _ _ _ => by ring)
      (fun _ _ _ => by simp [smul_eq_mul]; ring)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp [smul_eq_mul]; ring))

private noncomputable def eval2 (u v : ℕ) : CobarTerm 2 →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun (t : CobarTerm 1) (x : milnorAugIdeal) => eval1 u t * xi1Coeff v x)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp [smul_eq_mul]; ring)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp [smul_eq_mul]; ring))

private noncomputable def eval3 (u v w : ℕ) : CobarTerm 3 →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun (t : CobarTerm 2) (x : milnorAugIdeal) => eval2 u v t * xi1Coeff w x)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp [smul_eq_mul]; ring)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp [smul_eq_mul]; ring))

private lemma eval1_e1 (u a : ℕ) :
    eval1 u (e1 a) = if a = u then 1 else 0 := by
  dsimp only [eval1, e1]
  rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, one_mul, xi1Coeff_xi1Pow]

private lemma eval2_e2 (u v a b : ℕ) :
    eval2 u v (e2 a b) = (if a = u then 1 else 0) * (if b = v then 1 else 0) := by
  dsimp only [eval2, e2]
  rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, eval1_e1, xi1Coeff_xi1Pow]

private lemma eval3_e3 (u v w a b c : ℕ) :
    eval3 u v w (e3 a b c) = if a = u ∧ b = v ∧ c = w then 1 else 0 := by
  dsimp only [eval3, e3]
  rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, eval2_e2, xi1Coeff_xi1Pow]
  by_cases ha : a = u <;> by_cases hb : b = v <;> by_cases hc : c = w <;> simp [ha, hb, hc]

private lemma eval3_cobarDiff_e2 (u v w a b : ℕ) :
    eval3 u v w (cobarDiff 2 (e2 a b)) =
      (if a = u + v + 1 ∧ b = w then (Nat.choose (u + v + 2) (u + 1) : ZMod 2) else 0) +
      (if a = u ∧ b = v + w + 1 then (Nat.choose (v + w + 2) (v + 1) : ZMod 2) else 0) := by
  rw [cobarDiff_e2, map_add, map_sum, map_sum]
  congr 1
  · simp_rw [LinearMap.map_smul, smul_eq_mul]
    by_cases hcond : a = u + v + 1 ∧ b = w
    · rcases hcond with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single u]
      · have h1 : u + v + 1 - 1 - u = v := by omega
        have h2 : u + v + 1 + 1 = u + v + 2 := by omega
        rw [h1, h2, eval3_e3]
        simp
      · intro j _ hju
        rw [eval3_e3]; simp [hju]
      · intro hu; exfalso; exact hu (Finset.mem_range.mpr (by omega))
    · rw [if_neg hcond]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      have hne : ¬ (j = u ∧ a - 1 - j = v ∧ b = w) := by
        rintro ⟨rfl, h1, rfl⟩; exact hcond ⟨by omega, rfl⟩
      rw [eval3_e3]; simp [hne]
  · simp_rw [LinearMap.map_smul, smul_eq_mul]
    by_cases hcond : a = u ∧ b = v + w + 1
    · rcases hcond with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single v]
      · have h1 : v + w + 1 - 1 - v = w := by omega
        have h2 : v + w + 1 + 1 = v + w + 2 := by omega
        rw [h1, h2, eval3_e3]
        simp
      · intro k _ hkv
        rw [eval3_e3]; simp [hkv]
      · intro hv; exfalso; exact hv (Finset.mem_range.mpr (by omega))
    · rw [if_neg hcond]
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      have hne : ¬ (a = u ∧ k = v ∧ b - 1 - k = w) := by
        rintro ⟨rfl, rfl, h1⟩; exact hcond ⟨rfl, by omega⟩
      rw [eval3_e3]; simp [hne]

/-! ### Section 3: Classification of degree-`N` cocycle coefficient functions -/

private def IsDegCocycle (N : ℕ) (f : ℕ → ZMod 2) : Prop :=
  ∀ u a : ℕ, 1 ≤ u → u < a → a < N →
    (Nat.choose a u : ZMod 2) * f a = (Nat.choose (N - u) (a - u) : ZMod 2) * f u

private lemma isDegCocycle_add {N : ℕ} {f g : ℕ → ZMod 2}
    (hf : IsDegCocycle N f) (hg : IsDegCocycle N g) :
    IsDegCocycle N (fun a => f a + g a) := by
  intro u a hu hua haN
  rw [mul_add, mul_add, hf u a hu hua haN, hg u a hu hua haN]

private lemma isDegCocycle_smul {N : ℕ} (c : ZMod 2) {f : ℕ → ZMod 2}
    (hf : IsDegCocycle N f) :
    IsDegCocycle N (fun a => c * f a) := by
  intro u a hu hua haN
  calc (Nat.choose a u : ZMod 2) * (c * f a)
      = c * ((Nat.choose a u : ZMod 2) * f a) := by ring
    _ = c * ((Nat.choose (N - u) (a - u) : ZMod 2) * f u) := by rw [hf u a hu hua haN]
    _ = (Nat.choose (N - u) (a - u) : ZMod 2) * (c * f u) := by ring

private lemma isDegCocycle_choose (N : ℕ) :
    IsDegCocycle N (fun a => (Nat.choose N a : ZMod 2)) := by
  intro u a hu hua haN
  dsimp only
  have h1 : a ≤ N := Nat.le_of_lt haN
  have h2 : u ≤ a := Nat.le_of_lt hua
  have hnat : Nat.choose a u * Nat.choose N a = Nat.choose (N - u) (a - u) * Nat.choose N u := by
    have := Nat.choose_mul h1 h2
    rw [mul_comm (Nat.choose N a) (Nat.choose a u), mul_comm (Nat.choose N u)] at this
    exact this
  rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]

private lemma isDegCocycle_two_pow_pair (i j : ℕ) :
    IsDegCocycle (2 ^ i + 2 ^ j) (fun a => if a = 2 ^ i then 1 else 0) := by
  intro u a hu hua haN
  by_cases ha : a = 2 ^ i
  · subst ha
    have hchoose0 : (Nat.choose (2 ^ i) u : ZMod 2) = 0 := by
      rw [choose_zmod2_eq_zero_iff]
      intro hall
      have hne : u ≠ 0 := by omega
      have hex : ∃ b, u.testBit b = true := by
        by_contra hnone; push_neg at hnone
        exact hne (Nat.eq_of_testBit_eq fun b => by simp [hnone b])
      rcases hex with ⟨b, hb⟩
      have hbi := hall b hb
      rw [Nat.testBit_two_pow] at hbi
      have hbi' : i = b := of_decide_eq_true hbi
      subst hbi'
      have : 2 ^ i ≤ u := by
        by_contra hlt'; push_neg at hlt'
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt'] at hb
        simp at hb
      omega
    have hu_ne : u ≠ 2 ^ i := by omega
    simp [hchoose0, hu_ne]
  · by_cases hu' : u = 2 ^ i
    · subst hu'
      have hsub : 2 ^ i + 2 ^ j - 2 ^ i = 2 ^ j := by omega
      have hlt_j : a - 2 ^ i < 2 ^ j := by omega
      have hchoose0 : (Nat.choose (2 ^ j) (a - 2 ^ i) : ZMod 2) = 0 := by
        rw [choose_zmod2_eq_zero_iff]
        intro hall
        have hex : ∃ b, (a - 2 ^ i).testBit b = true := by
          by_contra hnone; push_neg at hnone
          exact (show a - 2 ^ i ≠ 0 by omega) (Nat.eq_of_testBit_eq fun b => by simp [hnone b])
        rcases hex with ⟨b, hb⟩
        have hbj := hall b hb
        rw [Nat.testBit_two_pow] at hbj
        have hbj' : j = b := of_decide_eq_true hbj
        subst hbj'
        have : 2 ^ j ≤ a - 2 ^ i := by
          by_contra hlt'; push_neg at hlt'
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt'] at hb
          simp at hb
        omega
      simp [ha, hsub, hchoose0]
    · simp [ha, hu']

private lemma eq_zero_of_eq_zero_on_two_pow {N : ℕ} {f : ℕ → ZMod 2}
    (hf : IsDegCocycle N f)
    (hpow : ∀ r : ℕ, 2 ^ r < N → f (2 ^ r) = 0) :
    ∀ a : ℕ, 1 ≤ a → a < N → f a = 0 := by
  intro a ha1 haN
  have hex : ∃ r, a.testBit r = true := by
    by_contra hnone; push_neg at hnone
    exact (show a ≠ 0 by omega) (Nat.eq_of_testBit_eq fun b => by simp [hnone b])
  classical
  let r := Nat.find hex
  have hr : a.testBit r = true := Nat.find_spec hex
  have hle : 2 ^ r ≤ a := by
    by_contra hlt; push_neg at hlt
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt] at hr
    simp at hr
  by_cases heq : a = 2 ^ r
  · rw [heq]; exact hpow r (heq ▸ haN)
  · have hlt : 2 ^ r < a := lt_of_le_of_ne hle (Ne.symm heq)
    have hcoc := hf (2 ^ r) a Nat.one_le_two_pow hlt haN
    rw [choose_zmod2_two_pow_eq_one hr, one_mul, hpow r (lt_trans hlt haN), mul_zero] at hcoc
    exact hcoc

private lemma eq_zero_at_zero_bit {N : ℕ} {f : ℕ → ZMod 2}
    (hf : IsDegCocycle N f) {r : ℕ}
    (hr0 : N.testBit r = false)
    (hex : ∃ m, r < m ∧ N.testBit m = true ∧ 2 ^ m < N) :
    f (2 ^ r) = 0 := by
  classical
  have hex' : ∃ m, r < m ∧ N.testBit m = true := by
    rcases hex with ⟨m, hrm, hm, _⟩; exact ⟨m, hrm, hm⟩
  let m := Nat.find hex'
  have hm_spec : r < m ∧ N.testBit m = true := Nat.find_spec hex'
  have hm_ltN : 2 ^ m < N := by
    rcases hex with ⟨m0, hrm0, hm0, hm0lt⟩
    have hm_le : m ≤ m0 := Nat.find_min' hex' ⟨hrm0, hm0⟩
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hm_le) hm0lt
  have hgap : ∀ b, r ≤ b → b < m → N.testBit b = false := by
    intro b hrb hbm
    by_cases hbr : b = r
    · subst hbr; exact hr0
    · by_contra htrue
      have hb_true : N.testBit b = true := Bool.eq_true_of_not_eq_false htrue
      exact Nat.find_min hex' hbm ⟨by omega, hb_true⟩
  have hcoc := hf (2 ^ r) (2 ^ m) Nat.one_le_two_pow
    (Nat.pow_lt_pow_right (by decide) hm_spec.1) hm_ltN
  rw [choose_zmod2_two_pow_eq_zero hm_spec.1, zero_mul,
    choose_zmod2_sub_gap hm_spec.1 hm_spec.2 hgap, one_mul] at hcoc
  exact hcoc.symm

private lemma eq_at_two_set_bits {N : ℕ} {f : ℕ → ZMod 2}
    (hf : IsDegCocycle N f) {r s : ℕ} (hrs : r ≠ s)
    (hr : N.testBit r = true) (hs : N.testBit s = true)
    (hsum : 2 ^ r + 2 ^ s < N) :
    f (2 ^ r) = f (2 ^ s) := by
  have htest_r : (2 ^ r + 2 ^ s).testBit r = true := testBit_two_pow_add_two_pow hrs
  have htest_s : (2 ^ r + 2 ^ s).testBit s = true := by
    rw [add_comm]; exact testBit_two_pow_add_two_pow hrs.symm
  have hc1 := hf (2 ^ r) (2 ^ r + 2 ^ s) Nat.one_le_two_pow
    (Nat.lt_add_of_pos_right (by positivity)) hsum
  have hc2 := hf (2 ^ s) (2 ^ r + 2 ^ s) Nat.one_le_two_pow
    (Nat.lt_add_of_pos_left (by positivity)) hsum
  rw [choose_zmod2_two_pow_eq_one htest_r, one_mul,
    Nat.add_sub_cancel_left, choose_zmod2_two_pow_eq_one (testBit_sub_two_pow_of_ne hrs hr hs),
    one_mul] at hc1
  rw [choose_zmod2_two_pow_eq_one htest_s, one_mul,
    Nat.add_sub_cancel_right, choose_zmod2_two_pow_eq_one (testBit_sub_two_pow_of_ne hrs.symm hs hr),
    one_mul] at hc2
  exact hc1.symm.trans hc2

private lemma degCocycle_two_pow {m : ℕ} (hm : 1 ≤ m) {f : ℕ → ZMod 2}
    (hf : IsDegCocycle (2 ^ m) f) :
    ∀ a : ℕ, 1 ≤ a → a < 2 ^ m → a ≠ 2 ^ (m - 1) → f a = 0 := by
  have hpow_lt : ∀ r : ℕ, r < m - 1 → f (2 ^ r) = 0 := by
    intro r hr
    have hlt1 : 2 ^ r < 2 ^ (m - 1) := Nat.pow_lt_pow_right (by decide) hr
    have hlt2 : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
    have hcoc := hf (2 ^ r) (2 ^ (m - 1)) Nat.one_le_two_pow hlt1 hlt2
    rw [choose_zmod2_two_pow_eq_zero hr, zero_mul] at hcoc
    have hsub_choose : (Nat.choose (2 ^ m - 2 ^ r) (2 ^ (m - 1) - 2 ^ r) : ZMod 2) = 1 := by
      have hm_eq : 2 ^ m - 2 ^ r = 2 ^ (m - 1) + (2 ^ (m - 1) - 2 ^ r) := by
        have : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
          ring
        omega
      rw [choose_zmod2_eq_one_iff]
      intro b hb
      have hlt_b : b < m - 1 := by
        by_contra hge; push_neg at hge
        have hlt' : 2 ^ (m - 1) - 2 ^ r < 2 ^ b := by
          have : 2 ^ (m - 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hge
          have : 0 < 2 ^ r := by positivity
          omega
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt'] at hb
        simp at hb
      rw [hm_eq, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ (m - 1) = 2 ^ b * 2 ^ (m - 1 - b) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt_b)]
      have hdiv : (2 ^ (m - 1) + (2 ^ (m - 1) - 2 ^ r)) / 2 ^ b =
          2 ^ (m - 1 - b) + (2 ^ (m - 1) - 2 ^ r) / 2 ^ b := by
        conv_lhs => arg 1; arg 1; rw [hpow]
        exact Nat.mul_add_div (by positivity) _ _
      rw [hdiv]
      have h2div : 2 ∣ 2 ^ (m - 1 - b) := dvd_pow_self 2 (by omega)
      rcases h2div with ⟨t, ht⟩
      rw [ht]
      have hb' : (2 ^ (m - 1) - 2 ^ r) / 2 ^ b % 2 = 1 := by
        simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hb
      have hodd : (2 * t + (2 ^ (m - 1) - 2 ^ r) / 2 ^ b) % 2 = 1 := by omega
      simp [hodd]
    rw [hsub_choose, one_mul] at hcoc
    exact hcoc.symm
  intro a ha1 haN hane
  have hex : ∃ r, a.testBit r = true := by
    by_contra hnone; push_neg at hnone
    exact (show a ≠ 0 by omega) (Nat.eq_of_testBit_eq fun b => by simp [hnone b])
  classical
  let r := Nat.find hex
  have hr : a.testBit r = true := Nat.find_spec hex
  have hle : 2 ^ r ≤ a := by
    by_contra hlt; push_neg at hlt
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt] at hr
    simp at hr
  have hr_lt_m : r < m := by
    by_contra hge; push_neg at hge
    have : 2 ^ m ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hge
    omega
  by_cases hrm1 : r = m - 1
  · exfalso
    apply hane
    have hle' : 2 ^ (m - 1) ≤ a := hrm1 ▸ hle
    have hdiv_ge : 1 ≤ a / 2 ^ (m - 1) := Nat.div_pos hle' (by positivity)
    have hdiv_lt : a / 2 ^ (m - 1) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have : 2 * 2 ^ (m - 1) = 2 ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        ring
      omega
    have hq1 : a / 2 ^ (m - 1) = 1 := by omega
    have hrem0 : a % 2 ^ (m - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro b
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases hb : b < m - 1
      · simp only [hb, decide_true, Bool.true_and]
        by_contra htrue
        exact Nat.find_min hex (show b < r by omega) (Bool.eq_true_of_not_eq_false htrue)
      · simp [hb]
    have hdm := Nat.div_add_mod a (2 ^ (m - 1))
    rw [hq1, hrem0] at hdm
    omega
  · have hr_lt : r < m - 1 := by omega
    by_cases heq : a = 2 ^ r
    · rw [heq]; exact hpow_lt r hr_lt
    · have hlt : 2 ^ r < a := lt_of_le_of_ne hle (Ne.symm heq)
      have hcoc := hf (2 ^ r) a Nat.one_le_two_pow hlt haN
      rw [choose_zmod2_two_pow_eq_one hr, one_mul, hpow_lt r hr_lt, mul_zero] at hcoc
      exact hcoc

private lemma degCocycle_decompose {N : ℕ} (hN : 2 ≤ N) {f : ℕ → ZMod 2}
    (hf : IsDegCocycle N f) :
    (∃ m : ℕ, N = 2 ^ (m + 1) ∧
      ∀ a, 1 ≤ a → a < N → f a = if a = 2 ^ m then f (2 ^ m) else 0) ∨
    (∃ i j : ℕ, i < j ∧ N = 2 ^ i + 2 ^ j ∧
      ∀ a, 1 ≤ a → a < N →
        f a = (if a = 2 ^ i then f (2 ^ i) else 0) + (if a = 2 ^ j then f (2 ^ j) else 0)) ∨
    (∃ c : ZMod 2, ∀ a, 1 ≤ a → a < N → f a = c * (Nat.choose N a : ZMod 2)) := by
  classical
  have hex1 : ∃ r, N.testBit r = true := by
    by_contra hnone; push_neg at hnone
    exact (show N ≠ 0 by omega) (Nat.eq_of_testBit_eq fun b => by simp [hnone b])
  let k := Nat.find hex1
  have hk : N.testBit k = true := Nat.find_spec hex1
  have hge_k : 2 ^ k ≤ N := by
    by_contra hlt; push_neg at hlt
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt] at hk
    simp at hk
  by_cases h1 : N = 2 ^ k
  · left
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at h1
      omega
    refine ⟨k - 1, by rw [Nat.sub_add_cancel hk_pos]; exact h1, ?_⟩
    intro a ha1 haN
    by_cases ha : a = 2 ^ (k - 1)
    · simp [ha]
    · simp only [ha, ↓reduceIte]
      have hf' : IsDegCocycle (2 ^ k) f := h1 ▸ hf
      exact degCocycle_two_pow hk_pos hf' a ha1 (h1 ▸ haN) ha
  · have hlt_k : 2 ^ k < N := lt_of_le_of_ne hge_k (Ne.symm h1)
    have hex2 : ∃ j, k < j ∧ N.testBit j = true := by
      by_contra hnone; push_neg at hnone
      apply h1
      apply Nat.eq_of_testBit_eq
      intro b
      rw [Nat.testBit_two_pow]
      by_cases hbk : k = b
      · subst hbk; simp [hk]
      · simp only [hbk, decide_false]
        by_cases hlt : b < k
        · by_contra htrue
          exact Nat.find_min hex1 hlt (Bool.eq_true_of_not_eq_false htrue)
        · exact Bool.eq_false_iff.mpr (fun ht => by
            have := hnone b (by omega)
            rw [ht] at this; simp at this)
    let j := Nat.find hex2
    have hj_spec : k < j ∧ N.testBit j = true := Nat.find_spec hex2
    have hsum_le : 2 ^ k + 2 ^ j ≤ N := by
      have hsub_bit := testBit_sub_two_pow_of_ne (Nat.ne_of_lt hj_spec.1) hk hj_spec.2
      have hge_j : 2 ^ j ≤ N - 2 ^ k := by
        by_contra hlt; push_neg at hlt
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt] at hsub_bit
        simp at hsub_bit
      omega
    by_cases h2 : N = 2 ^ k + 2 ^ j
    · right; left
      refine ⟨k, j, hj_spec.1, h2, ?_⟩
      let g : ℕ → ZMod 2 := fun a =>
        f a + (f (2 ^ k) * (if a = 2 ^ k then 1 else 0)) +
              (f (2 ^ j) * (if a = 2 ^ j then 1 else 0))
      have hg_coc : IsDegCocycle N g := by
        have hcoc1 : IsDegCocycle N (fun a => if a = 2 ^ k then 1 else 0) :=
          h2 ▸ isDegCocycle_two_pow_pair k j
        have hcoc2 : IsDegCocycle N (fun a => if a = 2 ^ j then 1 else 0) := by
          have h2' : N = 2 ^ j + 2 ^ k := by rw [h2, add_comm]
          exact h2' ▸ isDegCocycle_two_pow_pair j k
        exact isDegCocycle_add (isDegCocycle_add hf (isDegCocycle_smul _ hcoc1))
          (isDegCocycle_smul _ hcoc2)
      have hg_pow : ∀ r, 2 ^ r < N → g (2 ^ r) = 0 := by
        intro r hrN
        by_cases hrk : r = k
        · subst hrk
          have hne : (2 ^ k : ℕ) ≠ 2 ^ j :=
            Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) hj_spec.1)
          simp only [g, ↓reduceIte, mul_one, hne, mul_zero, add_zero, zmod2_add_self]
        · by_cases hrj : r = j
          · subst hrj
            have hne : (2 ^ j : ℕ) ≠ 2 ^ k :=
              Nat.ne_of_gt (Nat.pow_lt_pow_right (by decide) hj_spec.1)
            simp only [g, hne, ↓reduceIte, mul_zero, add_zero, mul_one, zmod2_add_self]
          · have hr_lt_j : r < j := by
              by_contra hge; push_neg at hge
              have hgt : j < r := lt_of_le_of_ne hge (Ne.symm hrj)
              have : 2 ^ k + 2 ^ j < 2 ^ r := by
                have h1' : 2 ^ k < 2 ^ j := Nat.pow_lt_pow_right (by decide) hj_spec.1
                have h2' : 2 * 2 ^ j ≤ 2 ^ r := by
                  calc 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ, mul_comm]
                    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              omega
            have hr0 : N.testBit r = false := by
              by_cases hlt : r < k
              · by_contra htrue
                exact Nat.find_min hex1 hlt (Bool.eq_true_of_not_eq_false htrue)
              · by_contra htrue
                exact Nat.find_min hex2 hr_lt_j ⟨by omega, Bool.eq_true_of_not_eq_false htrue⟩
            have hj_ltN : 2 ^ j < N := by rw [h2]; exact Nat.lt_add_of_pos_left (by positivity)
            exact eq_zero_at_zero_bit hg_coc hr0 ⟨j, hr_lt_j, hj_spec.2, hj_ltN⟩
      have hg_zero := eq_zero_of_eq_zero_on_two_pow hg_coc hg_pow
      intro a ha1 haN
      have hga := hg_zero a ha1 haN
      have hga' : f a + ((if a = 2 ^ k then f (2 ^ k) else 0) +
          (if a = 2 ^ j then f (2 ^ j) else 0)) = 0 := by
        simpa [g, mul_ite, add_assoc] using hga
      exact zmod2_eq_of_add_eq_zero hga'
    · right; right
      have hsum_lt : 2 ^ k + 2 ^ j < N := lt_of_le_of_ne hsum_le (Ne.symm h2)
      refine ⟨f (2 ^ k), ?_⟩
      let g : ℕ → ZMod 2 := fun a => f a + f (2 ^ k) * (Nat.choose N a : ZMod 2)
      have hg_coc : IsDegCocycle N g :=
        isDegCocycle_add hf (isDegCocycle_smul _ (isDegCocycle_choose N))
      have hgk : g (2 ^ k) = 0 := by
        simp only [g, choose_zmod2_two_pow_eq_one hk, mul_one, zmod2_add_self]
      have hgj : g (2 ^ j) = 0 := by
        have heq := eq_at_two_set_bits hg_coc (Nat.ne_of_lt hj_spec.1) hk hj_spec.2 hsum_lt
        rw [← heq, hgk]
      have hg_pow : ∀ r, 2 ^ r < N → g (2 ^ r) = 0 := by
        intro r hrN
        by_cases hr_bit : N.testBit r = true
        · by_cases hrk : r = k
          · rw [hrk]; exact hgk
          · by_cases hrj : r = j
            · rw [hrj]; exact hgj
            · have hsum_kr : 2 ^ k + 2 ^ r < N := by
                have h1' := testBit_sub_two_pow_of_ne (Ne.symm hrk) hk hr_bit
                have h2' : (N - 2 ^ k).testBit j = true :=
                  testBit_sub_two_pow_of_ne (Nat.ne_of_lt hj_spec.1) hk hj_spec.2
                have h3' : (N - 2 ^ k - 2 ^ r).testBit j = true :=
                  testBit_sub_two_pow_of_ne hrj h1' h2'
                have hpos_j : 2 ^ j ≤ N - 2 ^ k - 2 ^ r := by
                  by_contra hlt; push_neg at hlt
                  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt] at h3'
                  simp at h3'
                have hge_r : 2 ^ r ≤ N - 2 ^ k := by
                  by_contra hlt; push_neg at hlt
                  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt] at h1'
                  simp at h1'
                have hpos : 0 < 2 ^ j := by positivity
                omega
              have heq := eq_at_two_set_bits hg_coc (Ne.symm hrk) hk hr_bit hsum_kr
              rw [← heq, hgk]
        · have hr0 : N.testBit r = false := Bool.eq_false_iff.mpr hr_bit
          have hex_m : ∃ m, r < m ∧ N.testBit m = true := by
            by_contra hnone; push_neg at hnone
            have hlt : N < 2 ^ r := by
              have hle' : N % 2 ^ r = N := by
                apply Nat.eq_of_testBit_eq
                intro b
                rw [Nat.testBit_mod_two_pow]
                by_cases hb : b < r
                · simp [hb]
                · simp only [hb, decide_false, Bool.false_and]
                  by_cases hbr : b = r
                  · subst hbr; exact hr0.symm
                  · exact (Bool.eq_false_iff.mpr (fun ht => by
                      have := hnone b (by omega); rw [ht] at this; simp at this)).symm
              rw [← hle']
              exact Nat.mod_lt N (by positivity)
            omega
          rcases hex_m with ⟨m, hrm, hm⟩
          have hm_ltN : 2 ^ m < N := by
            have hge_m : 2 ^ m ≤ N := by
              by_contra hlt; push_neg at hlt
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt] at hm
              simp at hm
            apply lt_of_le_of_ne hge_m
            intro heq
            rw [← heq] at hk hj_spec
            have hk_eq : k = m := by
              rw [Nat.testBit_two_pow] at hk
              exact (of_decide_eq_true hk).symm
            have hj_eq : j = m := by
              rw [Nat.testBit_two_pow] at hj_spec
              exact (of_decide_eq_true hj_spec.2).symm
            omega
          exact eq_zero_at_zero_bit hg_coc hr0 ⟨m, hrm, hm, hm_ltN⟩
      have hg_zero := eq_zero_of_eq_zero_on_two_pow hg_coc hg_pow
      intro a ha1 haN
      exact zmod2_eq_of_add_eq_zero (hg_zero a ha1 haN)

/-! ### Section 4: Assembly into `H²(A)` -/

private lemma xi1Pow_two_pow_pred (i : ℕ) : xi1Pow (2 ^ i - 1) = xiOnePowTwo i := by
  apply Subtype.ext
  change xi 1 ^ (2 ^ i - 1 + 1) = xi 1 ^ (2 ^ i)
  rw [Nat.sub_add_cancel Nat.one_le_two_pow]

private lemma cobarDiff_e2_two_pow (i j : ℕ) :
    cobarDiff 2 (e2 (2 ^ i - 1) (2 ^ j - 1)) = 0 := by
  have heq : e2 (2 ^ i - 1) (2 ^ j - 1) =
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 1) ⊗ₜ[ZMod 2] xiOnePowTwo j) := by
    simp only [e2, e1, xi1Pow_two_pow_pred]
  rw [heq]
  have h1 : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 1) = 0 := by
    change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2) +
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo i)) : CobarTerm 2) = 0
    rw [milnorBarComul_xiOnePowTwo, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      LinearEquiv.map_zero, add_zero]
  change ((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 1)) ⊗ₜ[ZMod 2]
      xiOnePowTwo j : CobarTerm 3) +
    ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 1) ⊗ₜ[ZMod 2]
        milnorBarComul (xiOnePowTwo j)) : CobarTerm 3) = 0
  rw [h1, milnorBarComul_xiOnePowTwo, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    LinearEquiv.map_zero, add_zero]

private lemma toCobarClass_e2_two_pow (i j : ℕ) :
    toCobarClass 2 ⟨e2 (2 ^ i - 1) (2 ^ j - 1), cobarDiff_e2_two_pow i j⟩ =
      cobarCup 1 1 (hClass i) (hClass j) := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  change e2 (2 ^ i - 1) (2 ^ j - 1) =
    (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 1) ⊗ₜ[ZMod 2] xiOnePowTwo j)
  simp only [e2, e1, xi1Pow_two_pow_pred]

private lemma mem_hCupSpan_e2_two_pow (i j : ℕ) :
    toCobarClass 2 ⟨e2 (2 ^ i - 1) (2 ^ j - 1), cobarDiff_e2_two_pow i j⟩ ∈
      Submodule.span (ZMod 2)
        (Set.range (fun q : ℕ × ℕ => cobarCup 1 1 (hClass q.2) (hClass q.1))) := by
  rw [toCobarClass_e2_two_pow]
  exact Submodule.subset_span ⟨(j, i), rfl⟩

/-- Main theorem (Adams 1960, Theorem 2.5.1(2), `ξ₁`-subalgebra step):
Every 2-cocycle in `pureXi1Pair ⊆ F²(A*)` represents a class in `H²(A)` lying in the
`ℤ₂`-linear span of the products `h_j h_i`. -/
theorem xi1_spanning
    (y : CobarTerm 2) (hy1 : y ∈ pureXi1Pair) (hy2 : cobarDiff 2 y = 0) :
    toCobarClass 2 (⟨y, hy2⟩ : LinearMap.ker (cobarDiff 2)) ∈
      Submodule.span (ZMod 2)
        (Set.range (fun q : ℕ × ℕ => cobarCup 1 1 (hClass q.2) (hClass q.1))) := by
  classical
  have hy_span : y ∈ Submodule.span (ZMod 2) (Set.range (fun p : ℕ × ℕ => e2 p.1 p.2)) := hy1
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy_span
  rcases hy_span with ⟨coeff, hcoeff⟩
  let F : ℕ × ℕ → ZMod 2 := fun p =>
    if 1 ≤ p.1 ∧ 1 ≤ p.2 then coeff (p.1 - 1, p.2 - 1) else 0
  have hF_pos : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → F (a, b) = coeff (a - 1, b - 1) := by
    intro a b ha hb
    dsimp only [F]
    rw [if_pos ⟨ha, hb⟩]
  have hcoc_all : ∀ N : ℕ, IsDegCocycle N (fun a => F (a, N - a)) := by
    intro N u a hu hua haN
    let v := a - u
    let w := N - a
    have hv : 1 ≤ v := by omega
    have hw : 1 ≤ w := by omega
    have h0 : eval3 (u - 1) (v - 1) (w - 1) (cobarDiff 2 y) = 0 := by
      rw [hy2, map_zero]
    rw [← hcoeff, Finsupp.sum, map_sum, map_sum] at h0
    simp_rw [LinearMap.map_smul, smul_eq_mul] at h0
    have h0' :
        (∑ p ∈ coeff.support,
          coeff p *
            ((if p.1 = (u - 1) + (v - 1) + 1 ∧ p.2 = w - 1 then
                (Nat.choose ((u - 1) + (v - 1) + 2) ((u - 1) + 1) : ZMod 2) else 0) +
             (if p.1 = u - 1 ∧ p.2 = (v - 1) + (w - 1) + 1 then
                (Nat.choose ((v - 1) + (w - 1) + 2) ((v - 1) + 1) : ZMod 2) else 0))) = 0 := by
      refine Eq.trans ?_ h0
      apply Finset.sum_congr rfl
      intro p _
      rw [eval3_cobarDiff_e2]
    have hsum_split :
        (∑ p ∈ coeff.support,
          coeff p *
            ((if p.1 = (u - 1) + (v - 1) + 1 ∧ p.2 = w - 1 then
                (Nat.choose ((u - 1) + (v - 1) + 2) ((u - 1) + 1) : ZMod 2) else 0) +
             (if p.1 = u - 1 ∧ p.2 = (v - 1) + (w - 1) + 1 then
                (Nat.choose ((v - 1) + (w - 1) + 2) ((v - 1) + 1) : ZMod 2) else 0))) =
        (Nat.choose a u : ZMod 2) * F (a, N - a) +
        (Nat.choose (N - u) (a - u) : ZMod 2) * F (u, N - u) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have h1 : (u - 1) + (v - 1) + 1 = a - 1 := by omega
      have h2 : (u - 1) + (v - 1) + 2 = a := by omega
      have h3 : (u - 1) + 1 = u := by omega
      have h4 : (v - 1) + (w - 1) + 1 = N - u - 1 := by omega
      have h5 : (v - 1) + (w - 1) + 2 = N - u := by omega
      have h6 : (v - 1) + 1 = a - u := by omega
      congr 1
      · by_cases hmem : (a - 1, w - 1) ∈ coeff.support
        · rw [Finset.sum_eq_single (a - 1, w - 1)]
          · rw [hF_pos a (N - a) (by omega) (by omega)]
            simp only [h1, h2, h3, and_self, ↓reduceIte, w, mul_comm]
          · intro p _ hpne
            have : ¬ (p.1 = (u - 1) + (v - 1) + 1 ∧ p.2 = w - 1) := by
              rintro ⟨hp1, hp2⟩; exact hpne (Prod.ext (by omega) hp2)
            simp [this]
          · intro hnm; exact absurd hmem hnm
        · have hzero : coeff (a - 1, w - 1) = 0 := by
            simpa [Finsupp.mem_support_iff] using hmem
          have hF0 : F (a, N - a) = 0 := by
            rw [hF_pos a (N - a) (by omega) (by omega)]; exact hzero
          rw [hF0, mul_zero]
          apply Finset.sum_eq_zero
          intro p hp
          have : ¬ (p.1 = (u - 1) + (v - 1) + 1 ∧ p.2 = w - 1) := by
            rintro ⟨hp1, hp2⟩
            exact hmem ((Prod.ext (by omega) hp2 : p = (a - 1, w - 1)) ▸ hp)
          simp [this]
      · by_cases hmem : (u - 1, N - u - 1) ∈ coeff.support
        · rw [Finset.sum_eq_single (u - 1, N - u - 1)]
          · rw [hF_pos u (N - u) (by omega) (by omega)]
            simp only [h4, h5, h6, and_self, ↓reduceIte, mul_comm]
          · intro p _ hpne
            have : ¬ (p.1 = u - 1 ∧ p.2 = (v - 1) + (w - 1) + 1) := by
              rintro ⟨hp1, hp2⟩; exact hpne (Prod.ext hp1 (by omega))
            simp [this]
          · intro hnm; exact absurd hmem hnm
        · have hzero : coeff (u - 1, N - u - 1) = 0 := by
            simpa [Finsupp.mem_support_iff] using hmem
          have hF0 : F (u, N - u) = 0 := by
            rw [hF_pos u (N - u) (by omega) (by omega)]; exact hzero
          rw [hF0, mul_zero]
          apply Finset.sum_eq_zero
          intro p hp
          have : ¬ (p.1 = u - 1 ∧ p.2 = (v - 1) + (w - 1) + 1) := by
            rintro ⟨hp1, hp2⟩
            exact hmem ((Prod.ext hp1 (by omega) : p = (u - 1, N - u - 1)) ▸ hp)
          simp [this]
    rw [hsum_split] at h0'
    exact zmod2_eq_of_add_eq_zero h0'
  let M := coeff.support.sup (fun p => p.1 + p.2 + 2) + 1
  have hy_deg : y = ∑ N ∈ Finset.Ico 2 M,
      ∑ a ∈ Finset.Ico 1 N, F (a, N - a) • e2 (a - 1) (N - a - 1) := by
    rw [← hcoeff, Finsupp.sum, Finset.sum_sigma']
    symm
    refine Finset.sum_bij_ne_zero (fun s _ _ => (s.2 - 1, s.1 - s.2 - 1)) ?_ ?_ ?_ ?_
    · intro s hs hne
      simp only [Finset.mem_sigma, Finset.mem_Ico] at hs
      have hFne : F (s.2, s.1 - s.2) ≠ 0 := by
        intro hz; rw [hz, zero_smul] at hne; exact hne rfl
      rw [hF_pos s.2 (s.1 - s.2) hs.2.1 (by omega)] at hFne
      exact Finsupp.mem_support_iff.mpr hFne
    · intro s₁ hs₁ _ s₂ hs₂ _ heq
      simp only [Finset.mem_sigma, Finset.mem_Ico] at hs₁ hs₂
      simp only [Prod.mk.injEq] at heq
      have h2 : s₁.2 = s₂.2 := by omega
      have h1 : s₁.1 = s₂.1 := by omega
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro p hp hne
      have hltM : p.1 + p.2 + 2 < M := by
        have hle := Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2 + 2) hp
        dsimp only at hle
        omega
      refine ⟨⟨p.1 + p.2 + 2, p.1 + 1⟩, ?_, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Ico]
        exact ⟨⟨by omega, hltM⟩, ⟨by omega, by omega⟩⟩
      · have hF : F (p.1 + 1, p.1 + p.2 + 2 - (p.1 + 1)) = coeff p := by
          rw [hF_pos (p.1 + 1) (p.1 + p.2 + 2 - (p.1 + 1)) (by omega) (by omega)]
          congr 1; exact Prod.ext (by omega) (by omega)
        rw [hF]
        have heq1 : p.1 + 1 - 1 = p.1 := by omega
        have heq2 : p.1 + p.2 + 2 - (p.1 + 1) - 1 = p.2 := by omega
        rw [heq1, heq2]
        exact hne
      · dsimp only; exact Prod.ext (by omega) (by omega)
    · intro s hs _
      simp only [Finset.mem_sigma, Finset.mem_Ico] at hs
      rw [hF_pos s.2 (s.1 - s.2) hs.2.1 (by omega)]
  have hdeg_decomp : ∀ N ∈ Finset.Ico 2 M,
      ∃ (zN : CobarTerm 1) (wN : LinearMap.ker (cobarDiff 2)),
        (∑ a ∈ Finset.Ico 1 N, F (a, N - a) • e2 (a - 1) (N - a - 1)) =
          cobarDiff 1 zN + wN.1 ∧
        toCobarClass 2 wN ∈ Submodule.span (ZMod 2)
          (Set.range (fun q : ℕ × ℕ => cobarCup 1 1 (hClass q.2) (hClass q.1))) := by
    intro N hN
    have hN2 : 2 ≤ N := (Finset.mem_Ico.mp hN).1
    rcases degCocycle_decompose hN2 (hcoc_all N) with
      ⟨m, hNm, hfa⟩ | ⟨i, j, hij, hNij, hfa⟩ | ⟨c, hfa⟩
    · let c0 := F (2 ^ m, N - 2 ^ m)
      let w0 : LinearMap.ker (cobarDiff 2) :=
        c0 • ⟨e2 (2 ^ m - 1) (2 ^ m - 1), cobarDiff_e2_two_pow m m⟩
      refine ⟨0, w0, ?_, ?_⟩
      · rw [map_zero, zero_add]
        have hltN : 2 ^ m < N := by
          have hpos : 0 < 2 ^ m := by positivity
          rw [hNm, pow_succ]; omega
        rw [Finset.sum_eq_single (2 ^ m)]
        · have hsub : N - 2 ^ m = 2 ^ m := by rw [hNm, pow_succ]; omega
          simp [w0, c0, hsub]
        · intro a ha hane
          rw [Finset.mem_Ico] at ha
          rw [hfa a ha.1 ha.2, if_neg hane, zero_smul]
        · intro hnm
          exact absurd (Finset.mem_Ico.mpr ⟨Nat.one_le_two_pow, hltN⟩) hnm
      · rw [LinearMap.map_smul]
        exact Submodule.smul_mem _ _ (mem_hCupSpan_e2_two_pow m m)
    · let ci := F (2 ^ i, N - 2 ^ i)
      let cj := F (2 ^ j, N - 2 ^ j)
      let w0 : LinearMap.ker (cobarDiff 2) :=
        ci • ⟨e2 (2 ^ i - 1) (2 ^ j - 1), cobarDiff_e2_two_pow i j⟩ +
        cj • ⟨e2 (2 ^ j - 1) (2 ^ i - 1), cobarDiff_e2_two_pow j i⟩
      refine ⟨0, w0, ?_, ?_⟩
      · rw [map_zero, zero_add]
        have hlti : 2 ^ i < N := by rw [hNij]; exact Nat.lt_add_of_pos_right (by positivity)
        have hltj : 2 ^ j < N := by rw [hNij]; exact Nat.lt_add_of_pos_left (by positivity)
        have hsub_i : N - 2 ^ i = 2 ^ j := by omega
        have hsub_j : N - 2 ^ j = 2 ^ i := by omega
        have hsum_eq :
            (∑ a ∈ Finset.Ico 1 N, F (a, N - a) • e2 (a - 1) (N - a - 1)) =
            (∑ a ∈ Finset.Ico 1 N,
              (if a = 2 ^ i then ci else 0) • e2 (a - 1) (N - a - 1)) +
            (∑ a ∈ Finset.Ico 1 N,
              (if a = 2 ^ j then cj else 0) • e2 (a - 1) (N - a - 1)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mem_Ico] at ha
          rw [hfa a ha.1 ha.2, add_smul]
        rw [hsum_eq]
        congr 1
        · rw [Finset.sum_eq_single (2 ^ i)]
          · simp [hsub_i]
          · intro a _ hane; simp [hane]
          · intro hnm; exact absurd (Finset.mem_Ico.mpr ⟨Nat.one_le_two_pow, hlti⟩) hnm
        · rw [Finset.sum_eq_single (2 ^ j)]
          · simp [hsub_j]
          · intro a _ hane; simp [hane]
          · intro hnm; exact absurd (Finset.mem_Ico.mpr ⟨Nat.one_le_two_pow, hltj⟩) hnm
      · rw [map_add, LinearMap.map_smul, LinearMap.map_smul]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (mem_hCupSpan_e2_two_pow i j))
          (Submodule.smul_mem _ _ (mem_hCupSpan_e2_two_pow j i))
    · refine ⟨c • e1 (N - 1), 0, ?_, ?_⟩
      · rw [Submodule.coe_zero, add_zero, LinearMap.map_smul, cobarDiff_e1, Finset.smul_sum]
        refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
        · intro a ha
          rw [Finset.mem_Ico] at ha
          rw [Finset.mem_range]; dsimp only; omega
        · intro a₁ ha₁ a₂ ha₂ heq
          rw [Finset.mem_Ico] at ha₁ ha₂; dsimp only at heq; omega
        · intro k hk
          rw [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
        · intro a ha
          rw [Finset.mem_Ico] at ha
          rw [hfa a ha.1 ha.2, smul_smul]
          have h1 : N - 1 + 1 = N := by omega
          have h2 : a - 1 + 1 = a := by omega
          have h3 : N - 1 - 1 - (a - 1) = N - a - 1 := by omega
          rw [h1, h2, h3]
      · rw [map_zero]; exact Submodule.zero_mem _
  choose zN wN hzw hw_mem using hdeg_decomp
  let zTotal : CobarTerm 1 := ∑ N ∈ (Finset.Ico 2 M).attach, zN N.1 N.2
  let wTotal : LinearMap.ker (cobarDiff 2) := ∑ N ∈ (Finset.Ico 2 M).attach, wN N.1 N.2
  have hy_eq : y = cobarDiff 1 zTotal + wTotal.1 := by
    rw [hy_deg, ← Finset.sum_attach (Finset.Ico 2 M)]
    simp only [zTotal, wTotal, map_sum, AddSubmonoidClass.coe_finset_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro N _
    exact hzw N.1 N.2
  have hclass_eq : toCobarClass 2 (⟨y, hy2⟩ : LinearMap.ker (cobarDiff 2)) =
      toCobarClass 2 wTotal := by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    refine ⟨zTotal, Subtype.ext ?_⟩
    change cobarDiff 1 zTotal = y - wTotal.1
    rw [hy_eq, add_sub_cancel_right]
  rw [hclass_eq, map_sum]
  exact Submodule.sum_mem _ fun N _ => hw_mem N.1 N.2

end HopfInvariantOne.Impl.ExtCobar.Part2SpanningXi1
