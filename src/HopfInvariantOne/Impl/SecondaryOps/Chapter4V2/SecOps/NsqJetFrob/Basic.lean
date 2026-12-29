import HopfInvariantOne.Specs.SecOpsAlgSpanNsqJetAux
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Basic

/-!
# Divided-power / Frobenius calculus of the dual contractions on the Milnor dual `A*`

This file proves `HopfInvariantOne.Specs.SecOpsAlgSpan.NsqFrob` from the divided-power
calculus `HopfInvariantOne.Specs.SecOpsAlgSpan.DualCalc` and the monomial calculus
`HopfInvariantOne.Specs.SecOpsAlgSpan.MonoCalc`
(J. F. Adams, *On the non-existence of elements of Hopf invariant one*,
Annals of Math. (2) **72** (1960), §2.4 Theorem 2.4.1(ii), p. 43, and §4.2 pp. 87–89).

## Proof outline

1. `∂⁰ = id` is `DualCalc.zero_apply`, and the divided-power Leibniz rule
   `DualCalc.mul_apply` for `k = 1` says that `∂¹` is a derivation.  Since `A*` has
   characteristic `2`, `∂¹(f²) = ∂¹(f)·f + f·∂¹(f) = 0`.
2. `∂¹ ∘ ∂¹ = 0`: the operator `D = ∂¹ ∘ ∂¹` is again a derivation (the cross terms
   `∂¹f · ∂¹g` cancel in characteristic `2`) and it vanishes on `1` and on every Milnor
   generator, because `∂¹(ξ_j) = ξ_{j-1}²` while `∂¹` kills squares; hence `D` vanishes
   on the whole polynomial algebra `A* = ℤ₂[ξ₁, ξ₂, …]`.
3. Pairing the terms of `∂^k(f·f) = ∑_{i+j=k} ∂^i f · ∂^j f` under the involution
   `i ↦ k - i` gives `∂^{2k+1}(f²) = 0` (the involution has no fixed point) and
   `∂^{2k}(f²) = (∂^k f)²` (only the fixed point `i = k` survives).
4. `C(2^r, i)` is even for `0 < i < 2^r`, because `(X + 1)^(2^r) = X^(2^r) + 1` in
   `ℤ₂[X]`; hence `MonoCalc.xi_pow_apply` gives `∂^i(ξ_j^(2^r)) = 0` for `i ≠ 0, 2^r`
   and `∂^(2^r)(ξ_j^(2^r)) = ξ_{j-1}^(2^(r+1))`, so that the Leibniz rule collapses to
   the `ξ_j^(2^r)`-homotopy and to the commutation with `ξ₁^(2^J)`.
-/

set_option linter.dupNamespace false

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetFrob

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SecOpsAlgSpan

/-! ### Characteristic-2 helpers -/

private theorem add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : ZMod 2) • x = 0 := by rw [h2z, zero_smul]
  rwa [two_smul] at h2

private theorem zmod2_add_self_poly (x : Polynomial (ZMod 2)) : x + x = 0 := by
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h _

/-! ### Parity of the binomial coefficients `C(2^r, i)` -/

/-- In `ℤ₂[X]` one has `(X + 1)^(2^i) = X^(2^i) + 1`, i.e. the binomial coefficients
`C(2^i, k)` vanish for `0 < k < 2^i`. -/
private lemma X_add_one_pow_two_pow (i : ℕ) :
    (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ i) = Polynomial.X ^ (2 ^ i) + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [pow_succ, pow_mul, ih, pow_two]
      let q : Polynomial (ZMod 2) := Polynomial.X ^ (2 ^ i)
      have h1 : (q + 1) * (q + 1) = q * q + (q + q) + 1 := by ring
      change (q + 1) * (q + 1) = Polynomial.X ^ (2 ^ i * 2) + 1
      rw [h1, zmod2_add_self_poly q, add_zero]
      dsimp only [q]
      rw [← pow_add, mul_two]

/-- The binomial coefficients `C(2^r, i)` are even for `0 < i < 2^r`. -/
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

/-! ### The derivation `∂¹` -/

private theorem one_derivation (hc : DualCalc) (f g : MilnorDual) :
    dualContraction 1 (f * g) = dualContraction 1 f * g + f * dualContraction 1 g := by
  rw [hc.mul_apply 1 f g]
  simp only [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_zero,
    Finset.sum_empty, Nat.reduceSub, hc.zero_apply]
  ring

private theorem one_sq (hc : DualCalc) (f : MilnorDual) :
    dualContraction 1 (f ^ 2) = 0 := by
  rw [pow_two, one_derivation hc, mul_comm (dualContraction 1 f) f, add_self_zmod2]

private theorem one_one_eq_zero (hc : DualCalc) : dualContraction 1 (1 : MilnorDual) = 0 := by
  have h := one_derivation hc 1 1
  simp only [mul_one, one_mul] at h
  rw [add_self_zmod2] at h
  exact h

/-- The operator `∂¹ ∘ ∂¹` is again a derivation (the cross terms cancel since `A*` has
characteristic `2`). -/
private theorem one_one_mul (hc : DualCalc) (f g : MilnorDual) :
    dualContraction 1 (dualContraction 1 (f * g)) =
      dualContraction 1 (dualContraction 1 f) * g +
        f * dualContraction 1 (dualContraction 1 g) := by
  simp only [one_derivation hc, map_add]
  have hcancel : dualContraction 1 f * dualContraction 1 g +
      dualContraction 1 f * dualContraction 1 g = 0 := add_self_zmod2 _
  linear_combination hcancel

/-! ### The squares: odd and even contractions -/

/-- Pairing the terms of a sum under the involution `i ↦ n - i` kills the sum when `n` is
odd (so that the involution has no fixed point). -/
private lemma sum_range_involution_eq_zero {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → M)
    (hF : ∀ i, i ≤ n → F i + F (n - i) = 0) (hfix : ∀ i, 2 * i ≠ n) :
    ∑ i ∈ Finset.range (n + 1), F i = 0 := by
  refine Finset.sum_involution (fun a _ => n - a) ?_ ?_ ?_ ?_
  · intro a ha
    dsimp only
    exact hF a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
  · intro a ha _ hcontra
    have hcontra' : n - a = a := hcontra
    have hle : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    exact absurd (by omega : 2 * a = n) (hfix a)
  · intro a ha
    dsimp only
    have hle : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    exact Finset.mem_range.mpr (by omega)
  · intro a ha
    dsimp only
    have hle : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    omega

private theorem odd_sq (hc : DualCalc) (k : ℕ) (f : MilnorDual) :
    dualContraction (2 * k + 1) (f ^ 2) = 0 := by
  rw [pow_two, hc.mul_apply (2 * k + 1) f f]
  refine sum_range_involution_eq_zero (2 * k + 1)
    (fun i => dualContraction i f * dualContraction (2 * k + 1 - i) f) ?_ ?_
  · intro i hle
    dsimp only
    rw [show 2 * k + 1 - (2 * k + 1 - i) = i by omega,
      mul_comm (dualContraction i f) (dualContraction (2 * k + 1 - i) f)]
    exact add_self_zmod2 _
  · intro i
    omega

private theorem even_sq (hc : DualCalc) (k : ℕ) (f : MilnorDual) :
    dualContraction (2 * k) (f ^ 2) = (dualContraction k f) ^ 2 := by
  rw [pow_two, hc.mul_apply (2 * k) f f]
  have hmem : k ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_erase_add _ _ hmem]
  have hz : ∑ i ∈ (Finset.range (2 * k + 1)).erase k,
      dualContraction i f * dualContraction (2 * k - i) f = 0 := by
    refine Finset.sum_involution (fun a _ => 2 * k - a) ?_ ?_ ?_ ?_
    · intro a ha
      dsimp only
      have hle : a ≤ 2 * k :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase ha))
      rw [show 2 * k - (2 * k - a) = a by omega,
        mul_comm (dualContraction a f) (dualContraction (2 * k - a) f)]
      exact add_self_zmod2 _
    · intro a ha _ hcontra
      have hcontra' : 2 * k - a = a := hcontra
      have hle : a ≤ 2 * k :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase ha))
      have hne : a ≠ k := (Finset.mem_erase.mp ha).1
      omega
    · intro a ha
      dsimp only
      have hle : a ≤ 2 * k :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase ha))
      have hne : a ≠ k := (Finset.mem_erase.mp ha).1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (by omega)⟩
      omega
    · intro a ha
      dsimp only
      have hle : a ≤ 2 * k :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase ha))
      omega
  rw [hz, zero_add, show 2 * k - k = k by omega]
  exact (pow_two (dualContraction k f)).symm

/-! ### Values on the powers of a single Milnor generator -/

/-- `∂^i(ξ_j^(2^r)) = 0` for every `i ≠ 0, 2^r`. -/
private theorem xi_pow_apply_ne (h : MonoCalc) (j r i : ℕ) (hj : 1 ≤ j) (hi0 : i ≠ 0)
    (hiN : i ≠ 2 ^ r) : dualContraction i ((xi j) ^ (2 ^ r)) = 0 := by
  rw [h.xi_pow_apply j (2 ^ r) i hj]
  by_cases hle : i ≤ 2 ^ r
  · rw [choose_two_pow_cast_zmod2 (Nat.pos_of_ne_zero hi0) (Nat.lt_of_le_of_ne hle hiN)]
    simp
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hle)]
    simp

private theorem xi_pow_apply_self (h : MonoCalc) (j r : ℕ) (hj : 1 ≤ j) :
    dualContraction (2 ^ r) ((xi j) ^ (2 ^ r)) = (xi (j - 1)) ^ (2 * 2 ^ r) := by
  rw [h.xi_pow_apply j (2 ^ r) (2 ^ r) hj]
  simp

private theorem xi_one_apply (h : MonoCalc) (j : ℕ) (hj : 1 ≤ j) :
    dualContraction 1 (xi j) = (xi (j - 1)) ^ 2 := by
  have h2 := h.xi_pow_apply j 1 1 hj
  simp only [pow_one, Nat.choose_self, Nat.cast_one, one_smul, Nat.reduceSub, pow_zero,
    Nat.reduceMul, one_mul] at h2
  exact h2

/-! ### Collapsing a two-term sum -/

/-- If all the terms of a sum vanish but the first and the last one, the sum equals their
sum. -/
private lemma sum_range_two_ends {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → M)
    (hF : ∀ i, i ≠ 0 → i ≠ n → F i = 0) (hn : 0 < n) :
    ∑ i ∈ Finset.range (n + 1), F i = F 0 + F n := by
  have hsub : ({0, n} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (by omega)
  have hzero : ∀ x ∈ Finset.range (n + 1), x ∉ ({0, n} : Finset ℕ) → F x = 0 := by
    intro x _ hxnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
    exact hF x hxnot.1 hxnot.2
  rw [← Finset.sum_subset hsub hzero, Finset.sum_pair (by omega : (0 : ℕ) ≠ n)]

/-! ### The homotopy and commutation identities -/

private theorem xi_pow_homotopy (hc : DualCalc) (h : MonoCalc) (j r : ℕ) (hj : 1 ≤ j)
    (f : MilnorDual) :
    dualContraction (2 ^ r) ((xi j) ^ (2 ^ r) * f) =
      (xi j) ^ (2 ^ r) * dualContraction (2 ^ r) f +
        (xi (j - 1)) ^ (2 * 2 ^ r) * f := by
  have hzero : ∀ i : ℕ, i ≠ 0 → i ≠ 2 ^ r →
      dualContraction i ((xi j) ^ (2 ^ r)) * dualContraction (2 ^ r - i) f = 0 := by
    intro i hi0 hiN
    rw [xi_pow_apply_ne h j r i hj hi0 hiN, zero_mul]
  rw [hc.mul_apply (2 ^ r) ((xi j) ^ (2 ^ r)) f]
  rw [sum_range_two_ends (2 ^ r)
    (fun i => dualContraction i ((xi j) ^ (2 ^ r)) * dualContraction (2 ^ r - i) f)
    hzero (Nat.two_pow_pos r)]
  simp only [Nat.sub_zero, Nat.sub_self, hc.zero_apply, xi_pow_apply_self h j r hj]

private theorem xi_one_pow_mul_of_lt (hc : DualCalc) (h : MonoCalc) (J k : ℕ)
    (f : MilnorDual) (hk : k < 2 ^ J) :
    dualContraction k ((xi 1) ^ (2 ^ J) * f) = (xi 1) ^ (2 ^ J) * dualContraction k f := by
  rw [hc.mul_apply k ((xi 1) ^ (2 ^ J)) f]
  rw [Finset.sum_eq_single 0 ?_ ?_]
  · simp only [hc.zero_apply, Nat.sub_zero]
  · intro b hb hbne
    dsimp only
    have hle : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [xi_pow_apply_ne h 1 J b (Nat.le.refl) hbne (Nat.ne_of_lt (Nat.lt_of_le_of_lt hle hk))]
    simp
  · intro hcontra
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hcontra

/-! ### The operator `∂¹ ∘ ∂¹` -/

private theorem one_one_of_monoCalc (hc : DualCalc) (h : MonoCalc) (f : MilnorDual) :
    dualContraction 1 (dualContraction 1 f) = 0 := by
  have hDxi : ∀ j : ℕ, 1 ≤ j → dualContraction 1 (dualContraction 1 (xi j)) = 0 := by
    intro j hj
    rw [xi_one_apply h j hj, one_sq hc]
  have hDC : ∀ a : ZMod 2, dualContraction 1 (dualContraction 1 (MvPolynomial.C a)) = 0 := by
    intro a
    rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl
    · simp only [map_zero]
    · simp only [map_one, one_one_eq_zero hc, map_zero]
  have hDX : ∀ n : ℕ+, dualContraction 1 (dualContraction 1 (MvPolynomial.X n)) = 0 := by
    intro n
    have hXn : (xi ((n : ℕ)) : MilnorDual) = MvPolynomial.X n := xi_pos n.pos
    rw [← hXn]
    exact hDxi (n : ℕ) n.pos
  induction f using MvPolynomial.induction_on with
  | h_C a => exact hDC a
  | h_add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | h_X p n hp =>
      rw [one_one_mul hc, hDX n, hp]
      simp

/-! ### The calculus bundle -/

/-- **Card `M10L_SECOPS_ALG_SPAN_P2D_NSQ_JET_FROB`**: the divided-power / Frobenius
calculus of the dual contractions `∂^k = dualContraction k` on the Milnor dual
`A* = ℤ₂[ξ₁, ξ₂, …]`, derived from the divided-power calculus `DualCalc` and the monomial
calculus `MonoCalc` (Adams 1960, §2.4 Theorem 2.4.1(ii), p. 43, and §4.2 pp. 87–89). -/
theorem frob (hc : DualCalc) (h : MonoCalc) : NsqFrob where
  zero_apply := hc.zero_apply
  one_derivation := one_derivation hc
  one_sq := one_sq hc
  one_one := one_one_of_monoCalc hc h
  odd_sq := odd_sq hc
  even_sq := even_sq hc
  xi_pow_low := fun j r i hj hi hir =>
    xi_pow_apply_ne h j r i hj (Nat.ne_of_gt hi) (Nat.ne_of_lt hir)
  xi_pow_homotopy := fun j r f hj => xi_pow_homotopy hc h j r hj f
  xi_one_pow_mul_of_lt' := fun J k f hk => xi_one_pow_mul_of_lt hc h J k f hk

end HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetFrob
