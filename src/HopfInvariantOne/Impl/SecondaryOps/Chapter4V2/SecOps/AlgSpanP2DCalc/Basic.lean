import HopfInvariantOne.Specs.SecOpsAlgSpanDualCalc
import HopfInvariantOne.Impl.Chapter2Ext.Basic
import Mathlib.Algebra.CharP.Lemmas

/-!
# Divided-power calculus of the dual contractions on the Milnor dual `A*`

This file proves `HopfInvariantOne.Specs.SecOpsAlgSpan.DualCalc`
(J. F. Adams, *On the non-existence of elements of Hopf invariant one*,
Annals of Math. (2) **72** (1960), §4.2 pp. 87–89, Lemma 2.2.1, dual form).

The Milnor coproduct `φ* : A* → A* ⊗ A*` is an algebra homomorphism, and the contraction
`∂^k = dualContraction k` is `(id ⊗ [ξ₁^k]) ∘ φ*`.  Hence the Leibniz rule for `∂^k`
reduces to the coefficient convolution formula for `[ξ₁^k](q₁ q₂)`, the values on
generators reduce to `[ξ₁^k](ξ_i)`, and the homotopy and Frobenius identities reduce to
the explicit formula `φ*(ξ₁^{2^s}) = ξ₁^{2^s} ⊗ 1 + 1 ⊗ ξ₁^{2^s}` together with the
characteristic-2 Frobenius identities.
-/

set_option linter.dupNamespace false

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgSpanP2DCalc

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SecOpsAlgSpan
open HopfInvariantOne.Impl.Chapter2Ext.Basic

/-! ### Characteristic-2 helpers -/

private theorem zmod2_mul_self (c : ZMod 2) : c * c = c := by
  revert c; decide

private theorem zmod2_sq (c : ZMod 2) : c ^ 2 = c := by
  revert c; decide

private theorem zmod2_pow_two_pow (c : ZMod 2) : ∀ k : ℕ, c ^ (2 ^ k) = c
  | 0 => by simp
  | k + 1 => by
      rw [show 2 ^ (k + 1) = 2 ^ k * 2 from by rw [pow_succ], pow_mul,
        zmod2_pow_two_pow c k, zmod2_sq]

private theorem add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : ZMod 2) • x = 0 := by rw [h2z, zero_smul]
  rwa [two_smul] at h2

private theorem add_sq_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (x y : R) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : R) = 0 := by
    calc (2 : R) = algebraMap (ZMod 2) R 2 := by rw [map_ofNat]
      _ = algebraMap (ZMod 2) R 0 := by rw [h2z]
      _ = 0 := map_zero _
  calc (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
    _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, add_zero]

private theorem add_pow_two_pow_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (x y : R) : ∀ m : ℕ, (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, pow_mul, add_pow_two_pow_zmod2 x y m, add_sq_zmod2, ← pow_mul, ← pow_mul]

/-! ### The coefficient contraction map on the tensor square -/

/-- The linear map `D_k : A* ⊗ A* → A*` given by `p ⊗ q ↦ [ξ₁^k](q) · p`. -/
private noncomputable def tensContr (k : ℕ) :
    TensorProduct (ZMod 2) MilnorDual MilnorDual →ₗ[ZMod 2] MilnorDual :=
  (TensorProduct.rid (ZMod 2) MilnorDual).toLinearMap.comp
    (TensorProduct.map LinearMap.id (xiOneCoeff k))

private lemma dualContraction_eq_tensContr (k : ℕ) (p : MilnorDual) :
    dualContraction k p = tensContr k (milnorComul p) := rfl

private lemma tensContr_tmul (k : ℕ) (p q : MilnorDual) :
    tensContr k (p ⊗ₜ[ZMod 2] q) = xiOneCoeff k q • p := by
  simp [tensContr, TensorProduct.map_tmul]

private lemma xiOneCoeff_apply (k : ℕ) (p : MilnorDual) :
    xiOneCoeff k p = MvPolynomial.coeff (Finsupp.single (1 : ℕ+) k) p := rfl

/-- Coefficient of `ξ₁^k` in a product: the convolution formula. -/
private lemma xiOneCoeff_mul (k : ℕ) (q₁ q₂ : MilnorDual) :
    xiOneCoeff k (q₁ * q₂) =
      ∑ i ∈ Finset.range (k + 1), xiOneCoeff i q₁ * xiOneCoeff (k - i) q₂ := by
  classical
  rw [xiOneCoeff_apply, MvPolynomial.coeff_mul]
  rw [Finsupp.antidiagonal_single, Finset.Nat.antidiagonal_eq_map]
  rw [Finset.sum_map, Finset.sum_map]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp [xiOneCoeff_apply]

/-- The product rule for `tensContr` on the tensor algebra. -/
private lemma tensContr_mul (k : ℕ)
    (u v : TensorProduct (ZMod 2) MilnorDual MilnorDual) :
    tensContr k (u * v) =
      ∑ i ∈ Finset.range (k + 1), tensContr i u * tensContr (k - i) v := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u₁ u₂ h₁ h₂ =>
      rw [add_mul, map_add, h₁, h₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [map_add, add_mul]
  | tmul p q =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v₁ v₂ h₁ h₂ =>
          rw [mul_add, map_add, h₁, h₂, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [map_add, mul_add]
      | tmul r s =>
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          rw [tensContr_tmul, xiOneCoeff_mul, Finset.sum_smul]
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [tensContr_tmul, tensContr_tmul, smul_mul_smul_comm]

/-- Divided-power Leibniz rule for `dualContraction`. -/
private theorem dualContraction_mul_apply (k : ℕ) (p q : MilnorDual) :
    dualContraction k (p * q) =
      ∑ i ∈ Finset.range (k + 1), dualContraction i p * dualContraction (k - i) q := by
  rw [dualContraction_eq_tensContr, map_mul, tensContr_mul]
  rfl

/-! ### Values on the Milnor generators -/

private lemma xiOneCoeff_one (k : ℕ) : xiOneCoeff k (1 : MilnorDual) = if k = 0 then 1 else 0 := by
  rw [xiOneCoeff_apply, MvPolynomial.coeff_one]
  by_cases hk : k = 0
  · subst hk; simp
  · have hne : (0 : ℕ+ →₀ ℕ) ≠ Finsupp.single (1 : ℕ+) k := by
      intro h
      apply hk
      have h1 := Finsupp.ext_iff.mp h 1
      simpa using h1.symm
    simp [hk, hne]

private lemma xiOneCoeff_xi_pos {i : ℕ} (hi : 1 ≤ i) (k : ℕ) :
    xiOneCoeff k (xi i) = if i = 1 ∧ k = 1 then 1 else 0 := by
  rw [xiOneCoeff_apply, xi_pos (by omega)]
  set a : ℕ+ := ⟨i, by omega⟩ with ha_def
  rw [show (MvPolynomial.X a : MilnorDual) = (MvPolynomial.X a) ^ 1 by simp,
    MvPolynomial.coeff_X_pow]
  by_cases h1 : i = 1
  · subst h1
    have ha : a = (1 : ℕ+) := by
      apply Subtype.ext
      simp [a]
    rw [ha]
    by_cases hk : k = 1
    · subst hk; simp
    · have hne : (Finsupp.single (1 : ℕ+) 1 : ℕ+ →₀ ℕ) ≠ Finsupp.single (1 : ℕ+) k := by
        intro h
        rw [Finsupp.single_eq_single_iff] at h
        rcases h with ⟨_, h1k⟩ | ⟨h10, _⟩
        · exact hk h1k.symm
        · exact absurd h10 (by norm_num)
      simp [hk, hne]
  · have hne : (Finsupp.single a 1 : ℕ+ →₀ ℕ) ≠ Finsupp.single (1 : ℕ+) k := by
      intro h
      rw [Finsupp.single_eq_single_iff] at h
      rcases h with ⟨ha1, _⟩ | ⟨h10, _⟩
      · have hia : i = 1 := by
          have := congrArg PNat.val ha1
          simpa [a] using this
        exact h1 hia
      · exact absurd h10 (by norm_num)
    simp [h1, hne]

private lemma xiOneCoeff_xi (i k : ℕ) :
    xiOneCoeff k (xi i) =
      if i = 0 then (if k = 0 then 1 else 0)
      else if i = 1 then (if k = 1 then 1 else 0) else 0 := by
  by_cases hi0 : i = 0
  · subst hi0; simp [xiOneCoeff_one]
  · have hi1 : 1 ≤ i := by omega
    rw [xiOneCoeff_xi_pos hi1]
    by_cases h1 : i = 1 <;> simp [hi0, h1]

private theorem dualContraction_xi (j k : ℕ) (hj : 1 ≤ j) :
    dualContraction k (xi j) =
      if k = 0 then xi j else if k = 1 then (xi (j - 1)) ^ 2 else 0 := by
  have hjpos : 0 < j := by omega
  have hcomul : milnorComul (xi j) =
      ∑ i ∈ Finset.range (j + 1), ((xi (j - i)) ^ (2 ^ i)) ⊗ₜ[ZMod 2] (xi i) := by
    rw [xi_pos hjpos]
    simp only [milnorComul, MvPolynomial.aeval_X, PNat.mk_coe]
  rw [dualContraction_eq_tensContr, hcomul, map_sum]
  have hterm : ∀ i ∈ Finset.range (j + 1),
      tensContr k (((xi (j - i)) ^ (2 ^ i)) ⊗ₜ[ZMod 2] (xi i)) =
        xiOneCoeff k (xi i) • ((xi (j - i)) ^ (2 ^ i)) := by
    intro i _
    exact tensContr_tmul k _ _
  rw [Finset.sum_congr rfl hterm]
  by_cases hk0 : k = 0
  · subst hk0
    rw [Finset.sum_eq_single 0]
    · rw [xiOneCoeff_xi]
      simp
    · intro i _ hne
      rw [xiOneCoeff_xi]
      by_cases hi1 : i = 1
      · subst hi1; simp
      · simp [hne, hi1]
    · intro h0
      exfalso
      apply h0
      rw [Finset.mem_range]
      omega
  · by_cases hk1 : k = 1
    · subst hk1
      rw [Finset.sum_eq_single 1]
      · rw [xiOneCoeff_xi]
        simp
      · intro i _ hne
        rw [xiOneCoeff_xi]
        by_cases hi0 : i = 0
        · subst hi0; simp
        · simp [hi0, hne]
      · intro h1
        exfalso
        apply h1
        rw [Finset.mem_range]
        omega
    · rw [if_neg hk0, if_neg hk1]
      refine Finset.sum_eq_zero ?_
      intro i _
      rw [xiOneCoeff_xi]
      by_cases hi0 : i = 0
      · subst hi0; simp [hk0]
      · by_cases hi1 : i = 1
        · subst hi1; simp [hk1]
        · simp [hi0, hi1]

/-! ### The identity `∂⁰ = id` -/

private lemma xi_pnat (k : ℕ+) : xi (k : ℕ) = MvPolynomial.X k := by
  rw [xi_pos k.pos]
  congr 1

private lemma dualContraction_zero_mul (p q : MilnorDual) :
    dualContraction 0 (p * q) = dualContraction 0 p * dualContraction 0 q := by
  rw [dualContraction_mul_apply]
  simp

private lemma dualContraction_zero_one : dualContraction 0 (1 : MilnorDual) = 1 := by
  rw [dualContraction_eq_tensContr, map_one, Algebra.TensorProduct.one_def, tensContr_tmul,
    xiOneCoeff_one]
  simp

private lemma dualContraction_zero_xi_pow (i e : ℕ) (hi : 1 ≤ i) :
    dualContraction 0 ((xi i) ^ e) = (xi i) ^ e := by
  induction e with
  | zero => simpa using dualContraction_zero_one
  | succ e ih =>
      rw [pow_succ, dualContraction_zero_mul, ih, dualContraction_xi i 0 hi]
      simp

private lemma dualContraction_zero_prod {ι : Type*} (s : Finset ι) (g : ι → MilnorDual) :
    dualContraction 0 (∏ i ∈ s, g i) = ∏ i ∈ s, dualContraction 0 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dualContraction_zero_one]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, dualContraction_zero_mul, ih]

private lemma dualContraction_zero_monomial (m : ℕ+ →₀ ℕ) (c : ZMod 2) :
    dualContraction 0 (MvPolynomial.monomial m c) = MvPolynomial.monomial m c := by
  have hmono : MvPolynomial.monomial m c =
      c • (∏ x ∈ m.support, (MvPolynomial.X x : MilnorDual) ^ (m x)) := by
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.monomial_eq]
    rfl
  rw [hmono, map_smul]
  congr 1
  rw [dualContraction_zero_prod]
  refine Finset.prod_congr rfl ?_
  intro x _
  rw [show (MvPolynomial.X x : MilnorDual) = xi (x : ℕ) from (xi_pnat x).symm]
  exact dualContraction_zero_xi_pow (x : ℕ) (m x) x.pos

private theorem dualContraction_zero_apply (p : MilnorDual) : dualContraction 0 p = p := by
  induction p using MvPolynomial.induction_on' with
  | h1 m c => exact dualContraction_zero_monomial m c
  | h2 p q hp hq => rw [map_add, hp, hq]

/-! ### Grading: `∂^k` lowers the internal degree by `k` -/

private lemma coeff_single_one_eq_zero_of_ne
    {j k : ℕ} {q : MilnorDual} (hq : q ∈ milnorDegreePiece j) (hjk : j ≠ k) :
    MvPolynomial.coeff (Finsupp.single (1 : ℕ+) k) q = 0 := by
  by_contra h
  have hw : (Finsupp.single (1 : ℕ+) k).weight milnorVarDeg = j := hq h
  have hk : (Finsupp.single (1 : ℕ+) k).weight milnorVarDeg = k := by
    rw [Finsupp.weight_single]
    simp [milnorVarDeg]
  omega

private lemma tensContr_mem_milnorDegreePiece {n k : ℕ} (hk : k ≤ n)
    {u : TensorProduct (ZMod 2) MilnorDual MilnorDual}
    (hu : u ∈ milnorTensorPiece n) :
    tensContr k u ∈ milnorDegreePiece (n - k) := by
  refine Submodule.span_induction (p := fun u _ => tensContr k u ∈ milnorDegreePiece (n - k))
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i, j, hij, p, hp, q, hq, rfl⟩
    by_cases hjk : j = k
    · rw [hjk] at hij
      rw [tensContr_tmul]
      have hi : i = n - k := by omega
      rw [hi] at hp
      exact Submodule.smul_mem _ _ hp
    · rw [tensContr_tmul, xiOneCoeff_apply]
      rw [coeff_single_one_eq_zero_of_ne hq hjk]
      simp
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

private theorem dualContraction_graded (k n : ℕ) (p : MilnorDual) (hkn : k ≤ n)
    (hp : p ∈ milnorDegreePiece n) :
    dualContraction k p ∈ milnorDegreePiece (n - k) := by
  have hcomul := milnorComul_mem_milnorTensorPiece hp
  rw [dualContraction_eq_tensContr]
  exact tensContr_mem_milnorDegreePiece hkn hcomul

/-! ### The `ξ₁^{2^s}`-homotopy identities -/

private lemma xi_one_pow_eq_monomial (n : ℕ) :
    (xi 1 : MilnorDual) ^ n = MvPolynomial.monomial (Finsupp.single (1 : ℕ+) n) 1 := by
  rw [xi_pos Nat.one_pos, MvPolynomial.X_pow_eq_monomial]
  congr 1

private lemma milnorComul_xi_one_pow_two (s : ℕ) :
    milnorComul ((xi 1 : MilnorDual) ^ (2 ^ s)) =
      ((xi 1 : MilnorDual) ^ (2 ^ s)) ⊗ₜ[ZMod 2] 1 +
        1 ⊗ₜ[ZMod 2] ((xi 1 : MilnorDual) ^ (2 ^ s)) := by
  rw [map_pow, milnorComul_xi_one, add_pow_two_pow_zmod2]
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow]
  simp

private lemma xiOneCoeff_xiOne_pow (s k : ℕ) :
    xiOneCoeff k ((xi 1 : MilnorDual) ^ (2 ^ s)) = if k = 2 ^ s then 1 else 0 := by
  rw [xi_one_pow_eq_monomial, xiOneCoeff_apply, MvPolynomial.coeff_monomial]
  by_cases h : k = 2 ^ s
  · subst h; simp
  · have hne : (Finsupp.single (1 : ℕ+) k : ℕ+ →₀ ℕ) ≠
        Finsupp.single (1 : ℕ+) (2 ^ s) := by
      intro heq
      rw [Finsupp.single_eq_single_iff] at heq
      rcases heq with ⟨_, hk⟩ | ⟨_, h2s0⟩
      · exact h hk
      · exact absurd h2s0 (by positivity)
    simp [h, hne, Ne.symm hne]

private lemma tensContr_xiOne_pow_comul (s i : ℕ) :
    tensContr i (milnorComul ((xi 1 : MilnorDual) ^ (2 ^ s))) =
      if i = 0 then (xi 1) ^ (2 ^ s) else if i = 2 ^ s then 1 else 0 := by
  rw [milnorComul_xi_one_pow_two, map_add, tensContr_tmul, tensContr_tmul,
    xiOneCoeff_one, xiOneCoeff_xiOne_pow]
  by_cases h0 : i = 0
  · subst h0
    have h2s : (2 : ℕ) ^ s ≠ 0 := by positivity
    simp [h2s, Ne.symm h2s]
  · by_cases hs : i = 2 ^ s
    · subst hs
      have h2s : (2 : ℕ) ^ s ≠ 0 := by positivity
      simp [h0, h2s, Ne.symm h2s]
    · simp [h0, hs]

private theorem dualContraction_xiOne_pow_mul_gen (s k : ℕ) (f : MilnorDual) :
    dualContraction k ((xi 1) ^ (2 ^ s) * f) =
      (xi 1) ^ (2 ^ s) * dualContraction k f +
        (if 2 ^ s ≤ k then dualContraction (k - 2 ^ s) f else 0) := by
  rw [dualContraction_eq_tensContr, map_mul, tensContr_mul]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      tensContr i (milnorComul ((xi 1) ^ (2 ^ s))) *
        tensContr (k - i) (milnorComul f) =
      (if i = 0 then (xi 1) ^ (2 ^ s) * dualContraction k f
       else if i = 2 ^ s then dualContraction (k - 2 ^ s) f else 0) := by
    intro i _
    rw [tensContr_xiOne_pow_comul]
    change (if i = 0 then (xi 1) ^ (2 ^ s) else if i = 2 ^ s then (1 : MilnorDual) else 0) *
      dualContraction (k - i) f = _
    by_cases h0 : i = 0
    · subst h0
      have h2s : (2 : ℕ) ^ s ≠ 0 := by positivity
      simp [h2s]
    · by_cases hs : i = 2 ^ s
      · subst hs
        have h2s : (2 : ℕ) ^ s ≠ 0 := by positivity
        simp [h0, h2s]
      · simp [h0, hs]
  rw [Finset.sum_congr rfl hterm]
  by_cases hle : 2 ^ s ≤ k
  · rw [if_pos hle]
    have hne : (0 : ℕ) ≠ 2 ^ s := by positivity
    have hsub : ({0, 2 ^ s} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]
      rcases hx with rfl | rfl
      · omega
      · omega
    have hsum : ∑ x ∈ Finset.range (k + 1),
        (if x = 0 then (xi 1) ^ (2 ^ s) * dualContraction k f
         else if x = 2 ^ s then dualContraction (k - 2 ^ s) f else 0) =
        ∑ x ∈ ({0, 2 ^ s} : Finset ℕ),
        (if x = 0 then (xi 1) ^ (2 ^ s) * dualContraction k f
         else if x = 2 ^ s then dualContraction (k - 2 ^ s) f else 0) := by
      symm
      refine Finset.sum_subset hsub ?_
      intro x _ hxnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
      obtain ⟨hx0, hxS⟩ := hxnot
      simp [hx0, hxS]
    rw [hsum, Finset.sum_pair hne]
    simp [hne, Ne.symm hne]
  · rw [if_neg hle]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i hi hne
      have hneS : i ≠ 2 ^ s := by
        intro h
        subst h
        exact hle (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      simp [hne, hneS]
    · intro h0
      exfalso
      apply h0
      rw [Finset.mem_range]
      omega

private theorem dualContraction_xiOne_pow_mul (r : ℕ) (f : MilnorDual) :
    dualContraction (2 ^ r) ((xi 1) ^ (2 ^ r) * f) =
      f + (xi 1) ^ (2 ^ r) * dualContraction (2 ^ r) f := by
  rw [dualContraction_xiOne_pow_mul_gen r (2 ^ r) f]
  rw [if_pos le_rfl, Nat.sub_self, dualContraction_zero_apply]
  exact add_comm _ _

private theorem dualContraction_xiOne_pow_mul_of_lt (r s : ℕ) (f : MilnorDual) (hrs : r < s) :
    dualContraction (2 ^ r) ((xi 1) ^ (2 ^ s) * f) =
      (xi 1) ^ (2 ^ s) * dualContraction (2 ^ r) f := by
  rw [dualContraction_xiOne_pow_mul_gen s (2 ^ r) f]
  have hlt : 2 ^ r < 2 ^ s := Nat.pow_lt_pow_right (by norm_num) hrs
  rw [if_neg (by omega)]
  simp

/-! ### Frobenius compatibility -/

private lemma two_smul_eq_iff (a b : ℕ+ →₀ ℕ) : (2 • a = 2 • b) ↔ a = b := by
  constructor
  · intro h
    ext k
    have hk := Finsupp.ext_iff.mp h k
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hk
    omega
  · rintro rfl; rfl

private lemma coeff_two_smul_sq (m : ℕ+ →₀ ℕ) (q : MilnorDual) :
    MvPolynomial.coeff (2 • m) (q ^ 2) = MvPolynomial.coeff m q := by
  induction q using MvPolynomial.induction_on' with
  | h1 a c =>
      have hsq : (MvPolynomial.monomial a c : MilnorDual) ^ 2 =
          MvPolynomial.monomial (2 • a) c := by
        rw [_root_.sq, MvPolynomial.monomial_mul, zmod2_mul_self]
        have ha : a + a = 2 • a := (two_smul ℕ a).symm
        rw [ha]
      rw [hsq, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      by_cases ham : a = m
      · subst ham; simp
      · have h2 : 2 • a ≠ 2 • m := fun h => ham ((two_smul_eq_iff a m).mp h)
        simp [ham, h2]
  | h2 q₁ q₂ ih₁ ih₂ =>
      rw [add_sq_zmod2, MvPolynomial.coeff_add, MvPolynomial.coeff_add, ih₁, ih₂]

private lemma coeff_sq_eq_zero_of_not_two_smul (m : ℕ+ →₀ ℕ) (q : MilnorDual)
    (hm : ¬ ∃ m₀, m = 2 • m₀) :
    MvPolynomial.coeff m (q ^ 2) = 0 := by
  induction q using MvPolynomial.induction_on' with
  | h1 a c =>
      have hsq : (MvPolynomial.monomial a c : MilnorDual) ^ 2 =
          MvPolynomial.monomial (2 • a) c := by
        rw [_root_.sq, MvPolynomial.monomial_mul, zmod2_mul_self]
        have ha : a + a = 2 • a := (two_smul ℕ a).symm
        rw [ha]
      rw [hsq, MvPolynomial.coeff_monomial]
      by_cases h : 2 • a = m
      · exact absurd ⟨a, h.symm⟩ hm
      · simp [h]
  | h2 q₁ q₂ ih₁ ih₂ =>
      rw [add_sq_zmod2, MvPolynomial.coeff_add, ih₁, ih₂, add_zero]

private lemma coeff_pow_two_pow_eq (k : ℕ) (m : ℕ+ →₀ ℕ) (q : MilnorDual) :
    MvPolynomial.coeff ((2 ^ k) • m) (q ^ (2 ^ k)) = MvPolynomial.coeff m q := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hpow : q ^ (2 ^ (k + 1)) = (q ^ (2 ^ k)) ^ 2 := by
        rw [show (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 from by rw [pow_succ], pow_mul]
      rw [hpow]
      have hsmul : (2 ^ (k + 1)) • m = 2 • ((2 ^ k) • m) := by
        rw [smul_smul]
        congr 1
        rw [pow_succ, mul_comm]
      rw [hsmul, coeff_two_smul_sq, ih]

private lemma coeff_pow_two_pow_eq_zero (k : ℕ) :
    ∀ (m : ℕ+ →₀ ℕ) (q : MilnorDual),
      (¬ ∃ m₀, m = (2 ^ k) • m₀) →
      MvPolynomial.coeff m (q ^ (2 ^ k)) = 0 := by
  induction k with
  | zero =>
      intro m q hm
      exfalso
      apply hm
      exact ⟨m, by simp⟩
  | succ k ih =>
      intro m q hm
      have hpow : q ^ (2 ^ (k + 1)) = (q ^ (2 ^ k)) ^ 2 := by
        rw [show (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 from by rw [pow_succ], pow_mul]
      rw [hpow]
      by_cases himg : ∃ m₁, m = 2 • m₁
      · obtain ⟨m₁, rfl⟩ := himg
        rw [coeff_two_smul_sq]
        refine ih m₁ q ?_
        intro h
        obtain ⟨m₀, hm₀⟩ := h
        apply hm
        refine ⟨m₀, ?_⟩
        rw [hm₀, smul_smul]
        congr 1
        rw [pow_succ, mul_comm]
      · exact coeff_sq_eq_zero_of_not_two_smul m (q ^ (2 ^ k)) himg

private lemma xiOneCoeff_frob_of_le {k r : ℕ} (hkr : k ≤ r) (q : MilnorDual) :
    xiOneCoeff (2 ^ r) (q ^ (2 ^ k)) = xiOneCoeff (2 ^ (r - k)) q := by
  rw [xiOneCoeff_apply, xiOneCoeff_apply]
  have hsingle : (Finsupp.single (1 : ℕ+) (2 ^ r) : ℕ+ →₀ ℕ) =
      (2 ^ k) • Finsupp.single (1 : ℕ+) (2 ^ (r - k)) := by
    ext x
    by_cases hx : x = 1
    · subst hx
      simp [Finsupp.single_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        ← pow_add, Nat.add_sub_cancel' hkr]
    · simp [Finsupp.single_apply, Finsupp.coe_smul, Pi.smul_apply, hx, Ne.symm hx]
  rw [hsingle, coeff_pow_two_pow_eq]

private lemma xiOneCoeff_frob_of_lt {k r : ℕ} (hrk : r < k) (q : MilnorDual) :
    xiOneCoeff (2 ^ r) (q ^ (2 ^ k)) = 0 := by
  rw [xiOneCoeff_apply]
  refine coeff_pow_two_pow_eq_zero k _ q ?_
  intro h
  obtain ⟨m₀, hm₀⟩ := h
  have hval := congrArg (fun f : ℕ+ →₀ ℕ => f 1) hm₀
  simp only [Finsupp.single_eq_same, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hval
  have hlt : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hrk
  rcases Nat.eq_zero_or_pos (m₀ 1) with h0 | hp
  · rw [h0, mul_zero] at hval
    exact absurd hval (by positivity)
  · have hp1 : 1 ≤ m₀ 1 := hp
    have hle : 2 ^ k ≤ 2 ^ k * m₀ 1 := by
      simpa using Nat.mul_le_mul_left (2 ^ k) hp1
    omega

private lemma zmod2_smul_pow_two_pow (c : ZMod 2) (p : MilnorDual) (k : ℕ) :
    (c • p) ^ (2 ^ k) = c • (p ^ (2 ^ k)) := by
  rw [Algebra.smul_def, mul_pow, ← map_pow, zmod2_pow_two_pow, ← Algebra.smul_def]

private lemma tensContr_pow_two_pow_of_le {k r : ℕ} (hkr : k ≤ r)
    (u : TensorProduct (ZMod 2) MilnorDual MilnorDual) :
    tensContr (2 ^ r) (u ^ (2 ^ k)) = (tensContr (2 ^ (r - k)) u) ^ (2 ^ k) := by
  induction u using TensorProduct.induction_on with
  | zero =>
      rw [zero_pow (Nat.two_pow_pos k).ne', map_zero]
      simp
  | add x y hx hy =>
      rw [add_pow_two_pow_zmod2, map_add, hx, hy, map_add, add_pow_two_pow_zmod2]
  | tmul p q =>
      rw [Algebra.TensorProduct.tmul_pow, tensContr_tmul, tensContr_tmul,
        xiOneCoeff_frob_of_le hkr q, zmod2_smul_pow_two_pow]

private lemma tensContr_pow_two_pow_of_lt {k r : ℕ} (hrk : r < k)
    (u : TensorProduct (ZMod 2) MilnorDual MilnorDual) :
    tensContr (2 ^ r) (u ^ (2 ^ k)) = 0 := by
  induction u using TensorProduct.induction_on with
  | zero =>
      rw [zero_pow (Nat.two_pow_pos k).ne', map_zero]
  | add x y hx hy =>
      rw [add_pow_two_pow_zmod2, map_add, hx, hy, add_zero]
  | tmul p q =>
      rw [Algebra.TensorProduct.tmul_pow, tensContr_tmul, xiOneCoeff_frob_of_lt hrk q]
      simp

private theorem dualContraction_frob_of_lt (k r : ℕ) (f : MilnorDual) (hrk : r < k) :
    dualContraction (2 ^ r) (f ^ (2 ^ k)) = 0 := by
  rw [dualContraction_eq_tensContr, map_pow]
  exact tensContr_pow_two_pow_of_lt hrk (milnorComul f)

private theorem dualContraction_frob_of_le (k r : ℕ) (f : MilnorDual) (hkr : k ≤ r) :
    dualContraction (2 ^ r) (f ^ (2 ^ k)) =
      (dualContraction (2 ^ (r - k)) f) ^ (2 ^ k) := by
  rw [dualContraction_eq_tensContr, map_pow]
  exact tensContr_pow_two_pow_of_le hkr (milnorComul f)

/-! ### The calculus bundle -/

/-- **Card `M10L_SECOPS_ALG_SPAN_P2D_CALC`**: the divided-power calculus of the dual
contractions `∂^k = dualContraction k` on the Milnor dual `A* = ℤ₂[ξ₁, ξ₂, …]`
(Adams 1960, §4.2, Lemma 2.2.1, dual form). -/
theorem dualCalc : HopfInvariantOne.Specs.SecOpsAlgSpan.DualCalc where
  zero_apply := dualContraction_zero_apply
  mul_apply := dualContraction_mul_apply
  xi_apply := dualContraction_xi
  graded := dualContraction_graded
  xiOne_pow_mul := dualContraction_xiOne_pow_mul
  xiOne_pow_mul_of_lt := dualContraction_xiOne_pow_mul_of_lt
  frob_of_lt := dualContraction_frob_of_lt
  frob_of_le := dualContraction_frob_of_le

end HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgSpanP2DCalc
