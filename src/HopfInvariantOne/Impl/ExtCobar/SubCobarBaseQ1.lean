import HopfInvariantOne.Specs.SubCobarAdams
import Mathlib.Algebra.Polynomial.Expand

/-!
# Base Case `n = 1` of Adams §2.5 Induction: `H^{1..3}(Q₁)`

Proves `AdamsQnInvariant 1` (Adams 1960, Lemmas 2.5.3 and 2.5.6 for `Q₁`, dual to
`A₁* = ℤ₂[ξ₁]`):
1. `h1_span`: `H¹(Q₁)` is spanned by `{h_i = [ξ₁^{2^i}]}`.
2. `h2_span`: `H²(Q₁)` is spanned by `{g_{1,i}} ∪ {h_j h_i | i ≤ j, j ≠ i+1}`.
3. `h2_indep`: those `H²(Q₁)` cocycles are linearly independent modulo `δ¹(F¹(A₁*))`.
4. `h3_indep`: the family `adamsH3Cocycle 1` (`{f_{1,i}}`, `{g_{1,j} h_i | j ≠ i+1}`,
   and surviving triple products `{h_k h_j h_i}`) is linearly independent modulo `δ²(F²(A₁*))`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.SubCobarBaseQ1

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.TripleIndex
open HopfInvariantOne.Specs.SubCobarAdams

/-! ### Section 1: Characteristic-2 helpers & Lucas mod-2 congruence -/

private lemma zmod2_eq_one_of_ne_zero {r : ZMod 2} (hr : r ≠ 0) : r = 1 := by
  revert r hr; decide

private lemma add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : ZMod 2) • x = 0 := by rw [h2z, zero_smul]
  rwa [two_smul] at h2

private lemma add_sq_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (x y : R) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2 : (2 : R) = 0 := by
    calc (2 : R) = algebraMap (ZMod 2) R 2 := by rw [map_ofNat]
      _ = algebraMap (ZMod 2) R 0 := by rw [(by decide : (2 : ZMod 2) = 0)]
      _ = 0 := map_zero _
  calc (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
    _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, add_zero]

private lemma add_pow_two_pow_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (x y : R) : ∀ m : ℕ, (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, pow_mul, add_pow_two_pow_zmod2 x y m, add_sq_zmod2, ← pow_mul, ← pow_mul]

private lemma coeff_one_add_X_pow (n k : ℕ) :
    ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ n).coeff k = (Nat.choose n k : ZMod 2) := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow_mul',
    Polynomial.coeff_natCast_ite]
  rw [Finset.sum_eq_single k]
  · by_cases hk : k ≤ n
    · simp [Finset.mem_range, Nat.lt_succ_iff, hk]
    · have hlt : ¬ k < n + 1 := by omega
      simp [Finset.mem_range, hlt, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
  · intro b _ hbk
    by_cases hle : b ≤ k
    · have hne : k - b ≠ 0 := by omega
      simp [hle, hne]
    · simp [hle]
  · intro hk
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]

private lemma one_add_X_pow_two_mul (m : ℕ) :
    ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 * m)) =
      Polynomial.expand (ZMod 2) 2 ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ m) := by
  rw [pow_mul, add_sq_zmod2, one_pow, map_pow, map_add, map_one, Polynomial.expand_X]

private lemma choose_two_mul_two_mul_zmod2 (m k : ℕ) :
    (Nat.choose (2 * m) (2 * k) : ZMod 2) = (Nat.choose m k : ZMod 2) := by
  rw [← coeff_one_add_X_pow, one_add_X_pow_two_mul,
    Polynomial.coeff_expand_mul' (by omega : 0 < 2), coeff_one_add_X_pow]

private lemma choose_two_mul_two_mul_succ_zmod2 (m k : ℕ) :
    (Nat.choose (2 * m) (2 * k + 1) : ZMod 2) = 0 := by
  rw [← coeff_one_add_X_pow, one_add_X_pow_two_mul,
    Polynomial.coeff_expand (by omega : 0 < 2)]
  have hndvd : ¬ (2 ∣ 2 * k + 1) := by omega
  simp [hndvd]

private lemma choose_two_mul_succ_two_mul_zmod2 (m k : ℕ) :
    (Nat.choose (2 * m + 1) (2 * k) : ZMod 2) = (Nat.choose m k : ZMod 2) := by
  cases k with
  | zero => simp
  | succ k =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, Nat.choose_succ_succ, Nat.cast_add, choose_two_mul_two_mul_succ_zmod2, zero_add,
      show (2 * k + 1).succ = 2 * (k + 1) by omega, choose_two_mul_two_mul_zmod2]

private lemma choose_two_mul_succ_two_mul_succ_zmod2 (m k : ℕ) :
    (Nat.choose (2 * m + 1) (2 * k + 1) : ZMod 2) = (Nat.choose m k : ZMod 2) := by
  rw [Nat.choose_succ_succ, Nat.cast_add, choose_two_mul_two_mul_zmod2,
    choose_two_mul_two_mul_succ_zmod2, add_zero]

private lemma testBit_zero_iff (n : ℕ) : n.testBit 0 = true ↔ n % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.testBit_zero, h]

private lemma testBit_zero_false_iff (n : ℕ) : n.testBit 0 = false ↔ n % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.testBit_zero, h]

private lemma testBit_iff_div_mod (n : ℕ) : ∀ d : ℕ, n.testBit d = true ↔ (n / 2 ^ d) % 2 = 1
  | 0 => by simp [testBit_zero_iff]
  | d + 1 => by
      rw [Nat.testBit_succ, testBit_iff_div_mod (n / 2) d, Nat.div_div_eq_div_mul,
        ← pow_succ']

private lemma land_eq_zero_iff_div_mod (a b : ℕ) :
    a &&& b = 0 ↔ (a % 2 = 0 ∨ b % 2 = 0) ∧ (a / 2) &&& (b / 2) = 0 := by
  constructor
  · intro h
    constructor
    · have h0 := congrArg (fun n => n.testBit 0) h
      dsimp only at h0
      rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff,
        testBit_zero_false_iff, testBit_zero_false_iff] at h0
      exact h0
    · apply Nat.eq_of_testBit_eq
      intro i
      have hi := congrArg (fun n => n.testBit (i + 1)) h
      simp only [Nat.testBit_and, Nat.zero_testBit] at hi ⊢
      rw [Nat.testBit_div_two, Nat.testBit_div_two]
      exact hi
  · rintro ⟨h0, hdiv⟩
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff,
        testBit_zero_false_iff, testBit_zero_false_iff]
      exact h0
    | succ i =>
      have hi := congrArg (fun n => n.testBit i) hdiv
      simp only [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_div_two] at hi ⊢
      exact hi

private theorem choose_add_zmod2 : ∀ (n : ℕ) (a b : ℕ), a + b = n →
    (Nat.choose (a + b) a : ZMod 2) = if a &&& b = 0 then 1 else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hab
    by_cases ha : a = 0
    · subst ha; simp
    by_cases hb : b = 0
    · subst hb; simp
    set p := a / 2
    set q := b / 2
    have hlt : p + q < n := by omega
    have hih := ih (p + q) hlt p q rfl
    have hland := land_eq_zero_iff_div_mod a b
    rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · have hc : (Nat.choose (a + b) a : ZMod 2) = (Nat.choose (p + q) p : ZMod 2) := by
        rw [show a + b = 2 * (p + q) by omega, show a = 2 * p by omega]
        exact choose_two_mul_two_mul_zmod2 _ _
      rw [hc, hih]; simp [hland, ha0, p, q]
    · have hc : (Nat.choose (a + b) a : ZMod 2) = (Nat.choose (p + q) p : ZMod 2) := by
        rw [show a + b = 2 * (p + q) + 1 by omega, show a = 2 * p by omega]
        exact choose_two_mul_succ_two_mul_zmod2 _ _
      rw [hc, hih]; simp [hland, ha0, p, q]
    · have hc : (Nat.choose (a + b) a : ZMod 2) = (Nat.choose (p + q) p : ZMod 2) := by
        rw [show a + b = 2 * (p + q) + 1 by omega, show a = 2 * p + 1 by omega]
        exact choose_two_mul_succ_two_mul_succ_zmod2 _ _
      rw [hc, hih]; simp [hland, hb0, p, q]
    · have hc : (Nat.choose (a + b) a : ZMod 2) = 0 := by
        rw [show a + b = 2 * (p + q + 1) by omega, show a = 2 * p + 1 by omega]
        exact choose_two_mul_two_mul_succ_zmod2 _ _
      have hne : a &&& b ≠ 0 := by
        intro hz
        have := (hland.mp hz).1
        omega
      rw [hc, if_neg hne]

private lemma choose_zmod2_eq (a b : ℕ) :
    (Nat.choose (a + b) a : ZMod 2) = if a &&& b = 0 then 1 else 0 :=
  choose_add_zmod2 (a + b) a b rfl

private lemma choose_two_mul_self_zmod2 {k : ℕ} (hk : 1 ≤ k) :
    (Nat.choose (2 * k) k : ZMod 2) = 0 := by
  have h := choose_zmod2_eq k k
  rw [show k + k = 2 * k by omega, Nat.and_self] at h
  rw [h, if_neg (by omega)]

private lemma testBit_add_of_and_eq_zero :
    ∀ (i a b : ℕ), a &&& b = 0 → (a + b).testBit i = (a.testBit i || b.testBit i)
  | 0, a, b, h => by
      have h0 := (land_eq_zero_iff_div_mod a b).mp h
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb
      · simp [Nat.testBit_zero, ha, hb, show (a + b) % 2 = 0 by omega]
      · simp [Nat.testBit_zero, ha, hb, show (a + b) % 2 = 1 by omega]
      · simp [Nat.testBit_zero, ha, hb, show (a + b) % 2 = 1 by omega]
      · omega
  | i + 1, a, b, h => by
      have h0 := (land_eq_zero_iff_div_mod a b).mp h
      have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv]
      exact testBit_add_of_and_eq_zero i (a / 2) (b / 2) h0.2

private lemma add_eq_or_of_and_eq_zero {a b : ℕ} (h : a &&& b = 0) : a + b = a ||| b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  exact testBit_add_of_and_eq_zero i a b h

/-! ### Section 2: Structure of `milnorSubalg 1` and coordinates on `F^{1,2,3}(A₁*)` -/

/-- Algebra homomorphism `ℤ₂[X] → A*` sending `X ↦ ξ₁`. -/
noncomputable def evalX1 : Polynomial (ZMod 2) →ₐ[ZMod 2] MilnorDual :=
  Polynomial.aeval (xi 1)

/-- Algebra homomorphism `A* → ℤ₂[X]` sending `ξ₁ ↦ X` and `ξ_k ↦ 0` for `k ≥ 2`. -/
noncomputable def proj1 : MilnorDual →ₐ[ZMod 2] Polynomial (ZMod 2) :=
  MvPolynomial.aeval (fun k : ℕ+ => if k = 1 then Polynomial.X else 0)

private lemma proj1_xi_one : proj1 (xi 1) = Polynomial.X := by
  rw [xi_pos (by omega : 0 < 1)]
  simp [proj1]

private lemma proj1_evalX1 (f : Polynomial (ZMod 2)) : proj1 (evalX1 f) = f := by
  have h : proj1.comp evalX1 = AlgHom.id (ZMod 2) (Polynomial (ZMod 2)) := by
    apply Polynomial.algHom_ext
    simp [evalX1, proj1_xi_one]
  exact AlgHom.congr_fun h f

private lemma evalX1_proj1_of_mem {p : MilnorDual} (hp : p ∈ milnorSubalg 1) :
    evalX1 (proj1 p) = p := by
  have hsub : milnorSubalg 1 ≤ evalX1.range := by
    rw [milnorSubalg, Algebra.adjoin_le_iff]
    rintro q ⟨i, hi1, hi2, rfl⟩
    have hi : i = 1 := by omega
    subst hi
    exact ⟨Polynomial.X, by simp [evalX1]⟩
  rcases hsub hp with ⟨f, hf⟩
  have hf' : evalX1 f = p := hf
  rw [← hf', proj1_evalX1]

private lemma milnorCounit_evalX1 (f : Polynomial (ZMod 2)) :
    milnorCounit (evalX1 f) = f.coeff 0 := by
  induction f using Polynomial.induction_on' with
  | h_add p q ihp ihq => simp [map_add, ihp, ihq]
  | h_monomial n a =>
    simp only [evalX1, Polynomial.aeval_monomial, map_mul, AlgHom.commutes, map_pow,
      Polynomial.coeff_monomial, Algebra.id.map_eq_id, RingHom.id_apply]
    cases n with
    | zero => simp
    | succ n =>
      rw [xi_pos (by omega : 0 < 1), milnorCounit_xi_pos, zero_pow (Nat.succ_ne_zero n), mul_zero]
      simp

private lemma coeff_zero_proj1_of_mem {a : milnorAugIdeal} (ha : a.1 ∈ milnorSubalg 1) :
    (proj1 a.1).coeff 0 = 0 := by
  rw [← milnorCounit_evalX1, evalX1_proj1_of_mem ha]
  exact a.2

/-- The element `ξ₁^m ∈ Ā*` (projected via `augProj`, so `xi1Aug 0 = 0` and `(xi1Aug m).1 = ξ₁^m`
for `m ≥ 1`). -/
noncomputable def xi1Aug (m : ℕ) : milnorAugIdeal :=
  augProj (xi 1 ^ m)

private lemma xi1Aug_zero : xi1Aug 0 = 0 := by
  simp [xi1Aug]

private lemma xi1Aug_coe {m : ℕ} (hm : 1 ≤ m) : (xi1Aug m).1 = xi 1 ^ m := by
  have hmem : milnorCounit (xi 1 ^ m) = 0 := by
    rw [map_pow, xi_pos (by omega : 0 < 1), milnorCounit_xi_pos, zero_pow (by omega)]
  exact congrArg Subtype.val (augProj_subtype ⟨xi 1 ^ m, hmem⟩)

private lemma xi1Aug_mem_subalg (m : ℕ) : (xi1Aug m).1 ∈ milnorSubalg 1 := by
  cases m with
  | zero => rw [xi1Aug_zero]; exact zero_mem _
  | succ m =>
    rw [xi1Aug_coe (Nat.succ_pos m)]
    have hxi1 : xi 1 ∈ milnorSubalg 1 :=
      Algebra.subset_adjoin ⟨1, le_refl 1, le_refl 1, rfl⟩
    exact pow_mem hxi1 (m + 1)

private lemma xi1Aug_two_pow (i : ℕ) : xi1Aug (2 ^ i) = xiOnePowTwo i := by
  apply Subtype.ext
  rw [xi1Aug_coe (Nat.one_le_two_pow)]
  rfl

/-- `m`-th `ξ₁`-coefficient functional on `Ā*`. -/
noncomputable def coeff1 (m : ℕ) : milnorAugIdeal →ₗ[ZMod 2] ZMod 2 where
  toFun a := (proj1 a.1).coeff m
  map_add' a b := by simp [map_add]
  map_smul' r a := by simp [map_smul]

private lemma coeff1_xi1Aug (k m : ℕ) :
    coeff1 k (xi1Aug m) = if k = m ∧ 1 ≤ m then 1 else 0 := by
  cases m with
  | zero => simp [coeff1, xi1Aug_zero]
  | succ m =>
    simp only [coeff1, LinearMap.coe_mk, AddHom.coe_mk, xi1Aug_coe (Nat.succ_pos m),
      map_pow, proj1_xi_one, Polynomial.coeff_X_pow, Nat.succ_pos, and_true]
    by_cases h : k = m + 1
    · subst h; simp
    · simp [h, Ne.symm h]

private lemma aug_eq_sum_xi1Aug {a : milnorAugIdeal} (ha : a.1 ∈ milnorSubalg 1) :
    a = ∑ m ∈ (proj1 a.1).support, (coeff1 m a) • xi1Aug m := by
  apply Subtype.ext
  have h0 : (proj1 a.1).coeff 0 = 0 := coeff_zero_proj1_of_mem ha
  have h1 : a.1 = evalX1 (proj1 a.1) := (evalX1_proj1_of_mem ha).symm
  conv_lhs => rw [h1, Polynomial.as_sum_support_C_mul_X_pow (proj1 a.1), map_sum]
  rw [AddSubmonoidClass.coe_finset_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hm_pos : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    subst hm0
    exact (Polynomial.mem_support_iff.mp hm) h0
  simp only [SetLike.val_smul, coeff1, LinearMap.coe_mk, AddHom.coe_mk, xi1Aug_coe hm_pos,
    evalX1, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def]

/-- Reduced coproduct formula for `xi1Aug m`. -/
private lemma milnorBarComul_xi1Aug (m : ℕ) :
    milnorBarComul (xi1Aug m) =
      ∑ k ∈ Finset.Ico 1 m,
        ((Nat.choose m k : ZMod 2)) • (xi1Aug k ⊗ₜ[ZMod 2] xi1Aug (m - k)) := by
  cases m with
  | zero =>
    simp [xi1Aug_zero]
  | succ m =>
    simp only [milnorBarComul, LinearMap.comp_apply, Submodule.coe_subtype,
      AlgHom.toLinearMap_apply, xi1Aug_coe (Nat.succ_pos m), map_pow, milnorComul_xi_one]
    rw [add_pow]
    have hterm : ∀ k ∈ Finset.range (m + 2),
        (TensorProduct.map augProj augProj)
          ((xi 1 ⊗ₜ[ZMod 2] (1 : MilnorDual)) ^ k *
            ((1 : MilnorDual) ⊗ₜ[ZMod 2] xi 1) ^ (m + 1 - k) * ↑((m + 1).choose k)) =
        ((Nat.choose (m + 1) k : ZMod 2)) • (xi1Aug k ⊗ₜ[ZMod 2] xi1Aug (m + 1 - k)) := by
      intro k _
      rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_comm, ← nsmul_eq_mul,
        map_nsmul, TensorProduct.map_tmul, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
      rfl
    rw [map_sum, Finset.sum_congr rfl hterm]
    rw [Finset.sum_range_succ, Nat.sub_self, xi1Aug_zero, TensorProduct.tmul_zero,
      smul_zero, add_zero]
    cases m with
    | zero =>
      simp [xi1Aug_zero]
    | succ m =>
      rw [Finset.sum_range_succ', Nat.sub_zero, xi1Aug_zero, TensorProduct.zero_tmul,
        smul_zero, add_zero]
      have hico : Finset.Ico 1 (m + 1 + 1) = (Finset.range (m + 1)).image (· + 1) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨y, hy, rfl⟩; omega
      rw [hico, Finset.sum_image (fun _ _ _ _ h => by omega)]

/-! ### Section 3: Coordinate functionals on `CobarTerm 1`, `2`, `3` -/

noncomputable def coord1 (a : ℕ) : CobarTerm 1 →ₗ[ZMod 2] ZMod 2 :=
  (coeff1 a).comp (TensorProduct.lid (ZMod 2) milnorAugIdeal).toLinearMap

noncomputable def coord2 (a b : ℕ) : CobarTerm 2 →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun u v => coord1 a u * coeff1 b v)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp; ring))

noncomputable def coord3 (a b c : ℕ) : CobarTerm 3 →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun u v => coord2 a b u * coeff1 c v)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp; ring))

@[simp]
private lemma coord1_tmul (a : ℕ) (x : milnorAugIdeal) :
    coord1 a ((1 : ZMod 2) ⊗ₜ[ZMod 2] x : CobarTerm 1) = coeff1 a x := by
  dsimp only [coord1, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  erw [TensorProduct.lid_tmul]
  rw [one_smul]

@[simp]
private lemma coord2_tmul (a b : ℕ) (x y : milnorAugIdeal) :
    coord2 a b (((1 : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y : CobarTerm 2) =
      coeff1 a x * coeff1 b y := by
  dsimp only [coord2]
  erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  rw [coord1_tmul]

@[simp]
private lemma coord3_tmul (a b c : ℕ) (x y z : milnorAugIdeal) :
    coord3 a b c ((((1 : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y) ⊗ₜ[ZMod 2] z : CobarTerm 3) =
      coeff1 a x * coeff1 b y * coeff1 c z := by
  dsimp only [coord3]
  erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  rw [coord2_tmul]

/-- Basis elements of `subCobar1 1` and `subCobar2 1`. -/
noncomputable def c1Elem (a : ℕ) : CobarTerm 1 :=
  ((1 : ZMod 2) ⊗ₜ[ZMod 2] xi1Aug a : CobarTerm 1)

noncomputable def c2Elem (a b : ℕ) : CobarTerm 2 :=
  (((1 : ZMod 2) ⊗ₜ[ZMod 2] xi1Aug a) ⊗ₜ[ZMod 2] xi1Aug b : CobarTerm 2)

private lemma c1Elem_mem (a : ℕ) : c1Elem a ∈ subCobar1 1 :=
  Submodule.subset_span ⟨xi1Aug a, xi1Aug_mem_subalg a, rfl⟩

private lemma c2Elem_mem (a b : ℕ) : c2Elem a b ∈ subCobar2 1 :=
  Submodule.subset_span ⟨xi1Aug a, xi1Aug b, xi1Aug_mem_subalg a, xi1Aug_mem_subalg b, rfl⟩

private lemma coord1_c1Elem (k a : ℕ) :
    coord1 k (c1Elem a) = if k = a ∧ 1 ≤ a then 1 else 0 := by
  rw [c1Elem, coord1_tmul, coeff1_xi1Aug]

private lemma coord2_c2Elem (k l a b : ℕ) :
    coord2 k l (c2Elem a b) = if k = a ∧ l = b ∧ 1 ≤ a ∧ 1 ≤ b then 1 else 0 := by
  rw [c2Elem, coord2_tmul, coeff1_xi1Aug, coeff1_xi1Aug]
  by_cases hka : k = a <;> by_cases hlb : l = b <;> by_cases ha : 1 ≤ a <;> by_cases hb : 1 ≤ b <;>
    simp [hka, hlb, ha, hb]

private lemma cobarDiff1_c1Elem (m : ℕ) :
    cobarDiff 1 (c1Elem m) =
      ∑ k ∈ Finset.Ico 1 m, (Nat.choose m k : ZMod 2) • c2Elem k (m - k) := by
  let assocSymm := (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] xi1Aug m : CobarTerm 2) +
    assocSymm ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xi1Aug m)) = _
  rw [TensorProduct.zero_tmul, zero_add, milnorBarComul_xi1Aug, TensorProduct.tmul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [TensorProduct.tmul_smul, map_smul]
  dsimp only [assocSymm, LinearEquiv.coe_toLinearMap]
  rw [TensorProduct.assoc_symm_tmul]
  rfl

private lemma coord2_cobarDiff1_c1Elem {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (m : ℕ) :
    coord2 a b (cobarDiff 1 (c1Elem m)) =
      (Nat.choose (a + b) a : ZMod 2) * coord1 (a + b) (c1Elem m) := by
  rw [cobarDiff1_c1Elem, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [coord1_c1Elem]
  by_cases hm : a + b = m
  · subst hm
    rw [if_pos ⟨rfl, by omega⟩, mul_one]
    rw [Finset.sum_eq_single a]
    · rw [coord2_c2Elem, Nat.add_sub_cancel_left, if_pos ⟨rfl, rfl, ha, hb⟩, mul_one]
    · intro k hk hka
      rw [coord2_c2Elem, if_neg (by intro h; exact hka h.1.symm), mul_zero]
    · intro ha_not
      exfalso; apply ha_not
      simp only [Finset.mem_Ico]; omega
  · rw [if_neg (by intro h; exact hm h.1), mul_zero]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [coord2_c2Elem, if_neg]
    · exact mul_zero _
    · rintro ⟨rfl, h2, _, _⟩
      omega

private lemma subCobar1_repr {z : CobarTerm 1} (hz : z ∈ subCobar1 1) :
    ∃ s : Finset ℕ, (∀ m ∈ s, 1 ≤ m) ∧ z = ∑ m ∈ s, (coord1 m z) • c1Elem m := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩
    refine ⟨(proj1 a.1).support, ?_, ?_⟩
    · intro m hm
      have h0 := coeff_zero_proj1_of_mem ha
      by_contra hlt
      have hm0 : m = 0 := by omega
      subst hm0
      exact (Polynomial.mem_support_iff.mp hm) h0
    · conv_lhs => rw [aug_eq_sum_xi1Aug ha]
      rw [TensorProduct.tmul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [TensorProduct.tmul_smul, coord1_tmul]
      rfl
  | zero =>
    exact ⟨∅, by simp, by simp⟩
  | add x y _ _ ihx ihy =>
    classical
    rcases ihx with ⟨sx, hsx, hxeq⟩
    rcases ihy with ⟨sy, hsy, hyeq⟩
    refine ⟨sx ∪ sy, ?_, ?_⟩
    · intro m hm
      rcases Finset.mem_union.mp hm with h | h
      · exact hsx m h
      · exact hsy m h
    · have hsum_x : x = ∑ m ∈ sx ∪ sy, (coord1 m x) • c1Elem m := by
        conv_lhs => rw [hxeq]
        refine Finset.sum_subset Finset.subset_union_left ?_
        intro m _ hm
        have hcz : coord1 m x = 0 := by
          rw [hxeq, map_sum]
          apply Finset.sum_eq_zero
          intro k hk
          rw [map_smul, coord1_c1Elem, if_neg (by intro h; exact hm (h.1 ▸ hk)), smul_zero]
        rw [hcz, zero_smul]
      have hsum_y : y = ∑ m ∈ sx ∪ sy, (coord1 m y) • c1Elem m := by
        conv_lhs => rw [hyeq]
        refine Finset.sum_subset Finset.subset_union_right ?_
        intro m _ hm
        have hcz : coord1 m y = 0 := by
          rw [hyeq, map_sum]
          apply Finset.sum_eq_zero
          intro k hk
          rw [map_smul, coord1_c1Elem, if_neg (by intro h; exact hm (h.1 ▸ hk)), smul_zero]
        rw [hcz, zero_smul]
      conv_lhs => rw [hsum_x, hsum_y]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      rw [map_add, add_smul]
  | smul r x _ ihx =>
    rcases ihx with ⟨sx, hsx, hxeq⟩
    refine ⟨sx, hsx, ?_⟩
    conv_lhs => rw [hxeq, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [map_smul, smul_assoc]

private lemma subCobar2_repr {z : CobarTerm 2} (hz : z ∈ subCobar2 1) :
    ∃ s : Finset (ℕ × ℕ), (∀ p ∈ s, 1 ≤ p.1 ∧ 1 ≤ p.2) ∧
      z = ∑ p ∈ s, (coord2 p.1 p.2 z) • c2Elem p.1 p.2 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨a, b, ha, hb, rfl⟩
    refine ⟨(proj1 a.1).support ×ˢ (proj1 b.1).support, ?_, ?_⟩
    · intro p hp
      rw [Finset.mem_product] at hp
      have ha0 := coeff_zero_proj1_of_mem ha
      have hb0 := coeff_zero_proj1_of_mem hb
      constructor
      · by_contra h
        have hp1 : p.1 = 0 := by omega
        rw [hp1] at hp
        exact (Polynomial.mem_support_iff.mp hp.1) ha0
      · by_contra h
        have hp2 : p.2 = 0 := by omega
        rw [hp2] at hp
        exact (Polynomial.mem_support_iff.mp hp.2) hb0
    · conv_lhs => rw [aug_eq_sum_xi1Aug ha, aug_eq_sum_xi1Aug hb]
      rw [TensorProduct.tmul_sum]
      simp_rw [TensorProduct.tmul_sum, TensorProduct.sum_tmul]
      rw [Finset.sum_comm, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro n _
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
        coord2_tmul, mul_comm]
      rfl
  | zero =>
    exact ⟨∅, by simp, by simp⟩
  | add x y _ _ ihx ihy =>
    classical
    rcases ihx with ⟨sx, hsx, hxeq⟩
    rcases ihy with ⟨sy, hsy, hyeq⟩
    refine ⟨sx ∪ sy, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · exact hsx p h
      · exact hsy p h
    · have hsum_x : x = ∑ p ∈ sx ∪ sy, (coord2 p.1 p.2 x) • c2Elem p.1 p.2 := by
        conv_lhs => rw [hxeq]
        refine Finset.sum_subset Finset.subset_union_left ?_
        intro p _ hp
        have hcz : coord2 p.1 p.2 x = 0 := by
          rw [hxeq, map_sum]
          apply Finset.sum_eq_zero
          intro q hq
          rw [map_smul, coord2_c2Elem, if_neg, smul_zero]
          rintro ⟨h1, h2, _, _⟩
          have hpq : p = q := Prod.ext h1 h2
          exact hp (hpq ▸ hq)
        rw [hcz, zero_smul]
      have hsum_y : y = ∑ p ∈ sx ∪ sy, (coord2 p.1 p.2 y) • c2Elem p.1 p.2 := by
        conv_lhs => rw [hyeq]
        refine Finset.sum_subset Finset.subset_union_right ?_
        intro p _ hp
        have hcz : coord2 p.1 p.2 y = 0 := by
          rw [hyeq, map_sum]
          apply Finset.sum_eq_zero
          intro q hq
          rw [map_smul, coord2_c2Elem, if_neg, smul_zero]
          rintro ⟨h1, h2, _, _⟩
          have hpq : p = q := Prod.ext h1 h2
          exact hp (hpq ▸ hq)
        rw [hcz, zero_smul]
      conv_lhs => rw [hsum_x, hsum_y]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      rw [map_add, add_smul]
  | smul r x _ ihx =>
    rcases ihx with ⟨sx, hsx, hxeq⟩
    refine ⟨sx, hsx, ?_⟩
    conv_lhs => rw [hxeq, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_smul, smul_assoc]

private lemma coord2_cobarDiff1 {u : CobarTerm 1} (hu : u ∈ subCobar1 1)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    coord2 a b (cobarDiff 1 u) = (Nat.choose (a + b) a : ZMod 2) * coord1 (a + b) u := by
  rcases subCobar1_repr hu with ⟨s, _, hu_eq⟩
  conv_lhs => rw [hu_eq]
  conv_rhs => rw [hu_eq]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [coord2_cobarDiff1_c1Elem ha hb m]
  ring

private lemma coord3_cobarDiff2_c2Elem {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (a b : ℕ) :
    coord3 p q r (cobarDiff 2 (c2Elem a b)) =
      (Nat.choose (p + q) p : ZMod 2) * coord2 (p + q) r (c2Elem a b) +
      (Nat.choose (q + r) q : ZMod 2) * coord2 p (q + r) (c2Elem a b) := by
  let assocSymm := (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
  change coord3 p q r
    (((cobarDiff 1 (c1Elem a)) ⊗ₜ[ZMod 2] xi1Aug b : CobarTerm 3) +
      assocSymm ((c1Elem a) ⊗ₜ[ZMod 2] milnorBarComul (xi1Aug b))) = _
  rw [map_add]
  congr 1
  · have hleft : coord3 p q r ((cobarDiff 1 (c1Elem a)) ⊗ₜ[ZMod 2] xi1Aug b : CobarTerm 3) =
        coord2 p q (cobarDiff 1 (c1Elem a)) * coeff1 r (xi1Aug b) := by
      dsimp only [coord3]
      erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    rw [hleft, coord2_cobarDiff1_c1Elem hp hq a, coord1_c1Elem, coeff1_xi1Aug, coord2_c2Elem]
    split_ifs <;> simp_all
  · rw [milnorBarComul_xi1Aug, TensorProduct.tmul_sum, map_sum, map_sum]
    have hterm : ∀ k ∈ Finset.Ico 1 b,
        coord3 p q r (assocSymm
          (c1Elem a ⊗ₜ[ZMod 2] ((Nat.choose b k : ZMod 2) • (xi1Aug k ⊗ₜ[ZMod 2] xi1Aug (b - k))))) =
        (Nat.choose b k : ZMod 2) * (if p = a ∧ 1 ≤ a ∧ q = k ∧ r = b - k then 1 else 0) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [TensorProduct.tmul_smul, map_smul, map_smul, smul_eq_mul]
      dsimp only [assocSymm, LinearEquiv.coe_toLinearMap]
      rw [TensorProduct.assoc_symm_tmul]
      congr 1
      rw [c1Elem, coord3_tmul, coeff1_xi1Aug, coeff1_xi1Aug, coeff1_xi1Aug]
      have hk1 : 1 ≤ k := hk.1
      have hbk : 1 ≤ b - k := by omega
      by_cases hpa : p = a <;> by_cases ha1 : 1 ≤ a <;> by_cases hqk : q = k <;> by_cases hrbk : r = b - k <;>
        simp [hpa, ha1, hqk, hrbk, hk1, hbk]
    rw [Finset.sum_congr rfl hterm, coord2_c2Elem]
    by_cases hpa : p = a ∧ 1 ≤ a
    · by_cases hqrb : q + r = b
      · subst hqrb
        rw [if_pos ⟨hpa.1, rfl, hpa.2, by omega⟩, mul_one]
        rw [Finset.sum_eq_single q]
        · rw [Nat.add_sub_cancel_left, if_pos ⟨hpa.1, hpa.2, rfl, rfl⟩, mul_one]
        · intro k hk hkq
          rw [if_neg (by intro h; exact hkq h.2.2.1.symm), mul_zero]
        · intro hq_not
          exfalso; apply hq_not
          simp only [Finset.mem_Ico]; omega
      · rw [if_neg (by intro h; exact hqrb h.2.1), mul_zero]
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [if_neg, mul_zero]
        rintro ⟨_, _, rfl, h2⟩
        omega
    · rw [if_neg (by rintro ⟨h1, _, h3, _⟩; exact hpa ⟨h1, h3⟩), mul_zero]
      apply Finset.sum_eq_zero
      intro k _
      rw [if_neg (by rintro ⟨h1, h2, _, _⟩; exact hpa ⟨h1, h2⟩), mul_zero]

private lemma coord3_cobarDiff2 {z : CobarTerm 2} (hz : z ∈ subCobar2 1)
    {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    coord3 p q r (cobarDiff 2 z) =
      (Nat.choose (p + q) p : ZMod 2) * coord2 (p + q) r z +
      (Nat.choose (q + r) q : ZMod 2) * coord2 p (q + r) z := by
  rcases subCobar2_repr hz with ⟨s, _, hz_eq⟩
  conv_lhs => rw [hz_eq]
  conv_rhs => rw [hz_eq]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [coord3_cobarDiff2_c2Elem hp hq hr x.1 x.2]
  ring

/-! ### Section 4: Bitwise helpers & Proof of `h1_span` and `h2_span` -/

private lemma exists_set_bit_of_pos {n : ℕ} (hn : 1 ≤ n) : ∃ d : ℕ, n.testBit d = true := by
  have hne : n ≠ 0 := by omega
  by_contra h
  push_neg at h
  apply hne
  apply Nat.eq_of_testBit_eq
  intro d
  simpa using h d

private lemma two_pow_le_of_testBit {n d : ℕ} (hd : n.testBit d = true) : 2 ^ d ≤ n := by
  by_contra hlt
  have h0 : n.testBit d = false := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt)
  rw [hd] at h0
  exact Bool.noConfusion h0

private lemma testBit_sub_two_pow_self {n d : ℕ} (hd : n.testBit d = true) :
    (n - 2 ^ d).testBit d = false := by
  have hle : 2 ^ d ≤ n := two_pow_le_of_testBit hd
  have hmod : (n / 2 ^ d) % 2 = 1 := (testBit_iff_div_mod n d).mp hd
  have hdiv : (n - 2 ^ d) / 2 ^ d = n / 2 ^ d - 1 := by
    have h1 : n = (n - 2 ^ d) + 2 ^ d := (Nat.sub_add_cancel hle).symm
    conv_rhs => rw [h1, Nat.add_div_right _ (Nat.two_pow_pos d)]
    exact (Nat.add_sub_cancel _ 1).symm
  have hmod2 : ((n - 2 ^ d) / 2 ^ d) % 2 = 0 := by rw [hdiv]; omega
  cases h : (n - 2 ^ d).testBit d
  · rfl
  · exfalso
    have := (testBit_iff_div_mod (n - 2 ^ d) d).mp h
    omega

private lemma land_two_pow_eq_zero_iff (n d : ℕ) :
    n &&& (2 ^ d) = 0 ↔ n.testBit d = false := by
  constructor
  · intro h
    have hd := congrArg (fun x => x.testBit d) h
    simpa [Nat.testBit_and, Nat.testBit_two_pow] using hd
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : d = i
    · subst hi; simp [h]
    · simp [hi]

private lemma land_sub_two_pow_two_pow {n d : ℕ} (hd : n.testBit d = true) :
    (n - 2 ^ d) &&& (2 ^ d) = 0 := by
  rw [land_two_pow_eq_zero_iff]
  exact testBit_sub_two_pow_self hd

private lemma testBit_sub_two_pow_ne {n d e : ℕ} (hd : n.testBit d = true) (hne : e ≠ d) :
    (n - 2 ^ d).testBit e = n.testBit e := by
  have hle : 2 ^ d ≤ n := two_pow_le_of_testBit hd
  have hadd : (n - 2 ^ d) + 2 ^ d = n := Nat.sub_add_cancel hle
  have hland : (n - 2 ^ d) &&& (2 ^ d) = 0 := land_sub_two_pow_two_pow hd
  have hbit := testBit_add_of_and_eq_zero e (n - 2 ^ d) (2 ^ d) hland
  rw [hadd, Nat.testBit_two_pow, decide_eq_false (Ne.symm hne), Bool.or_false] at hbit
  exact hbit.symm

private lemma two_pow_land_two_pow {a b : ℕ} (hab : a ≠ b) :
    (2 ^ a) &&& (2 ^ b) = 0 := by
  rw [land_two_pow_eq_zero_iff, Nat.testBit_two_pow, decide_eq_false hab]

/-- Proof of `h1_span` for `Q₁`. -/
private theorem base_q1_h1_span :
    ∀ z ∈ subCobar1 1, cobarDiff 1 z = 0 →
      ∃ s : Finset ℕ, z = ∑ i ∈ s, ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 1) := by
  classical
  intro z hz hdz
  rcases subCobar1_repr hz with ⟨S, hS_pos, hz_eq⟩
  have hpow : ∀ m ∈ S, coord1 m z ≠ 0 → ∃ i : ℕ, m = 2 ^ i := by
    intro m hm hcz
    have hm_pos : 1 ≤ m := hS_pos m hm
    obtain ⟨d, hd⟩ := exists_set_bit_of_pos hm_pos
    have hle : 2 ^ d ≤ m := two_pow_le_of_testBit hd
    by_cases heq : m = 2 ^ d
    · exact ⟨d, heq⟩
    · exfalso
      have hsub_pos : 1 ≤ m - 2 ^ d := by omega
      have hc := coord2_cobarDiff1 hz (Nat.one_le_two_pow (n := d)) hsub_pos
      rw [hdz, map_zero, choose_zmod2_eq, Nat.add_sub_cancel' hle,
        Nat.and_comm, land_sub_two_pow_two_pow hd, if_pos rfl, one_mul] at hc
      exact hcz hc.symm
  let T : Finset ℕ := (S.filter (fun m => coord1 m z ≠ 0)).image Nat.log2
  refine ⟨T, ?_⟩
  rw [hz_eq]
  have h1 : ∑ m ∈ S, (coord1 m z) • c1Elem m =
      ∑ m ∈ S.filter (fun m => coord1 m z ≠ 0), c1Elem m := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : coord1 m z = 0
    · simp [h]
    · simp [h, zmod2_eq_one_of_ne_zero h]
  rw [h1]
  symm
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_filter] at hm
    rcases hpow m hm.1 hm.2 with ⟨i, rfl⟩
    rw [Nat.log2_two_pow]
    change ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 1) =
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] xi1Aug (2 ^ i) : CobarTerm 1)
    rw [xi1Aug_two_pow]
  · intro m₁ hm₁ m₂ hm₂ hlog
    rw [Finset.mem_filter] at hm₁ hm₂
    rcases hpow m₁ hm₁.1 hm₁.2 with ⟨i₁, rfl⟩
    rcases hpow m₂ hm₂.1 hm₂.2 with ⟨i₂, rfl⟩
    simp only [Nat.log2_two_pow] at hlog
    rw [hlog]

/-! ### Section 5: 2-cocycle vanishing lemmas & Proof of `h2_span` -/

/-- Step 1 of `h2_span`: If `z ∈ subCobar2 1` is a 2-cocycle, `a, b ≥ 1`, `a &&& b ≠ 0`,
and not (`a = b` and `a` is a power of 2), then `coord2 a b z = 0`. -/
private lemma coord2_eq_zero_of_land_ne_zero {z : CobarTerm 2} (hz : z ∈ subCobar2 1)
    (hdz : cobarDiff 2 z = 0) {a b : ℕ} (ha : 1 ≤ a) (_hb : 1 ≤ b) (hland : a &&& b ≠ 0)
    (hnot_diag : ¬ ∃ k : ℕ, a = 2 ^ k ∧ b = 2 ^ k) :
    coord2 a b z = 0 := by
  have hcoc : ∀ p q r : ℕ, 1 ≤ p → 1 ≤ q → 1 ≤ r → p + q + r = a + b →
      (if p &&& q = 0 then (1 : ZMod 2) else 0) * coord2 (p + q) r z =
      (if q &&& r = 0 then (1 : ZMod 2) else 0) * coord2 p (q + r) z := by
    intro p q r hp hq hr _
    have h3 := coord3_cobarDiff2 hz hp hq hr
    rw [hdz, map_zero, choose_zmod2_eq, choose_zmod2_eq] at h3
    have hadd : ∀ u v : ZMod 2, 0 = u + v → u = v := by
      intro u v huv
      calc u = u + 0 := (add_zero u).symm
        _ = u + (u + v) := by rw [← huv]
        _ = v := by rw [← add_assoc, add_self_zmod2, zero_add]
    exact hadd _ _ h3
  obtain ⟨d, hd⟩ := exists_set_bit_of_pos (Nat.pos_of_ne_zero hland)
  rw [Nat.testBit_and, Bool.and_eq_true] at hd
  rcases hd with ⟨hda, hdb⟩
  have hda_le : 2 ^ d ≤ a := two_pow_le_of_testBit hda
  have hdb_le : 2 ^ d ≤ b := two_pow_le_of_testBit hdb
  by_cases hblt : 2 ^ d < b
  · have hstep := hcoc a (2 ^ d) (b - 2 ^ d) ha Nat.one_le_two_pow (by omega) (by omega)
    have hne1 : a &&& (2 ^ d) ≠ 0 := by
      intro h0
      have := (land_two_pow_eq_zero_iff a d).mp h0
      rw [hda] at this; exact Bool.noConfusion this
    have heq2 : (2 ^ d) &&& (b - 2 ^ d) = 0 := by
      rw [Nat.and_comm]; exact land_sub_two_pow_two_pow hdb
    rw [if_neg hne1, zero_mul, if_pos heq2, one_mul, Nat.add_sub_cancel' hdb_le] at hstep
    exact hstep.symm
  · have hbeq : b = 2 ^ d := by omega
    have halt : 2 ^ d < a := by
      by_contra hle
      exact hnot_diag ⟨d, by omega, hbeq⟩
    obtain ⟨e, he⟩ := exists_set_bit_of_pos (show 1 ≤ a - 2 ^ d by omega)
    have hed : e ≠ d := by
      intro h; subst h
      rw [testBit_sub_two_pow_self hda] at he
      exact Bool.noConfusion he
    have hea : a.testBit e = true := by
      rw [← testBit_sub_two_pow_ne hda hed]; exact he
    have hea_le : 2 ^ e ≤ a := two_pow_le_of_testBit hea
    have hae_pos : 1 ≤ a - 2 ^ e := by
      have hda' : (a - 2 ^ e).testBit d = true := by
        rw [testBit_sub_two_pow_ne hea (Ne.symm hed)]; exact hda
      exact le_trans Nat.one_le_two_pow (two_pow_le_of_testBit hda')
    have h1 := hcoc (a - 2 ^ e) (2 ^ e) (2 ^ d) hae_pos Nat.one_le_two_pow Nat.one_le_two_pow (by omega)
    have hland1 : (a - 2 ^ e) &&& (2 ^ e) = 0 := land_sub_two_pow_two_pow hea
    have hland2 : (2 ^ e) &&& (2 ^ d) = 0 := two_pow_land_two_pow hed
    rw [if_pos hland1, one_mul, if_pos hland2, one_mul, Nat.sub_add_cancel hea_le, ← hbeq] at h1
    have h2 := hcoc (a - 2 ^ e) (2 ^ d) (2 ^ e) hae_pos Nat.one_le_two_pow Nat.one_le_two_pow (by omega)
    have hda' : (a - 2 ^ e).testBit d = true := by
      rw [testBit_sub_two_pow_ne hea (Ne.symm hed)]; exact hda
    have hne3 : (a - 2 ^ e) &&& (2 ^ d) ≠ 0 := by
      intro h0
      have := (land_two_pow_eq_zero_iff (a - 2 ^ e) d).mp h0
      rw [hda'] at this; exact Bool.noConfusion this
    have hland4 : (2 ^ d) &&& (2 ^ e) = 0 := two_pow_land_two_pow (Ne.symm hed)
    rw [if_neg hne3, zero_mul, if_pos hland4, one_mul, Nat.add_comm (2 ^ d) (2 ^ e), ← hbeq] at h2
    exact h1.trans h2.symm

/-- Step 2 of `h2_span`: If `a &&& b = 0` and `a` has a proper 1-bit `d`, then
`coord2 a b z = coord2 (2^d) (a + b - 2^d) z`. -/
private lemma coord2_eq_bit_of_land_eq_zero {z : CobarTerm 2} (hz : z ∈ subCobar2 1)
    (hdz : cobarDiff 2 z = 0) {a b d : ℕ} (hb : 1 ≤ b) (hland : a &&& b = 0)
    (hda : a.testBit d = true) (hgt : 2 ^ d < a) :
    coord2 a b z = coord2 (2 ^ d) (a + b - 2 ^ d) z := by
  have hda_le : 2 ^ d ≤ a := two_pow_le_of_testBit hda
  have h3 := coord3_cobarDiff2 hz (Nat.one_le_two_pow (n := d)) (show 1 ≤ a - 2 ^ d by omega) hb
  rw [hdz, map_zero, choose_zmod2_eq, choose_zmod2_eq] at h3
  have h1 : (2 ^ d) &&& (a - 2 ^ d) = 0 := by
    rw [Nat.and_comm]; exact land_sub_two_pow_two_pow hda
  have h2 : (a - 2 ^ d) &&& b = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i = d
    · subst hi; simp [testBit_sub_two_pow_self hda]
    · rw [testBit_sub_two_pow_ne hda hi]
      have h0 := congrArg (fun x => x.testBit i) hland
      simpa [Nat.testBit_and] using h0
  rw [if_pos h1, one_mul, if_pos h2, one_mul, Nat.add_sub_cancel' hda_le,
    show a - 2 ^ d + b = a + b - 2 ^ d by omega] at h3
  calc coord2 a b z = coord2 a b z + 0 := (add_zero _).symm
    _ = coord2 a b z + (coord2 a b z + coord2 (2 ^ d) (a + b - 2 ^ d) z) := by rw [← h3]
    _ = coord2 (2 ^ d) (a + b - 2 ^ d) z := by rw [← add_assoc, add_self_zmod2, zero_add]

/-- Helper: If `N` has two distinct bits `e` and `j` with `2^e + 2^j < N`, then
`coord2 (2^j) (N - 2^j) w = coord2 (2^e) (N - 2^e) w`. -/
private lemma coord2_bit_eq_bit_of_three_bits {w : CobarTerm 2} (hw : w ∈ subCobar2 1)
    (hdw : cobarDiff 2 w = 0) {N e j : ℕ} (hej : e ≠ j)
    (he : N.testBit e = true) (hj : N.testBit j = true) (hgt : 2 ^ e + 2 ^ j < N) :
    coord2 (2 ^ j) (N - 2 ^ j) w = coord2 (2 ^ e) (N - 2 ^ e) w := by
  have hN_sub_pos : 1 ≤ N - (2 ^ e + 2 ^ j) := by omega
  have hej_land : (2 ^ e) &&& (2 ^ j) = 0 := two_pow_land_two_pow hej
  have h1' : (N - 2 ^ e).testBit j = true := by
    rw [testBit_sub_two_pow_ne he (Ne.symm hej)]; exact hj
  have h2' : N - (2 ^ e + 2 ^ j) = (N - 2 ^ e) - 2 ^ j := by omega
  have hsub_land : (2 ^ e + 2 ^ j) &&& (N - (2 ^ e + 2 ^ j)) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit, testBit_add_of_and_eq_zero k (2 ^ e) (2 ^ j) hej_land,
      Nat.testBit_two_pow, Nat.testBit_two_pow, h2']
    by_cases hke : e = k
    · subst hke
      have h0 : ((N - 2 ^ e) - 2 ^ j).testBit e = false := by
        rw [testBit_sub_two_pow_ne h1' hej, testBit_sub_two_pow_self he]
      simp [h0]
    · by_cases hkj : j = k
      · subst hkj
        simp [testBit_sub_two_pow_self h1']
      · simp [hke, hkj]
  have hbit_e : (2 ^ e + 2 ^ j).testBit e = true := by
    rw [testBit_add_of_and_eq_zero e (2 ^ e) (2 ^ j) hej_land, Nat.testBit_two_pow]
    simp
  have hbit_j : (2 ^ e + 2 ^ j).testBit j = true := by
    rw [testBit_add_of_and_eq_zero j (2 ^ e) (2 ^ j) hej_land, Nat.testBit_two_pow]
    simp
  have hsum_eq : (2 ^ e + 2 ^ j) + (N - (2 ^ e + 2 ^ j)) = N := by omega
  have heq_e := coord2_eq_bit_of_land_eq_zero hw hdw hN_sub_pos hsub_land hbit_e
    (by have := Nat.two_pow_pos j; omega)
  have heq_j := coord2_eq_bit_of_land_eq_zero hw hdw hN_sub_pos hsub_land hbit_j
    (by have := Nat.two_pow_pos e; omega)
  rw [hsum_eq] at heq_e heq_j
  exact heq_j.symm.trans heq_e

/-- Find the smallest set bit of a positive natural number `N`. -/
private def lowestBit (N : ℕ) : ℕ :=
  if h : 1 ≤ N then Nat.find (exists_set_bit_of_pos h) else 0

private lemma lowestBit_testBit {N : ℕ} (hN : 1 ≤ N) :
    N.testBit (lowestBit N) = true := by
  simp only [lowestBit, dif_pos hN]
  exact Nat.find_spec (exists_set_bit_of_pos hN)

private lemma lowestBit_le {N d : ℕ} (hN : 1 ≤ N) (hd : N.testBit d = true) :
    lowestBit N ≤ d := by
  simp only [lowestBit, dif_pos hN]
  exact Nat.find_min' (exists_set_bit_of_pos hN) hd

private lemma gCocycle_one (i : ℕ) : gCocycle 1 i = hPairCocycle i (i + 1) := by
  change cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo 1 i : CobarTerm 1) =
    (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo (i + 1)) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2)
  have hbar : milnorBarComul (xiSuccPowTwo 1 i) =
      xiOnePowTwo (i + 1) ⊗ₜ[ZMod 2] xiOnePowTwo i := by
    simp only [milnorBarComul, LinearMap.comp_apply, Submodule.coe_subtype,
      AlgHom.toLinearMap_apply, xiSuccPowTwo]
    rw [map_pow]
    have hxi2_eq : xi 2 = MvPolynomial.X (⟨2, by omega⟩ : ℕ+) := xi_pos (by omega)
    have hxi2 : milnorComul (xi 2) =
        xi 2 ⊗ₜ[ZMod 2] 1 + (xi 1 ^ 2) ⊗ₜ[ZMod 2] xi 1 + 1 ⊗ₜ[ZMod 2] xi 2 := by
      rw [hxi2_eq]
      simp only [milnorComul, MvPolynomial.aeval_X, PNat.mk_coe, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      simp [xi_zero, hxi2_eq]
    rw [hxi2, add_pow_two_pow_zmod2, add_pow_two_pow_zmod2,
      Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_pow, one_pow, ← pow_mul]
    have hexp : 2 * 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ, mul_comm]
    rw [hexp, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, augProj_one]
    simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add, add_zero]
    congr 1
    · exact augProj_subtype (xiOnePowTwo (i + 1))
    · exact augProj_subtype (xiOnePowTwo i)
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiSuccPowTwo 1 i : CobarTerm 2) +
    ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiSuccPowTwo 1 i)) : CobarTerm 2) = _
  rw [TensorProduct.zero_tmul, zero_add, hbar, TensorProduct.assoc_symm_tmul]

/-- Proof of `h2_span` for `Q₁`. -/
private theorem base_q1_h2_span :
    ∀ z ∈ subCobar2 1, cobarDiff 2 z = 0 →
      ∃ s : Finset AdamsH2Idx, ∃ u ∈ subCobar1 1,
        z = (∑ x ∈ s, adamsH2Cocycle 1 x) + cobarDiff 1 u := by
  classical
  intro z hz hdz
  rcases subCobar2_repr hz with ⟨S, hS_pos, hz_eq⟩
  let degs : Finset ℕ := S.image (fun p => p.1 + p.2)
  let u : CobarTerm 1 :=
    ∑ N ∈ degs.filter (fun N => 2 ^ lowestBit N < N),
      (coord2 (2 ^ lowestBit N) (N - 2 ^ lowestBit N) z) • c1Elem N
  have hu : u ∈ subCobar1 1 :=
    Submodule.sum_mem _ (fun N _ => Submodule.smul_mem _ _ (c1Elem_mem N))
  let w : CobarTerm 2 := z + cobarDiff 1 u
  have hw_mem : w ∈ subCobar2 1 := by
    refine Submodule.add_mem _ hz ?_
    change cobarDiff 1 u ∈ subCobar2 1
    rw [show u = _ from rfl, map_sum]
    refine Submodule.sum_mem _ (fun N _ => ?_)
    rw [map_smul, cobarDiff1_c1Elem]
    exact Submodule.smul_mem _ _
      (Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (c2Elem_mem k (N - k))))
  have hdw : cobarDiff 2 w = 0 := by
    rw [map_add, hdz, zero_add]
    exact LinearMap.congr_fun (cobarDiff_comp_cobarDiff 1) u
  have hw_low : ∀ N : ℕ, 2 ^ lowestBit N < N →
      coord2 (2 ^ lowestBit N) (N - 2 ^ lowestBit N) w = 0 := by
    intro N hNgt
    have h2pos : 1 ≤ 2 ^ lowestBit N := Nat.one_le_two_pow
    have hNpos : 1 ≤ N := by omega
    have hbit : N.testBit (lowestBit N) = true := lowestBit_testBit hNpos
    have hsub_pos : 1 ≤ N - 2 ^ lowestBit N := by omega
    have hc := coord2_cobarDiff1 hu h2pos hsub_pos
    rw [choose_zmod2_eq, Nat.add_sub_cancel' (le_of_lt hNgt), Nat.and_comm,
      land_sub_two_pow_two_pow hbit, if_pos rfl, one_mul] at hc
    have hcu : coord1 N u = coord2 (2 ^ lowestBit N) (N - 2 ^ lowestBit N) z := by
      simp only [u, map_sum, map_smul, smul_eq_mul]
      by_cases hNd : N ∈ degs
      · rw [Finset.sum_eq_single N]
        · rw [coord1_c1Elem, if_pos ⟨rfl, hNpos⟩, mul_one]
        · intro M _ hMN
          rw [coord1_c1Elem, if_neg (by intro h; exact hMN h.1.symm), mul_zero]
        · intro hnot
          exfalso; exact hnot (Finset.mem_filter.mpr ⟨hNd, hNgt⟩)
      · rw [Finset.sum_eq_zero]
        · symm
          rw [hz_eq, map_sum]
          apply Finset.sum_eq_zero
          intro p hp
          rw [map_smul, coord2_c2Elem, if_neg, smul_zero]
          rintro ⟨h1, h2, _, _⟩
          apply hNd
          refine Finset.mem_image.mpr ⟨p, hp, ?_⟩
          omega
        · intro M hM
          rw [Finset.mem_filter] at hM
          rw [coord1_c1Elem, if_neg (by intro h; exact hNd (h.1 ▸ hM.1)), mul_zero]
    rw [map_add, hc, hcu, add_self_zmod2]
  have hw_classify : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → coord2 a b w ≠ 0 →
      ∃ i j : ℕ, i ≤ j ∧ a = 2 ^ j ∧ b = 2 ^ i := by
    intro a b ha hb hcw
    by_cases hland : a &&& b = 0
    · set N := a + b
      have hNpos : 1 ≤ N := by omega
      have hN_or : a ||| b = N := (add_eq_or_of_and_eq_zero hland).symm
      have hsub_bit : ∀ d : ℕ, a.testBit d = true → N.testBit d = true := by
        intro d hd; rw [← hN_or, Nat.testBit_or, hd, Bool.true_or]
      have hsub_bit_b : ∀ d : ℕ, b.testBit d = true → N.testBit d = true := by
        intro d hd; rw [← hN_or, Nat.testBit_or, hd, Bool.or_true]
      let e := lowestBit N
      have he_bit : N.testBit e = true := lowestBit_testBit hNpos
      have he_gt : 2 ^ e < N := by
        obtain ⟨da, hda⟩ := exists_set_bit_of_pos ha
        obtain ⟨db, hdb⟩ := exists_set_bit_of_pos hb
        have hne_ab : da ≠ db := by
          intro h; subst h
          have h0 := congrArg (fun x => x.testBit da) hland
          simp [Nat.testBit_and, hda, hdb] at h0
        by_contra hle
        have hNeq : N = 2 ^ e := le_antisymm (Nat.le_of_not_lt hle) (two_pow_le_of_testBit he_bit)
        have hda_eq : da = e := by
          have := hsub_bit da hda
          rw [hNeq, Nat.testBit_two_pow, decide_eq_true_eq] at this
          exact this.symm
        have hdb_eq : db = e := by
          have := hsub_bit_b db hdb
          rw [hNeq, Nat.testBit_two_pow, decide_eq_true_eq] at this
          exact this.symm
        exact hne_ab (hda_eq.trans hdb_eq.symm)
      obtain ⟨j, hj⟩ := exists_set_bit_of_pos ha
      have ha_pow : a = 2 ^ j := by
        by_contra hne
        have hgt : 2 ^ j < a := lt_of_le_of_ne (two_pow_le_of_testBit hj) (Ne.symm hne)
        have h1 := coord2_eq_bit_of_land_eq_zero hw_mem hdw hb hland hj hgt
        by_cases hje : j = e
        · subst hje; exact hcw (h1.trans (hw_low N he_gt))
        · have hej : e ≠ j := Ne.symm hje
          have hle_ej : 2 ^ e + 2 ^ j ≤ N := by
            have h' : (N - 2 ^ e).testBit j = true := by
              rw [testBit_sub_two_pow_ne he_bit hje]; exact hsub_bit j hj
            have := two_pow_le_of_testBit h'
            have := two_pow_le_of_testBit he_bit
            omega
          have hgt_ej : 2 ^ e + 2 ^ j < N := by
            by_contra hnot
            have hNeq : N = 2 ^ e + 2 ^ j := by omega
            obtain ⟨k, hk⟩ := exists_set_bit_of_pos (show 1 ≤ a - 2 ^ j by omega)
            have hkj : k ≠ j := by
              intro h; subst h; rw [testBit_sub_two_pow_self hj] at hk; exact Bool.noConfusion hk
            have hka : a.testBit k = true := by rw [← testBit_sub_two_pow_ne hj hkj]; exact hk
            have hkN : (2 ^ e + 2 ^ j).testBit k = true := by rw [← hNeq]; exact hsub_bit k hka
            rw [testBit_add_of_and_eq_zero k (2 ^ e) (2 ^ j) (two_pow_land_two_pow hej),
              Nat.testBit_two_pow, Nat.testBit_two_pow, Bool.or_eq_true,
              decide_eq_true_eq, decide_eq_true_eq] at hkN
            have hke : k = e := (hkN.imp Eq.symm Eq.symm).resolve_right hkj
            subst hke
            have := two_pow_le_of_testBit hk
            have := two_pow_le_of_testBit hj
            omega
          have hbit_eq := coord2_bit_eq_bit_of_three_bits hw_mem hdw hej he_bit (hsub_bit j hj) hgt_ej
          exact hcw (h1.trans (hbit_eq.trans (hw_low N he_gt)))
      have hje : j ≠ e := by
        intro h; subst h
        have hbeq : b = N - 2 ^ e := by omega
        rw [ha_pow, hbeq] at hcw
        exact hcw (hw_low N he_gt)
      have hej : e ≠ j := Ne.symm hje
      have hej_lt : e < j := lt_of_le_of_ne (lowestBit_le hNpos (hsub_bit j hj)) hej
      have hb_eq : b = 2 ^ e := by
        by_contra hne
        have hbe : b.testBit e = true := by
          have := he_bit
          rw [← hN_or, Nat.testBit_or, ha_pow, Nat.testBit_two_pow,
            decide_eq_false hje, Bool.false_or] at this
          exact this
        have hgt_ej : 2 ^ e + 2 ^ j < N := by
          have := two_pow_le_of_testBit hbe
          omega
        have hbit_eq := coord2_bit_eq_bit_of_three_bits hw_mem hdw hej he_bit (hsub_bit j hj) hgt_ej
        have hbeq' : b = N - 2 ^ j := by omega
        rw [ha_pow, hbeq'] at hcw
        exact hcw (hbit_eq.trans (hw_low N he_gt))
      exact ⟨e, j, le_of_lt hej_lt, ha_pow, hb_eq⟩
    · by_contra hnot
      have hnot_diag : ¬ ∃ k : ℕ, a = 2 ^ k ∧ b = 2 ^ k := by
        rintro ⟨k, ha', hb'⟩
        exact hnot ⟨k, k, le_refl k, ha', hb'⟩
      exact hcw (coord2_eq_zero_of_land_ne_zero hw_mem hdw ha hb hland hnot_diag)
  rcases subCobar2_repr hw_mem with ⟨Sw, hSw_pos, hw_eq⟩
  let toIdx (p : ℕ × ℕ) : AdamsH2Idx :=
    let i := p.2.log2
    let j := p.1.log2
    if hle : i ≤ j then
      if hne : j = i + 1 then .g i else .hh i j hle hne
    else .g 0
  let s : Finset AdamsH2Idx := (Sw.filter (fun p => coord2 p.1 p.2 w ≠ 0)).image toIdx
  refine ⟨s, u, hu, ?_⟩
  have hzw : z = w + cobarDiff 1 u := by
    simp only [w, add_assoc, add_self_zmod2, add_zero]
  rw [hzw]
  congr 1
  rw [hw_eq]
  have hfilter : ∑ p ∈ Sw, (coord2 p.1 p.2 w) • c2Elem p.1 p.2 =
      ∑ p ∈ Sw.filter (fun p => coord2 p.1 p.2 w ≠ 0), c2Elem p.1 p.2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : coord2 p.1 p.2 w = 0
    · simp [h]
    · simp [h, zmod2_eq_one_of_ne_zero h]
  rw [hfilter]
  symm
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_filter] at hp
    rcases hw_classify p.1 p.2 (hSw_pos p hp.1).1 (hSw_pos p hp.1).2 hp.2 with ⟨i, j, hij, hp1, hp2⟩
    simp only [toIdx, hp1, hp2, Nat.log2_two_pow, dif_pos hij]
    by_cases hne : j = i + 1
    · rw [dif_pos hne]
      subst hne
      simp only [adamsH2Cocycle, gCocycle_one, hPairCocycle, c2Elem, xi1Aug_two_pow]
    · rw [dif_neg hne]
      simp only [adamsH2Cocycle, hPairCocycle, c2Elem, xi1Aug_two_pow]
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_filter] at hp₁ hp₂
    rcases hw_classify p₁.1 p₁.2 (hSw_pos p₁ hp₁.1).1 (hSw_pos p₁ hp₁.1).2 hp₁.2 with
      ⟨i₁, j₁, hij₁, h1a, h1b⟩
    rcases hw_classify p₂.1 p₂.2 (hSw_pos p₂ hp₂.1).1 (hSw_pos p₂ hp₂.1).2 hp₂.2 with
      ⟨i₂, j₂, hij₂, h2a, h2b⟩
    simp only [toIdx, h1a, h1b, h2a, h2b, Nat.log2_two_pow, dif_pos hij₁, dif_pos hij₂] at heq
    by_cases h1 : j₁ = i₁ + 1 <;> by_cases h2 : j₂ = i₂ + 1
    · rw [dif_pos h1, dif_pos h2] at heq
      cases heq
      exact Prod.ext (by rw [h1a, h2a, h1, h2]) (by rw [h1b, h2b])
    · rw [dif_pos h1, dif_neg h2] at heq; cases heq
    · rw [dif_neg h1, dif_pos h2] at heq; cases heq
    · rw [dif_neg h1, dif_neg h2] at heq
      cases heq
      exact Prod.ext (h1a.trans h2a.symm) (h1b.trans h2b.symm)

/-! ### Section 6: Polynomial projection `Φ₂`, `Φ₃` and proofs of `h2_indep`, `h3_indep` -/

/-- Projection `ℤ₂[X] → ℤ₂[H₀, H₁, ...]` sending `X^{2^i} ↦ H_i` and all other `X^m ↦ 0`. -/
noncomputable def polyToH : Polynomial (ZMod 2) →ₗ[ZMod 2] MvPolynomial ℕ (ZMod 2) where
  toFun f := ∑ m ∈ f.support,
    if m = 2 ^ m.log2 ∧ 1 ≤ m then (f.coeff m) • (MvPolynomial.X m.log2 : MvPolynomial ℕ (ZMod 2))
    else 0
  map_add' f g := by
    classical
    dsimp only
    have hsub : ∀ p : Polynomial (ZMod 2), ∀ S : Finset ℕ, p.support ⊆ S →
        (∑ m ∈ p.support,
          if m = 2 ^ m.log2 ∧ 1 ≤ m then
            (p.coeff m) • (MvPolynomial.X m.log2 : MvPolynomial ℕ (ZMod 2))
          else 0) =
        ∑ m ∈ S,
          if m = 2 ^ m.log2 ∧ 1 ≤ m then
            (p.coeff m) • (MvPolynomial.X m.log2 : MvPolynomial ℕ (ZMod 2))
          else 0 := by
      intro p S hS
      refine Finset.sum_subset hS ?_
      intro m _ hm
      have hc : p.coeff m = 0 := Polynomial.not_mem_support_iff.mp hm
      simp [hc]
    rw [hsub (f + g) (f.support ∪ g.support) Polynomial.support_add,
      hsub f (f.support ∪ g.support) Finset.subset_union_left,
      hsub g (f.support ∪ g.support) Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> simp [add_smul]
  map_smul' r f := by
    classical
    dsimp only
    simp only [RingHom.id_apply, Finset.smul_sum]
    have hsub : (r • f).support ⊆ f.support := Polynomial.support_smul r f
    rw [Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro m _
      split_ifs
      · rw [Polynomial.coeff_smul, smul_assoc]
      · rw [smul_zero]
    · intro m _ hm
      have hc : (r • f).coeff m = 0 := Polynomial.not_mem_support_iff.mp hm
      simp [hc]

noncomputable def piH : milnorAugIdeal →ₗ[ZMod 2] MvPolynomial ℕ (ZMod 2) :=
  polyToH.comp (proj1.toLinearMap.comp milnorAugIdeal.subtype)

private lemma piH_xiOnePowTwo (i : ℕ) :
    piH (xiOnePowTwo i) = MvPolynomial.X i := by
  simp only [piH, LinearMap.comp_apply, Submodule.coe_subtype, AlgHom.toLinearMap_apply,
    xiOnePowTwo, map_pow, proj1_xi_one, polyToH, LinearMap.coe_mk, AddHom.coe_mk]
  have hsupp : ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ i)).support = {2 ^ i} := by
    rw [← Polynomial.monomial_one_right_eq_X_pow]
    exact Polynomial.support_monomial (2 ^ i) (one_ne_zero : (1 : ZMod 2) ≠ 0)
  rw [hsupp, Finset.sum_singleton, Nat.log2_two_pow,
    if_pos ⟨rfl, Nat.one_le_two_pow⟩, Polynomial.coeff_X_pow_self, one_smul]

private noncomputable def mulPiH :
    TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal →ₗ[ZMod 2] MvPolynomial ℕ (ZMod 2) :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun u v => piH u * piH v)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp))

@[simp]
private lemma mulPiH_tmul (u v : milnorAugIdeal) :
    mulPiH (u ⊗ₜ[ZMod 2] v) = piH u * piH v := by
  dsimp only [mulPiH]
  erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]

/-- Key vanishing identity: `mulPiH ∘ milnorBarComul = 0` on `Ā₁*`. -/
private lemma mul_piH_milnorBarComul_eq_zero {a : milnorAugIdeal} (ha : a.1 ∈ milnorSubalg 1) :
    mulPiH (milnorBarComul a) = 0 := by
  rw [aug_eq_sum_xi1Aug ha, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro m _
  rw [map_smul, map_smul, milnorBarComul_xi1Aug, map_sum]
  suffices h0 : ∑ k ∈ Finset.Ico 1 m,
      (Nat.choose m k : ZMod 2) • (piH (xi1Aug k) * piH (xi1Aug (m - k))) = 0 by
    have hsum_eq :
        (∑ k ∈ Finset.Ico 1 m,
          mulPiH ((Nat.choose m k : ZMod 2) • (xi1Aug k ⊗ₜ[ZMod 2] xi1Aug (m - k)))) = 0 := by
      simpa only [map_smul, mulPiH_tmul] using h0
    rw [hsum_eq, smul_zero]
  classical
  let f : ℕ → MvPolynomial ℕ (ZMod 2) := fun k =>
    (Nat.choose m k : ZMod 2) • (piH (xi1Aug k) * piH (xi1Aug (m - k)))
  have hsym : ∀ k ∈ Finset.Ico 1 m, f (m - k) = f k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    simp only [f, Nat.sub_sub_self (le_of_lt hk.2), Nat.choose_symm (le_of_lt hk.2), mul_comm]
  have hmid : ∀ k ∈ Finset.Ico 1 m, m - k = k → f k = 0 := by
    intro k hk hmk
    rw [Finset.mem_Ico] at hk
    have hm2k : m = 2 * k := by omega
    simp only [f, hm2k, choose_two_mul_self_zmod2 hk.1, zero_smul]
  let sLt := (Finset.Ico 1 m).filter (fun k => k < m - k)
  let sEq := (Finset.Ico 1 m).filter (fun k => m - k = k)
  let sGt := (Finset.Ico 1 m).filter (fun k => m - k < k)
  have hpart : Finset.Ico 1 m = sLt ∪ sEq ∪ sGt := by
    ext k
    simp only [sLt, sEq, sGt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hk
      rcases lt_trichotomy k (m - k) with h | h | h
      · exact Or.inl (Or.inl ⟨hk, h⟩)
      · exact Or.inl (Or.inr ⟨hk, h.symm⟩)
      · exact Or.inr ⟨hk, h⟩
    · rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk
  have hd1 : Disjoint sLt sEq := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [sLt, sEq, Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint (sLt ∪ sEq) sGt := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [sLt, sEq, sGt, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  change ∑ k ∈ Finset.Ico 1 m, f k = 0
  rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
  have hEq0 : ∑ k ∈ sEq, f k = 0 :=
    Finset.sum_eq_zero (fun k hk => hmid k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2)
  have hGtEq : ∑ k ∈ sGt, f k = ∑ k ∈ sLt, f k := by
    refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [sGt, sLt, Finset.mem_filter, Finset.mem_Ico] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      simp only [sGt, Finset.mem_filter, Finset.mem_Ico] at hk₁ hk₂; omega
    · intro k hk
      simp only [sGt, sLt, Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      exact ⟨m - k, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · intro k hk
      exact (hsym k (Finset.mem_filter.mp hk).1).symm
  rw [hEq0, add_zero, hGtEq, add_self_zmod2]

noncomputable def phi2 : CobarTerm 2 →ₗ[ZMod 2] MvPolynomial ℕ (ZMod 2) :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun u v => piH (TensorProduct.lid (ZMod 2) milnorAugIdeal u) * piH v)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp))

noncomputable def phi3 : CobarTerm 3 →ₗ[ZMod 2] MvPolynomial ℕ (ZMod 2) :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun u v => phi2 u * piH v)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp))

@[simp]
private lemma phi2_tmul (a b : milnorAugIdeal) :
    phi2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) = piH a * piH b := by
  dsimp only [phi2]
  erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, TensorProduct.lid_tmul]
  rw [one_smul]

@[simp]
private lemma phi3_tmul (a b c : milnorAugIdeal) :
    phi3 ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c : CobarTerm 3) =
      piH a * piH b * piH c := by
  dsimp only [phi3]
  erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  rw [phi2_tmul]

private lemma phi2_cobarDiff1 {u : CobarTerm 1} (hu : u ∈ subCobar1 1) :
    phi2 (cobarDiff 1 u) = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩
    change phi2 (((0 : CobarTerm 1) ⊗ₜ[ZMod 2] a : CobarTerm 2) +
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm 2)) = 0
    rw [TensorProduct.zero_tmul, zero_add]
    have hlink : ∀ t : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal,
        phi2 ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] t)) = mulPiH t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => rw [TensorProduct.tmul_zero, LinearEquiv.map_zero, map_zero, map_zero]
      | tmul b c => rw [TensorProduct.assoc_symm_tmul, phi2_tmul, mulPiH_tmul]
      | add t₁ t₂ ih₁ ih₂ =>
        rw [TensorProduct.tmul_add, LinearEquiv.map_add, map_add, map_add, ih₁, ih₂]
    rw [hlink]
    exact mul_piH_milnorBarComul_eq_zero ha
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add, map_add, ihx, ihy, add_zero]
  | smul r x _ ihx => rw [map_smul, map_smul, ihx, smul_zero]

private lemma phi3_cobarDiff2 {z : CobarTerm 2} (hz : z ∈ subCobar2 1) :
    phi3 (cobarDiff 2 z) = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨a, b, ha, hb, rfl⟩
    change phi3
      (((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1)) ⊗ₜ[ZMod 2] b : CobarTerm 3) +
        ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
          (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] milnorBarComul b) : CobarTerm 3)) = 0
    rw [map_add]
    have h1 : phi3 ((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1)) ⊗ₜ[ZMod 2] b) = 0 := by
      have hl : phi3 ((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1)) ⊗ₜ[ZMod 2] b) =
          phi2 (cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1)) * piH b := by
        dsimp only [phi3]
        erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      rw [hl, phi2_cobarDiff1 (Submodule.subset_span ⟨a, ha, rfl⟩), zero_mul]
    have h2 : phi3
        ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
          (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] milnorBarComul b)) = 0 := by
      have hlink : ∀ t : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal,
          phi3 ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
            (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] t)) = piH a * mulPiH t := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => rw [TensorProduct.tmul_zero, LinearEquiv.map_zero, map_zero, map_zero, mul_zero]
        | tmul c d => rw [TensorProduct.assoc_symm_tmul, phi3_tmul, mulPiH_tmul, mul_assoc]
        | add t₁ t₂ ih₁ ih₂ =>
          rw [TensorProduct.tmul_add, LinearEquiv.map_add, map_add, map_add, mul_add, ih₁, ih₂]
      rw [hlink, mul_piH_milnorBarComul_eq_zero hb, mul_zero]
    rw [h1, h2, add_zero]
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add, map_add, ihx, ihy, add_zero]
  | smul r x _ ihx => rw [map_smul, map_smul, ihx, smul_zero]

/-- Algebraic cancellation helper in any `ℤ₂`-module. -/
private lemma zmod2_cancel6 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (a₁ a₂ a₃ a₄ a₅ a₆ : M) :
    (a₁ + a₂) + (a₃ + a₂ + a₅ + a₄) + (a₁ + a₃ + a₄ + a₆) = a₅ + a₆ := by
  have h1 := add_self_zmod2 a₁
  have h2 := add_self_zmod2 a₂
  have h3 := add_self_zmod2 a₃
  have h4 := add_self_zmod2 a₄
  calc (a₁ + a₂) + (a₃ + a₂ + a₅ + a₄) + (a₁ + a₃ + a₄ + a₆)
      = (a₁ + a₁) + (a₂ + a₂) + (a₃ + a₃) + (a₄ + a₄) + (a₅ + a₆) := by abel
    _ = a₅ + a₆ := by rw [h1, h2, h3, h4]; simp

private lemma milnorComul_xi2PowTwo (i : ℕ) :
    milnorComul (xiSuccPowTwo 1 i).1 =
      (xiSuccPowTwo 1 i).1 ⊗ₜ[ZMod 2] 1 +
      (xiOnePowTwo (i + 1)).1 ⊗ₜ[ZMod 2] (xiOnePowTwo i).1 +
      1 ⊗ₜ[ZMod 2] (xiSuccPowTwo 1 i).1 := by
  change milnorComul (xi 2 ^ (2 ^ i)) = _
  rw [map_pow]
  have hxi2_eq : xi 2 = MvPolynomial.X (⟨2, by omega⟩ : ℕ+) := xi_pos (by omega)
  have hxi2 : milnorComul (xi 2) =
      xi 2 ⊗ₜ[ZMod 2] 1 + (xi 1 ^ 2) ⊗ₜ[ZMod 2] xi 1 + 1 ⊗ₜ[ZMod 2] xi 2 := by
    rw [hxi2_eq]
    simp only [milnorComul, MvPolynomial.aeval_X, PNat.mk_coe, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    simp [xi_zero, hxi2_eq]
  rw [hxi2, add_pow_two_pow_zmod2, add_pow_two_pow_zmod2,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, one_pow, ← pow_mul]
  have hexp : 2 * 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ, mul_comm]
  rw [hexp]; rfl

private lemma milnorBarComul_xi2PowTwo (i : ℕ) :
    milnorBarComul (xiSuccPowTwo 1 i) = xiOnePowTwo (i + 1) ⊗ₜ[ZMod 2] xiOnePowTwo i := by
  change (TensorProduct.map augProj augProj) (milnorComul (xiSuccPowTwo 1 i).1) = _
  rw [milnorComul_xi2PowTwo, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
    TensorProduct.map_tmul, augProj_one]
  simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add, add_zero]
  congr 1
  · exact augProj_subtype (xiOnePowTwo (i + 1))
  · exact augProj_subtype (xiOnePowTwo i)

private lemma milnorBarComul_augMul_xi2PowTwo (i k : ℕ) :
    milnorBarComul (augMul (xiOnePowTwo k) (xiSuccPowTwo 1 i)) =
      xiOnePowTwo k ⊗ₜ[ZMod 2] xiSuccPowTwo 1 i +
      xiSuccPowTwo 1 i ⊗ₜ[ZMod 2] xiOnePowTwo k +
      augMul (xiOnePowTwo k) (xiOnePowTwo (i + 1)) ⊗ₜ[ZMod 2] xiOnePowTwo i +
      xiOnePowTwo (i + 1) ⊗ₜ[ZMod 2] augMul (xiOnePowTwo k) (xiOnePowTwo i) := by
  change (TensorProduct.map augProj augProj)
    (milnorComul ((xiOnePowTwo k).1 * (xiSuccPowTwo 1 i).1)) = _
  rw [map_mul]
  have hx1k : milnorComul (xiOnePowTwo k).1 =
      (xiOnePowTwo k).1 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xiOnePowTwo k).1 := by
    change milnorComul (xi 1 ^ (2 ^ k)) = _
    rw [map_pow, milnorComul_xi_one, add_pow_two_pow_zmod2,
      Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]
    rfl
  rw [hx1k, milnorComul_xi2PowTwo i]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    map_add, TensorProduct.map_tmul, augProj_one, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, zero_add, add_zero]
  have hsub2 : augProj ((xiOnePowTwo k).1 * (xiOnePowTwo (i + 1)).1) =
      augMul (xiOnePowTwo k) (xiOnePowTwo (i + 1)) :=
    augProj_subtype (augMul (xiOnePowTwo k) (xiOnePowTwo (i + 1)))
  have hsub3 : augProj ((xiOnePowTwo k).1 * (xiOnePowTwo i).1) =
      augMul (xiOnePowTwo k) (xiOnePowTwo i) :=
    augProj_subtype (augMul (xiOnePowTwo k) (xiOnePowTwo i))
  rw [augProj_subtype, augProj_subtype, augProj_subtype, augProj_subtype, hsub2, hsub3]
  abel

private lemma assocSymm_tmul_add4 (u : CobarTerm 1) (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : milnorAugIdeal) :
    (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
      (u ⊗ₜ[ZMod 2] (a₁ ⊗ₜ[ZMod 2] b₁ + a₂ ⊗ₜ[ZMod 2] b₂ + a₃ ⊗ₜ[ZMod 2] b₃ + a₄ ⊗ₜ[ZMod 2] b₄)) =
    ((u ⊗ₜ[ZMod 2] a₁) ⊗ₜ[ZMod 2] b₁) + ((u ⊗ₜ[ZMod 2] a₂) ⊗ₜ[ZMod 2] b₂) +
    ((u ⊗ₜ[ZMod 2] a₃) ⊗ₜ[ZMod 2] b₃) + ((u ⊗ₜ[ZMod 2] a₄) ⊗ₜ[ZMod 2] b₄) := by
  let f := (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
  have hadd : ∀ x y : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal,
      f (u ⊗ₜ[ZMod 2] (x + y)) = f (u ⊗ₜ[ZMod 2] x) + f (u ⊗ₜ[ZMod 2] y) := by
    intro x y
    rw [TensorProduct.tmul_add, LinearMap.map_add]
  change f _ = _
  rw [hadd, hadd, hadd]
  dsimp only [f, LinearEquiv.coe_toLinearMap]
  rw [TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul,
    TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul]

/-- Explicit formula `f_{1,i} = h_{i+2} h_i² + h_{i+1}³`. -/
private lemma fCocycle_one (i : ℕ) :
    fCocycle 1 i = hTripleCocycle i i (i + 2) + hTripleCocycle (i + 1) (i + 1) (i + 1) := by
  let x2 : milnorAugIdeal := xiSuccPowTwo 1 i
  let y0 : milnorAugIdeal := xiOnePowTwo i
  let y1 : milnorAugIdeal := xiOnePowTwo (i + 1)
  let y2 : milnorAugIdeal := xiOnePowTwo (i + 2)
  have hbar_x2 : milnorBarComul x2 = y1 ⊗ₜ[ZMod 2] y0 := milnorBarComul_xi2PowTwo i
  have hbar_mul : ∀ k : ℕ,
      milnorBarComul (augMul (xiOnePowTwo k) x2) =
        xiOnePowTwo k ⊗ₜ[ZMod 2] x2 + x2 ⊗ₜ[ZMod 2] xiOnePowTwo k +
        augMul (xiOnePowTwo k) y1 ⊗ₜ[ZMod 2] y0 +
        y1 ⊗ₜ[ZMod 2] augMul (xiOnePowTwo k) y0 := milnorBarComul_augMul_xi2PowTwo i
  have hmul_y1_y1 : augMul y1 y1 = y2 := by
    apply Subtype.ext
    change xi 1 ^ (2 ^ (i + 1)) * xi 1 ^ (2 ^ (i + 1)) = xi 1 ^ (2 ^ (i + 2))
    rw [← pow_add, show 2 ^ (i + 1) + 2 ^ (i + 1) = 2 ^ (i + 2) by rw [pow_succ]; ring]
  have hmul_y0_y0 : augMul y0 y0 = y1 := by
    apply Subtype.ext
    change xi 1 ^ (2 ^ i) * xi 1 ^ (2 ^ i) = xi 1 ^ (2 ^ (i + 1))
    rw [← pow_add, show 2 ^ i + 2 ^ i = 2 ^ (i + 1) by rw [pow_succ]; ring]
  have hmul_comm : augMul y0 y1 = augMul y1 y0 := by
    apply Subtype.ext
    change y0.1 * y1.1 = y1.1 * y0.1
    exact mul_comm _ _
  have hw : fWitness 1 i =
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] x2) ⊗ₜ[ZMod 2] x2 : CobarTerm 2) +
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] augMul y1 x2) ⊗ₜ[ZMod 2] y0 : CobarTerm 2) +
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] y1) ⊗ₜ[ZMod 2] augMul y0 x2 : CobarTerm 2) := by
    simp only [fWitness, gCocycle_one, hPairCocycle, cobarCup1_21, cobarCup1Right,
      TensorProduct.lid_tmul, one_smul, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.flip_apply]
    abel
  unfold fCocycle
  rw [hw, map_add, map_add]
  have hd1_x2 : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] x2 : CobarTerm 1) =
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] y1) ⊗ₜ[ZMod 2] y0 : CobarTerm 2) := gCocycle_one i
  have hd1_y1 : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] y1 : CobarTerm 1) = 0 := by
    change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] y1 : CobarTerm 2) +
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul y1) : CobarTerm 2) = 0
    rw [milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero,
      TensorProduct.zero_tmul, add_zero]
  have hd1_y1x2 : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] augMul y1 x2 : CobarTerm 1) =
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] y1) ⊗ₜ[ZMod 2] x2 : CobarTerm 2) +
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] x2) ⊗ₜ[ZMod 2] y1 : CobarTerm 2) +
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] y2) ⊗ₜ[ZMod 2] y0 : CobarTerm 2) +
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] y1) ⊗ₜ[ZMod 2] augMul y1 y0 : CobarTerm 2) := by
    change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] augMul y1 x2 : CobarTerm 2) +
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (augMul y1 x2)) : CobarTerm 2) = _
    rw [TensorProduct.zero_tmul, zero_add, hbar_mul (i + 1), hmul_y1_y1]
    rw [TensorProduct.tmul_add, TensorProduct.tmul_add, TensorProduct.tmul_add,
      LinearEquiv.map_add, LinearEquiv.map_add, LinearEquiv.map_add,
      TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul,
      TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul]
  let T (a b c : milnorAugIdeal) : CobarTerm 3 :=
    ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c : CobarTerm 3)
  have ht1 : cobarDiff 2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] x2) ⊗ₜ[ZMod 2] x2 : CobarTerm 2) =
      T y1 y0 x2 + T x2 y1 y0 := by
    change ((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] x2 : CobarTerm 1)) ⊗ₜ[ZMod 2] x2 : CobarTerm 3) +
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] x2) ⊗ₜ[ZMod 2] milnorBarComul x2) : CobarTerm 3) = _
    rw [hd1_x2, hbar_x2, TensorProduct.assoc_symm_tmul]
  have ht2 : cobarDiff 2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] augMul y1 x2) ⊗ₜ[ZMod 2] y0 : CobarTerm 2) =
      T y1 x2 y0 + T x2 y1 y0 + T y2 y0 y0 + T y1 (augMul y1 y0) y0 := by
    change ((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] augMul y1 x2 : CobarTerm 1)) ⊗ₜ[ZMod 2] y0 : CobarTerm 3) +
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] augMul y1 x2) ⊗ₜ[ZMod 2] milnorBarComul y0) : CobarTerm 3) = _
    rw [hd1_y1x2, milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero,
      add_zero, TensorProduct.add_tmul, TensorProduct.add_tmul, TensorProduct.add_tmul]
  have ht3 : cobarDiff 2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] y1) ⊗ₜ[ZMod 2] augMul y0 x2 : CobarTerm 2) =
      T y1 y0 x2 + T y1 x2 y0 + T y1 (augMul y1 y0) y0 + T y1 y1 y1 := by
    let u1 : CobarTerm 1 := (1 : ZMod 2) ⊗ₜ[ZMod 2] y1
    change ((cobarDiff 1 u1) ⊗ₜ[ZMod 2] augMul y0 x2 : CobarTerm 3) +
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (u1 ⊗ₜ[ZMod 2] milnorBarComul (augMul y0 x2)) : CobarTerm 3) = _
    rw [hd1_y1, TensorProduct.zero_tmul, zero_add, hbar_mul i, hmul_comm, hmul_y0_y0]
    exact assocSymm_tmul_add4 u1 _ _ _ _ _ _ _ _
  rw [ht1, ht2, ht3]
  exact zmod2_cancel6 (T y1 y0 x2) (T x2 y1 y0) (T y1 x2 y0) (T y1 (augMul y1 y0) y0)
    (T y2 y0 y0) (T y1 y1 y1)

/-- Monomial exponent `e(x)` of `phi2 (adamsH2Cocycle 1 x)`. -/
private noncomputable def h2Mon (x : AdamsH2Idx) : ℕ →₀ ℕ :=
  match x with
  | .g i => Finsupp.single (i + 1) 1 + Finsupp.single i 1
  | .hh i j _ _ => Finsupp.single j 1 + Finsupp.single i 1

private lemma phi2_adamsH2Cocycle (x : AdamsH2Idx) :
    phi2 (adamsH2Cocycle 1 x) = MvPolynomial.monomial (h2Mon x) 1 := by
  cases x with
  | g i =>
    rw [adamsH2Cocycle, gCocycle_one, hPairCocycle, phi2_tmul, piH_xiOnePowTwo, piH_xiOnePowTwo]
    simp [h2Mon, MvPolynomial.X, MvPolynomial.monomial_mul]
  | hh i j hle hne =>
    rw [adamsH2Cocycle, hPairCocycle, phi2_tmul, piH_xiOnePowTwo, piH_xiOnePowTwo]
    simp [h2Mon, MvPolynomial.X, MvPolynomial.monomial_mul]

private lemma h2Mon_injective : Function.Injective h2Mon := by
  intro x₁ x₂ heq
  have hpair : ∀ (a b c d : ℕ), a ≤ b → c ≤ d →
      Finsupp.single b 1 + Finsupp.single a 1 = Finsupp.single d 1 + Finsupp.single c 1 →
      a = c ∧ b = d := by
    intro a b c d hab hcd h
    have heval := fun k => congrArg (fun f : ℕ →₀ ℕ => f k) h
    simp only [Finsupp.add_apply, Finsupp.single_apply] at heval
    have ha : a = c ∨ a = d := by
      have := heval a
      by_contra hnot; push_neg at hnot
      simp [Ne.symm hnot.1, Ne.symm hnot.2] at this
    have hb : b = c ∨ b = d := by
      have := heval b
      by_contra hnot; push_neg at hnot
      simp [Ne.symm hnot.1, Ne.symm hnot.2] at this
    have hc : c = a ∨ c = b := by
      have := heval c
      by_contra hnot; push_neg at hnot
      simp [Ne.symm hnot.1, Ne.symm hnot.2] at this
    have hd : d = a ∨ d = b := by
      have := heval d
      by_contra hnot; push_neg at hnot
      have h0 : (0 : ℕ) = 1 + if c = d then 1 else 0 := by
        simpa [Ne.symm hnot.1, Ne.symm hnot.2] using this
      omega
    omega
  cases x₁ with
  | g i₁ =>
    cases x₂ with
    | g i₂ =>
      have ⟨h1, _⟩ := hpair i₁ (i₁ + 1) i₂ (i₂ + 1) (by omega) (by omega) heq
      rw [h1]
    | hh i₂ j₂ hle₂ hne₂ =>
      have ⟨h1, h2⟩ := hpair i₁ (i₁ + 1) i₂ j₂ (by omega) hle₂ heq
      omega
  | hh i₁ j₁ hle₁ hne₁ =>
    cases x₂ with
    | g i₂ =>
      have ⟨h1, h2⟩ := hpair i₁ j₁ i₂ (i₂ + 1) hle₁ (by omega) heq
      omega
    | hh i₂ j₂ hle₂ hne₂ =>
      have ⟨h1, h2⟩ := hpair i₁ j₁ i₂ j₂ hle₁ hle₂ heq
      subst h1; subst h2; rfl

/-- Proof of `h2_indep` for `Q₁`. -/
private theorem base_q1_h2_indep :
    ∀ s : Finset AdamsH2Idx, s.Nonempty →
      (∑ x ∈ s, adamsH2Cocycle 1 x) ∉ (cobarDiff 1) '' (subCobar1 1 : Set (CobarTerm 1)) := by
  intro s hs hmem
  rcases hmem with ⟨u, hu, heq⟩
  have hphi := congrArg phi2 heq
  rw [phi2_cobarDiff1 hu, map_sum] at hphi
  rcases hs with ⟨x₀, hx₀⟩
  have hc := congrArg (MvPolynomial.coeff (h2Mon x₀)) hphi
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
  have hsum : ∑ x ∈ s, MvPolynomial.coeff (h2Mon x₀) (phi2 (adamsH2Cocycle 1 x)) = 1 := by
    rw [Finset.sum_eq_single x₀]
    · rw [phi2_adamsH2Cocycle, MvPolynomial.coeff_monomial, if_pos rfl]
    · intro x _ hxne
      rw [phi2_adamsH2Cocycle, MvPolynomial.coeff_monomial,
        if_neg (fun h => hxne (h2Mon_injective h))]
    · intro hnot; exact absurd hx₀ hnot
  rw [hsum] at hc
  exact zero_ne_one hc

/-- Monomial helpers for `h3_indep`. -/
private noncomputable def mon3 (a b c : ℕ) : ℕ →₀ ℕ :=
  Finsupp.single c 1 + Finsupp.single b 1 + Finsupp.single a 1

private lemma phi3_hTripleCocycle (a b c : ℕ) :
    phi3 (hTripleCocycle a b c) = MvPolynomial.monomial (mon3 a b c) 1 := by
  rw [hTripleCocycle, phi3_tmul, piH_xiOnePowTwo, piH_xiOnePowTwo, piH_xiOnePowTwo]
  simp [mon3, MvPolynomial.X, MvPolynomial.monomial_mul]

private lemma phi3_gHCocycle (j i : ℕ) :
    phi3 (gHCocycle 1 j i) = MvPolynomial.monomial (mon3 i j (j + 1)) 1 := by
  have h : gHCocycle 1 j i = hTripleCocycle i j (j + 1) := by
    dsimp only [gHCocycle, hTripleCocycle, cobarMul]
    rw [gCocycle_one, hPairCocycle]
    erw [TensorProduct.map_tmul]
    simp
  rw [h, phi3_hTripleCocycle]

private lemma phi3_fCocycle (i : ℕ) :
    phi3 (fCocycle 1 i) =
      MvPolynomial.monomial (mon3 i i (i + 2)) 1 +
      MvPolynomial.monomial (mon3 (i + 1) (i + 1) (i + 1)) 1 := by
  rw [fCocycle_one, map_add, phi3_hTripleCocycle, phi3_hTripleCocycle]

private lemma mon3_eval (a b c k : ℕ) :
    mon3 a b c k = (if c = k then 1 else 0) + (if b = k then 1 else 0) + (if a = k then 1 else 0) := by
  simp [mon3, Finsupp.single_apply]

/-- Fast membership criterion: `k ∈ {a, b, c} ↔ 0 < mon3 a b c k`. -/
private lemma mon3_pos_iff (a b c k : ℕ) :
    0 < mon3 a b c k ↔ k = a ∨ k = b ∨ k = c := by
  rw [mon3_eval]
  by_cases hc : c = k <;> by_cases hb : b = k <;> by_cases ha : a = k <;> (simp_all; try omega)

private lemma mon3_mem_of_eq {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h : mon3 a₁ b₁ c₁ = mon3 a₂ b₂ c₂) (k : ℕ) :
    (k = a₁ ∨ k = b₁ ∨ k = c₁) ↔ (k = a₂ ∨ k = b₂ ∨ k = c₂) := by
  rw [← mon3_pos_iff, ← mon3_pos_iff, h]

/-- Sum of elements of a triple equals sum of `mon3` values (via `Finsupp.sum`). -/
private lemma mon3_weighted_sum (a b c : ℕ) :
    (mon3 a b c).sum (fun k v => v * k) = c + b + a := by
  unfold mon3
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring),
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
  simp

/-- Uniqueness of sorted triples from `mon3`. -/
private lemma mon3_sorted_eq {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h1a : a₁ ≤ b₁) (h1b : b₁ ≤ c₁) (h2a : a₂ ≤ b₂) (h2b : b₂ ≤ c₂)
    (heq : mon3 a₁ b₁ c₁ = mon3 a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have ha1 := (mon3_mem_of_eq heq a₁).mp (Or.inl rfl)
  have hc1 := (mon3_mem_of_eq heq c₁).mp (Or.inr (Or.inr rfl))
  have ha2 := (mon3_mem_of_eq heq a₂).mpr (Or.inl rfl)
  have hc2 := (mon3_mem_of_eq heq c₂).mpr (Or.inr (Or.inr rfl))
  have hsum : c₁ + b₁ + a₁ = c₂ + b₂ + a₂ := by
    rw [← mon3_weighted_sum, ← mon3_weighted_sum, heq]
  omega

/-- `mon3 i i (i + 2)` cannot equal `mon3 i' j (j + 1)`. -/
private lemma mon3_f_ne_gh (i j i' : ℕ) :
    mon3 i i (i + 2) ≠ mon3 i' j (j + 1) := by
  intro h
  have hj := (mon3_mem_of_eq h j).mpr (Or.inr (Or.inl rfl))
  have hj1 := (mon3_mem_of_eq h (j + 1)).mpr (Or.inr (Or.inr rfl))
  omega

/-- `mon3 i i (i + 2)` cannot equal `mon3 (i' + 1) (i' + 1) (i' + 1)`. -/
private lemma mon3_f_ne_cube (i i' : ℕ) :
    mon3 i i (i + 2) ≠ mon3 (i' + 1) (i' + 1) (i' + 1) := by
  intro h
  have h1 := (mon3_mem_of_eq h i).mp (Or.inl rfl)
  have h2 := (mon3_mem_of_eq h (i + 2)).mp (Or.inr (Or.inr rfl))
  omega

/-- `mon3 i₁ i₁ (i₁ + 2) = mon3 i₂ i₂ (i₂ + 2) → i₁ = i₂`. -/
private lemma mon3_f_inj {i₁ i₂ : ℕ}
    (h : mon3 i₁ i₁ (i₁ + 2) = mon3 i₂ i₂ (i₂ + 2)) : i₁ = i₂ :=
  (mon3_sorted_eq (le_refl _) (by omega) (le_refl _) (by omega) h).1

/-- `mon3 i i (i + 2)` cannot equal `mon3 t.1.1 t.1.2.1 t.1.2.2` for `t : TripleIdx`. -/
private lemma mon3_f_ne_triple (i : ℕ) (t : TripleIdx) :
    mon3 i i (i + 2) ≠ mon3 t.1.1 t.1.2.1 t.1.2.2 := by
  intro h
  rcases t with ⟨⟨a, b, c⟩, h1, h2, _, _, hno, _⟩
  dsimp only at h h1 h2 hno
  have ⟨ha, hb, hc⟩ := mon3_sorted_eq (le_refl i) (by omega) h1 h2 h
  exact hno ⟨by omega, by omega⟩

/-- `mon3 i j (j + 1)` cannot equal `mon3 t.1.1 t.1.2.1 t.1.2.2` for `t : TripleIdx`. -/
private lemma mon3_gh_ne_triple (j i : ℕ) (t : TripleIdx) :
    mon3 i j (j + 1) ≠ mon3 t.1.1 t.1.2.1 t.1.2.2 := by
  intro h
  rcases t with ⟨⟨a, b, c⟩, h1, h2, hne1, hne2, _, _⟩
  dsimp only at h h1 h2 hne1 hne2
  have hj := (mon3_mem_of_eq h j).mp (Or.inr (Or.inl rfl))
  have hj1 := (mon3_mem_of_eq h (j + 1)).mp (Or.inr (Or.inr rfl))
  omega

/-- Injectivity of `mon3 i j (j + 1)` on pairs `(j, i)` with `j ≠ i + 1`. -/
private lemma mon3_gh_inj {j₁ i₁ j₂ i₂ : ℕ} (h1 : j₁ ≠ i₁ + 1) (h2 : j₂ ≠ i₂ + 1)
    (heq : mon3 i₁ j₁ (j₁ + 1) = mon3 i₂ j₂ (j₂ + 1)) :
    j₁ = j₂ ∧ i₁ = i₂ := by
  have hsum : (j₁ + 1) + j₁ + i₁ = (j₂ + 1) + j₂ + i₂ := by
    rw [← mon3_weighted_sum, ← mon3_weighted_sum, heq]
  have hj1 := (mon3_mem_of_eq heq j₁).mp (Or.inr (Or.inl rfl))
  have hj1' := (mon3_mem_of_eq heq (j₁ + 1)).mp (Or.inr (Or.inr rfl))
  have hj2 := (mon3_mem_of_eq heq j₂).mpr (Or.inr (Or.inl rfl))
  have hj2' := (mon3_mem_of_eq heq (j₂ + 1)).mpr (Or.inr (Or.inr rfl))
  omega

/-- Proof of `h3_indep` for `Q₁`. -/
private theorem base_q1_h3_indep :
    ∀ s : Finset AdamsH3Idx, s.Nonempty →
      (∑ x ∈ s, adamsH3Cocycle 1 x) ∉ (cobarDiff 2) '' (subCobar2 1 : Set (CobarTerm 2)) := by
  intro s hs hmem
  rcases hmem with ⟨z, hz, heq⟩
  have hphi := congrArg phi3 heq
  rw [phi3_cobarDiff2 hz, map_sum] at hphi
  have hno_f : ∀ i : ℕ, AdamsH3Idx.f i ∉ s := by
    intro i hfi
    have hc := congrArg (MvPolynomial.coeff (mon3 i i (i + 2))) hphi
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
    have hsum : ∑ x ∈ s, MvPolynomial.coeff (mon3 i i (i + 2)) (phi3 (adamsH3Cocycle 1 x)) = 1 := by
      rw [Finset.sum_eq_single (AdamsH3Idx.f i)]
      · rw [adamsH3Cocycle, phi3_fCocycle, MvPolynomial.coeff_add,
          MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, if_pos rfl,
          if_neg (Ne.symm (mon3_f_ne_cube i i)), add_zero]
      · intro x _ hxne
        cases x with
        | f i' =>
          have hine : i' ≠ i := fun h => hxne (by rw [h])
          rw [adamsH3Cocycle, phi3_fCocycle, MvPolynomial.coeff_add,
            MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
            if_neg (fun h => hine (mon3_f_inj h)),
            if_neg (Ne.symm (mon3_f_ne_cube i i')), add_zero]
        | gh j' i' _ =>
          rw [adamsH3Cocycle, phi3_gHCocycle, MvPolynomial.coeff_monomial,
            if_neg (Ne.symm (mon3_f_ne_gh i j' i'))]
        | triple t =>
          rw [adamsH3Cocycle, phi3_hTripleCocycle, MvPolynomial.coeff_monomial,
            if_neg (Ne.symm (mon3_f_ne_triple i t))]
      · intro hnot; exact absurd hfi hnot
    rw [hsum] at hc
    exact zero_ne_one hc
  rcases hs with ⟨x₀, hx₀⟩
  cases x₀ with
  | f i => exact hno_f i hx₀
  | gh j₀ i₀ hne₀ =>
    have hc := congrArg (MvPolynomial.coeff (mon3 i₀ j₀ (j₀ + 1))) hphi
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
    have hsum : ∑ x ∈ s, MvPolynomial.coeff (mon3 i₀ j₀ (j₀ + 1)) (phi3 (adamsH3Cocycle 1 x)) = 1 := by
      rw [Finset.sum_eq_single (AdamsH3Idx.gh j₀ i₀ hne₀)]
      · rw [adamsH3Cocycle, phi3_gHCocycle, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro x hx hxne
        cases x with
        | f i' => exact absurd hx (hno_f i')
        | gh j' i' hne' =>
          rw [adamsH3Cocycle, phi3_gHCocycle, MvPolynomial.coeff_monomial, if_neg]
          intro h
          have ⟨hj, hi⟩ := mon3_gh_inj hne' hne₀ h
          subst hj; subst hi; exact hxne rfl
        | triple t =>
          rw [adamsH3Cocycle, phi3_hTripleCocycle, MvPolynomial.coeff_monomial,
            if_neg (Ne.symm (mon3_gh_ne_triple j₀ i₀ t))]
      · intro hnot; exact absurd hx₀ hnot
    rw [hsum] at hc
    exact zero_ne_one hc
  | triple t₀ =>
    have hc := congrArg (MvPolynomial.coeff (mon3 t₀.1.1 t₀.1.2.1 t₀.1.2.2)) hphi
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
    have hsum : ∑ x ∈ s, MvPolynomial.coeff (mon3 t₀.1.1 t₀.1.2.1 t₀.1.2.2)
        (phi3 (adamsH3Cocycle 1 x)) = 1 := by
      rw [Finset.sum_eq_single (AdamsH3Idx.triple t₀)]
      · rw [adamsH3Cocycle, phi3_hTripleCocycle, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro x hx hxne
        cases x with
        | f i' => exact absurd hx (hno_f i')
        | gh j' i' _ =>
          rw [adamsH3Cocycle, phi3_gHCocycle, MvPolynomial.coeff_monomial,
            if_neg (mon3_gh_ne_triple j' i' t₀)]
        | triple t =>
          rw [adamsH3Cocycle, phi3_hTripleCocycle, MvPolynomial.coeff_monomial, if_neg]
          intro h
          have ⟨ha, hb, hc'⟩ := mon3_sorted_eq t.2.1 t.2.2.1 t₀.2.1 t₀.2.2.1 h
          apply hxne
          congr 1
          apply Subtype.ext
          exact Prod.ext ha (Prod.ext hb hc')
      · intro hnot; exact absurd hx₀ hnot
    rw [hsum] at hc
    exact zero_ne_one hc

/-- Base case `n = 1` of Adams (1960), §2.5 (Lemmas 2.5.3 and 2.5.6 for `Q₁`). -/
theorem theorem_base_q1 : AdamsQnInvariant 1 where
  h1_span := base_q1_h1_span
  h2_span := base_q1_h2_span
  h2_indep := base_q1_h2_indep
  h3_indep := base_q1_h3_indep

end HopfInvariantOne.Impl.ExtCobar.SubCobarBaseQ1
