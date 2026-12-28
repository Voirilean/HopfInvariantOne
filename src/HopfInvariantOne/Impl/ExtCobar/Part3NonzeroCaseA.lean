import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.TripleIndex

/-!
# Nonvanishing of `h_k h_i^2` in `H^3(A)` for `j = i` (`M2E3A`)

Proves `HopfInvariantOne.Impl.ExtCobar.Part3NonzeroCaseA.theorem_caseA`:
for every admissible triple `t = (i, j, k)` with `j = i` (so either `k = i` or `k ≥ i + 3`),
the triple product `h_k h_i^2 = [ξ₁^{2^k} | ξ₁^{2^i} | ξ₁^{2^i}]` is nonzero in `H^3(A)`
(Adams 1960, Theorem 2.5.1(3), p. 45).
-/

namespace HopfInvariantOne.Impl.ExtCobar.Part3NonzeroCaseA

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.TripleIndex

/-! ### Section 1: Characteristic-2 Helpers, Binary Popcount, and May Weight -/

private lemma add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : ZMod 2) • x = 0 := by rw [h2z, zero_smul]
  rwa [two_smul] at h2

private lemma sub_eq_add_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  have hneg : -y = y := (eq_neg_of_add_eq_zero_left (add_self_zmod2 y)).symm
  rw [sub_eq_add_neg, hneg]

private lemma zmod2_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  rcases c with ⟨v, hv⟩
  match v with
  | 0 => exact absurd rfl hc
  | 1 => rfl

private lemma add_sq_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (x y : R) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : R) = 0 := by
    calc (2 : R) = algebraMap (ZMod 2) R 2 := by rw [map_ofNat]
      _ = algebraMap (ZMod 2) R 0 := by rw [h2z]
      _ = 0 := map_zero _
  calc (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
    _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, add_zero]

private lemma add_pow_two_pow_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (x y : R) : ∀ m : ℕ, (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, pow_mul, add_pow_two_pow_zmod2 x y m, add_sq_zmod2, ← pow_mul, ← pow_mul]

private lemma sum_pow_two_pow_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R] {ι : Type*}
    (s : Finset ι) (f : ι → R) (m : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ m) = ∑ i ∈ s, (f i) ^ (2 ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [zero_pow (pow_ne_zero m (by decide : (2 : ℕ) ≠ 0))]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_two_pow_zmod2, ih]

/-- Binary popcount (number of 1-bits in the base-2 expansion of `n`). -/
private def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcount ((n + 1) / 2)

private lemma popcount_zero : popcount 0 = 0 := by
  rw [popcount]

private lemma popcount_eq (n : ℕ) : popcount n = n % 2 + popcount (n / 2) := by
  cases n with
  | zero => simp [popcount_zero]
  | succ k => rw [popcount]

private lemma popcount_two_mul (n : ℕ) : popcount (2 * n) = popcount n := by
  rw [popcount_eq]
  have h1 : (2 * n) % 2 = 0 := Nat.mul_mod_right 2 n
  have h2 : (2 * n) / 2 = n := Nat.mul_div_right n (by omega)
  rw [h1, h2, zero_add]

private lemma popcount_two_pow (s : ℕ) : popcount (2 ^ s) = 1 := by
  induction s with
  | zero =>
    rw [pow_zero, popcount_eq]
    simp [popcount_zero]
  | succ s ih =>
    rw [Nat.pow_succ, Nat.mul_comm, popcount_two_mul, ih]

private lemma popcount_succ_le (n : ℕ) : popcount (n + 1) ≤ popcount n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hpar : n % 2 = 0
    · have h1 : (n + 1) % 2 = 1 := by omega
      have h2 : (n + 1) / 2 = n / 2 := by omega
      rw [popcount_eq (n + 1), popcount_eq n, h1, h2, hpar]
      omega
    · have hpar1 : n % 2 = 1 := by omega
      have h1 : (n + 1) % 2 = 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
      have hlt : n / 2 < n := by omega
      have hrec := ih (n / 2) hlt
      rw [popcount_eq (n + 1), popcount_eq n, h1, h2, hpar1]
      omega

private lemma popcount_add_le (a b : ℕ) : popcount (a + b) ≤ popcount a + popcount b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · subst ha; simp [popcount_zero]
    · have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)
      rw [popcount_eq (a + b), popcount_eq a, popcount_eq b]
      by_cases hcarry : a % 2 = 1 ∧ b % 2 = 1
      · rcases hcarry with ⟨ha1, hb1⟩
        have hmod : (a + b) % 2 = 0 := by omega
        have hdiv : (a + b) / 2 = a / 2 + b / 2 + 1 := by omega
        rw [hmod, hdiv, ha1, hb1]
        have h1 := popcount_succ_le (a / 2 + b / 2)
        have h2 := ih (a / 2) hlt (b / 2)
        omega
      · have hmod : (a + b) % 2 = a % 2 + b % 2 := by omega
        have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
        rw [hmod, hdiv]
        have h2 := ih (a / 2) hlt (b / 2)
        omega

private lemma popcount_add_eq_iff (a b : ℕ) :
    popcount (a + b) = popcount a + popcount b ↔
      ∀ s : ℕ, ¬ (a.testBit s = true ∧ b.testBit s = true) := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · subst ha
      simp [popcount_zero]
    · have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)
      have hbit0_a : a.testBit 0 = decide (a % 2 = 1) := by
        cases Nat.mod_two_eq_zero_or_one a with
        | inl h => simp [Nat.testBit_zero, h]
        | inr h => simp [Nat.testBit_zero, h]
      have hbit0_b : b.testBit 0 = decide (b % 2 = 1) := by
        cases Nat.mod_two_eq_zero_or_one b with
        | inl h => simp [Nat.testBit_zero, h]
        | inr h => simp [Nat.testBit_zero, h]
      by_cases hcarry : a % 2 = 1 ∧ b % 2 = 1
      · rcases hcarry with ⟨ha1, hb1⟩
        have hmod : (a + b) % 2 = 0 := by omega
        have hdiv : (a + b) / 2 = a / 2 + b / 2 + 1 := by omega
        have hstrict : popcount (a + b) < popcount a + popcount b := by
          rw [popcount_eq (a + b), popcount_eq a, popcount_eq b, hmod, hdiv, ha1, hb1]
          have h1 := popcount_succ_le (a / 2 + b / 2)
          have h2 := popcount_add_le (a / 2) (b / 2)
          omega
        constructor
        · intro heq; omega
        · intro hall
          exfalso
          have h0 := hall 0
          rw [hbit0_a, hbit0_b, ha1, hb1] at h0
          exact h0 ⟨rfl, rfl⟩
      · have hmod : (a + b) % 2 = a % 2 + b % 2 := by omega
        have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
        rw [popcount_eq (a + b), popcount_eq a, popcount_eq b, hmod, hdiv]
        have hiff := ih (a / 2) hlt (b / 2)
        constructor
        · intro heq s
          cases s with
          | zero =>
            rw [hbit0_a, hbit0_b]
            simp [hcarry]
          | succ s' =>
            rw [Nat.testBit_succ, Nat.testBit_succ]
            exact hiff.mp (by omega) s'
        · intro hall
          have hdiv_eq : popcount (a / 2 + b / 2) = popcount (a / 2) + popcount (b / 2) := by
            apply hiff.mpr
            intro s'
            have h := hall (s' + 1)
            rwa [Nat.testBit_succ, Nat.testBit_succ] at h
          omega

/-- Set of active bit indices `s` of a natural number `n`. -/
private def natBits (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun s => n.testBit s)

private lemma mem_natBits {n s : ℕ} : s ∈ natBits n ↔ n.testBit s = true := by
  simp only [natBits, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  have hlt : 2 ^ s ≤ n := by
    by_contra hge
    push_neg at hge
    have h0 : n / 2 ^ s = 0 := Nat.div_eq_of_lt hge
    have hfalse : n.testBit s = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, h0]
      rfl
    rw [hfalse] at h
    exact Bool.false_ne_true h
  have hpow : s < 2 ^ s := Nat.lt_two_pow_self
  omega

private lemma natBits_zero : natBits 0 = ∅ := by
  ext s; simp [mem_natBits]

private lemma card_natBits (n : ℕ) : (natBits n).card = popcount n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn; simp [natBits_zero, popcount_zero]
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
      have hcard_div := ih (n / 2) hlt
      have hbi : (natBits (n / 2)).image Nat.succ = (natBits n).erase 0 := by
        ext s
        simp only [Finset.mem_image, mem_natBits, Finset.mem_erase]
        cases s with
        | zero => simp
        | succ s' =>
          simp only [Nat.succ.injEq, exists_eq_right, Nat.testBit_succ, Nat.succ_ne_zero,
            ne_eq, not_false_eq_true, true_and]
      have hcard_er : ((natBits n).erase 0).card = (natBits (n / 2)).card := by
        rw [← hbi, Finset.card_image_of_injective _ Nat.succ_injective]
      rw [popcount_eq, ← hcard_div, ← hcard_er]
      by_cases h0 : 0 ∈ natBits n
      · have hmod : n % 2 = 1 := by
          rw [mem_natBits, Nat.testBit_zero] at h0
          cases Nat.mod_two_eq_zero_or_one n with
          | inl h => simp [h] at h0
          | inr h => exact h
        rw [hmod, Finset.card_erase_of_mem h0]
        have hpos : 0 < (natBits n).card := Finset.card_pos.mpr ⟨0, h0⟩
        omega
      · have hmod : n % 2 = 0 := by
          rw [mem_natBits, Nat.testBit_zero] at h0
          cases Nat.mod_two_eq_zero_or_one n with
          | inl h => exact h
          | inr h => simp [h] at h0
        rw [hmod, Finset.erase_eq_of_not_mem h0, zero_add]

private lemma sum_two_pow_natBits (n : ℕ) : ∑ s ∈ natBits n, 2 ^ s = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn; simp [natBits_zero]
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
      have hsum_div := ih (n / 2) hlt
      have hbi : (natBits (n / 2)).image Nat.succ = (natBits n).erase 0 := by
        ext s
        simp only [Finset.mem_image, mem_natBits, Finset.mem_erase]
        cases s with
        | zero => simp
        | succ s' =>
          simp only [Nat.succ.injEq, exists_eq_right, Nat.testBit_succ, Nat.succ_ne_zero,
            ne_eq, not_false_eq_true, true_and]
      have hsum_er : ∑ s ∈ (natBits n).erase 0, 2 ^ s = 2 * (n / 2) := by
        rw [← hbi, Finset.sum_image (fun _ _ _ _ h => Nat.succ_injective h)]
        calc ∑ s ∈ natBits (n / 2), 2 ^ (s + 1)
            = ∑ s ∈ natBits (n / 2), 2 * 2 ^ s := by
                apply Finset.sum_congr rfl; intro s _; rw [Nat.pow_succ, Nat.mul_comm]
          _ = 2 * ∑ s ∈ natBits (n / 2), 2 ^ s := (Finset.mul_sum _ _ _).symm
          _ = 2 * (n / 2) := by rw [hsum_div]
      by_cases h0 : 0 ∈ natBits n
      · have hmod : n % 2 = 1 := by
          rw [mem_natBits, Nat.testBit_zero] at h0
          cases Nat.mod_two_eq_zero_or_one n with
          | inl h => simp [h] at h0
          | inr h => exact h
        rw [← Finset.add_sum_erase _ _ h0, hsum_er]
        simp only [pow_zero]; omega
      · have hmod : n % 2 = 0 := by
          rw [mem_natBits, Nat.testBit_zero] at h0
          cases Nat.mod_two_eq_zero_or_one n with
          | inl h => exact h
          | inr h => simp [h] at h0
        rw [← Finset.erase_eq_of_not_mem h0, hsum_er]
        omega

private lemma testBit_add_of_disjoint {a b : ℕ}
    (h : ∀ s : ℕ, ¬ (a.testBit s = true ∧ b.testBit s = true)) :
    ∀ s : ℕ, (a + b).testBit s = (a.testBit s || b.testBit s) := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · subst ha; intro s; simp
    · have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)
      have h0 : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
        intro ⟨ha1, hb1⟩
        have ht := h 0
        rw [Nat.testBit_zero, Nat.testBit_zero] at ht
        simp [ha1, hb1] at ht
      have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
      have hmod : (a + b) % 2 = a % 2 + b % 2 := by omega
      intro s
      cases s with
      | zero =>
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, hmod]
        rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
        · simp [ha0, hb0]
        · simp [ha0, hb1]
        · simp [ha1, hb0]
        · exact absurd ⟨ha1, hb1⟩ h0
      | succ s' =>
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv]
        apply ih (a / 2) hlt
        intro k ⟨hk1, hk2⟩
        have := h (k + 1)
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        exact this ⟨hk1, hk2⟩

private lemma natBits_add_of_disjoint {a b : ℕ} (h : Disjoint (natBits a) (natBits b)) :
    natBits (a + b) = natBits a ∪ natBits b := by
  ext s
  simp only [mem_natBits, Finset.mem_union]
  have hdisj : ∀ k : ℕ, ¬ (a.testBit k = true ∧ b.testBit k = true) := by
    intro k ⟨h1, h2⟩
    exact Finset.disjoint_left.mp h (mem_natBits.mpr h1) (mem_natBits.mpr h2)
  rw [testBit_add_of_disjoint hdisj s, Bool.or_eq_true]

/-- May weight of a monomial `e : ℕ+ →₀ ℕ`: `∑_r (2r - 1) · popcount(e r)`. -/
private def mayWt (e : ℕ+ →₀ ℕ) : ℕ :=
  e.sum (fun r k => (2 * (r : ℕ) - 1) * popcount k)

private lemma mayWt_zero : mayWt 0 = 0 := by
  simp [mayWt]

private lemma mayWt_single (r : ℕ+) (k : ℕ) :
    mayWt (Finsupp.single r k) = (2 * (r : ℕ) - 1) * popcount k := by
  unfold mayWt
  rw [Finsupp.sum_single_index]
  simp [popcount_zero]

private lemma mayWt_single_two_pow (r : ℕ+) (s : ℕ) :
    mayWt (Finsupp.single r (2 ^ s)) = 2 * (r : ℕ) - 1 := by
  rw [mayWt_single, popcount_two_pow, mul_one]

/-- The finite set of generator-bits `(r, s) ∈ ℕ+ × ℕ` present in monomial `e`. -/
private def monBitSet (e : ℕ+ →₀ ℕ) : Finset (ℕ+ × ℕ) :=
  e.support.biUnion (fun r => (natBits (e r)).map ⟨fun s => (r, s), fun _ _ h => (Prod.mk.inj h).2⟩)

private lemma mem_monBitSet {e : ℕ+ →₀ ℕ} {p : ℕ+ × ℕ} :
    p ∈ monBitSet e ↔ (e p.1).testBit p.2 = true := by
  simp only [monBitSet, Finset.mem_biUnion, Finsupp.mem_support_iff, Finset.mem_map,
    Function.Embedding.coeFn_mk, mem_natBits]
  constructor
  · rintro ⟨r, _, s, hs, hEq⟩
    cases hEq
    exact hs
  · intro h
    refine ⟨p.1, ?_, p.2, h, rfl⟩
    intro h0
    rw [h0] at h
    simp at h

private lemma monBitSet_zero : monBitSet 0 = ∅ := by
  ext p; simp [mem_monBitSet]

private lemma monBitSet_single_two_pow (r : ℕ+) (s : ℕ) :
    monBitSet (Finsupp.single r (2 ^ s)) = {(r, s)} := by
  ext ⟨r', s'⟩
  simp only [mem_monBitSet, Finset.mem_singleton, Prod.mk.injEq]
  by_cases hr : r' = r
  · subst hr
    simp only [Finsupp.single_eq_same, Nat.testBit_two_pow, decide_eq_true_eq, true_and]
    exact eq_comm
  · simp [Finsupp.single_eq_of_ne (Ne.symm hr), hr]

private lemma monBitSet_eq_empty_iff (e : ℕ+ →₀ ℕ) : monBitSet e = ∅ ↔ e = 0 := by
  constructor
  · intro h
    ext r
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    apply Nat.eq_of_testBit_eq
    intro s
    rw [Nat.zero_testBit]
    by_contra ht
    have ht' : (e r).testBit s = true := by cases hval : (e r).testBit s <;> simp_all
    have hmem : (r, s) ∈ monBitSet e := mem_monBitSet.mpr ht'
    rw [h] at hmem
    exact Finset.not_mem_empty _ hmem
  · rintro rfl; exact monBitSet_zero

private lemma mayWt_eq_sum_monBitSet (e : ℕ+ →₀ ℕ) :
    mayWt e = ∑ p ∈ monBitSet e, (2 * (p.1 : ℕ) - 1) := by
  unfold mayWt monBitSet
  rw [Finsupp.sum, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Finset.sum_const, smul_eq_mul, card_natBits, mul_comm]
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

private lemma mayWt_add_le (e₁ e₂ : ℕ+ →₀ ℕ) : mayWt (e₁ + e₂) ≤ mayWt e₁ + mayWt e₂ := by
  classical
  let U : Finset ℕ+ := e₁.support ∪ e₂.support
  have hsum : ∀ f : ℕ+ →₀ ℕ, f.support ⊆ U →
      mayWt f = ∑ r ∈ U, (2 * (r : ℕ) - 1) * popcount (f r) := by
    intro f hf
    unfold mayWt
    rw [Finsupp.sum]
    apply Finset.sum_subset hf
    intro r _ hr
    rw [Finsupp.not_mem_support_iff.mp hr, popcount_zero, mul_zero]
  rw [hsum (e₁ + e₂) (Finsupp.support_add),
      hsum e₁ Finset.subset_union_left,
      hsum e₂ Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  rw [Finsupp.add_apply, ← mul_add]
  exact Nat.mul_le_mul_left _ (popcount_add_le (e₁ r) (e₂ r))

private lemma mayWt_add_eq_iff (e₁ e₂ : ℕ+ →₀ ℕ) :
    mayWt (e₁ + e₂) = mayWt e₁ + mayWt e₂ ↔ Disjoint (monBitSet e₁) (monBitSet e₂) := by
  classical
  let U : Finset ℕ+ := e₁.support ∪ e₂.support
  have hsum : ∀ f : ℕ+ →₀ ℕ, f.support ⊆ U →
      mayWt f = ∑ r ∈ U, (2 * (r : ℕ) - 1) * popcount (f r) := by
    intro f hf
    unfold mayWt
    rw [Finsupp.sum]
    apply Finset.sum_subset hf
    intro r _ hr
    rw [Finsupp.not_mem_support_iff.mp hr, popcount_zero, mul_zero]
  rw [hsum (e₁ + e₂) (Finsupp.support_add),
      hsum e₁ Finset.subset_union_left,
      hsum e₂ Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  constructor
  · intro heq
    have hpt : ∀ r ∈ U, (2 * (r : ℕ) - 1) * popcount (e₁ r + e₂ r) =
        (2 * (r : ℕ) - 1) * popcount (e₁ r) + (2 * (r : ℕ) - 1) * popcount (e₂ r) := by
      have hle : ∀ r ∈ U, (2 * (r : ℕ) - 1) * popcount (e₁ r + e₂ r) ≤
          (2 * (r : ℕ) - 1) * popcount (e₁ r) + (2 * (r : ℕ) - 1) * popcount (e₂ r) := by
        intro r _
        rw [← mul_add]
        exact Nat.mul_le_mul_left _ (popcount_add_le (e₁ r) (e₂ r))
      exact (Finset.sum_eq_sum_iff_of_le hle).mp (by simpa [Finsupp.add_apply] using heq)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [mem_monBitSet] at hp₁ hp₂
    have hrU : p.1 ∈ U := by
      apply Finset.mem_union_left
      rw [Finsupp.mem_support_iff]
      intro h0; rw [h0] at hp₁; simp at hp₁
    have hpeq := hpt p.1 hrU
    have hpos : 0 < 2 * (p.1 : ℕ) - 1 := by have := p.1.pos; omega
    have hpc : popcount (e₁ p.1 + e₂ p.1) = popcount (e₁ p.1) + popcount (e₂ p.1) := by
      rw [← mul_add] at hpeq
      exact Nat.eq_of_mul_eq_mul_left hpos hpeq
    exact (popcount_add_eq_iff (e₁ p.1) (e₂ p.1)).mp hpc p.2 ⟨hp₁, hp₂⟩
  · intro hdisj
    apply Finset.sum_congr rfl
    intro r _
    rw [Finsupp.add_apply, ← mul_add]
    congr 1
    apply (popcount_add_eq_iff (e₁ r) (e₂ r)).mpr
    intro s ⟨h1, h2⟩
    exact Finset.disjoint_left.mp hdisj
      (mem_monBitSet (p := (r, s)).mpr h1)
      (mem_monBitSet (p := (r, s)).mpr h2)

private lemma monBitSet_add_of_disjoint {e₁ e₂ : ℕ+ →₀ ℕ}
    (h : Disjoint (monBitSet e₁) (monBitSet e₂)) :
    monBitSet (e₁ + e₂) = monBitSet e₁ ∪ monBitSet e₂ := by
  ext ⟨r, s⟩
  simp only [Finset.mem_union, mem_monBitSet, Finsupp.add_apply]
  have hdisj_r : Disjoint (natBits (e₁ r)) (natBits (e₂ r)) := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    exact Finset.disjoint_left.mp h
      (mem_monBitSet (p := (r, k)).mpr (mem_natBits.mp hk₁))
      (mem_monBitSet (p := (r, k)).mpr (mem_natBits.mp hk₂))
  have hb := natBits_add_of_disjoint hdisj_r
  rw [← mem_natBits, hb, Finset.mem_union, mem_natBits, mem_natBits]

/-- Reconstruct a monomial exponent from its finite set of generator-bits. -/
private noncomputable def monOfBitSet (S : Finset (ℕ+ × ℕ)) : ℕ+ →₀ ℕ :=
  ∑ p ∈ S, Finsupp.single p.1 (2 ^ p.2)

private lemma monBitSet_monOfBitSet (S : Finset (ℕ+ × ℕ)) : monBitSet (monOfBitSet S) = S := by
  induction S using Finset.induction_on with
  | empty => simp [monOfBitSet, monBitSet_zero]
  | @insert p S hp ih =>
    rw [monOfBitSet, Finset.sum_insert hp]
    change monBitSet (Finsupp.single p.1 (2 ^ p.2) + monOfBitSet S) = insert p S
    have hdisj : Disjoint (monBitSet (Finsupp.single p.1 (2 ^ p.2))) (monBitSet (monOfBitSet S)) := by
      rw [monBitSet_single_two_pow, ih, Finset.disjoint_singleton_left]
      exact hp
    rw [monBitSet_add_of_disjoint hdisj, monBitSet_single_two_pow, ih, ← Finset.insert_eq]

private lemma monOfBitSet_monBitSet (e : ℕ+ →₀ ℕ) : monOfBitSet (monBitSet e) = e := by
  ext r
  unfold monOfBitSet
  rw [Finsupp.finset_sum_apply]
  unfold monBitSet
  rw [Finset.sum_biUnion]
  · by_cases hr : r ∈ e.support
    · rw [Finset.sum_eq_single r]
      · rw [Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk, Finsupp.single_eq_same, sum_two_pow_natBits]
      · intro r' _ hne
        rw [Finset.sum_map]
        apply Finset.sum_eq_zero
        intro s _
        simp [Finsupp.single_eq_of_ne hne]
      · intro hnot; exact absurd hr hnot
    · rw [Finsupp.not_mem_support_iff.mp hr]
      apply Finset.sum_eq_zero
      intro r' hr'
      have hne : r' ≠ r := fun h => hr (h ▸ hr')
      rw [Finset.sum_map]
      apply Finset.sum_eq_zero
      intro s _
      simp [Finsupp.single_eq_of_ne hne]
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

private lemma monBitSet_inj {e₁ e₂ : ℕ+ →₀ ℕ} (h : monBitSet e₁ = monBitSet e₂) : e₁ = e₂ := by
  rw [← monOfBitSet_monBitSet e₁, ← monOfBitSet_monBitSet e₂, h]

/-! ### Section 2: Monomial Basis & Coordinate Functionals on `CobarTerm 2` and `CobarTerm 3` -/

private lemma milnorCounit_monomial_ne_zero {e : ℕ+ →₀ ℕ} (he : e ≠ 0) :
    milnorCounit (MvPolynomial.monomial e (1 : ZMod 2)) = 0 := by
  change MvPolynomial.aeval (fun _ : ℕ+ => (0 : ZMod 2)) (MvPolynomial.monomial e 1) = 0
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
  obtain ⟨r, hr⟩ := Finsupp.support_nonempty_iff.mpr he
  exact Finset.prod_eq_zero hr (zero_pow (Finsupp.mem_support_iff.mp hr))

private noncomputable def monAug (e : ℕ+ →₀ ℕ) (he : e ≠ 0) : milnorAugIdeal :=
  ⟨MvPolynomial.monomial e 1, milnorCounit_monomial_ne_zero he⟩

private noncomputable def genMon (p : ℕ+ × ℕ) : ℕ+ →₀ ℕ :=
  Finsupp.single p.1 (2 ^ p.2)

private lemma genMon_ne_zero (p : ℕ+ × ℕ) : genMon p ≠ 0 := by
  intro h
  have := Finsupp.ext_iff.mp h p.1
  simp [genMon, pow_ne_zero] at this

private noncomputable def genAug (p : ℕ+ × ℕ) : milnorAugIdeal :=
  monAug (genMon p) (genMon_ne_zero p)

private noncomputable def bar1 (a : milnorAugIdeal) : CobarTerm 1 :=
  (1 : ZMod 2) ⊗ₜ[ZMod 2] a

private noncomputable def bar2 (a b : milnorAugIdeal) : CobarTerm 2 :=
  ((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b

private noncomputable def bar3 (a b c : milnorAugIdeal) : CobarTerm 3 :=
  (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c

private noncomputable def coeffAug (e : ℕ+ →₀ ℕ) : milnorAugIdeal →ₗ[ZMod 2] ZMod 2 :=
  (MvPolynomial.lcoeff (ZMod 2) e).comp milnorAugIdeal.subtype

private lemma coeffAug_monAug (e₁ e₂ : ℕ+ →₀ ℕ) (he₂ : e₂ ≠ 0) :
    coeffAug e₁ (monAug e₂ he₂) = if e₂ = e₁ then 1 else 0 := by
  change MvPolynomial.coeff e₁ (MvPolynomial.monomial e₂ (1 : ZMod 2)) = _
  rw [MvPolynomial.coeff_monomial]

private noncomputable def coeff1 (e₁ : ℕ+ →₀ ℕ) : CobarTerm 1 →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun (r : ZMod 2) (a : milnorAugIdeal) => r * coeffAug e₁ a)
      (fun _ _ _ => by ring)
      (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp; ring))

private noncomputable def coeff2 (e₁ e₂ : ℕ+ →₀ ℕ) : CobarTerm 2 →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun (u : CobarTerm 1) (b : milnorAugIdeal) => coeff1 e₁ u * coeffAug e₂ b)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp; ring))

private noncomputable def coeff3 (e₁ e₂ e₃ : ℕ+ →₀ ℕ) : CobarTerm 3 →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun (u : CobarTerm 2) (c : milnorAugIdeal) => coeff2 e₁ e₂ u * coeffAug e₃ c)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp; ring))

private lemma coeff1_bar1 (e₁ : ℕ+ →₀ ℕ) (a : milnorAugIdeal) :
    coeff1 e₁ (bar1 a) = coeffAug e₁ a := by
  change TensorProduct.lift _ ((1 : ZMod 2) ⊗ₜ[ZMod 2] a) = _
  rw [TensorProduct.lift.tmul]
  simp

private lemma coeff2_tmul (e₁ e₂ : ℕ+ →₀ ℕ) (u : CobarTerm 1) (b : milnorAugIdeal) :
    coeff2 e₁ e₂ (u ⊗ₜ[ZMod 2] b) = coeff1 e₁ u * coeffAug e₂ b := by
  change TensorProduct.lift _ (u ⊗ₜ[ZMod 2] b) = _
  rw [TensorProduct.lift.tmul]
  rfl

private lemma coeff3_tmul (e₁ e₂ e₃ : ℕ+ →₀ ℕ) (u : CobarTerm 2) (c : milnorAugIdeal) :
    coeff3 e₁ e₂ e₃ (u ⊗ₜ[ZMod 2] c) = coeff2 e₁ e₂ u * coeffAug e₃ c := by
  change TensorProduct.lift _ (u ⊗ₜ[ZMod 2] c) = _
  rw [TensorProduct.lift.tmul]
  rfl

private lemma coeff2_bar2 (e₁ e₂ : ℕ+ →₀ ℕ) (a b : milnorAugIdeal) :
    coeff2 e₁ e₂ (bar2 a b) = coeffAug e₁ a * coeffAug e₂ b := by
  change coeff2 e₁ e₂ ((bar1 a) ⊗ₜ[ZMod 2] b) = _
  rw [coeff2_tmul, coeff1_bar1]

private lemma coeff3_bar3 (e₁ e₂ e₃ : ℕ+ →₀ ℕ) (a b c : milnorAugIdeal) :
    coeff3 e₁ e₂ e₃ (bar3 a b c) = coeffAug e₁ a * coeffAug e₂ b * coeffAug e₃ c := by
  change coeff3 e₁ e₂ e₃ ((bar2 a b) ⊗ₜ[ZMod 2] c) = _
  rw [coeff3_tmul, coeff2_bar2]

private noncomputable def coeffTensor (e₁ e₂ : ℕ+ →₀ ℕ) :
    (MilnorDual ⊗[ZMod 2] MilnorDual) →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2)
      (fun p q => MvPolynomial.coeff e₁ p * MvPolynomial.coeff e₂ q)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp; ring))

private lemma coeffTensor_tmul (e₁ e₂ : ℕ+ →₀ ℕ) (p q : MilnorDual) :
    coeffTensor e₁ e₂ (p ⊗ₜ[ZMod 2] q) = MvPolynomial.coeff e₁ p * MvPolynomial.coeff e₂ q := by
  change TensorProduct.lift _ (p ⊗ₜ[ZMod 2] q) = _
  rw [TensorProduct.lift.tmul]
  rfl

private lemma coeffTensor_barComul {e₁ e₂ : ℕ+ →₀ ℕ} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0)
    (a : milnorAugIdeal) :
    (TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
      (fun x y => coeffAug e₁ x * coeffAug e₂ y)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp; ring))) (milnorBarComul a) =
    coeffTensor e₁ e₂ (milnorComul a.1) := by
  simp only [milnorBarComul, LinearMap.comp_apply, Submodule.coe_subtype, AlgHom.toLinearMap_apply]
  generalize milnorComul a.1 = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | tmul p q =>
    simp only [TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply, coeffTensor_tmul]
    have haug : ∀ (e : ℕ+ →₀ ℕ) (he : e ≠ 0) (r : MilnorDual),
        coeffAug e (augProj r) = MvPolynomial.coeff e r := by
      intro e he r
      change MvPolynomial.coeff e (r - algebraMap (ZMod 2) MilnorDual (milnorCounit r)) = _
      rw [MvPolynomial.coeff_sub, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C,
        if_neg he.symm, sub_zero]
    rw [haug e₁ he₁ p, haug e₂ he₂ q]

private lemma coeff2_cobarDiff1 {e₁ e₂ : ℕ+ →₀ ℕ} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0)
    (a : milnorAugIdeal) :
    coeff2 e₁ e₂ (cobarDiff 1 (bar1 a)) = coeffTensor e₁ e₂ (milnorComul a.1) := by
  have hd : cobarDiff 1 (bar1 a) =
      (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul a) := by
    change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] a : CobarTerm 2) +
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm 2) = _
    rw [TensorProduct.zero_tmul, zero_add]
  rw [hd, ← coeffTensor_barComul he₁ he₂ a]
  generalize milnorBarComul a = t
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [TensorProduct.tmul_zero, LinearEquiv.map_zero, map_zero, map_zero]
  | add t₁ t₂ ih₁ ih₂ =>
    rw [TensorProduct.tmul_add, LinearEquiv.map_add, map_add, map_add, ih₁, ih₂]
  | tmul x y =>
    rw [TensorProduct.assoc_symm_tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    exact coeff2_bar2 e₁ e₂ x y

private lemma coeff3_cobarDiff2_bar2 {e₁ e₂ e₃ : ℕ+ →₀ ℕ}
    (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (he₃ : e₃ ≠ 0) (a b : milnorAugIdeal) :
    coeff3 e₁ e₂ e₃ (cobarDiff 2 (bar2 a b)) =
      coeffTensor e₁ e₂ (milnorComul a.1) * coeffAug e₃ b +
      coeffAug e₁ a * coeffTensor e₂ e₃ (milnorComul b.1) := by
  have hd : cobarDiff 2 (bar2 a b) =
      ((cobarDiff 1 (bar1 a)) ⊗ₜ[ZMod 2] b : CobarTerm 3) +
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        ((bar1 a) ⊗ₜ[ZMod 2] milnorBarComul b) : CobarTerm 3) := rfl
  rw [hd, map_add]
  congr 1
  · rw [coeff3_tmul, coeff2_cobarDiff1 he₁ he₂ a]
  · rw [← coeffTensor_barComul he₂ he₃ b]
    generalize milnorBarComul b = t
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [TensorProduct.tmul_zero, LinearEquiv.map_zero, map_zero, map_zero, mul_zero]
    | add t₁ t₂ ih₁ ih₂ =>
      rw [TensorProduct.tmul_add, LinearEquiv.map_add, map_add, map_add, mul_add, ih₁, ih₂]
    | tmul x y =>
      rw [TensorProduct.assoc_symm_tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      change coeff3 e₁ e₂ e₃ (bar3 a x y) = _
      rw [coeff3_bar3, mul_assoc]

private lemma coeff_zero_of_mem_aug (a : milnorAugIdeal) : MvPolynomial.coeff 0 a.1 = 0 := by
  have ha : milnorCounit a.1 = 0 := a.2
  have hcz : ∀ p : MilnorDual, milnorCounit p = MvPolynomial.coeff 0 p := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | h1 m c =>
      change MvPolynomial.aeval (fun _ : ℕ+ => (0 : ZMod 2)) (MvPolynomial.monomial m c) =
        MvPolynomial.coeff 0 (MvPolynomial.monomial m c)
      rw [MvPolynomial.aeval_monomial, MvPolynomial.coeff_monomial]
      by_cases hm : m = 0
      · subst hm; simp
      · rw [if_neg hm, Finsupp.prod]
        obtain ⟨r, hr⟩ := Finsupp.support_nonempty_iff.mpr hm
        rw [Finset.prod_eq_zero hr (zero_pow (Finsupp.mem_support_iff.mp hr)), mul_zero]
    | h2 p q ihp ihq => rw [map_add, MvPolynomial.coeff_add, ihp, ihq]
  rw [← hcz, ha]

/-- Safe monomial in `milnorAugIdeal`, defaulting to `0` when `e = 0`. -/
private noncomputable def monAug0 (e : ℕ+ →₀ ℕ) : milnorAugIdeal :=
  if h : e = 0 then 0 else monAug e h

private lemma coeffAug_monAug0 (e₁ e₂ : ℕ+ →₀ ℕ) (he₂ : e₂ ≠ 0) :
    coeffAug e₁ (monAug0 e₂) = if e₂ = e₁ then 1 else 0 := by
  rw [monAug0, dif_neg he₂, coeffAug_monAug]

private lemma aug_eq_sum_monAug0 (a : milnorAugIdeal) :
    a = ∑ e ∈ a.1.support, monAug0 e := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finset_sum]
  ext m
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ e ∈ a.1.support, MvPolynomial.coeff m (monAug0 e).1 = if e = m then 1 else 0 := by
    intro e he
    have hne : e ≠ 0 := by
      intro h0; subst h0
      exact Finsupp.mem_support_iff.mp he (coeff_zero_of_mem_aug a)
    rw [monAug0, dif_neg hne]
    exact coeffAug_monAug m e hne
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hm : m ∈ a.1.support
  · rw [if_pos hm]
    exact zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hm)
  · rw [if_neg hm]
    exact Finsupp.not_mem_support_iff.mp hm

private lemma cobarTerm2_eq_sum (w : CobarTerm 2) :
    ∃ s : Finset ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)),
      (∀ p ∈ s, p.1 ≠ 0 ∧ p.2 ≠ 0) ∧
      w = ∑ p ∈ s, bar2 (monAug0 p.1) (monAug0 p.2) := by
  classical
  have htmul : ∀ (a b : milnorAugIdeal),
      ∃ s : Finset ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)),
        (∀ p ∈ s, p.1 ≠ 0 ∧ p.2 ≠ 0) ∧
        bar2 a b = ∑ p ∈ s, bar2 (monAug0 p.1) (monAug0 p.2) := by
    intro a b
    refine ⟨a.1.support ×ˢ b.1.support, ?_, ?_⟩
    · intro p hp
      rw [Finset.mem_product] at hp
      exact ⟨fun h0 => Finsupp.mem_support_iff.mp hp.1 (h0 ▸ coeff_zero_of_mem_aug a),
             fun h0 => Finsupp.mem_support_iff.mp hp.2 (h0 ▸ coeff_zero_of_mem_aug b)⟩
    · conv_lhs => rw [aug_eq_sum_monAug0 a, aug_eq_sum_monAug0 b]
      simp only [bar2, TensorProduct.tmul_sum, TensorProduct.sum_tmul]
      rw [Finset.sum_comm, Finset.sum_product]
  have hadd : ∀ (w₁ w₂ : CobarTerm 2),
      (∃ s₁ : Finset ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)), (∀ p ∈ s₁, p.1 ≠ 0 ∧ p.2 ≠ 0) ∧
        w₁ = ∑ p ∈ s₁, bar2 (monAug0 p.1) (monAug0 p.2)) →
      (∃ s₂ : Finset ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)), (∀ p ∈ s₂, p.1 ≠ 0 ∧ p.2 ≠ 0) ∧
        w₂ = ∑ p ∈ s₂, bar2 (monAug0 p.1) (monAug0 p.2)) →
      ∃ s : Finset ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)), (∀ p ∈ s, p.1 ≠ 0 ∧ p.2 ≠ 0) ∧
        w₁ + w₂ = ∑ p ∈ s, bar2 (monAug0 p.1) (monAug0 p.2) := by
    intro w₁ w₂ ⟨s₁, hs₁, hw₁⟩ ⟨s₂, hs₂, hw₂⟩
    refine ⟨(s₁ \ s₂) ∪ (s₂ \ s₁), ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact hs₁ p (Finset.sdiff_subset h1)
      · exact hs₂ p (Finset.sdiff_subset h2)
    · have hdisj_sd : Disjoint (s₁ \ s₂) (s₂ \ s₁) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
      rw [hw₁, hw₂, Finset.sum_union hdisj_sd]
      have h1 : ∑ p ∈ s₁, bar2 (monAug0 p.1) (monAug0 p.2) =
          (∑ p ∈ s₁ \ s₂, bar2 (monAug0 p.1) (monAug0 p.2)) +
          (∑ p ∈ s₁ ∩ s₂, bar2 (monAug0 p.1) (monAug0 p.2)) := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s₁ s₂), Finset.sdiff_union_inter]
      have h2 : ∑ p ∈ s₂, bar2 (monAug0 p.1) (monAug0 p.2) =
          (∑ p ∈ s₂ \ s₁, bar2 (monAug0 p.1) (monAug0 p.2)) +
          (∑ p ∈ s₁ ∩ s₂, bar2 (monAug0 p.1) (monAug0 p.2)) := by
        rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter s₂ s₁), Finset.sdiff_union_inter]
      rw [h1, h2]
      set A := ∑ p ∈ s₁ \ s₂, bar2 (monAug0 p.1) (monAug0 p.2)
      set B := ∑ p ∈ s₂ \ s₁, bar2 (monAug0 p.1) (monAug0 p.2)
      set C := ∑ p ∈ s₁ ∩ s₂, bar2 (monAug0 p.1) (monAug0 p.2)
      calc (A + C) + (B + C) = A + B + (C + C) := by abel
        _ = A + B + 0 := by rw [add_self_zmod2]
        _ = A + B := add_zero _
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨∅, by simp, by simp⟩
  | add w₁ w₂ ih₁ ih₂ => exact hadd w₁ w₂ ih₁ ih₂
  | tmul u b =>
    induction u using TensorProduct.induction_on with
    | zero => exact ⟨∅, by simp, by simp⟩
    | add u₁ u₂ ih₁ ih₂ =>
      rw [TensorProduct.add_tmul]
      exact hadd _ _ ih₁ ih₂
    | tmul r a =>
      rcases r with ⟨v, hv⟩
      match v with
      | 0 => exact ⟨∅, by simp, by change ((0 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b = 0; simp⟩
      | 1 => exact htmul a b

private lemma coeff2_sum_monAug0 (s : Finset ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)))
    (hs : ∀ p ∈ s, p.1 ≠ 0 ∧ p.2 ≠ 0) (e₁ e₂ : ℕ+ →₀ ℕ) :
    coeff2 e₁ e₂ (∑ p ∈ s, bar2 (monAug0 p.1) (monAug0 p.2)) =
      if (e₁, e₂) ∈ s then 1 else 0 := by
  classical
  rw [map_sum]
  have hterm : ∀ p ∈ s, coeff2 e₁ e₂ (bar2 (monAug0 p.1) (monAug0 p.2)) =
      if p = (e₁, e₂) then 1 else 0 := by
    intro p hp
    rw [coeff2_bar2, coeffAug_monAug0 e₁ p.1 (hs p hp).1, coeffAug_monAug0 e₂ p.2 (hs p hp).2]
    by_cases h1 : p.1 = e₁ <;> by_cases h2 : p.2 = e₂
    · have hpq : p = (e₁, e₂) := Prod.ext h1 h2
      simp [h1, h2, hpq]
    · have hpq : p ≠ (e₁, e₂) := fun h => h2 (congrArg Prod.snd h)
      simp [h1, h2, hpq]
    · have hpq : p ≠ (e₁, e₂) := fun h => h1 (congrArg Prod.fst h)
      simp [h1, h2, hpq]
    · have hpq : p ≠ (e₁, e₂) := fun h => h1 (congrArg Prod.fst h)
      simp [h1, h2, hpq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

/-! ### Section 3: Internal Degree & May Weight of `milnorComul` -/

private def monDeg (e : ℕ+ →₀ ℕ) : ℕ :=
  e.sum (fun i k => k * milnorVarDeg i)

private lemma monDeg_zero : monDeg 0 = 0 := by simp [monDeg]

private lemma monDeg_single (r : ℕ+) (k : ℕ) :
    monDeg (Finsupp.single r k) = k * (2 ^ (r : ℕ) - 1) := by
  simp [monDeg, milnorVarDeg]

private lemma monDeg_add (e₁ e₂ : ℕ+ →₀ ℕ) : monDeg (e₁ + e₂) = monDeg e₁ + monDeg e₂ := by
  unfold monDeg
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; ring

private lemma milnorComul_monomial_gen (r : ℕ+) (s : ℕ) :
    milnorComul (MvPolynomial.monomial (Finsupp.single r (2 ^ s)) (1 : ZMod 2)) =
      ∑ b ∈ Finset.range ((r : ℕ) + 1),
        (xi ((r : ℕ) - b) ^ (2 ^ (b + s))) ⊗ₜ[ZMod 2] (xi b ^ (2 ^ s)) := by
  have hX : MvPolynomial.monomial (Finsupp.single r (2 ^ s)) (1 : ZMod 2) =
      (MvPolynomial.X r : MilnorDual) ^ (2 ^ s) := by
    have hXpow : ∀ n : ℕ, (MvPolynomial.X r : MilnorDual) ^ n =
        MvPolynomial.monomial (Finsupp.single r n) (1 : ZMod 2) := by
      intro n
      induction n with
      | zero => rw [pow_zero, Finsupp.single_zero]; rfl
      | succ n ih =>
        rw [pow_succ, ih, MvPolynomial.X, MvPolynomial.monomial_mul, Finsupp.single_add, one_mul]
    exact (hXpow (2 ^ s)).symm
  rw [hX, map_pow]
  simp only [milnorComul, MvPolynomial.aeval_X]
  rw [sum_pow_two_pow_zmod2]
  apply Finset.sum_congr rfl
  intro b _
  rw [Algebra.TensorProduct.tmul_pow, ← pow_mul, ← pow_add]

private lemma xi_pow_eq_monomial (k n : ℕ) :
    (xi k : MilnorDual) ^ n =
      if h : k = 0 then MvPolynomial.monomial 0 1
      else MvPolynomial.monomial (Finsupp.single ⟨k, Nat.pos_of_ne_zero h⟩ n) 1 := by
  by_cases hk : k = 0
  · subst hk; simp [xi_zero]
  · rw [dif_neg hk, xi_pos (Nat.pos_of_ne_zero hk)]
    induction n with
    | zero => rw [pow_zero, Finsupp.single_zero]; rfl
    | succ n ih =>
      rw [pow_succ, ih, MvPolynomial.X, MvPolynomial.monomial_mul, Finsupp.single_add, one_mul]

private lemma coeffTensor_mul_monomial (e₁ e₂ a₁ a₂ : ℕ+ →₀ ℕ)
    (t : MilnorDual ⊗[ZMod 2] MilnorDual) :
    coeffTensor e₁ e₂ ((MvPolynomial.monomial a₁ 1 ⊗ₜ[ZMod 2] MvPolynomial.monomial a₂ 1) * t) =
      if a₁ ≤ e₁ ∧ a₂ ≤ e₂ then coeffTensor (e₁ - a₁) (e₂ - a₂) t else 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t₁ t₂ ih₁ ih₂ =>
    rw [mul_add, map_add, ih₁, ih₂]
    split_ifs <;> simp
  | tmul p q =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, coeffTensor_tmul]
    have hmul : ∀ (e a : ℕ+ →₀ ℕ) (r : MilnorDual),
        MvPolynomial.coeff e (MvPolynomial.monomial a 1 * r) =
          if a ≤ e then MvPolynomial.coeff (e - a) r else 0 := by
      intro e a r
      induction r using MvPolynomial.induction_on' with
      | h1 b c =>
        rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        by_cases ha : a ≤ e
        · rw [if_pos ha]
          by_cases hab : a + b = e
          · have hbe : b = e - a := by
              ext k
              have := Finsupp.ext_iff.mp hab k
              simp only [Finsupp.add_apply, Finsupp.tsub_apply] at this ⊢
              omega
            rw [if_pos hab, if_pos hbe]
          · have hbe : b ≠ e - a := by
              intro hb
              apply hab
              ext k
              have hle := ha k
              have hbk := Finsupp.ext_iff.mp hb k
              simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hbk ⊢
              omega
            rw [if_neg hab, if_neg hbe]
        · rw [if_neg ha]
          have hne : a + b ≠ e := by
            intro hab
            apply ha
            intro k
            have := Finsupp.ext_iff.mp hab k
            simp only [Finsupp.add_apply] at this
            omega
          rw [if_neg hne]
      | h2 r₁ r₂ ih₁ ih₂ =>
        rw [mul_add, MvPolynomial.coeff_add, ih₁, ih₂]
        split_ifs <;> simp
    rw [hmul e₁ a₁ p, hmul e₂ a₂ q, coeffTensor_tmul]
    by_cases h1 : a₁ ≤ e₁ <;> by_cases h2 : a₂ ≤ e₂ <;> simp [h1, h2]

private lemma milnorComul_monDeg_and_mayWt (e : ℕ+ →₀ ℕ) :
    ∀ e₁ e₂ : ℕ+ →₀ ℕ,
      coeffTensor e₁ e₂ (milnorComul (MvPolynomial.monomial e 1)) ≠ 0 →
        monDeg e₁ + monDeg e₂ = monDeg e ∧ mayWt e₁ + mayWt e₂ ≤ mayWt e := by
  have hS : ∀ (S : Finset (ℕ+ × ℕ)) (e₁ e₂ : ℕ+ →₀ ℕ),
      coeffTensor e₁ e₂ (milnorComul (MvPolynomial.monomial (monOfBitSet S) 1)) ≠ 0 →
        monDeg e₁ + monDeg e₂ = monDeg (monOfBitSet S) ∧
        mayWt e₁ + mayWt e₂ ≤ mayWt (monOfBitSet S) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro e₁ e₂ hne
      simp only [monOfBitSet, Finset.sum_empty] at hne ⊢
      have h1 : (MvPolynomial.monomial (0 : ℕ+ →₀ ℕ) (1 : ZMod 2)) = 1 := rfl
      rw [h1, map_one, Algebra.TensorProduct.one_def, coeffTensor_tmul] at hne
      have he1 : e₁ = 0 := by
        by_contra h
        rw [show (1 : MilnorDual) = MvPolynomial.monomial 0 1 from rfl,
            MvPolynomial.coeff_monomial, if_neg (Ne.symm h), zero_mul] at hne
        exact hne rfl
      have he2 : e₂ = 0 := by
        by_contra h
        have hc2 : MvPolynomial.coeff e₂ (1 : MilnorDual) = 0 := by
          change MvPolynomial.coeff e₂ (MvPolynomial.monomial 0 1) = 0
          rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm h)]
        rw [hc2, mul_zero] at hne
        exact hne rfl
      subst he1; subst he2
      simp [monDeg_zero, mayWt_zero]
    | @insert p S hp ih =>
      intro e₁ e₂ hne
      have hmon : MvPolynomial.monomial (monOfBitSet (insert p S)) (1 : ZMod 2) =
          MvPolynomial.monomial (Finsupp.single p.1 (2 ^ p.2)) 1 *
          MvPolynomial.monomial (monOfBitSet S) 1 := by
        rw [MvPolynomial.monomial_mul, one_mul, monOfBitSet, Finset.sum_insert hp]
        rfl
      rw [hmon, map_mul, milnorComul_monomial_gen, Finset.sum_mul, map_sum] at hne
      obtain ⟨b, hb, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finset.mem_range] at hb
      rw [xi_pow_eq_monomial ((p.1 : ℕ) - b) (2 ^ (b + p.2)),
          xi_pow_eq_monomial b (2 ^ p.2)] at hterm
      let a₁ : ℕ+ →₀ ℕ := if h : (p.1 : ℕ) - b = 0 then 0 else
        Finsupp.single ⟨(p.1 : ℕ) - b, Nat.pos_of_ne_zero h⟩ (2 ^ (b + p.2))
      let a₂ : ℕ+ →₀ ℕ := if h : b = 0 then 0 else
        Finsupp.single ⟨b, Nat.pos_of_ne_zero h⟩ (2 ^ p.2)
      have ha_eq : (if h : (p.1 : ℕ) - b = 0 then MvPolynomial.monomial (0 : ℕ+ →₀ ℕ) (1 : ZMod 2)
          else MvPolynomial.monomial (Finsupp.single ⟨(p.1 : ℕ) - b, Nat.pos_of_ne_zero h⟩ (2 ^ (b + p.2))) 1) =
          MvPolynomial.monomial a₁ 1 := by
        dsimp only [a₁]; split_ifs <;> rfl
      have hb_eq : (if h : b = 0 then MvPolynomial.monomial (0 : ℕ+ →₀ ℕ) (1 : ZMod 2)
          else MvPolynomial.monomial (Finsupp.single ⟨b, Nat.pos_of_ne_zero h⟩ (2 ^ p.2)) 1) =
          MvPolynomial.monomial a₂ 1 := by
        dsimp only [a₂]; split_ifs <;> rfl
      rw [ha_eq, hb_eq, coeffTensor_mul_monomial] at hterm
      have hle : a₁ ≤ e₁ ∧ a₂ ≤ e₂ := by
        by_contra hc; rw [if_neg hc] at hterm; exact hterm rfl
      rw [if_pos hle] at hterm
      obtain ⟨hdeg_sub, hwt_sub⟩ := ih (e₁ - a₁) (e₂ - a₂) hterm
      have he1_eq : e₁ = a₁ + (e₁ - a₁) := by
        ext k; have := hle.1 k; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
      have he2_eq : e₂ = a₂ + (e₂ - a₂) := by
        ext k; have := hle.2 k; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
      have hdeg_a : monDeg a₁ + monDeg a₂ = monDeg (Finsupp.single p.1 (2 ^ p.2)) := by
        rw [monDeg_single]
        have hrpos : 0 < (p.1 : ℕ) := p.1.pos
        dsimp only [a₁, a₂]
        by_cases h1 : (p.1 : ℕ) - b = 0
        · have hbe : b = (p.1 : ℕ) := by omega
          have h2 : b ≠ 0 := by omega
          rw [dif_pos h1, dif_neg h2, monDeg_zero, monDeg_single, zero_add]
          simp [hbe]
        · by_cases h2 : b = 0
          · subst h2
            rw [dif_neg h1, dif_pos rfl, monDeg_zero, add_zero, monDeg_single]
            simp
          · rw [dif_neg h1, dif_neg h2, monDeg_single, monDeg_single]
            simp only [PNat.mk_coe]
            have hle1 : 1 ≤ 2 ^ ((p.1 : ℕ) - b) := Nat.one_le_two_pow
            have hle2 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
            have hle3 : 1 ≤ 2 ^ (p.1 : ℕ) := Nat.one_le_two_pow
            have hpow_split : 2 ^ (b + p.2) * 2 ^ ((p.1 : ℕ) - b) = 2 ^ p.2 * 2 ^ (p.1 : ℕ) := by
              rw [← Nat.pow_add, ← Nat.pow_add]
              congr 1; omega
            have hpow_b : 2 ^ (b + p.2) = 2 ^ p.2 * 2 ^ b := by
              rw [Nat.pow_add, Nat.mul_comm]
            have hm1 : 2 ^ (b + p.2) * (2 ^ ((p.1 : ℕ) - b) - 1) + 2 ^ (b + p.2) =
                2 ^ (b + p.2) * 2 ^ ((p.1 : ℕ) - b) := by
              rw [Nat.mul_sub_left_distrib, mul_one]
              have : 2 ^ (b + p.2) ≤ 2 ^ (b + p.2) * 2 ^ ((p.1 : ℕ) - b) :=
                Nat.le_mul_of_pos_right _ (by omega)
              omega
            have hm2 : 2 ^ p.2 * (2 ^ b - 1) + 2 ^ p.2 = 2 ^ p.2 * 2 ^ b := by
              rw [Nat.mul_sub_left_distrib, mul_one]
              have : 2 ^ p.2 ≤ 2 ^ p.2 * 2 ^ b := Nat.le_mul_of_pos_right _ (by omega)
              omega
            have hm3 : 2 ^ p.2 * (2 ^ (p.1 : ℕ) - 1) + 2 ^ p.2 = 2 ^ p.2 * 2 ^ (p.1 : ℕ) := by
              rw [Nat.mul_sub_left_distrib, mul_one]
              have : 2 ^ p.2 ≤ 2 ^ p.2 * 2 ^ (p.1 : ℕ) := Nat.le_mul_of_pos_right _ (by omega)
              omega
            omega
      have hwt_a : mayWt a₁ + mayWt a₂ ≤ mayWt (Finsupp.single p.1 (2 ^ p.2)) := by
        rw [mayWt_single_two_pow]
        have hrpos : 0 < (p.1 : ℕ) := p.1.pos
        dsimp only [a₁, a₂]
        by_cases h1 : (p.1 : ℕ) - b = 0
        · have hbe : b = (p.1 : ℕ) := by omega
          have h2 : b ≠ 0 := by omega
          rw [dif_pos h1, dif_neg h2, mayWt_zero, mayWt_single_two_pow, zero_add]
          simp [hbe]
        · by_cases h2 : b = 0
          · subst h2
            rw [dif_neg h1, dif_pos rfl, mayWt_zero, add_zero, mayWt_single_two_pow]
            simp
          · rw [dif_neg h1, dif_neg h2, mayWt_single_two_pow, mayWt_single_two_pow]
            simp only [PNat.mk_coe]
            omega
      have hS_eq : monOfBitSet (insert p S) = Finsupp.single p.1 (2 ^ p.2) + monOfBitSet S := by
        rw [monOfBitSet, Finset.sum_insert hp]; rfl
      have hdisj_p : Disjoint (monBitSet (Finsupp.single p.1 (2 ^ p.2))) (monBitSet (monOfBitSet S)) := by
        rw [monBitSet_single_two_pow, monBitSet_monOfBitSet, Finset.disjoint_singleton_left]
        exact hp
      have hwt_ins : mayWt (monOfBitSet (insert p S)) =
          mayWt (Finsupp.single p.1 (2 ^ p.2)) + mayWt (monOfBitSet S) := by
        rw [hS_eq]
        exact (mayWt_add_eq_iff _ _).mpr hdisj_p
      constructor
      · rw [he1_eq, he2_eq, monDeg_add, monDeg_add, hS_eq, monDeg_add]
        omega
      · have hw1 := mayWt_add_le a₁ (e₁ - a₁)
        have hw2 := mayWt_add_le a₂ (e₂ - a₂)
        rw [← he1_eq] at hw1
        rw [← he2_eq] at hw2
        rw [hwt_ins]
        omega
  intro e₁ e₂ hne
  have := hS (monBitSet e) e₁ e₂ (by rwa [monOfBitSet_monBitSet])
  rwa [monOfBitSet_monBitSet] at this

/-- Exact formula for the May-weight-preserving part of `milnorComul`:
it is the subset-splitting coproduct on `monBitSet e`. -/
private lemma milnorComul_mayWt_eq (e e₁ e₂ : ℕ+ →₀ ℕ)
    (hwt : mayWt e₁ + mayWt e₂ = mayWt e) :
    coeffTensor e₁ e₂ (milnorComul (MvPolynomial.monomial e 1)) =
      if Disjoint (monBitSet e₁) (monBitSet e₂) ∧ monBitSet e₁ ∪ monBitSet e₂ = monBitSet e
      then 1 else 0 := by
  classical
  have hS : ∀ (S : Finset (ℕ+ × ℕ)) (e₁ e₂ : ℕ+ →₀ ℕ),
      mayWt e₁ + mayWt e₂ = mayWt (monOfBitSet S) →
      coeffTensor e₁ e₂ (milnorComul (MvPolynomial.monomial (monOfBitSet S) 1)) =
        if Disjoint (monBitSet e₁) (monBitSet e₂) ∧ monBitSet e₁ ∪ monBitSet e₂ = S
        then 1 else 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro e₁ e₂ hwtS
      simp only [monOfBitSet, Finset.sum_empty, mayWt_zero] at hwtS ⊢
      have h1 : (MvPolynomial.monomial (0 : ℕ+ →₀ ℕ) (1 : ZMod 2)) = 1 := rfl
      rw [h1, map_one, Algebra.TensorProduct.one_def, coeffTensor_tmul]
      have he10 : e₁ = 0 := by
        rw [← monBitSet_eq_empty_iff]
        by_contra hne
        obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hpos : 0 < mayWt e₁ := by
          rw [mayWt_eq_sum_monBitSet]
          have hqpos : 0 < 2 * (q.1 : ℕ) - 1 := by have := q.1.pos; omega
          exact lt_of_lt_of_le hqpos (Finset.single_le_sum (fun (x : ℕ+ × ℕ) _ => Nat.zero_le (2 * (x.1 : ℕ) - 1)) hq)
        omega
      have he20 : e₂ = 0 := by
        rw [← monBitSet_eq_empty_iff]
        by_contra hne
        obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hpos : 0 < mayWt e₂ := by
          rw [mayWt_eq_sum_monBitSet]
          have hqpos : 0 < 2 * (q.1 : ℕ) - 1 := by have := q.1.pos; omega
          exact lt_of_lt_of_le hqpos (Finset.single_le_sum (fun (x : ℕ+ × ℕ) _ => Nat.zero_le (2 * (x.1 : ℕ) - 1)) hq)
        omega
      subst he10; subst he20
      simp [monBitSet_zero]
    | @insert p S hp ih =>
      intro e₁ e₂ hwtS
      have hS_eq : monOfBitSet (insert p S) = Finsupp.single p.1 (2 ^ p.2) + monOfBitSet S := by
        rw [monOfBitSet, Finset.sum_insert hp]; rfl
      have hdisj_p : Disjoint (monBitSet (Finsupp.single p.1 (2 ^ p.2))) (monBitSet (monOfBitSet S)) := by
        rw [monBitSet_single_two_pow, monBitSet_monOfBitSet, Finset.disjoint_singleton_left]
        exact hp
      have hwt_ins : mayWt (monOfBitSet (insert p S)) =
          (2 * (p.1 : ℕ) - 1) + mayWt (monOfBitSet S) := by
        rw [hS_eq, (mayWt_add_eq_iff _ _).mpr hdisj_p, mayWt_single_two_pow]
      have hmon : MvPolynomial.monomial (monOfBitSet (insert p S)) (1 : ZMod 2) =
          MvPolynomial.monomial (Finsupp.single p.1 (2 ^ p.2)) 1 *
          MvPolynomial.monomial (monOfBitSet S) 1 := by
        rw [MvPolynomial.monomial_mul, one_mul, hS_eq]
      rw [hmon, map_mul, milnorComul_monomial_gen, Finset.sum_mul, map_sum]
      -- Only b = 0 and b = p.1 can contribute without strictly dropping May weight
      have hmid_zero : ∀ b ∈ Finset.range ((p.1 : ℕ) + 1), b ≠ 0 → b ≠ (p.1 : ℕ) →
          coeffTensor e₁ e₂
            (((xi ((p.1 : ℕ) - b) ^ (2 ^ (b + p.2))) ⊗ₜ[ZMod 2] (xi b ^ (2 ^ p.2))) *
              milnorComul (MvPolynomial.monomial (monOfBitSet S) 1)) = 0 := by
        intro b hb hb0 hbp
        rw [Finset.mem_range] at hb
        have h1 : (p.1 : ℕ) - b ≠ 0 := by omega
        rw [xi_pow_eq_monomial ((p.1 : ℕ) - b) (2 ^ (b + p.2)),
            xi_pow_eq_monomial b (2 ^ p.2), dif_neg h1, dif_neg hb0,
            coeffTensor_mul_monomial]
        split_ifs with hle
        · by_contra hne
          have hsub := (milnorComul_monDeg_and_mayWt (monOfBitSet S) _ _ hne).2
          let a₁ : ℕ+ →₀ ℕ := Finsupp.single (⟨(p.1 : ℕ) - b, Nat.pos_of_ne_zero h1⟩ : ℕ+) (2 ^ (b + p.2))
          let a₂ : ℕ+ →₀ ℕ := Finsupp.single (⟨b, Nat.pos_of_ne_zero hb0⟩ : ℕ+) (2 ^ p.2)
          have hsub' : mayWt (e₁ - a₁) + mayWt (e₂ - a₂) ≤ mayWt (monOfBitSet S) := hsub
          have he1_eq : e₁ = a₁ + (e₁ - a₁) := by
            ext k; have : a₁ k ≤ e₁ k := hle.1 k; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
          have he2_eq : e₂ = a₂ + (e₂ - a₂) := by
            ext k; have : a₂ k ≤ e₂ k := hle.2 k; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
          have hw1 := mayWt_add_le a₁ (e₁ - a₁)
          have hw2 := mayWt_add_le a₂ (e₂ - a₂)
          rw [← he1_eq] at hw1; rw [← he2_eq] at hw2
          have hwa1 : mayWt a₁ = 2 * ((p.1 : ℕ) - b) - 1 := mayWt_single_two_pow _ _
          have hwa2 : mayWt a₂ = 2 * b - 1 := mayWt_single_two_pow _ _
          omega
        · rfl
      have h0_mem : 0 ∈ Finset.range ((p.1 : ℕ) + 1) := Finset.mem_range.mpr (by omega)
      have hp_mem : (p.1 : ℕ) ∈ Finset.range ((p.1 : ℕ) + 1) := Finset.mem_range.mpr (by omega)
      have h0_ne_p : (0 : ℕ) ≠ (p.1 : ℕ) := Nat.ne_of_lt p.1.pos
      rw [← Finset.add_sum_erase _ _ h0_mem]
      have hp_mem' : (p.1 : ℕ) ∈ (Finset.range ((p.1 : ℕ) + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨h0_ne_p.symm, hp_mem⟩
      rw [← Finset.add_sum_erase _ _ hp_mem']
      have hrest : ∑ b ∈ ((Finset.range ((p.1 : ℕ) + 1)).erase 0).erase (p.1 : ℕ),
          coeffTensor e₁ e₂
            (((xi ((p.1 : ℕ) - b) ^ (2 ^ (b + p.2))) ⊗ₜ[ZMod 2] (xi b ^ (2 ^ p.2))) *
              milnorComul (MvPolynomial.monomial (monOfBitSet S) 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        rw [Finset.mem_erase, Finset.mem_erase] at hb
        exact hmid_zero b hb.2.2 hb.2.1 hb.1
      rw [hrest, add_zero]
      -- Simplify b = 0 term (p goes to e₁) and b = p.1 term (p goes to e₂)
      have hb0_term :
          coeffTensor e₁ e₂
            (((xi ((p.1 : ℕ) - 0) ^ (2 ^ (0 + p.2))) ⊗ₜ[ZMod 2] (xi 0 ^ (2 ^ p.2))) *
              milnorComul (MvPolynomial.monomial (monOfBitSet S) 1)) =
          if p ∈ monBitSet e₁ ∧ p ∉ monBitSet e₂ ∧ Disjoint (monBitSet e₁) (monBitSet e₂) ∧
             monBitSet e₁ ∪ monBitSet e₂ = insert p S then 1 else 0 := by
        simp only [Nat.sub_zero, zero_add]
        rw [xi_pow_eq_monomial (p.1 : ℕ) (2 ^ p.2), xi_pow_eq_monomial 0 (2 ^ p.2),
            dif_neg (Nat.ne_of_gt p.1.pos), dif_pos rfl]
        have hmk : (⟨(p.1 : ℕ), Nat.pos_of_ne_zero (Nat.ne_of_gt p.1.pos)⟩ : ℕ+) = p.1 := by ext; rfl
        rw [hmk, coeffTensor_mul_monomial]
        simp only [zero_le, and_true, tsub_zero]
        by_cases hle : Finsupp.single p.1 (2 ^ p.2) ≤ e₁
        · rw [if_pos hle]
          have he1_eq : e₁ = Finsupp.single p.1 (2 ^ p.2) + (e₁ - Finsupp.single p.1 (2 ^ p.2)) := by
            ext k; have := hle k; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
          by_cases hdisj1 : Disjoint (monBitSet (Finsupp.single p.1 (2 ^ p.2)))
              (monBitSet (e₁ - Finsupp.single p.1 (2 ^ p.2)))
          · have hwt1 : mayWt e₁ = (2 * (p.1 : ℕ) - 1) + mayWt (e₁ - Finsupp.single p.1 (2 ^ p.2)) := by
              conv_lhs => rw [he1_eq]
              rw [(mayWt_add_eq_iff _ _).mpr hdisj1, mayWt_single_two_pow]
            have hsub_wt : mayWt (e₁ - Finsupp.single p.1 (2 ^ p.2)) + mayWt e₂ = mayWt (monOfBitSet S) := by
              omega
            rw [ih (e₁ - Finsupp.single p.1 (2 ^ p.2)) e₂ hsub_wt]
            have hmb1 : monBitSet e₁ = insert p (monBitSet (e₁ - Finsupp.single p.1 (2 ^ p.2))) := by
              conv_lhs => rw [he1_eq]
              rw [monBitSet_add_of_disjoint hdisj1, monBitSet_single_two_pow, ← Finset.insert_eq]
            have hp_not_sub : p ∉ monBitSet (e₁ - Finsupp.single p.1 (2 ^ p.2)) := by
              rw [monBitSet_single_two_pow, Finset.disjoint_singleton_left] at hdisj1
              exact hdisj1
            congr 1
            apply propext
            constructor
            · rintro ⟨hd, hu⟩
              have hp2 : p ∉ monBitSet e₂ := fun h => hp (hu ▸ Finset.mem_union_right _ h)
              refine ⟨hmb1 ▸ Finset.mem_insert_self p _, hp2, ?_, ?_⟩
              · rw [hmb1, Finset.disjoint_insert_left]; exact ⟨hp2, hd⟩
              · rw [hmb1, Finset.insert_union, hu]
            · rintro ⟨_, hp2, hd, hu⟩
              rw [hmb1, Finset.disjoint_insert_left] at hd
              rw [hmb1, Finset.insert_union] at hu
              refine ⟨hd.2, ?_⟩
              have hp_not_u : p ∉ monBitSet (e₁ - Finsupp.single p.1 (2 ^ p.2)) ∪ monBitSet e₂ := by
                simp [hp_not_sub, hp2]
              ext x
              have hx := Finset.ext_iff.mp hu x
              simp only [Finset.mem_insert] at hx
              constructor
              · intro hmem
                have hne : x ≠ p := fun heq => hp_not_u (heq ▸ hmem)
                exact (hx.mp (Or.inr hmem)).resolve_left hne
              · intro hmem
                have hne : x ≠ p := fun heq => hp (heq ▸ hmem)
                exact (hx.mpr (Or.inr hmem)).resolve_left hne
          · have hlt_wt : mayWt e₁ < (2 * (p.1 : ℕ) - 1) + mayWt (e₁ - Finsupp.single p.1 (2 ^ p.2)) := by
              have hle_wt := mayWt_add_le (Finsupp.single p.1 (2 ^ p.2)) (e₁ - Finsupp.single p.1 (2 ^ p.2))
              rw [← he1_eq, mayWt_single_two_pow] at hle_wt
              have hne_wt : mayWt e₁ ≠ (2 * (p.1 : ℕ) - 1) + mayWt (e₁ - Finsupp.single p.1 (2 ^ p.2)) := by
                intro heq
                apply hdisj1
                rw [← mayWt_add_eq_iff, ← he1_eq, mayWt_single_two_pow]
                exact heq
              omega
            have h0 : coeffTensor (e₁ - Finsupp.single p.1 (2 ^ p.2)) e₂
                (milnorComul (MvPolynomial.monomial (monOfBitSet S) 1)) = 0 := by
              by_contra hne
              have := (milnorComul_monDeg_and_mayWt (monOfBitSet S) _ _ hne).2
              omega
            rw [h0]
            have hfalse : ¬ (p ∈ monBitSet e₁ ∧ p ∉ monBitSet e₂ ∧
                Disjoint (monBitSet e₁) (monBitSet e₂) ∧ monBitSet e₁ ∪ monBitSet e₂ = insert p S) := by
              rintro ⟨hp1, _, _, _⟩
              apply hdisj1
              rw [monBitSet_single_two_pow, Finset.disjoint_singleton_left]
              rw [mem_monBitSet] at hp1 ⊢
              simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
              have hdiv : (e₁ p.1 - 2 ^ p.2) / 2 ^ p.2 = e₁ p.1 / 2 ^ p.2 - 1 := by
                have hge : 2 ^ p.2 ≤ e₁ p.1 := by simpa using hle p.1
                have hpos : 0 < 2 ^ p.2 := Nat.two_pow_pos p.2
                have hadd : e₁ p.1 = (e₁ p.1 - 2 ^ p.2) + 2 ^ p.2 := by omega
                conv_rhs => rw [hadd, Nat.add_div_right _ hpos]
                exact (Nat.add_sub_cancel _ 1).symm
              have hodd : (e₁ p.1 / 2 ^ p.2) % 2 = 1 := by
                rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at hp1
                cases Nat.mod_two_eq_zero_or_one (e₁ p.1 / 2 ^ p.2) with
                | inl h => simp [h] at hp1
                | inr h => exact h
              have h1 : (e₁ p.1 - 2 ^ p.2).testBit p.2 = false := by
                rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_comm, Nat.and_one_is_mod]
                have : (e₁ p.1 / 2 ^ p.2 - 1) % 2 = 0 := by omega
                simp [this]
              rw [h1]; exact Bool.false_ne_true
            rw [if_neg hfalse]
        · rw [if_neg hle]
          have hfalse : ¬ (p ∈ monBitSet e₁ ∧ p ∉ monBitSet e₂ ∧
              Disjoint (monBitSet e₁) (monBitSet e₂) ∧ monBitSet e₁ ∪ monBitSet e₂ = insert p S) := by
            rintro ⟨hp1, _, _, _⟩
            apply hle
            intro k
            by_cases hk : k = p.1
            · subst hk
              rw [Finsupp.single_eq_same]
              rw [mem_monBitSet] at hp1
              by_contra hlt
              push_neg at hlt
              have h0 : e₁ p.1 / 2 ^ p.2 = 0 := Nat.div_eq_of_lt hlt
              have hf : (e₁ p.1).testBit p.2 = false := by
                rw [Nat.testBit, Nat.shiftRight_eq_div_pow, h0]; rfl
              rw [hf] at hp1; exact Bool.false_ne_true hp1
            · rw [Finsupp.single_eq_of_ne (Ne.symm hk)]; exact Nat.zero_le _
          rw [if_neg hfalse]
      have hbp_term :
          coeffTensor e₁ e₂
            (((xi ((p.1 : ℕ) - (p.1 : ℕ)) ^ (2 ^ ((p.1 : ℕ) + p.2))) ⊗ₜ[ZMod 2] (xi (p.1 : ℕ) ^ (2 ^ p.2))) *
              milnorComul (MvPolynomial.monomial (monOfBitSet S) 1)) =
          if p ∉ monBitSet e₁ ∧ p ∈ monBitSet e₂ ∧ Disjoint (monBitSet e₁) (monBitSet e₂) ∧
             monBitSet e₁ ∪ monBitSet e₂ = insert p S then 1 else 0 := by
        simp only [Nat.sub_self]
        rw [xi_pow_eq_monomial 0 (2 ^ ((p.1 : ℕ) + p.2)), xi_pow_eq_monomial (p.1 : ℕ) (2 ^ p.2),
            dif_pos rfl, dif_neg (Nat.ne_of_gt p.1.pos)]
        have hmk : (⟨(p.1 : ℕ), Nat.pos_of_ne_zero (Nat.ne_of_gt p.1.pos)⟩ : ℕ+) = p.1 := by ext; rfl
        rw [hmk, coeffTensor_mul_monomial]
        simp only [zero_le, true_and, tsub_zero]
        by_cases hle : Finsupp.single p.1 (2 ^ p.2) ≤ e₂
        · rw [if_pos hle]
          have he2_eq : e₂ = Finsupp.single p.1 (2 ^ p.2) + (e₂ - Finsupp.single p.1 (2 ^ p.2)) := by
            ext k; have := hle k; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
          by_cases hdisj2 : Disjoint (monBitSet (Finsupp.single p.1 (2 ^ p.2)))
              (monBitSet (e₂ - Finsupp.single p.1 (2 ^ p.2)))
          · have hwt2 : mayWt e₂ = (2 * (p.1 : ℕ) - 1) + mayWt (e₂ - Finsupp.single p.1 (2 ^ p.2)) := by
              conv_lhs => rw [he2_eq]
              rw [(mayWt_add_eq_iff _ _).mpr hdisj2, mayWt_single_two_pow]
            have hsub_wt : mayWt e₁ + mayWt (e₂ - Finsupp.single p.1 (2 ^ p.2)) = mayWt (monOfBitSet S) := by
              omega
            rw [ih e₁ (e₂ - Finsupp.single p.1 (2 ^ p.2)) hsub_wt]
            have hmb2 : monBitSet e₂ = insert p (monBitSet (e₂ - Finsupp.single p.1 (2 ^ p.2))) := by
              conv_lhs => rw [he2_eq]
              rw [monBitSet_add_of_disjoint hdisj2, monBitSet_single_two_pow, ← Finset.insert_eq]
            have hp_not_sub : p ∉ monBitSet (e₂ - Finsupp.single p.1 (2 ^ p.2)) := by
              rw [monBitSet_single_two_pow, Finset.disjoint_singleton_left] at hdisj2
              exact hdisj2
            congr 1
            apply propext
            constructor
            · rintro ⟨hd, hu⟩
              have hp1 : p ∉ monBitSet e₁ := fun h => hp (hu ▸ Finset.mem_union_left _ h)
              refine ⟨hp1, hmb2 ▸ Finset.mem_insert_self p _, ?_, ?_⟩
              · rw [hmb2, Finset.disjoint_insert_right]; exact ⟨hp1, hd⟩
              · rw [hmb2, Finset.union_insert, hu]
            · rintro ⟨hp1, _, hd, hu⟩
              rw [hmb2, Finset.disjoint_insert_right] at hd
              rw [hmb2, Finset.union_insert] at hu
              refine ⟨hd.2, ?_⟩
              have hp_not_u : p ∉ monBitSet e₁ ∪ monBitSet (e₂ - Finsupp.single p.1 (2 ^ p.2)) := by
                simp [hp1, hp_not_sub]
              ext x
              have hx := Finset.ext_iff.mp hu x
              simp only [Finset.mem_insert] at hx
              constructor
              · intro hmem
                have hne : x ≠ p := fun heq => hp_not_u (heq ▸ hmem)
                exact (hx.mp (Or.inr hmem)).resolve_left hne
              · intro hmem
                have hne : x ≠ p := fun heq => hp (heq ▸ hmem)
                exact (hx.mpr (Or.inr hmem)).resolve_left hne
          · have hlt_wt : mayWt e₂ < (2 * (p.1 : ℕ) - 1) + mayWt (e₂ - Finsupp.single p.1 (2 ^ p.2)) := by
              have hle_wt := mayWt_add_le (Finsupp.single p.1 (2 ^ p.2)) (e₂ - Finsupp.single p.1 (2 ^ p.2))
              rw [← he2_eq, mayWt_single_two_pow] at hle_wt
              have hne_wt : mayWt e₂ ≠ (2 * (p.1 : ℕ) - 1) + mayWt (e₂ - Finsupp.single p.1 (2 ^ p.2)) := by
                intro heq
                apply hdisj2
                rw [← mayWt_add_eq_iff, ← he2_eq, mayWt_single_two_pow]
                exact heq
              omega
            have h0 : coeffTensor e₁ (e₂ - Finsupp.single p.1 (2 ^ p.2))
                (milnorComul (MvPolynomial.monomial (monOfBitSet S) 1)) = 0 := by
              by_contra hne
              have := (milnorComul_monDeg_and_mayWt (monOfBitSet S) _ _ hne).2
              omega
            rw [h0]
            have hfalse : ¬ (p ∉ monBitSet e₁ ∧ p ∈ monBitSet e₂ ∧
                Disjoint (monBitSet e₁) (monBitSet e₂) ∧ monBitSet e₁ ∪ monBitSet e₂ = insert p S) := by
              rintro ⟨_, hp2, _, _⟩
              apply hdisj2
              rw [monBitSet_single_two_pow, Finset.disjoint_singleton_left]
              rw [mem_monBitSet] at hp2 ⊢
              simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
              have hdiv : (e₂ p.1 - 2 ^ p.2) / 2 ^ p.2 = e₂ p.1 / 2 ^ p.2 - 1 := by
                have hge : 2 ^ p.2 ≤ e₂ p.1 := by simpa using hle p.1
                have hpos : 0 < 2 ^ p.2 := Nat.two_pow_pos p.2
                have hadd : e₂ p.1 = (e₂ p.1 - 2 ^ p.2) + 2 ^ p.2 := by omega
                conv_rhs => rw [hadd, Nat.add_div_right _ hpos]
                exact (Nat.add_sub_cancel _ 1).symm
              have hodd : (e₂ p.1 / 2 ^ p.2) % 2 = 1 := by
                rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at hp2
                cases Nat.mod_two_eq_zero_or_one (e₂ p.1 / 2 ^ p.2) with
                | inl h => simp [h] at hp2
                | inr h => exact h
              have h1 : (e₂ p.1 - 2 ^ p.2).testBit p.2 = false := by
                rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_comm, Nat.and_one_is_mod]
                have : (e₂ p.1 / 2 ^ p.2 - 1) % 2 = 0 := by omega
                simp [this]
              rw [h1]; exact Bool.false_ne_true
            rw [if_neg hfalse]
        · rw [if_neg hle]
          have hfalse : ¬ (p ∉ monBitSet e₁ ∧ p ∈ monBitSet e₂ ∧
              Disjoint (monBitSet e₁) (monBitSet e₂) ∧ monBitSet e₁ ∪ monBitSet e₂ = insert p S) := by
            rintro ⟨_, hp2, _, _⟩
            apply hle
            intro k
            by_cases hk : k = p.1
            · subst hk
              rw [Finsupp.single_eq_same]
              rw [mem_monBitSet] at hp2
              by_contra hlt
              push_neg at hlt
              have h0 : e₂ p.1 / 2 ^ p.2 = 0 := Nat.div_eq_of_lt hlt
              have hf : (e₂ p.1).testBit p.2 = false := by
                rw [Nat.testBit, Nat.shiftRight_eq_div_pow, h0]; rfl
              rw [hf] at hp2; exact Bool.false_ne_true hp2
            · rw [Finsupp.single_eq_of_ne (Ne.symm hk)]; exact Nat.zero_le _
          rw [if_neg hfalse]
      rw [hb0_term, hbp_term]
      by_cases hcond : Disjoint (monBitSet e₁) (monBitSet e₂) ∧ monBitSet e₁ ∪ monBitSet e₂ = insert p S
      · rw [if_pos hcond]
        have hp_in : p ∈ monBitSet e₁ ∪ monBitSet e₂ := hcond.2 ▸ Finset.mem_insert_self p S
        rcases Finset.mem_union.mp hp_in with hp1 | hp2
        · have hp2 : p ∉ monBitSet e₂ := Finset.disjoint_left.mp hcond.1 hp1
          simp [hp1, hp2, hcond]
        · have hp1 : p ∉ monBitSet e₁ := Finset.disjoint_right.mp hcond.1 hp2
          simp [hp1, hp2, hcond]
      · rw [if_neg hcond]
        have hf1 : ¬ (p ∈ monBitSet e₁ ∧ p ∉ monBitSet e₂ ∧
            Disjoint (monBitSet e₁) (monBitSet e₂) ∧ monBitSet e₁ ∪ monBitSet e₂ = insert p S) :=
          fun h => hcond ⟨h.2.2.1, h.2.2.2⟩
        have hf2 : ¬ (p ∉ monBitSet e₁ ∧ p ∈ monBitSet e₂ ∧
            Disjoint (monBitSet e₁) (monBitSet e₂) ∧ monBitSet e₁ ∪ monBitSet e₂ = insert p S) :=
          fun h => hcond ⟨h.2.2.1, h.2.2.2⟩
        rw [if_neg hf1, if_neg hf2, add_zero]
  have := hS (monBitSet e) e₁ e₂ (by rwa [monOfBitSet_monBitSet])
  rwa [monOfBitSet_monBitSet] at this

/-! ### Section 4: Exterior `H^2` Reduction and Symmetrized Singleton Functional `pi3` -/

private abbrev Gen := ℕ+ × ℕ

private lemma monAug_coe (e : ℕ+ →₀ ℕ) (he : e ≠ 0) :
    (monAug e he).1 = MvPolynomial.monomial e (1 : ZMod 2) := rfl

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma monBitSet_genMon (p : Gen) : monBitSet (genMon p) = {p} :=
  monBitSet_single_two_pow p.1 p.2

private lemma genMon_inj {p q : Gen} (h : genMon p = genMon q) : p = q := by
  have h1 : ({p} : Finset Gen) = {q} := by
    rw [← monBitSet_genMon p, ← monBitSet_genMon q, h]
  exact Finset.singleton_injective h1

private lemma mayWt_genMon (p : Gen) : mayWt (genMon p) = 2 * (p.1 : ℕ) - 1 :=
  mayWt_single_two_pow p.1 p.2

private lemma monDeg_genMon (p : Gen) : monDeg (genMon p) = 2 ^ p.2 * (2 ^ (p.1 : ℕ) - 1) :=
  monDeg_single p.1 (2 ^ p.2)

private lemma monOfBitSet_singleton (p : Gen) : monOfBitSet {p} = genMon p := by
  simp [monOfBitSet, genMon]

/-- Total linear order on `Gen = ℕ+ × ℕ` (lexicographic). -/
private def genLe (p q : Gen) : Prop :=
  (p.1 : ℕ) < (q.1 : ℕ) ∨ ((p.1 : ℕ) = (q.1 : ℕ) ∧ p.2 ≤ q.2)

private lemma genLe_refl (p : Gen) : genLe p p := Or.inr ⟨rfl, le_refl _⟩

private lemma genLe_trans {p q r : Gen} (h1 : genLe p q) (h2 : genLe q r) : genLe p r := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2a ▸ h1)
  · exact Or.inl (h1a ▸ h2)
  · exact Or.inr ⟨h1a.trans h2a, le_trans h1b h2b⟩

private lemma genLe_antisymm {p q : Gen} (h1 : genLe p q) (h2 : genLe q p) : p = q := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
  · omega
  · omega
  · omega
  · exact Prod.ext (PNat.eq h1a) (le_antisymm h1b h2b)

private lemma genLe_total (p q : Gen) : genLe p q ∨ genLe q p := by
  rcases lt_trichotomy (p.1 : ℕ) (q.1 : ℕ) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total p.2 q.2 with h2 | h2
    · exact Or.inl (Or.inr ⟨h, h2⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
  · exact Or.inr (Or.inl h)

private lemma exists_genMin (S : Finset Gen) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, genLe m x := by
  induction S using Finset.induction_on with
  | empty => simp at hS
  | @insert g S _ ih =>
    by_cases hSe : S.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih hSe
      rcases genLe_total g m with hle | hle
      · refine ⟨g, Finset.mem_insert_self g S, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact genLe_refl _
        · exact genLe_trans hle (hmin x hxS)
      · refine ⟨m, Finset.mem_insert_of_mem hm, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact hle
        · exact hmin x hxS
    · rw [Finset.not_nonempty_iff_eq_empty] at hSe
      subst hSe
      exact ⟨g, Finset.mem_singleton_self g, fun x hx => by
        rw [Finset.mem_singleton.mp hx]; exact genLe_refl _⟩

private noncomputable def genMin (S : Finset Gen) (hS : S.Nonempty) : Gen :=
  Classical.choose (exists_genMin S hS)

private lemma genMin_mem (S : Finset Gen) (hS : S.Nonempty) : genMin S hS ∈ S :=
  (Classical.choose_spec (exists_genMin S hS)).1

private lemma genMin_le (S : Finset Gen) (hS : S.Nonempty) {x : Gen} (hx : x ∈ S) :
    genLe (genMin S hS) x :=
  (Classical.choose_spec (exists_genMin S hS)).2 x hx

private lemma genMin_eq_of_le (S : Finset Gen) (hS : S.Nonempty) {m : Gen}
    (hm : m ∈ S) (hle : ∀ x ∈ S, genLe m x) : genMin S hS = m :=
  genLe_antisymm (genMin_le S hS hm) (hle (genMin S hS) (genMin_mem S hS))

/-- Support representation of a `CobarTerm 2` element. -/
private def SupportOf (w : CobarTerm 2) (s : Finset ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ))) : Prop :=
  (∀ p ∈ s, p.1 ≠ 0 ∧ p.2 ≠ 0) ∧
  w = ∑ p ∈ s, bar2 (monAug0 p.1) (monAug0 p.2)

private lemma coeff2_of_supportOf {w : CobarTerm 2} {s : Finset ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ))}
    (hs : SupportOf w s) (e₁ e₂ : ℕ+ →₀ ℕ) :
    coeff2 e₁ e₂ w = if (e₁, e₂) ∈ s then 1 else 0 := by
  rw [hs.2]
  exact coeff2_sum_monAug0 s hs.1 e₁ e₂

private lemma mem_supportOf_iff {w : CobarTerm 2} {s : Finset ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ))}
    (hs : SupportOf w s) (e₁ e₂ : ℕ+ →₀ ℕ) :
    (e₁, e₂) ∈ s ↔ coeff2 e₁ e₂ w ≠ 0 := by
  rw [coeff2_of_supportOf hs]
  split_ifs with h <;> simp [h]

private def HomogDeg2 (D : ℕ) (w : CobarTerm 2) : Prop :=
  ∀ e₁ e₂, coeff2 e₁ e₂ w ≠ 0 → monDeg e₁ + monDeg e₂ = D

private def MayWtLe2 (W : ℕ) (w : CobarTerm 2) : Prop :=
  ∀ e₁ e₂, coeff2 e₁ e₂ w ≠ 0 → mayWt e₁ + mayWt e₂ ≤ W

private lemma cobarDiff2_comp_cobarDiff1 (u : CobarTerm 1) :
    cobarDiff 2 (cobarDiff 1 u) = 0 := by
  have h := LinearMap.ext_iff.mp (cobarDiff_comp_cobarDiff 1) u
  simpa using h

/-- Restrict `w : CobarTerm 2` to its homogeneous component of internal degree `D`.
This preserves `coeff3 e₁ e₂ e₃ (cobarDiff 2 w)` whenever `monDeg e₁ + monDeg e₂ + monDeg e₃ = D`. -/
private lemma exists_homogDeg2_same_diff (D : ℕ) (w : CobarTerm 2) :
    ∃ wD : CobarTerm 2,
      HomogDeg2 D wD ∧
      (∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
        monDeg e₁ + monDeg e₂ + monDeg e₃ = D →
        coeff3 e₁ e₂ e₃ (cobarDiff 2 wD) = coeff3 e₁ e₂ e₃ (cobarDiff 2 w)) ∧
      (∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
        monDeg e₁ + monDeg e₂ + monDeg e₃ ≠ D →
        coeff3 e₁ e₂ e₃ (cobarDiff 2 wD) = 0) := by
  classical
  obtain ⟨s, hs_ne, hw⟩ := cobarTerm2_eq_sum w
  let sD := s.filter (fun p => monDeg p.1 + monDeg p.2 = D)
  let sRest := s.filter (fun p => monDeg p.1 + monDeg p.2 ≠ D)
  let wD : CobarTerm 2 := ∑ p ∈ sD, bar2 (monAug0 p.1) (monAug0 p.2)
  have hsD_ne : ∀ p ∈ sD, p.1 ≠ 0 ∧ p.2 ≠ 0 := fun p hp => hs_ne p (Finset.mem_filter.mp hp).1
  have hsRest_ne : ∀ p ∈ sRest, p.1 ≠ 0 ∧ p.2 ≠ 0 := fun p hp => hs_ne p (Finset.mem_filter.mp hp).1
  have hterm_zero : ∀ (a b e₁ e₂ e₃ : ℕ+ →₀ ℕ), a ≠ 0 → b ≠ 0 → e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
      monDeg a + monDeg b ≠ monDeg e₁ + monDeg e₂ + monDeg e₃ →
      coeff3 e₁ e₂ e₃ (cobarDiff 2 (bar2 (monAug0 a) (monAug0 b))) = 0 := by
    intro a b e₁ e₂ e₃ ha hb he₁ he₂ he₃ hdeg
    rw [coeff3_cobarDiff2_bar2 he₁ he₂ he₃]
    have h1 : coeffTensor e₁ e₂ (milnorComul (monAug0 a).1) * coeffAug e₃ (monAug0 b) = 0 := by
      rw [coeffAug_monAug0 e₃ b hb]
      split_ifs with hbe
      · subst hbe
        rw [mul_one, monAug0, dif_neg ha]
        by_contra hne
        have hd := (milnorComul_monDeg_and_mayWt a e₁ e₂ hne).1
        omega
      · exact mul_zero _
    have h2 : coeffAug e₁ (monAug0 a) * coeffTensor e₂ e₃ (milnorComul (monAug0 b).1) = 0 := by
      rw [coeffAug_monAug0 e₁ a ha]
      split_ifs with hae
      · subst hae
        rw [one_mul, monAug0, dif_neg hb]
        by_contra hne
        have hd := (milnorComul_monDeg_and_mayWt b e₂ e₃ hne).1
        omega
      · exact zero_mul _
    rw [h1, h2, add_zero]
  refine ⟨wD, ?_, ?_, ?_⟩
  · intro e₁ e₂ hne
    rw [coeff2_sum_monAug0 sD hsD_ne] at hne
    split_ifs at hne with hmem
    · exact (Finset.mem_filter.mp hmem).2
    · exact (hne rfl).elim
  · intro e₁ e₂ e₃ he₁ he₂ he₃ hdeg
    have hsplit : w = wD + ∑ p ∈ sRest, bar2 (monAug0 p.1) (monAug0 p.2) := by
      rw [hw]
      exact (Finset.sum_filter_add_sum_filter_not s (fun p => monDeg p.1 + monDeg p.2 = D) _).symm
    rw [hsplit, map_add, map_add]
    have hrest : coeff3 e₁ e₂ e₃ (cobarDiff 2 (∑ p ∈ sRest, bar2 (monAug0 p.1) (monAug0 p.2))) = 0 := by
      rw [map_sum, map_sum]
      apply Finset.sum_eq_zero
      intro p hp
      have hp_ne := hsRest_ne p hp
      have hp_deg := (Finset.mem_filter.mp hp).2
      exact hterm_zero p.1 p.2 e₁ e₂ e₃ hp_ne.1 hp_ne.2 he₁ he₂ he₃ (by omega)
    rw [hrest, add_zero]
  · intro e₁ e₂ e₃ he₁ he₂ he₃ hdeg
    change coeff3 e₁ e₂ e₃ (cobarDiff 2 (∑ p ∈ sD, bar2 (monAug0 p.1) (monAug0 p.2))) = 0
    rw [map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro p hp
    have hp_ne := hsD_ne p hp
    have hp_deg := (Finset.mem_filter.mp hp).2
    exact hterm_zero p.1 p.2 e₁ e₂ e₃ hp_ne.1 hp_ne.2 he₁ he₂ he₃ (by omega)

/-- Exact formula for `coeff3 e₁ e₂ e₃ (cobarDiff 2 w)` at top May weight `W`. -/
private lemma coeff3_cobarDiff2_topWt {W : ℕ} {w : CobarTerm 2} (hW : MayWtLe2 W w)
    {e₁ e₂ e₃ : ℕ+ →₀ ℕ} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (he₃ : e₃ ≠ 0)
    (hwt : mayWt e₁ + mayWt e₂ + mayWt e₃ = W) :
    coeff3 e₁ e₂ e₃ (cobarDiff 2 w) =
      (if Disjoint (monBitSet e₁) (monBitSet e₂) then coeff2 (e₁ + e₂) e₃ w else 0) +
      (if Disjoint (monBitSet e₂) (monBitSet e₃) then coeff2 e₁ (e₂ + e₃) w else 0) := by
  classical
  obtain ⟨s, hs_ne, hw⟩ := cobarTerm2_eq_sum w
  have hs : SupportOf w s := ⟨hs_ne, hw⟩
  rw [hw, map_sum, map_sum]
  have hterm : ∀ p ∈ s,
      coeff3 e₁ e₂ e₃ (cobarDiff 2 (bar2 (monAug0 p.1) (monAug0 p.2))) =
        (if Disjoint (monBitSet e₁) (monBitSet e₂) ∧ p = (e₁ + e₂, e₃) then 1 else 0) +
        (if Disjoint (monBitSet e₂) (monBitSet e₃) ∧ p = (e₁, e₂ + e₃) then 1 else 0) := by
    intro p hp
    have hp_ne := hs_ne p hp
    have hp_wt : mayWt p.1 + mayWt p.2 ≤ W := hW p.1 p.2 ((mem_supportOf_iff hs p.1 p.2).mp hp)
    rw [coeff3_cobarDiff2_bar2 he₁ he₂ he₃]
    congr 1
    · rw [coeffAug_monAug0 e₃ p.2 hp_ne.2]
      by_cases h2 : p.2 = e₃
      · rw [if_pos h2, mul_one, monAug0, dif_neg hp_ne.1, monAug_coe]
        by_cases hwt1 : mayWt e₁ + mayWt e₂ = mayWt p.1
        · rw [milnorComul_mayWt_eq p.1 e₁ e₂ hwt1]
          congr 1
          apply propext
          constructor
          · rintro ⟨hd, hu⟩
            refine ⟨hd, Prod.ext ?_ h2⟩
            rw [← monOfBitSet_monBitSet p.1, ← hu, ← monBitSet_add_of_disjoint hd, monOfBitSet_monBitSet]
          · rintro ⟨hd, hpeq⟩
            have h1 : p.1 = e₁ + e₂ := congrArg Prod.fst hpeq
            exact ⟨hd, h1 ▸ (monBitSet_add_of_disjoint hd).symm⟩
        · have hzero : coeffTensor e₁ e₂ (milnorComul (MvPolynomial.monomial p.1 1)) = 0 := by
            by_contra hne
            have := (milnorComul_monDeg_and_mayWt p.1 e₁ e₂ hne).2
            rw [h2] at hp_wt
            omega
          rw [hzero]
          have hfalse : ¬ (Disjoint (monBitSet e₁) (monBitSet e₂) ∧ p = (e₁ + e₂, e₃)) := by
            rintro ⟨hd, hpeq⟩
            have h1 : p.1 = e₁ + e₂ := congrArg Prod.fst hpeq
            apply hwt1
            rw [h1, (mayWt_add_eq_iff e₁ e₂).mpr hd]
          rw [if_neg hfalse]
      · rw [if_neg h2, mul_zero]
        have hfalse : ¬ (Disjoint (monBitSet e₁) (monBitSet e₂) ∧ p = (e₁ + e₂, e₃)) :=
          fun h => h2 (congrArg Prod.snd h.2)
        rw [if_neg hfalse]
    · rw [coeffAug_monAug0 e₁ p.1 hp_ne.1]
      by_cases h1 : p.1 = e₁
      · rw [if_pos h1, one_mul, monAug0, dif_neg hp_ne.2, monAug_coe]
        by_cases hwt2 : mayWt e₂ + mayWt e₃ = mayWt p.2
        · rw [milnorComul_mayWt_eq p.2 e₂ e₃ hwt2]
          congr 1
          apply propext
          constructor
          · rintro ⟨hd, hu⟩
            refine ⟨hd, Prod.ext h1 ?_⟩
            rw [← monOfBitSet_monBitSet p.2, ← hu, ← monBitSet_add_of_disjoint hd, monOfBitSet_monBitSet]
          · rintro ⟨hd, hpeq⟩
            have h2 : p.2 = e₂ + e₃ := congrArg Prod.snd hpeq
            exact ⟨hd, h2 ▸ (monBitSet_add_of_disjoint hd).symm⟩
        · have hzero : coeffTensor e₂ e₃ (milnorComul (MvPolynomial.monomial p.2 1)) = 0 := by
            by_contra hne
            have := (milnorComul_monDeg_and_mayWt p.2 e₂ e₃ hne).2
            rw [h1] at hp_wt
            omega
          rw [hzero]
          have hfalse : ¬ (Disjoint (monBitSet e₂) (monBitSet e₃) ∧ p = (e₁, e₂ + e₃)) := by
            rintro ⟨hd, hpeq⟩
            have h2 : p.2 = e₂ + e₃ := congrArg Prod.snd hpeq
            apply hwt2
            rw [h2, (mayWt_add_eq_iff e₂ e₃).mpr hd]
          rw [if_neg hfalse]
      · rw [if_neg h1, zero_mul]
        have hfalse : ¬ (Disjoint (monBitSet e₂) (monBitSet e₃) ∧ p = (e₁, e₂ + e₃)) :=
          fun h => h1 (congrArg Prod.fst h.2)
        rw [if_neg hfalse]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  · by_cases hd : Disjoint (monBitSet e₁) (monBitSet e₂)
    · rw [if_pos hd, ← hw, coeff2_of_supportOf hs]
      simp [hd]
    · rw [if_neg hd]
      simp [hd]
  · by_cases hd : Disjoint (monBitSet e₂) (monBitSet e₃)
    · rw [if_pos hd, ← hw, coeff2_of_supportOf hs]
      simp [hd]
    · rw [if_neg hd]
      simp [hd]

/-- Exterior `H^2` reduction: if `cobarDiff 2 w` vanishes at top May weight `W`,
then adding `cobarDiff 1 u` reduces the weight-`W` layer of `w` to ordered singleton pairs
`bar2 (genAug p) (genAug q)` with `genLe p q`. -/
private lemma exists_reduced_top_weight {D W : ℕ} {w : CobarTerm 2}
    (hD : HomogDeg2 D w) (hW : MayWtLe2 W w)
    (htop : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
      mayWt e₁ + mayWt e₂ + mayWt e₃ = W → coeff3 e₁ e₂ e₃ (cobarDiff 2 w) = 0) :
    ∃ w' : CobarTerm 2,
      HomogDeg2 D w' ∧
      MayWtLe2 W w' ∧
      cobarDiff 2 w' = cobarDiff 2 w ∧
      (∀ e₁ e₂ : ℕ+ →₀ ℕ, mayWt e₁ + mayWt e₂ = W → coeff2 e₁ e₂ w' ≠ 0 →
        ∃ p q : Gen, e₁ = genMon p ∧ e₂ = genMon q ∧ genLe p q) := by
  classical
  obtain ⟨s, hs_ne, hw⟩ := cobarTerm2_eq_sum w
  have hs : SupportOf w s := ⟨hs_ne, hw⟩
  -- Cocycle equations on the top weight-W layer
  have hcocycle : ∀ (X Y Z : Finset Gen), X.Nonempty → Y.Nonempty → Z.Nonempty →
      mayWt (monOfBitSet X) + mayWt (monOfBitSet Y) + mayWt (monOfBitSet Z) = W →
      (if Disjoint X Y then coeff2 (monOfBitSet (X ∪ Y)) (monOfBitSet Z) w else 0) =
      (if Disjoint Y Z then coeff2 (monOfBitSet X) (monOfBitSet (Y ∪ Z)) w else 0) := by
    intro X Y Z hX hY hZ hwt
    have heX : monOfBitSet X ≠ 0 := by
      intro h0
      have := monBitSet_monOfBitSet X
      rw [h0, monBitSet_zero] at this
      exact hX.ne_empty this.symm
    have heY : monOfBitSet Y ≠ 0 := by
      intro h0
      have := monBitSet_monOfBitSet Y
      rw [h0, monBitSet_zero] at this
      exact hY.ne_empty this.symm
    have heZ : monOfBitSet Z ≠ 0 := by
      intro h0
      have := monBitSet_monOfBitSet Z
      rw [h0, monBitSet_zero] at this
      exact hZ.ne_empty this.symm
    have h0 := htop (monOfBitSet X) (monOfBitSet Y) (monOfBitSet Z) heX heY heZ hwt
    rw [coeff3_cobarDiff2_topWt hW heX heY heZ hwt] at h0
    rw [monBitSet_monOfBitSet, monBitSet_monOfBitSet, monBitSet_monOfBitSet] at h0
    have hXY : Disjoint X Y → monOfBitSet X + monOfBitSet Y = monOfBitSet (X ∪ Y) := fun hd => by
      rw [monOfBitSet, monOfBitSet, monOfBitSet, Finset.sum_union hd]
    have hYZ : Disjoint Y Z → monOfBitSet Y + monOfBitSet Z = monOfBitSet (Y ∪ Z) := fun hd => by
      rw [monOfBitSet, monOfBitSet, monOfBitSet, Finset.sum_union hd]
    have hLHS : (if Disjoint X Y then coeff2 (monOfBitSet X + monOfBitSet Y) (monOfBitSet Z) w else 0) =
        (if Disjoint X Y then coeff2 (monOfBitSet (X ∪ Y)) (monOfBitSet Z) w else 0) := by
      split_ifs with hd
      · rw [hXY hd]
      · rfl
    have hRHS : (if Disjoint Y Z then coeff2 (monOfBitSet X) (monOfBitSet Y + monOfBitSet Z) w else 0) =
        (if Disjoint Y Z then coeff2 (monOfBitSet X) (monOfBitSet (Y ∪ Z)) w else 0) := by
      split_ifs with hd
      · rw [hYZ hd]
      · rfl
    rw [hLHS, hRHS] at h0
    exact zmod2_eq_of_add_eq_zero h0
  -- Helper: any disjoint split (A, B) of S with |S| ≥ 3 has the same coeff2 as ({min S}, S \ {min S})
  have hcard3 : ∀ (A B : Finset Gen) (hA : A.Nonempty), B.Nonempty → Disjoint A B →
      3 ≤ (A ∪ B).card →
      mayWt (monOfBitSet A) + mayWt (monOfBitSet B) = W →
      coeff2 (monOfBitSet A) (monOfBitSet B) w =
        coeff2 (genMon (genMin (A ∪ B) (hA.mono Finset.subset_union_left)))
          (monOfBitSet ((A ∪ B).erase (genMin (A ∪ B) (hA.mono Finset.subset_union_left)))) w := by
    intro A B hA hB hAB hcard hwt
    let S := A ∪ B
    have hS : S.Nonempty := hA.mono Finset.subset_union_left
    let x₀ := genMin S hS
    have hx₀ : x₀ ∈ S := genMin_mem S hS
    have hmay_union : ∀ (U V : Finset Gen), Disjoint U V →
        mayWt (monOfBitSet (U ∪ V)) = mayWt (monOfBitSet U) + mayWt (monOfBitSet V) := fun U V hd => by
      rw [monOfBitSet, Finset.sum_union hd]
      change mayWt (monOfBitSet U + monOfBitSet V) = _
      rw [(mayWt_add_eq_iff _ _).mpr]
      rw [monBitSet_monOfBitSet, monBitSet_monOfBitSet]; exact hd
    -- Sub-helper when x₀ ∈ U
    have hleft : ∀ (U V : Finset Gen), U.Nonempty → V.Nonempty → Disjoint U V →
        U ∪ V = S → x₀ ∈ U → mayWt (monOfBitSet U) + mayWt (monOfBitSet V) = W →
        coeff2 (monOfBitSet U) (monOfBitSet V) w =
          coeff2 (genMon x₀) (monOfBitSet (S.erase x₀)) w := by
      intro U V hU hV hUV hUS hxU hwtUV
      by_cases hU1 : U = {x₀}
      · subst hU1
        have hVeq : V = S.erase x₀ := by
          rw [← hUS, Finset.erase_union_distrib, Finset.erase_singleton, Finset.empty_union,
            Finset.erase_eq_of_not_mem (Finset.disjoint_singleton_left.mp hUV)]
        rw [monOfBitSet_singleton, hVeq]
      · have hUe : (U.erase x₀).Nonempty := by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          apply hU1
          ext y
          simp only [Finset.mem_singleton]
          constructor
          · intro hy
            by_contra hyne
            have : y ∈ U.erase x₀ := Finset.mem_erase.mpr ⟨hyne, hy⟩
            rw [hne] at this; simp at this
          · rintro rfl; exact hxU
        have hd1 : Disjoint ({x₀} : Finset Gen) (U.erase x₀) := by simp
        have hd2 : Disjoint (U.erase x₀) V := hUV.mono_left (Finset.erase_subset _ _)
        have hu1 : ({x₀} : Finset Gen) ∪ U.erase x₀ = U := by
          rw [← Finset.insert_eq, Finset.insert_erase hxU]
        have hu2 : (U.erase x₀) ∪ V = S.erase x₀ := by
          rw [← hUS, Finset.erase_union_distrib,
            Finset.erase_eq_of_not_mem (Finset.disjoint_left.mp hUV hxU)]
        have hwt3 : mayWt (monOfBitSet {x₀}) + mayWt (monOfBitSet (U.erase x₀)) + mayWt (monOfBitSet V) = W := by
          rw [← hmay_union {x₀} (U.erase x₀) hd1, hu1]; exact hwtUV
        have hcoc := hcocycle {x₀} (U.erase x₀) V (Finset.singleton_nonempty x₀) hUe hV hwt3
        rw [if_pos hd1, if_pos hd2, hu1, hu2, monOfBitSet_singleton] at hcoc
        exact hcoc
    -- Sub-helper when x₀ ∈ V and V ≠ {x₀}
    have hright_big : ∀ (U V : Finset Gen), U.Nonempty → V.Nonempty → Disjoint U V →
        U ∪ V = S → x₀ ∈ V → V ≠ {x₀} → mayWt (monOfBitSet U) + mayWt (monOfBitSet V) = W →
        coeff2 (monOfBitSet U) (monOfBitSet V) w =
          coeff2 (genMon x₀) (monOfBitSet (S.erase x₀)) w := by
      intro U V hU hV hUV hUS hxV hV1 hwtUV
      have hVe : (V.erase x₀).Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        apply hV1
        ext y; simp only [Finset.mem_singleton]
        constructor
        · intro hy
          by_contra hyne
          have : y ∈ V.erase x₀ := Finset.mem_erase.mpr ⟨hyne, hy⟩
          rw [hne] at this; simp at this
        · rintro rfl; exact hxV
      have hd1 : Disjoint U ({x₀} : Finset Gen) :=
        Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hUV hxV)
      have hd2 : Disjoint ({x₀} : Finset Gen) (V.erase x₀) := by simp
      have hu2 : ({x₀} : Finset Gen) ∪ V.erase x₀ = V := by
        rw [← Finset.insert_eq, Finset.insert_erase hxV]
      have hwt3 : mayWt (monOfBitSet U) + mayWt (monOfBitSet {x₀}) + mayWt (monOfBitSet (V.erase x₀)) = W := by
        rw [add_assoc, ← hmay_union {x₀} (V.erase x₀) hd2, hu2]; exact hwtUV
      have hcoc := hcocycle U {x₀} (V.erase x₀) hU (Finset.singleton_nonempty x₀) hVe hwt3
      rw [if_pos hd1, if_pos hd2, hu2] at hcoc
      rw [← hcoc]
      have hd_new : Disjoint (U ∪ {x₀}) (V.erase x₀) := by
        rw [Finset.disjoint_union_left]
        exact ⟨hUV.mono_right (Finset.erase_subset _ _), hd2⟩
      have hu_new : (U ∪ {x₀}) ∪ V.erase x₀ = S := by
        rw [Finset.union_assoc, hu2, hUS]
      have hwt_new : mayWt (monOfBitSet (U ∪ {x₀})) + mayWt (monOfBitSet (V.erase x₀)) = W := by
        rw [hmay_union U {x₀} hd1]; exact hwt3
      exact hleft (U ∪ {x₀}) (V.erase x₀) (hU.mono Finset.subset_union_left) hVe
        hd_new hu_new (Finset.mem_union_right _ (Finset.mem_singleton_self x₀)) hwt_new
    rcases Finset.mem_union.mp hx₀ with hxA | hxB
    · exact hleft A B hA hB hAB rfl hxA hwt
    · by_cases hB1 : B = {x₀}
      · have hAcard : 2 ≤ A.card := by
          have h1 := Finset.card_union_of_disjoint hAB
          have h2 : B.card = 1 := by rw [hB1, Finset.card_singleton]
          omega
        obtain ⟨a, ha⟩ := hA
        have hAe : (A.erase a).Nonempty := by
          have : 0 < (A.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
          exact Finset.card_pos.mp this
        have hd1 : Disjoint ({a} : Finset Gen) (A.erase a) := by simp
        have hd2 : Disjoint (A.erase a) ({x₀} : Finset Gen) := by
          rw [← hB1]; exact hAB.mono_left (Finset.erase_subset _ _)
        have hu1 : ({a} : Finset Gen) ∪ A.erase a = A := by
          rw [← Finset.insert_eq, Finset.insert_erase ha]
        have hwt3 : mayWt (monOfBitSet {a}) + mayWt (monOfBitSet (A.erase a)) + mayWt (monOfBitSet {x₀}) = W := by
          rw [← hmay_union {a} (A.erase a) hd1, hu1, ← hB1]; exact hwt
        have hcoc := hcocycle {a} (A.erase a) {x₀} (Finset.singleton_nonempty a) hAe (Finset.singleton_nonempty x₀) hwt3
        rw [if_pos hd1, if_pos hd2, hu1] at hcoc
        conv_lhs => rw [hB1]
        rw [hcoc]
        have hd_new : Disjoint ({a} : Finset Gen) (A.erase a ∪ {x₀}) := by
          rw [Finset.disjoint_union_right]
          exact ⟨hd1, hB1 ▸ hAB.mono_left (Finset.singleton_subset_iff.mpr ha)⟩
        have hu_new : ({a} : Finset Gen) ∪ (A.erase a ∪ {x₀}) = S := by
          rw [← Finset.union_assoc, hu1, ← hB1]
        have hV_ne : A.erase a ∪ {x₀} ≠ {x₀} := by
          intro heq
          obtain ⟨y, hy⟩ := hAe
          have hy1 : y ∈ ({x₀} : Finset Gen) := heq ▸ Finset.mem_union_left _ hy
          rw [Finset.mem_singleton] at hy1
          exact Finset.disjoint_right.mp hAB (hB1 ▸ Finset.mem_singleton_self x₀) (hy1 ▸ Finset.mem_of_mem_erase hy)
        have hwt_new : mayWt (monOfBitSet {a}) + mayWt (monOfBitSet (A.erase a ∪ {x₀})) = W := by
          rw [hmay_union (A.erase a) {x₀} hd2, ← add_assoc]; exact hwt3
        exact hright_big {a} (A.erase a ∪ {x₀}) (Finset.singleton_nonempty a)
          (hAe.mono Finset.subset_union_left) hd_new hu_new
          (Finset.mem_union_right _ (Finset.mem_singleton_self x₀)) hV_ne hwt_new
      · exact hright_big A B hA hB hAB rfl hxB hB1 hwt
  -- Build u : CobarTerm 1 from candidate sums e = p.1 + p.2 of support elements of w
  let cand : Finset (ℕ+ →₀ ℕ) := s.image (fun p => p.1 + p.2)
  let uCond (e : ℕ+ →₀ ℕ) : Prop :=
    monDeg e = D ∧ mayWt e = W ∧
    ∃ hS : (monBitSet e).Nonempty,
      let S := monBitSet e
      let x₀ := genMin S hS
      (3 ≤ S.card ∧ coeff2 (genMon x₀) (monOfBitSet (S.erase x₀)) w = 1) ∨
      (S.card = 2 ∧ coeff2 (monOfBitSet (S.erase x₀)) (genMon x₀) w = 1)
  let uSet : Finset (ℕ+ →₀ ℕ) := cand.filter (fun e => uCond e)
  let u : CobarTerm 1 := ∑ e ∈ uSet, bar1 (monAug0 e)
  let w' : CobarTerm 2 := w + cobarDiff 1 u
  -- Helper: coeff2 of cobarDiff 1 u
  have hu_ne : ∀ e ∈ uSet, e ≠ 0 := by
    intro e he
    have hc := (Finset.mem_filter.mp he).2
    rcases hc.2.2 with ⟨hS, _⟩
    intro h0; subst h0; rw [monBitSet_zero] at hS; exact Finset.not_nonempty_empty hS
  have hcoeff_du : ∀ e₁ e₂ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 →
      coeff2 e₁ e₂ (cobarDiff 1 u) =
        ∑ e ∈ uSet, coeffTensor e₁ e₂ (milnorComul (MvPolynomial.monomial e 1)) := by
    intro e₁ e₂ he₁ he₂
    change coeff2 e₁ e₂ (cobarDiff 1 (∑ e ∈ uSet, bar1 (monAug0 e))) = _
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro e he
    rw [coeff2_cobarDiff1 he₁ he₂, monAug0, dif_neg (hu_ne e he), monAug_coe]
  have hcoeff_du_top : ∀ e₁ e₂ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 →
      mayWt e₁ + mayWt e₂ = W →
      coeff2 e₁ e₂ (cobarDiff 1 u) =
        if Disjoint (monBitSet e₁) (monBitSet e₂) ∧ e₁ + e₂ ∈ uSet then 1 else 0 := by
    intro e₁ e₂ he₁ he₂ hwt
    rw [hcoeff_du e₁ e₂ he₁ he₂]
    have hterm : ∀ e ∈ uSet, coeffTensor e₁ e₂ (milnorComul (MvPolynomial.monomial e 1)) =
        if Disjoint (monBitSet e₁) (monBitSet e₂) ∧ e = e₁ + e₂ then 1 else 0 := by
      intro e he
      have heW : mayWt e = W := (Finset.mem_filter.mp he).2.2.1
      rw [milnorComul_mayWt_eq e e₁ e₂ (by omega)]
      congr 1
      apply propext
      constructor
      · rintro ⟨hd, hu⟩
        refine ⟨hd, ?_⟩
        rw [← monOfBitSet_monBitSet e, ← hu, ← monBitSet_add_of_disjoint hd, monOfBitSet_monBitSet]
      · rintro ⟨hd, rfl⟩
        exact ⟨hd, (monBitSet_add_of_disjoint hd).symm⟩
    rw [Finset.sum_congr rfl hterm]
    by_cases hd : Disjoint (monBitSet e₁) (monBitSet e₂)
    · simp [hd]
    · simp [hd]
  refine ⟨w', ?_, ?_, ?_, ?_⟩
  · -- HomogDeg2 D w'
    intro e₁ e₂ hne
    have hne1 : e₁ ≠ 0 := by
      intro h0; subst h0
      have hzero : coeff2 0 e₂ w' = 0 := by
        obtain ⟨s', hs'_ne, hw'⟩ := cobarTerm2_eq_sum w'
        rw [hw', coeff2_sum_monAug0 s' hs'_ne]
        rw [if_neg (fun h => (hs'_ne _ h).1 rfl)]
      exact hne hzero
    have hne2 : e₂ ≠ 0 := by
      intro h0; subst h0
      have hzero : coeff2 e₁ 0 w' = 0 := by
        obtain ⟨s', hs'_ne, hw'⟩ := cobarTerm2_eq_sum w'
        rw [hw', coeff2_sum_monAug0 s' hs'_ne]
        rw [if_neg (fun h => (hs'_ne _ h).2 rfl)]
      exact hne hzero
    change coeff2 e₁ e₂ (w + cobarDiff 1 u) ≠ 0 at hne
    rw [map_add] at hne
    by_cases hw0 : coeff2 e₁ e₂ w ≠ 0
    · exact hD e₁ e₂ hw0
    · push_neg at hw0
      rw [hw0, zero_add, hcoeff_du e₁ e₂ hne1 hne2] at hne
      obtain ⟨e, he, hte⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have heD : monDeg e = D := (Finset.mem_filter.mp he).2.1
      have hd := (milnorComul_monDeg_and_mayWt e e₁ e₂ hte).1
      omega
  · -- MayWtLe2 W w'
    intro e₁ e₂ hne
    have hne1 : e₁ ≠ 0 := by
      intro h0; subst h0
      obtain ⟨s', hs'_ne, hw'⟩ := cobarTerm2_eq_sum w'
      rw [hw', coeff2_sum_monAug0 s' hs'_ne, if_neg (fun h => (hs'_ne _ h).1 rfl)] at hne
      exact hne rfl
    have hne2 : e₂ ≠ 0 := by
      intro h0; subst h0
      obtain ⟨s', hs'_ne, hw'⟩ := cobarTerm2_eq_sum w'
      rw [hw', coeff2_sum_monAug0 s' hs'_ne, if_neg (fun h => (hs'_ne _ h).2 rfl)] at hne
      exact hne rfl
    change coeff2 e₁ e₂ (w + cobarDiff 1 u) ≠ 0 at hne
    rw [map_add] at hne
    by_cases hw0 : coeff2 e₁ e₂ w ≠ 0
    · exact hW e₁ e₂ hw0
    · push_neg at hw0
      rw [hw0, zero_add, hcoeff_du e₁ e₂ hne1 hne2] at hne
      obtain ⟨e, he, hte⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have heW : mayWt e = W := (Finset.mem_filter.mp he).2.2.1
      have hwt := (milnorComul_monDeg_and_mayWt e e₁ e₂ hte).2
      omega
  · -- cobarDiff 2 w' = cobarDiff 2 w
    change cobarDiff 2 (w + cobarDiff 1 u) = cobarDiff 2 w
    rw [map_add, cobarDiff2_comp_cobarDiff1, add_zero]
  · -- Weight-W layer of w' is supported only on ordered singleton pairs
    intro e₁ e₂ hwt hne
    have hne1 : e₁ ≠ 0 := by
      intro h0; subst h0
      obtain ⟨s', hs'_ne, hw'⟩ := cobarTerm2_eq_sum w'
      rw [hw', coeff2_sum_monAug0 s' hs'_ne, if_neg (fun h => (hs'_ne _ h).1 rfl)] at hne
      exact hne rfl
    have hne2 : e₂ ≠ 0 := by
      intro h0; subst h0
      obtain ⟨s', hs'_ne, hw'⟩ := cobarTerm2_eq_sum w'
      rw [hw', coeff2_sum_monAug0 s' hs'_ne, if_neg (fun h => (hs'_ne _ h).2 rfl)] at hne
      exact hne rfl
    let A := monBitSet e₁
    let B := monBitSet e₂
    have hA : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hne1 ((monBitSet_eq_empty_iff e₁).mp h))
    have hB : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hne2 ((monBitSet_eq_empty_iff e₂).mp h))
    have hcoeff_w' : coeff2 e₁ e₂ w' = coeff2 e₁ e₂ w +
        if Disjoint A B ∧ e₁ + e₂ ∈ uSet then 1 else 0 := by
      change coeff2 e₁ e₂ (w + cobarDiff 1 u) = _
      rw [map_add, hcoeff_du_top e₁ e₂ hne1 hne2 hwt]
    by_cases hAB : Disjoint A B
    · -- Disjoint A and B
      let S := A ∪ B
      have hS : S.Nonempty := hA.mono Finset.subset_union_left
      have hScard : S.card = A.card + B.card := Finset.card_union_of_disjoint hAB
      have hScard2 : 2 ≤ S.card := by
        have := Finset.card_pos.mpr hA
        have := Finset.card_pos.mpr hB
        omega
      have hmb_sum : monBitSet (e₁ + e₂) = S := monBitSet_add_of_disjoint hAB
      have hwt_sum : mayWt (e₁ + e₂) = W := by
        rw [(mayWt_add_eq_iff e₁ e₂).mpr hAB, hwt]
      by_cases h3 : 3 ≤ S.card
      · -- Contradiction: for |S| ≥ 3, coeff2 e₁ e₂ w' = 0
        exfalso
        have hcw := hcard3 A B hA hB hAB h3 (by rwa [monOfBitSet_monBitSet, monOfBitSet_monBitSet])
        rw [monOfBitSet_monBitSet, monOfBitSet_monBitSet] at hcw
        by_cases hw1 : coeff2 e₁ e₂ w = 1
        · have he_cand : e₁ + e₂ ∈ cand :=
            Finset.mem_image.mpr ⟨(e₁, e₂), (mem_supportOf_iff hs e₁ e₂).mpr (by rw [hw1]; decide), rfl⟩
          have heD : monDeg (e₁ + e₂) = D := by
            rw [monDeg_add]; exact hD e₁ e₂ (by rw [hw1]; decide)
          have he_in : e₁ + e₂ ∈ uSet := by
            rw [Finset.mem_filter]
            refine ⟨he_cand, heD, hwt_sum, hmb_sum ▸ hS, Or.inl ⟨?_, ?_⟩⟩
            · rwa [hmb_sum]
            · simp only [hmb_sum]; rw [← hcw, hw1]
          rw [hcoeff_w', hw1, if_pos ⟨hAB, he_in⟩, add_self_zmod2] at hne
          exact hne rfl
        · have hw0 : coeff2 e₁ e₂ w = 0 := by
            rcases zmod2_eq_zero_or_one (coeff2 e₁ e₂ w) with h | h
            · exact h
            · exact (hw1 h).elim
          have he_notin : e₁ + e₂ ∉ uSet := by
            intro hin
            have hc := (Finset.mem_filter.mp hin).2.2.2
            rcases hc with ⟨hS', hdisj⟩
            simp only [hmb_sum] at hdisj
            rcases hdisj with ⟨_, h1⟩ | ⟨h2, _⟩
            · rw [← hcw, hw0] at h1; exact zero_ne_one h1
            · omega
          rw [hcoeff_w', hw0, if_neg (fun h => he_notin h.2), add_zero] at hne
          exact hne rfl
      · -- |S| = 2, so A = {p} and B = {q} with p ≠ q
        have hA1 : A.card = 1 := by
          have := Finset.card_pos.mpr hA; have := Finset.card_pos.mpr hB; omega
        have hB1 : B.card = 1 := by
          have := Finset.card_pos.mpr hA; have := Finset.card_pos.mpr hB; omega
        obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hA1
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hB1
        have hpq : p ≠ q := by
          intro h; subst h
          have := Finset.disjoint_left.mp hAB (hp ▸ Finset.mem_singleton_self p)
          exact this (hq ▸ Finset.mem_singleton_self p)
        have he1_eq : e₁ = genMon p := by
          rw [← monOfBitSet_monBitSet e₁]; change monOfBitSet A = genMon p
          rw [hp, monOfBitSet_singleton]
        have he2_eq : e₂ = genMon q := by
          rw [← monOfBitSet_monBitSet e₂]; change monOfBitSet B = genMon q
          rw [hq, monOfBitSet_singleton]
        have hSeq : S = {p, q} := by
          change A ∪ B = {p, q}; rw [hp, hq]; ext x; simp
        rcases genLe_total p q with hle | hle
        · exact ⟨p, q, he1_eq, he2_eq, hle⟩
        · -- genLe q p and p ≠ q, so min S = q and S.erase q = {p}, cancelled by u!
          exfalso
          have hmin : genMin S hS = q := by
            apply genMin_eq_of_le S hS (hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
            intro x hx
            rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hle
            · exact genLe_refl _
          have herase : S.erase q = {p} := by
            rw [hSeq]
            ext x
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl⟩
              · rfl
              · exact (hne rfl).elim
            · rintro rfl
              exact ⟨hpq, Or.inl rfl⟩
          by_cases hw1 : coeff2 e₁ e₂ w = 1
          · have he_cand : e₁ + e₂ ∈ cand :=
              Finset.mem_image.mpr ⟨(e₁, e₂), (mem_supportOf_iff hs e₁ e₂).mpr (by rw [hw1]; decide), rfl⟩
            have heD : monDeg (e₁ + e₂) = D := by
              rw [monDeg_add]; exact hD e₁ e₂ (by rw [hw1]; decide)
            have he_in : e₁ + e₂ ∈ uSet := by
              rw [Finset.mem_filter]
              refine ⟨he_cand, heD, hwt_sum, hmb_sum ▸ hS, Or.inr ⟨?_, ?_⟩⟩
              · rw [hmb_sum]; omega
              · simp only [hmb_sum, hmin, herase, monOfBitSet_singleton]
                rwa [← he1_eq, ← he2_eq]
            rw [hcoeff_w', hw1, if_pos ⟨hAB, he_in⟩, add_self_zmod2] at hne
            exact hne rfl
          · have hw0 : coeff2 e₁ e₂ w = 0 := by
              rcases zmod2_eq_zero_or_one (coeff2 e₁ e₂ w) with h | h
              · exact h
              · exact (hw1 h).elim
            have he_notin : e₁ + e₂ ∉ uSet := by
              intro hin
              have hc := (Finset.mem_filter.mp hin).2.2.2
              rcases hc with ⟨hS', hdisj⟩
              simp only [hmb_sum] at hdisj
              rcases hdisj with ⟨h3', _⟩ | ⟨_, h1⟩
              · omega
              · simp only [hmin, herase, monOfBitSet_singleton] at h1
                rw [← he1_eq, ← he2_eq, hw0] at h1
                exact zero_ne_one h1
            rw [hcoeff_w', hw0, if_neg (fun h => he_notin h.2), add_zero] at hne
            exact hne rfl
    · -- Not disjoint A and B
      rw [hcoeff_w', if_neg (fun h => hAB h.1), add_zero] at hne
      obtain ⟨x, hxA, hxB⟩ := Finset.not_disjoint_iff.mp hAB
      by_cases hA2 : 2 ≤ A.card
      · exfalso
        have hAe : (A.erase x).Nonempty := by
          have : 0 < (A.erase x).card := by rw [Finset.card_erase_of_mem hxA]; omega
          exact Finset.card_pos.mp this
        obtain ⟨a, ha⟩ := hAe
        have hax : a ≠ x := (Finset.mem_erase.mp ha).1
        have haA : a ∈ A := Finset.mem_of_mem_erase ha
        have hAa_ne : (A.erase a).Nonempty := ⟨x, Finset.mem_erase.mpr ⟨hax.symm, hxA⟩⟩
        have hd1 : Disjoint ({a} : Finset Gen) (A.erase a) := by simp
        have hd2 : ¬ Disjoint (A.erase a) B :=
          Finset.not_disjoint_iff.mpr ⟨x, Finset.mem_erase.mpr ⟨hax.symm, hxA⟩, hxB⟩
        have hu1 : ({a} : Finset Gen) ∪ A.erase a = A := by
          rw [← Finset.insert_eq, Finset.insert_erase haA]
        have hwt3 : mayWt (monOfBitSet {a}) + mayWt (monOfBitSet (A.erase a)) + mayWt (monOfBitSet B) = W := by
          have hm : mayWt (monOfBitSet ({a} ∪ A.erase a)) =
              mayWt (monOfBitSet {a}) + mayWt (monOfBitSet (A.erase a)) := by
            rw [monOfBitSet, Finset.sum_union hd1]
            change mayWt (monOfBitSet {a} + monOfBitSet (A.erase a)) = _
            rw [(mayWt_add_eq_iff _ _).mpr]
            rw [monBitSet_monOfBitSet, monBitSet_monOfBitSet]; exact hd1
          rw [← hm, hu1, monOfBitSet_monBitSet, monOfBitSet_monBitSet]; exact hwt
        have hcoc := hcocycle {a} (A.erase a) B (Finset.singleton_nonempty a) hAa_ne hB hwt3
        rw [if_pos hd1, if_neg hd2, hu1, monOfBitSet_monBitSet, monOfBitSet_monBitSet] at hcoc
        exact hne hcoc
      · by_cases hB2 : 2 ≤ B.card
        · exfalso
          have hBe : (B.erase x).Nonempty := by
            have : 0 < (B.erase x).card := by rw [Finset.card_erase_of_mem hxB]; omega
            exact Finset.card_pos.mp this
          obtain ⟨b, hb⟩ := hBe
          have hbx : b ≠ x := (Finset.mem_erase.mp hb).1
          have hbB : b ∈ B := Finset.mem_of_mem_erase hb
          have hBb_ne : (B.erase b).Nonempty := ⟨x, Finset.mem_erase.mpr ⟨hbx.symm, hxB⟩⟩
          have hd1 : ¬ Disjoint A (B.erase b) :=
            Finset.not_disjoint_iff.mpr ⟨x, hxA, Finset.mem_erase.mpr ⟨hbx.symm, hxB⟩⟩
          have hd2 : Disjoint (B.erase b) ({b} : Finset Gen) := by simp
          have hu2 : B.erase b ∪ ({b} : Finset Gen) = B := by
            rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hbB]
          have hwt3 : mayWt (monOfBitSet A) + mayWt (monOfBitSet (B.erase b)) + mayWt (monOfBitSet {b}) = W := by
            have hm : mayWt (monOfBitSet (B.erase b ∪ {b})) =
                mayWt (monOfBitSet (B.erase b)) + mayWt (monOfBitSet {b}) := by
              rw [monOfBitSet, Finset.sum_union hd2]
              change mayWt (monOfBitSet (B.erase b) + monOfBitSet {b}) = _
              rw [(mayWt_add_eq_iff _ _).mpr]
              rw [monBitSet_monOfBitSet, monBitSet_monOfBitSet]; exact hd2
            rw [add_assoc, ← hm, hu2, monOfBitSet_monBitSet, monOfBitSet_monBitSet]; exact hwt
          have hcoc := hcocycle A (B.erase b) {b} hA hBb_ne (Finset.singleton_nonempty b) hwt3
          rw [if_neg hd1, if_pos hd2, hu2, monOfBitSet_monBitSet, monOfBitSet_monBitSet] at hcoc
          exact hne hcoc.symm
        · -- A.card = 1 and B.card = 1, and x ∈ A ∩ B, so A = B = {x}
          have hA1 : A.card = 1 := by have := Finset.card_pos.mpr hA; omega
          have hB1 : B.card = 1 := by have := Finset.card_pos.mpr hB; omega
          obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hA1
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hB1
          have hpx : x = p := Finset.mem_singleton.mp (hp ▸ hxA)
          have hqx : x = q := Finset.mem_singleton.mp (hq ▸ hxB)
          have hpq : p = q := hpx.symm.trans hqx
          subst hpq
          refine ⟨p, p, ?_, ?_, genLe_refl p⟩
          · rw [← monOfBitSet_monBitSet e₁]; change monOfBitSet A = genMon p
            rw [hp, monOfBitSet_singleton]
          · rw [← monOfBitSet_monBitSet e₂]; change monOfBitSet B = genMon p
            rw [hq, monOfBitSet_singleton]

/-- If `W` is odd and `cobarDiff 2 w` vanishes at May weight `W`,
then we can strictly lower the May weight of `w` to `≤ W - 1`. -/
private lemma exists_lower_odd_weight {D W : ℕ} {w : CobarTerm 2}
    (hodd : W % 2 = 1) (hD : HomogDeg2 D w) (hW : MayWtLe2 W w)
    (htop : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
      mayWt e₁ + mayWt e₂ + mayWt e₃ = W → coeff3 e₁ e₂ e₃ (cobarDiff 2 w) = 0) :
    ∃ w' : CobarTerm 2, HomogDeg2 D w' ∧ MayWtLe2 (W - 1) w' ∧ cobarDiff 2 w' = cobarDiff 2 w := by
  obtain ⟨w', hD', hW', hdiff', hsing⟩ := exists_reduced_top_weight hD hW htop
  refine ⟨w', hD', ?_, hdiff'⟩
  intro e₁ e₂ hne
  have hle := hW' e₁ e₂ hne
  by_cases heq : mayWt e₁ + mayWt e₂ = W
  · obtain ⟨p, q, rfl, rfl, _⟩ := hsing e₁ e₂ heq hne
    rw [mayWt_genMon, mayWt_genMon] at heq
    have := p.1.pos; have := q.1.pos
    omega
  · omega

/-- Permutation set of a triple `(p, q, r)` of generators. -/
private def permSet (p q r : Gen) : Finset (Gen × Gen × Gen) :=
  {(p, q, r), (p, r, q), (q, p, r), (q, r, p), (r, p, q), (r, q, p)}

/-- Symmetrized singleton projection on `CobarTerm 3`: sums `coeff3` over all distinct
ordered permutations of `(p, q, r)`. -/
private noncomputable def pi3 (p q r : Gen) (z : CobarTerm 3) : ZMod 2 :=
  ∑ t ∈ permSet p q r, coeff3 (genMon t.1) (genMon t.2.1) (genMon t.2.2) z

private lemma pi3_zero (p q r : Gen) : pi3 p q r 0 = 0 := by
  simp [pi3]

private lemma pi3_add (p q r : Gen) (z₁ z₂ : CobarTerm 3) :
    pi3 p q r (z₁ + z₂) = pi3 p q r z₁ + pi3 p q r z₂ := by
  simp [pi3, map_add, Finset.sum_add_distrib]

private lemma pi3_sum {ι : Type*} (s : Finset ι) (f : ι → CobarTerm 3) (p q r : Gen) :
    pi3 p q r (∑ i ∈ s, f i) = ∑ i ∈ s, pi3 p q r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pi3_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, pi3_add, ih, Finset.sum_insert ha]

private lemma mem_permSet_swap12 {p q r x y z : Gen} (h : (x, y, z) ∈ permSet p q r) :
    (y, x, z) ∈ permSet p q r := by
  simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp

private lemma mem_permSet_swap23 {p q r x y z : Gen} (h : (x, y, z) ∈ permSet p q r) :
    (x, z, y) ∈ permSet p q r := by
  simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp

private lemma mem_permSet_mayWt {p q r x y z : Gen} (h : (x, y, z) ∈ permSet p q r) :
    mayWt (genMon x) + mayWt (genMon y) + mayWt (genMon z) =
    mayWt (genMon p) + mayWt (genMon q) + mayWt (genMon r) := by
  simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega

/-- `pi3` annihilates `cobarDiff 2` on any element of the SAME May weight `W3`. -/
private lemma pi3_cobarDiff2_sameWt_eq_zero (p q r : Gen) (w : CobarTerm 2)
    (hW : MayWtLe2 (mayWt (genMon p) + mayWt (genMon q) + mayWt (genMon r)) w) :
    pi3 p q r (cobarDiff 2 w) = 0 := by
  classical
  let P := permSet p q r
  unfold pi3
  have hterm : ∀ t ∈ P, coeff3 (genMon t.1) (genMon t.2.1) (genMon t.2.2) (cobarDiff 2 w) =
      (if t.1 ≠ t.2.1 then coeff2 (genMon t.1 + genMon t.2.1) (genMon t.2.2) w else 0) +
      (if t.2.1 ≠ t.2.2 then coeff2 (genMon t.1) (genMon t.2.1 + genMon t.2.2) w else 0) := by
    intro t ht
    have hwt := mem_permSet_mayWt ht
    rw [coeff3_cobarDiff2_topWt hW (genMon_ne_zero t.1) (genMon_ne_zero t.2.1) (genMon_ne_zero t.2.2) hwt]
    simp only [monBitSet_genMon, Finset.disjoint_singleton]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  -- Both sums vanish mod 2 by fixed-point-free involution swapping coordinates
  have hsum1 : ∑ t ∈ P, (if t.1 ≠ t.2.1 then coeff2 (genMon t.1 + genMon t.2.1) (genMon t.2.2) w else 0) = 0 := by
    let f : Gen × Gen × Gen → ZMod 2 :=
      fun t => if t.1 ≠ t.2.1 then coeff2 (genMon t.1 + genMon t.2.1) (genMon t.2.2) w else 0
    have hbij : ∑ t ∈ P, f t = ∑ t ∈ P, f (t.2.1, t.1, t.2.2) := by
      refine Finset.sum_bij (fun t _ => (t.2.1, t.1, t.2.2)) ?_ ?_ ?_ ?_
      · intro t ht; exact mem_permSet_swap12 ht
      · intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
      · intro t ht; exact ⟨(t.2.1, t.1, t.2.2), mem_permSet_swap12 ht, by simp⟩
      · intro t _; rfl
    have hpair : ∑ t ∈ P, f t + ∑ t ∈ P, f (t.2.1, t.1, t.2.2) = 0 := by
      rw [← hbij, add_self_zmod2]
    -- Wait: in ZMod 2, f t = f (swap t) doesn't alone prove sum = 0 unless swap has no fixed points where f t ≠ 0!
    -- Instead partition P by {t | f t ≠ 0} and pair t with swap t (distinct since t.1 ≠ t.2.1).
    let Q := P.filter (fun t => f t ≠ 0)
    have hsumQ : ∑ t ∈ P, f t = (Q.card : ZMod 2) := by
      rw [← Finset.sum_filter_ne_zero]
      have h1 : ∀ t ∈ Q, f t = 1 := fun t ht => zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp ht).2
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsumQ]
    -- Q splits into {t ∈ Q | genLe t.1 t.2.1} and {t ∈ Q | genLe t.2.1 t.1}, which have equal cardinality!
    let Q1 := Q.filter (fun t => genLe t.1 t.2.1)
    let Q2 := Q.filter (fun t => ¬ genLe t.1 t.2.1)
    have hQcard : Q.card = Q1.card + Q2.card := (Finset.filter_card_add_filter_neg_card_eq_card _).symm
    have hQeq : Q1.card = Q2.card := by
      refine Finset.card_bij (fun t _ => (t.2.1, t.1, t.2.2)) ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter] at ht ⊢
        have htP : t ∈ P := (Finset.mem_filter.mp ht.1).1
        have hft : f t ≠ 0 := (Finset.mem_filter.mp ht.1).2
        have hne : t.1 ≠ t.2.1 := by
          intro heq; simp [f, heq] at hft
        refine ⟨Finset.mem_filter.mpr ⟨mem_permSet_swap12 htP, ?_⟩, ?_⟩
        · dsimp only [f]
          rw [if_pos hne.symm, add_comm]
          dsimp only [f] at hft; rwa [if_pos hne] at hft
        · intro hle
          exact hne (genLe_antisymm ht.2 hle)
      · intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
      · intro t ht
        rw [Finset.mem_filter] at ht
        have htP : t ∈ P := (Finset.mem_filter.mp ht.1).1
        have hft : f t ≠ 0 := (Finset.mem_filter.mp ht.1).2
        have hne : t.1 ≠ t.2.1 := by
          intro heq; simp [f, heq] at hft
        refine ⟨(t.2.1, t.1, t.2.2), ?_, by simp⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨mem_permSet_swap12 htP, ?_⟩, ?_⟩
        · dsimp only [f]
          rw [if_pos hne.symm, add_comm]
          dsimp only [f] at hft; rwa [if_pos hne] at hft
        · exact (genLe_total t.1 t.2.1).resolve_left ht.2
    rw [hQcard, hQeq, Nat.cast_add, add_self_zmod2]
  have hsum2 : ∑ t ∈ P, (if t.2.1 ≠ t.2.2 then coeff2 (genMon t.1) (genMon t.2.1 + genMon t.2.2) w else 0) = 0 := by
    let f : Gen × Gen × Gen → ZMod 2 :=
      fun t => if t.2.1 ≠ t.2.2 then coeff2 (genMon t.1) (genMon t.2.1 + genMon t.2.2) w else 0
    let Q := P.filter (fun t => f t ≠ 0)
    have hsumQ : ∑ t ∈ P, f t = (Q.card : ZMod 2) := by
      rw [← Finset.sum_filter_ne_zero]
      have h1 : ∀ t ∈ Q, f t = 1 := fun t ht => zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp ht).2
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsumQ]
    let Q1 := Q.filter (fun t => genLe t.2.1 t.2.2)
    let Q2 := Q.filter (fun t => ¬ genLe t.2.1 t.2.2)
    have hQcard : Q.card = Q1.card + Q2.card := (Finset.filter_card_add_filter_neg_card_eq_card _).symm
    have hQeq : Q1.card = Q2.card := by
      refine Finset.card_bij (fun t _ => (t.1, t.2.2, t.2.1)) ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter] at ht ⊢
        have htP : t ∈ P := (Finset.mem_filter.mp ht.1).1
        have hft : f t ≠ 0 := (Finset.mem_filter.mp ht.1).2
        have hne : t.2.1 ≠ t.2.2 := by
          intro heq; simp [f, heq] at hft
        refine ⟨Finset.mem_filter.mpr ⟨mem_permSet_swap23 htP, ?_⟩, ?_⟩
        · dsimp only [f]
          rw [if_pos hne.symm, add_comm]
          dsimp only [f] at hft; rwa [if_pos hne] at hft
        · intro hle
          exact hne (genLe_antisymm ht.2 hle)
      · intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)
      · intro t ht
        rw [Finset.mem_filter] at ht
        have htP : t ∈ P := (Finset.mem_filter.mp ht.1).1
        have hft : f t ≠ 0 := (Finset.mem_filter.mp ht.1).2
        have hne : t.2.1 ≠ t.2.2 := by
          intro heq; simp [f, heq] at hft
        refine ⟨(t.1, t.2.2, t.2.1), ?_, by simp⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨mem_permSet_swap23 htP, ?_⟩, ?_⟩
        · dsimp only [f]
          rw [if_pos hne.symm, add_comm]
          dsimp only [f] at hft; rwa [if_pos hne] at hft
        · exact (genLe_total t.2.1 t.2.2).resolve_left ht.2
    rw [hQcard, hQeq, Nat.cast_add, add_self_zmod2]
  rw [hsum1, hsum2, add_zero]

/-- Exact single-split relation for the Milnor coproduct on a generator `genMon u`:
`Split1 u x y` holds iff `x ⊗ y` appears in `Δ̄(ξ_{u.1}^{2^{u.2}})`. -/
private def Split1 (u x y : Gen) : Prop :=
  (x.1 : ℕ) + (y.1 : ℕ) = (u.1 : ℕ) ∧ y.2 = u.2 ∧ x.2 = (y.1 : ℕ) + u.2

private instance instDecidableSplit1 (u x y : Gen) : Decidable (Split1 u x y) := by
  unfold Split1; infer_instance

private lemma coeffTensor_genMon (u x y : Gen) :
    coeffTensor (genMon x) (genMon y) (milnorComul (genAug u).1) =
      if Split1 u x y then 1 else 0 := by
  classical
  change coeffTensor (genMon x) (genMon y) (milnorComul (MvPolynomial.monomial (Finsupp.single u.1 (2 ^ u.2)) 1)) = _
  rw [milnorComul_monomial_gen, map_sum]
  have hterm : ∀ b ∈ Finset.range ((u.1 : ℕ) + 1),
      coeffTensor (genMon x) (genMon y)
        ((xi ((u.1 : ℕ) - b) ^ (2 ^ (b + u.2))) ⊗ₜ[ZMod 2] (xi b ^ (2 ^ u.2))) =
      if b = (y.1 : ℕ) ∧ Split1 u x y then 1 else 0 := by
    intro b hb
    rw [Finset.mem_range] at hb
    rw [xi_pow_eq_monomial ((u.1 : ℕ) - b) (2 ^ (b + u.2)), xi_pow_eq_monomial b (2 ^ u.2)]
    by_cases h1 : (u.1 : ℕ) - b = 0
    · rw [dif_pos h1]
      have hf : ¬ (b = (y.1 : ℕ) ∧ Split1 u x y) := by
        rintro ⟨rfl, hsum, _, _⟩; have := x.1.pos; omega
      rw [if_neg hf]
      by_cases h2 : b = 0
      · rw [dif_pos h2, coeffTensor_tmul, MvPolynomial.coeff_monomial, if_neg (genMon_ne_zero x).symm, zero_mul]
      · rw [dif_neg h2, coeffTensor_tmul, MvPolynomial.coeff_monomial, if_neg (genMon_ne_zero x).symm, zero_mul]
    · rw [dif_neg h1]
      by_cases h2 : b = 0
      · rw [dif_pos h2, coeffTensor_tmul, MvPolynomial.coeff_monomial,
            MvPolynomial.coeff_monomial, if_neg (genMon_ne_zero y).symm, mul_zero]
        have hf : ¬ (b = (y.1 : ℕ) ∧ Split1 u x y) := by
          rintro ⟨hb', _⟩; have := y.1.pos; omega
        rw [if_neg hf]
      · rw [dif_neg h2, coeffTensor_tmul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        let gx : Gen := (⟨(u.1 : ℕ) - b, Nat.pos_of_ne_zero h1⟩, b + u.2)
        let gy : Gen := (⟨b, Nat.pos_of_ne_zero h2⟩, u.2)
        change (if genMon gx = genMon x then (1 : ZMod 2) else 0) *
               (if genMon gy = genMon y then (1 : ZMod 2) else 0) = _
        by_cases hcond : b = (y.1 : ℕ) ∧ Split1 u x y
        · rw [if_pos hcond]
          rcases hcond with ⟨hby, hsum, hy2, hx2⟩
          have hxg : gx = x := Prod.ext (PNat.eq (by change (u.1 : ℕ) - b = (x.1 : ℕ); omega))
            (by change b + u.2 = x.2; omega)
          have hyg : gy = y := Prod.ext (PNat.eq (by change b = (y.1 : ℕ); exact hby))
            (by change u.2 = y.2; exact hy2.symm)
          rw [hxg, hyg, if_pos rfl, if_pos rfl, mul_one]
        · rw [if_neg hcond]
          by_cases heq : genMon gx = genMon x ∧ genMon gy = genMon y
          · exfalso
            have hxg := genMon_inj heq.1
            have hyg := genMon_inj heq.2
            apply hcond
            have hby : b = (y.1 : ℕ) := congrArg (fun g : Gen => (g.1 : ℕ)) hyg
            have hbx : (u.1 : ℕ) - b = (x.1 : ℕ) := congrArg (fun g : Gen => (g.1 : ℕ)) hxg
            have hy2 : gy.2 = y.2 := congrArg Prod.snd hyg
            have hx2 : gx.2 = x.2 := congrArg Prod.snd hxg
            dsimp only [gx, gy] at hy2 hx2
            exact ⟨hby, by omega, hy2.symm, by omega⟩
          · push_neg at heq
            by_cases hx : genMon gx = genMon x
            · rw [if_pos hx, if_neg (heq hx), mul_zero]
            · rw [if_neg hx, zero_mul]
  rw [Finset.sum_congr rfl hterm]
  by_cases hsp : Split1 u x y
  · have hy_mem : (y.1 : ℕ) ∈ Finset.range ((u.1 : ℕ) + 1) := by
      rw [Finset.mem_range]; have := x.1.pos; have := hsp.1; omega
    simp [hsp, hy_mem]
  · simp [hsp]

private lemma coeff3_cobarDiff2_genAug (u v x y z : Gen) :
    coeff3 (genMon x) (genMon y) (genMon z) (cobarDiff 2 (bar2 (genAug u) (genAug v))) =
      (if Split1 u x y ∧ z = v then 1 else 0) +
      (if x = u ∧ Split1 v y z then 1 else 0) := by
  rw [coeff3_cobarDiff2_bar2 (genMon_ne_zero x) (genMon_ne_zero y) (genMon_ne_zero z)]
  rw [coeffTensor_genMon u x y, coeffTensor_genMon v y z]
  rw [genAug, genAug, coeffAug_monAug (genMon z) (genMon v) (genMon_ne_zero v),
      coeffAug_monAug (genMon x) (genMon u) (genMon_ne_zero u)]
  congr 1
  · by_cases h1 : Split1 u x y <;> by_cases h2 : z = v
    · subst h2; simp [h1]
    · have hne : genMon v ≠ genMon z := fun h => h2 (genMon_inj h).symm
      simp [h1, h2, hne]
    · simp [h1]
    · simp [h1]
  · by_cases h1 : x = u <;> by_cases h2 : Split1 v y z
    · subst h1; simp [h2]
    · simp [h2]
    · have hne : genMon u ≠ genMon x := fun h => h1 (genMon_inj h).symm
      simp [h1, h2, hne]
    · simp [h2]

/-- `pi3` kills `cobarDiff 2 (bar2 (genAug u) (genAug u))` for any diagonal pair `(u, u)`. -/
private lemma pi3_cobarDiff2_genAug_diag (p q r u : Gen) :
    pi3 p q r (cobarDiff 2 (bar2 (genAug u) (genAug u))) = 0 := by
  classical
  let P := permSet p q r
  unfold pi3
  have hterm : ∀ t ∈ P, coeff3 (genMon t.1) (genMon t.2.1) (genMon t.2.2)
      (cobarDiff 2 (bar2 (genAug u) (genAug u))) =
      (if Split1 u t.1 t.2.1 ∧ t.2.2 = u then 1 else 0) +
      (if t.1 = u ∧ Split1 u t.2.1 t.2.2 then 1 else 0) :=
    fun t _ => coeff3_cobarDiff2_genAug u u t.1 t.2.1 t.2.2
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hcyc : ∀ t ∈ P, (t.2.2, t.1, t.2.1) ∈ P := by
    intro t ht
    have h1 := mem_permSet_swap23 ht
    exact mem_permSet_swap12 h1
  have heq : ∑ t ∈ P, (if Split1 u t.1 t.2.1 ∧ t.2.2 = u then (1 : ZMod 2) else 0) =
      ∑ t ∈ P, (if t.1 = u ∧ Split1 u t.2.1 t.2.2 then (1 : ZMod 2) else 0) := by
    refine Finset.sum_bij (fun t _ => (t.2.2, t.1, t.2.1)) ?_ ?_ ?_ ?_
    · intro t ht; exact hcyc t ht
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.2.2 h.1)
    · intro t ht
      refine ⟨(t.2.1, t.2.2, t.1), ?_, by simp⟩
      exact hcyc _ (hcyc t ht)
    · intro t _; simp [and_comm]
  rw [heq, add_self_zmod2]

/-! ### Section 5: Binary Arithmetic Classification and `pi3` Injectivity / Kernel -/

private lemma popcount_two_le (x y : ℕ) : popcount (2 ^ x + 2 ^ y) ≤ 2 := by
  have h := popcount_add_le (2 ^ x) (2 ^ y)
  rw [popcount_two_pow, popcount_two_pow] at h
  exact h

private lemma natBits_two_pow (k : ℕ) : natBits (2 ^ k) = {k} := by
  ext j
  rw [mem_natBits, Finset.mem_singleton, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]

private lemma testBit_two_pow_add_of_ne {x y k : ℕ} (hxy : x ≠ y) :
    (2 ^ x + 2 ^ y).testBit k = decide (k = x ∨ k = y) := by
  have hdisj : Disjoint (natBits (2 ^ x)) (natBits (2 ^ y)) := by
    rw [natBits_two_pow, natBits_two_pow, Finset.disjoint_singleton]
    exact hxy
  have hbits := natBits_add_of_disjoint hdisj
  have hmem : k ∈ natBits (2 ^ x + 2 ^ y) ↔ k = x ∨ k = y := by
    rw [hbits, natBits_two_pow, natBits_two_pow, Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton]
  rw [mem_natBits] at hmem
  cases h : (2 ^ x + 2 ^ y).testBit k
  · rw [h] at hmem
    simp only [Bool.false_eq_true, false_iff] at hmem
    exact (decide_eq_false hmem).symm
  · rw [h] at hmem
    simp only [true_iff] at hmem
    exact (decide_eq_true hmem).symm

private lemma popcount_three_distinct {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    popcount (2 ^ x + 2 ^ y + 2 ^ z) = 3 := by
  have h1 : popcount (2 ^ x + 2 ^ y) = 2 := by
    have hdisj : ∀ s, ¬ ((2 ^ x).testBit s = true ∧ (2 ^ y).testBit s = true) := by
      intro s ⟨ha, hb⟩
      rw [Nat.testBit_two_pow] at ha hb
      simp only [decide_eq_true_eq] at ha hb
      exact hxy (ha.trans hb.symm)
    rw [(popcount_add_eq_iff _ _).mpr hdisj, popcount_two_pow, popcount_two_pow]
  have hdisj2 : ∀ s, ¬ ((2 ^ x + 2 ^ y).testBit s = true ∧ (2 ^ z).testBit s = true) := by
    intro s ⟨ha, hb⟩
    rw [testBit_two_pow_add_of_ne hxy] at ha
    rw [Nat.testBit_two_pow] at hb
    simp only [decide_eq_true_eq] at ha hb
    rcases ha with rfl | rfl
    · exact hxz hb.symm
    · exact hyz hb.symm
  rw [(popcount_add_eq_iff _ _).mpr hdisj2, h1, popcount_two_pow]

private lemma two_pow_add_eq_two_pow {x y u : ℕ} (h : 2 ^ x + 2 ^ y = 2 ^ u) :
    x = y ∧ x + 1 = u := by
  by_cases hxy : x = y
  · subst hxy
    have h2 : 2 ^ (x + 1) = 2 ^ u := by rw [Nat.pow_succ, Nat.mul_two, h]
    exact ⟨rfl, Nat.pow_right_injective (by omega : 1 < 2) h2⟩
  · exfalso
    have hdisj : ∀ s, ¬ ((2 ^ x).testBit s = true ∧ (2 ^ y).testBit s = true) := by
      intro s ⟨ha, hb⟩
      rw [Nat.testBit_two_pow] at ha hb
      simp only [decide_eq_true_eq] at ha hb
      exact hxy (ha.trans hb.symm)
    have hp := (popcount_add_eq_iff (2 ^ x) (2 ^ y)).mpr hdisj
    rw [h, popcount_two_pow, popcount_two_pow, popcount_two_pow] at hp
    omega

private lemma two_pow_add_eq_two_pow_add {x y u v : ℕ}
    (h : 2 ^ x + 2 ^ y = 2 ^ u + 2 ^ v) (huv : u ≠ v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hxy : x ≠ y := by
    intro heq; subst heq
    have h2 : 2 ^ u + 2 ^ v = 2 ^ (x + 1) := by rw [Nat.pow_succ, Nat.mul_two, ← h]
    exact huv (two_pow_add_eq_two_pow h2).1
  have hdisj1 : Disjoint (natBits (2 ^ x)) (natBits (2 ^ y)) := by
    rw [natBits_two_pow, natBits_two_pow, Finset.disjoint_singleton]
    exact hxy
  have hdisj2 : Disjoint (natBits (2 ^ u)) (natBits (2 ^ v)) := by
    rw [natBits_two_pow, natBits_two_pow, Finset.disjoint_singleton]
    exact huv
  have hbits : ({x, y} : Finset ℕ) = {u, v} := by
    have h1 := natBits_add_of_disjoint hdisj1
    have h2 := natBits_add_of_disjoint hdisj2
    rw [natBits_two_pow, natBits_two_pow] at h1 h2
    have heq : natBits (2 ^ x + 2 ^ y) = natBits (2 ^ u + 2 ^ v) := congrArg natBits h
    rw [h1, h2] at heq
    ext k
    have := Finset.ext_iff.mp heq k
    simpa using this
  have hx : x ∈ ({u, v} : Finset ℕ) := hbits ▸ Finset.mem_insert_self x {y}
  have hy : y ∈ ({u, v} : Finset ℕ) := hbits ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hxy rfl).elim

private lemma two_pow_dvd_of_le {m n : ℕ} (h : m ≤ n) : 2 ^ m ∣ 2 ^ n :=
  Nat.pow_dvd_pow 2 h

private lemma not_two_pow_succ_dvd_two_pow {v : ℕ} : ¬ 2 ^ (v + 1) ∣ 2 ^ v := by
  intro h
  have hle := Nat.le_of_dvd (Nat.two_pow_pos v) h
  have hlt : 2 ^ v < 2 ^ (v + 1) := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
  omega

/-- Binary arithmetic classification for `s₁ ≤ s₂`:
if `(2^{r₁}-1)2^{s₁} + (2^{r₂}-1)2^{s₂} = 2^a + 2^b` with `b < a`, `r₁, r₂ ≥ 1`, `r₁ + r₂ ≥ 4`,
then only 3 exact families of solutions exist. -/
private lemma classify_deg_pair_aux {r₁ r₂ s₁ s₂ a b : ℕ}
    (hr1 : 1 ≤ r₁) (hr2 : 1 ≤ r₂) (hR : 4 ≤ r₁ + r₂) (hba : b < a) (hs : s₁ ≤ s₂)
    (heq : 2 ^ s₁ * (2 ^ r₁ - 1) + 2 ^ s₂ * (2 ^ r₂ - 1) = 2 ^ a + 2 ^ b) :
    (1 ≤ b ∧ a = b + (r₁ + r₂) - 3 ∧ s₁ = b - 1 ∧ s₂ = b - 1 ∧ (r₁ = 2 ∨ r₂ = 2)) ∨
    (a = b + (r₁ + r₂) - 1 ∧ s₁ = b ∧ s₂ = b + 1 ∧ (r₁ = 2 ∨ r₂ = 1)) := by
  -- Rewrite without subtraction: 2^(s₁+r₁) + 2^(s₂+r₂) = 2^a + 2^b + 2^s₁ + 2^s₂
  have hsum : 2 ^ (s₁ + r₁) + 2 ^ (s₂ + r₂) = 2 ^ a + 2 ^ b + 2 ^ s₁ + 2 ^ s₂ := by
    have h1 : 2 ^ s₁ * (2 ^ r₁ - 1) + 2 ^ s₁ = 2 ^ (s₁ + r₁) := by
      rw [Nat.mul_sub_left_distrib, mul_one, Nat.pow_add]
      have : 2 ^ s₁ ≤ 2 ^ s₁ * 2 ^ r₁ := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos r₁)
      omega
    have h2 : 2 ^ s₂ * (2 ^ r₂ - 1) + 2 ^ s₂ = 2 ^ (s₂ + r₂) := by
      rw [Nat.mul_sub_left_distrib, mul_one, Nat.pow_add]
      have : 2 ^ s₂ ≤ 2 ^ s₂ * 2 ^ r₂ := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos r₂)
      omega
    omega
  -- Check divisibility by 2^(min b s₁ + 1)
  have hdvd_lhs : 2 ^ (min b s₁ + 1) ∣ 2 ^ (s₁ + r₁) + 2 ^ (s₂ + r₂) :=
    Nat.dvd_add (two_pow_dvd_of_le (by omega)) (two_pow_dvd_of_le (by omega))
  have hdvd_rhs : 2 ^ (min b s₁ + 1) ∣ 2 ^ a + 2 ^ b + 2 ^ s₁ + 2 ^ s₂ := hsum ▸ hdvd_lhs
  -- Case split on comparison of b and s₁
  rcases lt_trichotomy b s₁ with hbs | hbs | hsb
  · -- b < s₁ ≤ s₂ and b < a: 2^(b+1) divides 2^a, 2^s₁, 2^s₂, so it would divide 2^b, contradiction!
    exfalso
    have hmin : min b s₁ = b := Nat.min_eq_left (le_of_lt hbs)
    rw [hmin] at hdvd_rhs
    have ha_d : 2 ^ (b + 1) ∣ 2 ^ a := two_pow_dvd_of_le (by omega)
    have hs1_d : 2 ^ (b + 1) ∣ 2 ^ s₁ := two_pow_dvd_of_le (by omega)
    have hs2_d : 2 ^ (b + 1) ∣ 2 ^ s₂ := two_pow_dvd_of_le (by omega)
    have hrest : 2 ^ (b + 1) ∣ 2 ^ a + 2 ^ s₁ + 2 ^ s₂ :=
      Nat.dvd_add (Nat.dvd_add ha_d hs1_d) hs2_d
    have hrearr : 2 ^ a + 2 ^ b + 2 ^ s₁ + 2 ^ s₂ = (2 ^ a + 2 ^ s₁ + 2 ^ s₂) + 2 ^ b := by omega
    rw [hrearr] at hdvd_rhs
    exact not_two_pow_succ_dvd_two_pow ((Nat.dvd_add_right hrest).mp hdvd_rhs)
  · -- b = s₁ ≤ s₂
    subst hbs
    by_cases hss : b = s₂
    · -- b = s₁ = s₂: 2^(b+1) divides 2^a + 2^(b+1) + 2^b, contradiction!
      exfalso
      subst hss
      have hmin : min b b = b := Nat.min_self b
      rw [hmin] at hdvd_rhs
      have ha_d : 2 ^ (b + 1) ∣ 2 ^ a := two_pow_dvd_of_le (by omega)
      have h2b_d : 2 ^ (b + 1) ∣ 2 ^ b + 2 ^ b := by
        rw [← Nat.mul_two, ← Nat.pow_succ]
      have hrearr : 2 ^ a + 2 ^ b + 2 ^ b + 2 ^ b = (2 ^ a + (2 ^ b + 2 ^ b)) + 2 ^ b := by omega
      rw [hrearr] at hdvd_rhs
      exact not_two_pow_succ_dvd_two_pow ((Nat.dvd_add_right (Nat.dvd_add ha_d h2b_d)).mp hdvd_rhs)
    · -- b = s₁ < s₂: RHS = 2^a + 2^s₂ + 2^(b+1)
      have hsum3 : 2 ^ (b + r₁) + 2 ^ (s₂ + r₂) = 2 ^ a + 2 ^ s₂ + 2 ^ (b + 1) := by
        have : 2 ^ b + 2 ^ b = 2 ^ (b + 1) := by ring
        omega
      -- Two of {a, s₂, b+1} must be equal, else popcount(RHS) = 3 > 2
      by_cases h1 : s₂ = b + 1
      · -- s₂ = b + 1: RHS = 2^a + 2^(b+2)
        have hsum2 : 2 ^ (b + r₁) + 2 ^ (b + 1 + r₂) = 2 ^ a + 2 ^ (b + 2) := by
          have : 2 ^ (b + 1) + 2 ^ (b + 1) = 2 ^ (b + 2) := by ring
          rw [h1] at hsum3; omega
        by_cases ha2 : a = b + 2
        · exfalso
          have hsum1 : 2 ^ (b + r₁) + 2 ^ (b + 1 + r₂) = 2 ^ (b + 3) := by
            have : 2 ^ (b + 2) + 2 ^ (b + 2) = 2 ^ (b + 3) := by ring
            rw [ha2] at hsum2; omega
          have := two_pow_add_eq_two_pow hsum1
          omega
        · rcases two_pow_add_eq_two_pow_add hsum2 ha2 with ⟨hL, hR'⟩ | ⟨hL, hR'⟩
          · exact Or.inr ⟨by omega, rfl, h1, Or.inr (by omega)⟩
          · exact Or.inr ⟨by omega, rfl, h1, Or.inl (by omega)⟩
      · by_cases h2 : a = b + 1
        · -- a = b + 1: RHS = 2^s₂ + 2^(b+2)
          exfalso
          have hsum2 : 2 ^ (b + r₁) + 2 ^ (s₂ + r₂) = 2 ^ s₂ + 2 ^ (b + 2) := by
            have : 2 ^ (b + 1) + 2 ^ (b + 1) = 2 ^ (b + 2) := by ring
            rw [h2] at hsum3; omega
          by_cases hs2 : s₂ = b + 2
          · have hsum1 : 2 ^ (b + r₁) + 2 ^ (b + 2 + r₂) = 2 ^ (b + 3) := by
              have : 2 ^ (b + 2) + 2 ^ (b + 2) = 2 ^ (b + 3) := by ring
              rw [hs2] at hsum2; omega
            have := two_pow_add_eq_two_pow hsum1
            omega
          · rcases two_pow_add_eq_two_pow_add hsum2 hs2 with ⟨hL, hR'⟩ | ⟨hL, hR'⟩ <;> omega
        · by_cases h3 : a = s₂
          · -- a = s₂: RHS = 2^(s₂+1) + 2^(b+1)
            exfalso
            have hsum2 : 2 ^ (b + r₁) + 2 ^ (s₂ + r₂) = 2 ^ (s₂ + 1) + 2 ^ (b + 1) := by
              have : 2 ^ s₂ + 2 ^ s₂ = 2 ^ (s₂ + 1) := by ring
              rw [h3] at hsum3; omega
            have hne : s₂ + 1 ≠ b + 1 := by omega
            rcases two_pow_add_eq_two_pow_add hsum2 hne with ⟨hL, hR'⟩ | ⟨hL, hR'⟩ <;> omega
          · -- All three a, s₂, b+1 are distinct: popcount(RHS) = 3, impossible!
            exfalso
            have hpc3 := popcount_three_distinct h3 h2 h1
            have hpc2 := popcount_two_le (b + r₁) (s₂ + r₂)
            rw [hsum3] at hpc2
            omega
  · -- s₁ < b < a: 2^(s₁+1) divides 2^a, 2^b, so s₁ = s₂!
    have hss : s₁ = s₂ := by
      by_contra hne
      have hmin : min b s₁ = s₁ := Nat.min_eq_right (le_of_lt hsb)
      rw [hmin] at hdvd_rhs
      have ha_d : 2 ^ (s₁ + 1) ∣ 2 ^ a := two_pow_dvd_of_le (by omega)
      have hb_d : 2 ^ (s₁ + 1) ∣ 2 ^ b := two_pow_dvd_of_le (by omega)
      have hs2_d : 2 ^ (s₁ + 1) ∣ 2 ^ s₂ := two_pow_dvd_of_le (by omega)
      have hrest : 2 ^ (s₁ + 1) ∣ 2 ^ a + 2 ^ b + 2 ^ s₂ :=
        Nat.dvd_add (Nat.dvd_add ha_d hb_d) hs2_d
      have hrearr : 2 ^ a + 2 ^ b + 2 ^ s₁ + 2 ^ s₂ = (2 ^ a + 2 ^ b + 2 ^ s₂) + 2 ^ s₁ := by omega
      rw [hrearr] at hdvd_rhs
      exact not_two_pow_succ_dvd_two_pow ((Nat.dvd_add_right hrest).mp hdvd_rhs)
    subst hss
    -- RHS = 2^a + 2^b + 2^(s₁+1)
    have hsum3 : 2 ^ (s₁ + r₁) + 2 ^ (s₁ + r₂) = 2 ^ a + 2 ^ b + 2 ^ (s₁ + 1) := by
      have : 2 ^ s₁ + 2 ^ s₁ = 2 ^ (s₁ + 1) := by ring
      omega
    -- Since s₁ + 1 ≤ b < a, we must have s₁ + 1 = b (else popcount = 3)
    have hsb1 : s₁ + 1 = b := by
      by_contra hne
      have hpc3 := popcount_three_distinct (by omega : a ≠ b) (by omega : a ≠ s₁ + 1) (by omega : b ≠ s₁ + 1)
      have hpc2 := popcount_two_le (s₁ + r₁) (s₁ + r₂)
      rw [hsum3] at hpc2
      omega
    -- Now RHS = 2^a + 2^(b+1)
    have hsum2 : 2 ^ (s₁ + r₁) + 2 ^ (s₁ + r₂) = 2 ^ a + 2 ^ (b + 1) := by
      have : 2 ^ b + 2 ^ b = 2 ^ (b + 1) := by ring
      rw [hsb1] at hsum3; omega
    by_cases hab : a = b + 1
    · have hsum1 : 2 ^ (s₁ + r₁) + 2 ^ (s₁ + r₂) = 2 ^ (b + 2) := by
        have : 2 ^ (b + 1) + 2 ^ (b + 1) = 2 ^ (b + 2) := by ring
        rw [hab] at hsum2; omega
      have := two_pow_add_eq_two_pow hsum1
      exact Or.inl ⟨by omega, by omega, by omega, by omega, Or.inl (by omega)⟩
    · rcases two_pow_add_eq_two_pow_add hsum2 hab with ⟨hL, hR'⟩ | ⟨hL, hR'⟩
      · exact Or.inl ⟨by omega, by omega, by omega, by omega, Or.inr (by omega)⟩
      · exact Or.inl ⟨by omega, by omega, by omega, by omega, Or.inl (by omega)⟩

/-- Classification of ordered generator pairs `(p, q)` (`genLe p q`) with
`p.1 + q.1 = R ≥ 4` and `monDeg (genMon p) + monDeg (genMon q) = 2^a + 2^b` (`b < a`). -/
private lemma classify_deg_pair {p q : Gen} {a b : ℕ}
    (hle : genLe p q) (hR : 4 ≤ (p.1 : ℕ) + (q.1 : ℕ)) (hba : b < a)
    (hdeg : monDeg (genMon p) + monDeg (genMon q) = 2 ^ a + 2 ^ b) :
    let R := (p.1 : ℕ) + (q.1 : ℕ)
    (a = b + R - 1 ∧
      (((p.1 : ℕ) = 1 ∧ p.2 = b + 1 ∧ (q.1 : ℕ) = R - 1 ∧ q.2 = b) ∨
       ((p.1 : ℕ) = 2 ∧ p.2 = b ∧ (q.1 : ℕ) = R - 2 ∧ q.2 = b + 1))) ∨
    (1 ≤ b ∧ a = b + R - 3 ∧ (p.1 : ℕ) = 2 ∧ p.2 = b - 1 ∧ (q.1 : ℕ) = R - 2 ∧ q.2 = b - 1) := by
  intro R
  rw [monDeg_genMon, monDeg_genMon] at hdeg
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.pos
  have hq1 : 1 ≤ (q.1 : ℕ) := q.1.pos
  have hpq_r : (p.1 : ℕ) ≤ (q.1 : ℕ) := by
    rcases hle with h | ⟨h, _⟩ <;> omega
  rcases le_total p.2 q.2 with hs | hs
  · rcases classify_deg_pair_aux hp1 hq1 hR hba hs hdeg with
        ⟨hb1, ha, hs1, hs2, hr | hr⟩ | ⟨ha, hs1, hs2, hr | hr⟩
    · exact Or.inr ⟨hb1, ha, hr, hs1, by omega, hs2⟩
    · exact Or.inr ⟨hb1, ha, by omega, hs1, by omega, hs2⟩
    · exact Or.inl ⟨ha, Or.inr ⟨hr, hs1, by omega, hs2⟩⟩
    · -- q.1 = 1, impossible since p.1 ≤ q.1 and p.1 + q.1 ≥ 4
      omega
  · have hdeg' : 2 ^ q.2 * (2 ^ (q.1 : ℕ) - 1) + 2 ^ p.2 * (2 ^ (p.1 : ℕ) - 1) = 2 ^ a + 2 ^ b := by
      omega
    have hR' : 4 ≤ (q.1 : ℕ) + (p.1 : ℕ) := by omega
    rcases classify_deg_pair_aux hq1 hp1 hR' hba hs hdeg' with
        ⟨hb1, ha, hs1, hs2, hr | hr⟩ | ⟨ha, hs1, hs2, hr | hr⟩
    · exact Or.inr ⟨hb1, by omega, by omega, hs2, by omega, hs1⟩
    · exact Or.inr ⟨hb1, by omega, hr, hs2, by omega, hs1⟩
    · -- q.1 = 2, q.2 = b, p.2 = b + 1: since p.1 ≤ q.1 = 2 and p.1 + q.1 ≥ 4, p.1 = 2 = q.1,
      -- contradicting genLe p q (which requires p.2 ≤ q.2 when p.1 = q.1)!
      rcases hle with h | ⟨_, h2⟩ <;> omega
    · exact Or.inl ⟨by omega, Or.inl ⟨hr, hs2, by omega, hs1⟩⟩

/-- Reduction of `pi3` of `cobarDiff 2 w` to a finite set `T` of top-weight singleton pairs. -/
private lemma pi3_cobarDiff2_reduced_topWt {W : ℕ} {w : CobarTerm 2}
    (hW : MayWtLe2 W w) (T : Finset (Gen × Gen))
    (hT_wt : ∀ pq ∈ T, mayWt (genMon pq.1) + mayWt (genMon pq.2) = W)
    (hT_cover : ∀ e₁ e₂ : ℕ+ →₀ ℕ, mayWt e₁ + mayWt e₂ = W → coeff2 e₁ e₂ w ≠ 0 →
      ∃ pq ∈ T, e₁ = genMon pq.1 ∧ e₂ = genMon pq.2)
    {x y z : Gen} (hW3 : mayWt (genMon x) + mayWt (genMon y) + mayWt (genMon z) + 1 = W) :
    pi3 x y z (cobarDiff 2 w) =
      ∑ pq ∈ T, coeff2 (genMon pq.1) (genMon pq.2) w *
        pi3 x y z (cobarDiff 2 (bar2 (genAug pq.1) (genAug pq.2))) := by
  classical
  let T1 := T.filter (fun pq => coeff2 (genMon pq.1) (genMon pq.2) w = 1)
  let wTop : CobarTerm 2 := ∑ pq ∈ T1, bar2 (genAug pq.1) (genAug pq.2)
  let wLow : CobarTerm 2 := w + wTop
  have hw_eq : w = wTop + wLow := by
    dsimp only [wLow]
    calc w = w + 0 := (add_zero w).symm
      _ = w + (wTop + wTop) := by rw [add_self_zmod2]
      _ = wTop + (w + wTop) := by abel
  have hcoeff_top : ∀ e₁ e₂ : ℕ+ →₀ ℕ, coeff2 e₁ e₂ wTop =
      if ∃ pq ∈ T1, e₁ = genMon pq.1 ∧ e₂ = genMon pq.2 then 1 else 0 := by
    intro e₁ e₂
    change coeff2 e₁ e₂ (∑ pq ∈ T1, bar2 (genAug pq.1) (genAug pq.2)) = _
    rw [map_sum]
    have hterm : ∀ pq ∈ T1, coeff2 e₁ e₂ (bar2 (genAug pq.1) (genAug pq.2)) =
        if genMon pq.1 = e₁ ∧ genMon pq.2 = e₂ then 1 else 0 := by
      intro pq _
      rw [coeff2_bar2, genAug, genAug,
          coeffAug_monAug e₁ (genMon pq.1) (genMon_ne_zero pq.1),
          coeffAug_monAug e₂ (genMon pq.2) (genMon_ne_zero pq.2)]
      by_cases h1 : genMon pq.1 = e₁ <;> by_cases h2 : genMon pq.2 = e₂ <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hterm]
    by_cases hex : ∃ pq ∈ T1, e₁ = genMon pq.1 ∧ e₂ = genMon pq.2
    · obtain ⟨pq₀, hpq₀, h1, h2⟩ := hex
      rw [if_pos ⟨pq₀, hpq₀, h1, h2⟩, Finset.sum_eq_single pq₀]
      · simp [h1, h2]
      · intro pq _ hne
        rw [if_neg]
        rintro ⟨ha, hb⟩
        exact hne (Prod.ext (genMon_inj (ha.trans h1)) (genMon_inj (hb.trans h2)))
      · intro hnot; exact (hnot hpq₀).elim
    · rw [if_neg hex]
      apply Finset.sum_eq_zero
      intro pq hpq
      rw [if_neg]
      rintro ⟨ha, hb⟩
      exact hex ⟨pq, hpq, ha.symm, hb.symm⟩
  have hLow_wt : MayWtLe2 (mayWt (genMon x) + mayWt (genMon y) + mayWt (genMon z)) wLow := by
    intro e₁ e₂ hne
    have hle_w : mayWt e₁ + mayWt e₂ ≤ W := by
      change coeff2 e₁ e₂ (w + wTop) ≠ 0 at hne
      rw [map_add] at hne
      by_cases hw0 : coeff2 e₁ e₂ w ≠ 0
      · exact hW e₁ e₂ hw0
      · push_neg at hw0
        rw [hw0, zero_add, hcoeff_top] at hne
        split_ifs at hne with hex
        · obtain ⟨pq, hpq, rfl, rfl⟩ := hex
          exact le_of_eq (hT_wt pq (Finset.mem_filter.mp hpq).1)
        · exact (hne rfl).elim
    by_cases heq : mayWt e₁ + mayWt e₂ = W
    · exfalso
      change coeff2 e₁ e₂ (w + wTop) ≠ 0 at hne
      rw [map_add, hcoeff_top] at hne
      by_cases hw0 : coeff2 e₁ e₂ w = 0
      · have hno : ¬ ∃ pq ∈ T1, e₁ = genMon pq.1 ∧ e₂ = genMon pq.2 := by
          rintro ⟨pq, hpq, rfl, rfl⟩
          have h1 := (Finset.mem_filter.mp hpq).2
          rw [hw0] at h1; exact zero_ne_one h1
        rw [hw0, if_neg hno, add_zero] at hne; exact hne rfl
      · have hw1 : coeff2 e₁ e₂ w = 1 := zmod2_eq_one_of_ne_zero hw0
        obtain ⟨pq, hpq, rfl, rfl⟩ := hT_cover e₁ e₂ heq hw0
        have hpq1 : pq ∈ T1 := Finset.mem_filter.mpr ⟨hpq, hw1⟩
        rw [hw1, if_pos ⟨pq, hpq1, rfl, rfl⟩, add_self_zmod2] at hne
        exact hne rfl
    · omega
  conv_lhs => rw [hw_eq]
  rw [map_add, pi3_add, pi3_cobarDiff2_sameWt_eq_zero x y z wLow hLow_wt, add_zero]
  change pi3 x y z (cobarDiff 2 (∑ pq ∈ T1, bar2 (genAug pq.1) (genAug pq.2))) = _
  rw [map_sum, pi3_sum]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro pq _
  rcases zmod2_eq_zero_or_one (coeff2 (genMon pq.1) (genMon pq.2) w) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Helper to evaluate `pi3 x y z (cobarDiff 2 (bar2 (genAug u) (genAug v)))` on a concrete pair. -/
private lemma pi3_cobarDiff2_genAug_eq (x y z u v : Gen) :
    pi3 x y z (cobarDiff 2 (bar2 (genAug u) (genAug v))) =
      ∑ t ∈ permSet x y z,
        ((if Split1 u t.1 t.2.1 ∧ t.2.2 = v then (1 : ZMod 2) else 0) +
         (if t.1 = u ∧ Split1 v t.2.1 t.2.2 then (1 : ZMod 2) else 0)) := by
  unfold pi3
  apply Finset.sum_congr rfl
  intro t _
  exact coeff3_cobarDiff2_genAug u v t.1 t.2.1 t.2.2

/-- Key descent step for `R ≥ 5` (`W = 2(R - 1) ≥ 8`):
if `w` has internal degree `D = 2^a + 2^b` (`b < a`), May weight `≤ W`, and
`cobarDiff 2 w` vanishes on triples of May weight `W` and has `pi3 x y z = 0` for all
triples of May weight `W - 1`, then we can strictly lower the May weight of `w` to `≤ W - 1`. -/
private lemma exists_lower_even_weight_ge8 {a b W : ℕ} {w : CobarTerm 2}
    (hba : b < a) (hW8 : 8 ≤ W) (hWeven : W % 2 = 0)
    (hD : HomogDeg2 (2 ^ a + 2 ^ b) w) (hW : MayWtLe2 W w)
    (htop : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
      mayWt e₁ + mayWt e₂ + mayWt e₃ = W → coeff3 e₁ e₂ e₃ (cobarDiff 2 w) = 0)
    (hpi3 : ∀ x y z : Gen, mayWt (genMon x) + mayWt (genMon y) + mayWt (genMon z) = W - 1 →
      pi3 x y z (cobarDiff 2 w) = 0) :
    ∃ w' : CobarTerm 2, HomogDeg2 (2 ^ a + 2 ^ b) w' ∧ MayWtLe2 (W - 1) w' ∧
      cobarDiff 2 w' = cobarDiff 2 w := by
  classical
  obtain ⟨w', hD', hW', hdiff', hsing⟩ := exists_reduced_top_weight hD hW htop
  let R : ℕ := W / 2 + 1
  have hR5 : 5 ≤ R := by omega
  have hWR : W = 2 * R - 2 := by omega
  have hpi3' : ∀ x y z : Gen, mayWt (genMon x) + mayWt (genMon y) + mayWt (genMon z) = W - 1 →
      pi3 x y z (cobarDiff 2 w') = 0 := fun x y z h => hdiff'.symm ▸ hpi3 x y z h
  -- Every weight-W singleton pair (p, q) in w' has p.1 + q.1 = R
  have hpair_R : ∀ p q : Gen, mayWt (genMon p) + mayWt (genMon q) = W →
      (p.1 : ℕ) + (q.1 : ℕ) = R := by
    intro p q hwt
    rw [mayWt_genMon, mayWt_genMon] at hwt
    have := p.1.pos; have := q.1.pos; omega
  refine ⟨w', hD', ?_, hdiff'⟩
  -- Show coeff2 e₁ e₂ w' = 0 whenever mayWt e₁ + mayWt e₂ = W
  have htop_zero : ∀ e₁ e₂ : ℕ+ →₀ ℕ, mayWt e₁ + mayWt e₂ = W → coeff2 e₁ e₂ w' = 0 := by
    by_cases hcase1 : a = b + R - 1
    · -- Only P1 = ((1, b+1), (R-1, b)) and P2 = ((2, b), (R-2, b+1)) can occur
      let p1a : Gen := (1, b + 1)
      let p1b : Gen := (⟨R - 1, by omega⟩, b)
      let p2a : Gen := (⟨2, by omega⟩, b)
      let p2b : Gen := (⟨R - 2, by omega⟩, b + 1)
      let T : Finset (Gen × Gen) := {(p1a, p1b), (p2a, p2b)}
      have hT_wt : ∀ pq ∈ T, mayWt (genMon pq.1) + mayWt (genMon pq.2) = W := by
        intro pq hpq
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hpq
        rcases hpq with rfl | rfl
        · rw [mayWt_genMon, mayWt_genMon]; change 2 * 1 - 1 + (2 * (R - 1) - 1) = W; omega
        · rw [mayWt_genMon, mayWt_genMon]; change 2 * 2 - 1 + (2 * (R - 2) - 1) = W; omega
      have hT_cover : ∀ e₁ e₂ : ℕ+ →₀ ℕ, mayWt e₁ + mayWt e₂ = W → coeff2 e₁ e₂ w' ≠ 0 →
          ∃ pq ∈ T, e₁ = genMon pq.1 ∧ e₂ = genMon pq.2 := by
        intro e₁ e₂ hwt hne
        obtain ⟨p, q, rfl, rfl, hle⟩ := hsing e₁ e₂ hwt hne
        have hR_eq : (p.1 : ℕ) + (q.1 : ℕ) = R := hpair_R p q hwt
        have hdeg := hD' (genMon p) (genMon q) hne
        rcases classify_deg_pair hle (by omega) hba hdeg with ⟨_, h1 | h2⟩ | ⟨_, ha', _⟩
        · refine ⟨(p1a, p1b), Finset.mem_insert_self _ _, ?_, ?_⟩
          · congr 1; exact Prod.ext (PNat.eq h1.1) h1.2.1
          · congr 1; exact Prod.ext (PNat.eq (by change (q.1 : ℕ) = R - 1; omega)) h1.2.2.2
        · refine ⟨(p2a, p2b), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_, ?_⟩
          · congr 1; exact Prod.ext (PNat.eq h2.1) h2.2.1
          · congr 1; exact Prod.ext (PNat.eq (by change (q.1 : ℕ) = R - 2; omega)) h2.2.2.2
        · omega
      have hP12_ne : (p1a, p1b) ≠ (p2a, p2b) := by
        intro h
        have := congrArg (fun x : Gen × Gen => (x.1.1 : ℕ)) h
        change (1 : ℕ) = 2 at this; omega
      -- Test 1: pi3 (1, b+1) (1, b+R-2) (R-2, b) kills P2 and picks out P1
      let x1 : Gen := (1, b + 1)
      let y1 : Gen := (1, b + R - 2)
      let z1 : Gen := (⟨R - 2, by omega⟩, b)
      have hwt1 : mayWt (genMon x1) + mayWt (genMon y1) + mayWt (genMon z1) + 1 = W := by
        rw [mayWt_genMon, mayWt_genMon, mayWt_genMon]
        change (2 * 1 - 1) + (2 * 1 - 1) + (2 * (R - 2) - 1) + 1 = W; omega
      have hpi_t1 := pi3_cobarDiff2_reduced_topWt hW' T hT_wt hT_cover hwt1
      rw [hpi3' x1 y1 z1 (by omega)] at hpi_t1
      rw [Finset.sum_pair hP12_ne] at hpi_t1
      -- Show pi3 x1 y1 z1 on P2 is 0
      have hP2_zero : pi3 x1 y1 z1 (cobarDiff 2 (bar2 (genAug p2a) (genAug p2b))) = 0 := by
        rw [pi3_cobarDiff2_genAug_eq]
        apply Finset.sum_eq_zero
        intro t ht
        have hr_ne2 : ∀ g : Gen, g ∈ ({x1, y1, z1} : Finset Gen) → g ≠ p2a ∧ g ≠ p2b := by
          intro g hg
          simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl | rfl
          · exact ⟨fun h => by have := congrArg (fun u : Gen => (u.1 : ℕ)) h; change (1:ℕ) = 2 at this; omega,
                   fun h => by have := congrArg (fun u : Gen => (u.1 : ℕ)) h; change (1:ℕ) = R - 2 at this; omega⟩
          · exact ⟨fun h => by have := congrArg (fun u : Gen => (u.1 : ℕ)) h; change (1:ℕ) = 2 at this; omega,
                   fun h => by have := congrArg (fun u : Gen => (u.1 : ℕ)) h; change (1:ℕ) = R - 2 at this; omega⟩
          · exact ⟨fun h => by have := congrArg (fun u : Gen => (u.1 : ℕ)) h; change R - 2 = 2 at this; omega,
                   fun h => by have := congrArg Prod.snd h; change b = b + 1 at this; omega⟩
        have ht1 : t.1 ∈ ({x1, y1, z1} : Finset Gen) := by
          simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
          rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
        have ht3 : t.2.2 ∈ ({x1, y1, z1} : Finset Gen) := by
          simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
          rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
        rw [if_neg (fun h => (hr_ne2 t.2.2 ht3).2 h.2), if_neg (fun h => (hr_ne2 t.1 ht1).1 h.1), add_zero]
      -- Show pi3 x1 y1 z1 on P1 is 1 (unique match t = (x1, y1, z1))
      have hP1_one : pi3 x1 y1 z1 (cobarDiff 2 (bar2 (genAug p1a) (genAug p1b))) = 1 := by
        rw [pi3_cobarDiff2_genAug_eq]
        rw [Finset.sum_eq_single (x1, y1, z1)]
        · have hsp : Split1 p1b y1 z1 := ⟨by change 1 + (R - 2) = R - 1; omega, rfl, by change b + R - 2 = (R - 2) + b; omega⟩
          have hno1 : ¬ Split1 p1a x1 y1 := by
            intro ⟨h, _, _⟩; change (1 : ℕ) + 1 = 1 at h; omega
          rw [if_neg (fun h => hno1 h.1), if_pos ⟨rfl, hsp⟩, zero_add]
        · intro t ht hne
          have hno1 : ¬ Split1 p1a t.1 t.2.1 := by
            intro ⟨h, _, _⟩; have := t.1.1.pos; have := t.2.1.1.pos; change _ + _ = 1 at h; omega
          rw [if_neg (fun h => hno1 h.1), zero_add, if_neg]
          rintro ⟨ht1, hsp⟩
          apply hne
          simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
          rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · rfl
          · exfalso; have := hsp.2.1; change b + R - 2 = b at this; omega
          · exfalso; have := congrArg Prod.snd ht1; change b + R - 2 = b + 1 at this; omega
          · exfalso; have := congrArg Prod.snd ht1; change b + R - 2 = b + 1 at this; omega
          · exfalso; have := congrArg (fun u : Gen => (u.1 : ℕ)) ht1; change R - 2 = 1 at this; omega
          · exfalso; have := congrArg (fun u : Gen => (u.1 : ℕ)) ht1; change R - 2 = 1 at this; omega
        · intro hnot; exact (hnot (Finset.mem_insert_self _ _)).elim
      have hc1 : coeff2 (genMon p1a) (genMon p1b) w' = 0 := by
        rw [hP1_one, hP2_zero, mul_one, mul_zero, add_zero] at hpi_t1
        exact hpi_t1.symm
      -- Test 2: pi3 (1, b+1) (1, b) (R-2, b+1) picks out P2 (since c1 = 0)
      let x2 : Gen := (1, b + 1)
      let y2 : Gen := (1, b)
      let z2 : Gen := (⟨R - 2, by omega⟩, b + 1)
      have hwt2 : mayWt (genMon x2) + mayWt (genMon y2) + mayWt (genMon z2) + 1 = W := by
        rw [mayWt_genMon, mayWt_genMon, mayWt_genMon]
        change (2 * 1 - 1) + (2 * 1 - 1) + (2 * (R - 2) - 1) + 1 = W; omega
      have hpi_t2 := pi3_cobarDiff2_reduced_topWt hW' T hT_wt hT_cover hwt2
      rw [hpi3' x2 y2 z2 (by omega), Finset.sum_pair hP12_ne, hc1, zero_mul, zero_add] at hpi_t2
      have hP2_one : pi3 x2 y2 z2 (cobarDiff 2 (bar2 (genAug p2a) (genAug p2b))) = 1 := by
        rw [pi3_cobarDiff2_genAug_eq]
        rw [Finset.sum_eq_single (x2, y2, z2)]
        · have hsp : Split1 p2a x2 y2 := ⟨by change 1 + 1 = 2; omega, rfl, by change b + 1 = 1 + b; omega⟩
          have hno2 : x2 ≠ p2a := fun h => by
            have := congrArg (fun u : Gen => (u.1 : ℕ)) h; change (1 : ℕ) = 2 at this; omega
          rw [if_pos ⟨hsp, rfl⟩, if_neg (fun h => hno2 h.1), add_zero]
        · intro t ht hne
          have hno2 : t.1 ≠ p2a := by
            simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
            rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
              ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            · intro h; have := congrArg (fun u : Gen => (u.1 : ℕ)) h
              first | (change (1 : ℕ) = 2 at this; omega) | (change R - 2 = 2 at this; omega)
          rw [if_neg (by
            rintro ⟨hsp, ht3⟩
            apply hne
            simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
            rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
              ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · rfl
            · exfalso; have := congrArg (fun u : Gen => (u.1 : ℕ)) ht3; change (1 : ℕ) = R - 2 at this; omega
            · exfalso; have := hsp.2.1; change b + 1 = b at this; omega
            · exfalso; have := congrArg (fun u : Gen => (u.1 : ℕ)) ht3; change (1 : ℕ) = R - 2 at this; omega
            · exfalso; have := congrArg (fun u : Gen => (u.1 : ℕ)) ht3; change (1 : ℕ) = R - 2 at this; omega
            · exfalso; have := congrArg (fun u : Gen => (u.1 : ℕ)) ht3; change (1 : ℕ) = R - 2 at this; omega),
            zero_add, if_neg (fun h => hno2 h.1)]
        · intro hnot; exact (hnot (Finset.mem_insert_self _ _)).elim
      have hc2 : coeff2 (genMon p2a) (genMon p2b) w' = 0 := by
        rw [hP2_one, mul_one] at hpi_t2
        exact hpi_t2.symm
      intro e₁ e₂ hwt
      by_contra hne
      obtain ⟨pq, hpq, rfl, rfl⟩ := hT_cover e₁ e₂ hwt hne
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hpq
      rcases hpq with rfl | rfl
      · exact hne hc1
      · exact hne hc2
    · by_cases hcase2 : 1 ≤ b ∧ a = b + R - 3
      · -- Only P3 = ((2, b-1), (R-2, b-1)) can occur
        let p3a : Gen := (⟨2, by omega⟩, b - 1)
        let p3b : Gen := (⟨R - 2, by omega⟩, b - 1)
        let T : Finset (Gen × Gen) := {(p3a, p3b)}
        have hT_wt : ∀ pq ∈ T, mayWt (genMon pq.1) + mayWt (genMon pq.2) = W := by
          intro pq hpq
          rw [Finset.mem_singleton.mp hpq, mayWt_genMon, mayWt_genMon]
          change 2 * 2 - 1 + (2 * (R - 2) - 1) = W; omega
        have hT_cover : ∀ e₁ e₂ : ℕ+ →₀ ℕ, mayWt e₁ + mayWt e₂ = W → coeff2 e₁ e₂ w' ≠ 0 →
            ∃ pq ∈ T, e₁ = genMon pq.1 ∧ e₂ = genMon pq.2 := by
          intro e₁ e₂ hwt hne
          obtain ⟨p, q, rfl, rfl, hle⟩ := hsing e₁ e₂ hwt hne
          have hR_eq : (p.1 : ℕ) + (q.1 : ℕ) = R := hpair_R p q hwt
          have hdeg := hD' (genMon p) (genMon q) hne
          rcases classify_deg_pair hle (by omega) hba hdeg with ⟨ha', _⟩ | ⟨_, _, hp1, hp2, hq1, hq2⟩
          · exact (hcase1 (by omega)).elim
          · refine ⟨(p3a, p3b), Finset.mem_singleton_self _, ?_, ?_⟩
            · congr 1; exact Prod.ext (PNat.eq hp1) hp2
            · congr 1; exact Prod.ext (PNat.eq (by change (q.1 : ℕ) = R - 2; omega)) hq2
        let x3 : Gen := (1, b)
        let y3 : Gen := (1, b - 1)
        let z3 : Gen := (⟨R - 2, by omega⟩, b - 1)
        have hwt3 : mayWt (genMon x3) + mayWt (genMon y3) + mayWt (genMon z3) + 1 = W := by
          rw [mayWt_genMon, mayWt_genMon, mayWt_genMon]
          change (2 * 1 - 1) + (2 * 1 - 1) + (2 * (R - 2) - 1) + 1 = W; omega
        have hpi_t3 := pi3_cobarDiff2_reduced_topWt hW' T hT_wt hT_cover hwt3
        rw [hpi3' x3 y3 z3 (by omega), Finset.sum_singleton] at hpi_t3
        have hP3_one : pi3 x3 y3 z3 (cobarDiff 2 (bar2 (genAug p3a) (genAug p3b))) = 1 := by
          rw [pi3_cobarDiff2_genAug_eq]
          rw [Finset.sum_eq_single (x3, y3, z3)]
          · have hsp : Split1 p3a x3 y3 := ⟨by change 1 + 1 = 2; omega, rfl, by change b = 1 + (b - 1); omega⟩
            have hno2 : x3 ≠ p3a := fun h => by
              have := congrArg (fun u : Gen => (u.1 : ℕ)) h; change (1 : ℕ) = 2 at this; omega
            rw [if_pos ⟨hsp, rfl⟩, if_neg (fun h => hno2 h.1), add_zero]
          · intro t ht hne
            have hno2 : t.1 ≠ p3a := by
              simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
              rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
              · intro h; have := congrArg (fun u : Gen => (u.1 : ℕ)) h
                first | (change (1 : ℕ) = 2 at this; omega) | (change R - 2 = 2 at this; omega)
            rw [if_neg (by
              rintro ⟨hsp, ht3⟩
              apply hne
              simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
              rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
              · rfl
              · exfalso; have := congrArg (fun u : Gen => (u.1 : ℕ)) ht3; change (1 : ℕ) = R - 2 at this; omega
              · exfalso; have := hsp.2.1; change b = b - 1 at this; omega
              · exfalso; have := congrArg (fun u : Gen => (u.1 : ℕ)) ht3; change (1 : ℕ) = R - 2 at this; omega
              · exfalso; have := congrArg (fun u : Gen => (u.1 : ℕ)) ht3; change (1 : ℕ) = R - 2 at this; omega
              · exfalso; have := congrArg (fun u : Gen => (u.1 : ℕ)) ht3; change (1 : ℕ) = R - 2 at this; omega),
              zero_add, if_neg (fun h => hno2 h.1)]
          · intro hnot; exact (hnot (Finset.mem_insert_self _ _)).elim
        have hc3 : coeff2 (genMon p3a) (genMon p3b) w' = 0 := by
          rw [hP3_one, mul_one] at hpi_t3
          exact hpi_t3.symm
        intro e₁ e₂ hwt
        by_contra hne
        obtain ⟨pq, hpq, rfl, rfl⟩ := hT_cover e₁ e₂ hwt hne
        rw [Finset.mem_singleton.mp hpq] at hne
        exact hne hc3
      · -- Neither case holds: NO weight-W singleton pairs exist at all!
        intro e₁ e₂ hwt
        by_contra hne
        obtain ⟨p, q, rfl, rfl, hle⟩ := hsing e₁ e₂ hwt hne
        have hR_eq : (p.1 : ℕ) + (q.1 : ℕ) = R := hpair_R p q hwt
        have hdeg := hD' (genMon p) (genMon q) hne
        rcases classify_deg_pair hle (by omega) hba hdeg with ⟨ha', _⟩ | ⟨hb1, ha', _⟩
        · exact hcase1 (by omega)
        · exact hcase2 ⟨hb1, by omega⟩
  intro e₁ e₂ hne
  have hle := hW' e₁ e₂ hne
  by_cases heq : mayWt e₁ + mayWt e₂ = W
  · exact (hne (htop_zero e₁ e₂ heq)).elim
  · omega

/-! ### Section 6: Weight-6 Witnesses, May-Weight Descent, `W ≤ 4` Contradiction, and `theorem_caseA` -/

private def g1 (k : ℕ) : Gen := (1, k)
private def g2 (k : ℕ) : Gen := (⟨2, by omega⟩, k)
private def g3 (k : ℕ) : Gen := (⟨3, by omega⟩, k)

private lemma ite_and_mul (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∧ Q then (1 : ZMod 2) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma milnorComul_g1 (k : ℕ) :
    milnorComul (MvPolynomial.monomial (genMon (g1 k)) (1 : ZMod 2)) =
      MvPolynomial.monomial (genMon (g1 k)) 1 ⊗ₜ[ZMod 2] 1 +
      1 ⊗ₜ[ZMod 2] MvPolynomial.monomial (genMon (g1 k)) 1 := by
  rw [genMon, milnorComul_monomial_gen]
  change ∑ x ∈ Finset.range 2, (xi (1 - x) ^ 2 ^ (x + k)) ⊗ₜ[ZMod 2] (xi x ^ 2 ^ k) = _
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, zero_add, Nat.sub_self]
  rw [xi_pow_eq_monomial 1 (2 ^ k), xi_pow_eq_monomial 0 (2 ^ k), xi_pow_eq_monomial 0 (2 ^ (1 + k))]
  simp only [Nat.one_ne_zero, ↓reduceDIte, ↓reduceIte]
  rfl

private lemma milnorComul_g2 (k : ℕ) :
    milnorComul (MvPolynomial.monomial (genMon (g2 k)) (1 : ZMod 2)) =
      MvPolynomial.monomial (genMon (g2 k)) 1 ⊗ₜ[ZMod 2] 1 +
      MvPolynomial.monomial (genMon (g1 (k + 1))) 1 ⊗ₜ[ZMod 2] MvPolynomial.monomial (genMon (g1 k)) 1 +
      1 ⊗ₜ[ZMod 2] MvPolynomial.monomial (genMon (g2 k)) 1 := by
  rw [genMon, milnorComul_monomial_gen]
  change ∑ x ∈ Finset.range 3, (xi (2 - x) ^ 2 ^ (x + k)) ⊗ₜ[ZMod 2] (xi x ^ 2 ^ k) = _
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, zero_add, Nat.sub_self]
  rw [xi_pow_eq_monomial 2 (2 ^ k), xi_pow_eq_monomial 0 (2 ^ k),
      xi_pow_eq_monomial 1 (2 ^ (1 + k)), xi_pow_eq_monomial 1 (2 ^ k),
      xi_pow_eq_monomial 0 (2 ^ (2 + k))]
  simp only [OfNat.ofNat_ne_zero, ↓reduceDIte, ↓reduceIte, Nat.one_ne_zero]
  have h1 : (1 : ℕ) + k = k + 1 := by omega
  rw [h1]
  rfl

private lemma milnorComul_g3 (k : ℕ) :
    milnorComul (MvPolynomial.monomial (genMon (g3 k)) (1 : ZMod 2)) =
      MvPolynomial.monomial (genMon (g3 k)) 1 ⊗ₜ[ZMod 2] 1 +
      MvPolynomial.monomial (genMon (g2 (k + 1))) 1 ⊗ₜ[ZMod 2] MvPolynomial.monomial (genMon (g1 k)) 1 +
      MvPolynomial.monomial (genMon (g1 (k + 2))) 1 ⊗ₜ[ZMod 2] MvPolynomial.monomial (genMon (g2 k)) 1 +
      1 ⊗ₜ[ZMod 2] MvPolynomial.monomial (genMon (g3 k)) 1 := by
  rw [genMon, milnorComul_monomial_gen]
  change ∑ x ∈ Finset.range 4, (xi (3 - x) ^ 2 ^ (x + k)) ⊗ₜ[ZMod 2] (xi x ^ 2 ^ k) = _
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, zero_add, Nat.sub_self]
  rw [xi_pow_eq_monomial 3 (2 ^ k), xi_pow_eq_monomial 0 (2 ^ k),
      xi_pow_eq_monomial 2 (2 ^ (1 + k)), xi_pow_eq_monomial 1 (2 ^ k),
      xi_pow_eq_monomial 1 (2 ^ (2 + k)), xi_pow_eq_monomial 2 (2 ^ k),
      xi_pow_eq_monomial 0 (2 ^ (3 + k))]
  simp only [OfNat.ofNat_ne_zero, ↓reduceDIte, ↓reduceIte, Nat.one_ne_zero]
  have h1 : (1 : ℕ) + k = k + 1 := by omega
  have h2 : (2 : ℕ) + k = k + 2 := by omega
  rw [h1, h2]
  rfl

private lemma coeffTensor_monomial_tmul (e₁ e₂ a b : ℕ+ →₀ ℕ) :
    coeffTensor e₁ e₂ (MvPolynomial.monomial a (1 : ZMod 2) ⊗ₜ[ZMod 2] MvPolynomial.monomial b 1) =
      if a = e₁ ∧ b = e₂ then 1 else 0 := by
  rw [coeffTensor_tmul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  by_cases h1 : a = e₁ <;> by_cases h2 : b = e₂ <;> simp [h1, h2]

private lemma coeffTensor_one_left {e₁ e₂ : ℕ+ →₀ ℕ} (he₁ : e₁ ≠ 0) (q : MilnorDual) :
    coeffTensor e₁ e₂ (1 ⊗ₜ[ZMod 2] q) = 0 := by
  rw [coeffTensor_tmul]
  have h1 : (1 : MilnorDual) = MvPolynomial.monomial 0 1 := rfl
  rw [h1, MvPolynomial.coeff_monomial, if_neg he₁.symm, zero_mul]

private lemma coeffTensor_one_right {e₁ e₂ : ℕ+ →₀ ℕ} (he₂ : e₂ ≠ 0) (p : MilnorDual) :
    coeffTensor e₁ e₂ (p ⊗ₜ[ZMod 2] 1) = 0 := by
  rw [coeffTensor_tmul]
  have h1 : (1 : MilnorDual) = MvPolynomial.monomial 0 1 := rfl
  rw [h1, MvPolynomial.coeff_monomial, if_neg he₂.symm, mul_zero]

private lemma genMon_add_ne_zero (p q : Gen) : genMon p + genMon q ≠ 0 := by
  intro h
  have := Finsupp.ext_iff.mp h p.1
  simp only [Finsupp.add_apply, genMon, Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at this
  have := Nat.two_pow_pos p.2
  omega

private lemma genMon_g1_add_self (k : ℕ) :
    genMon (g1 k) + genMon (g1 k) = genMon (g1 (k + 1)) := by
  ext r
  simp only [Finsupp.add_apply, genMon, g1]
  by_cases hr : r = 1
  · subst hr; simp only [Finsupp.single_eq_same]; ring
  · simp [Finsupp.single_eq_of_ne (Ne.symm hr)]

/-- Weight-6 witness `wRel1 s` for `D = 6 * 2^s = 2^(s+2) + 2^(s+1)`. -/
private noncomputable def wRel1 (s : ℕ) : CobarTerm 2 :=
  bar2 (monAug0 (genMon (g2 s) + genMon (g1 (s + 1)))) (genAug (g1 s)) +
  bar2 (genAug (g1 (s + 1))) (monAug0 (genMon (g2 s) + genMon (g1 s))) +
  bar2 (genAug (g2 s)) (genAug (g2 s))

private lemma wRel1_homogDeg (s : ℕ) : HomogDeg2 (2 ^ (s + 2) + 2 ^ (s + 1)) (wRel1 s) := by
  intro e₁ e₂ hne
  unfold wRel1 at hne
  rw [map_add, map_add, coeff2_bar2, coeff2_bar2, coeff2_bar2] at hne
  simp only [genAug, coeffAug_monAug0 _ _ (genMon_add_ne_zero _ _),
    coeffAug_monAug _ _ (genMon_ne_zero _)] at hne
  by_cases h1 : genMon (g2 s) + genMon (g1 (s + 1)) = e₁ ∧ genMon (g1 s) = e₂
  · rw [← h1.1, ← h1.2, monDeg_add, monDeg_genMon, monDeg_genMon, monDeg_genMon]
    change 2 ^ s * (2 ^ 2 - 1) + 2 ^ (s + 1) * (2 ^ 1 - 1) + 2 ^ s * (2 ^ 1 - 1) = _; ring
  · by_cases h2 : genMon (g1 (s + 1)) = e₁ ∧ genMon (g2 s) + genMon (g1 s) = e₂
    · rw [← h2.1, ← h2.2, monDeg_add, monDeg_genMon, monDeg_genMon, monDeg_genMon]
      change 2 ^ (s + 1) * (2 ^ 1 - 1) + (2 ^ s * (2 ^ 2 - 1) + 2 ^ s * (2 ^ 1 - 1)) = _; ring
    · by_cases h3 : genMon (g2 s) = e₁ ∧ genMon (g2 s) = e₂
      · rw [← h3.1, ← h3.2, monDeg_genMon]
        change 2 ^ s * (2 ^ 2 - 1) + 2 ^ s * (2 ^ 2 - 1) = _; ring
      · exfalso; apply hne
        have ht1 : (if genMon (g2 s) + genMon (g1 (s + 1)) = e₁ then (1 : ZMod 2) else 0) *
            (if genMon (g1 s) = e₂ then 1 else 0) = 0 := by
          by_cases ha : genMon (g2 s) + genMon (g1 (s + 1)) = e₁ <;>
          by_cases hb : genMon (g1 s) = e₂ <;> simp_all
        have ht2 : (if genMon (g1 (s + 1)) = e₁ then (1 : ZMod 2) else 0) *
            (if genMon (g2 s) + genMon (g1 s) = e₂ then 1 else 0) = 0 := by
          by_cases ha : genMon (g1 (s + 1)) = e₁ <;>
          by_cases hb : genMon (g2 s) + genMon (g1 s) = e₂ <;> simp_all
        have ht3 : (if genMon (g2 s) = e₁ then (1 : ZMod 2) else 0) *
            (if genMon (g2 s) = e₂ then 1 else 0) = 0 := by
          by_cases ha : genMon (g2 s) = e₁ <;>
          by_cases hb : genMon (g2 s) = e₂ <;> simp_all
        rw [ht1, ht2, ht3, add_zero, add_zero]

private lemma wRel1_mayWtLe (s : ℕ) : MayWtLe2 6 (wRel1 s) := by
  intro e₁ e₂ hne
  unfold wRel1 at hne
  rw [map_add, map_add, coeff2_bar2, coeff2_bar2, coeff2_bar2] at hne
  simp only [genAug, coeffAug_monAug0 _ _ (genMon_add_ne_zero _ _),
    coeffAug_monAug _ _ (genMon_ne_zero _)] at hne
  by_cases h1 : genMon (g2 s) + genMon (g1 (s + 1)) = e₁ ∧ genMon (g1 s) = e₂
  · rw [← h1.1, ← h1.2]
    have hle := mayWt_add_le (genMon (g2 s)) (genMon (g1 (s + 1)))
    rw [mayWt_genMon, mayWt_genMon] at hle
    rw [mayWt_genMon]
    have : 2 * ((g2 s).1 : ℕ) - 1 = 3 := rfl
    have : 2 * ((g1 (s + 1)).1 : ℕ) - 1 = 1 := rfl
    have : 2 * ((g1 s).1 : ℕ) - 1 = 1 := rfl
    omega
  · by_cases h2 : genMon (g1 (s + 1)) = e₁ ∧ genMon (g2 s) + genMon (g1 s) = e₂
    · rw [← h2.1, ← h2.2]
      have hle := mayWt_add_le (genMon (g2 s)) (genMon (g1 s))
      rw [mayWt_genMon, mayWt_genMon] at hle
      rw [mayWt_genMon]
      have : 2 * ((g2 s).1 : ℕ) - 1 = 3 := rfl
      have : 2 * ((g1 s).1 : ℕ) - 1 = 1 := rfl
      have : 2 * ((g1 (s + 1)).1 : ℕ) - 1 = 1 := rfl
      omega
    · by_cases h3 : genMon (g2 s) = e₁ ∧ genMon (g2 s) = e₂
      · rw [← h3.1, ← h3.2, mayWt_genMon]
        have : 2 * ((g2 s).1 : ℕ) - 1 = 3 := rfl
        omega
      · exfalso; apply hne
        have ht1 : (if genMon (g2 s) + genMon (g1 (s + 1)) = e₁ then (1 : ZMod 2) else 0) *
            (if genMon (g1 s) = e₂ then 1 else 0) = 0 := by
          by_cases ha : genMon (g2 s) + genMon (g1 (s + 1)) = e₁ <;>
          by_cases hb : genMon (g1 s) = e₂ <;> simp_all
        have ht2 : (if genMon (g1 (s + 1)) = e₁ then (1 : ZMod 2) else 0) *
            (if genMon (g2 s) + genMon (g1 s) = e₂ then 1 else 0) = 0 := by
          by_cases ha : genMon (g1 (s + 1)) = e₁ <;>
          by_cases hb : genMon (g2 s) + genMon (g1 s) = e₂ <;> simp_all
        have ht3 : (if genMon (g2 s) = e₁ then (1 : ZMod 2) else 0) *
            (if genMon (g2 s) = e₂ then 1 else 0) = 0 := by
          by_cases ha : genMon (g2 s) = e₁ <;>
          by_cases hb : genMon (g2 s) = e₂ <;> simp_all
        rw [ht1, ht2, ht3, add_zero, add_zero]

private lemma wRel1_coeff2_top (s : ℕ) {e₁ e₂ : ℕ+ →₀ ℕ} (hwt : mayWt e₁ + mayWt e₂ = 6) :
    coeff2 e₁ e₂ (wRel1 s) = if e₁ = genMon (g2 s) ∧ e₂ = genMon (g2 s) then 1 else 0 := by
  unfold wRel1
  rw [map_add, map_add, coeff2_bar2, coeff2_bar2, coeff2_bar2]
  simp only [genAug, coeffAug_monAug0 _ _ (genMon_add_ne_zero _ _),
    coeffAug_monAug _ _ (genMon_ne_zero _)]
  have h1 : (if genMon (g2 s) + genMon (g1 (s + 1)) = e₁ then (1 : ZMod 2) else 0) *
      (if genMon (g1 s) = e₂ then 1 else 0) = 0 := by
    by_cases ha : genMon (g2 s) + genMon (g1 (s + 1)) = e₁
    · by_cases hb : genMon (g1 s) = e₂
      · exfalso
        have hle := mayWt_add_le (genMon (g2 s)) (genMon (g1 (s + 1)))
        rw [ha, mayWt_genMon, mayWt_genMon] at hle
        rw [← hb, mayWt_genMon] at hwt
        have : 2 * ((g2 s).1 : ℕ) - 1 = 3 := rfl
        have : 2 * ((g1 (s + 1)).1 : ℕ) - 1 = 1 := rfl
        have : 2 * ((g1 s).1 : ℕ) - 1 = 1 := rfl
        omega
      · simp [hb]
    · simp [ha]
  have h2 : (if genMon (g1 (s + 1)) = e₁ then (1 : ZMod 2) else 0) *
      (if genMon (g2 s) + genMon (g1 s) = e₂ then 1 else 0) = 0 := by
    by_cases ha : genMon (g1 (s + 1)) = e₁
    · by_cases hb : genMon (g2 s) + genMon (g1 s) = e₂
      · exfalso
        have hle := mayWt_add_le (genMon (g2 s)) (genMon (g1 s))
        rw [hb, mayWt_genMon, mayWt_genMon] at hle
        rw [← ha, mayWt_genMon] at hwt
        have : 2 * ((g2 s).1 : ℕ) - 1 = 3 := rfl
        have : 2 * ((g1 s).1 : ℕ) - 1 = 1 := rfl
        have : 2 * ((g1 (s + 1)).1 : ℕ) - 1 = 1 := rfl
        omega
      · simp [hb]
    · simp [ha]
  rw [h1, h2, add_zero, zero_add]
  by_cases ha : e₁ = genMon (g2 s) <;> by_cases hb : e₂ = genMon (g2 s) <;> simp [ha, hb, eq_comm]

private lemma coeff3_cobarDiff2_wRel1 (s : ℕ) {e₁ e₂ e₃ : ℕ+ →₀ ℕ}
    (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (he₃ : e₃ ≠ 0) :
    coeff3 e₁ e₂ e₃ (cobarDiff 2 (wRel1 s)) =
      coeff3 e₁ e₂ e₃
        (bar3 (genAug (g1 (s + 2))) (genAug (g1 s)) (genAug (g1 s)) +
         bar3 (genAug (g1 (s + 1))) (genAug (g1 (s + 1))) (genAug (g1 (s + 1)))) := by
  unfold wRel1
  rw [map_add, map_add, map_add, map_add]
  rw [coeff3_cobarDiff2_bar2 he₁ he₂ he₃, coeff3_cobarDiff2_bar2 he₁ he₂ he₃,
      coeff3_cobarDiff2_bar2 he₁ he₂ he₃]
  have hm1_g1 : ∀ k, coeffTensor e₁ e₂ (milnorComul (genAug (g1 k)).1) = 0 := fun k => by
    change coeffTensor e₁ e₂ (milnorComul (MvPolynomial.monomial (genMon (g1 k)) 1)) = 0
    rw [milnorComul_g1, map_add, coeffTensor_one_right he₂, coeffTensor_one_left he₁, add_zero]
  have hm2_g1 : ∀ k, coeffTensor e₂ e₃ (milnorComul (genAug (g1 k)).1) = 0 := fun k => by
    change coeffTensor e₂ e₃ (milnorComul (MvPolynomial.monomial (genMon (g1 k)) 1)) = 0
    rw [milnorComul_g1, map_add, coeffTensor_one_right he₃, coeffTensor_one_left he₂, add_zero]
  have hm1_g2 : coeffTensor e₁ e₂ (milnorComul (genAug (g2 s)).1) =
      if genMon (g1 (s + 1)) = e₁ ∧ genMon (g1 s) = e₂ then 1 else 0 := by
    change coeffTensor e₁ e₂ (milnorComul (MvPolynomial.monomial (genMon (g2 s)) 1)) = _
    rw [milnorComul_g2, map_add, map_add, coeffTensor_one_right he₂, coeffTensor_one_left he₁,
        zero_add, add_zero, coeffTensor_monomial_tmul]
  have hm2_g2 : coeffTensor e₂ e₃ (milnorComul (genAug (g2 s)).1) =
      if genMon (g1 (s + 1)) = e₂ ∧ genMon (g1 s) = e₃ then 1 else 0 := by
    change coeffTensor e₂ e₃ (milnorComul (MvPolynomial.monomial (genMon (g2 s)) 1)) = _
    rw [milnorComul_g2, map_add, map_add, coeffTensor_one_right he₃, coeffTensor_one_left he₂,
        zero_add, add_zero, coeffTensor_monomial_tmul]
  have hm1_prod1 : coeffTensor e₁ e₂ (milnorComul (monAug0 (genMon (g2 s) + genMon (g1 (s + 1)))).1) =
      (if genMon (g2 s) = e₁ ∧ genMon (g1 (s + 1)) = e₂ then 1 else 0) +
      (if genMon (g1 (s + 2)) = e₁ ∧ genMon (g1 s) = e₂ then 1 else 0) +
      (if genMon (g1 (s + 1)) = e₁ ∧ genMon (g1 s) + genMon (g1 (s + 1)) = e₂ then 1 else 0) +
      (if genMon (g1 (s + 1)) = e₁ ∧ genMon (g2 s) = e₂ then 1 else 0) := by
    rw [monAug0, dif_neg (genMon_add_ne_zero _ _), monAug_coe]
    have hmul : MvPolynomial.monomial (genMon (g2 s) + genMon (g1 (s + 1))) (1 : ZMod 2) =
        MvPolynomial.monomial (genMon (g2 s)) 1 * MvPolynomial.monomial (genMon (g1 (s + 1))) 1 := by
      rw [MvPolynomial.monomial_mul, one_mul]
    rw [hmul, map_mul, milnorComul_g2, milnorComul_g1]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      MvPolynomial.monomial_mul, map_add, coeffTensor_one_right he₂, coeffTensor_one_left he₁,
      coeffTensor_monomial_tmul, genMon_g1_add_self]
    ring
  have hm2_prod2 : coeffTensor e₂ e₃ (milnorComul (monAug0 (genMon (g2 s) + genMon (g1 s))).1) =
      (if genMon (g2 s) = e₂ ∧ genMon (g1 s) = e₃ then 1 else 0) +
      (if genMon (g1 (s + 1)) + genMon (g1 s) = e₂ ∧ genMon (g1 s) = e₃ then 1 else 0) +
      (if genMon (g1 (s + 1)) = e₂ ∧ genMon (g1 (s + 1)) = e₃ then 1 else 0) +
      (if genMon (g1 s) = e₂ ∧ genMon (g2 s) = e₃ then 1 else 0) := by
    rw [monAug0, dif_neg (genMon_add_ne_zero _ _), monAug_coe]
    have hmul : MvPolynomial.monomial (genMon (g2 s) + genMon (g1 s)) (1 : ZMod 2) =
        MvPolynomial.monomial (genMon (g2 s)) 1 * MvPolynomial.monomial (genMon (g1 s)) 1 := by
      rw [MvPolynomial.monomial_mul, one_mul]
    rw [hmul, map_mul, milnorComul_g2, milnorComul_g1]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      MvPolynomial.monomial_mul, map_add, coeffTensor_one_right he₃, coeffTensor_one_left he₂,
      coeffTensor_monomial_tmul, genMon_g1_add_self]
    ring
  rw [hm2_g1, hm1_g1, hm1_g2, hm2_g2, hm1_prod1, hm2_prod2]
  rw [map_add, coeff3_bar3, coeff3_bar3]
  simp only [mul_zero, zero_mul, add_zero, zero_add, genAug,
    coeffAug_monAug _ _ (genMon_ne_zero _), coeffAug_monAug0 _ _ (genMon_add_ne_zero _ _),
    ite_and_mul]
  have hcomm : genMon (g1 s) + genMon (g1 (s + 1)) = genMon (g1 (s + 1)) + genMon (g1 s) := add_comm _ _
  rw [hcomm]
  have h2 : (2 : ZMod 2) = 0 := rfl
  ring_nf
  simp only [h2, mul_zero, zero_mul, add_zero, zero_add]

/-- Weight-6 witness `wRel2 b` for `D = 9 * 2^b = 2^(b+3) + 2^b`. -/
private noncomputable def wRel2Raw (b : ℕ) : CobarTerm 2 :=
  bar2 (genAug (g1 (b + 2))) (monAug0 (genMon (g1 (b + 1)) + genMon (g2 b))) +
  bar2 (genAug (g2 (b + 1))) (genAug (g2 b)) +
  bar2 (genAug (g3 b)) (genAug (g1 (b + 1))) +
  bar2 (genAug (g2 (b + 1))) (monAug0 (genMon (g1 (b + 1)) + genMon (g1 b)))

private noncomputable def uRel2Fix (b : ℕ) : CobarTerm 1 :=
  bar1 (monAug0 (genMon (g2 (b + 1)) + genMon (g2 b))) +
  bar1 (monAug0 (genMon (g3 b) + genMon (g1 (b + 1))))

private noncomputable def wRel2 (b : ℕ) : CobarTerm 2 :=
  wRel2Raw b + cobarDiff 1 (uRel2Fix b)

private lemma wRel2_homogDeg (b : ℕ) : HomogDeg2 (2 ^ (b + 3) + 2 ^ b) (wRel2 b) := by
  intro e₁ e₂ hne
  have hne1 : e₁ ≠ 0 := by
    intro h0; subst h0
    obtain ⟨s', hs'_ne, hw'⟩ := cobarTerm2_eq_sum (wRel2 b)
    rw [hw', coeff2_sum_monAug0 s' hs'_ne, if_neg (fun h => (hs'_ne _ h).1 rfl)] at hne
    exact hne rfl
  have hne2 : e₂ ≠ 0 := by
    intro h0; subst h0
    obtain ⟨s', hs'_ne, hw'⟩ := cobarTerm2_eq_sum (wRel2 b)
    rw [hw', coeff2_sum_monAug0 s' hs'_ne, if_neg (fun h => (hs'_ne _ h).2 rfl)] at hne
    exact hne rfl
  unfold wRel2 at hne
  rw [map_add] at hne
  by_cases hraw : coeff2 e₁ e₂ (wRel2Raw b) ≠ 0
  · unfold wRel2Raw at hraw
    rw [map_add, map_add, map_add, coeff2_bar2, coeff2_bar2, coeff2_bar2, coeff2_bar2] at hraw
    simp only [genAug, coeffAug_monAug0 _ _ (genMon_add_ne_zero _ _),
      coeffAug_monAug _ _ (genMon_ne_zero _)] at hraw
    by_cases h1 : genMon (g1 (b + 2)) = e₁ ∧ genMon (g1 (b + 1)) + genMon (g2 b) = e₂
    · rw [← h1.1, ← h1.2, monDeg_add, monDeg_genMon, monDeg_genMon, monDeg_genMon]
      change 2 ^ (b + 2) * (2 ^ 1 - 1) + (2 ^ (b + 1) * (2 ^ 1 - 1) + 2 ^ b * (2 ^ 2 - 1)) = _; ring
    · by_cases h2 : genMon (g2 (b + 1)) = e₁ ∧ genMon (g2 b) = e₂
      · rw [← h2.1, ← h2.2, monDeg_genMon, monDeg_genMon]
        change 2 ^ (b + 1) * (2 ^ 2 - 1) + 2 ^ b * (2 ^ 2 - 1) = _; ring
      · by_cases h3 : genMon (g3 b) = e₁ ∧ genMon (g1 (b + 1)) = e₂
        · rw [← h3.1, ← h3.2, monDeg_genMon, monDeg_genMon]
          change 2 ^ b * (2 ^ 3 - 1) + 2 ^ (b + 1) * (2 ^ 1 - 1) = _; ring
        · by_cases h4 : genMon (g2 (b + 1)) = e₁ ∧ genMon (g1 (b + 1)) + genMon (g1 b) = e₂
          · rw [← h4.1, ← h4.2, monDeg_add, monDeg_genMon, monDeg_genMon, monDeg_genMon]
            change 2 ^ (b + 1) * (2 ^ 2 - 1) + (2 ^ (b + 1) * (2 ^ 1 - 1) + 2 ^ b * (2 ^ 1 - 1)) = _; ring
          · exfalso; apply hraw
            have ht1 : (if genMon (g1 (b + 2)) = e₁ then (1 : ZMod 2) else 0) *
                (if genMon (g1 (b + 1)) + genMon (g2 b) = e₂ then 1 else 0) = 0 := by
              by_cases ha : genMon (g1 (b + 2)) = e₁ <;>
              by_cases hb : genMon (g1 (b + 1)) + genMon (g2 b) = e₂ <;> simp_all
            have ht2 : (if genMon (g2 (b + 1)) = e₁ then (1 : ZMod 2) else 0) *
                (if genMon (g2 b) = e₂ then 1 else 0) = 0 := by
              by_cases ha : genMon (g2 (b + 1)) = e₁ <;>
              by_cases hb : genMon (g2 b) = e₂ <;> simp_all
            have ht3 : (if genMon (g3 b) = e₁ then (1 : ZMod 2) else 0) *
                (if genMon (g1 (b + 1)) = e₂ then 1 else 0) = 0 := by
              by_cases ha : genMon (g3 b) = e₁ <;>
              by_cases hb : genMon (g1 (b + 1)) = e₂ <;> simp_all
            have ht4 : (if genMon (g2 (b + 1)) = e₁ then (1 : ZMod 2) else 0) *
                (if genMon (g1 (b + 1)) + genMon (g1 b) = e₂ then 1 else 0) = 0 := by
              by_cases ha : genMon (g2 (b + 1)) = e₁ <;>
              by_cases hb : genMon (g1 (b + 1)) + genMon (g1 b) = e₂ <;> simp_all
            rw [ht1, ht2, ht3, ht4]; simp
  · push_neg at hraw
    rw [hraw, zero_add] at hne
    unfold uRel2Fix at hne
    rw [map_add, map_add, coeff2_cobarDiff1 hne1 hne2, coeff2_cobarDiff1 hne1 hne2,
        monAug0, dif_neg (genMon_add_ne_zero _ _), monAug_coe,
        monAug0, dif_neg (genMon_add_ne_zero _ _), monAug_coe] at hne
    by_cases ht1 : coeffTensor e₁ e₂ (milnorComul (MvPolynomial.monomial (genMon (g2 (b + 1)) + genMon (g2 b)) 1)) ≠ 0
    · have hd := (milnorComul_monDeg_and_mayWt _ e₁ e₂ ht1).1
      rw [monDeg_add, monDeg_genMon, monDeg_genMon] at hd
      change monDeg e₁ + monDeg e₂ = 2 ^ (b + 1) * (2 ^ 2 - 1) + 2 ^ b * (2 ^ 2 - 1) at hd
      rw [hd]; ring
    · push_neg at ht1
      rw [ht1, zero_add] at hne
      have hd := (milnorComul_monDeg_and_mayWt _ e₁ e₂ hne).1
      rw [monDeg_add, monDeg_genMon, monDeg_genMon] at hd
      change monDeg e₁ + monDeg e₂ = 2 ^ b * (2 ^ 3 - 1) + 2 ^ (b + 1) * (2 ^ 1 - 1) at hd
      rw [hd]; ring

private lemma wRel2_mayWtLe (b : ℕ) : MayWtLe2 6 (wRel2 b) := by
  intro e₁ e₂ hne
  have hne1 : e₁ ≠ 0 := by
    intro h0; subst h0
    obtain ⟨s', hs'_ne, hw'⟩ := cobarTerm2_eq_sum (wRel2 b)
    rw [hw', coeff2_sum_monAug0 s' hs'_ne, if_neg (fun h => (hs'_ne _ h).1 rfl)] at hne
    exact hne rfl
  have hne2 : e₂ ≠ 0 := by
    intro h0; subst h0
    obtain ⟨s', hs'_ne, hw'⟩ := cobarTerm2_eq_sum (wRel2 b)
    rw [hw', coeff2_sum_monAug0 s' hs'_ne, if_neg (fun h => (hs'_ne _ h).2 rfl)] at hne
    exact hne rfl
  unfold wRel2 at hne
  rw [map_add] at hne
  by_cases hraw : coeff2 e₁ e₂ (wRel2Raw b) ≠ 0
  · unfold wRel2Raw at hraw
    rw [map_add, map_add, map_add, coeff2_bar2, coeff2_bar2, coeff2_bar2, coeff2_bar2] at hraw
    simp only [genAug, coeffAug_monAug0 _ _ (genMon_add_ne_zero _ _),
      coeffAug_monAug _ _ (genMon_ne_zero _)] at hraw
    by_cases h1 : genMon (g1 (b + 2)) = e₁ ∧ genMon (g1 (b + 1)) + genMon (g2 b) = e₂
    · rw [← h1.1, ← h1.2]
      have hle := mayWt_add_le (genMon (g1 (b + 1))) (genMon (g2 b))
      rw [mayWt_genMon, mayWt_genMon] at hle
      rw [mayWt_genMon]
      have : 2 * ((g2 b).1 : ℕ) - 1 = 3 := rfl
      have : 2 * ((g1 (b + 1)).1 : ℕ) - 1 = 1 := rfl
      have : 2 * ((g1 (b + 2)).1 : ℕ) - 1 = 1 := rfl
      omega
    · by_cases h2 : genMon (g2 (b + 1)) = e₁ ∧ genMon (g2 b) = e₂
      · rw [← h2.1, ← h2.2, mayWt_genMon, mayWt_genMon]
        have : 2 * ((g2 (b + 1)).1 : ℕ) - 1 = 3 := rfl
        have : 2 * ((g2 b).1 : ℕ) - 1 = 3 := rfl
        omega
      · by_cases h3 : genMon (g3 b) = e₁ ∧ genMon (g1 (b + 1)) = e₂
        · rw [← h3.1, ← h3.2, mayWt_genMon, mayWt_genMon]
          have : 2 * ((g3 b).1 : ℕ) - 1 = 5 := rfl
          have : 2 * ((g1 (b + 1)).1 : ℕ) - 1 = 1 := rfl
          omega
        · by_cases h4 : genMon (g2 (b + 1)) = e₁ ∧ genMon (g1 (b + 1)) + genMon (g1 b) = e₂
          · rw [← h4.1, ← h4.2]
            have hle := mayWt_add_le (genMon (g1 (b + 1))) (genMon (g1 b))
            rw [mayWt_genMon, mayWt_genMon] at hle
            rw [mayWt_genMon]
            have : 2 * ((g2 (b + 1)).1 : ℕ) - 1 = 3 := rfl
            have : 2 * ((g1 (b + 1)).1 : ℕ) - 1 = 1 := rfl
            have : 2 * ((g1 b).1 : ℕ) - 1 = 1 := rfl
            omega
          · exfalso; apply hraw
            have ht1 : (if genMon (g1 (b + 2)) = e₁ then (1 : ZMod 2) else 0) *
                (if genMon (g1 (b + 1)) + genMon (g2 b) = e₂ then 1 else 0) = 0 := by
              by_cases ha : genMon (g1 (b + 2)) = e₁ <;>
              by_cases hb : genMon (g1 (b + 1)) + genMon (g2 b) = e₂ <;> simp_all
            have ht2 : (if genMon (g2 (b + 1)) = e₁ then (1 : ZMod 2) else 0) *
                (if genMon (g2 b) = e₂ then 1 else 0) = 0 := by
              by_cases ha : genMon (g2 (b + 1)) = e₁ <;>
              by_cases hb : genMon (g2 b) = e₂ <;> simp_all
            have ht3 : (if genMon (g3 b) = e₁ then (1 : ZMod 2) else 0) *
                (if genMon (g1 (b + 1)) = e₂ then 1 else 0) = 0 := by
              by_cases ha : genMon (g3 b) = e₁ <;>
              by_cases hb : genMon (g1 (b + 1)) = e₂ <;> simp_all
            have ht4 : (if genMon (g2 (b + 1)) = e₁ then (1 : ZMod 2) else 0) *
                (if genMon (g1 (b + 1)) + genMon (g1 b) = e₂ then 1 else 0) = 0 := by
              by_cases ha : genMon (g2 (b + 1)) = e₁ <;>
              by_cases hb : genMon (g1 (b + 1)) + genMon (g1 b) = e₂ <;> simp_all
            rw [ht1, ht2, ht3, ht4]; simp
  · push_neg at hraw
    rw [hraw, zero_add] at hne
    unfold uRel2Fix at hne
    rw [map_add, map_add, coeff2_cobarDiff1 hne1 hne2, coeff2_cobarDiff1 hne1 hne2,
        monAug0, dif_neg (genMon_add_ne_zero _ _), monAug_coe,
        monAug0, dif_neg (genMon_add_ne_zero _ _), monAug_coe] at hne
    by_cases ht1 : coeffTensor e₁ e₂ (milnorComul (MvPolynomial.monomial (genMon (g2 (b + 1)) + genMon (g2 b)) 1)) ≠ 0
    · have hw := (milnorComul_monDeg_and_mayWt _ e₁ e₂ ht1).2
      have hle := mayWt_add_le (genMon (g2 (b + 1))) (genMon (g2 b))
      rw [mayWt_genMon, mayWt_genMon] at hle
      have : 2 * ((g2 (b + 1)).1 : ℕ) - 1 = 3 := rfl
      have : 2 * ((g2 b).1 : ℕ) - 1 = 3 := rfl
      omega
    · push_neg at ht1
      rw [ht1, zero_add] at hne
      have hw := (milnorComul_monDeg_and_mayWt _ e₁ e₂ hne).2
      have hle := mayWt_add_le (genMon (g3 b)) (genMon (g1 (b + 1)))
      rw [mayWt_genMon, mayWt_genMon] at hle
      have : 2 * ((g3 b).1 : ℕ) - 1 = 5 := rfl
      have : 2 * ((g1 (b + 1)).1 : ℕ) - 1 = 1 := rfl
      omega

private lemma wRel2_coeff2_top (b : ℕ) {e₁ e₂ : ℕ+ →₀ ℕ} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0)
    (hwt : mayWt e₁ + mayWt e₂ = 6) :
    coeff2 e₁ e₂ (wRel2 b) =
      (if e₁ = genMon (g1 (b + 1)) ∧ e₂ = genMon (g3 b) then 1 else 0) +
      (if e₁ = genMon (g2 b) ∧ e₂ = genMon (g2 (b + 1)) then 1 else 0) := by
  unfold wRel2 wRel2Raw uRel2Fix
  rw [map_add, map_add, map_add, map_add, map_add, map_add,
      coeff2_bar2, coeff2_bar2, coeff2_bar2, coeff2_bar2,
      coeff2_cobarDiff1 he₁ he₂, coeff2_cobarDiff1 he₁ he₂]
  simp only [genAug, coeffAug_monAug0 _ _ (genMon_add_ne_zero _ _),
    coeffAug_monAug _ _ (genMon_ne_zero _)]
  simp only [monAug0, dif_neg (genMon_add_ne_zero _ _), monAug_coe]
  -- Weight-5 terms in wRel2Raw vanish at weight 6
  have ht1 : (if genMon (g1 (b + 2)) = e₁ then (1 : ZMod 2) else 0) *
      (if genMon (g1 (b + 1)) + genMon (g2 b) = e₂ then 1 else 0) = 0 := by
    by_cases ha : genMon (g1 (b + 2)) = e₁
    · by_cases hb : genMon (g1 (b + 1)) + genMon (g2 b) = e₂
      · exfalso
        have hle := mayWt_add_le (genMon (g1 (b + 1))) (genMon (g2 b))
        rw [hb, mayWt_genMon, mayWt_genMon] at hle
        rw [← ha, mayWt_genMon] at hwt
        have : 2 * ((g2 b).1 : ℕ) - 1 = 3 := rfl
        have : 2 * ((g1 (b + 1)).1 : ℕ) - 1 = 1 := rfl
        have : 2 * ((g1 (b + 2)).1 : ℕ) - 1 = 1 := rfl
        omega
      · simp [hb]
    · simp [ha]
  have ht4 : (if genMon (g2 (b + 1)) = e₁ then (1 : ZMod 2) else 0) *
      (if genMon (g1 (b + 1)) + genMon (g1 b) = e₂ then 1 else 0) = 0 := by
    by_cases ha : genMon (g2 (b + 1)) = e₁
    · by_cases hb : genMon (g1 (b + 1)) + genMon (g1 b) = e₂
      · exfalso
        have hle := mayWt_add_le (genMon (g1 (b + 1))) (genMon (g1 b))
        rw [hb, mayWt_genMon, mayWt_genMon] at hle
        rw [← ha, mayWt_genMon] at hwt
        have : 2 * ((g2 (b + 1)).1 : ℕ) - 1 = 3 := rfl
        have : 2 * ((g1 (b + 1)).1 : ℕ) - 1 = 1 := rfl
        have : 2 * ((g1 b).1 : ℕ) - 1 = 1 := rfl
        omega
      · simp [hb]
    · simp [ha]
  -- Evaluate the two cobarDiff 1 terms at weight 6 via milnorComul_mayWt_eq
  have hd_u1 : Disjoint (monBitSet (genMon (g2 (b + 1)))) (monBitSet (genMon (g2 b))) := by
    rw [monBitSet_genMon, monBitSet_genMon, Finset.disjoint_singleton]
    intro h; have := congrArg Prod.snd h; change b + 1 = b at this; omega
  have hwt_u1 : mayWt (genMon (g2 (b + 1)) + genMon (g2 b)) = 6 := by
    rw [(mayWt_add_eq_iff _ _).mpr hd_u1, mayWt_genMon, mayWt_genMon]; rfl
  have hmb_u1 : monBitSet (genMon (g2 (b + 1)) + genMon (g2 b)) = {g2 (b + 1), g2 b} := by
    rw [monBitSet_add_of_disjoint hd_u1, monBitSet_genMon, monBitSet_genMon]
    ext x; simp
  have hd_u2 : Disjoint (monBitSet (genMon (g3 b))) (monBitSet (genMon (g1 (b + 1)))) := by
    rw [monBitSet_genMon, monBitSet_genMon, Finset.disjoint_singleton]
    intro h; have := congrArg (fun u : Gen => (u.1 : ℕ)) h; change (3 : ℕ) = 1 at this; omega
  have hwt_u2 : mayWt (genMon (g3 b) + genMon (g1 (b + 1))) = 6 := by
    rw [(mayWt_add_eq_iff _ _).mpr hd_u2, mayWt_genMon, mayWt_genMon]; rfl
  have hmb_u2 : monBitSet (genMon (g3 b) + genMon (g1 (b + 1))) = {g3 b, g1 (b + 1)} := by
    rw [monBitSet_add_of_disjoint hd_u2, monBitSet_genMon, monBitSet_genMon]
    ext x; simp
  have hsplit2 : ∀ (p q : Gen), p ≠ q →
      ((Disjoint (monBitSet e₁) (monBitSet e₂) ∧ monBitSet e₁ ∪ monBitSet e₂ = {p, q}) ↔
       ((e₁ = genMon p ∧ e₂ = genMon q) ∨ (e₁ = genMon q ∧ e₂ = genMon p))) := by
    intro p q hpq
    have hA : (monBitSet e₁).Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => he₁ ((monBitSet_eq_empty_iff e₁).mp h))
    have hB : (monBitSet e₂).Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => he₂ ((monBitSet_eq_empty_iff e₂).mp h))
    constructor
    · rintro ⟨hd, hu⟩
      have hcard : (monBitSet e₁).card + (monBitSet e₂).card = 2 := by
        rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_pair hpq]
      have h1 : (monBitSet e₁).card = 1 := by have := Finset.card_pos.mpr hA; have := Finset.card_pos.mpr hB; omega
      have h2 : (monBitSet e₂).card = 1 := by have := Finset.card_pos.mpr hA; have := Finset.card_pos.mpr hB; omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h2
      have hxe : e₁ = genMon x := by rw [← monOfBitSet_monBitSet e₁, hx, monOfBitSet_singleton]
      have hye : e₂ = genMon y := by rw [← monOfBitSet_monBitSet e₂, hy, monOfBitSet_singleton]
      have hxy : x ≠ y := by
        intro h; subst h
        exact Finset.disjoint_left.mp hd (hx ▸ Finset.mem_singleton_self x) (hy ▸ Finset.mem_singleton_self x)
      have hx_in : x ∈ ({p, q} : Finset Gen) := hu ▸ Finset.mem_union_left _ (hx ▸ Finset.mem_singleton_self x)
      have hy_in : y ∈ ({p, q} : Finset Gen) := hu ▸ Finset.mem_union_right _ (hy ▸ Finset.mem_singleton_self y)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
      rcases hx_in with rfl | rfl <;> rcases hy_in with rfl | rfl
      · exact (hxy rfl).elim
      · exact Or.inl ⟨hxe, hye⟩
      · exact Or.inr ⟨hxe, hye⟩
      · exact (hxy rfl).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [monBitSet_genMon, monBitSet_genMon]
        exact ⟨Finset.disjoint_singleton.mpr hpq, by ext x; simp⟩
      · rw [monBitSet_genMon, monBitSet_genMon]
        exact ⟨Finset.disjoint_singleton.mpr hpq.symm, by ext x; simp [or_comm]⟩
  rw [milnorComul_mayWt_eq _ e₁ e₂ (by omega), milnorComul_mayWt_eq _ e₁ e₂ (by omega),
      hmb_u1, hmb_u2, ht1, ht4]
  have hne_u1 : g2 (b + 1) ≠ g2 b := fun h => by
    have := congrArg Prod.snd h; change b + 1 = b at this; omega
  have hne_u2 : g3 b ≠ g1 (b + 1) := fun h => by
    have := congrArg (fun u : Gen => (u.1 : ℕ)) h; change (3 : ℕ) = 1 at this; omega
  simp only [hsplit2 (g2 (b + 1)) (g2 b) hne_u1, hsplit2 (g3 b) (g1 (b + 1)) hne_u2]
  have hor_disj : ∀ (p q : Gen), p ≠ q →
      (if (e₁ = genMon p ∧ e₂ = genMon q) ∨ (e₁ = genMon q ∧ e₂ = genMon p) then (1 : ZMod 2) else 0) =
      (if e₁ = genMon p ∧ e₂ = genMon q then 1 else 0) +
      (if e₁ = genMon q ∧ e₂ = genMon p then 1 else 0) := by
    intro p q hpq
    by_cases h1 : e₁ = genMon p ∧ e₂ = genMon q
    · have h2 : ¬ (e₁ = genMon q ∧ e₂ = genMon p) := by
        rintro ⟨he, _⟩; exact hpq (genMon_inj (h1.1.symm.trans he))
      rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, add_zero]
    · by_cases h2 : e₁ = genMon q ∧ e₂ = genMon p
      · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, zero_add]
      · rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg h1, if_neg h2, add_zero]
  rw [hor_disj _ _ hne_u1, hor_disj _ _ hne_u2]
  simp only [ite_and_mul, eq_comm (a := genMon _)]
  have h2 : (2 : ZMod 2) = 0 := rfl
  ring_nf
  simp only [h2, mul_zero, zero_mul, add_zero, zero_add]

private lemma coeff3_bar3_g1_eq_zero_of_mayWt_ne3 {e₁ e₂ e₃ : ℕ+ →₀ ℕ} (x y z : ℕ)
    (hwt : mayWt e₁ + mayWt e₂ + mayWt e₃ ≠ 3) :
    coeff3 e₁ e₂ e₃ (bar3 (genAug (g1 x)) (genAug (g1 y)) (genAug (g1 z))) = 0 := by
  rw [coeff3_bar3]; dsimp only [genAug]
  rw [coeffAug_monAug _ _ (genMon_ne_zero _), coeffAug_monAug _ _ (genMon_ne_zero _),
      coeffAug_monAug _ _ (genMon_ne_zero _)]
  by_cases h1 : genMon (g1 x) = e₁
  · by_cases h2 : genMon (g1 y) = e₂
    · by_cases h3 : genMon (g1 z) = e₃
      · exfalso; apply hwt
        rw [← h1, ← h2, ← h3]; simp only [mayWt_genMon]; rfl
      · rw [if_neg h3, mul_zero]
    · rw [if_neg h2, mul_zero, zero_mul]
  · rw [if_neg h1, zero_mul, zero_mul]

private lemma coeff3_cobarDiff2_wRel2 (b : ℕ) {e₁ e₂ e₃ : ℕ+ →₀ ℕ}
    (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (he₃ : e₃ ≠ 0) :
    coeff3 e₁ e₂ e₃ (cobarDiff 2 (wRel2 b)) =
      coeff3 e₁ e₂ e₃ (bar3 (genAug (g1 (b + 2))) (genAug (g1 (b + 2))) (genAug (g1 b))) := by
  have hd : cobarDiff 2 (wRel2 b) = cobarDiff 2 (wRel2Raw b) := by
    unfold wRel2; rw [map_add, cobarDiff2_comp_cobarDiff1, add_zero]
  rw [hd]
  unfold wRel2Raw
  rw [map_add, map_add, map_add, map_add, map_add, map_add]
  rw [coeff3_cobarDiff2_bar2 he₁ he₂ he₃, coeff3_cobarDiff2_bar2 he₁ he₂ he₃,
      coeff3_cobarDiff2_bar2 he₁ he₂ he₃, coeff3_cobarDiff2_bar2 he₁ he₂ he₃]
  have hm1_g1 : ∀ k, coeffTensor e₁ e₂ (milnorComul (genAug (g1 k)).1) = 0 := fun k => by
    change coeffTensor e₁ e₂ (milnorComul (MvPolynomial.monomial (genMon (g1 k)) 1)) = 0
    rw [milnorComul_g1, map_add, coeffTensor_one_right he₂, coeffTensor_one_left he₁, add_zero]
  have hm2_g1 : ∀ k, coeffTensor e₂ e₃ (milnorComul (genAug (g1 k)).1) = 0 := fun k => by
    change coeffTensor e₂ e₃ (milnorComul (MvPolynomial.monomial (genMon (g1 k)) 1)) = 0
    rw [milnorComul_g1, map_add, coeffTensor_one_right he₃, coeffTensor_one_left he₂, add_zero]
  have hm1_g2 : ∀ k, coeffTensor e₁ e₂ (milnorComul (genAug (g2 k)).1) =
      if genMon (g1 (k + 1)) = e₁ ∧ genMon (g1 k) = e₂ then 1 else 0 := fun k => by
    change coeffTensor e₁ e₂ (milnorComul (MvPolynomial.monomial (genMon (g2 k)) 1)) = _
    rw [milnorComul_g2, map_add, map_add, coeffTensor_one_right he₂, coeffTensor_one_left he₁,
        zero_add, add_zero, coeffTensor_monomial_tmul]
  have hm2_g2 : ∀ k, coeffTensor e₂ e₃ (milnorComul (genAug (g2 k)).1) =
      if genMon (g1 (k + 1)) = e₂ ∧ genMon (g1 k) = e₃ then 1 else 0 := fun k => by
    change coeffTensor e₂ e₃ (milnorComul (MvPolynomial.monomial (genMon (g2 k)) 1)) = _
    rw [milnorComul_g2, map_add, map_add, coeffTensor_one_right he₃, coeffTensor_one_left he₂,
        zero_add, add_zero, coeffTensor_monomial_tmul]
  have hm1_g3 : coeffTensor e₁ e₂ (milnorComul (genAug (g3 b)).1) =
      (if genMon (g2 (b + 1)) = e₁ ∧ genMon (g1 b) = e₂ then 1 else 0) +
      (if genMon (g1 (b + 2)) = e₁ ∧ genMon (g2 b) = e₂ then 1 else 0) := by
    change coeffTensor e₁ e₂ (milnorComul (MvPolynomial.monomial (genMon (g3 b)) 1)) = _
    rw [milnorComul_g3, map_add, map_add, map_add, coeffTensor_one_right he₂, coeffTensor_one_left he₁,
        zero_add, add_zero, coeffTensor_monomial_tmul, coeffTensor_monomial_tmul]
  have hm2_prod1 : coeffTensor e₂ e₃ (milnorComul (monAug0 (genMon (g1 (b + 1)) + genMon (g2 b))).1) =
      (if genMon (g1 (b + 1)) = e₂ ∧ genMon (g2 b) = e₃ then 1 else 0) +
      (if genMon (g1 (b + 2)) = e₂ ∧ genMon (g1 b) = e₃ then 1 else 0) +
      (if genMon (g1 (b + 1)) = e₂ ∧ genMon (g1 (b + 1)) + genMon (g1 b) = e₃ then 1 else 0) +
      (if genMon (g2 b) = e₂ ∧ genMon (g1 (b + 1)) = e₃ then 1 else 0) := by
    rw [monAug0, dif_neg (genMon_add_ne_zero _ _), monAug_coe]
    have hmul : MvPolynomial.monomial (genMon (g1 (b + 1)) + genMon (g2 b)) (1 : ZMod 2) =
        MvPolynomial.monomial (genMon (g1 (b + 1))) 1 * MvPolynomial.monomial (genMon (g2 b)) 1 := by
      rw [MvPolynomial.monomial_mul, one_mul]
    rw [hmul, map_mul, milnorComul_g1, milnorComul_g2]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      MvPolynomial.monomial_mul, map_add, coeffTensor_one_right he₃, coeffTensor_one_left he₂,
      coeffTensor_monomial_tmul, genMon_g1_add_self]
    have h11 : b + 1 + 1 = b + 2 := rfl
    rw [h11]; ring
  have hm2_prod4 : coeffTensor e₂ e₃ (milnorComul (monAug0 (genMon (g1 (b + 1)) + genMon (g1 b))).1) =
      (if genMon (g1 (b + 1)) = e₂ ∧ genMon (g1 b) = e₃ then 1 else 0) +
      (if genMon (g1 b) = e₂ ∧ genMon (g1 (b + 1)) = e₃ then 1 else 0) := by
    rw [monAug0, dif_neg (genMon_add_ne_zero _ _), monAug_coe]
    have hmul : MvPolynomial.monomial (genMon (g1 (b + 1)) + genMon (g1 b)) (1 : ZMod 2) =
        MvPolynomial.monomial (genMon (g1 (b + 1))) 1 * MvPolynomial.monomial (genMon (g1 b)) 1 := by
      rw [MvPolynomial.monomial_mul, one_mul]
    rw [hmul, map_mul, milnorComul_g1, milnorComul_g1]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      MvPolynomial.monomial_mul, map_add, coeffTensor_one_right he₃, coeffTensor_one_left he₂,
      coeffTensor_monomial_tmul]
    ring
  rw [hm1_g1, hm2_g1, hm1_g2, hm2_g2, hm1_g3, hm2_prod1, hm2_prod4]
  rw [coeff3_bar3]
  simp only [mul_zero, zero_mul, add_zero, zero_add, genAug,
    coeffAug_monAug _ _ (genMon_ne_zero _), coeffAug_monAug0 _ _ (genMon_add_ne_zero _ _),
    ite_and_mul]
  have h11 : b + 1 + 1 = b + 2 := rfl
  rw [h11]
  have h2 : (2 : ZMod 2) = 0 := rfl
  ring_nf
  simp only [h2, mul_zero, zero_mul, add_zero, zero_add]

/-- Strong descent from any May weight `W` down to `W ≤ 6`, keeping `cobarDiff 2 w` unchanged! -/
private lemma exists_mayWtLe6 {a b : ℕ} (hba : b < a) (w : CobarTerm 2)
    (hD : HomogDeg2 (2 ^ a + 2 ^ b) w)
    (htop : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
      4 ≤ mayWt e₁ + mayWt e₂ + mayWt e₃ → coeff3 e₁ e₂ e₃ (cobarDiff 2 w) = 0) :
    ∃ w6 : CobarTerm 2, HomogDeg2 (2 ^ a + 2 ^ b) w6 ∧ MayWtLe2 6 w6 ∧
      cobarDiff 2 w6 = cobarDiff 2 w := by
  classical
  -- First find some initial upper bound W₀ for w
  obtain ⟨s, hs_ne, hw⟩ := cobarTerm2_eq_sum w
  have hs : SupportOf w s := ⟨hs_ne, hw⟩
  let W₀ : ℕ := s.sup (fun p => mayWt p.1 + mayWt p.2)
  have hW₀ : MayWtLe2 W₀ w := by
    intro e₁ e₂ hne
    have hmem : (e₁, e₂) ∈ s := (mem_supportOf_iff hs e₁ e₂).mpr hne
    exact Finset.le_sup (f := fun p : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ) => mayWt p.1 + mayWt p.2) hmem
  -- Now descend by induction on W₀
  suffices hdesc : ∀ W : ℕ, ∀ u : CobarTerm 2,
      HomogDeg2 (2 ^ a + 2 ^ b) u → MayWtLe2 W u → cobarDiff 2 u = cobarDiff 2 w →
      ∃ w6 : CobarTerm 2, HomogDeg2 (2 ^ a + 2 ^ b) w6 ∧ MayWtLe2 6 w6 ∧
        cobarDiff 2 w6 = cobarDiff 2 w by
    exact hdesc W₀ w hD hW₀ rfl
  intro W
  induction W using Nat.strong_induction_on with
  | h W ih =>
    intro u hDu hWu hdiffu
    by_cases hle6 : W ≤ 6
    · exact ⟨u, hDu, fun e₁ e₂ hne => le_trans (hWu e₁ e₂ hne) hle6, hdiffu⟩
    · have hW7 : 7 ≤ W := by omega
      have htop_u : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
          mayWt e₁ + mayWt e₂ + mayWt e₃ = W → coeff3 e₁ e₂ e₃ (cobarDiff 2 u) = 0 := by
        intro e₁ e₂ e₃ he₁ he₂ he₃ hwt
        rw [hdiffu]; exact htop e₁ e₂ e₃ he₁ he₂ he₃ (by omega)
      by_cases hodd : W % 2 = 1
      · obtain ⟨u', hDu', hWu', hdiffu'⟩ := exists_lower_odd_weight hodd hDu hWu htop_u
        exact ih (W - 1) (by omega) u' hDu' hWu' (hdiffu'.trans hdiffu)
      · have heven : W % 2 = 0 := by omega
        have hW8 : 8 ≤ W := by omega
        have hpi3_u : ∀ x y z : Gen, mayWt (genMon x) + mayWt (genMon y) + mayWt (genMon z) = W - 1 →
            pi3 x y z (cobarDiff 2 u) = 0 := by
          intro x y z hwt
          unfold pi3
          apply Finset.sum_eq_zero
          intro t ht
          have hwt_t := mem_permSet_mayWt ht
          rw [hdiffu]
          exact htop (genMon t.1) (genMon t.2.1) (genMon t.2.2)
            (genMon_ne_zero t.1) (genMon_ne_zero t.2.1) (genMon_ne_zero t.2.2) (by rw [hwt_t, hwt]; omega)
        obtain ⟨u', hDu', hWu', hdiffu'⟩ :=
          exists_lower_even_weight_ge8 hba hW8 heven hDu hWu htop_u hpi3_u
        exact ih (W - 1) (by omega) u' hDu' hWu' (hdiffu'.trans hdiffu)

/-- Descent from `W = 6` to `W ≤ 4`, possibly adding `wRel1 (b - 1)` (if `a = b + 1, b ≥ 1`)
or `wRel2 b` (if `a = b + 3`). -/
private lemma exists_mayWtLe4_from_6 {a b : ℕ} (hba : b < a) (w6 : CobarTerm 2)
    (hD : HomogDeg2 (2 ^ a + 2 ^ b) w6) (hW6 : MayWtLe2 6 w6)
    (htop : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
      4 ≤ mayWt e₁ + mayWt e₂ + mayWt e₃ → coeff3 e₁ e₂ e₃ (cobarDiff 2 w6) = 0) :
    ∃ w4 : CobarTerm 2, HomogDeg2 (2 ^ a + 2 ^ b) w4 ∧ MayWtLe2 4 w4 ∧
      ((cobarDiff 2 w4 = cobarDiff 2 w6) ∨
       (1 ≤ b ∧ a = b + 1 ∧ cobarDiff 2 w4 = cobarDiff 2 w6 + cobarDiff 2 (wRel1 (b - 1))) ∨
       (a = b + 3 ∧ cobarDiff 2 w4 = cobarDiff 2 w6 + cobarDiff 2 (wRel2 b))) := by
  classical
  have htop6 : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
      mayWt e₁ + mayWt e₂ + mayWt e₃ = 6 → coeff3 e₁ e₂ e₃ (cobarDiff 2 w6) = 0 :=
    fun e₁ e₂ e₃ h1 h2 h3 hwt => htop e₁ e₂ e₃ h1 h2 h3 (by omega)
  obtain ⟨w', hD', hW', hdiff', hsing⟩ := exists_reduced_top_weight hD hW6 htop6
  -- First descend from W = 6 to W = 5 (possibly adding wRel1 or wRel2), then odd step 5 -> 4
  have hstep5 : ∃ w5 : CobarTerm 2, HomogDeg2 (2 ^ a + 2 ^ b) w5 ∧ MayWtLe2 5 w5 ∧
      ((cobarDiff 2 w5 = cobarDiff 2 w6) ∨
       (1 ≤ b ∧ a = b + 1 ∧ cobarDiff 2 w5 = cobarDiff 2 w6 + cobarDiff 2 (wRel1 (b - 1))) ∨
       (a = b + 3 ∧ cobarDiff 2 w5 = cobarDiff 2 w6 + cobarDiff 2 (wRel2 b))) := by
    have hpair_R : ∀ p q : Gen, mayWt (genMon p) + mayWt (genMon q) = 6 →
        (p.1 : ℕ) + (q.1 : ℕ) = 4 := by
      intro p q hwt; rw [mayWt_genMon, mayWt_genMon] at hwt; have := p.1.pos; have := q.1.pos; omega
    by_cases hcase1 : a = b + 3
    · -- Only P1 = (g1 (b+1), g3 b) and P2 = (g2 b, g2 (b+1)) can occur
      let T : Finset (Gen × Gen) := {(g1 (b + 1), g3 b), (g2 b, g2 (b + 1))}
      have hT_wt : ∀ pq ∈ T, mayWt (genMon pq.1) + mayWt (genMon pq.2) = 6 := by
        intro pq hpq
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hpq
        rcases hpq with rfl | rfl <;> (rw [mayWt_genMon, mayWt_genMon]; rfl)
      have hT_cover : ∀ e₁ e₂ : ℕ+ →₀ ℕ, mayWt e₁ + mayWt e₂ = 6 → coeff2 e₁ e₂ w' ≠ 0 →
          ∃ pq ∈ T, e₁ = genMon pq.1 ∧ e₂ = genMon pq.2 := by
        intro e₁ e₂ hwt hne
        obtain ⟨p, q, rfl, rfl, hle⟩ := hsing e₁ e₂ hwt hne
        have hR_eq : (p.1 : ℕ) + (q.1 : ℕ) = 4 := hpair_R p q hwt
        have hdeg := hD' (genMon p) (genMon q) hne
        rcases classify_deg_pair hle (by omega) hba hdeg with ⟨_, h1 | h2⟩ | ⟨_, ha', _⟩
        · refine ⟨(g1 (b + 1), g3 b), Finset.mem_insert_self _ _, ?_, ?_⟩
          · congr 1; exact Prod.ext (PNat.eq h1.1) h1.2.1
          · congr 1; exact Prod.ext (PNat.eq (by change (q.1 : ℕ) = 3; omega)) h1.2.2.2
        · refine ⟨(g2 b, g2 (b + 1)), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_, ?_⟩
          · congr 1; exact Prod.ext (PNat.eq h2.1) h2.2.1
          · congr 1; exact Prod.ext (PNat.eq (by change (q.1 : ℕ) = 2; omega)) h2.2.2.2
        · omega
      have hP12_ne : (g1 (b + 1), g3 b) ≠ (g2 b, g2 (b + 1)) := by
        intro h; have := congrArg (fun x : Gen × Gen => (x.1.1 : ℕ)) h; change (1 : ℕ) = 2 at this; omega
      -- Test pi3 (g1 (b+1)) (g1 (b+2)) (g2 b): gives c1 + c2 = 0, so c1 = c2!
      have hwt_test : mayWt (genMon (g1 (b + 1))) + mayWt (genMon (g1 (b + 2))) + mayWt (genMon (g2 b)) + 1 = 6 := by
        rw [mayWt_genMon, mayWt_genMon, mayWt_genMon]; rfl
      have hpi_test := pi3_cobarDiff2_reduced_topWt hW' T hT_wt hT_cover hwt_test
      have hpi_zero : pi3 (g1 (b + 1)) (g1 (b + 2)) (g2 b) (cobarDiff 2 w') = 0 := by
        unfold pi3
        apply Finset.sum_eq_zero
        intro t ht
        have hwt_t := mem_permSet_mayWt ht
        rw [hdiff']
        exact htop (genMon t.1) (genMon t.2.1) (genMon t.2.2)
          (genMon_ne_zero t.1) (genMon_ne_zero t.2.1) (genMon_ne_zero t.2.2) (by rw [hwt_t]; omega)
      rw [hpi_zero, Finset.sum_pair hP12_ne] at hpi_test
      have hP1_val : pi3 (g1 (b + 1)) (g1 (b + 2)) (g2 b) (cobarDiff 2 (bar2 (genAug (g1 (b + 1))) (genAug (g3 b)))) = 1 := by
        rw [pi3_cobarDiff2_genAug_eq]
        rw [Finset.sum_eq_single (g1 (b + 1), g1 (b + 2), g2 b)]
        · have hsp : Split1 (g3 b) (g1 (b + 2)) (g2 b) := ⟨rfl, rfl, by change b + 2 = 2 + b; omega⟩
          have hno1 : ¬ Split1 (g1 (b + 1)) (g1 (b + 1)) (g1 (b + 2)) := by
            intro ⟨h, _, _⟩; change (1 : ℕ) + 1 = 1 at h; omega
          rw [if_neg (fun h => hno1 h.1), if_pos ⟨rfl, hsp⟩, zero_add]
        · intro t ht hne
          have hno1 : ¬ Split1 (g1 (b + 1)) t.1 t.2.1 := by
            intro ⟨h, _, _⟩; have := t.1.1.pos; have := t.2.1.1.pos; change _ + _ = 1 at h; omega
          rw [if_neg (fun h => hno1 h.1), zero_add, if_neg]
          rintro ⟨ht1, hsp⟩
          apply hne
          simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
          rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · rfl
          · exfalso; have := hsp.2.1; change b + 2 = b at this; omega
          · exfalso; have := congrArg Prod.snd ht1; change b + 2 = b + 1 at this; omega
          · exfalso; have := congrArg Prod.snd ht1; change b + 2 = b + 1 at this; omega
          · exfalso; have := congrArg (fun u : Gen => (u.1 : ℕ)) ht1; change (2 : ℕ) = 1 at this; omega
          · exfalso; have := congrArg (fun u : Gen => (u.1 : ℕ)) ht1; change (2 : ℕ) = 1 at this; omega
        · intro hnot; exact (hnot (Finset.mem_insert_self _ _)).elim
      have hP2_val : pi3 (g1 (b + 1)) (g1 (b + 2)) (g2 b) (cobarDiff 2 (bar2 (genAug (g2 b)) (genAug (g2 (b + 1))))) = 1 := by
        rw [pi3_cobarDiff2_genAug_eq]
        rw [Finset.sum_eq_single (g2 b, g1 (b + 2), g1 (b + 1))]
        · have hsp : Split1 (g2 (b + 1)) (g1 (b + 2)) (g1 (b + 1)) := ⟨rfl, rfl, by change b + 2 = 1 + (b + 1); omega⟩
          have hno1 : g1 (b + 1) ≠ g2 (b + 1) := fun h => by
            have := congrArg (fun u : Gen => (u.1 : ℕ)) h; change (1 : ℕ) = 2 at this; omega
          rw [if_neg (fun h => hno1 h.2), if_pos ⟨rfl, hsp⟩, zero_add]
        · intro t ht hne
          have hno1 : t.2.2 ≠ g2 (b + 1) := by
            simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
            rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
              ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            · intro h
              first | (have := congrArg (fun u : Gen => (u.1 : ℕ)) h; change (1 : ℕ) = 2 at this; omega)
                    | (have := congrArg Prod.snd h; change b = b + 1 at this; omega)
          rw [if_neg (fun h => hno1 h.2), zero_add, if_neg]
          rintro ⟨ht1, hsp⟩
          apply hne
          simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
          rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exfalso; have := congrArg (fun u : Gen => (u.1 : ℕ)) ht1; change (1 : ℕ) = 2 at this; omega
          · exfalso; have := congrArg (fun u : Gen => (u.1 : ℕ)) ht1; change (1 : ℕ) = 2 at this; omega
          · exfalso; have := congrArg (fun u : Gen => (u.1 : ℕ)) ht1; change (1 : ℕ) = 2 at this; omega
          · exfalso; have := congrArg (fun u : Gen => (u.1 : ℕ)) ht1; change (1 : ℕ) = 2 at this; omega
          · exfalso; have := hsp.2.1; change b + 2 = b + 1 at this; omega
          · rfl
        · intro hnot
          exfalso; apply hnot
          simp [permSet]
      rw [hP1_val, hP2_val, mul_one, mul_one] at hpi_test
      have hc12 : coeff2 (genMon (g1 (b + 1))) (genMon (g3 b)) w' =
          coeff2 (genMon (g2 b)) (genMon (g2 (b + 1))) w' :=
        zmod2_eq_of_add_eq_zero hpi_test.symm
      rcases zmod2_eq_zero_or_one (coeff2 (genMon (g1 (b + 1))) (genMon (g3 b)) w') with hc0 | hc1
      · refine ⟨w', hD', ?_, Or.inl hdiff'⟩
        intro e₁ e₂ hne
        have hle := hW' e₁ e₂ hne
        by_cases heq : mayWt e₁ + mayWt e₂ = 6
        · exfalso
          obtain ⟨pq, hpq, rfl, rfl⟩ := hT_cover e₁ e₂ heq hne
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hpq
          rcases hpq with rfl | rfl
          · exact hne hc0
          · exact hne (hc12.symm.trans hc0)
        · omega
      · -- Add wRel2 b to cancel both P1 and P2!
        refine ⟨w' + wRel2 b, ?_, ?_, Or.inr (Or.inr ⟨hcase1, by rw [map_add, hdiff']⟩)⟩
        · intro e₁ e₂ hne
          rw [map_add] at hne
          by_cases hw0 : coeff2 e₁ e₂ w' ≠ 0
          · exact hD' e₁ e₂ hw0
          · push_neg at hw0; rw [hw0, zero_add] at hne
            have := wRel2_homogDeg b e₁ e₂ hne
            rw [hcase1]; exact this
        · intro e₁ e₂ hne
          have hne1 : e₁ ≠ 0 := by
            intro h0; subst h0
            obtain ⟨s', hs'_ne, hw''⟩ := cobarTerm2_eq_sum (w' + wRel2 b)
            rw [hw'', coeff2_sum_monAug0 s' hs'_ne, if_neg (fun h => (hs'_ne _ h).1 rfl)] at hne
            exact hne rfl
          have hne2 : e₂ ≠ 0 := by
            intro h0; subst h0
            obtain ⟨s', hs'_ne, hw''⟩ := cobarTerm2_eq_sum (w' + wRel2 b)
            rw [hw'', coeff2_sum_monAug0 s' hs'_ne, if_neg (fun h => (hs'_ne _ h).2 rfl)] at hne
            exact hne rfl
          have hle6 : mayWt e₁ + mayWt e₂ ≤ 6 := by
            rw [map_add] at hne
            by_cases hw0 : coeff2 e₁ e₂ w' ≠ 0
            · exact hW' e₁ e₂ hw0
            · push_neg at hw0; rw [hw0, zero_add] at hne
              exact wRel2_mayWtLe b e₁ e₂ hne
          by_cases heq : mayWt e₁ + mayWt e₂ = 6
          · exfalso
            rw [map_add, wRel2_coeff2_top b hne1 hne2 heq] at hne
            by_cases h1 : e₁ = genMon (g1 (b + 1)) ∧ e₂ = genMon (g3 b)
            · rcases h1 with ⟨rfl, rfl⟩
              have hne' : ¬ (genMon (g1 (b + 1)) = genMon (g2 b) ∧ genMon (g3 b) = genMon (g2 (b + 1))) := by
                rintro ⟨h, _⟩; have := congrArg (fun u : Gen => (u.1 : ℕ)) (genMon_inj h)
                change (1 : ℕ) = 2 at this; omega
              rw [hc1, if_pos ⟨rfl, rfl⟩, if_neg hne', add_zero, add_self_zmod2] at hne
              exact hne rfl
            · by_cases h2 : e₁ = genMon (g2 b) ∧ e₂ = genMon (g2 (b + 1))
              · rcases h2 with ⟨rfl, rfl⟩
                rw [← hc12, hc1, if_neg h1, if_pos ⟨rfl, rfl⟩, zero_add, add_self_zmod2] at hne
                exact hne rfl
              · rw [if_neg h1, if_neg h2, add_zero, add_zero] at hne
                obtain ⟨pq, hpq, rfl, rfl⟩ := hT_cover e₁ e₂ heq hne
                simp only [T, Finset.mem_insert, Finset.mem_singleton] at hpq
                rcases hpq with rfl | rfl
                · exact h1 ⟨rfl, rfl⟩
                · exact h2 ⟨rfl, rfl⟩
          · omega
    · by_cases hcase2 : 1 ≤ b ∧ a = b + 1
      · -- Only P3 = (g2 (b-1), g2 (b-1)) can occur
        have hT_cover : ∀ e₁ e₂ : ℕ+ →₀ ℕ, mayWt e₁ + mayWt e₂ = 6 → coeff2 e₁ e₂ w' ≠ 0 →
            e₁ = genMon (g2 (b - 1)) ∧ e₂ = genMon (g2 (b - 1)) := by
          intro e₁ e₂ hwt hne
          obtain ⟨p, q, rfl, rfl, hle⟩ := hsing e₁ e₂ hwt hne
          have hR_eq : (p.1 : ℕ) + (q.1 : ℕ) = 4 := hpair_R p q hwt
          have hdeg := hD' (genMon p) (genMon q) hne
          rcases classify_deg_pair hle (by omega) hba hdeg with ⟨ha', _⟩ | ⟨_, _, hp1, hp2, hq1, hq2⟩
          · exact (hcase1 (by omega)).elim
          · exact ⟨by congr 1; exact Prod.ext (PNat.eq hp1) hp2,
                   by congr 1; exact Prod.ext (PNat.eq (by change (q.1 : ℕ) = 2; omega)) hq2⟩
        rcases zmod2_eq_zero_or_one (coeff2 (genMon (g2 (b - 1))) (genMon (g2 (b - 1))) w') with hc0 | hc1
        · refine ⟨w', hD', ?_, Or.inl hdiff'⟩
          intro e₁ e₂ hne
          have hle := hW' e₁ e₂ hne
          by_cases heq : mayWt e₁ + mayWt e₂ = 6
          · obtain ⟨rfl, rfl⟩ := hT_cover e₁ e₂ heq hne
            exact (hne hc0).elim
          · omega
        · -- Add wRel1 (b - 1) to cancel P3!
          refine ⟨w' + wRel1 (b - 1), ?_, ?_, Or.inr (Or.inl ⟨hcase2.1, hcase2.2, by rw [map_add, hdiff']⟩)⟩
          · intro e₁ e₂ hne
            rw [map_add] at hne
            by_cases hw0 : coeff2 e₁ e₂ w' ≠ 0
            · exact hD' e₁ e₂ hw0
            · push_neg at hw0; rw [hw0, zero_add] at hne
              have := wRel1_homogDeg (b - 1) e₁ e₂ hne
              have h1 : b - 1 + 2 = a := by omega
              have h2 : b - 1 + 1 = b := by omega
              rwa [h1, h2] at this
          · intro e₁ e₂ hne
            have hle6 : mayWt e₁ + mayWt e₂ ≤ 6 := by
              rw [map_add] at hne
              by_cases hw0 : coeff2 e₁ e₂ w' ≠ 0
              · exact hW' e₁ e₂ hw0
              · push_neg at hw0; rw [hw0, zero_add] at hne
                exact wRel1_mayWtLe (b - 1) e₁ e₂ hne
            by_cases heq : mayWt e₁ + mayWt e₂ = 6
            · exfalso
              rw [map_add, wRel1_coeff2_top (b - 1) heq] at hne
              by_cases h1 : e₁ = genMon (g2 (b - 1)) ∧ e₂ = genMon (g2 (b - 1))
              · rcases h1 with ⟨rfl, rfl⟩
                rw [hc1, if_pos ⟨rfl, rfl⟩, add_self_zmod2] at hne
                exact hne rfl
              · rw [if_neg h1, add_zero] at hne
                exact h1 (hT_cover e₁ e₂ heq hne)
            · omega
      · -- Neither case holds: weight-6 layer of w' is already 0!
        refine ⟨w', hD', ?_, Or.inl hdiff'⟩
        intro e₁ e₂ hne
        have hle := hW' e₁ e₂ hne
        by_cases heq : mayWt e₁ + mayWt e₂ = 6
        · exfalso
          obtain ⟨p, q, rfl, rfl, hle'⟩ := hsing e₁ e₂ heq hne
          have hR_eq : (p.1 : ℕ) + (q.1 : ℕ) = 4 := hpair_R p q heq
          have hdeg := hD' (genMon p) (genMon q) hne
          rcases classify_deg_pair hle' (by omega) hba hdeg with ⟨ha', _⟩ | ⟨hb1, ha', _⟩
          · exact hcase1 (by omega)
          · exact hcase2 ⟨hb1, by omega⟩
        · omega
  -- Now descend from W = 5 (odd) to W = 4!
  obtain ⟨w5, hD5, hW5, hdiff5⟩ := hstep5
  have htop5 : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
      mayWt e₁ + mayWt e₂ + mayWt e₃ = 5 → coeff3 e₁ e₂ e₃ (cobarDiff 2 w5) = 0 := by
    intro e₁ e₂ e₃ he₁ he₂ he₃ hwt
    rcases hdiff5 with hd | ⟨_, _, hd⟩ | ⟨_, hd⟩
    · rw [hd]; exact htop e₁ e₂ e₃ he₁ he₂ he₃ (by omega)
    · rw [hd, map_add, htop e₁ e₂ e₃ he₁ he₂ he₃ (by omega), zero_add,
          coeff3_cobarDiff2_wRel1 (b - 1) he₁ he₂ he₃, map_add,
          coeff3_bar3_g1_eq_zero_of_mayWt_ne3 _ _ _ (by omega),
          coeff3_bar3_g1_eq_zero_of_mayWt_ne3 _ _ _ (by omega), add_zero]
    · rw [hd, map_add, htop e₁ e₂ e₃ he₁ he₂ he₃ (by omega), zero_add,
          coeff3_cobarDiff2_wRel2 b he₁ he₂ he₃,
          coeff3_bar3_g1_eq_zero_of_mayWt_ne3 _ _ _ (by omega)]
  obtain ⟨w4, hD4, hW4, hdiff4⟩ := exists_lower_odd_weight (by decide : 5 % 2 = 1) hD5 hW5 htop5
  refine ⟨w4, hD4, hW4, ?_⟩
  rcases hdiff5 with hd | ⟨hb1, hab, hd⟩ | ⟨hab, hd⟩
  · exact Or.inl (hdiff4.trans hd)
  · exact Or.inr (Or.inl ⟨hb1, hab, hdiff4.trans hd⟩)
  · exact Or.inr (Or.inr ⟨hab, hdiff4.trans hd⟩)

/-- Contradiction at `W ≤ 4`: if `w` has `MayWtLe2 4 w` and `cobarDiff 2 w` vanishes at weight 4,
then `pi3 (g1 u) (g1 v) (g1 v) (cobarDiff 2 w) = 0` for any non-adjacent `(u, v)`. -/
private lemma pi3_cobarDiff2_mayWtLe4_eq_zero {D u v : ℕ} {w : CobarTerm 2}
    (hD : HomogDeg2 D w) (hW4 : MayWtLe2 4 w)
    (htop4 : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
      mayWt e₁ + mayWt e₂ + mayWt e₃ = 4 → coeff3 e₁ e₂ e₃ (cobarDiff 2 w) = 0)
    (hnonadj1 : u ≠ v + 1) (hnonadj2 : v ≠ u + 1) :
    pi3 (g1 u) (g1 v) (g1 v) (cobarDiff 2 w) = 0 := by
  classical
  obtain ⟨w', _, hW', hdiff', hsing⟩ := exists_reduced_top_weight hD hW4 htop4
  rw [← hdiff']
  -- Build finite set T of weight-4 singleton pairs in the support of w'
  obtain ⟨s, hs_ne, hw'⟩ := cobarTerm2_eq_sum w'
  have hs : SupportOf w' s := ⟨hs_ne, hw'⟩
  -- For any (e₁, e₂) ∈ s with mayWt = 4, it's (genMon p, genMon q) with p.1 = 1, q.1 = 2
  let extractGen (e : ℕ+ →₀ ℕ) : Gen :=
    if h : (monBitSet e).Nonempty then genMin (monBitSet e) h else g1 0
  let s4 := s.filter (fun p => mayWt p.1 + mayWt p.2 = 4)
  let T : Finset (Gen × Gen) := s4.image (fun p => (extractGen p.1, extractGen p.2))
  have hextract : ∀ p : Gen, extractGen (genMon p) = p := by
    intro p
    dsimp only [extractGen]
    have hne : (monBitSet (genMon p)).Nonempty := by
      rw [monBitSet_genMon]; exact Finset.singleton_nonempty p
    rw [dif_pos hne]
    have hm : genMin (monBitSet (genMon p)) hne ∈ ({p} : Finset Gen) := by
      rw [← monBitSet_genMon p]; exact genMin_mem _ hne
    exact Finset.mem_singleton.mp hm
  have hT_prop : ∀ pq ∈ T, (pq.1.1 : ℕ) = 1 ∧ (pq.2.1 : ℕ) = 2 := by
    intro pq hpq
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hpq
    have hab_s : ab ∈ s := (Finset.mem_filter.mp hab).1
    have hab_wt : mayWt ab.1 + mayWt ab.2 = 4 := (Finset.mem_filter.mp hab).2
    have hne : coeff2 ab.1 ab.2 w' ≠ 0 := (mem_supportOf_iff hs ab.1 ab.2).mp hab_s
    obtain ⟨p, q, hp, hq, hle⟩ := hsing ab.1 ab.2 hab_wt hne
    rw [hp, hq, hextract p, hextract q]
    dsimp only
    rw [hp, hq, mayWt_genMon, mayWt_genMon] at hab_wt
    have hp_pos : 0 < (p.1 : ℕ) := p.1.pos
    have hq_pos : 0 < (q.1 : ℕ) := q.1.pos
    dsimp only [genLe] at hle
    rcases hle with h | ⟨h, _⟩
    · exact ⟨by omega, by omega⟩
    · exfalso; omega
  have hT_wt : ∀ pq ∈ T, mayWt (genMon pq.1) + mayWt (genMon pq.2) = 4 := by
    intro pq hpq
    obtain ⟨h1, h2⟩ := hT_prop pq hpq
    rw [mayWt_genMon, mayWt_genMon, h1, h2]
  have hT_cover : ∀ e₁ e₂ : ℕ+ →₀ ℕ, mayWt e₁ + mayWt e₂ = 4 → coeff2 e₁ e₂ w' ≠ 0 →
      ∃ pq ∈ T, e₁ = genMon pq.1 ∧ e₂ = genMon pq.2 := by
    intro e₁ e₂ hwt hne
    have hmem : (e₁, e₂) ∈ s4 := Finset.mem_filter.mpr ⟨(mem_supportOf_iff hs e₁ e₂).mpr hne, hwt⟩
    obtain ⟨p, q, rfl, rfl, _⟩ := hsing e₁ e₂ hwt hne
    refine ⟨(p, q), Finset.mem_image.mpr ⟨(genMon p, genMon q), hmem, by rw [hextract, hextract]⟩, rfl, rfl⟩
  have hW3 : mayWt (genMon (g1 u)) + mayWt (genMon (g1 v)) + mayWt (genMon (g1 v)) + 1 = 4 := by
    rw [mayWt_genMon, mayWt_genMon]; rfl
  rw [pi3_cobarDiff2_reduced_topWt hW' T hT_wt hT_cover hW3]
  apply Finset.sum_eq_zero
  intro pq hpq
  obtain ⟨hp1, hq1⟩ := hT_prop pq hpq
  suffices h0 : pi3 (g1 u) (g1 v) (g1 v) (cobarDiff 2 (bar2 (genAug pq.1) (genAug pq.2))) = 0 by
    rw [h0, mul_zero]
  rw [pi3_cobarDiff2_genAug_eq]
  apply Finset.sum_eq_zero
  intro t ht
  have hno1 : ¬ Split1 pq.1 t.1 t.2.1 := by
    intro ⟨h, _, _⟩; have := t.1.1.pos; have := t.2.1.1.pos; omega
  have hno2 : ¬ Split1 pq.2 t.2.1 t.2.2 := by
    intro ⟨hsum, hy2, hx2⟩
    have ht21 : t.2.1 = g1 u ∨ t.2.1 = g1 v := by
      simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
      rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    have ht22 : t.2.2 = g1 u ∨ t.2.2 = g1 v := by
      simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
      rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    have ht22_r : (t.2.2.1 : ℕ) = 1 := by rcases ht22 with h | h <;> rw [h] <;> rfl
    have hdiff : t.2.1.2 = t.2.2.2 + 1 := by omega
    rcases ht21 with h1 | h1 <;> rcases ht22 with h2 | h2
    · rw [h1, h2] at hdiff; change u = u + 1 at hdiff; omega
    · rw [h1, h2] at hdiff; exact hnonadj1 hdiff
    · rw [h1, h2] at hdiff; exact hnonadj2 hdiff
    · rw [h1, h2] at hdiff; change v = v + 1 at hdiff; omega
  rw [if_neg (fun h => hno1 h.1), if_neg (fun h => hno2 h.2), add_zero]

private lemma pi3_bar3_g1 (u v x y z : ℕ) :
    pi3 (g1 u) (g1 v) (g1 v) (bar3 (genAug (g1 x)) (genAug (g1 y)) (genAug (g1 z))) =
      if (g1 x, g1 y, g1 z) ∈ permSet (g1 u) (g1 v) (g1 v) then 1 else 0 := by
  classical
  unfold pi3
  have hterm : ∀ t ∈ permSet (g1 u) (g1 v) (g1 v),
      coeff3 (genMon t.1) (genMon t.2.1) (genMon t.2.2)
        (bar3 (genAug (g1 x)) (genAug (g1 y)) (genAug (g1 z))) =
      if t = (g1 x, g1 y, g1 z) then 1 else 0 := by
    intro t _
    rw [coeff3_bar3, genAug, genAug, genAug,
        coeffAug_monAug _ _ (genMon_ne_zero _),
        coeffAug_monAug _ _ (genMon_ne_zero _),
        coeffAug_monAug _ _ (genMon_ne_zero _)]
    by_cases h1 : t.1 = g1 x <;> by_cases h2 : t.2.1 = g1 y <;> by_cases h3 : t.2.2 = g1 z
    · have ht : t = (g1 x, g1 y, g1 z) := Prod.ext h1 (Prod.ext h2 h3)
      simp [h1, h2, h3, ht]
    · have hne : genMon (g1 z) ≠ genMon t.2.2 := fun h => h3 (genMon_inj h).symm
      have ht : t ≠ (g1 x, g1 y, g1 z) := fun h => h3 (congrArg (fun p => p.2.2) h)
      simp [hne, ht]
    · have hne : genMon (g1 y) ≠ genMon t.2.1 := fun h => h2 (genMon_inj h).symm
      have ht : t ≠ (g1 x, g1 y, g1 z) := fun h => h2 (congrArg (fun p => p.2.1) h)
      simp [hne, ht]
    · have hne : genMon (g1 y) ≠ genMon t.2.1 := fun h => h2 (genMon_inj h).symm
      have ht : t ≠ (g1 x, g1 y, g1 z) := fun h => h2 (congrArg (fun p => p.2.1) h)
      simp [hne, ht]
    · have hne : genMon (g1 x) ≠ genMon t.1 := fun h => h1 (genMon_inj h).symm
      have ht : t ≠ (g1 x, g1 y, g1 z) := fun h => h1 (congrArg Prod.fst h)
      simp [hne, ht]
    · have hne : genMon (g1 x) ≠ genMon t.1 := fun h => h1 (genMon_inj h).symm
      have ht : t ≠ (g1 x, g1 y, g1 z) := fun h => h1 (congrArg Prod.fst h)
      simp [hne, ht]
    · have hne : genMon (g1 x) ≠ genMon t.1 := fun h => h1 (genMon_inj h).symm
      have ht : t ≠ (g1 x, g1 y, g1 z) := fun h => h1 (congrArg Prod.fst h)
      simp [hne, ht]
    · have hne : genMon (g1 x) ≠ genMon t.1 := fun h => h1 (genMon_inj h).symm
      have ht : t ≠ (g1 x, g1 y, g1 z) := fun h => h1 (congrArg Prod.fst h)
      simp [hne, ht]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

/-- Unpack `tripleClass t = 0` into an explicit coboundary `cobarDiff 2 w = bar3 ...`. -/
private lemma xiOnePowTwo_eq_genAug (k : ℕ) : xiOnePowTwo k = genAug (g1 k) := by
  apply Subtype.ext
  change xi 1 ^ (2 ^ k) = MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ k)) (1 : ZMod 2)
  rw [xi_pow_eq_monomial 1 (2 ^ k), dif_neg (by omega)]
  rfl

private lemma tripleClass_eq_zero_implies_exists_w (t : TripleIdx) (h0 : tripleClass t = 0) :
    ∃ w : CobarTerm 2,
      cobarDiff 2 w = bar3 (genAug (g1 t.1.2.2)) (genAug (g1 t.1.2.1)) (genAug (g1 t.1.1)) := by
  let k := t.1.2.2
  let j := t.1.2.1
  let i := t.1.1
  have hmul1 : cobarMul 1 1 (bar1 (xiOnePowTwo j)) (bar1 (xiOnePowTwo i)) =
      bar2 (xiOnePowTwo j) (xiOnePowTwo i) := by
    change (cobarMul 1 0 (bar1 (xiOnePowTwo j)) (1 : ZMod 2)) ⊗ₜ[ZMod 2] (xiOnePowTwo i) = _
    change ((1 : ZMod 2) • bar1 (xiOnePowTwo j)) ⊗ₜ[ZMod 2] (xiOnePowTwo i) = _
    rw [one_smul]; rfl
  have hmul2 : cobarMul 1 2 (bar1 (xiOnePowTwo k)) (bar2 (xiOnePowTwo j) (xiOnePowTwo i)) =
      bar3 (xiOnePowTwo k) (xiOnePowTwo j) (xiOnePowTwo i) := by
    change (cobarMul 1 1 (bar1 (xiOnePowTwo k)) (bar1 (xiOnePowTwo j))) ⊗ₜ[ZMod 2] (xiOnePowTwo i) = _
    have h1 : cobarMul 1 1 (bar1 (xiOnePowTwo k)) (bar1 (xiOnePowTwo j)) =
        bar2 (xiOnePowTwo k) (xiOnePowTwo j) := by
      change ((1 : ZMod 2) • bar1 (xiOnePowTwo k)) ⊗ₜ[ZMod 2] (xiOnePowTwo j) = _
      rw [one_smul]; rfl
    rw [h1]; rfl
  -- Unfold tripleClass = cobarCup 1 2 (hClass k) (cobarCup 1 1 (hClass j) (hClass i))
  change Submodule.Quotient.mk _ = (0 : CobarCohomology 3) at h0
  rw [Submodule.Quotient.mk_eq_zero] at h0
  rcases h0 with ⟨w, hw⟩
  refine ⟨w, ?_⟩
  have hval := congrArg Subtype.val hw
  change cobarDiff 2 w = cobarMul 1 2 (bar1 (xiOnePowTwo k))
    (cobarMul 1 1 (bar1 (xiOnePowTwo j)) (bar1 (xiOnePowTwo i))) at hval
  rw [hmul1, hmul2, xiOnePowTwo_eq_genAug, xiOnePowTwo_eq_genAug, xiOnePowTwo_eq_genAug] at hval
  exact hval

/-- Main theorem (Adams 1960, Theorem 2.5.1(3), p. 45, Case A: `j = i`):
for every allowed triple `(i, j, k)` with `j = i`, the class `h_k h_j h_i ∈ H^3(A)` is nonzero. -/
theorem theorem_caseA : ∀ t : TripleIdx, t.1.2.1 = t.1.1 → tripleClass t ≠ 0 := by
  rintro ⟨⟨i, j, k⟩, hall⟩ hji h0
  dsimp only at hji
  subst j
  obtain ⟨w, hw⟩ := tripleClass_eq_zero_implies_exists_w ⟨(i, i, k), hall⟩ h0
  dsimp only at hw
  -- From AllowedTriple (i, i, k): either k = i or i + 3 ≤ k
  have hk_cases : k = i ∨ i + 3 ≤ k := by
    have h2 : i ≤ k := hall.2.1
    have h3 : k ≠ i + 1 := hall.2.2.2.1
    have h4 : ¬ (i = i ∧ k = i + 2) := hall.2.2.2.2.1
    omega
  -- Choose (a, b) with b < a and internal degree D = 2^a + 2^b = 2^k + 2^i + 2^i
  have hex_ab : ∃ a b : ℕ, b < a ∧
      2 ^ k + 2 ^ i + 2 ^ i = 2 ^ a + 2 ^ b ∧
      ((k = i ∧ a = i + 1 ∧ b = i) ∨ (i + 3 ≤ k ∧ a = k ∧ b = i + 1)) := by
    rcases hk_cases with hki | hk3
    · subst k; refine ⟨i + 1, i, by omega, by ring, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · refine ⟨k, i + 1, by omega, by ring, Or.inr ⟨hk3, rfl, rfl⟩⟩
  obtain ⟨a, b, hba, hD_eq, hab_cases⟩ := hex_ab
  let D : ℕ := 2 ^ a + 2 ^ b
  -- Restrict w to homogeneous degree D
  obtain ⟨wD, hDwD, hdiff_eq, hdiff_ne⟩ := exists_homogDeg2_same_diff D w
  have hcoeff_wD : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
      coeff3 e₁ e₂ e₃ (cobarDiff 2 wD) =
        coeff3 e₁ e₂ e₃ (bar3 (genAug (g1 k)) (genAug (g1 i)) (genAug (g1 i))) := by
    intro e₁ e₂ e₃ he₁ he₂ he₃
    by_cases hdeg : monDeg e₁ + monDeg e₂ + monDeg e₃ = D
    · rw [hdiff_eq e₁ e₂ e₃ he₁ he₂ he₃ hdeg, hw]
    · rw [hdiff_ne e₁ e₂ e₃ he₁ he₂ he₃ hdeg, coeff3_bar3]
      dsimp only [genAug]
      rw [coeffAug_monAug _ _ (genMon_ne_zero _),
          coeffAug_monAug _ _ (genMon_ne_zero _),
          coeffAug_monAug _ _ (genMon_ne_zero _)]
      by_cases h1 : genMon (g1 k) = e₁
      · by_cases h2 : genMon (g1 i) = e₂
        · by_cases h3 : genMon (g1 i) = e₃
          · exfalso; apply hdeg
            rw [← h1, ← h2, ← h3]; simp only [monDeg_genMon]
            change 2 ^ k * (2 ^ 1 - 1) + 2 ^ i * (2 ^ 1 - 1) + 2 ^ i * (2 ^ 1 - 1) = 2 ^ a + 2 ^ b
            omega
          · rw [if_neg h3, mul_zero]
        · rw [if_neg h2, mul_zero, zero_mul]
      · rw [if_neg h1, zero_mul, zero_mul]
  have htop_wD : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
      4 ≤ mayWt e₁ + mayWt e₂ + mayWt e₃ → coeff3 e₁ e₂ e₃ (cobarDiff 2 wD) = 0 := by
    intro e₁ e₂ e₃ he₁ he₂ he₃ hwt
    rw [hcoeff_wD e₁ e₂ e₃ he₁ he₂ he₃]
    exact coeff3_bar3_g1_eq_zero_of_mayWt_ne3 k i i (by omega)
  -- Descend from arbitrary May weight to W ≤ 6, then to W ≤ 4
  obtain ⟨w6, hDw6, hW6, hdiff6⟩ := exists_mayWtLe6 hba wD hDwD htop_wD
  have htop_w6 : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
      4 ≤ mayWt e₁ + mayWt e₂ + mayWt e₃ → coeff3 e₁ e₂ e₃ (cobarDiff 2 w6) = 0 :=
    fun e₁ e₂ e₃ h1 h2 h3 hwt => hdiff6.symm ▸ htop_wD e₁ e₂ e₃ h1 h2 h3 hwt
  obtain ⟨w4, hDw4, hW4, hdiff4⟩ := exists_mayWtLe4_from_6 hba w6 hDw6 hW6 htop_w6
  -- Helper: pi3 on cobarDiff 2 w6 equals pi3 on bar3 (g1 k) (g1 i) (g1 i)
  have hpi3_w6 : ∀ u v : ℕ,
      pi3 (g1 u) (g1 v) (g1 v) (cobarDiff 2 w6) =
        pi3 (g1 u) (g1 v) (g1 v) (bar3 (genAug (g1 k)) (genAug (g1 i)) (genAug (g1 i))) := by
    intro u v
    unfold pi3
    apply Finset.sum_congr rfl
    intro p _
    rw [hdiff6, hcoeff_wD _ _ _ (genMon_ne_zero _) (genMon_ne_zero _) (genMon_ne_zero _)]
  -- Helper: cobarDiff 2 w4 vanishes at weight 4
  have htop4_w4 : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
      mayWt e₁ + mayWt e₂ + mayWt e₃ = 4 → coeff3 e₁ e₂ e₃ (cobarDiff 2 w4) = 0 := by
    intro e₁ e₂ e₃ he₁ he₂ he₃ hwt
    rcases hdiff4 with hd | ⟨_, _, hd⟩ | ⟨_, hd⟩
    · rw [hd]; exact htop_w6 e₁ e₂ e₃ he₁ he₂ he₃ (by omega)
    · rw [hd, map_add, htop_w6 e₁ e₂ e₃ he₁ he₂ he₃ (by omega), zero_add,
          coeff3_cobarDiff2_wRel1 (b - 1) he₁ he₂ he₃, map_add,
          coeff3_bar3_g1_eq_zero_of_mayWt_ne3 _ _ _ (by omega),
          coeff3_bar3_g1_eq_zero_of_mayWt_ne3 _ _ _ (by omega), add_zero]
    · rw [hd, map_add, htop_w6 e₁ e₂ e₃ he₁ he₂ he₃ (by omega), zero_add,
          coeff3_cobarDiff2_wRel2 b he₁ he₂ he₃,
          coeff3_bar3_g1_eq_zero_of_mayWt_ne3 _ _ _ (by omega)]
  -- Now derive contradiction in each of the 3 branches of hdiff4!
  rcases hdiff4 with hd | ⟨hb1, hab, hd⟩ | ⟨hab, hd⟩
  · -- Branch 1: cobarDiff 2 w4 = cobarDiff 2 w6. Test (k, i, i)!
    have hnon1 : k ≠ i + 1 := by rcases hk_cases with h | h <;> omega
    have hnon2 : i ≠ k + 1 := by rcases hk_cases with h | h <;> omega
    have hzero := pi3_cobarDiff2_mayWtLe4_eq_zero hDw4 hW4 htop4_w4 hnon1 hnon2
    rw [hd, hpi3_w6, pi3_bar3_g1, if_pos (by simp [permSet])] at hzero
    exact one_ne_zero hzero
  · -- Branch 2: 1 ≤ b, a = b + 1, added wRel1 (b - 1).
    -- Must be k = i, b = i ≥ 1. Test (i + 1, i - 1, i - 1)!
    have hki : k = i ∧ b = i := by
      rcases hab_cases with ⟨hk', _, hb'⟩ | ⟨hk3, ha', hb'⟩
      · exact ⟨hk', hb'⟩
      · omega
    rcases hki with ⟨hk_eq, hb_eq⟩
    subst k; subst b
    have hzero := pi3_cobarDiff2_mayWtLe4_eq_zero hDw4 hW4 htop4_w4 (by omega : i + 1 ≠ (i - 1) + 1) (by omega : i - 1 ≠ (i + 1) + 1)
    rw [hd, pi3_add, hpi3_w6, pi3_bar3_g1] at hzero
    -- Evaluate pi3 (i+1, i-1, i-1) on cobarDiff 2 (wRel1 (i - 1))
    have hpi_rel1 : pi3 (g1 (i + 1)) (g1 (i - 1)) (g1 (i - 1)) (cobarDiff 2 (wRel1 (i - 1))) = 1 := by
      have heq : pi3 (g1 (i + 1)) (g1 (i - 1)) (g1 (i - 1)) (cobarDiff 2 (wRel1 (i - 1))) =
          pi3 (g1 (i + 1)) (g1 (i - 1)) (g1 (i - 1))
            (bar3 (genAug (g1 (i - 1 + 2))) (genAug (g1 (i - 1))) (genAug (g1 (i - 1))) +
             bar3 (genAug (g1 (i - 1 + 1))) (genAug (g1 (i - 1 + 1))) (genAug (g1 (i - 1 + 1)))) := by
        unfold pi3
        apply Finset.sum_congr rfl
        intro p _
        exact coeff3_cobarDiff2_wRel1 (i - 1) (genMon_ne_zero _) (genMon_ne_zero _) (genMon_ne_zero _)
      rw [heq, pi3_add, pi3_bar3_g1, pi3_bar3_g1]
      have h1 : i - 1 + 2 = i + 1 := by omega
      have h2 : i - 1 + 1 = i := by omega
      rw [h1, h2, if_pos (by simp [permSet])]
      have hnot : (g1 i, g1 i, g1 i) ∉ permSet (g1 (i + 1)) (g1 (i - 1)) (g1 (i - 1)) := by
        simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · intro h
          first | (have := congrArg Prod.snd h.1; change i = i + 1 at this; omega)
                | (have := congrArg Prod.snd h.1; change i = i - 1 at this; omega)
      rw [if_neg hnot, add_zero]
    have hnot_orig : (g1 i, g1 i, g1 i) ∉ permSet (g1 (i + 1)) (g1 (i - 1)) (g1 (i - 1)) := by
      simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · intro h
        first | (have := congrArg Prod.snd h.1; change i = i + 1 at this; omega)
              | (have := congrArg Prod.snd h.1; change i = i - 1 at this; omega)
    rw [if_neg hnot_orig, hpi_rel1, zero_add] at hzero
    exact one_ne_zero hzero
  · -- Branch 3: a = b + 3, added wRel2 b.
    -- Must be k = i + 4, b = i + 1. Test (k, i, i) = (i + 4, i, i)!
    have hki : k = i + 4 ∧ b = i + 1 := by
      rcases hab_cases with ⟨_, ha', hb'⟩ | ⟨_, ha', hb'⟩
      · omega
      · exact ⟨by omega, hb'⟩
    rcases hki with ⟨rfl, rfl⟩
    have hzero := pi3_cobarDiff2_mayWtLe4_eq_zero hDw4 hW4 htop4_w4 (by omega : i + 4 ≠ i + 1) (by omega : i ≠ (i + 4) + 1)
    rw [hd, pi3_add, hpi3_w6, pi3_bar3_g1, if_pos (by simp [permSet])] at hzero
    have hpi_rel2 : pi3 (g1 (i + 4)) (g1 i) (g1 i) (cobarDiff 2 (wRel2 (i + 1))) = 0 := by
      have heq : pi3 (g1 (i + 4)) (g1 i) (g1 i) (cobarDiff 2 (wRel2 (i + 1))) =
          pi3 (g1 (i + 4)) (g1 i) (g1 i)
            (bar3 (genAug (g1 (i + 1 + 2))) (genAug (g1 (i + 1 + 2))) (genAug (g1 (i + 1)))) := by
        unfold pi3
        apply Finset.sum_congr rfl
        intro p _
        exact coeff3_cobarDiff2_wRel2 (i + 1) (genMon_ne_zero _) (genMon_ne_zero _) (genMon_ne_zero _)
      rw [heq, pi3_bar3_g1, if_neg]
      simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · intro h
        first | (have := congrArg Prod.snd h.1; change i + 1 + 2 = i + 4 at this; omega)
              | (have := congrArg Prod.snd h.1; change i + 1 + 2 = i at this; omega)
    rw [hpi_rel2, add_zero] at hzero
    exact one_ne_zero hzero

end HopfInvariantOne.Impl.ExtCobar.Part3NonzeroCaseA
