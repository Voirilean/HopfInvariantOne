import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.TripleIndex

/-!
# Nonvanishing of `h_k h_i^2` in `H^3(A)` for `j = i` (`M2E3A`)

Proves `HopfInvariantOne.Impl.ExtCobar.Part3NonzeroCaseA.theorem_caseA`:
for every admissible triple `t = (i, j, k)` with `j = i` (so either `k = i` or `k ≥ i + 3`),
the triple product `h_k h_i^2 = [ξ₁^{2^k} | ξ₁^{2^i} | ξ₁^{2^i}]` is nonzero in `H^3(A)`
(Adams 1960, Theorem 2.5.1(3), p. 45).
-/

namespace HopfInvariantOne.Impl.ExtCobar.MayDescent.Infra

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.TripleIndex

/-! ### Section 1: Characteristic-2 Helpers, Binary Popcount, and May Weight -/

lemma add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : ZMod 2) • x = 0 := by rw [h2z, zero_smul]
  rwa [two_smul] at h2

lemma sub_eq_add_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  have hneg : -y = y := (eq_neg_of_add_eq_zero_left (add_self_zmod2 y)).symm
  rw [sub_eq_add_neg, hneg]

lemma zmod2_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  rcases c with ⟨v, hv⟩
  match v with
  | 0 => exact absurd rfl hc
  | 1 => rfl

lemma add_sq_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (x y : R) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : R) = 0 := by
    calc (2 : R) = algebraMap (ZMod 2) R 2 := by rw [map_ofNat]
      _ = algebraMap (ZMod 2) R 0 := by rw [h2z]
      _ = 0 := map_zero _
  calc (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
    _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, add_zero]

lemma add_pow_two_pow_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (x y : R) : ∀ m : ℕ, (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, pow_mul, add_pow_two_pow_zmod2 x y m, add_sq_zmod2, ← pow_mul, ← pow_mul]

lemma sum_pow_two_pow_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R] {ι : Type*}
    (s : Finset ι) (f : ι → R) (m : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ m) = ∑ i ∈ s, (f i) ^ (2 ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [zero_pow (pow_ne_zero m (by decide : (2 : ℕ) ≠ 0))]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_two_pow_zmod2, ih]

/-- Binary popcount (number of 1-bits in the base-2 expansion of `n`). -/
def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcount ((n + 1) / 2)

lemma popcount_zero : popcount 0 = 0 := by
  rw [popcount]

lemma popcount_eq (n : ℕ) : popcount n = n % 2 + popcount (n / 2) := by
  cases n with
  | zero => simp [popcount_zero]
  | succ k => rw [popcount]

lemma popcount_two_mul (n : ℕ) : popcount (2 * n) = popcount n := by
  rw [popcount_eq]
  have h1 : (2 * n) % 2 = 0 := Nat.mul_mod_right 2 n
  have h2 : (2 * n) / 2 = n := Nat.mul_div_right n (by omega)
  rw [h1, h2, zero_add]

lemma popcount_two_pow (s : ℕ) : popcount (2 ^ s) = 1 := by
  induction s with
  | zero =>
    rw [pow_zero, popcount_eq]
    simp [popcount_zero]
  | succ s ih =>
    rw [Nat.pow_succ, Nat.mul_comm, popcount_two_mul, ih]

lemma popcount_succ_le (n : ℕ) : popcount (n + 1) ≤ popcount n + 1 := by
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

lemma popcount_add_le (a b : ℕ) : popcount (a + b) ≤ popcount a + popcount b := by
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

lemma popcount_add_eq_iff (a b : ℕ) :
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
def natBits (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun s => n.testBit s)

lemma mem_natBits {n s : ℕ} : s ∈ natBits n ↔ n.testBit s = true := by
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

lemma natBits_zero : natBits 0 = ∅ := by
  ext s; simp [mem_natBits]

lemma card_natBits (n : ℕ) : (natBits n).card = popcount n := by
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

lemma sum_two_pow_natBits (n : ℕ) : ∑ s ∈ natBits n, 2 ^ s = n := by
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

lemma testBit_add_of_disjoint {a b : ℕ}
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

lemma natBits_add_of_disjoint {a b : ℕ} (h : Disjoint (natBits a) (natBits b)) :
    natBits (a + b) = natBits a ∪ natBits b := by
  ext s
  simp only [mem_natBits, Finset.mem_union]
  have hdisj : ∀ k : ℕ, ¬ (a.testBit k = true ∧ b.testBit k = true) := by
    intro k ⟨h1, h2⟩
    exact Finset.disjoint_left.mp h (mem_natBits.mpr h1) (mem_natBits.mpr h2)
  rw [testBit_add_of_disjoint hdisj s, Bool.or_eq_true]

/-- May weight of a monomial `e : ℕ+ →₀ ℕ`: `∑_r (2r - 1) · popcount(e r)`. -/
def mayWt (e : ℕ+ →₀ ℕ) : ℕ :=
  e.sum (fun r k => (2 * (r : ℕ) - 1) * popcount k)

lemma mayWt_zero : mayWt 0 = 0 := by
  simp [mayWt]

lemma mayWt_single (r : ℕ+) (k : ℕ) :
    mayWt (Finsupp.single r k) = (2 * (r : ℕ) - 1) * popcount k := by
  unfold mayWt
  rw [Finsupp.sum_single_index]
  simp [popcount_zero]

lemma mayWt_single_two_pow (r : ℕ+) (s : ℕ) :
    mayWt (Finsupp.single r (2 ^ s)) = 2 * (r : ℕ) - 1 := by
  rw [mayWt_single, popcount_two_pow, mul_one]

/-- The finite set of generator-bits `(r, s) ∈ ℕ+ × ℕ` present in monomial `e`. -/
def monBitSet (e : ℕ+ →₀ ℕ) : Finset (ℕ+ × ℕ) :=
  e.support.biUnion (fun r => (natBits (e r)).map ⟨fun s => (r, s), fun _ _ h => (Prod.mk.inj h).2⟩)

lemma mem_monBitSet {e : ℕ+ →₀ ℕ} {p : ℕ+ × ℕ} :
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

lemma monBitSet_zero : monBitSet 0 = ∅ := by
  ext p; simp [mem_monBitSet]

lemma monBitSet_single_two_pow (r : ℕ+) (s : ℕ) :
    monBitSet (Finsupp.single r (2 ^ s)) = {(r, s)} := by
  ext ⟨r', s'⟩
  simp only [mem_monBitSet, Finset.mem_singleton, Prod.mk.injEq]
  by_cases hr : r' = r
  · subst hr
    simp only [Finsupp.single_eq_same, Nat.testBit_two_pow, decide_eq_true_eq, true_and]
    exact eq_comm
  · simp [Finsupp.single_eq_of_ne (Ne.symm hr), hr]

lemma monBitSet_eq_empty_iff (e : ℕ+ →₀ ℕ) : monBitSet e = ∅ ↔ e = 0 := by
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

lemma mayWt_eq_sum_monBitSet (e : ℕ+ →₀ ℕ) :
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

lemma mayWt_add_le (e₁ e₂ : ℕ+ →₀ ℕ) : mayWt (e₁ + e₂) ≤ mayWt e₁ + mayWt e₂ := by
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

lemma mayWt_add_eq_iff (e₁ e₂ : ℕ+ →₀ ℕ) :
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

lemma monBitSet_add_of_disjoint {e₁ e₂ : ℕ+ →₀ ℕ}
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
noncomputable def monOfBitSet (S : Finset (ℕ+ × ℕ)) : ℕ+ →₀ ℕ :=
  ∑ p ∈ S, Finsupp.single p.1 (2 ^ p.2)

lemma monBitSet_monOfBitSet (S : Finset (ℕ+ × ℕ)) : monBitSet (monOfBitSet S) = S := by
  induction S using Finset.induction_on with
  | empty => simp [monOfBitSet, monBitSet_zero]
  | @insert p S hp ih =>
    rw [monOfBitSet, Finset.sum_insert hp]
    change monBitSet (Finsupp.single p.1 (2 ^ p.2) + monOfBitSet S) = insert p S
    have hdisj : Disjoint (monBitSet (Finsupp.single p.1 (2 ^ p.2))) (monBitSet (monOfBitSet S)) := by
      rw [monBitSet_single_two_pow, ih, Finset.disjoint_singleton_left]
      exact hp
    rw [monBitSet_add_of_disjoint hdisj, monBitSet_single_two_pow, ih, ← Finset.insert_eq]

lemma monOfBitSet_monBitSet (e : ℕ+ →₀ ℕ) : monOfBitSet (monBitSet e) = e := by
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

lemma monBitSet_inj {e₁ e₂ : ℕ+ →₀ ℕ} (h : monBitSet e₁ = monBitSet e₂) : e₁ = e₂ := by
  rw [← monOfBitSet_monBitSet e₁, ← monOfBitSet_monBitSet e₂, h]

/-! ### Section 2: Monomial Basis & Coordinate Functionals on `CobarTerm 2` and `CobarTerm 3` -/

lemma milnorCounit_monomial_ne_zero {e : ℕ+ →₀ ℕ} (he : e ≠ 0) :
    milnorCounit (MvPolynomial.monomial e (1 : ZMod 2)) = 0 := by
  change MvPolynomial.aeval (fun _ : ℕ+ => (0 : ZMod 2)) (MvPolynomial.monomial e 1) = 0
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
  obtain ⟨r, hr⟩ := Finsupp.support_nonempty_iff.mpr he
  exact Finset.prod_eq_zero hr (zero_pow (Finsupp.mem_support_iff.mp hr))

noncomputable def monAug (e : ℕ+ →₀ ℕ) (he : e ≠ 0) : milnorAugIdeal :=
  ⟨MvPolynomial.monomial e 1, milnorCounit_monomial_ne_zero he⟩

noncomputable def genMon (p : ℕ+ × ℕ) : ℕ+ →₀ ℕ :=
  Finsupp.single p.1 (2 ^ p.2)

lemma genMon_ne_zero (p : ℕ+ × ℕ) : genMon p ≠ 0 := by
  intro h
  have := Finsupp.ext_iff.mp h p.1
  simp [genMon, pow_ne_zero] at this

noncomputable def genAug (p : ℕ+ × ℕ) : milnorAugIdeal :=
  monAug (genMon p) (genMon_ne_zero p)

noncomputable def bar1 (a : milnorAugIdeal) : CobarTerm 1 :=
  (1 : ZMod 2) ⊗ₜ[ZMod 2] a

noncomputable def bar2 (a b : milnorAugIdeal) : CobarTerm 2 :=
  ((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b

noncomputable def bar3 (a b c : milnorAugIdeal) : CobarTerm 3 :=
  (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c

noncomputable def coeffAug (e : ℕ+ →₀ ℕ) : milnorAugIdeal →ₗ[ZMod 2] ZMod 2 :=
  (MvPolynomial.lcoeff (ZMod 2) e).comp milnorAugIdeal.subtype

lemma coeffAug_monAug (e₁ e₂ : ℕ+ →₀ ℕ) (he₂ : e₂ ≠ 0) :
    coeffAug e₁ (monAug e₂ he₂) = if e₂ = e₁ then 1 else 0 := by
  change MvPolynomial.coeff e₁ (MvPolynomial.monomial e₂ (1 : ZMod 2)) = _
  rw [MvPolynomial.coeff_monomial]

noncomputable def coeff1 (e₁ : ℕ+ →₀ ℕ) : CobarTerm 1 →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun (r : ZMod 2) (a : milnorAugIdeal) => r * coeffAug e₁ a)
      (fun _ _ _ => by ring)
      (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp; ring))

noncomputable def coeff2 (e₁ e₂ : ℕ+ →₀ ℕ) : CobarTerm 2 →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun (u : CobarTerm 1) (b : milnorAugIdeal) => coeff1 e₁ u * coeffAug e₂ b)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp; ring))

noncomputable def coeff3 (e₁ e₂ e₃ : ℕ+ →₀ ℕ) : CobarTerm 3 →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun (u : CobarTerm 2) (c : milnorAugIdeal) => coeff2 e₁ e₂ u * coeffAug e₃ c)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp; ring))

lemma coeff1_bar1 (e₁ : ℕ+ →₀ ℕ) (a : milnorAugIdeal) :
    coeff1 e₁ (bar1 a) = coeffAug e₁ a := by
  change TensorProduct.lift _ ((1 : ZMod 2) ⊗ₜ[ZMod 2] a) = _
  rw [TensorProduct.lift.tmul]
  simp

lemma coeff2_tmul (e₁ e₂ : ℕ+ →₀ ℕ) (u : CobarTerm 1) (b : milnorAugIdeal) :
    coeff2 e₁ e₂ (u ⊗ₜ[ZMod 2] b) = coeff1 e₁ u * coeffAug e₂ b := by
  change TensorProduct.lift _ (u ⊗ₜ[ZMod 2] b) = _
  rw [TensorProduct.lift.tmul]
  rfl

lemma coeff3_tmul (e₁ e₂ e₃ : ℕ+ →₀ ℕ) (u : CobarTerm 2) (c : milnorAugIdeal) :
    coeff3 e₁ e₂ e₃ (u ⊗ₜ[ZMod 2] c) = coeff2 e₁ e₂ u * coeffAug e₃ c := by
  change TensorProduct.lift _ (u ⊗ₜ[ZMod 2] c) = _
  rw [TensorProduct.lift.tmul]
  rfl

lemma coeff2_bar2 (e₁ e₂ : ℕ+ →₀ ℕ) (a b : milnorAugIdeal) :
    coeff2 e₁ e₂ (bar2 a b) = coeffAug e₁ a * coeffAug e₂ b := by
  change coeff2 e₁ e₂ ((bar1 a) ⊗ₜ[ZMod 2] b) = _
  rw [coeff2_tmul, coeff1_bar1]

lemma coeff3_bar3 (e₁ e₂ e₃ : ℕ+ →₀ ℕ) (a b c : milnorAugIdeal) :
    coeff3 e₁ e₂ e₃ (bar3 a b c) = coeffAug e₁ a * coeffAug e₂ b * coeffAug e₃ c := by
  change coeff3 e₁ e₂ e₃ ((bar2 a b) ⊗ₜ[ZMod 2] c) = _
  rw [coeff3_tmul, coeff2_bar2]

noncomputable def coeffTensor (e₁ e₂ : ℕ+ →₀ ℕ) :
    (MilnorDual ⊗[ZMod 2] MilnorDual) →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2)
      (fun p q => MvPolynomial.coeff e₁ p * MvPolynomial.coeff e₂ q)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp; ring))

lemma coeffTensor_tmul (e₁ e₂ : ℕ+ →₀ ℕ) (p q : MilnorDual) :
    coeffTensor e₁ e₂ (p ⊗ₜ[ZMod 2] q) = MvPolynomial.coeff e₁ p * MvPolynomial.coeff e₂ q := by
  change TensorProduct.lift _ (p ⊗ₜ[ZMod 2] q) = _
  rw [TensorProduct.lift.tmul]
  rfl

lemma coeffTensor_barComul {e₁ e₂ : ℕ+ →₀ ℕ} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0)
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

lemma coeff2_cobarDiff1 {e₁ e₂ : ℕ+ →₀ ℕ} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0)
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

lemma coeff3_cobarDiff2_bar2 {e₁ e₂ e₃ : ℕ+ →₀ ℕ}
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

lemma coeff_zero_of_mem_aug (a : milnorAugIdeal) : MvPolynomial.coeff 0 a.1 = 0 := by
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
noncomputable def monAug0 (e : ℕ+ →₀ ℕ) : milnorAugIdeal :=
  if h : e = 0 then 0 else monAug e h

lemma coeffAug_monAug0 (e₁ e₂ : ℕ+ →₀ ℕ) (he₂ : e₂ ≠ 0) :
    coeffAug e₁ (monAug0 e₂) = if e₂ = e₁ then 1 else 0 := by
  rw [monAug0, dif_neg he₂, coeffAug_monAug]

lemma aug_eq_sum_monAug0 (a : milnorAugIdeal) :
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

lemma cobarTerm2_eq_sum (w : CobarTerm 2) :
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

lemma coeff2_sum_monAug0 (s : Finset ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)))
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

def monDeg (e : ℕ+ →₀ ℕ) : ℕ :=
  e.sum (fun i k => k * milnorVarDeg i)

lemma monDeg_zero : monDeg 0 = 0 := by simp [monDeg]

lemma monDeg_single (r : ℕ+) (k : ℕ) :
    monDeg (Finsupp.single r k) = k * (2 ^ (r : ℕ) - 1) := by
  simp [monDeg, milnorVarDeg]

lemma monDeg_add (e₁ e₂ : ℕ+ →₀ ℕ) : monDeg (e₁ + e₂) = monDeg e₁ + monDeg e₂ := by
  unfold monDeg
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; ring

lemma milnorComul_monomial_gen (r : ℕ+) (s : ℕ) :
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

lemma xi_pow_eq_monomial (k n : ℕ) :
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

lemma coeffTensor_mul_monomial (e₁ e₂ a₁ a₂ : ℕ+ →₀ ℕ)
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

lemma milnorComul_monDeg_and_mayWt (e : ℕ+ →₀ ℕ) :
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
lemma milnorComul_mayWt_eq (e e₁ e₂ : ℕ+ →₀ ℕ)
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

abbrev Gen := ℕ+ × ℕ

lemma monAug_coe (e : ℕ+ →₀ ℕ) (he : e ≠ 0) :
    (monAug e he).1 = MvPolynomial.monomial e (1 : ZMod 2) := rfl

lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

lemma monBitSet_genMon (p : Gen) : monBitSet (genMon p) = {p} :=
  monBitSet_single_two_pow p.1 p.2

lemma genMon_inj {p q : Gen} (h : genMon p = genMon q) : p = q := by
  have h1 : ({p} : Finset Gen) = {q} := by
    rw [← monBitSet_genMon p, ← monBitSet_genMon q, h]
  exact Finset.singleton_injective h1

lemma mayWt_genMon (p : Gen) : mayWt (genMon p) = 2 * (p.1 : ℕ) - 1 :=
  mayWt_single_two_pow p.1 p.2

lemma monDeg_genMon (p : Gen) : monDeg (genMon p) = 2 ^ p.2 * (2 ^ (p.1 : ℕ) - 1) :=
  monDeg_single p.1 (2 ^ p.2)

lemma monOfBitSet_singleton (p : Gen) : monOfBitSet {p} = genMon p := by
  simp [monOfBitSet, genMon]

/-- Total linear order on `Gen = ℕ+ × ℕ` (lexicographic). -/
def genLe (p q : Gen) : Prop :=
  (p.1 : ℕ) < (q.1 : ℕ) ∨ ((p.1 : ℕ) = (q.1 : ℕ) ∧ p.2 ≤ q.2)

lemma genLe_refl (p : Gen) : genLe p p := Or.inr ⟨rfl, le_refl _⟩

lemma genLe_trans {p q r : Gen} (h1 : genLe p q) (h2 : genLe q r) : genLe p r := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2a ▸ h1)
  · exact Or.inl (h1a ▸ h2)
  · exact Or.inr ⟨h1a.trans h2a, le_trans h1b h2b⟩

lemma genLe_antisymm {p q : Gen} (h1 : genLe p q) (h2 : genLe q p) : p = q := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
  · omega
  · omega
  · omega
  · exact Prod.ext (PNat.eq h1a) (le_antisymm h1b h2b)

lemma genLe_total (p q : Gen) : genLe p q ∨ genLe q p := by
  rcases lt_trichotomy (p.1 : ℕ) (q.1 : ℕ) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total p.2 q.2 with h2 | h2
    · exact Or.inl (Or.inr ⟨h, h2⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
  · exact Or.inr (Or.inl h)

lemma exists_genMin (S : Finset Gen) (hS : S.Nonempty) :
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

noncomputable def genMin (S : Finset Gen) (hS : S.Nonempty) : Gen :=
  Classical.choose (exists_genMin S hS)

lemma genMin_mem (S : Finset Gen) (hS : S.Nonempty) : genMin S hS ∈ S :=
  (Classical.choose_spec (exists_genMin S hS)).1

lemma genMin_le (S : Finset Gen) (hS : S.Nonempty) {x : Gen} (hx : x ∈ S) :
    genLe (genMin S hS) x :=
  (Classical.choose_spec (exists_genMin S hS)).2 x hx

lemma genMin_eq_of_le (S : Finset Gen) (hS : S.Nonempty) {m : Gen}
    (hm : m ∈ S) (hle : ∀ x ∈ S, genLe m x) : genMin S hS = m :=
  genLe_antisymm (genMin_le S hS hm) (hle (genMin S hS) (genMin_mem S hS))

/-- Support representation of a `CobarTerm 2` element. -/
def SupportOf (w : CobarTerm 2) (s : Finset ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ))) : Prop :=
  (∀ p ∈ s, p.1 ≠ 0 ∧ p.2 ≠ 0) ∧
  w = ∑ p ∈ s, bar2 (monAug0 p.1) (monAug0 p.2)

lemma coeff2_of_supportOf {w : CobarTerm 2} {s : Finset ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ))}
    (hs : SupportOf w s) (e₁ e₂ : ℕ+ →₀ ℕ) :
    coeff2 e₁ e₂ w = if (e₁, e₂) ∈ s then 1 else 0 := by
  rw [hs.2]
  exact coeff2_sum_monAug0 s hs.1 e₁ e₂

lemma mem_supportOf_iff {w : CobarTerm 2} {s : Finset ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ))}
    (hs : SupportOf w s) (e₁ e₂ : ℕ+ →₀ ℕ) :
    (e₁, e₂) ∈ s ↔ coeff2 e₁ e₂ w ≠ 0 := by
  rw [coeff2_of_supportOf hs]
  split_ifs with h <;> simp [h]

def HomogDeg2 (D : ℕ) (w : CobarTerm 2) : Prop :=
  ∀ e₁ e₂, coeff2 e₁ e₂ w ≠ 0 → monDeg e₁ + monDeg e₂ = D

def MayWtLe2 (W : ℕ) (w : CobarTerm 2) : Prop :=
  ∀ e₁ e₂, coeff2 e₁ e₂ w ≠ 0 → mayWt e₁ + mayWt e₂ ≤ W

lemma cobarDiff2_comp_cobarDiff1 (u : CobarTerm 1) :
    cobarDiff 2 (cobarDiff 1 u) = 0 := by
  have h := LinearMap.ext_iff.mp (cobarDiff_comp_cobarDiff 1) u
  simpa using h

/-- Restrict `w : CobarTerm 2` to its homogeneous component of internal degree `D`.
This preserves `coeff3 e₁ e₂ e₃ (cobarDiff 2 w)` whenever `monDeg e₁ + monDeg e₂ + monDeg e₃ = D`. -/
lemma exists_homogDeg2_same_diff (D : ℕ) (w : CobarTerm 2) :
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
lemma coeff3_cobarDiff2_topWt {W : ℕ} {w : CobarTerm 2} (hW : MayWtLe2 W w)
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
lemma exists_reduced_top_weight {D W : ℕ} {w : CobarTerm 2}
    (hD : HomogDeg2 D w) (hW : MayWtLe2 W w)
    (htop : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
      mayWt e₁ + mayWt e₂ + mayWt e₃ = W → coeff3 e₁ e₂ e₃ (cobarDiff 2 w) = 0) :
    ∃ (w' : CobarTerm 2) (u : CobarTerm 1),
      w' = w + cobarDiff 1 u ∧
      HomogDeg2 D w' ∧
      MayWtLe2 W w' ∧
      (∀ e : ℕ+ →₀ ℕ, coeff1 e u ≠ 0 → mayWt e ≤ W) ∧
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
  refine ⟨w', u, rfl, ?_, ?_, ?_, ?_, ?_⟩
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
  · -- MayWtLe1 bound on u
    intro e₀ he₀
    have hcoeff : coeff1 e₀ u = if e₀ ∈ uSet then 1 else 0 := by
      change coeff1 e₀ (∑ e ∈ uSet, bar1 (monAug0 e)) = _
      rw [map_sum]
      have hterm : ∀ e ∈ uSet, coeff1 e₀ (bar1 (monAug0 e)) =
          (if e = e₀ then 1 else 0) := by
        intro e he
        rw [coeff1_bar1, coeffAug_monAug0 e₀ e (hu_ne e he)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    rw [hcoeff] at he₀
    by_cases hmem : e₀ ∈ uSet
    · rw [if_pos hmem] at he₀
      have hcond := (Finset.mem_filter.mp hmem).2
      exact le_of_eq hcond.2.1
    · rw [if_neg hmem] at he₀
      exact (he₀ rfl).elim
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
lemma exists_lower_odd_weight {D W : ℕ} {w : CobarTerm 2}
    (hodd : W % 2 = 1) (hD : HomogDeg2 D w) (hW : MayWtLe2 W w)
    (htop : ∀ e₁ e₂ e₃ : ℕ+ →₀ ℕ, e₁ ≠ 0 → e₂ ≠ 0 → e₃ ≠ 0 →
      mayWt e₁ + mayWt e₂ + mayWt e₃ = W → coeff3 e₁ e₂ e₃ (cobarDiff 2 w) = 0) :
    ∃ w' : CobarTerm 2, HomogDeg2 D w' ∧ MayWtLe2 (W - 1) w' ∧ cobarDiff 2 w' = cobarDiff 2 w := by
  obtain ⟨w', u, -, hD', hW', -, hdiff', hsing⟩ := exists_reduced_top_weight hD hW htop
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
def permSet (p q r : Gen) : Finset (Gen × Gen × Gen) :=
  {(p, q, r), (p, r, q), (q, p, r), (q, r, p), (r, p, q), (r, q, p)}

/-- Symmetrized singleton projection on `CobarTerm 3`: sums `coeff3` over all distinct
ordered permutations of `(p, q, r)`. -/
noncomputable def pi3 (p q r : Gen) (z : CobarTerm 3) : ZMod 2 :=
  ∑ t ∈ permSet p q r, coeff3 (genMon t.1) (genMon t.2.1) (genMon t.2.2) z

lemma pi3_zero (p q r : Gen) : pi3 p q r 0 = 0 := by
  simp [pi3]

lemma pi3_add (p q r : Gen) (z₁ z₂ : CobarTerm 3) :
    pi3 p q r (z₁ + z₂) = pi3 p q r z₁ + pi3 p q r z₂ := by
  simp [pi3, map_add, Finset.sum_add_distrib]

lemma pi3_sum {ι : Type*} (s : Finset ι) (f : ι → CobarTerm 3) (p q r : Gen) :
    pi3 p q r (∑ i ∈ s, f i) = ∑ i ∈ s, pi3 p q r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pi3_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, pi3_add, ih, Finset.sum_insert ha]

lemma mem_permSet_swap12 {p q r x y z : Gen} (h : (x, y, z) ∈ permSet p q r) :
    (y, x, z) ∈ permSet p q r := by
  simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp

lemma mem_permSet_swap23 {p q r x y z : Gen} (h : (x, y, z) ∈ permSet p q r) :
    (x, z, y) ∈ permSet p q r := by
  simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp

lemma mem_permSet_mayWt {p q r x y z : Gen} (h : (x, y, z) ∈ permSet p q r) :
    mayWt (genMon x) + mayWt (genMon y) + mayWt (genMon z) =
    mayWt (genMon p) + mayWt (genMon q) + mayWt (genMon r) := by
  simp only [permSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega

/-- `pi3` annihilates `cobarDiff 2` on any element of the SAME May weight `W3`. -/
lemma pi3_cobarDiff2_sameWt_eq_zero (p q r : Gen) (w : CobarTerm 2)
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
def Split1 (u x y : Gen) : Prop :=
  (x.1 : ℕ) + (y.1 : ℕ) = (u.1 : ℕ) ∧ y.2 = u.2 ∧ x.2 = (y.1 : ℕ) + u.2

instance instDecidableSplit1 (u x y : Gen) : Decidable (Split1 u x y) := by
  unfold Split1; infer_instance

lemma coeffTensor_genMon (u x y : Gen) :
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

lemma coeff3_cobarDiff2_genAug (u v x y z : Gen) :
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
lemma pi3_cobarDiff2_genAug_diag (p q r u : Gen) :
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


end HopfInvariantOne.Impl.ExtCobar.MayDescent.Infra
