import HopfInvariantOne.Specs.MayFiltration

/-!
# May `E_2^{s=2}` Vanishing in Internal Degrees `2^i + 2^j + 2^k` (`j ≥ i + 3`)

Proves `HopfInvariantOne.Specs.MayFiltration.MayE2VanishingBundle` (`M2E3C2`):
1. At May weight `4`, `mayTripleClass t` is not in the image of `mayD1_2` on weight-`4` chains
   because every weight-`4` pair `s(h_{2, r}, h_{1, s})` maps to a triple containing adjacent
   indices `(1, r)` and `(1, r + 1)`, whereas admissible `t = (i, j, k)` with `i + 3 ≤ j`
   has no adjacent indices.
2. At May weight `p ≥ 5` and internal degree `D = 2^i + 2^j + 2^k` (`i + 3 ≤ j`, `t` admissible),
   direct 2-adic classification of `(2^{v₁} - 2^{u₁}) + (2^{v₂} - 2^{u₂}) = D` shows that
   no weight-`p ≥ 5` pairs exist when `j < k`, and when `j = k` at most 1 pair (`q₀` at weight
   `2(j - i) + 6`, for `i ≥ 1`) or 2 pairs (`q₁, q₂` at weight `2(j - i) + 2`) exist.
   Evaluating `mayD1_2` on explicit test triples shows `mayD1_2` is injective on these spaces,
   forcing `z = 0`, so `u = 0` witnesses exactness.
-/

namespace HopfInvariantOne.Impl.ExtCobar.MayE2Vanishing.Main

open HopfInvariantOne.Specs.MayFiltration
open HopfInvariantOne.Specs.TripleIndex

/-! ### Basic `mayD1_2` evaluation helpers -/

private lemma mayD1_2_single (g₁ g₂ : MayGen) :
    mayD1_2 (Finsupp.single s(g₁, g₂) (1 : ZMod 2)) =
      (mayD1GenMs g₁).mapDomain (fun m => g₂ ::ₘ m) +
      (mayD1GenMs g₂).mapDomain (fun m => g₁ ::ₘ m) := by
  simp [mayD1_2]

private lemma mayD1_2_apply (z : MayE1_2) (M : Multiset MayGen) :
    mayD1_2 z M =
      z.sum (fun q c => c * mayD1_2 (Finsupp.single q (1 : ZMod 2)) M) := by
  conv_lhs => rw [← Finsupp.sum_single z]
  rw [map_finsupp_sum, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun q _ => ?_
  have hsq : Finsupp.single q (z q) = z q • Finsupp.single q (1 : ZMod 2) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsq, map_smul, Finsupp.smul_apply, smul_eq_mul]

private lemma mapDomain_cons_apply (f : MayE1_3) (g : MayGen) (M : Multiset MayGen) :
    (f.mapDomain (fun m => g ::ₘ m)) M =
      if g ∈ M then f (M.erase g) else 0 := by
  have hinj : Function.Injective (fun m : Multiset MayGen => g ::ₘ m) :=
    fun m₁ m₂ h => (Multiset.cons_inj_right g).mp h
  by_cases hg : g ∈ M
  · rw [if_pos hg]
    have hM : g ::ₘ M.erase g = M := Multiset.cons_erase hg
    conv_lhs => rw [← hM]
    exact Finsupp.mapDomain_apply hinj f (M.erase g)
  · rw [if_neg hg]
    rw [Finsupp.mapDomain_notin_range]
    rintro ⟨m, hm⟩
    apply hg
    rw [← hm]
    exact Multiset.mem_cons_self g m

private lemma mayD1GenMs_h1 (r : ℕ) : mayD1GenMs ((1 : ℕ+), r) = 0 := by
  have hIoo : Finset.Ioo 0 1 = ∅ := by decide
  simp [mayD1GenMs, hIoo]

private lemma mayD1GenMs_h2 (r : ℕ) :
    mayD1GenMs (⟨2, by decide⟩, r) =
      Finsupp.single ({((1 : ℕ+), r + 1), ((1 : ℕ+), r)} : Multiset MayGen) (1 : ZMod 2) := by
  have hIoo : Finset.Ioo 0 2 = {1} := by decide
  simp only [mayD1GenMs, PNat.mk_coe, hIoo, Finset.sum_singleton]
  have hcond : 0 < 1 ∧ 1 < 2 := by decide
  rw [dif_pos hcond]
  have h1 : (⟨1, hcond.1⟩, 2 - 1 + r) = (((1 : ℕ+), r + 1) : MayGen) := by
    apply Prod.ext
    · exact Subtype.ext rfl
    · omega
  have h2 : (⟨2 - 1, Nat.sub_pos_of_lt hcond.2⟩, r) = (((1 : ℕ+), r) : MayGen) := by
    apply Prod.ext
    · exact Subtype.ext rfl
    · rfl
  rw [h1, h2]

private lemma mayD1GenMs_apply (g : MayGen) (m : Multiset MayGen) :
    mayD1GenMs g m =
      ∑ a ∈ Finset.Ioo 0 (g.1 : ℕ),
        if h : 0 < a ∧ a < (g.1 : ℕ) then
          if ({(⟨a, h.1⟩, (g.1 : ℕ) - a + g.2),
               (⟨(g.1 : ℕ) - a, Nat.sub_pos_of_lt h.2⟩, g.2)} : Multiset MayGen) = m
          then (1 : ZMod 2) else 0
        else 0 := by
  unfold mayD1GenMs
  rw [Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : 0 < a ∧ a < (g.1 : ℕ)
  · rw [dif_pos h, dif_pos h, Finsupp.single_apply]
  · rw [dif_neg h, dif_neg h, Finsupp.zero_apply]

/-! ### Part 1: Weight-4 non-membership (`not_mem_range_weight4`) -/

private def HasAdjacent (M : Multiset MayGen) : Prop :=
  ∃ r : ℕ, ((1 : ℕ+), r) ∈ M ∧ ((1 : ℕ+), r + 1) ∈ M

private lemma mayD1_2_weight4_single_eq_zero {q : Sym2 MayGen} (hq : mayWeightPair q = 4)
    {M : Multiset MayGen} (hM : ¬ HasAdjacent M) :
    mayD1_2 (Finsupp.single q (1 : ZMod 2)) M = 0 := by
  induction q using Sym2.ind with
  | _ g₁ g₂ =>
    rcases g₁ with ⟨n₁, r₁⟩
    rcases g₂ with ⟨n₂, r₂⟩
    have hw : (2 * (n₁ : ℕ) - 1) + (2 * (n₂ : ℕ) - 1) = 4 := hq
    have hn1 : 0 < (n₁ : ℕ) := n₁.pos
    have hn2 : 0 < (n₂ : ℕ) := n₂.pos
    have hcases : ((n₁ : ℕ) = 1 ∧ (n₂ : ℕ) = 2) ∨ ((n₁ : ℕ) = 2 ∧ (n₂ : ℕ) = 1) := by omega
    rw [mayD1_2_single, Finsupp.add_apply]
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have heq1 : n₁ = (1 : ℕ+) := Subtype.ext h1
      have heq2 : n₂ = ⟨2, by decide⟩ := Subtype.ext h2
      rw [heq1, heq2, mayD1GenMs_h1, Finsupp.mapDomain_zero, Finsupp.zero_apply, zero_add]
      rw [mayD1GenMs_h2, Finsupp.mapDomain_single, Finsupp.single_apply]
      split_ifs with heq
      · exfalso
        apply hM
        refine ⟨r₂, ?_, ?_⟩
        · rw [← heq]; simp
        · rw [← heq]; simp
      · rfl
    · have heq1 : n₁ = ⟨2, by decide⟩ := Subtype.ext h1
      have heq2 : n₂ = (1 : ℕ+) := Subtype.ext h2
      rw [heq1, heq2, mayD1GenMs_h1, Finsupp.mapDomain_zero, Finsupp.zero_apply, add_zero]
      rw [mayD1GenMs_h2, Finsupp.mapDomain_single, Finsupp.single_apply]
      split_ifs with heq
      · exfalso
        apply hM
        refine ⟨r₁, ?_, ?_⟩
        · rw [← heq]; simp
        · rw [← heq]; simp
      · rfl

private theorem not_mem_range_weight4_aux
    (t : TripleIdx) (ht : t.1.1 + 3 ≤ t.1.2.1)
    (z : MayE1_2) (hz : ∀ q ∈ z.support, mayWeightPair q = 4) :
    mayD1_2 z ≠ mayTripleClass t := by
  intro heq
  let M : Multiset MayGen :=
    {((1 : ℕ+), t.1.2.2), ((1 : ℕ+), t.1.2.1), ((1 : ℕ+), t.1.1)}
  have hno : ¬ HasAdjacent M := by
    rintro ⟨r, hr1, hr2⟩
    have hadm := t.2
    rcases hadm with ⟨hij, hjk, _, hkj1, _, _⟩
    simp [M] at hr1 hr2
    rcases hr1 with h1 | h1 | h1 <;> rcases hr2 with h2 | h2 | h2 <;> omega
  have hlhs : mayD1_2 z M = 0 := by
    rw [mayD1_2_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [mayD1_2_weight4_single_eq_zero (hz q hq) hno, mul_zero]
  have hrhs : mayTripleClass t M = (1 : ZMod 2) := by
    simp [mayTripleClass, M]
  have h1 : (0 : ZMod 2) = 1 := by
    rw [← hlhs, heq, hrhs]
  exact zero_ne_one h1

/-! ### Part 2: 2-adic binary classification of degree `2^i + 2^j + 2^k` -/

private lemma two_pow_dvd_iff_le {a b : ℕ} : 2 ^ a ∣ 2 ^ b ↔ a ≤ b :=
  Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)

private lemma two_pow_val_eq {a b c d : ℕ} (ha : a < b) (hc : c < d)
    (heq : 2 ^ b - 2 ^ a = 2 ^ d - 2 ^ c) : a = c ∧ b = d := by
  have h_le : ∀ {x y u v : ℕ}, x < y → u < v → 2 ^ y - 2 ^ x = 2 ^ v - 2 ^ u → x ≤ u := by
    intro x y u v hxy huv h
    by_contra hlt
    push_neg at hlt
    have h1 : 2 ^ (u + 1) ∣ 2 ^ x := two_pow_dvd_iff_le.mpr (by omega)
    have h2 : 2 ^ (u + 1) ∣ 2 ^ y := two_pow_dvd_iff_le.mpr (by omega)
    have h3 : 2 ^ (u + 1) ∣ 2 ^ y - 2 ^ x := Nat.dvd_sub' h2 h1
    rw [h] at h3
    have h4 : 2 ^ (u + 1) ∣ 2 ^ v := two_pow_dvd_iff_le.mpr (by omega)
    have h5 : 2 ^ u ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
    have h6 : 2 ^ (u + 1) ∣ 2 ^ u := by
      have hsub : 2 ^ v - (2 ^ v - 2 ^ u) = 2 ^ u := Nat.sub_sub_self h5
      rw [← hsub]
      exact Nat.dvd_sub' h4 h3
    have := two_pow_dvd_iff_le.mp h6
    omega
  have hac : a = c := le_antisymm (h_le ha hc heq) (h_le hc ha heq.symm)
  subst hac
  have h1 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ a ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : 2 ^ b = 2 ^ d := by omega
  exact ⟨rfl, Nat.pow_right_injective (by decide : 1 < 2) hpow⟩

private lemma two_pow_ne_sum_two_pow {a b c : ℕ} (hbc : b < c) :
    2 ^ a ≠ 2 ^ b + 2 ^ c := by
  intro h
  by_cases hab : a ≤ b
  · have h1 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hab
    have h2 : 0 < 2 ^ c := Nat.pow_pos (by decide)
    omega
  · have h1 : 2 ^ (b + 1) ∣ 2 ^ a := two_pow_dvd_iff_le.mpr (by omega)
    have h2 : 2 ^ (b + 1) ∣ 2 ^ c := two_pow_dvd_iff_le.mpr (by omega)
    rw [h] at h1
    have h3 : 2 ^ (b + 1) ∣ 2 ^ b := (Nat.dvd_add_left h2).mp h1
    have := two_pow_dvd_iff_le.mp h3
    omega

private lemma two_pow_ne_triple {a i j k : ℕ} (hij : i < j) (hjk : j ≤ k) :
    2 ^ a ≠ 2 ^ i + 2 ^ j + 2 ^ k := by
  intro h
  by_cases hai : a ≤ i
  · have h1 : 2 ^ a ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hai
    have h2 : 0 < 2 ^ j := Nat.pow_pos (by decide)
    have h3 : 0 < 2 ^ k := Nat.pow_pos (by decide)
    omega
  · have h1 : 2 ^ (i + 1) ∣ 2 ^ a := two_pow_dvd_iff_le.mpr (by omega)
    have h2 : 2 ^ (i + 1) ∣ 2 ^ j := two_pow_dvd_iff_le.mpr (by omega)
    have h3 : 2 ^ (i + 1) ∣ 2 ^ k := two_pow_dvd_iff_le.mpr (by omega)
    rw [h, add_assoc] at h1
    have h4 : 2 ^ (i + 1) ∣ 2 ^ i := (Nat.dvd_add_left (dvd_add h2 h3)).mp h1
    have := two_pow_dvd_iff_le.mp h4
    omega

private lemma two_pow_sub_ne_sum_gap {a b x y : ℕ} (hab : b < a) (hgap : x + 2 ≤ y) :
    2 ^ a - 2 ^ b ≠ 2 ^ x + 2 ^ y := by
  intro h
  have hbx : b = x := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 2 ^ (b + 1) ∣ 2 ^ x := two_pow_dvd_iff_le.mpr (by omega)
      have h2 : 2 ^ (b + 1) ∣ 2 ^ y := two_pow_dvd_iff_le.mpr (by omega)
      have h3 : 2 ^ (b + 1) ∣ 2 ^ a - 2 ^ b := by rw [h]; exact dvd_add h1 h2
      have h4 : 2 ^ (b + 1) ∣ 2 ^ a := two_pow_dvd_iff_le.mpr (by omega)
      have h5 : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
      have h6 : 2 ^ (b + 1) ∣ 2 ^ b := by
        rw [← Nat.sub_sub_self h5]; exact Nat.dvd_sub' h4 h3
      have := two_pow_dvd_iff_le.mp h6; omega
    · have h1 : 2 ^ (x + 1) ∣ 2 ^ b := two_pow_dvd_iff_le.mpr (by omega)
      have h2 : 2 ^ (x + 1) ∣ 2 ^ a := two_pow_dvd_iff_le.mpr (by omega)
      have h3 : 2 ^ (x + 1) ∣ 2 ^ x + 2 ^ y := by rw [← h]; exact Nat.dvd_sub' h2 h1
      have h4 : 2 ^ (x + 1) ∣ 2 ^ y := two_pow_dvd_iff_le.mpr (by omega)
      have h5 : 2 ^ (x + 1) ∣ 2 ^ x := (Nat.dvd_add_left h4).mp h3
      have := two_pow_dvd_iff_le.mp h5; omega
  subst hbx
  have hdiv : 2 ^ (a - b) - 1 = 1 + 2 ^ (y - b) := by
    have hmul : 2 ^ b * (2 ^ (a - b) - 1) = 2 ^ b * (1 + 2 ^ (y - b)) := by
      rw [Nat.mul_sub_left_distrib, mul_one, mul_add, mul_one, ← pow_add, ← pow_add,
        Nat.add_sub_of_le (by omega : b ≤ a), Nat.add_sub_of_le (by omega : b ≤ y)]
      exact h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hmul
  by_cases ha1 : a - b = 1
  · rw [ha1] at hdiv
    have : 0 < 2 ^ (y - b) := Nat.pow_pos (by decide)
    omega
  · have h4a : 4 ∣ 2 ^ (a - b) := by
      have : 2 ^ 2 ∣ 2 ^ (a - b) := two_pow_dvd_iff_le.mpr (by omega)
      simpa using this
    have h4y : 4 ∣ 2 ^ (y - b) := by
      have : 2 ^ 2 ∣ 2 ^ (y - b) := two_pow_dvd_iff_le.mpr (by omega)
      simpa using this
    rcases h4a with ⟨ka, hka⟩
    rcases h4y with ⟨ky, hky⟩
    omega

private lemma two_pow_sub_ne_triple {a b i j k : ℕ} (hab : b < a)
    (hij : i + 3 ≤ j) (hjk : j ≤ k) :
    2 ^ a - 2 ^ b ≠ 2 ^ i + 2 ^ j + 2 ^ k := by
  intro h
  have hbi : b = i := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 2 ^ (b + 1) ∣ 2 ^ i := two_pow_dvd_iff_le.mpr (by omega)
      have h2 : 2 ^ (b + 1) ∣ 2 ^ j := two_pow_dvd_iff_le.mpr (by omega)
      have h3 : 2 ^ (b + 1) ∣ 2 ^ k := two_pow_dvd_iff_le.mpr (by omega)
      have h4 : 2 ^ (b + 1) ∣ 2 ^ a - 2 ^ b := by rw [h]; exact dvd_add (dvd_add h1 h2) h3
      have h5 : 2 ^ (b + 1) ∣ 2 ^ a := two_pow_dvd_iff_le.mpr (by omega)
      have h6 : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
      have h7 : 2 ^ (b + 1) ∣ 2 ^ b := by
        rw [← Nat.sub_sub_self h6]; exact Nat.dvd_sub' h5 h4
      have := two_pow_dvd_iff_le.mp h7; omega
    · have h1 : 2 ^ (i + 1) ∣ 2 ^ b := two_pow_dvd_iff_le.mpr (by omega)
      have h2 : 2 ^ (i + 1) ∣ 2 ^ a := two_pow_dvd_iff_le.mpr (by omega)
      have h3 : 2 ^ (i + 1) ∣ 2 ^ i + (2 ^ j + 2 ^ k) := by
        rw [← add_assoc, ← h]; exact Nat.dvd_sub' h2 h1
      have h4 : 2 ^ (i + 1) ∣ 2 ^ j := two_pow_dvd_iff_le.mpr (by omega)
      have h5 : 2 ^ (i + 1) ∣ 2 ^ k := two_pow_dvd_iff_le.mpr (by omega)
      have h6 : 2 ^ (i + 1) ∣ 2 ^ i := (Nat.dvd_add_left (dvd_add h4 h5)).mp h3
      have := two_pow_dvd_iff_le.mp h6; omega
  subst hbi
  have hdiv : 2 ^ (a - b) - 1 = 1 + 2 ^ (j - b) + 2 ^ (k - b) := by
    have hmul : 2 ^ b * (2 ^ (a - b) - 1) = 2 ^ b * (1 + 2 ^ (j - b) + 2 ^ (k - b)) := by
      rw [Nat.mul_sub_left_distrib, mul_add, mul_add, mul_one, ← pow_add, ← pow_add, ← pow_add,
        Nat.add_sub_of_le (by omega : b ≤ a), Nat.add_sub_of_le (by omega : b ≤ j),
        Nat.add_sub_of_le (by omega : b ≤ k)]
      exact h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hmul
  by_cases ha1 : a - b = 1
  · rw [ha1] at hdiv
    have hjpos : 0 < 2 ^ (j - b) := Nat.pow_pos (by decide)
    have hkpos : 0 < 2 ^ (k - b) := Nat.pow_pos (by decide)
    omega
  · have h4a : 4 ∣ 2 ^ (a - b) := by
      have : 2 ^ 2 ∣ 2 ^ (a - b) := two_pow_dvd_iff_le.mpr (by omega)
      simpa using this
    have h4j : 4 ∣ 2 ^ (j - b) := by
      have : 2 ^ 2 ∣ 2 ^ (j - b) := two_pow_dvd_iff_le.mpr (by omega)
      simpa using this
    have h4k : 4 ∣ 2 ^ (k - b) := by
      have : 2 ^ 2 ∣ 2 ^ (k - b) := two_pow_dvd_iff_le.mpr (by omega)
      simpa using this
    rcases h4a with ⟨ka, hka⟩
    rcases h4j with ⟨kj, hkj⟩
    rcases h4k with ⟨kk, hkk⟩
    omega

private lemma two_pow_sum_eq_triple {a b i j k : ℕ}
    (hij : i + 3 ≤ j) (hjk : j ≤ k)
    (heq : 2 ^ a + 2 ^ b = 2 ^ (i + 2) + 2 ^ j + 2 ^ k) :
    j = k ∧ ((a = i + 2 ∧ b = j + 1) ∨ (a = j + 1 ∧ b = i + 2)) := by
  have hab : a ≠ b := by
    intro h; subst h
    have h1 : 2 ^ (a + 1) = 2 ^ (i + 2) + 2 ^ j + 2 ^ k := by
      rw [pow_succ]; omega
    exact two_pow_ne_triple (by omega : i + 2 < j) hjk h1
  have hord : ∀ {x y : ℕ}, x < y → 2 ^ x + 2 ^ y = 2 ^ (i + 2) + 2 ^ j + 2 ^ k →
      j = k ∧ x = i + 2 ∧ y = j + 1 := by
    intro x y hxy h
    have hx : x = i + 2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : 2 ^ (x + 1) ∣ 2 ^ (i + 2) := two_pow_dvd_iff_le.mpr (by omega)
        have h2 : 2 ^ (x + 1) ∣ 2 ^ j := two_pow_dvd_iff_le.mpr (by omega)
        have h3 : 2 ^ (x + 1) ∣ 2 ^ k := two_pow_dvd_iff_le.mpr (by omega)
        have h4 : 2 ^ (x + 1) ∣ 2 ^ x + 2 ^ y := by rw [h]; exact dvd_add (dvd_add h1 h2) h3
        have h5 : 2 ^ (x + 1) ∣ 2 ^ y := two_pow_dvd_iff_le.mpr (by omega)
        have h6 : 2 ^ (x + 1) ∣ 2 ^ x := (Nat.dvd_add_left h5).mp h4
        have := two_pow_dvd_iff_le.mp h6; omega
      · have h1 : 2 ^ (i + 3) ∣ 2 ^ x := two_pow_dvd_iff_le.mpr (by omega)
        have h2 : 2 ^ (i + 3) ∣ 2 ^ y := two_pow_dvd_iff_le.mpr (by omega)
        have h3 : 2 ^ (i + 3) ∣ 2 ^ (i + 2) + (2 ^ j + 2 ^ k) := by
          rw [← add_assoc, ← h]; exact dvd_add h1 h2
        have h4 : 2 ^ (i + 3) ∣ 2 ^ j := two_pow_dvd_iff_le.mpr (by omega)
        have h5 : 2 ^ (i + 3) ∣ 2 ^ k := two_pow_dvd_iff_le.mpr (by omega)
        have h6 : 2 ^ (i + 3) ∣ 2 ^ (i + 2) := (Nat.dvd_add_left (dvd_add h4 h5)).mp h3
        have := two_pow_dvd_iff_le.mp h6; omega
    subst hx
    have hy : 2 ^ y = 2 ^ j + 2 ^ k := by omega
    by_cases hjk_eq : j = k
    · subst hjk_eq
      have hy' : 2 ^ y = 2 ^ (j + 1) := by rw [pow_succ]; omega
      exact ⟨rfl, rfl, Nat.pow_right_injective (by decide : 1 < 2) hy'⟩
    · exfalso
      exact two_pow_ne_sum_two_pow (by omega : j < k) hy
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rcases hord hlt heq with ⟨hjk', ha, hb⟩
    exact ⟨hjk', Or.inl ⟨ha, hb⟩⟩
  · rcases hord hgt (by omega) with ⟨hjk', hb, ha⟩
    exact ⟨hjk', Or.inr ⟨ha, hb⟩⟩

private lemma mayGenDeg_eq_sub (g : MayGen) :
    mayGenDeg g = 2 ^ ((g.1 : ℕ) + g.2) - 2 ^ g.2 := by
  unfold mayGenDeg
  rw [Nat.sub_mul, one_mul, ← pow_add]

private lemma classify_ordered_pair {g₁ g₂ : MayGen} {t : TripleIdx}
    (ht : t.1.1 + 3 ≤ t.1.2.1)
    (hle : g₁.2 ≤ g₂.2)
    (hw : 5 ≤ mayGenWeight g₁ + mayGenWeight g₂)
    (hd : mayGenDeg g₁ + mayGenDeg g₂ = tripleWeight t) :
    t.1.2.1 = t.1.2.2 ∧
      ((0 < t.1.1 ∧
          s(g₁, g₂) = s((⟨2, by decide⟩, t.1.1 - 1),
                        (⟨t.1.2.1 + 2 - t.1.1, by omega⟩, t.1.1 - 1))) ∨
       s(g₁, g₂) = s((⟨2, by decide⟩, t.1.1),
                     (⟨t.1.2.1 - t.1.1, by omega⟩, t.1.1 + 1)) ∨
       s(g₁, g₂) = s((⟨t.1.2.1 + 1 - t.1.1, by omega⟩, t.1.1),
                     ((1 : ℕ+), t.1.1 + 1))) := by
  set i := t.1.1
  set j := t.1.2.1
  set k := t.1.2.2
  have hadm := t.2
  rcases hadm with ⟨hij_le, hjk_le, _, hkj1, _, _⟩
  rcases g₁ with ⟨n₁, u₁⟩
  rcases g₂ with ⟨n₂, u₂⟩
  dsimp only at hle
  set v₁ := (n₁ : ℕ) + u₁
  set v₂ := (n₂ : ℕ) + u₂
  have hv1_def : v₁ = (n₁ : ℕ) + u₁ := rfl
  have hv2_def : v₂ = (n₂ : ℕ) + u₂ := rfl
  have hv1 : u₁ < v₁ := by have := n₁.pos; omega
  have hv2 : u₂ < v₂ := by have := n₂.pos; omega
  have hdeg : (2 ^ v₁ - 2 ^ u₁) + (2 ^ v₂ - 2 ^ u₂) = 2 ^ i + 2 ^ j + 2 ^ k := by
    simpa only [mayGenDeg_eq_sub, tripleWeight] using hd
  have hle1 : 2 ^ u₁ ≤ 2 ^ v₁ := Nat.pow_le_pow_right (by decide) (by omega)
  have hle2 : 2 ^ u₂ ≤ 2 ^ v₂ := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hu : u₁ = u₂
  · subst hu
    have hcase : ∀ {a b : ℕ}, u₁ < a → u₁ < b → a ≤ b →
        (2 ^ a - 2 ^ u₁) + (2 ^ b - 2 ^ u₁) = 2 ^ i + 2 ^ j + 2 ^ k →
        j = k ∧ 0 < i ∧ u₁ = i - 1 ∧ a = i + 1 ∧ b = j + 1 := by
      intro a b ha hb hab h
      have hlea : 2 ^ u₁ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
      have hleb : 2 ^ u₁ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
      by_cases hab_eq : a = b
      · subst hab_eq
        exfalso
        have h1 : 2 ^ (a + 1) - 2 ^ (u₁ + 1) = 2 ^ i + 2 ^ j + 2 ^ k := by
          rw [pow_succ, pow_succ]; omega
        exact two_pow_sub_ne_triple (by omega : u₁ + 1 < a + 1) ht hjk_le h1
      · by_cases ha1 : a = u₁ + 1
        · subst ha1
          exfalso
          have h1 : 2 ^ b = 2 ^ i + 2 ^ j + 2 ^ k := by
            rw [pow_succ] at h; omega
          exact two_pow_ne_triple (by omega : i < j) hjk_le h1
        · have hle_u1 : 2 ^ (u₁ + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
          have hsum : (2 ^ a - 2 ^ (u₁ + 1)) + 2 ^ b = 2 ^ i + 2 ^ j + 2 ^ k := by
            rw [pow_succ]; omega
          have hui : u₁ + 1 = i := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have d1 : 2 ^ (u₁ + 2) ∣ 2 ^ i := two_pow_dvd_iff_le.mpr (by omega)
              have d2 : 2 ^ (u₁ + 2) ∣ 2 ^ j := two_pow_dvd_iff_le.mpr (by omega)
              have d3 : 2 ^ (u₁ + 2) ∣ 2 ^ k := two_pow_dvd_iff_le.mpr (by omega)
              have d4 : 2 ^ (u₁ + 2) ∣ (2 ^ a - 2 ^ (u₁ + 1)) + 2 ^ b := by
                rw [hsum]; exact dvd_add (dvd_add d1 d2) d3
              have d5 : 2 ^ (u₁ + 2) ∣ 2 ^ b := two_pow_dvd_iff_le.mpr (by omega)
              have d6 : 2 ^ (u₁ + 2) ∣ 2 ^ a - 2 ^ (u₁ + 1) := (Nat.dvd_add_left d5).mp d4
              have d7 : 2 ^ (u₁ + 2) ∣ 2 ^ a := two_pow_dvd_iff_le.mpr (by omega)
              have d8 : 2 ^ (u₁ + 2) ∣ 2 ^ (u₁ + 1) := by
                rw [← Nat.sub_sub_self hle_u1]; exact Nat.dvd_sub' d7 d6
              have := two_pow_dvd_iff_le.mp d8; omega
            · have d1 : 2 ^ (i + 1) ∣ 2 ^ (u₁ + 1) := two_pow_dvd_iff_le.mpr (by omega)
              have d2 : 2 ^ (i + 1) ∣ 2 ^ a := two_pow_dvd_iff_le.mpr (by omega)
              have d3 : 2 ^ (i + 1) ∣ 2 ^ b := two_pow_dvd_iff_le.mpr (by omega)
              have d4 : 2 ^ (i + 1) ∣ 2 ^ i + (2 ^ j + 2 ^ k) := by
                rw [← add_assoc, ← hsum]; exact dvd_add (Nat.dvd_sub' d2 d1) d3
              have d5 : 2 ^ (i + 1) ∣ 2 ^ j := two_pow_dvd_iff_le.mpr (by omega)
              have d6 : 2 ^ (i + 1) ∣ 2 ^ k := two_pow_dvd_iff_le.mpr (by omega)
              have d7 : 2 ^ (i + 1) ∣ 2 ^ i := (Nat.dvd_add_left (dvd_add d5 d6)).mp d4
              have := two_pow_dvd_iff_le.mp d7; omega
          have hsum' : (2 ^ a - 2 ^ i) + 2 ^ b = 2 ^ i + 2 ^ j + 2 ^ k := by
            rwa [hui] at hsum
          have hdiv : (2 ^ (a - i) - 1) + 2 ^ (b - i) = 1 + 2 ^ (j - i) + 2 ^ (k - i) := by
            have hmul : 2 ^ i * ((2 ^ (a - i) - 1) + 2 ^ (b - i)) =
                2 ^ i * (1 + 2 ^ (j - i) + 2 ^ (k - i)) := by
              rw [mul_add, Nat.mul_sub_left_distrib, mul_add, mul_add, mul_one,
                ← pow_add, ← pow_add, ← pow_add, ← pow_add,
                Nat.add_sub_of_le (by omega : i ≤ a), Nat.add_sub_of_le (by omega : i ≤ b),
                Nat.add_sub_of_le (by omega : i ≤ j), Nat.add_sub_of_le (by omega : i ≤ k)]
              exact hsum'
            exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hmul
          by_cases ha_eq : a = i + 1
          · have hb_eq : 2 ^ b = 2 ^ j + 2 ^ k := by
              have h1 : 2 ^ a - 2 ^ i = 2 ^ i := by rw [ha_eq, pow_succ]; omega
              rw [h1] at hsum'; omega
            by_cases hjk_eq : j = k
            · have hb' : b = j + 1 := by
                rw [← hjk_eq] at hb_eq
                have h2 : 2 ^ b = 2 ^ (j + 1) := by rw [pow_succ]; omega
                exact Nat.pow_right_injective (by decide : 1 < 2) h2
              exact ⟨hjk_eq, by omega, by omega, ha_eq, hb'⟩
            · exfalso
              exact two_pow_ne_sum_two_pow (by omega : j < k) hb_eq
          · exfalso
            have h4a : 4 ∣ 2 ^ (a - i) := by
              have : 2 ^ 2 ∣ 2 ^ (a - i) := two_pow_dvd_iff_le.mpr (by omega)
              simpa using this
            have h4b : 4 ∣ 2 ^ (b - i) := by
              have : 2 ^ 2 ∣ 2 ^ (b - i) := two_pow_dvd_iff_le.mpr (by omega)
              simpa using this
            have h4j : 4 ∣ 2 ^ (j - i) := by
              have : 2 ^ 2 ∣ 2 ^ (j - i) := two_pow_dvd_iff_le.mpr (by omega)
              simpa using this
            have h4k : 4 ∣ 2 ^ (k - i) := by
              have : 2 ^ 2 ∣ 2 ^ (k - i) := two_pow_dvd_iff_le.mpr (by omega)
              simpa using this
            rcases h4a with ⟨ka, hka⟩
            rcases h4b with ⟨kb, hkb⟩
            rcases h4j with ⟨kj, hkj⟩
            rcases h4k with ⟨kk, hkk⟩
            omega
    rcases le_total v₁ v₂ with h12 | h21
    · rcases hcase hv1 hv2 h12 hdeg with ⟨hjk_eq, hi0, hu1, ha, hb⟩
      refine ⟨hjk_eq, Or.inl ⟨hi0, ?_⟩⟩
      have hn1 : n₁ = ⟨2, by decide⟩ := Subtype.ext (by change (n₁ : ℕ) = 2; omega)
      have hn2 : n₂ = ⟨j + 2 - i, by omega⟩ := Subtype.ext (by change (n₂ : ℕ) = j + 2 - i; omega)
      exact congrArg₂ (fun x y => s(x, y)) (Prod.ext hn1 hu1) (Prod.ext hn2 hu1)
    · rcases hcase hv2 hv1 h21 (by omega) with ⟨hjk_eq, hi0, hu1, ha, hb⟩
      refine ⟨hjk_eq, Or.inl ⟨hi0, ?_⟩⟩
      have hn2 : n₂ = ⟨2, by decide⟩ := Subtype.ext (by change (n₂ : ℕ) = 2; omega)
      have hn1 : n₁ = ⟨j + 2 - i, by omega⟩ := Subtype.ext (by change (n₁ : ℕ) = j + 2 - i; omega)
      rw [Sym2.eq_swap]
      exact congrArg₂ (fun x y => s(x, y)) (Prod.ext hn2 hu1) (Prod.ext hn1 hu1)
  · have hlt : u₁ < u₂ := lt_of_le_of_ne hle hu
    have hu1_eq : u₁ = i := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have d1 : 2 ^ (u₁ + 1) ∣ 2 ^ i := two_pow_dvd_iff_le.mpr (by omega)
        have d2 : 2 ^ (u₁ + 1) ∣ 2 ^ j := two_pow_dvd_iff_le.mpr (by omega)
        have d3 : 2 ^ (u₁ + 1) ∣ 2 ^ k := two_pow_dvd_iff_le.mpr (by omega)
        have d4 : 2 ^ (u₁ + 1) ∣ (2 ^ v₁ - 2 ^ u₁) + (2 ^ v₂ - 2 ^ u₂) := by
          rw [hdeg]; exact dvd_add (dvd_add d1 d2) d3
        have d5 : 2 ^ (u₁ + 1) ∣ 2 ^ v₂ - 2 ^ u₂ :=
          Nat.dvd_sub' (two_pow_dvd_iff_le.mpr (by omega)) (two_pow_dvd_iff_le.mpr (by omega))
        have d6 : 2 ^ (u₁ + 1) ∣ 2 ^ v₁ - 2 ^ u₁ := (Nat.dvd_add_left d5).mp d4
        have d7 : 2 ^ (u₁ + 1) ∣ 2 ^ v₁ := two_pow_dvd_iff_le.mpr (by omega)
        have d8 : 2 ^ (u₁ + 1) ∣ 2 ^ u₁ := by
          rw [← Nat.sub_sub_self hle1]; exact Nat.dvd_sub' d7 d6
        have := two_pow_dvd_iff_le.mp d8; omega
      · have d1 : 2 ^ (i + 1) ∣ 2 ^ v₁ - 2 ^ u₁ :=
          Nat.dvd_sub' (two_pow_dvd_iff_le.mpr (by omega)) (two_pow_dvd_iff_le.mpr (by omega))
        have d2 : 2 ^ (i + 1) ∣ 2 ^ v₂ - 2 ^ u₂ :=
          Nat.dvd_sub' (two_pow_dvd_iff_le.mpr (by omega)) (two_pow_dvd_iff_le.mpr (by omega))
        have d3 : 2 ^ (i + 1) ∣ 2 ^ i + (2 ^ j + 2 ^ k) := by
          rw [← add_assoc, ← hdeg]; exact dvd_add d1 d2
        have d4 : 2 ^ (i + 1) ∣ 2 ^ j := two_pow_dvd_iff_le.mpr (by omega)
        have d5 : 2 ^ (i + 1) ∣ 2 ^ k := two_pow_dvd_iff_le.mpr (by omega)
        have d6 : 2 ^ (i + 1) ∣ 2 ^ i := (Nat.dvd_add_left (dvd_add d4 d5)).mp d3
        have := two_pow_dvd_iff_le.mp d6; omega
    subst hu1_eq
    by_cases hv1_eq : v₁ = i + 1
    · exfalso
      have h1 : 2 ^ v₁ - 2 ^ i = 2 ^ i := by rw [hv1_eq, pow_succ]; omega
      have h2 : 2 ^ v₂ - 2 ^ u₂ = 2 ^ j + 2 ^ k := by omega
      by_cases hjk_eq : j = k
      · rw [← hjk_eq] at h2
        have h3 : 2 ^ v₂ - 2 ^ u₂ = 2 ^ (j + 2) - 2 ^ (j + 1) := by
          rw [pow_succ (2 : ℕ) (j + 1), pow_succ (2 : ℕ) j]; omega
        rcases two_pow_val_eq hv2 (by omega : j + 1 < j + 2) h3 with ⟨hu2', hv2'⟩
        have hw1 : mayGenWeight (n₁, i) = 1 := by
          dsimp only [mayGenWeight]; omega
        have hw2 : mayGenWeight (n₂, u₂) = 1 := by
          dsimp only [mayGenWeight]; omega
        omega
      · exact two_pow_sub_ne_sum_gap hv2 (by omega : j + 2 ≤ k) h2
    · have hdiv : (2 ^ (v₁ - i) - 1) + (2 ^ (v₂ - i) - 2 ^ (u₂ - i)) =
          1 + 2 ^ (j - i) + 2 ^ (k - i) := by
        have hmul : 2 ^ i * ((2 ^ (v₁ - i) - 1) + (2 ^ (v₂ - i) - 2 ^ (u₂ - i))) =
            2 ^ i * (1 + 2 ^ (j - i) + 2 ^ (k - i)) := by
          rw [mul_add, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_add, mul_add,
            mul_one, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
            Nat.add_sub_of_le (by omega : i ≤ v₁), Nat.add_sub_of_le (by omega : i ≤ v₂),
            Nat.add_sub_of_le (by omega : i ≤ u₂), Nat.add_sub_of_le (by omega : i ≤ j),
            Nat.add_sub_of_le (by omega : i ≤ k)]
          exact hdeg
        exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hmul
      have hu2_eq : u₂ = i + 1 := by
        by_contra hne
        have h4v1 : 4 ∣ 2 ^ (v₁ - i) := by
          have : 2 ^ 2 ∣ 2 ^ (v₁ - i) := two_pow_dvd_iff_le.mpr (by omega)
          simpa using this
        have h4v2 : 4 ∣ 2 ^ (v₂ - i) := by
          have : 2 ^ 2 ∣ 2 ^ (v₂ - i) := two_pow_dvd_iff_le.mpr (by omega)
          simpa using this
        have h4u2 : 4 ∣ 2 ^ (u₂ - i) := by
          have : 2 ^ 2 ∣ 2 ^ (u₂ - i) := two_pow_dvd_iff_le.mpr (by omega)
          simpa using this
        have h4j : 4 ∣ 2 ^ (j - i) := by
          have : 2 ^ 2 ∣ 2 ^ (j - i) := two_pow_dvd_iff_le.mpr (by omega)
          simpa using this
        have h4k : 4 ∣ 2 ^ (k - i) := by
          have : 2 ^ 2 ∣ 2 ^ (k - i) := two_pow_dvd_iff_le.mpr (by omega)
          simpa using this
        rcases h4v1 with ⟨kv1, hkv1⟩
        rcases h4v2 with ⟨kv2, hkv2⟩
        rcases h4u2 with ⟨ku2, hku2⟩
        rcases h4j with ⟨kj, hkj⟩
        rcases h4k with ⟨kk, hkk⟩
        have hle' : 2 ^ (u₂ - i) ≤ 2 ^ (v₂ - i) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      subst hu2_eq
      have hsum : 2 ^ v₁ + 2 ^ v₂ = 2 ^ (i + 2) + 2 ^ j + 2 ^ k := by
        have hpow2 : 2 ^ (i + 2) = 4 * 2 ^ i := by rw [pow_add]; ring
        have hpow1 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
        omega
      rcases two_pow_sum_eq_triple ht hjk_le hsum with ⟨hjk_eq, ⟨hv1', hv2'⟩ | ⟨hv1', hv2'⟩⟩
      · refine ⟨hjk_eq, Or.inr (Or.inl ?_)⟩
        have hn1 : n₁ = ⟨2, by decide⟩ := Subtype.ext (by change (n₁ : ℕ) = 2; omega)
        have hn2 : n₂ = ⟨j - i, by omega⟩ := Subtype.ext (by change (n₂ : ℕ) = j - i; omega)
        exact congrArg₂ (fun x y => s(x, y)) (Prod.ext hn1 rfl) (Prod.ext hn2 rfl)
      · refine ⟨hjk_eq, Or.inr (Or.inr ?_)⟩
        have hn1 : n₁ = ⟨j + 1 - i, by omega⟩ := Subtype.ext (by change (n₁ : ℕ) = j + 1 - i; omega)
        have hn2 : n₂ = (1 : ℕ+) := Subtype.ext (by change (n₂ : ℕ) = 1; omega)
        exact congrArg₂ (fun x y => s(x, y)) (Prod.ext hn1 rfl) (Prod.ext hn2 rfl)

private lemma classify_pair_of_deg {q : Sym2 MayGen} {t : TripleIdx}
    (ht : t.1.1 + 3 ≤ t.1.2.1)
    (hw : 5 ≤ mayWeightPair q)
    (hd : mayDegPair q = tripleWeight t) :
    t.1.2.1 = t.1.2.2 ∧
      ((0 < t.1.1 ∧
          q = s((⟨2, by decide⟩, t.1.1 - 1),
                (⟨t.1.2.1 + 2 - t.1.1, by omega⟩, t.1.1 - 1))) ∨
       q = s((⟨2, by decide⟩, t.1.1),
             (⟨t.1.2.1 - t.1.1, by omega⟩, t.1.1 + 1)) ∨
       q = s((⟨t.1.2.1 + 1 - t.1.1, by omega⟩, t.1.1),
             ((1 : ℕ+), t.1.1 + 1))) := by
  induction q using Sym2.ind with
  | _ g₁ g₂ =>
    rcases le_total g₁.2 g₂.2 with h12 | h21
    · exact classify_ordered_pair ht h12 hw hd
    · have hw' : 5 ≤ mayGenWeight g₂ + mayGenWeight g₁ := by
        simpa [mayWeightPair, add_comm] using hw
      have hd' : mayGenDeg g₂ + mayGenDeg g₁ = tripleWeight t := by
        simpa [mayDegPair, add_comm] using hd
      rw [Sym2.eq_swap]
      exact classify_ordered_pair ht h21 hw' hd'

/-! ### Explicit test-triple evaluations of `mayD1_2` on `q₀, q₁, q₂` -/

private lemma mayD1GenMs_eval_unique {n r a₀ : ℕ} (hn : 0 < n)
    (ha₀ : 0 < a₀ ∧ a₀ < n) :
    mayD1GenMs (⟨n, hn⟩, r)
      ({(⟨a₀, ha₀.1⟩, n - a₀ + r), (⟨n - a₀, Nat.sub_pos_of_lt ha₀.2⟩, r)} : Multiset MayGen) =
      (1 : ZMod 2) := by
  rw [mayD1GenMs_apply]
  simp only [PNat.mk_coe]
  have hmem : a₀ ∈ Finset.Ioo 0 n := Finset.mem_Ioo.mpr ha₀
  rw [Finset.sum_eq_single a₀]
  · rw [dif_pos ha₀, if_pos rfl]
  · intro a ha hne
    have ha' : 0 < a ∧ a < n := Finset.mem_Ioo.mp ha
    rw [dif_pos ha', if_neg]
    intro heq
    have hmem2 : (⟨n - a, Nat.sub_pos_of_lt ha'.2⟩, r) ∈
        ({(⟨a₀, ha₀.1⟩, n - a₀ + r),
          (⟨n - a₀, Nat.sub_pos_of_lt ha₀.2⟩, r)} : Multiset MayGen) := by
      rw [← heq]; simp
    simp at hmem2
    rcases hmem2 with ⟨_, hr⟩ | hn_eq
    · omega
    · have := congrArg PNat.val hn_eq; simp at this; omega
  · intro hnot; exact absurd hmem hnot

private lemma eval_q0_at_T0 {i j : ℕ} (hij : i + 3 ≤ j) (hi : 0 < i) :
    let q0 : Sym2 MayGen :=
      s((⟨2, by decide⟩, i - 1), (⟨j + 2 - i, by omega⟩, i - 1))
    let T0 : Multiset MayGen :=
      {(⟨2, by decide⟩, i - 1), (⟨3, by decide⟩, i - 1), (⟨j - 1 - i, by omega⟩, i + 2)}
    mayD1_2 (Finsupp.single q0 (1 : ZMod 2)) T0 = (1 : ZMod 2) := by
  intro q0 T0
  rw [mayD1_2_single, Finsupp.add_apply, mapDomain_cons_apply, mapDomain_cons_apply]
  have hnot : (⟨j + 2 - i, by omega⟩, i - 1) ∉ T0 := by
    intro h
    simp [T0] at h
    rcases h with h1 | h1 | ⟨h1, h2⟩
    · have := congrArg PNat.val h1; simp at this; omega
    · have := congrArg PNat.val h1; simp at this; omega
    · omega
  have hmem : (⟨2, by decide⟩, i - 1) ∈ T0 := by simp [T0]
  rw [if_neg hnot, if_pos hmem, zero_add]
  have herase : T0.erase (⟨2, by decide⟩, i - 1) =
      ({(⟨j - 1 - i, by omega⟩, (j + 2 - i) - (j - 1 - i) + (i - 1)),
        (⟨(j + 2 - i) - (j - 1 - i), by omega⟩, i - 1)} : Multiset MayGen) := by
    have h1 : T0.erase (⟨2, by decide⟩, i - 1) =
        ({(⟨3, by decide⟩, i - 1), (⟨j - 1 - i, by omega⟩, i + 2)} : Multiset MayGen) := by
      simp [T0]
    rw [h1]
    have heq1 : (⟨j - 1 - i, by omega⟩, (j + 2 - i) - (j - 1 - i) + (i - 1)) =
        ((⟨j - 1 - i, by omega⟩, i + 2) : MayGen) := by
      apply Prod.ext
      · exact Subtype.ext rfl
      · omega
    have heq2 : (⟨(j + 2 - i) - (j - 1 - i), by omega⟩, i - 1) =
        ((⟨3, by decide⟩, i - 1) : MayGen) := by
      apply Prod.ext
      · exact Subtype.ext (by simp only [PNat.mk_coe]; omega)
      · rfl
    rw [heq1, heq2, Multiset.pair_comm]
  rw [herase]
  exact mayD1GenMs_eval_unique (by omega) (by omega)

private lemma eval_q1_at_T1 {i j : ℕ} (hij : i + 3 ≤ j) :
    let q1 : Sym2 MayGen :=
      s((⟨2, by decide⟩, i), (⟨j - i, by omega⟩, i + 1))
    let T1 : Multiset MayGen :=
      {(⟨2, by decide⟩, i), (⟨2, by decide⟩, i + 1), (⟨j - 2 - i, by omega⟩, i + 3)}
    mayD1_2 (Finsupp.single q1 (1 : ZMod 2)) T1 = (1 : ZMod 2) := by
  intro q1 T1
  rw [mayD1_2_single, Finsupp.add_apply, mapDomain_cons_apply, mapDomain_cons_apply]
  have hnot : (⟨j - i, by omega⟩, i + 1) ∉ T1 := by
    intro h
    simp [T1] at h
    have hval := congrArg PNat.val h
    simp at hval
    omega
  have hmem : (⟨2, by decide⟩, i) ∈ T1 := by simp [T1]
  rw [if_neg hnot, if_pos hmem, zero_add]
  have herase : T1.erase (⟨2, by decide⟩, i) =
      ({(⟨j - 2 - i, by omega⟩, (j - i) - (j - 2 - i) + (i + 1)),
        (⟨(j - i) - (j - 2 - i), by omega⟩, i + 1)} : Multiset MayGen) := by
    have h1 : T1.erase (⟨2, by decide⟩, i) =
        ({(⟨2, by decide⟩, i + 1), (⟨j - 2 - i, by omega⟩, i + 3)} : Multiset MayGen) := by
      simp [T1]
    rw [h1]
    have heq1 : (⟨j - 2 - i, by omega⟩, (j - i) - (j - 2 - i) + (i + 1)) =
        ((⟨j - 2 - i, by omega⟩, i + 3) : MayGen) := by
      apply Prod.ext
      · exact Subtype.ext rfl
      · omega
    have heq2 : (⟨(j - i) - (j - 2 - i), by omega⟩, i + 1) =
        ((⟨2, by decide⟩, i + 1) : MayGen) := by
      apply Prod.ext
      · exact Subtype.ext (by simp only [PNat.mk_coe]; omega)
      · rfl
    rw [heq1, heq2, Multiset.pair_comm]
  rw [herase]
  exact mayD1GenMs_eval_unique (by omega) (by omega)

private lemma eval_q2_at_T1 {i j : ℕ} (hij : i + 3 ≤ j) :
    let q2 : Sym2 MayGen :=
      s((⟨j + 1 - i, by omega⟩, i), ((1 : ℕ+), i + 1))
    let T1 : Multiset MayGen :=
      {(⟨2, by decide⟩, i), (⟨2, by decide⟩, i + 1), (⟨j - 2 - i, by omega⟩, i + 3)}
    mayD1_2 (Finsupp.single q2 (1 : ZMod 2)) T1 = (0 : ZMod 2) := by
  intro q2 T1
  rw [mayD1_2_single, Finsupp.add_apply, mayD1GenMs_h1, Finsupp.mapDomain_zero,
    Finsupp.zero_apply, add_zero, mapDomain_cons_apply]
  have hnot : ((1 : ℕ+), i + 1) ∉ T1 := by
    intro h
    simp [T1] at h
  rw [if_neg hnot]

private lemma eval_q2_at_T2 {i j : ℕ} (hij : i + 3 ≤ j) :
    let q2 : Sym2 MayGen :=
      s((⟨j + 1 - i, by omega⟩, i), ((1 : ℕ+), i + 1))
    let T2 : Multiset MayGen :=
      {((1 : ℕ+), i + 1), (⟨3, by decide⟩, i), (⟨j - 2 - i, by omega⟩, i + 3)}
    mayD1_2 (Finsupp.single q2 (1 : ZMod 2)) T2 = (1 : ZMod 2) := by
  intro q2 T2
  rw [mayD1_2_single, Finsupp.add_apply, mayD1GenMs_h1, Finsupp.mapDomain_zero,
    Finsupp.zero_apply, add_zero, mapDomain_cons_apply]
  have hmem : ((1 : ℕ+), i + 1) ∈ T2 := by simp [T2]
  rw [if_pos hmem]
  have herase : T2.erase ((1 : ℕ+), i + 1) =
      ({(⟨j - 2 - i, by omega⟩, (j + 1 - i) - (j - 2 - i) + i),
        (⟨(j + 1 - i) - (j - 2 - i), by omega⟩, i)} : Multiset MayGen) := by
    have h1 : T2.erase ((1 : ℕ+), i + 1) =
        ({(⟨3, by decide⟩, i), (⟨j - 2 - i, by omega⟩, i + 3)} : Multiset MayGen) := by
      simp [T2]
    rw [h1]
    have heq1 : (⟨j - 2 - i, by omega⟩, (j + 1 - i) - (j - 2 - i) + i) =
        ((⟨j - 2 - i, by omega⟩, i + 3) : MayGen) := by
      apply Prod.ext
      · exact Subtype.ext rfl
      · omega
    have heq2 : (⟨(j + 1 - i) - (j - 2 - i), by omega⟩, i) =
        ((⟨3, by decide⟩, i) : MayGen) := by
      apply Prod.ext
      · exact Subtype.ext (by simp only [PNat.mk_coe]; omega)
      · rfl
    rw [heq1, heq2, Multiset.pair_comm]
  rw [herase]
  exact mayD1GenMs_eval_unique (by omega) (by omega)

private theorem exact_at_weight_ge5_aux
    (t : TripleIdx) (ht : t.1.1 + 3 ≤ t.1.2.1)
    (p : ℕ) (hp : 5 ≤ p)
    (z : MayE1_2)
    (hz : ∀ q ∈ z.support, mayWeightPair q = p ∧ mayDegPair q = tripleWeight t)
    (hdz : mayD1_2 z = 0) :
    ∃ u : MayE1_1,
      (∀ g ∈ u.support, mayGenWeight g = p + 1 ∧ mayGenDeg g = tripleWeight t) ∧
      mayD1_1_sym2 u = z := by
  refine ⟨0, by simp, ?_⟩
  rw [map_zero]
  symm
  by_cases hz0 : z = 0
  · exact hz0
  · exfalso
    obtain ⟨q_any, hq_any⟩ := Finsupp.support_nonempty_iff.mpr hz0
    have hcls_any := classify_pair_of_deg ht (by rw [(hz q_any hq_any).1]; exact hp)
      (hz q_any hq_any).2
    let q0 : Sym2 MayGen :=
      s((⟨2, by decide⟩, t.1.1 - 1), (⟨t.1.2.1 + 2 - t.1.1, by omega⟩, t.1.1 - 1))
    let q1 : Sym2 MayGen :=
      s((⟨2, by decide⟩, t.1.1), (⟨t.1.2.1 - t.1.1, by omega⟩, t.1.1 + 1))
    let q2 : Sym2 MayGen :=
      s((⟨t.1.2.1 + 1 - t.1.1, by omega⟩, t.1.1), ((1 : ℕ+), t.1.1 + 1))
    have hq0_wt : mayWeightPair q0 = 2 * (t.1.2.1 - t.1.1) + 6 := by
      simp only [q0, mayWeightPair, Sym2.lift_mk, mayGenWeight, PNat.mk_coe]; omega
    have hq1_wt : mayWeightPair q1 = 2 * (t.1.2.1 - t.1.1) + 2 := by
      simp only [q1, mayWeightPair, Sym2.lift_mk, mayGenWeight, PNat.mk_coe]; omega
    have hq2_wt : mayWeightPair q2 = 2 * (t.1.2.1 - t.1.1) + 2 := by
      simp only [q2, mayWeightPair, Sym2.lift_mk, mayGenWeight, PNat.mk_coe, PNat.val_ofNat]; omega
    rcases hcls_any.2 with ⟨hi0, hq0_eq⟩ | hq1_eq | hq2_eq
    · have hp_eq : p = 2 * (t.1.2.1 - t.1.1) + 6 := by
        rw [← (hz q_any hq_any).1, hq0_eq, hq0_wt]
      have hsub : z.support ⊆ {q0} := by
        intro q hq
        have hcls := classify_pair_of_deg ht (by rw [(hz q hq).1]; exact hp) (hz q hq).2
        rcases hcls.2 with ⟨_, h0⟩ | h1 | h2
        · exact Finset.mem_singleton.mpr h0
        · have := (hz q hq).1; rw [h1, hq1_wt] at this; omega
        · have := (hz q hq).1; rw [h2, hq2_wt] at this; omega
      let T0 : Multiset MayGen :=
        {(⟨2, by decide⟩, t.1.1 - 1), (⟨3, by decide⟩, t.1.1 - 1),
         (⟨t.1.2.1 - 1 - t.1.1, by omega⟩, t.1.1 + 2)}
      have heval : mayD1_2 z T0 = z q0 := by
        rw [mayD1_2_apply, Finsupp.sum]
        rw [Finset.sum_subset hsub (fun x _ hx => by
          have : z x = 0 := Finsupp.not_mem_support_iff.mp hx
          simp [this])]
        rw [Finset.sum_singleton, eval_q0_at_T0 ht hi0, mul_one]
      have hzq0 : z q0 = 0 := by rw [← heval, hdz, Finsupp.zero_apply]
      have : z q_any = 0 := by rw [hq0_eq]; exact hzq0
      exact Finsupp.mem_support_iff.mp hq_any this
    · have hp_eq : p = 2 * (t.1.2.1 - t.1.1) + 2 := by
        rw [← (hz q_any hq_any).1, hq1_eq, hq1_wt]
      have hsub : z.support ⊆ {q1, q2} := by
        intro q hq
        have hcls := classify_pair_of_deg ht (by rw [(hz q hq).1]; exact hp) (hz q hq).2
        rcases hcls.2 with ⟨_, h0⟩ | h1 | h2
        · have := (hz q hq).1; rw [h0, hq0_wt] at this; omega
        · exact Finset.mem_insert.mpr (Or.inl h1)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h2))
      have hne12 : q1 ≠ q2 := by
        intro h
        have hmem : ((1 : ℕ+), t.1.1 + 1) ∈ q1 := by rw [h]; exact Sym2.mem_mk_right _ _
        simp only [q1, Sym2.mem_iff, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · omega
        · have := congrArg PNat.val h1; simp at this; omega
      let T1 : Multiset MayGen :=
        {(⟨2, by decide⟩, t.1.1), (⟨2, by decide⟩, t.1.1 + 1),
         (⟨t.1.2.1 - 2 - t.1.1, by omega⟩, t.1.1 + 3)}
      have heval1 : mayD1_2 z T1 = z q1 := by
        rw [mayD1_2_apply, Finsupp.sum]
        rw [Finset.sum_subset hsub (fun x _ hx => by
          have : z x = 0 := Finsupp.not_mem_support_iff.mp hx
          simp [this])]
        rw [Finset.sum_pair hne12, eval_q1_at_T1 ht, eval_q2_at_T1 ht, mul_one, mul_zero, add_zero]
      have hzq1 : z q1 = 0 := by rw [← heval1, hdz, Finsupp.zero_apply]
      have : z q_any = 0 := by rw [hq1_eq]; exact hzq1
      exact Finsupp.mem_support_iff.mp hq_any this
    · have hp_eq : p = 2 * (t.1.2.1 - t.1.1) + 2 := by
        rw [← (hz q_any hq_any).1, hq2_eq, hq2_wt]
      have hsub : z.support ⊆ {q1, q2} := by
        intro q hq
        have hcls := classify_pair_of_deg ht (by rw [(hz q hq).1]; exact hp) (hz q hq).2
        rcases hcls.2 with ⟨_, h0⟩ | h1 | h2
        · have := (hz q hq).1; rw [h0, hq0_wt] at this; omega
        · exact Finset.mem_insert.mpr (Or.inl h1)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h2))
      have hne12 : q1 ≠ q2 := by
        intro h
        have hmem : ((1 : ℕ+), t.1.1 + 1) ∈ q1 := by rw [h]; exact Sym2.mem_mk_right _ _
        simp only [q1, Sym2.mem_iff, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · omega
        · have := congrArg PNat.val h1; simp at this; omega
      let T1 : Multiset MayGen :=
        {(⟨2, by decide⟩, t.1.1), (⟨2, by decide⟩, t.1.1 + 1),
         (⟨t.1.2.1 - 2 - t.1.1, by omega⟩, t.1.1 + 3)}
      have heval1 : mayD1_2 z T1 = z q1 := by
        rw [mayD1_2_apply, Finsupp.sum]
        rw [Finset.sum_subset hsub (fun x _ hx => by
          have : z x = 0 := Finsupp.not_mem_support_iff.mp hx
          simp [this])]
        rw [Finset.sum_pair hne12, eval_q1_at_T1 ht, eval_q2_at_T1 ht, mul_one, mul_zero, add_zero]
      have hzq1 : z q1 = 0 := by rw [← heval1, hdz, Finsupp.zero_apply]
      let T2 : Multiset MayGen :=
        {((1 : ℕ+), t.1.1 + 1), (⟨3, by decide⟩, t.1.1),
         (⟨t.1.2.1 - 2 - t.1.1, by omega⟩, t.1.1 + 3)}
      have heval2 : mayD1_2 z T2 = z q2 := by
        rw [mayD1_2_apply, Finsupp.sum]
        rw [Finset.sum_subset hsub (fun x _ hx => by
          have : z x = 0 := Finsupp.not_mem_support_iff.mp hx
          simp [this])]
        rw [Finset.sum_pair hne12, hzq1, zero_mul, zero_add, eval_q2_at_T2 ht, mul_one]
      have hzq2 : z q2 = 0 := by rw [← heval2, hdz, Finsupp.zero_apply]
      have : z q_any = 0 := by rw [hq2_eq]; exact hzq2
      exact Finsupp.mem_support_iff.mp hq_any this

/-- Formal proof of `MayE2VanishingBundle` (`M2E3C2`). -/
theorem bundle : MayE2VanishingBundle where
  not_mem_range_weight4 := not_mem_range_weight4_aux
  exact_at_weight_ge5 := exact_at_weight_ge5_aux

end HopfInvariantOne.Impl.ExtCobar.MayE2Vanishing.Main
