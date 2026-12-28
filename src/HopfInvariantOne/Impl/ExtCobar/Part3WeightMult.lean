import HopfInvariantOne.Specs.TripleIndex

/-!
# Degree Bookkeeping for Surviving Triple Products (`M2E6`)

Proves that among admissible triples `t = (i, j, k)` (`TripleIdx`), at most two
share the same internal weight `tripleWeight t = 2^i + 2^j + 2^k`.

## Proof Outline
Every admissible triple falls into one of four disjoint structural forms:
1. `i < j < k`: `tripleWeight = 2^i + 2^j + 2^k` (three distinct powers of 2).
2. `i = j = k`: `tripleWeight = 2^i + 2^(i+1)` (two adjacent powers of 2).
3. `i = j < k`: admissibility (`k ≠ j + 1` and `¬(j = i ∧ k = i + 2)`) forces
   `k ≥ i + 3`, so `tripleWeight = 2^(i+1) + 2^k` with `(i+1) + 2 ≤ k`.
4. `i < j = k`: admissibility (`j ≠ i + 1`) forces `j ≥ i + 2`, so
   `tripleWeight = 2^i + 2^(j+1)` with `i + 3 ≤ j + 1`.

By uniqueness of binary expansions (proved via 2-adic divisibility), forms (1), (2),
and (3) are pairwise disjoint in weight and each is injective on its parameters,
while form (4) is also injective on its parameters. Hence the boolean tag
`isTwoHigh t := decide (t.1.1 < t.1.2.1 ∧ t.1.2.1 = t.1.2.2)` together with
`tripleWeight t` uniquely determines `t`, so among any three equal-weight triples
at least two must coincide.
-/

namespace HopfInvariantOne.Impl.ExtCobar.Part3WeightMult

open HopfInvariantOne.Specs.TripleIndex

private lemma two_pow_dvd_of_le {m n : ℕ} (h : m ≤ n) : 2 ^ m ∣ 2 ^ n :=
  Nat.pow_dvd_pow 2 h

private lemma not_two_pow_succ_dvd_self (a : ℕ) : ¬ (2 ^ (a + 1) ∣ 2 ^ a) := by
  intro h
  have hle : 2 ^ (a + 1) ≤ 2 ^ a := Nat.le_of_dvd (Nat.two_pow_pos a) h
  have hlt : 2 ^ a < 2 ^ (a + 1) := by
    rw [Nat.pow_succ]
    have hp : 0 < 2 ^ a := Nat.two_pow_pos a
    omega
  omega

private lemma eq_of_two_pow_add_eq {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (heq : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : a = c ∧ b = d := by
  have hac : a = c := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 2 ^ (a + 1) ∣ 2 ^ b := two_pow_dvd_of_le (by omega)
      have h2 : 2 ^ (a + 1) ∣ 2 ^ c := two_pow_dvd_of_le (by omega)
      have h3 : 2 ^ (a + 1) ∣ 2 ^ d := two_pow_dvd_of_le (by omega)
      have hsum : 2 ^ (a + 1) ∣ 2 ^ a + 2 ^ b := heq ▸ Nat.dvd_add h2 h3
      exact not_two_pow_succ_dvd_self a ((Nat.dvd_add_left h1).mp hsum)
    · have h1 : 2 ^ (c + 1) ∣ 2 ^ d := two_pow_dvd_of_le (by omega)
      have h2 : 2 ^ (c + 1) ∣ 2 ^ a := two_pow_dvd_of_le (by omega)
      have h3 : 2 ^ (c + 1) ∣ 2 ^ b := two_pow_dvd_of_le (by omega)
      have hsum : 2 ^ (c + 1) ∣ 2 ^ c + 2 ^ d := heq.symm ▸ Nat.dvd_add h2 h3
      exact not_two_pow_succ_dvd_self c ((Nat.dvd_add_left h1).mp hsum)
  subst hac
  have hbd_pow : 2 ^ b = 2 ^ d := by omega
  have hbd : b = d := Nat.pow_right_injective (by decide : 1 < 2) hbd_pow
  exact ⟨rfl, hbd⟩

private lemma two_pow_triple_ne_pair {i j k a b : ℕ}
    (hij : i < j) (hjk : j < k) (hab : a < b) :
    2 ^ i + 2 ^ j + 2 ^ k ≠ 2 ^ a + 2 ^ b := by
  intro heq
  have hia : i = a := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj : 2 ^ (i + 1) ∣ 2 ^ j := two_pow_dvd_of_le (by omega)
      have hk : 2 ^ (i + 1) ∣ 2 ^ k := two_pow_dvd_of_le (by omega)
      have ha : 2 ^ (i + 1) ∣ 2 ^ a := two_pow_dvd_of_le (by omega)
      have hb : 2 ^ (i + 1) ∣ 2 ^ b := two_pow_dvd_of_le (by omega)
      have hsum : 2 ^ (i + 1) ∣ 2 ^ i + (2 ^ j + 2 ^ k) := by
        rw [← Nat.add_assoc, heq]
        exact Nat.dvd_add ha hb
      exact not_two_pow_succ_dvd_self i ((Nat.dvd_add_left (Nat.dvd_add hj hk)).mp hsum)
    · have hi : 2 ^ (a + 1) ∣ 2 ^ i := two_pow_dvd_of_le (by omega)
      have hj : 2 ^ (a + 1) ∣ 2 ^ j := two_pow_dvd_of_le (by omega)
      have hk : 2 ^ (a + 1) ∣ 2 ^ k := two_pow_dvd_of_le (by omega)
      have hb : 2 ^ (a + 1) ∣ 2 ^ b := two_pow_dvd_of_le (by omega)
      have hsum : 2 ^ (a + 1) ∣ 2 ^ a + 2 ^ b := heq.symm ▸ Nat.dvd_add (Nat.dvd_add hi hj) hk
      exact not_two_pow_succ_dvd_self a ((Nat.dvd_add_left hb).mp hsum)
  subst hia
  have hrem : 2 ^ j + 2 ^ k = 2 ^ b := by omega
  rcases lt_or_ge j b with hjb | hbj
  · have hk : 2 ^ (j + 1) ∣ 2 ^ k := two_pow_dvd_of_le (by omega)
    have hb : 2 ^ (j + 1) ∣ 2 ^ b := two_pow_dvd_of_le (by omega)
    have hsum : 2 ^ (j + 1) ∣ 2 ^ j + 2 ^ k := hrem ▸ hb
    exact not_two_pow_succ_dvd_self j ((Nat.dvd_add_left hk).mp hsum)
  · have hle : 2 ^ b ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hbj
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    omega

private lemma eq_of_two_pow_triple_eq {i j k i' j' k' : ℕ}
    (hij : i < j) (hjk : j < k) (hij' : i' < j') (hjk' : j' < k')
    (heq : 2 ^ i + 2 ^ j + 2 ^ k = 2 ^ i' + 2 ^ j' + 2 ^ k') :
    i = i' ∧ j = j' ∧ k = k' := by
  have hii' : i = i' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj : 2 ^ (i + 1) ∣ 2 ^ j := two_pow_dvd_of_le (by omega)
      have hk : 2 ^ (i + 1) ∣ 2 ^ k := two_pow_dvd_of_le (by omega)
      have hi' : 2 ^ (i + 1) ∣ 2 ^ i' := two_pow_dvd_of_le (by omega)
      have hj' : 2 ^ (i + 1) ∣ 2 ^ j' := two_pow_dvd_of_le (by omega)
      have hk' : 2 ^ (i + 1) ∣ 2 ^ k' := two_pow_dvd_of_le (by omega)
      have hsum : 2 ^ (i + 1) ∣ 2 ^ i + (2 ^ j + 2 ^ k) := by
        rw [← Nat.add_assoc, heq]
        exact Nat.dvd_add (Nat.dvd_add hi' hj') hk'
      exact not_two_pow_succ_dvd_self i ((Nat.dvd_add_left (Nat.dvd_add hj hk)).mp hsum)
    · have hi : 2 ^ (i' + 1) ∣ 2 ^ i := two_pow_dvd_of_le (by omega)
      have hj : 2 ^ (i' + 1) ∣ 2 ^ j := two_pow_dvd_of_le (by omega)
      have hk : 2 ^ (i' + 1) ∣ 2 ^ k := two_pow_dvd_of_le (by omega)
      have hj' : 2 ^ (i' + 1) ∣ 2 ^ j' := two_pow_dvd_of_le (by omega)
      have hk' : 2 ^ (i' + 1) ∣ 2 ^ k' := two_pow_dvd_of_le (by omega)
      have hsum : 2 ^ (i' + 1) ∣ 2 ^ i' + (2 ^ j' + 2 ^ k') := by
        rw [← Nat.add_assoc, ← heq]
        exact Nat.dvd_add (Nat.dvd_add hi hj) hk
      exact not_two_pow_succ_dvd_self i' ((Nat.dvd_add_left (Nat.dvd_add hj' hk')).mp hsum)
  subst hii'
  have hrem : 2 ^ j + 2 ^ k = 2 ^ j' + 2 ^ k' := by omega
  obtain ⟨hjj', hkk'⟩ := eq_of_two_pow_add_eq hjk hjk' hrem
  exact ⟨rfl, hjj', hkk'⟩

private def isTwoHigh (t : TripleIdx) : Bool :=
  decide (t.1.1 < t.1.2.1 ∧ t.1.2.1 = t.1.2.2)

private lemma two_pow_add_self (a : ℕ) : 2 ^ a + 2 ^ a = 2 ^ (a + 1) := by
  rw [Nat.pow_succ]; omega

private lemma eq_of_weight_and_tag_eq {x y : TripleIdx}
    (hw : tripleWeight x = tripleWeight y)
    (ht : isTwoHigh x = isTwoHigh y) : x = y := by
  rcases x with ⟨⟨ix, jx, kx⟩, hx⟩
  rcases y with ⟨⟨iy, jy, ky⟩, hy⟩
  have hwx : 2 ^ ix + 2 ^ jx + 2 ^ kx = 2 ^ iy + 2 ^ jy + 2 ^ ky := hw
  rcases hx with ⟨hxij, hxjk, hxne1, hxne2, hxne3, hxne4⟩
  rcases hy with ⟨hyij, hyjk, hyne1, hyne2, hyne3, hyne4⟩
  dsimp only at hxij hxjk hxne1 hxne2 hxne3 hxne4 hyij hyjk hyne1 hyne2 hyne3 hyne4
  dsimp only [isTwoHigh] at ht
  by_cases hbx : ix < jx ∧ jx = kx
  · have hby : iy < jy ∧ jy = ky := by
      have h1 : decide (ix < jx ∧ jx = kx) = true := decide_eq_true hbx
      rw [h1] at ht
      exact of_decide_eq_true ht.symm
    rcases hbx with ⟨hxlt, hxeq⟩
    rcases hby with ⟨hylt, hyeq⟩
    subst hxeq; subst hyeq
    have heq : 2 ^ ix + 2 ^ (jx + 1) = 2 ^ iy + 2 ^ (jy + 1) := by
      have h1 := two_pow_add_self jx
      have h2 := two_pow_add_self jy
      omega
    obtain ⟨hi, hj⟩ := eq_of_two_pow_add_eq (by omega) (by omega) heq
    have hj' : jx = jy := by omega
    subst hi; subst hj'
    rfl
  · have hby : ¬ (iy < jy ∧ jy = ky) := by
      have h1 : decide (ix < jx ∧ jx = kx) = false := decide_eq_false hbx
      rw [h1] at ht
      exact of_decide_eq_false ht.symm
    have hcaseX : (ix < jx ∧ jx < kx) ∨ (ix = jx ∧ jx = kx) ∨ (ix = jx ∧ ix + 3 ≤ kx) := by
      by_cases hij : ix = jx
      · by_cases hjk : jx = kx
        · exact Or.inr (Or.inl ⟨hij, hjk⟩)
        · have hlt : jx < kx := lt_of_le_of_ne hxjk hjk
          have hge3 : ix + 3 ≤ kx := by
            have h1 : kx ≠ ix + 1 := by omega
            have h2 : kx ≠ ix + 2 := fun h => hxne3 ⟨hij.symm, h⟩
            omega
          exact Or.inr (Or.inr ⟨hij, hge3⟩)
      · have hlt : ix < jx := lt_of_le_of_ne hxij hij
        have hjk : jx < kx := lt_of_le_of_ne hxjk (fun h => hbx ⟨hlt, h⟩)
        exact Or.inl ⟨hlt, hjk⟩
    have hcaseY : (iy < jy ∧ jy < ky) ∨ (iy = jy ∧ jy = ky) ∨ (iy = jy ∧ iy + 3 ≤ ky) := by
      by_cases hij : iy = jy
      · by_cases hjk : jy = ky
        · exact Or.inr (Or.inl ⟨hij, hjk⟩)
        · have hlt : jy < ky := lt_of_le_of_ne hyjk hjk
          have hge3 : iy + 3 ≤ ky := by
            have h1 : ky ≠ iy + 1 := by omega
            have h2 : ky ≠ iy + 2 := fun h => hyne3 ⟨hij.symm, h⟩
            omega
          exact Or.inr (Or.inr ⟨hij, hge3⟩)
      · have hlt : iy < jy := lt_of_le_of_ne hyij hij
        have hjk : jy < ky := lt_of_le_of_ne hyjk (fun h => hby ⟨hlt, h⟩)
        exact Or.inl ⟨hlt, hjk⟩
    rcases hcaseX with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
    rcases hcaseY with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · obtain ⟨hi, hj, hk⟩ := eq_of_two_pow_triple_eq hx1 hx2 hy1 hy2 hwx
      subst hi; subst hj; subst hk; rfl
    · subst hy1; subst hy2
      have h1 := two_pow_add_self iy
      exfalso
      exact two_pow_triple_ne_pair hx1 hx2 (by omega : iy < iy + 1) (by omega)
    · subst hy1
      have h1 := two_pow_add_self iy
      exfalso
      exact two_pow_triple_ne_pair hx1 hx2 (by omega : iy + 1 < ky) (by omega)
    · subst hx1; subst hx2
      have h1 := two_pow_add_self ix
      exfalso
      exact two_pow_triple_ne_pair hy1 hy2 (by omega : ix < ix + 1) (by omega)
    · subst hx1; subst hx2; subst hy1; subst hy2
      have h1 := two_pow_add_self ix
      have h2 := two_pow_add_self iy
      obtain ⟨hi, _⟩ := eq_of_two_pow_add_eq (by omega : ix < ix + 1) (by omega : iy < iy + 1) (by omega)
      subst hi; rfl
    · subst hx1; subst hx2; subst hy1
      have h1 := two_pow_add_self ix
      have h2 := two_pow_add_self iy
      obtain ⟨hA, hB⟩ := eq_of_two_pow_add_eq (by omega : ix < ix + 1) (by omega : iy + 1 < ky) (by omega)
      omega
    · subst hx1
      have h1 := two_pow_add_self ix
      exfalso
      exact two_pow_triple_ne_pair hy1 hy2 (by omega : ix + 1 < kx) (by omega)
    · subst hx1; subst hy1; subst hy2
      have h1 := two_pow_add_self ix
      have h2 := two_pow_add_self iy
      obtain ⟨hA, hB⟩ := eq_of_two_pow_add_eq (by omega : ix + 1 < kx) (by omega : iy < iy + 1) (by omega)
      omega
    · subst hx1; subst hy1
      have h1 := two_pow_add_self ix
      have h2 := two_pow_add_self iy
      obtain ⟨hA, hB⟩ := eq_of_two_pow_add_eq (by omega : ix + 1 < kx) (by omega : iy + 1 < ky) (by omega)
      have hi : ix = iy := by omega
      subst hi; subst hB; rfl

/-- At most two admissible triples share the same internal weight `2^i + 2^j + 2^k`. -/
theorem theorem_weight_mult :
    ∀ s t u : TripleIdx, tripleWeight s = tripleWeight t →
      tripleWeight s = tripleWeight u → s = t ∨ s = u ∨ t = u := by
  intro s t u hst hsu
  have htu : tripleWeight t = tripleWeight u := hst.symm.trans hsu
  cases hs : isTwoHigh s <;> cases ht : isTwoHigh t <;> cases hu : isTwoHigh u
  · exact Or.inl (eq_of_weight_and_tag_eq hst (hs.trans ht.symm))
  · exact Or.inl (eq_of_weight_and_tag_eq hst (hs.trans ht.symm))
  · exact Or.inr (Or.inl (eq_of_weight_and_tag_eq hsu (hs.trans hu.symm)))
  · exact Or.inr (Or.inr (eq_of_weight_and_tag_eq htu (ht.trans hu.symm)))
  · exact Or.inr (Or.inr (eq_of_weight_and_tag_eq htu (ht.trans hu.symm)))
  · exact Or.inr (Or.inl (eq_of_weight_and_tag_eq hsu (hs.trans hu.symm)))
  · exact Or.inl (eq_of_weight_and_tag_eq hst (hs.trans ht.symm))
  · exact Or.inl (eq_of_weight_and_tag_eq hst (hs.trans ht.symm))

end HopfInvariantOne.Impl.ExtCobar.Part3WeightMult
