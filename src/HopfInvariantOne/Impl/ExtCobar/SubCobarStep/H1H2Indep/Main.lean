import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Specs.SubCobarStepQn
import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H1H2Indep.DegreeCoeff

/-!
# Inductive Step for `H¹` Spanning and `H²` Independence of `Q_{n+1}` (Card `M2E5C2`)

Proves `AdamsStepH1H2Indep` (Adams 1960, Lemma 2.5.3(iii)–(iv), pp. 46–47) using
the `ξ_{n+1}`-degree leading-term extraction developed in `DegreeCoeff.lean`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H1H2Indep

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams
open HopfInvariantOne.Specs.SubCobarStepQn

/-! ### Characteristic-2 Frobenius sum helper -/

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
    (x y : R) : ∀ k : ℕ, (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k)
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, pow_mul, add_pow_two_pow_zmod2 x y k, add_sq_zmod2, ← pow_mul, ← pow_mul]

private lemma sum_pow_two_pow_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R] {ι : Type*}
    (s : Finset ι) (f : ι → R) (k : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ k) = ∑ i ∈ s, (f i) ^ (2 ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [zero_pow (pow_ne_zero k (by decide : (2 : ℕ) ≠ 0))]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_two_pow_zmod2, ih]

private lemma add_self_zmod2_mod {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (z : M) :
    z + z = 0 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : ZMod 2) • z = 0 := by rw [h2z, zero_smul]
  rwa [two_smul] at h2

private lemma xi_pow_mem_milnorSubalg {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) (k : ℕ) :
    xi i ^ k ∈ milnorSubalg n :=
  Subalgebra.pow_mem (milnorSubalg n) (Algebra.subset_adjoin ⟨i, hi1, hin, rfl⟩) k

/-! ### `tensorCoeff` on `subCobar2 n`, `hPairCocycle`, and `gCocycle (n + 1)` -/

private lemma tensorCoeff_eq_zero_of_mem_subCobar2 {n : ℕ} {w : CobarTerm 2}
    (hw : w ∈ subCobar2 n) {s₁ s₂ : ℕ+ →₀ ℕ}
    (hpos : 1 ≤ s₁ ⟨n + 1, Nat.succ_pos n⟩ + s₂ ⟨n + 1, Nat.succ_pos n⟩) :
    tensorCoeff s₁ s₂ w = 0 := by
  let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  change 1 ≤ s₁ m + s₂ m at hpos
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    rw [tensorCoeff_tmul]
    by_cases h1 : 1 ≤ s₁ m
    · have hc : MvPolynomial.coeff s₁ a.1 = 0 := by
        by_contra hne
        have hmem : s₁ ∈ a.1.support := MvPolynomial.mem_support_iff.mpr hne
        have h0 := (mem_milnorSubalg_iff n a.1).mp ha s₁ hmem m (by show n < n + 1; omega)
        omega
      rw [hc, zero_mul]
    · have h2 : 1 ≤ s₂ m := by omega
      have hc : MvPolynomial.coeff s₂ b.1 = 0 := by
        by_contra hne
        have hmem : s₂ ∈ b.1.support := MvPolynomial.mem_support_iff.mpr hne
        have h0 := (mem_milnorSubalg_iff n b.1).mp hb s₂ hmem m (by show n < n + 1; omega)
        omega
      rw [hc, mul_zero]
  · simp
  · intro x y _ _ ihx ihy; simp [ihx, ihy]
  · intro r x _ ihx; simp [ihx]

private lemma tensorCoeff_hPairCocycle_eq_zero {n : ℕ} (hn : 1 ≤ n) (i j : ℕ)
    {s₁ s₂ : ℕ+ →₀ ℕ} (hpos : 1 ≤ s₁ ⟨n + 1, Nat.succ_pos n⟩ + s₂ ⟨n + 1, Nat.succ_pos n⟩) :
    tensorCoeff s₁ s₂ (hPairCocycle i j) = 0 := by
  have hmem : hPairCocycle i j ∈ subCobar2 n := by
    refine Submodule.subset_span ⟨xiOnePowTwo j, xiOnePowTwo i, ?_, ?_, rfl⟩
    · exact xi_pow_mem_milnorSubalg le_rfl hn (2 ^ j)
    · exact xi_pow_mem_milnorSubalg le_rfl hn (2 ^ i)
  exact tensorCoeff_eq_zero_of_mem_subCobar2 hmem hpos

private lemma tensorCoeff_gCocycle_succ_formula {n : ℕ} (hn : 1 ≤ n) (i : ℕ)
    {s₁ s₂ : ℕ+ →₀ ℕ} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hpos : 1 ≤ s₁ ⟨n + 1, Nat.succ_pos n⟩ + s₂ ⟨n + 1, Nat.succ_pos n⟩) :
    let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    tensorCoeff s₁ s₂ (gCocycle (n + 1) i) =
      (if s₁ = Finsupp.single m (2 ^ (i + 1)) ∧ s₂ = Finsupp.single 1 (2 ^ i) then 1 else 0) +
      (if s₁ = Finsupp.single 1 (2 ^ (n + 1 + i)) ∧ s₂ = Finsupp.single m (2 ^ i) then 1 else 0) := by
  intro m
  change 1 ≤ s₁ m + s₂ m at hpos
  rw [gCocycle, tensorCoeff_cobarDiff1 hs₁ hs₂]
  change comulCoeff s₁ s₂ (milnorComul (xi (n + 2) ^ (2 ^ i))) = _
  rw [map_pow, xi_pos (by omega)]
  simp only [milnorComul, MvPolynomial.aeval_X, PNat.mk_coe]
  rw [sum_pow_two_pow_zmod2, map_sum]
  have hterm : ∀ r ∈ Finset.range (n + 3),
      comulCoeff s₁ s₂ (((xi (n + 2 - r) ^ (2 ^ r)) ⊗ₜ[ZMod 2] xi r) ^ (2 ^ i)) =
        if r = 1 then
          (if s₁ = Finsupp.single m (2 ^ (i + 1)) ∧ s₂ = Finsupp.single 1 (2 ^ i) then 1 else 0)
        else if r = n + 1 then
          (if s₁ = Finsupp.single 1 (2 ^ (n + 1 + i)) ∧ s₂ = Finsupp.single m (2 ^ i) then 1 else 0)
        else 0 := by
    intro r hr
    have hrle : r ≤ n + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Algebra.TensorProduct.tmul_pow, ← pow_mul, ← pow_add, comulCoeff_tmul]
    by_cases hr1 : r = 1
    · subst hr1
      rw [if_pos rfl]
      have hsub : n + 2 - 1 = n + 1 := by omega
      rw [hsub, xi_pos (by omega), xi_pos (by omega), MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hexp : 1 + i = i + 1 := Nat.add_comm 1 i
      rw [hexp]
      change (if Finsupp.single m (2 ^ (i + 1)) = s₁ then (1 : ZMod 2) else 0) *
          (if Finsupp.single (1 : ℕ+) (2 ^ i) = s₂ then 1 else 0) = _
      by_cases h : s₁ = Finsupp.single m (2 ^ (i + 1)) ∧ s₂ = Finsupp.single 1 (2 ^ i)
      · rw [if_pos h, if_pos h.1.symm, if_pos h.2.symm, mul_one]
      · rw [if_neg h]
        by_cases h1 : s₁ = Finsupp.single m (2 ^ (i + 1))
        · have h2 : s₂ ≠ Finsupp.single 1 (2 ^ i) := fun h2 => h ⟨h1, h2⟩
          rw [if_neg (Ne.symm h2), mul_zero]
        · rw [if_neg (Ne.symm h1), zero_mul]
    · rw [if_neg hr1]
      by_cases hrn1 : r = n + 1
      · subst hrn1
        rw [if_pos rfl]
        have hsub : n + 2 - (n + 1) = 1 := by omega
        rw [hsub, xi_pos (by omega), xi_pos (by omega), MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        change (if Finsupp.single (1 : ℕ+) (2 ^ (n + 1 + i)) = s₁ then (1 : ZMod 2) else 0) *
            (if Finsupp.single m (2 ^ i) = s₂ then 1 else 0) = _
        by_cases h : s₁ = Finsupp.single 1 (2 ^ (n + 1 + i)) ∧ s₂ = Finsupp.single m (2 ^ i)
        · rw [if_pos h, if_pos h.1.symm, if_pos h.2.symm, mul_one]
        · rw [if_neg h]
          by_cases h1 : s₁ = Finsupp.single 1 (2 ^ (n + 1 + i))
          · have h2 : s₂ ≠ Finsupp.single m (2 ^ i) := fun h2 => h ⟨h1, h2⟩
            rw [if_neg (Ne.symm h2), mul_zero]
          · rw [if_neg (Ne.symm h1), zero_mul]
      · rw [if_neg hrn1]
        by_cases hr0 : r = 0
        · subst hr0
          rw [xi_zero, one_pow]
          have h1 : (1 : MilnorDual) = MvPolynomial.monomial 0 (1 : ZMod 2) := rfl
          rw [h1, MvPolynomial.coeff_monomial, if_neg hs₂.symm, mul_zero]
        · by_cases hrtop : r = n + 2
          · subst hrtop
            rw [Nat.sub_self, xi_zero, one_pow]
            have h1 : (1 : MilnorDual) = MvPolynomial.monomial 0 (1 : ZMod 2) := rfl
            rw [h1, MvPolynomial.coeff_monomial, if_neg hs₁.symm, zero_mul]
          · have hlt1 : n + 2 - r ≤ n := by omega
            have hlt2 : r ≤ n := by omega
            have hp1 : xi (n + 2 - r) ^ (2 ^ (r + i)) ∈ milnorSubalg n :=
              xi_pow_mem_milnorSubalg (by omega) hlt1 _
            have hp2 : xi r ^ (2 ^ i) ∈ milnorSubalg n :=
              xi_pow_mem_milnorSubalg (by omega) hlt2 _
            by_cases h1 : 1 ≤ s₁ m
            · have hc : MvPolynomial.coeff s₁ (xi (n + 2 - r) ^ (2 ^ (r + i))) = 0 := by
                by_contra hne
                have h0 := (mem_milnorSubalg_iff n _).mp hp1 s₁
                  (MvPolynomial.mem_support_iff.mpr hne) m (by show n < n + 1; omega)
                omega
              rw [hc, zero_mul]
            · have h2 : 1 ≤ s₂ m := by omega
              have hc : MvPolynomial.coeff s₂ (xi r ^ (2 ^ i)) = 0 := by
                by_contra hne
                have h0 := (mem_milnorSubalg_iff n _).mp hp2 s₂
                  (MvPolynomial.mem_support_iff.mpr hne) m (by show n < n + 1; omega)
                omega
              rw [hc, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  have h1_mem : 1 ∈ Finset.range (n + 3) := Finset.mem_range.mpr (by omega)
  have hn1_mem : n + 1 ∈ Finset.range (n + 3) := Finset.mem_range.mpr (by omega)
  have hne1 : (1 : ℕ) ≠ n + 1 := by omega
  rw [Finset.sum_eq_add 1 (n + 1) hne1]
  · simp [hne1.symm]
  · intro r _ hne
    simp [hne.1, hne.2]
  · intro h; exact absurd h1_mem h
  · intro h; exact absurd hn1_mem h

/-! ### Core leading-degree stripping lemma -/

private lemma strip_top_of_vanishing {n : ℕ} {a : milnorAugIdeal}
    (ha : a.1 ∈ milnorSubalg (n + 1))
    (hd : 1 ≤ degM ⟨n + 1, Nat.succ_pos n⟩ a.1)
    (hbi : ∀ s₁ s₂ : ℕ+ →₀ ℕ,
      1 ≤ s₁ ⟨n + 1, Nat.succ_pos n⟩ → 1 ≤ s₂ ⟨n + 1, Nat.succ_pos n⟩ →
      s₁ ⟨n + 1, Nat.succ_pos n⟩ + s₂ ⟨n + 1, Nat.succ_pos n⟩ =
        degM ⟨n + 1, Nat.succ_pos n⟩ a.1 →
      tensorCoeff s₁ s₂ (cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1)) = 0)
    (hright : ∀ s₁ s₂ : ℕ+ →₀ ℕ,
      s₁ ≠ 0 → s₁ ⟨n + 1, Nat.succ_pos n⟩ = 0 →
      s₂ ⟨n + 1, Nat.succ_pos n⟩ = degM ⟨n + 1, Nat.succ_pos n⟩ a.1 →
      tensorCoeff s₁ s₂ (cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1)) = 0) :
    let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    let d := degM m a.1
    (∃ k : ℕ, d = 2 ^ k) ∧
    pTop m d a.1 = 1 ∧
    (∀ s₁ s₂ : ℕ+ →₀ ℕ, s₁ m = d → s₂ m = 0 → s₂ ≠ 0 →
      tensorCoeff s₁ s₂ (cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1)) = 0) := by
  intro m d
  change 1 ≤ d at hd
  change ∀ s₁ s₂ : ℕ+ →₀ ℕ, 1 ≤ s₁ m → 1 ≤ s₂ m → s₁ m + s₂ m = d →
    tensorCoeff s₁ s₂ (cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1)) = 0 at hbi
  change ∀ s₁ s₂ : ℕ+ →₀ ℕ, s₁ ≠ 0 → s₁ m = 0 → s₂ m = d →
    tensorCoeff s₁ s₂ (cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1)) = 0 at hright
  have hptop_ne : pTop m d a.1 ≠ 0 := pTop_ne_zero_of_degM_pos m hd
  have hptop_sub : pTop m d a.1 ∈ milnorSubalg n := pTop_mem_milnorSubalg n d ha
  -- Step 1: d is a power of 2
  have hpow2 : ∃ k : ℕ, d = 2 ^ k := by
    by_contra hnot
    rcases exists_odd_choose_of_not_pow_two d hd hnot with ⟨j, hj0, hjlt, hch⟩
    have hsupp_ne : (pTop m d a.1).support.Nonempty := by
      rwa [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
    rcases hsupp_ne with ⟨t, ht⟩
    have htm : t m = 0 := (mem_milnorSubalg_iff n _).mp hptop_sub t ht m (by show n < n + 1; omega)
    let s₁ : ℕ+ →₀ ℕ := t + Finsupp.single m j
    let s₂ : ℕ+ →₀ ℕ := Finsupp.single m (d - j)
    have hs₁m : s₁ m = j := by simp [s₁, htm]
    have hs₂m : s₂ m = d - j := by simp [s₂]
    have hs₁_ne : s₁ ≠ 0 := by intro h; have := congrArg (fun f => f m) h; simp [hs₁m] at this; omega
    have hs₂_ne : s₂ ≠ 0 := by intro h; have := congrArg (fun f => f m) h; simp [hs₂m] at this; omega
    have hdeg : s₁ m + s₂ m = d := by omega
    have hzero := hbi s₁ s₂ (by omega) (by omega) hdeg
    rw [tensorCoeff_cobarDiff1 hs₁_ne hs₂_ne, comulCoeff_top_eq n ha hdeg] at hzero
    have hs₁_er : s₁.erase m = t := by
      ext k; by_cases hkm : k = m
      · subst hkm; simp [htm]
      · simp [s₁, Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
    have hs₂_er : s₂.erase m = 0 := by
      ext k; by_cases hkm : k = m
      · subst hkm; simp
      · simp [s₂, Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
    change (Nat.choose d (s₁ m) : ZMod 2) *
      comulCoeff (s₁.erase m) (s₂.erase m) (milnorComul (pTop m d a.1)) = 0 at hzero
    rw [hs₁m, hch, one_mul, hs₁_er, hs₂_er, comulCoeff_zero_right] at hzero
    exact (MvPolynomial.mem_support_iff.mp ht) hzero
  -- Step 2: pTop m d a.1 = 1
  have hptop_one : pTop m d a.1 = 1 := by
    have hsupp_zero : ∀ t ∈ (pTop m d a.1).support, t = 0 := by
      intro t ht
      by_contra ht0
      have htm : t m = 0 := (mem_milnorSubalg_iff n _).mp hptop_sub t ht m (by show n < n + 1; omega)
      let s₂ : ℕ+ →₀ ℕ := Finsupp.single m d
      have hs₂m : s₂ m = d := by simp [s₂]
      have hs₂_ne : s₂ ≠ 0 := by intro h; have := congrArg (fun f => f m) h; simp [hs₂m] at this; omega
      have hdeg : t m + s₂ m = d := by omega
      have hzero := hright t s₂ ht0 htm hs₂m
      rw [tensorCoeff_cobarDiff1 ht0 hs₂_ne, comulCoeff_top_eq n ha hdeg] at hzero
      have ht_er : t.erase m = t := by
        ext k; by_cases hkm : k = m
        · subst hkm; simp [htm]
        · simp [Finsupp.erase_ne hkm]
      have hs₂_er : s₂.erase m = 0 := by
        ext k; by_cases hkm : k = m
        · subst hkm; simp
        · simp [s₂, Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
      change (Nat.choose d (t m) : ZMod 2) *
        comulCoeff (t.erase m) (s₂.erase m) (milnorComul (pTop m d a.1)) = 0 at hzero
      rw [htm, Nat.choose_zero_right, Nat.cast_one, one_mul, ht_er, hs₂_er,
        comulCoeff_zero_right] at hzero
      exact (MvPolynomial.mem_support_iff.mp ht) hzero
    have hsupp_ne : (pTop m d a.1).support.Nonempty := by
      rwa [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
    have hsupp_eq : (pTop m d a.1).support = {0} := by
      ext t
      simp only [Finset.mem_singleton]
      constructor
      · exact hsupp_zero t
      · rintro rfl
        rcases hsupp_ne with ⟨t', ht'⟩
        rwa [hsupp_zero t' ht'] at ht'
    have hc0 : MvPolynomial.coeff 0 (pTop m d a.1) = 1 := by
      have hne : MvPolynomial.coeff 0 (pTop m d a.1) ≠ 0 := by
        rw [← MvPolynomial.mem_support_iff, hsupp_eq]
        exact Finset.mem_singleton_self 0
      generalize hc_eq : MvPolynomial.coeff 0 (pTop m d a.1) = c at hne ⊢
      fin_cases c
      · exact absurd rfl hne
      · rfl
    rw [(pTop m d a.1).as_sum, hsupp_eq, Finset.sum_singleton, hc0]
    rfl
  -- Step 3: bidegree (d, 0) vanishes when s₂ ≠ 0
  refine ⟨hpow2, hptop_one, ?_⟩
  intro s₁ s₂ hs₁m hs₂m hs₂_ne
  have hs₁_ne : s₁ ≠ 0 := by intro h; have := congrArg (fun f => f m) h; simp [hs₁m] at this; omega
  have hdeg : s₁ m + s₂ m = d := by omega
  rw [tensorCoeff_cobarDiff1 hs₁_ne hs₂_ne, comulCoeff_top_eq n ha hdeg]
  change (Nat.choose d (s₁ m) : ZMod 2) *
    comulCoeff (s₁.erase m) (s₂.erase m) (milnorComul (pTop m d a.1)) = 0
  rw [hptop_one, map_one, Algebra.TensorProduct.one_def, comulCoeff_tmul]
  have hs₂_er_ne : s₂.erase m ≠ 0 := by
    intro h
    apply hs₂_ne
    ext k; by_cases hkm : k = m
    · subst hkm; simp [hs₂m]
    · have := congrArg (fun f => f k) h
      simpa [Finsupp.erase_ne hkm] using this
  have h1 : (1 : MilnorDual) = MvPolynomial.monomial 0 (1 : ZMod 2) := rfl
  rw [h1, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, if_neg hs₂_er_ne.symm, mul_zero, mul_zero]

private lemma degM_add_xiSuccPowTwo_lt {n k : ℕ} {a : milnorAugIdeal}
    (hdeg : degM ⟨n + 1, Nat.succ_pos n⟩ a.1 = 2 ^ k)
    (htop : pTop ⟨n + 1, Nat.succ_pos n⟩ (2 ^ k) a.1 = 1) :
    degM ⟨n + 1, Nat.succ_pos n⟩ (a + xiSuccPowTwo n k).1 < 2 ^ k := by
  let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  change degM m a.1 = 2 ^ k at hdeg
  change pTop m (2 ^ k) a.1 = 1 at htop
  show degM m (a + xiSuccPowTwo n k).1 < 2 ^ k
  have hdecomp : a.1 = (MvPolynomial.X m) ^ (2 ^ k) + pLow m (2 ^ k) a.1 := by
    have h := pTop_add_pLow m (2 ^ k) a.1
    rw [htop, one_mul] at h
    exact h
  have hxi : (xiSuccPowTwo n k).1 = (MvPolynomial.X m) ^ (2 ^ k) := by
    change xi (n + 1) ^ (2 ^ k) = _
    rw [xi_pos (Nat.succ_pos n)]
  have hsum : (a + xiSuccPowTwo n k).1 = pLow m (2 ^ k) a.1 := by
    change a.1 + (xiSuccPowTwo n k).1 = _
    conv_lhs => rw [hdecomp, hxi]
    have hself : (MvPolynomial.X m : MilnorDual) ^ (2 ^ k) + (MvPolynomial.X m) ^ (2 ^ k) = 0 :=
      add_self_zmod2_mod _
    calc (MvPolynomial.X m) ^ (2 ^ k) + pLow m (2 ^ k) a.1 + (MvPolynomial.X m) ^ (2 ^ k)
        = ((MvPolynomial.X m) ^ (2 ^ k) + (MvPolynomial.X m) ^ (2 ^ k)) + pLow m (2 ^ k) a.1 := by abel
      _ = pLow m (2 ^ k) a.1 := by rw [hself, zero_add]
  rw [hsum]
  have hpos : 0 < 2 ^ k := pow_pos (by decide) k
  have hle : degM m (pLow m (2 ^ k) a.1) ≤ 2 ^ k - 1 := by
    rw [degM_le_iff]
    intro s hs
    have hlt : s m < 2 ^ k := by
      have := pLow_support_lt m a.1 s
      rw [hdeg] at this
      exact this hs
    omega
  omega

private lemma xiSuccPowTwo_mem_milnorSubalg (n k : ℕ) :
    (xiSuccPowTwo n k).1 ∈ milnorSubalg (n + 1) := by
  change xi (n + 1) ^ (2 ^ k) ∈ milnorSubalg (n + 1)
  exact xi_pow_mem_milnorSubalg (Nat.succ_pos n) le_rfl (2 ^ k)

/-! ### Key Lemma A: decomposition when `δ¹(1 ⊗ₜ a) ∈ subCobar2 n` -/

private lemma decomp_of_cobarDiff_mem_subCobar2 {n : ℕ} (hn : 1 ≤ n)
    (hTrans : AdamsTransgressiveCocycles) :
    ∀ d : ℕ, ∀ a : milnorAugIdeal,
      a.1 ∈ milnorSubalg (n + 1) →
      degM ⟨n + 1, Nat.succ_pos n⟩ a.1 ≤ d →
      cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) ∈ subCobar2 n →
      ∃ (a₀ : milnorAugIdeal) (T : Finset ℕ),
        a₀.1 ∈ milnorSubalg n ∧
        (∀ k ∈ T, 2 ^ k ≤ d) ∧
        a = a₀ + ∑ k ∈ T, xiSuccPowTwo n k := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a ha hle hdiff
    let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    change degM m a.1 ≤ d at hle
    by_cases hd0 : degM m a.1 = 0
    · refine ⟨a, ∅, ?_, by simp, by simp⟩
      rw [mem_milnorSubalg_iff]
      intro s hs k hk
      by_cases hkm : k = m
      · subst hkm
        have := (degM_le_iff m a.1 0).mp (le_of_eq hd0) s hs
        omega
      · have hgt : n + 1 < (k : ℕ) := by
          have : (k : ℕ) ≠ n + 1 := fun h => hkm (PNat.eq h)
          omega
        exact (mem_milnorSubalg_iff (n + 1) a.1).mp ha s hs k hgt
    · have hd1 : 1 ≤ degM m a.1 := Nat.pos_of_ne_zero hd0
      have hstrip := strip_top_of_vanishing ha hd1
        (fun s₁ s₂ h1 _ _ => tensorCoeff_eq_zero_of_mem_subCobar2 hdiff (by omega))
        (fun s₁ s₂ _ _ h2 => tensorCoeff_eq_zero_of_mem_subCobar2 hdiff (by
          change s₂ m = degM m a.1 at h2
          show 1 ≤ s₁ m + s₂ m
          omega))
      rcases hstrip with ⟨⟨k, hk⟩, htop, _⟩
      change degM m a.1 = 2 ^ k at hk
      let a' : milnorAugIdeal := a + xiSuccPowTwo n k
      have ha' : a'.1 ∈ milnorSubalg (n + 1) :=
        Subalgebra.add_mem _ ha (xiSuccPowTwo_mem_milnorSubalg n k)
      have hdeg' : degM m a'.1 < 2 ^ k := degM_add_xiSuccPowTwo_lt hk (hk ▸ htop)
      have hdiff' : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a' : CobarTerm 1) ∈ subCobar2 n := by
        have hlin : ((1 : ZMod 2) ⊗ₜ[ZMod 2] a' : CobarTerm 1) =
            ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) +
            ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n k : CobarTerm 1) := by
          dsimp only [a']
          rw [TensorProduct.tmul_add]
        rw [hlin, map_add]
        exact Submodule.add_mem _ hdiff (hTrans.g_mem n k hn)
      have hlt_d : 2 ^ k - 1 < d := by omega
      rcases ih (2 ^ k - 1) hlt_d a' ha' (by show degM m a'.1 ≤ 2 ^ k - 1; omega) hdiff' with
        ⟨a₀, T', ha₀, hT'le, ha'eq⟩
      have hk_not : k ∉ T' := by
        intro hkT
        have := hT'le k hkT
        have hpos : 0 < 2 ^ k := pow_pos (by decide) k
        omega
      refine ⟨a₀, insert k T', ha₀, ?_, ?_⟩
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · omega
        · have := hT'le r hr'; omega
      · rw [Finset.sum_insert hk_not]
        have ha_eq : a = a' + xiSuccPowTwo n k := by
          dsimp only [a']
          rw [add_assoc, add_self_zmod2_mod, add_zero]
        rw [ha_eq, ha'eq]
        abel

/-! ### Part 1 (`H¹` spanning) and Part 2 (`H²` independence) -/

private lemma step_h1_span {n : ℕ} (hn : 1 ≤ n) (hQn : AdamsQnInvariant n)
    (hTrans : AdamsTransgressiveCocycles) :
    ∀ z ∈ subCobar1 (n + 1), cobarDiff 1 z = 0 →
      ∃ s : Finset ℕ,
        z = ∑ i ∈ s, ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 1) := by
  intro z hz hdz
  classical
  let a := TensorProduct.lid (ZMod 2) milnorAugIdeal z
  have hzeq : z = ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) := cobarTerm1_eq_one_tmul z
  have ha : a.1 ∈ milnorSubalg (n + 1) := (subCobar1_mem_iff (n + 1) z).mp hz
  have hda : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) = 0 := hzeq ▸ hdz
  rcases decomp_of_cobarDiff_mem_subCobar2 hn hTrans (degM ⟨n + 1, Nat.succ_pos n⟩ a.1) a ha le_rfl
      (by rw [hda]; exact Submodule.zero_mem _) with ⟨a₀, T, ha₀, _, ha_eq⟩
  have hT_empty : T = ∅ := by
    by_contra hne
    have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    let s : Finset AdamsH2Idx := T.image AdamsH2Idx.g
    have hsne : s.Nonempty := hTne.image _
    have hsum : (∑ x ∈ s, adamsH2Cocycle n x) =
        cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a₀ : CobarTerm 1) := by
      have hinj : Function.Injective AdamsH2Idx.g := fun _ _ h => AdamsH2Idx.g.inj h
      rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      have hdiff_split : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) =
          cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a₀ : CobarTerm 1) +
          ∑ k ∈ T, gCocycle n k := by
        rw [ha_eq, TensorProduct.tmul_add, map_add, TensorProduct.tmul_sum, map_sum]
        rfl
      rw [hda] at hdiff_split
      have hself := add_self_zmod2_mod (cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a₀ : CobarTerm 1))
      calc ∑ k ∈ T, adamsH2Cocycle n (.g k)
          = ∑ k ∈ T, gCocycle n k := rfl
        _ = (cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a₀ : CobarTerm 1) +
              cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a₀ : CobarTerm 1)) +
              ∑ k ∈ T, gCocycle n k := by rw [hself, zero_add]
        _ = cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a₀ : CobarTerm 1) +
              (cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a₀ : CobarTerm 1) +
                ∑ k ∈ T, gCocycle n k) := by abel
        _ = cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a₀ : CobarTerm 1) := by
              rw [← hdiff_split, add_zero]
    have hmem : ((1 : ZMod 2) ⊗ₜ[ZMod 2] a₀ : CobarTerm 1) ∈ subCobar1 n :=
      Submodule.subset_span ⟨a₀, ha₀, rfl⟩
    exact hQn.h2_indep s hsne ⟨_, hmem, hsum.symm⟩
  subst hT_empty
  simp only [Finset.sum_empty, add_zero] at ha_eq
  have hz_sub : z ∈ subCobar1 n := by
    rw [hzeq, ha_eq]
    exact Submodule.subset_span ⟨a₀, ha₀, rfl⟩
  exact hQn.h1_span z hz_sub hdz

private lemma no_coboundary_with_g {n : ℕ} (hn : 1 ≤ n)
    (hTrans : AdamsTransgressiveCocycles) (s : Finset AdamsH2Idx)
    (i_max : ℕ) (hi_mem : AdamsH2Idx.g i_max ∈ s)
    (hi_max : ∀ i : ℕ, AdamsH2Idx.g i ∈ s → i ≤ i_max) :
    ∀ d : ℕ, ∀ a : milnorAugIdeal, ∀ w : CobarTerm 2,
      a.1 ∈ milnorSubalg (n + 1) →
      degM ⟨n + 1, Nat.succ_pos n⟩ a.1 ≤ d →
      w ∈ subCobar2 n →
      cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) ≠
        (∑ x ∈ s, adamsH2Cocycle (n + 1) x) + w := by
  intro d
  let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  let s₁Star : ℕ+ →₀ ℕ := Finsupp.single m (2 ^ (i_max + 1))
  let s₂Star : ℕ+ →₀ ℕ := Finsupp.single 1 (2 ^ i_max)
  have hs₁Star_ne : s₁Star ≠ 0 := by
    intro h; have := congrArg (fun f => f m) h
    simp [s₁Star] at this
  have hs₂Star_ne : s₂Star ≠ 0 := by
    intro h; have := congrArg (fun f => f 1) h
    simp [s₂Star] at this
  have hs₁Star_m : s₁Star m = 2 ^ (i_max + 1) := by simp [s₁Star]
  have hs₂Star_m : s₂Star m = 0 := by
    have hne : (1 : ℕ+) ≠ m := by intro h; have := congrArg PNat.val h; dsimp [m] at this; omega
    simp [s₂Star, Finsupp.single_eq_of_ne hne]
  have hrhs_star : tensorCoeff s₁Star s₂Star (∑ x ∈ s, adamsH2Cocycle (n + 1) x) = 1 := by
    rw [map_sum, Finset.sum_eq_single (AdamsH2Idx.g i_max)]
    · dsimp only [adamsH2Cocycle]
      rw [tensorCoeff_gCocycle_succ_formula hn i_max hs₁Star_ne hs₂Star_ne (by
        show 1 ≤ s₁Star m + s₂Star m
        have : 0 < 2 ^ (i_max + 1) := pow_pos (by decide) _
        omega)]
      have hne_right : ¬ (s₁Star = Finsupp.single 1 (2 ^ (n + 1 + i_max)) ∧
          s₂Star = Finsupp.single m (2 ^ i_max)) := by
        rintro ⟨h1, _⟩
        have := congrArg (fun f => f m) h1
        have hne1m : (1 : ℕ+) ≠ m := by intro h; have := congrArg PNat.val h; dsimp [m] at this; omega
        simp [s₁Star, Finsupp.single_eq_of_ne hne1m] at this
      change (if s₁Star = Finsupp.single m (2 ^ (i_max + 1)) ∧ s₂Star = Finsupp.single 1 (2 ^ i_max) then (1 : ZMod 2) else 0) +
        (if s₁Star = Finsupp.single 1 (2 ^ (n + 1 + i_max)) ∧ s₂Star = Finsupp.single m (2 ^ i_max) then 1 else 0) = 1
      rw [if_pos ⟨rfl, rfl⟩, if_neg hne_right, add_zero]
    · intro x hx hne
      cases x with
      | g i =>
          have hi_ne : i ≠ i_max := fun h => hne (congrArg AdamsH2Idx.g h)
          dsimp only [adamsH2Cocycle]
          rw [tensorCoeff_gCocycle_succ_formula hn i hs₁Star_ne hs₂Star_ne (by
            show 1 ≤ s₁Star m + s₂Star m
            have : 0 < 2 ^ (i_max + 1) := pow_pos (by decide) _
            omega)]
          have hne_left : ¬ (s₁Star = Finsupp.single m (2 ^ (i + 1)) ∧
              s₂Star = Finsupp.single 1 (2 ^ i)) := by
            rintro ⟨_, h2⟩
            have := congrArg (fun f => f 1) h2
            simp [s₂Star] at this
            exact hi_ne this.symm
          have hne_right : ¬ (s₁Star = Finsupp.single 1 (2 ^ (n + 1 + i)) ∧
              s₂Star = Finsupp.single m (2 ^ i)) := by
            rintro ⟨h1, _⟩
            have := congrArg (fun f => f m) h1
            have hne1m : (1 : ℕ+) ≠ m := by intro h; have := congrArg PNat.val h; dsimp [m] at this; omega
            simp [s₁Star, Finsupp.single_eq_of_ne hne1m] at this
          change (if s₁Star = Finsupp.single m (2 ^ (i + 1)) ∧ s₂Star = Finsupp.single 1 (2 ^ i) then (1 : ZMod 2) else 0) +
            (if s₁Star = Finsupp.single 1 (2 ^ (n + 1 + i)) ∧ s₂Star = Finsupp.single m (2 ^ i) then 1 else 0) = 0
          rw [if_neg hne_left, if_neg hne_right, add_zero]
      | hh i j _ _ =>
          exact tensorCoeff_hPairCocycle_eq_zero hn i j (by
            show 1 ≤ s₁Star m + s₂Star m
            have : 0 < 2 ^ (i_max + 1) := pow_pos (by decide) _
            omega)
    · intro h; exact absurd hi_mem h
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a w ha hle hw heq
    change degM m a.1 ≤ d at hle
    have hdeg_ge : 2 ^ (i_max + 1) ≤ degM m a.1 := by
      by_contra hlt
      have hdeg_lt : degM m a.1 < 2 ^ (i_max + 1) := Nat.lt_of_not_ge hlt
      have hcomul_mem : milnorComul a.1 ∈ mDegLe m (degM m a.1) :=
        milnorComul_mem_mDegLe_of_support n (degM m a.1) ha (fun s hs =>
          (degM_le_iff m a.1 (degM m a.1)).mp le_rfl s hs)
      have hL : tensorCoeff s₁Star s₂Star (cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1)) = 0 := by
        rw [tensorCoeff_cobarDiff1 hs₁Star_ne hs₂Star_ne]
        exact comulCoeff_eq_zero_of_mem_mDegLe hcomul_mem (by omega)
      have hR : tensorCoeff s₁Star s₂Star ((∑ x ∈ s, adamsH2Cocycle (n + 1) x) + w) = 1 := by
        rw [map_add, hrhs_star, tensorCoeff_eq_zero_of_mem_subCobar2 hw (by
          show 1 ≤ s₁Star m + s₂Star m
          have : 0 < 2 ^ (i_max + 1) := pow_pos (by decide) _
          omega), add_zero]
      rw [heq] at hL
      rw [hR] at hL
      exact one_ne_zero hL
    have hd1 : 1 ≤ degM m a.1 := by
      have : 0 < 2 ^ (i_max + 1) := pow_pos (by decide) _
      omega
    have hstrip := strip_top_of_vanishing ha hd1
      (fun s₁ s₂ h1 h2 _ => by
        change 1 ≤ s₁ m at h1
        change 1 ≤ s₂ m at h2
        rw [heq, map_add, map_sum,
          tensorCoeff_eq_zero_of_mem_subCobar2 hw (by show 1 ≤ s₁ m + s₂ m; omega), add_zero]
        apply Finset.sum_eq_zero
        intro x _
        cases x with
        | g i =>
            dsimp only [adamsH2Cocycle]
            have hs₁_ne : s₁ ≠ 0 := by intro h; have := congrArg (fun f => f m) h; simp at this; omega
            have hs₂_ne : s₂ ≠ 0 := by intro h; have := congrArg (fun f => f m) h; simp at this; omega
            rw [tensorCoeff_gCocycle_succ_formula hn i hs₁_ne hs₂_ne (by show 1 ≤ s₁ m + s₂ m; omega)]
            have hne_left : ¬ (s₁ = Finsupp.single m (2 ^ (i + 1)) ∧ s₂ = Finsupp.single 1 (2 ^ i)) := by
              rintro ⟨_, h2'⟩
              have := congrArg (fun f => f m) h2'
              have hne1m : (1 : ℕ+) ≠ m := by intro h; have := congrArg PNat.val h; dsimp [m] at this; omega
              simp [Finsupp.single_eq_of_ne hne1m] at this
              omega
            have hne_right : ¬ (s₁ = Finsupp.single 1 (2 ^ (n + 1 + i)) ∧ s₂ = Finsupp.single m (2 ^ i)) := by
              rintro ⟨h1', _⟩
              have := congrArg (fun f => f m) h1'
              have hne1m : (1 : ℕ+) ≠ m := by intro h; have := congrArg PNat.val h; dsimp [m] at this; omega
              simp [Finsupp.single_eq_of_ne hne1m] at this
              omega
            change (if s₁ = Finsupp.single m (2 ^ (i + 1)) ∧ s₂ = Finsupp.single 1 (2 ^ i) then (1 : ZMod 2) else 0) +
              (if s₁ = Finsupp.single 1 (2 ^ (n + 1 + i)) ∧ s₂ = Finsupp.single m (2 ^ i) then 1 else 0) = 0
            rw [if_neg hne_left, if_neg hne_right, add_zero]
        | hh i j _ _ =>
            exact tensorCoeff_hPairCocycle_eq_zero hn i j (by show 1 ≤ s₁ m + s₂ m; omega))
      (fun s₁ s₂ hs₁_ne h1 h2 => by
        change s₁ m = 0 at h1
        change s₂ m = degM m a.1 at h2
        rw [heq, map_add, map_sum,
          tensorCoeff_eq_zero_of_mem_subCobar2 hw (by show 1 ≤ s₁ m + s₂ m; omega), add_zero]
        apply Finset.sum_eq_zero
        intro x hx
        cases x with
        | g i =>
            dsimp only [adamsH2Cocycle]
            have hs₂_ne : s₂ ≠ 0 := by intro h; have := congrArg (fun f => f m) h; simp at this; omega
            rw [tensorCoeff_gCocycle_succ_formula hn i hs₁_ne hs₂_ne (by show 1 ≤ s₁ m + s₂ m; omega)]
            have hne_left : ¬ (s₁ = Finsupp.single m (2 ^ (i + 1)) ∧ s₂ = Finsupp.single 1 (2 ^ i)) := by
              rintro ⟨h1', _⟩
              have := congrArg (fun f => f m) h1'
              simp at this
              have : 0 < 2 ^ (i + 1) := pow_pos (by decide) _
              omega
            have hne_right : ¬ (s₁ = Finsupp.single 1 (2 ^ (n + 1 + i)) ∧ s₂ = Finsupp.single m (2 ^ i)) := by
              rintro ⟨_, h2'⟩
              have := congrArg (fun f => f m) h2'
              simp at this
              have hile : i ≤ i_max := hi_max i hx
              have hpow_lt : 2 ^ i < 2 ^ (i_max + 1) :=
                Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
              omega
            change (if s₁ = Finsupp.single m (2 ^ (i + 1)) ∧ s₂ = Finsupp.single 1 (2 ^ i) then (1 : ZMod 2) else 0) +
              (if s₁ = Finsupp.single 1 (2 ^ (n + 1 + i)) ∧ s₂ = Finsupp.single m (2 ^ i) then 1 else 0) = 0
            rw [if_neg hne_left, if_neg hne_right, add_zero]
        | hh i j _ _ =>
            exact tensorCoeff_hPairCocycle_eq_zero hn i j (by show 1 ≤ s₁ m + s₂ m; omega))
    rcases hstrip with ⟨⟨k, hk⟩, htop, hleft_zero⟩
    change degM m a.1 = 2 ^ k at hk
    by_cases hdeq : degM m a.1 = 2 ^ (i_max + 1)
    · have hL := hleft_zero s₁Star s₂Star (by rw [hs₁Star_m, hdeq]) hs₂Star_m hs₂Star_ne
      have hR : tensorCoeff s₁Star s₂Star ((∑ x ∈ s, adamsH2Cocycle (n + 1) x) + w) = 1 := by
        rw [map_add, hrhs_star, tensorCoeff_eq_zero_of_mem_subCobar2 hw (by
          show 1 ≤ s₁Star m + s₂Star m
          have : 0 < 2 ^ (i_max + 1) := pow_pos (by decide) _
          omega), add_zero]
      rw [heq, hR] at hL
      exact one_ne_zero hL
    · let a' : milnorAugIdeal := a + xiSuccPowTwo n k
      have ha' : a'.1 ∈ milnorSubalg (n + 1) :=
        Subalgebra.add_mem _ ha (xiSuccPowTwo_mem_milnorSubalg n k)
      have hdeg' : degM m a'.1 < 2 ^ k := degM_add_xiSuccPowTwo_lt hk (hk ▸ htop)
      have hdiff' : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a' : CobarTerm 1) =
          (∑ x ∈ s, adamsH2Cocycle (n + 1) x) + (w + gCocycle n k) := by
        have hlin : ((1 : ZMod 2) ⊗ₜ[ZMod 2] a' : CobarTerm 1) =
            ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) +
            ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n k : CobarTerm 1) := by
          dsimp only [a']; rw [TensorProduct.tmul_add]
        rw [hlin, map_add, heq]
        change (∑ x ∈ s, adamsH2Cocycle (n + 1) x) + w + gCocycle n k = _
        abel
      have hw' : w + gCocycle n k ∈ subCobar2 n := Submodule.add_mem _ hw (hTrans.g_mem n k hn)
      exact ih (2 ^ k - 1) (by omega) a' (w + gCocycle n k) ha'
        (by show degM m a'.1 ≤ 2 ^ k - 1; omega) hw' hdiff'

private lemma step_h2_indep {n : ℕ} (hn : 1 ≤ n) (hQn : AdamsQnInvariant n)
    (hTrans : AdamsTransgressiveCocycles) :
    ∀ s : Finset AdamsH2Idx, s.Nonempty →
      (∑ x ∈ s, adamsH2Cocycle (n + 1) x) ∉
        (cobarDiff 1) '' (subCobar1 (n + 1) : Set (CobarTerm 1)) := by
  intro s hsne ⟨u, hu, heq⟩
  classical
  let a := TensorProduct.lid (ZMod 2) milnorAugIdeal u
  have hueq : u = ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) := cobarTerm1_eq_one_tmul u
  have ha : a.1 ∈ milnorSubalg (n + 1) := (subCobar1_mem_iff (n + 1) u).mp hu
  rw [hueq] at heq
  let gs : Finset ℕ := s.biUnion (fun x => match x with | .g i => {i} | .hh _ _ _ _ => ∅)
  by_cases hgs : gs.Nonempty
  · let i_max := gs.max' hgs
    have hi_max_mem_gs : i_max ∈ gs := Finset.max'_mem gs hgs
    have hi_mem : AdamsH2Idx.g i_max ∈ s := by
      rw [Finset.mem_biUnion] at hi_max_mem_gs
      rcases hi_max_mem_gs with ⟨x, hx, hmem⟩
      cases x with
      | g i =>
          simp only [Finset.mem_singleton] at hmem
          subst hmem; exact hx
      | hh _ _ _ _ => simp at hmem
    have hi_max : ∀ i : ℕ, AdamsH2Idx.g i ∈ s → i ≤ i_max := by
      intro i hi
      apply Finset.le_max' gs i
      rw [Finset.mem_biUnion]
      exact ⟨AdamsH2Idx.g i, hi, Finset.mem_singleton_self i⟩
    exact no_coboundary_with_g hn hTrans s i_max hi_mem hi_max
      (degM ⟨n + 1, Nat.succ_pos n⟩ a.1) a 0 ha le_rfl (Submodule.zero_mem _)
      (by rw [add_zero]; exact heq)
  · -- No g-terms in s: s consists solely of hh-terms, so sum lies in subCobar2 n
    have hno_g : ∀ x ∈ s, ∀ i : ℕ, x ≠ AdamsH2Idx.g i := by
      intro x hx i hxi
      apply hgs
      refine ⟨i, Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩⟩
      rw [hxi]; exact Finset.mem_singleton_self i
    have hsum_eq_n : (∑ x ∈ s, adamsH2Cocycle (n + 1) x) = ∑ x ∈ s, adamsH2Cocycle n x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      cases x with
      | g i => exact absurd rfl (hno_g (.g i) hx i)
      | hh i j hle hne => rfl
    have hsum_mem : (∑ x ∈ s, adamsH2Cocycle (n + 1) x) ∈ subCobar2 n := by
      refine Submodule.sum_mem _ fun x hx => ?_
      cases x with
      | g i => exact absurd rfl (hno_g (.g i) hx i)
      | hh i j _ _ => exact hTrans.hPair_mem n i j hn
    rcases decomp_of_cobarDiff_mem_subCobar2 hn hTrans (degM ⟨n + 1, Nat.succ_pos n⟩ a.1) a ha le_rfl
        (heq.symm ▸ hsum_mem) with ⟨a₀, T, ha₀, _, ha_eq⟩
    let sT : Finset AdamsH2Idx := T.image AdamsH2Idx.g
    have hdisj : Disjoint s sT := by
      rw [Finset.disjoint_left]
      intro x hx hxT
      rcases Finset.mem_image.mp hxT with ⟨k, _, rfl⟩
      exact hno_g (.g k) hx k rfl
    let s' : Finset AdamsH2Idx := s ∪ sT
    have hs'ne : s'.Nonempty := hsne.mono Finset.subset_union_left
    have hsum_s' : (∑ x ∈ s', adamsH2Cocycle n x) =
        cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a₀ : CobarTerm 1) := by
      rw [Finset.sum_union hdisj, ← hsum_eq_n]
      have hinj : Function.Injective AdamsH2Idx.g := fun _ _ h => AdamsH2Idx.g.inj h
      rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      have hdiff_split : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) =
          cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a₀ : CobarTerm 1) +
          ∑ k ∈ T, gCocycle n k := by
        rw [ha_eq, TensorProduct.tmul_add, map_add, TensorProduct.tmul_sum, map_sum]
        rfl
      rw [heq] at hdiff_split
      have hself := add_self_zmod2_mod (∑ k ∈ T, gCocycle n k)
      calc (∑ x ∈ s, adamsH2Cocycle (n + 1) x) + ∑ k ∈ T, adamsH2Cocycle n (.g k)
          = (cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a₀ : CobarTerm 1) + ∑ k ∈ T, gCocycle n k) +
              ∑ k ∈ T, gCocycle n k := by rw [hdiff_split]; rfl
        _ = cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a₀ : CobarTerm 1) +
              ((∑ k ∈ T, gCocycle n k) + ∑ k ∈ T, gCocycle n k) := by abel
        _ = cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a₀ : CobarTerm 1) := by rw [hself, add_zero]
    have hmem : ((1 : ZMod 2) ⊗ₜ[ZMod 2] a₀ : CobarTerm 1) ∈ subCobar1 n :=
      Submodule.subset_span ⟨a₀, ha₀, rfl⟩
    exact hQn.h2_indep s' hs'ne ⟨_, hmem, hsum_s'.symm⟩

/-- Main deliverable for `M2E5C2`: inductive step for `H¹` spanning and `H²` independence
of `Q_{n+1}` (Adams 1960, Lemma 2.5.3(iii)–(iv)). -/
theorem step_h1_h2_indep : AdamsStepH1H2Indep := by
  intro n hn hQn hTrans
  exact ⟨step_h1_span hn hQn hTrans, step_h2_indep hn hQn hTrans⟩

end HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H1H2Indep
