import HopfInvariantOne.Specs.SecOpsAlgSpanDualCalc
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!

# Milnor-conjugation Poincaré lemma and full jet exactness at every level

This file develops the characteristic-2 Poincaré lemma for the Milnor dual `A*` in the
conjugate generators `ζ_k = χ(ξ_k)` (Adams 1960, §2.4 Theorem 2.4.1 and §4.2 pp. 87–89,
Lemma 2.2.1, dual form).  The divided-power contractions `∂^m` act on the `ζ_k` by
`∂^{2^k - 2^i}(ζ_k) = ζ_i` (and vanish in all other positive degrees); the Frobenius
filtration kernel `K_J` has the explicit monomial description
`monoInK J e : ∀ k ≤ J, 2^(J+1-k) ∣ e_k`, on which every `∂^m` with `1 ≤ m < 2^J` vanishes.

The main new statement `jet_exactness` (at the bottom of the file) gives the **full** jet
lifting statement: if `q ∈ A*_d` is annihilated by `∂^{2^r}` for `r + 2 ≤ N` and by
`∂^{2^N}`, then it lifts along `∂^{2^N}` to `P ∈ A*_{d + 2^N}` annihilated by every
contraction `∂^k` with `1 ≤ k < 2^N`.  This is precisely what is needed for the induction
step card `M10L_SECOPS_ALG_SPAN_P2D_NSQ_JET_STEP`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetStep.Poincare

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SecOpsAlgSpan

section Helpers

/-! ### Basic `ZMod 2` identities -/

private lemma add_self_zmod2 (x : MilnorDual) : x + x = 0 := by
  have h : (2 : ZMod 2) • x = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_smul]
  rw [two_smul] at h
  exact h

private lemma add_eq_zero_iff_eq (x y : MilnorDual) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (· + y) h
    simp only [zero_add, add_assoc, add_self_zmod2, add_zero] at h1
    exact h1
  · rintro rfl; exact add_self_zmod2 x

private lemma add_sq_zmod2 (x y : MilnorDual) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h : (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by ring
  rw [h, add_self_zmod2, add_zero]

private lemma sum_zmod2_sq {ι : Type*} (s : Finset ι) (f : ι → MilnorDual) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq_zmod2, ih]

private lemma sum_zmod2_pow_two_pow {ι : Type*} (s : Finset ι) (f : ι → MilnorDual) :
    ∀ a : ℕ, (∑ i ∈ s, f i) ^ (2 ^ a) = ∑ i ∈ s, (f i) ^ (2 ^ a)
  | 0 => by simp
  | a + 1 => by
    have hpow : ∀ x : MilnorDual, x ^ (2 ^ (a + 1)) = (x ^ (2 ^ a)) ^ 2 := fun x => by
      rw [pow_succ, pow_mul]
    simp_rw [hpow, sum_zmod2_pow_two_pow s f a, sum_zmod2_sq]

/-! ### Part 1: Divided-power Frobenius identities from `DualCalc` -/

private lemma dualContraction_sq (hc : DualCalc) (m : ℕ) (f : MilnorDual) :
    dualContraction m (f ^ 2) = if 2 ∣ m then (dualContraction (m / 2) f) ^ 2 else 0 := by
  rw [pow_two, hc.mul_apply]
  have hpair : ∀ (S : Finset ℕ),
      (∀ i ∈ S, i ≤ m) →
      (∀ i ∈ S, m - i ∈ S) →
      (∑ i ∈ S, dualContraction i f * dualContraction (m - i) f) =
        if 2 ∣ m ∧ m / 2 ∈ S then (dualContraction (m / 2) f) ^ 2 else 0 := by
    intro S hle hsym
    classical
    induction S using Finset.strongInduction with
    | H S ih =>
      by_cases hne : S.Nonempty
      · obtain ⟨a, ha⟩ := hne
        have ham : a ≤ m := hle a ha
        by_cases hmid : a = m - a
        · have hm2 : 2 ∣ m := ⟨a, by omega⟩
          have ha_eq : a = m / 2 := by omega
          have hrec := ih (S.erase a) (Finset.erase_ssubset ha)
            (fun i hi => hle i (Finset.mem_of_mem_erase hi))
            (fun i hi => by
              rw [Finset.mem_erase] at hi ⊢
              exact ⟨by have := hle i hi.2; omega, hsym i hi.2⟩)
          rw [← Finset.add_sum_erase S _ ha, hrec]
          have hnot : ¬ (2 ∣ m ∧ m / 2 ∈ S.erase a) := by
            intro ⟨_, hmem⟩; rw [Finset.mem_erase] at hmem; exact hmem.1 ha_eq.symm
          rw [if_neg hnot, add_zero, if_pos ⟨hm2, ha_eq ▸ ha⟩, ← ha_eq, ← hmid, pow_two]
        · let S' := (S.erase a).erase (m - a)
          have hma : m - a ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hmid, hsym a ha⟩
          have hsub : S' ⊂ S := (Finset.erase_ssubset hma).trans (Finset.erase_ssubset ha)
          have hrec := ih S' hsub
            (fun i hi => hle i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))
            (fun i hi => by
              simp only [S', Finset.mem_erase] at hi ⊢
              have him := hle i hi.2.2
              exact ⟨by omega, by omega, hsym i hi.2.2⟩)
          rw [← Finset.add_sum_erase S _ ha, ← Finset.add_sum_erase (S.erase a) _ hma, hrec]
          have hcomm : dualContraction (m - a) f * dualContraction (m - (m - a)) f =
              dualContraction a f * dualContraction (m - a) f := by
            rw [Nat.sub_sub_self ham, mul_comm]
          rw [← add_assoc, hcomm, add_self_zmod2, zero_add]
          have hiff : (2 ∣ m ∧ m / 2 ∈ S') ↔ (2 ∣ m ∧ m / 2 ∈ S) := by
            simp only [S', Finset.mem_erase]
            constructor
            · rintro ⟨h2, _, _, hm⟩; exact ⟨h2, hm⟩
            · rintro ⟨h2, hm⟩
              refine ⟨h2, ?_, ?_, hm⟩ <;> omega
          by_cases hcond : 2 ∣ m ∧ m / 2 ∈ S
          · rw [if_pos (hiff.mpr hcond), if_pos hcond]
          · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        simp
  have hres := hpair (Finset.range (m + 1))
    (fun i hi => by rw [Finset.mem_range] at hi; omega)
    (fun i hi => by rw [Finset.mem_range] at hi ⊢; omega)
  rw [hres]
  by_cases h2 : 2 ∣ m
  · have hmem : m / 2 ∈ Finset.range (m + 1) := by rw [Finset.mem_range]; omega
    rw [if_pos ⟨h2, hmem⟩, if_pos h2]
  · rw [if_neg (fun h => h2 h.1), if_neg h2]

private lemma dualContraction_pow_two_pow (hc : DualCalc) :
    ∀ (a m : ℕ) (f : MilnorDual),
      dualContraction m (f ^ (2 ^ a)) =
        if 2 ^ a ∣ m then (dualContraction (m / 2 ^ a) f) ^ (2 ^ a) else 0
  | 0, m, f => by simp
  | a + 1, m, f => by
    conv_lhs => rw [pow_succ, pow_mul]
    rw [dualContraction_sq hc]
    by_cases h2 : 2 ∣ m
    · rcases h2 with ⟨t, rfl⟩
      rw [if_pos ⟨t, rfl⟩, Nat.mul_div_cancel_left t (by norm_num),
        dualContraction_pow_two_pow hc a t f]
      have hdvd_iff : 2 ^ (a + 1) ∣ 2 * t ↔ 2 ^ a ∣ t := by
        rw [pow_succ, mul_comm (2 ^ a) 2]
        exact mul_dvd_mul_iff_left (by norm_num)
      by_cases ha : 2 ^ a ∣ t
      · rw [if_pos ha, if_pos (hdvd_iff.mpr ha), ← pow_mul, ← pow_succ]
        congr 2
        rw [pow_succ, mul_comm (2 ^ a) 2, Nat.mul_div_mul_left _ _ (by norm_num)]
      · rw [if_neg ha, if_neg (fun h => ha (hdvd_iff.mp h)), zero_pow (by norm_num)]
    · have ha1 : ¬ 2 ^ (a + 1) ∣ m := by
        intro ⟨q, hq⟩
        apply h2
        refine ⟨2 ^ a * q, ?_⟩
        rw [pow_succ] at hq; linarith
      rw [if_neg h2, if_neg ha1]

private lemma dualContraction_one (hc : DualCalc) :
    ∀ m : ℕ, dualContraction m 1 = if m = 0 then 1 else 0 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => simpa using hc.zero_apply 1
    | succ m' =>
      have hsq := dualContraction_sq hc (m' + 1) 1
      rw [one_pow] at hsq
      rw [hsq, if_neg (Nat.succ_ne_zero m')]
      split_ifs with h2
      · have hlt : (m' + 1) / 2 < m' + 1 := Nat.div_lt_self (Nat.succ_pos _) (by norm_num)
        have hpos : (m' + 1) / 2 ≠ 0 := by omega
        rw [ih _ hlt, if_neg hpos, zero_pow (by norm_num)]
      · rfl

/-! ### Part 2: Conjugate Milnor generators `ζ_k = χ(ξ_k)` and inverse `χ⁻¹` -/

private noncomputable def zeta : ℕ → MilnorDual
  | 0 => 1
  | k + 1 =>
    (Finset.range (k + 1)).attach.sum fun ⟨i, hi⟩ =>
      have : i < k + 1 := Finset.mem_range.mp hi
      (zeta i) ^ (2 ^ (k + 1 - i)) * xi (k + 1 - i)

private noncomputable def invImg : ℕ → MilnorDual
  | 0 => 1
  | k + 1 =>
    xi (k + 1) +
      (Finset.Ico 1 (k + 1)).attach.sum fun ⟨i, hi⟩ =>
        have : k + 1 - i < k + 1 := by
          have := (Finset.mem_Ico.mp hi).1; omega
        (xi i) ^ (2 ^ (k + 1 - i)) * invImg (k + 1 - i)

private lemma zeta_zero : zeta 0 = 1 := by rw [zeta]

private lemma zeta_succ (k : ℕ) :
    zeta (k + 1) = ∑ i ∈ Finset.range (k + 1), (zeta i) ^ (2 ^ (k + 1 - i)) * xi (k + 1 - i) := by
  rw [zeta]
  exact Finset.sum_attach (Finset.range (k + 1)) (fun i => (zeta i) ^ (2 ^ (k + 1 - i)) * xi (k + 1 - i))

private lemma invImg_zero : invImg 0 = 1 := by rw [invImg]

private lemma invImg_succ (k : ℕ) :
    invImg (k + 1) = xi (k + 1) +
      ∑ i ∈ Finset.Ico 1 (k + 1), (xi i) ^ (2 ^ (k + 1 - i)) * invImg (k + 1 - i) := by
  rw [invImg]
  congr 1
  exact Finset.sum_attach (Finset.Ico 1 (k + 1)) (fun i => (xi i) ^ (2 ^ (k + 1 - i)) * invImg (k + 1 - i))

private noncomputable def chi : MilnorDual →ₐ[ZMod 2] MilnorDual :=
  MvPolynomial.aeval (fun k : ℕ+ => zeta (k : ℕ))

private noncomputable def chiInv : MilnorDual →ₐ[ZMod 2] MilnorDual :=
  MvPolynomial.aeval (fun k : ℕ+ => invImg (k : ℕ))

private lemma chi_xi (k : ℕ) : chi (xi k) = zeta k := by
  cases k with
  | zero => simp [xi_zero, zeta_zero]
  | succ k => simp [chi, xi_pos (Nat.succ_pos k)]

private lemma chiInv_xi (k : ℕ) : chiInv (xi k) = invImg k := by
  cases k with
  | zero => simp [xi_zero, invImg_zero]
  | succ k => simp [chiInv, xi_pos (Nat.succ_pos k)]

private lemma chi_invImg : ∀ k : ℕ, chi (invImg k) = xi k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [invImg_zero, xi_zero]
    | succ k =>
      rw [invImg_succ, map_add, chi_xi, map_sum]
      have hsum : ∑ i ∈ Finset.Ico 1 (k + 1),
          chi ((xi i) ^ (2 ^ (k + 1 - i)) * invImg (k + 1 - i)) =
          ∑ i ∈ Finset.Ico 1 (k + 1), (zeta i) ^ (2 ^ (k + 1 - i)) * xi (k + 1 - i) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mem_Ico] at hi
        rw [map_mul, map_pow, chi_xi, ih (k + 1 - i) (by omega)]
      rw [hsum, zeta_succ]
      have hsplit : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp), zeta_zero, one_pow, one_mul, Nat.sub_zero,
        add_assoc, add_self_zmod2, add_zero]

private lemma chiInv_zeta : ∀ k : ℕ, chiInv (zeta k) = xi k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [zeta_zero, xi_zero]
    | succ k =>
      rw [zeta_succ, map_sum]
      have hsplit : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp), zeta_zero, one_pow, one_mul, Nat.sub_zero,
        chiInv_xi, invImg_succ]
      have hsum : ∑ i ∈ Finset.Ico 1 (k + 1),
          chiInv ((zeta i) ^ (2 ^ (k + 1 - i)) * xi (k + 1 - i)) =
          ∑ i ∈ Finset.Ico 1 (k + 1), (xi i) ^ (2 ^ (k + 1 - i)) * invImg (k + 1 - i) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mem_Ico] at hi
        rw [map_mul, map_pow, ih i (by omega), chiInv_xi]
      rw [hsum, add_assoc, add_self_zmod2, add_zero]

private lemma chi_chiInv (p : MilnorDual) : chi (chiInv p) = p := by
  have h : chi.comp chiInv = AlgHom.id (ZMod 2) MilnorDual := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, AlgHom.id_apply, chiInv, MvPolynomial.aeval_X]
    rw [chi_invImg, xi_pos k.pos]
    rfl
  exact AlgHom.congr_fun h p

private lemma chiInv_chi (p : MilnorDual) : chiInv (chi p) = p := by
  have h : chiInv.comp chi = AlgHom.id (ZMod 2) MilnorDual := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, AlgHom.id_apply, chi, MvPolynomial.aeval_X]
    rw [chiInv_zeta, xi_pos k.pos]
    rfl
  exact AlgHom.congr_fun h p

/-! ### Homogeneity of `chi` and `chiInv` -/

private lemma xi_mem_degreePiece (k : ℕ) : xi k ∈ milnorDegreePiece (2 ^ k - 1) := by
  cases k with
  | zero =>
    change MvPolynomial.IsWeightedHomogeneous milnorVarDeg (1 : MilnorDual) 0
    exact MvPolynomial.isWeightedHomogeneous_one (ZMod 2) milnorVarDeg
  | succ k =>
    rw [xi_pos (Nat.succ_pos k)]
    change MvPolynomial.IsWeightedHomogeneous milnorVarDeg (MvPolynomial.X ⟨k + 1, Nat.succ_pos k⟩)
      (milnorVarDeg ⟨k + 1, Nat.succ_pos k⟩)
    exact MvPolynomial.isWeightedHomogeneous_X (ZMod 2) milnorVarDeg ⟨k + 1, Nat.succ_pos k⟩

private lemma mul_mem_degreePiece {a b : ℕ} {p q : MilnorDual}
    (hp : p ∈ milnorDegreePiece a) (hq : q ∈ milnorDegreePiece b) :
    p * q ∈ milnorDegreePiece (a + b) :=
  MvPolynomial.IsWeightedHomogeneous.mul hp hq

private lemma pow_mem_degreePiece {a : ℕ} {p : MilnorDual} (hp : p ∈ milnorDegreePiece a) (n : ℕ) :
    p ^ n ∈ milnorDegreePiece (a * n) := by
  simpa [smul_eq_mul, mul_comm] using MvPolynomial.IsWeightedHomogeneous.pow hp n

private lemma zeta_mem_degreePiece : ∀ k : ℕ, zeta k ∈ milnorDegreePiece (2 ^ k - 1) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      simpa [zeta_zero] using xi_mem_degreePiece 0
    | succ k =>
      rw [zeta_succ]
      refine Submodule.sum_mem _ (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      have h1 := pow_mem_degreePiece (ih i (by omega)) (2 ^ (k + 1 - i))
      have h2 := xi_mem_degreePiece (k + 1 - i)
      have hmul := mul_mem_degreePiece h1 h2
      have hdeg : (2 ^ i - 1) * 2 ^ (k + 1 - i) + (2 ^ (k + 1 - i) - 1) = 2 ^ (k + 1) - 1 := by
        have hpos1 : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by norm_num)
        have hpos2 : 1 ≤ 2 ^ (k + 1 - i) := Nat.one_le_pow _ _ (by norm_num)
        have hpow : 2 ^ i * 2 ^ (k + 1 - i) = 2 ^ (k + 1) := by
          rw [← pow_add]; congr 1; omega
        zify [hpos1, hpos2, Nat.one_le_pow (k + 1) 2 (by norm_num)]
        have hpowZ : (2 : ℤ) ^ i * (2 : ℤ) ^ (k + 1 - i) = (2 : ℤ) ^ (k + 1) := by exact_mod_cast hpow
        linarith
      rwa [hdeg] at hmul

private lemma invImg_mem_degreePiece : ∀ k : ℕ, invImg k ∈ milnorDegreePiece (2 ^ k - 1) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simpa [invImg_zero] using xi_mem_degreePiece 0
    | succ k =>
      rw [invImg_succ]
      refine Submodule.add_mem _ (xi_mem_degreePiece (k + 1)) (Submodule.sum_mem _ (fun i hi => ?_))
      rw [Finset.mem_Ico] at hi
      have h1 := pow_mem_degreePiece (xi_mem_degreePiece i) (2 ^ (k + 1 - i))
      have h2 := ih (k + 1 - i) (by omega)
      have hmul := mul_mem_degreePiece h1 h2
      have hdeg : (2 ^ i - 1) * 2 ^ (k + 1 - i) + (2 ^ (k + 1 - i) - 1) = 2 ^ (k + 1) - 1 := by
        have hpos1 : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by norm_num)
        have hpos2 : 1 ≤ 2 ^ (k + 1 - i) := Nat.one_le_pow _ _ (by norm_num)
        have hpow : 2 ^ i * 2 ^ (k + 1 - i) = 2 ^ (k + 1) := by
          rw [← pow_add]; congr 1; omega
        zify [hpos1, hpos2, Nat.one_le_pow (k + 1) 2 (by norm_num)]
        have hpowZ : (2 : ℤ) ^ i * (2 : ℤ) ^ (k + 1 - i) = (2 : ℤ) ^ (k + 1) := by exact_mod_cast hpow
        linarith
      rwa [hdeg] at hmul

private lemma aeval_mem_degreePiece {f : ℕ+ → MilnorDual}
    (hf : ∀ k : ℕ+, f k ∈ milnorDegreePiece (milnorVarDeg k))
    {d : ℕ} {p : MilnorDual} (hp : p ∈ milnorDegreePiece d) :
    MvPolynomial.aeval f p ∈ milnorDegreePiece d := by
  have hmono : ∀ e : ℕ+ →₀ ℕ, Finsupp.weight milnorVarDeg e = d →
      MvPolynomial.aeval f (MvPolynomial.monomial e (1 : ZMod 2)) ∈ milnorDegreePiece d := by
    intro e he
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    have hprod : ∀ s : Finset ℕ+,
        (∏ k ∈ s, f k ^ e k) ∈ milnorDegreePiece (∑ k ∈ s, milnorVarDeg k * e k) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty]
        exact MvPolynomial.isWeightedHomogeneous_one (ZMod 2) milnorVarDeg
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact mul_mem_degreePiece (pow_mem_degreePiece (hf a) (e a)) ih
    have h := hprod e.support
    have hw : (∑ k ∈ e.support, milnorVarDeg k * e k) = d := by
      rw [← he, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl (fun k _ => by simp [smul_eq_mul, mul_comm])
    rw [hw] at h
    exact h
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ (fun e he => ?_)
  have hwe : Finsupp.weight milnorVarDeg e = d := hp (MvPolynomial.mem_support_iff.mp he)
  have hc : MvPolynomial.monomial e (MvPolynomial.coeff e p) =
      MvPolynomial.coeff e p • MvPolynomial.monomial e (1 : ZMod 2) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hc, map_smul]
  exact Submodule.smul_mem _ _ (hmono e hwe)

private lemma chi_mem_degreePiece {d : ℕ} {p : MilnorDual} (hp : p ∈ milnorDegreePiece d) :
    chi p ∈ milnorDegreePiece d :=
  aeval_mem_degreePiece (fun k => zeta_mem_degreePiece (k : ℕ)) hp

private lemma chiInv_mem_degreePiece {d : ℕ} {p : MilnorDual} (hp : p ∈ milnorDegreePiece d) :
    chiInv p ∈ milnorDegreePiece d :=
  aeval_mem_degreePiece (fun k => invImg_mem_degreePiece (k : ℕ)) hp

/-! ### Action of `dualContraction` on `zeta` -/

private lemma dualContraction_mul_xi (hc : DualCalc) (m j : ℕ) (hj : 1 ≤ j) (f : MilnorDual) :
    dualContraction m (f * xi j) =
      dualContraction m f * xi j +
        (if m = 0 then 0 else dualContraction (m - 1) f * (xi (j - 1)) ^ 2) := by
  rw [hc.mul_apply]
  cases m with
  | zero =>
    simp [hc.zero_apply, hc.xi_apply j 0 hj]
  | succ m =>
    have hsplit : Finset.range (m + 2) = insert (m + 1) (insert m (Finset.range m)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hrest : ∑ i ∈ Finset.range m, dualContraction i f * dualContraction (m + 1 - i) (xi j) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      rw [hc.xi_apply j (m + 1 - i) hj, if_neg (by omega), if_neg (by omega), mul_zero]
    rw [hrest, add_zero, Nat.sub_self, hc.xi_apply j 0 hj, if_pos rfl,
      show m + 1 - m = 1 by omega, hc.xi_apply j 1 hj, if_neg (by norm_num), if_pos rfl,
      if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel]

private lemma pow_two_sub_eq_iff {k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    2 ^ k - 2 ^ i = 2 ^ k - 2 ^ j ↔ i = j := by
  constructor
  · intro h
    have h1 : 2 ^ i ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hi
    have h2 : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hj
    have heq : 2 ^ i = 2 ^ j := by omega
    exact Nat.pow_right_injective (by norm_num) heq
  · rintro rfl; rfl

private lemma dualContraction_zeta_aux (hc : DualCalc) :
    ∀ k : ℕ,
      (∀ i ≤ k, dualContraction (2 ^ k - 2 ^ i) (zeta k) = zeta i) ∧
      (∀ m : ℕ, (∀ i ≤ k, m ≠ 2 ^ k - 2 ^ i) → dualContraction m (zeta k) = 0) := by
  classical
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      constructor
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0; simpa [zeta_zero] using hc.zero_apply 1
      · intro m hm
        have hm0 : m ≠ 0 := hm 0 le_rfl
        rw [zeta_zero, dualContraction_one hc, if_neg hm0]
    | succ k' =>
      have hmain : ∀ m : ℕ,
          dualContraction m (zeta (k' + 1)) =
            if m = 0 then zeta (k' + 1)
            else if h : ∃ r ≤ k', m = 2 ^ (k' + 1) - 2 ^ r then
              zeta (Classical.choose h)
            else 0 := by
        intro m
        cases m with
        | zero => simpa using hc.zero_apply (zeta (k' + 1))
        | succ m' =>
          rw [if_neg (Nat.succ_ne_zero m'), zeta_succ, map_sum]
          have hterm : ∀ i ∈ Finset.range (k' + 1),
              dualContraction (m' + 1) ((zeta i) ^ (2 ^ (k' + 1 - i)) * xi (k' + 1 - i)) =
                dualContraction (m' + 1) ((zeta i) ^ (2 ^ (k' + 1 - i))) * xi (k' + 1 - i) +
                  dualContraction m' ((zeta i) ^ (2 ^ (k' + 1 - i))) * (xi (k' - i)) ^ 2 := by
            intro i hi
            rw [Finset.mem_range] at hi
            rw [dualContraction_mul_xi hc (m' + 1) (k' + 1 - i) (by omega),
              if_neg (Nat.succ_ne_zero m'), Nat.add_sub_cancel,
              show k' + 1 - i - 1 = k' - i by omega]
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
          have hsum1 : ∑ i ∈ Finset.range (k' + 1),
                dualContraction (m' + 1) ((zeta i) ^ (2 ^ (k' + 1 - i))) * xi (k' + 1 - i) =
              if h : ∃ r, 1 ≤ r ∧ r ≤ k' ∧ m' + 1 = 2 ^ (k' + 1) - 2 ^ r then
                zeta (Classical.choose h)
              else 0 := by
            by_cases h1 : ∃ r, 1 ≤ r ∧ r ≤ k' ∧ m' + 1 = 2 ^ (k' + 1) - 2 ^ r
            · rw [dif_pos h1]
              set r := Classical.choose h1
              obtain ⟨hr1, hrk, hm_eq⟩ := Classical.choose_spec h1
              have hpiece : ∀ i ∈ Finset.range (k' + 1),
                  dualContraction (m' + 1) ((zeta i) ^ (2 ^ (k' + 1 - i))) * xi (k' + 1 - i) =
                    if k' + 1 - r ≤ i then
                      (zeta (i - (k' + 1 - r))) ^ (2 ^ (k' + 1 - i)) * xi (k' + 1 - i)
                    else 0 := by
                intro i hi
                rw [Finset.mem_range] at hi
                rw [dualContraction_pow_two_pow hc]
                by_cases hir : k' + 1 - r ≤ i
                · rw [if_pos hir]
                  have hd : 2 ^ (k' + 1 - i) ∣ m' + 1 := by
                    rw [hm_eq]
                    exact Nat.dvd_sub' (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 2 (by omega))
                  rw [if_pos hd]
                  have hdiv : (m' + 1) / 2 ^ (k' + 1 - i) = 2 ^ i - 2 ^ (i - (k' + 1 - r)) := by
                    have hpow1 : 2 ^ (k' + 1) = 2 ^ (k' + 1 - i) * 2 ^ i := by
                      rw [← pow_add]; congr 1; omega
                    have hpow2 : 2 ^ r = 2 ^ (k' + 1 - i) * 2 ^ (i - (k' + 1 - r)) := by
                      rw [← pow_add]; congr 1; omega
                    have hsub : m' + 1 = 2 ^ (k' + 1 - i) * (2 ^ i - 2 ^ (i - (k' + 1 - r))) := by
                      rw [Nat.mul_sub, ← hpow1, ← hpow2]; exact hm_eq
                    rw [hsub, Nat.mul_div_cancel_left _ (pow_pos (by norm_num) _)]
                  rw [hdiv, (ih i (by omega)).1 (i - (k' + 1 - r)) (by omega)]
                · rw [if_neg hir]
                  split_ifs with hd
                  · exfalso
                    rw [hm_eq] at hd
                    have h1' : 2 ^ (k' + 1 - i) ∣ 2 ^ (k' + 1) := Nat.pow_dvd_pow 2 (by omega)
                    have hle : 2 ^ r ≤ 2 ^ (k' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
                    have h2' : 2 ^ (k' + 1 - i) ∣ 2 ^ r :=
                      (Nat.dvd_add_right hd).mp (by rwa [Nat.sub_add_cancel hle])
                    have hle_exp : k' + 1 - i ≤ r := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h2'
                    omega
                  · simp
              rw [Finset.sum_congr rfl hpiece, ← Finset.sum_filter]
              obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
              rw [hr', zeta_succ]
              refine Finset.sum_bij (fun i _ => i - (k' + 1 - (r' + 1))) ?_ ?_ ?_ ?_
              · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi; rw [Finset.mem_range]; dsimp only; omega
              · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_filter, Finset.mem_range] at hi1 hi2; dsimp only at h; omega
              · intro t ht; rw [Finset.mem_range] at ht
                exact ⟨t + (k' + 1 - (r' + 1)), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by dsimp only; omega⟩
              · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi
                dsimp only
                have he1 : k' + 1 - i = r' + 1 - (i - (k' + 1 - (r' + 1))) := by omega
                rw [he1]
            · rw [dif_neg h1]
              refine Finset.sum_eq_zero (fun i hi => ?_)
              rw [Finset.mem_range] at hi
              rw [dualContraction_pow_two_pow hc]
              split_ifs with hd
              · have hne : ∀ j ≤ i, (m' + 1) / 2 ^ (k' + 1 - i) ≠ 2 ^ i - 2 ^ j := by
                  intro j hj heq
                  have hm_val : m' + 1 = 2 ^ (k' + 1) - 2 ^ (k' + 1 - i + j) := by
                    rcases hd with ⟨q, hq⟩
                    rw [hq, Nat.mul_div_cancel_left _ (pow_pos (by norm_num) _)] at heq
                    rw [hq, heq, Nat.mul_sub, ← pow_add, ← pow_add]
                    congr 2; omega
                  have hlt : j < i := by
                    by_contra hge
                    have hje : j = i := by omega
                    rw [hje, Nat.sub_self] at heq
                    rcases hd with ⟨q, hq⟩
                    rw [hq, Nat.mul_div_cancel_left _ (pow_pos (by norm_num) _)] at heq
                    rw [heq, mul_zero] at hq; omega
                  exact h1 ⟨k' + 1 - i + j, by omega, by omega, hm_val⟩
                rw [(ih i (by omega)).2 _ hne, zero_pow (pow_ne_zero _ (by norm_num)), zero_mul]
              · simp
          have hsum2 : ∑ i ∈ Finset.range (k' + 1),
                dualContraction m' ((zeta i) ^ (2 ^ (k' + 1 - i))) * (xi (k' - i)) ^ 2 =
              if m' + 1 = 2 ^ (k' + 1) - 1 then 1 else 0 := by
            by_cases hm_top : m' + 1 = 2 ^ (k' + 1) - 1
            · rw [if_pos hm_top]
              have hm'_eq : m' = 2 ^ (k' + 1) - 2 := by
                have : 2 ≤ 2 ^ (k' + 1) := by
                  have := Nat.one_le_pow k' 2 (by norm_num); rw [pow_succ]; omega
                omega
              have hpiece : ∀ i ∈ Finset.range (k' + 1),
                  dualContraction m' ((zeta i) ^ (2 ^ (k' + 1 - i))) * (xi (k' - i)) ^ 2 =
                    if i = k' then 1 else 0 := by
                intro i hi
                rw [Finset.mem_range] at hi
                rw [dualContraction_pow_two_pow hc]
                by_cases hik : i = k'
                · rw [hik, if_pos rfl, show k' + 1 - k' = 1 by omega, pow_one, Nat.sub_self, xi_zero,
                    one_pow, mul_one]
                  have hd : 2 ∣ m' := by
                    rw [hm'_eq, pow_succ]
                    exact ⟨2 ^ k' - 1, by have := Nat.one_le_pow k' 2 (by norm_num); omega⟩
                  rw [if_pos hd]
                  have hdiv : m' / 2 = 2 ^ k' - 2 ^ 0 := by
                    rw [hm'_eq, pow_succ, pow_zero]
                    have := Nat.one_le_pow k' 2 (by norm_num); omega
                  rw [hdiv, (ih k' (by omega)).1 0 (Nat.zero_le _), zeta_zero, one_pow]
                · rw [if_neg hik]
                  split_ifs with hd
                  · exfalso
                    have h4 : 4 ∣ m' := dvd_trans (Nat.pow_dvd_pow 2 (show 2 ≤ k' + 1 - i by omega)) hd
                    rw [hm'_eq] at h4
                    have h4_pow : 4 ∣ 2 ^ (k' + 1) := Nat.pow_dvd_pow 2 (show 2 ≤ k' + 1 by omega)
                    have h2_le : 2 ≤ 2 ^ (k' + 1) := by
                      have := Nat.one_le_pow k' 2 (by norm_num); rw [pow_succ]; omega
                    have h4_2 : 4 ∣ 2 := (Nat.dvd_add_right h4).mp (by rwa [Nat.sub_add_cancel h2_le])
                    omega
                  · simp
              rw [Finset.sum_congr rfl hpiece, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (Nat.lt_succ_self k'))]
            · rw [if_neg hm_top]
              by_cases h2 : ∃ r, 2 ≤ r ∧ r ≤ k' + 1 ∧ m' = 2 ^ (k' + 1) - 2 ^ r
              · rcases h2 with ⟨r, hr2, hrk, hm'_eq⟩
                obtain ⟨r'', rfl⟩ : ∃ r'', r = r'' + 2 := ⟨r - 2, by omega⟩
                have hpiece : ∀ i ∈ Finset.range (k' + 1),
                    dualContraction m' ((zeta i) ^ (2 ^ (k' + 1 - i))) * (xi (k' - i)) ^ 2 =
                      if k' + 1 - (r'' + 2) ≤ i then
                        (zeta (i - (k' + 1 - (r'' + 2)))) ^ (2 ^ (k' + 1 - i)) * (xi (k' - i)) ^ 2
                      else 0 := by
                  intro i hi
                  rw [Finset.mem_range] at hi
                  rw [dualContraction_pow_two_pow hc]
                  by_cases hir : k' + 1 - (r'' + 2) ≤ i
                  · rw [if_pos hir]
                    have hd : 2 ^ (k' + 1 - i) ∣ m' := by
                      rw [hm'_eq]
                      exact Nat.dvd_sub' (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 2 (by omega))
                    rw [if_pos hd]
                    have hdiv : m' / 2 ^ (k' + 1 - i) = 2 ^ i - 2 ^ (i - (k' + 1 - (r'' + 2))) := by
                      rw [hm'_eq]
                      have hpow1 : 2 ^ (k' + 1) = 2 ^ (k' + 1 - i) * 2 ^ i := by
                        rw [← pow_add]; congr 1; omega
                      have hpow2 : 2 ^ (r'' + 2) = 2 ^ (k' + 1 - i) * 2 ^ (i - (k' + 1 - (r'' + 2))) := by
                        rw [← pow_add]; congr 1; omega
                      rw [hpow1, hpow2, ← Nat.mul_sub, Nat.mul_div_cancel_left _ (pow_pos (by norm_num) _)]
                    rw [hdiv, (ih i (by omega)).1 (i - (k' + 1 - (r'' + 2))) (by omega)]
                  · rw [if_neg hir]
                    split_ifs with hd
                    · exfalso
                      rw [hm'_eq] at hd
                      have h1' : 2 ^ (k' + 1 - i) ∣ 2 ^ (k' + 1) := Nat.pow_dvd_pow 2 (by omega)
                      have hle : 2 ^ (r'' + 2) ≤ 2 ^ (k' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
                      have h2' : 2 ^ (k' + 1 - i) ∣ 2 ^ (r'' + 2) :=
                        (Nat.dvd_add_right hd).mp (by rwa [Nat.sub_add_cancel hle])
                      have hle_exp : k' + 1 - i ≤ r'' + 2 := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h2'
                      omega
                    · simp
                rw [Finset.sum_congr rfl hpiece, ← Finset.sum_filter]
                have hbij : ∑ i ∈ (Finset.range (k' + 1)).filter (fun i => k' + 1 - (r'' + 2) ≤ i),
                      (zeta (i - (k' + 1 - (r'' + 2)))) ^ (2 ^ (k' + 1 - i)) * (xi (k' - i)) ^ 2 =
                    ∑ t ∈ Finset.range (r'' + 2), (zeta t) ^ (2 ^ (r'' + 2 - t)) * (xi (r'' + 1 - t)) ^ 2 := by
                  refine Finset.sum_bij (fun i _ => i - (k' + 1 - (r'' + 2))) ?_ ?_ ?_ ?_
                  · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi; rw [Finset.mem_range]; dsimp only; omega
                  · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_filter, Finset.mem_range] at hi1 hi2; dsimp only at h; omega
                  · intro t ht; rw [Finset.mem_range] at ht
                    exact ⟨t + (k' + 1 - (r'' + 2)), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by dsimp only; omega⟩
                  · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi
                    dsimp only
                    have he1 : k' + 1 - i = r'' + 2 - (i - (k' + 1 - (r'' + 2))) := by omega
                    have he2 : k' - i = r'' + 1 - (i - (k' + 1 - (r'' + 2))) := by omega
                    rw [he1, he2]
                rw [hbij, Finset.sum_range_succ, Nat.sub_self, xi_zero, one_pow, mul_one,
                  show r'' + 2 - (r'' + 1) = 1 by omega, pow_one]
                have hsq_eq : ∑ t ∈ Finset.range (r'' + 1),
                    (zeta t) ^ (2 ^ (r'' + 2 - t)) * (xi (r'' + 1 - t)) ^ 2 = (zeta (r'' + 1)) ^ 2 := by
                  rw [zeta_succ, sum_zmod2_sq]
                  refine Finset.sum_congr rfl (fun t ht => ?_)
                  rw [Finset.mem_range] at ht
                  rw [mul_pow, ← pow_mul, ← pow_succ]
                  have he : r'' + 2 - t = r'' + 1 - t + 1 := by omega
                  rw [he]
                rw [hsq_eq, add_self_zmod2]
              · refine Finset.sum_eq_zero (fun i hi => ?_)
                rw [Finset.mem_range] at hi
                rw [dualContraction_pow_two_pow hc]
                split_ifs with hd
                · have hne : ∀ j ≤ i, m' / 2 ^ (k' + 1 - i) ≠ 2 ^ i - 2 ^ j := by
                    intro j hj heq
                    have hm_val : m' = 2 ^ (k' + 1) - 2 ^ (k' + 1 - i + j) := by
                      rcases hd with ⟨q, hq⟩
                      rw [hq, Nat.mul_div_cancel_left _ (pow_pos (by norm_num) _)] at heq
                      rw [hq, heq, Nat.mul_sub, ← pow_add, ← pow_add]
                      congr 2; omega
                    by_cases hr1 : k' + 1 - i + j = 1
                    · apply hm_top
                      rw [hm_val, hr1, pow_one]
                      have : 2 ≤ 2 ^ (k' + 1) := by
                        have := Nat.one_le_pow k' 2 (by norm_num); rw [pow_succ]; omega
                      omega
                    · exact h2 ⟨k' + 1 - i + j, by omega, by omega, hm_val⟩
                  rw [(ih i (by omega)).2 _ hne, zero_pow (pow_ne_zero _ (by norm_num)), zero_mul]
                · simp
          rw [hsum1, hsum2]
          by_cases h0 : m' + 1 = 2 ^ (k' + 1) - 1
          · rw [if_pos h0]
            have h1_neg : ¬ ∃ r, 1 ≤ r ∧ r ≤ k' ∧ m' + 1 = 2 ^ (k' + 1) - 2 ^ r := by
              rintro ⟨r, hr1, hrk, heq⟩
              rw [h0, show (1 : ℕ) = 2 ^ 0 by rfl] at heq
              have := (pow_two_sub_eq_iff (Nat.zero_le (k' + 1)) (by omega)).mp heq
              omega
            rw [dif_neg h1_neg, zero_add]
            have hex : ∃ r ≤ k', m' + 1 = 2 ^ (k' + 1) - 2 ^ r := ⟨0, Nat.zero_le _, by simpa using h0⟩
            rw [dif_pos hex]
            have hr0 : Classical.choose hex = 0 := by
              have hs := Classical.choose_spec hex
              have heq : 2 ^ (k' + 1) - 2 ^ (Classical.choose hex) = 2 ^ (k' + 1) - 2 ^ 0 := by
                simpa [← h0] using hs.2.symm
              exact (pow_two_sub_eq_iff (by omega) (Nat.zero_le _)).mp heq
            rw [hr0, zeta_zero]
          · rw [if_neg h0, add_zero]
            by_cases h1 : ∃ r, 1 ≤ r ∧ r ≤ k' ∧ m' + 1 = 2 ^ (k' + 1) - 2 ^ r
            · rw [dif_pos h1]
              have hex : ∃ r ≤ k', m' + 1 = 2 ^ (k' + 1) - 2 ^ r := by
                rcases h1 with ⟨r, _, hrk, heq⟩; exact ⟨r, hrk, heq⟩
              rw [dif_pos hex]
              congr 1
              have hs1 := Classical.choose_spec h1
              have hs2 := Classical.choose_spec hex
              exact (pow_two_sub_eq_iff (by omega) (by omega)).mp (hs1.2.2.symm.trans hs2.2)
            · rw [dif_neg h1]
              have hex_neg : ¬ ∃ r ≤ k', m' + 1 = 2 ^ (k' + 1) - 2 ^ r := by
                rintro ⟨r, hrk, heq⟩
                by_cases hr0 : r = 0
                · subst hr0; exact h0 (by simpa using heq)
                · exact h1 ⟨r, by omega, hrk, heq⟩
              rw [dif_neg hex_neg]
      constructor
      · intro i hi
        rw [hmain]
        by_cases hik : i = k' + 1
        · subst hik; simp
        · have hne0 : 2 ^ (k' + 1) - 2 ^ i ≠ 0 := by
            have : 2 ^ i < 2 ^ (k' + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
            omega
          rw [if_neg hne0]
          have hex : ∃ r ≤ k', 2 ^ (k' + 1) - 2 ^ i = 2 ^ (k' + 1) - 2 ^ r := ⟨i, by omega, rfl⟩
          rw [dif_pos hex]
          congr 1
          have hs := Classical.choose_spec hex
          exact ((pow_two_sub_eq_iff (by omega) (by omega)).mp hs.2).symm
      · intro m hm
        rw [hmain]
        have hm0 : m ≠ 0 := by
          have := hm (k' + 1) le_rfl; simpa using this
        rw [if_neg hm0]
        have hex_neg : ¬ ∃ r ≤ k', m = 2 ^ (k' + 1) - 2 ^ r := by
          rintro ⟨r, hrk, heq⟩; exact hm r (by omega) heq
        rw [dif_neg hex_neg]

/-! ### Part 3: Transported operators `D` and `Dp` on `MilnorDual` -/

private noncomputable def D (m : ℕ) : MilnorDual →ₗ[ZMod 2] MilnorDual :=
  chiInv.toLinearMap.comp ((dualContraction m).comp chi.toLinearMap)

private noncomputable def Dp (r : ℕ) : MilnorDual →ₗ[ZMod 2] MilnorDual :=
  D (2 ^ r)

private lemma D_zero (hc : DualCalc) (p : MilnorDual) : D 0 p = p := by
  simp [D, hc.zero_apply, chiInv_chi]

private lemma D_mul (hc : DualCalc) (m : ℕ) (p q : MilnorDual) :
    D m (p * q) = ∑ i ∈ Finset.range (m + 1), D i p * D (m - i) q := by
  simp only [D, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, hc.mul_apply, map_sum]

private lemma D_one (hc : DualCalc) (m : ℕ) : D m 1 = if m = 0 then 1 else 0 := by
  simp only [D, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, dualContraction_one hc]
  split_ifs <;> simp

private lemma D_pow_two_pow (hc : DualCalc) (a m : ℕ) (p : MilnorDual) :
    D m (p ^ (2 ^ a)) = if 2 ^ a ∣ m then (D (m / 2 ^ a) p) ^ (2 ^ a) else 0 := by
  simp only [D, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_pow,
    dualContraction_pow_two_pow hc]
  split_ifs <;> simp

private lemma D_xi_of_lt (hc : DualCalc) {k m : ℕ} (hk : 1 ≤ k) (hm1 : 1 ≤ m) (hmlt : m < 2 ^ (k - 1)) :
    D m (xi k) = 0 := by
  simp only [D, LinearMap.comp_apply, AlgHom.toLinearMap_apply, chi_xi]
  have hne : ∀ i ≤ k, m ≠ 2 ^ k - 2 ^ i := by
    intro i hi heq
    by_cases hik : i = k
    · subst hik; simp at heq; omega
    · have hle : 2 ^ i ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [pow_succ, mul_comm, Nat.add_sub_cancel]
      omega
  rw [(dualContraction_zeta_aux hc k).2 m hne, map_zero]

private lemma D_xi_self (hc : DualCalc) {k : ℕ} (hk : 1 ≤ k) :
    D (2 ^ (k - 1)) (xi k) = xi (k - 1) := by
  simp only [D, LinearMap.comp_apply, AlgHom.toLinearMap_apply, chi_xi]
  have hsub : 2 ^ (k - 1) = 2 ^ k - 2 ^ (k - 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ, Nat.add_sub_cancel]; omega
  rw [hsub, (dualContraction_zeta_aux hc k).1 (k - 1) (by omega), chiInv_zeta]

private lemma D_xi_two_pow (hc : DualCalc) {k : ℕ} (_hk : 1 ≤ k) :
    D (2 ^ k) (xi k) = 0 := by
  simp only [D, LinearMap.comp_apply, AlgHom.toLinearMap_apply, chi_xi]
  have hne : ∀ i ≤ k, 2 ^ k ≠ 2 ^ k - 2 ^ i := by
    intro i hi heq
    have hpos : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by norm_num)
    have hle : 2 ^ i ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hi
    omega
  rw [(dualContraction_zeta_aux hc k).2 (2 ^ k) hne, map_zero]

/-! ### Part 4: Bitwise helpers & action of `D` on powers and monomials -/

private lemma testBit_iff_div_mod (n a : ℕ) : n.testBit a = true ↔ (n / 2 ^ a) % 2 = 1 := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.land_comm, Nat.and_one_is_mod]
  have hlt : (n / 2 ^ a) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rcases (show (n / 2 ^ a) % 2 = 0 ∨ (n / 2 ^ a) % 2 = 1 by omega) with h | h <;> simp [h]

private lemma testBit_false_iff_div_mod (n a : ℕ) : n.testBit a = false ↔ (n / 2 ^ a) % 2 = 0 := by
  rw [Bool.eq_false_iff, ne_eq, testBit_iff_div_mod]
  have hlt : (n / 2 ^ a) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  omega

private lemma testBit_eq_of_div_eq {x y b : ℕ} (h : x / 2 ^ b = y / 2 ^ b) :
    x.testBit b = y.testBit b := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, h]

private lemma dvd_pow_two_succ_iff {n a : ℕ} (h : 2 ^ a ∣ n) :
    2 ^ (a + 1) ∣ n ↔ n.testBit a = false := by
  rcases h with ⟨q, rfl⟩
  rw [testBit_false_iff_div_mod, Nat.mul_div_cancel_left _ (pow_pos (by norm_num) _), pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero a (by norm_num))]
  omega

private lemma pow_two_le_of_testBit {n a : ℕ} (hb : n.testBit a = true) : 2 ^ a ≤ n := by
  rw [testBit_iff_div_mod] at hb
  by_contra hlt; push_neg at hlt
  rw [Nat.div_eq_of_lt hlt] at hb; norm_num at hb

private lemma testBit_sub_pow_two_of_dvd {n a : ℕ} (hd : 2 ^ a ∣ n) (hb : n.testBit a = true) :
    2 ^ (a + 1) ∣ (n - 2 ^ a) ∧
      (∀ b : ℕ, b ≠ a → (n - 2 ^ a).testBit b = n.testBit b) ∧
      (n - 2 ^ a).testBit a = false := by
  rcases hd with ⟨q, rfl⟩
  rw [testBit_iff_div_mod, Nat.mul_div_cancel_left _ (pow_pos (by norm_num) _)] at hb
  obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 1 := ⟨q / 2, by omega⟩
  have hsub : 2 ^ a * (2 * r + 1) - 2 ^ a = 2 ^ (a + 1) * r := by
    rw [pow_succ]; ring_nf; omega
  refine ⟨⟨r, hsub⟩, ?_, ?_⟩
  · intro b hba
    rw [hsub]
    rcases lt_or_gt_of_ne hba with hlt | hgt
    · have h1 : 2 ^ (b + 1) ∣ 2 ^ (a + 1) * r := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) r
      have h2 : 2 ^ (b + 1) ∣ 2 ^ a * (2 * r + 1) := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _
      rw [(dvd_pow_two_succ_iff (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h1)).mp h1,
          (dvd_pow_two_succ_iff (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h2)).mp h2]
    · have hdiv : (2 ^ a * (2 * r + 1)) / 2 ^ b = (2 ^ (a + 1) * r) / 2 ^ b := by
        have h1 : (2 ^ a * (2 * r + 1)) / 2 ^ (a + 1) = r := by
          have : 2 ^ a * (2 * r + 1) = 2 ^ (a + 1) * r + 2 ^ a := by rw [pow_succ]; ring
          rw [this, Nat.mul_add_div (pow_pos (by norm_num) _),
            Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self a)), add_zero]
        have h2 : (2 ^ (a + 1) * r) / 2 ^ (a + 1) = r :=
          Nat.mul_div_cancel_left _ (pow_pos (by norm_num) _)
        have hpow : 2 ^ b = 2 ^ (a + 1) * 2 ^ (b - (a + 1)) := by rw [← pow_add]; congr 1; omega
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1, h2]
      exact testBit_eq_of_div_eq hdiv.symm
  · rw [hsub, testBit_false_iff_div_mod, pow_succ, mul_assoc,
      Nat.mul_div_cancel_left _ (pow_pos (by norm_num) _)]
    omega

private lemma testBit_add_pow_two_of_dvd {n a : ℕ} (hd : 2 ^ (a + 1) ∣ n) :
    2 ^ a ∣ (n + 2 ^ a) ∧
      (n + 2 ^ a).testBit a = true ∧
      (∀ b : ℕ, b ≠ a → (n + 2 ^ a).testBit b = n.testBit b) := by
  have hd_a : 2 ^ a ∣ (n + 2 ^ a) := dvd_add (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ a)) hd) dvd_rfl
  rcases hd with ⟨r, rfl⟩
  have heq : 2 ^ (a + 1) * r + 2 ^ a = 2 ^ a * (2 * r + 1) := by rw [pow_succ]; ring
  have hb_true : (2 ^ (a + 1) * r + 2 ^ a).testBit a = true := by
    rw [heq, testBit_iff_div_mod, Nat.mul_div_cancel_left _ (pow_pos (by norm_num) _)]; omega
  refine ⟨hd_a, hb_true, ?_⟩
  intro b hba
  have hsub := (testBit_sub_pow_two_of_dvd hd_a hb_true).2.1 b hba
  simpa [Nat.add_sub_cancel] using hsub.symm

/-! ### Action of `D` on `(xi k) ^ n` -/

private lemma D_mul_vanish_left (hc : DualCalc) {M : ℕ} (hM : 1 ≤ M) {f g : MilnorDual}
    (hf : ∀ i, 1 ≤ i → i < M → D i f = 0)
    (hg : ∀ i, 1 ≤ i → i < M → D i g = 0) :
    (∀ m, 1 ≤ m → m < M → D m (f * g) = 0) ∧
    D M (f * g) = f * D M g + D M f * g := by
  constructor
  · intro m hm1 hmlt
    rw [D_mul hc]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0; rw [Nat.sub_zero, hg m hm1 hmlt, mul_zero]
    · rw [hf i (by omega) (by omega), zero_mul]
  · cases M with
    | zero => omega
    | succ M' =>
      rw [D_mul hc]
      have hsplit : Finset.range (M' + 2) = insert 0 (insert (M' + 1) (Finset.Ico 1 (M' + 1))) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hmid : ∑ i ∈ Finset.Ico 1 (M' + 1), D i f * D (M' + 1 - i) g = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        rw [Finset.mem_Ico] at hi
        rw [hf i hi.1 hi.2, zero_mul]
      rw [hmid, add_zero, D_zero hc, Nat.sub_zero, Nat.sub_self, D_zero hc]

private lemma D_xi_pow_eq_zero_of_lt (hc : DualCalc) {k : ℕ} (hk : 1 ≤ k) :
    ∀ (n m : ℕ), 1 ≤ m → m < 2 ^ (k - 1) → D m ((xi k) ^ n) = 0 := by
  intro n
  induction n with
  | zero =>
    intro m hm1 _
    rw [pow_zero, D_one hc, if_neg (by omega)]
  | succ n ih =>
    intro m hm1 hmlt
    rw [pow_succ]
    exact (D_mul_vanish_left hc (Nat.one_le_pow _ _ (by norm_num))
      (fun i hi1 hilt => ih i hi1 hilt)
      (fun i hi1 hilt => D_xi_of_lt hc hk hi1 hilt)).1 m hm1 hmlt

private lemma D_xi_pow_eq_zero_of_dvd_lt (hc : DualCalc) {k a n m : ℕ}
    (hk : 1 ≤ k) (hd : 2 ^ a ∣ n) (hm1 : 1 ≤ m) (hmlt : m < 2 ^ (a + k - 1)) :
    D m ((xi k) ^ n) = 0 := by
  rcases hd with ⟨q, rfl⟩
  rw [mul_comm, pow_mul, D_pow_two_pow hc]
  split_ifs with hdm
  · have hdiv1 : 1 ≤ m / 2 ^ a := by
      rcases hdm with ⟨t, ht⟩
      have ht0 : t ≠ 0 := by intro h; rw [h, mul_zero] at ht; omega
      rw [ht, Nat.mul_div_cancel_left _ (pow_pos (by norm_num) _)]; omega
    have hdivlt : m / 2 ^ a < 2 ^ (k - 1) := by
      have hpow : 2 ^ (a + k - 1) = 2 ^ a * 2 ^ (k - 1) := by rw [← pow_add]; congr 1; omega
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) _)]
      linarith
    rw [D_xi_pow_eq_zero_of_lt hc hk q _ hdiv1 hdivlt, zero_pow (pow_ne_zero _ (by norm_num))]
  · rfl

private lemma D_xi_pow_at_pow (hc : DualCalc) {k a n : ℕ} (hk : 1 ≤ k) (hd : 2 ^ a ∣ n) :
    D (2 ^ (a + k - 1)) ((xi k) ^ n) =
      if n.testBit a then (xi k) ^ (n - 2 ^ a) * (xi (k - 1)) ^ (2 ^ a) else 0 := by
  rcases hd with ⟨q, rfl⟩
  rw [show (xi k) ^ (2 ^ a * q) = ((xi k) ^ q) ^ (2 ^ a) by rw [← pow_mul, mul_comm],
    D_pow_two_pow hc]
  have hdvd : 2 ^ a ∣ 2 ^ (a + k - 1) := Nat.pow_dvd_pow 2 (by omega)
  rw [if_pos hdvd]
  have hdiv : 2 ^ (a + k - 1) / 2 ^ a = 2 ^ (k - 1) := by
    rw [Nat.pow_div (by omega) (by norm_num)]; congr 1; omega
  rw [hdiv]
  have hsq_zero : ∀ r : ℕ, D (2 ^ (k - 1)) (((xi k) ^ r) ^ 2) = 0 := by
    intro r
    have h1 := D_pow_two_pow hc 1 (2 ^ (k - 1)) ((xi k) ^ r)
    rw [pow_one] at h1
    rw [h1]
    split_ifs with h2
    · have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1; norm_num at h2
      have hdiv2 : 2 ^ (k - 1) / 2 = 2 ^ (k - 2) := by
        have : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
          rw [show k' + 2 - 1 = k' + 1 by omega, show k' + 2 - 2 = k' by omega, pow_succ, mul_comm]
        rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [hdiv2, D_xi_pow_eq_zero_of_lt hc hk r _ (Nat.one_le_pow _ _ (by norm_num))
        (Nat.pow_lt_pow_right (by norm_num) (by omega)), zero_pow (by norm_num)]
    · rfl
  rcases Nat.even_or_odd q with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hbf : (2 ^ a * (r + r)).testBit a = false := by
      rw [testBit_false_iff_div_mod, Nat.mul_div_cancel_left _ (pow_pos (by norm_num) _)]; omega
    rw [hbf, if_neg (by decide), show r + r = r * 2 by omega, pow_mul, hsq_zero r,
      zero_pow (pow_ne_zero _ (by norm_num))]
  · have hbt : (2 ^ a * (2 * r + 1)).testBit a = true := by
      rw [testBit_iff_div_mod, Nat.mul_div_cancel_left _ (pow_pos (by norm_num) _)]; omega
    rw [hbt, if_pos rfl]
    have hpow_q : (xi k) ^ (2 * r + 1) = ((xi k) ^ r) ^ 2 * xi k := by
      rw [pow_succ, mul_comm 2 r, pow_mul]
    rw [hpow_q]
    have hmul := (D_mul_vanish_left hc (M := 2 ^ (k - 1)) (Nat.one_le_pow _ _ (by norm_num))
      (f := ((xi k) ^ r) ^ 2) (g := xi k)
      (fun i hi1 hilt => by rw [← pow_mul]; exact D_xi_pow_eq_zero_of_lt hc hk (r * 2) i hi1 hilt)
      (fun i hi1 hilt => D_xi_of_lt hc hk hi1 hilt)).2
    rw [hmul, hsq_zero r, zero_mul, add_zero, D_xi_self hc hk, mul_pow, ← pow_mul, ← pow_mul]
    congr 2
    have : 2 ^ a * (2 * r + 1) = r * (2 * 2 ^ a) + 2 ^ a := by ring
    omega

private lemma D_xi_pow_at_next_pow (hc : DualCalc) {k a n : ℕ} (hk : 1 ≤ k) (hd : 2 ^ a ∣ n) :
    D (2 ^ (a + k)) ((xi k) ^ n) =
      if n.testBit (a + 1) then (xi k) ^ (n - 2 ^ (a + 1)) * (xi (k - 1)) ^ (2 ^ (a + 1)) else 0 := by
  rcases hd with ⟨q, rfl⟩
  let r := q / 2
  let b := q % 2
  have hq : q = 2 * r + b := by omega
  have hq_exp : 2 ^ a * q = 2 ^ (a + 1) * r + b * 2 ^ a := by
    calc 2 ^ a * q = 2 ^ a * (2 * r + b) := by rw [hq]
      _ = 2 ^ (a + 1) * r + b * 2 ^ a := by rw [pow_succ]; ring
  have hsplit : (xi k) ^ (2 ^ a * q) = (xi k) ^ (2 ^ (a + 1) * r) * ((xi k) ^ b) ^ (2 ^ a) := by
    rw [← pow_mul, ← pow_add, hq_exp]
  rw [hsplit]
  have hf_van : ∀ i, 1 ≤ i → i < 2 ^ (a + k) → D i ((xi k) ^ (2 ^ (a + 1) * r)) = 0 := by
    intro i hi1 hilt
    exact D_xi_pow_eq_zero_of_dvd_lt hc hk ⟨r, rfl⟩ hi1 (by rwa [show a + 1 + k - 1 = a + k by omega])
  have hg_top : D (2 ^ (a + k)) (((xi k) ^ b) ^ (2 ^ a)) = 0 := by
    rw [D_pow_two_pow hc]
    have hdvd : 2 ^ a ∣ 2 ^ (a + k) := Nat.pow_dvd_pow 2 (by omega)
    rw [if_pos hdvd, Nat.pow_div (by omega) (by norm_num), show a + k - a = k by omega]
    have hb2 : b = 0 ∨ b = 1 := by omega
    rcases hb2 with hb0 | hb1
    · rw [hb0, pow_zero, D_one hc, if_neg (pow_ne_zero _ (by norm_num)),
        zero_pow (pow_ne_zero _ (by norm_num))]
    · rw [hb1, pow_one, D_xi_two_pow hc hk, zero_pow (pow_ne_zero _ (by norm_num))]
  -- In `D_mul`, only `i = 2 ^ (a + k)` survives!
  rw [D_mul hc]
  have hlast : ∑ i ∈ Finset.range (2 ^ (a + k) + 1),
      D i ((xi k) ^ (2 ^ (a + 1) * r)) * D (2 ^ (a + k) - i) (((xi k) ^ b) ^ (2 ^ a)) =
      D (2 ^ (a + k)) ((xi k) ^ (2 ^ (a + 1) * r)) * ((xi k) ^ b) ^ (2 ^ a) := by
    rw [Finset.sum_range_succ, Nat.sub_self, D_zero hc]
    have hrest : ∑ i ∈ Finset.range (2 ^ (a + k)),
        D i ((xi k) ^ (2 ^ (a + 1) * r)) * D (2 ^ (a + k) - i) (((xi k) ^ b) ^ (2 ^ a)) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      by_cases hi0 : i = 0
      · subst hi0; rw [Nat.sub_zero, hg_top, mul_zero]
      · rw [hf_van i (by omega) hi, zero_mul]
    rw [hrest, zero_add]
  rw [hlast]
  have hbit : (2 ^ (a + 1) * r).testBit (a + 1) = (2 ^ a * q).testBit (a + 1) := by
    refine testBit_eq_of_div_eq ?_
    rw [Nat.mul_div_cancel_left _ (pow_pos (by norm_num) _), pow_succ,
      Nat.mul_div_mul_left _ _ (pow_pos (by norm_num) _)]
  have hstep := D_xi_pow_at_pow hc (a := a + 1) (n := 2 ^ (a + 1) * r) hk ⟨r, rfl⟩
  rw [show a + 1 + k - 1 = a + k by omega] at hstep
  rw [hstep, hbit]
  split_ifs with hbt
  · have hle : 2 ^ (a + 1) ≤ 2 ^ (a + 1) * r := by
      rw [← hbit] at hbt; exact pow_two_le_of_testBit hbt
    rw [← pow_mul, mul_assoc, mul_comm (xi (k - 1) ^ _), ← mul_assoc, ← pow_add]
    congr 2; omega
  · simp

/-! ### Monomial shifts and `K_J` characterization -/

private noncomputable def varShift (k s : ℕ) : ℕ+ →₀ ℕ :=
  if h : 1 ≤ k then Finsupp.single ⟨k, h⟩ s else 0

private lemma varShift_zero (s : ℕ) : varShift 0 s = 0 := by simp [varShift]

private lemma varShift_succ (k s : ℕ) : varShift (k + 1) s = Finsupp.single ⟨k + 1, Nat.succ_pos k⟩ s := by
  simp [varShift]

private lemma monomial_varShift (k s : ℕ) :
    MvPolynomial.monomial (varShift k s) (1 : ZMod 2) = (xi k) ^ s := by
  cases k with
  | zero => simp [varShift_zero, xi_zero]
  | succ k =>
    rw [varShift_succ, xi_pos (Nat.succ_pos k), MvPolynomial.X_pow_eq_monomial]

private noncomputable def stepMono (J : ℕ) (e : ℕ+ →₀ ℕ) (k : ℕ) : ℕ+ →₀ ℕ :=
  e - varShift (k + 1) (2 ^ (J - k)) + varShift k (2 ^ (J - k))

private def monoInK (J : ℕ) (e : ℕ+ →₀ ℕ) : Prop :=
  ∀ k : ℕ+, (k : ℕ) ≤ J → 2 ^ (J + 1 - (k : ℕ)) ∣ e k

private def inKJ (J : ℕ) (p : MilnorDual) : Prop :=
  ∀ e ∈ p.support, monoInK J e

private lemma monoInK_zero (e : ℕ+ →₀ ℕ) : monoInK 0 e := by
  intro k hk; have := k.pos; omega

private lemma D_finset_prod_vanish (hc : DualCalc) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → MilnorDual) {M : ℕ} (hM : 1 ≤ M)
    (hf : ∀ x ∈ s, ∀ i, 1 ≤ i → i < M → D i (f x) = 0) :
    (∀ m, 1 ≤ m → m < M → D m (∏ x ∈ s, f x) = 0) ∧
    D M (∏ x ∈ s, f x) = ∑ x ∈ s, D M (f x) * (∏ y ∈ s.erase x, f y) := by
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · intro m hm1 _; rw [Finset.prod_empty, D_one hc, if_neg (by omega)]
    · rw [Finset.prod_empty, D_one hc, if_neg (by omega), Finset.sum_empty]
  | @insert a s ha ih =>
    have hf_s : ∀ x ∈ s, ∀ i, 1 ≤ i → i < M → D i (f x) = 0 :=
      fun x hx => hf x (Finset.mem_insert_of_mem hx)
    obtain ⟨ih_van, ih_top⟩ := ih hf_s
    have hmul := D_mul_vanish_left hc hM (hf a (Finset.mem_insert_self a s)) ih_van
    constructor
    · intro m hm1 hmlt
      rw [Finset.prod_insert ha]
      exact hmul.1 m hm1 hmlt
    · rw [Finset.prod_insert ha, hmul.2, ih_top, Finset.sum_insert ha, Finset.erase_insert ha,
        Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hxa : x ≠ a := fun h => ha (h ▸ hx)
      rw [Finset.erase_insert_of_ne hxa.symm, Finset.prod_insert (by simp [ha]), mul_left_comm]

private lemma monomial_eq_prod_xi (e : ℕ+ →₀ ℕ) :
    MvPolynomial.monomial e (1 : ZMod 2) = ∏ k ∈ e.support, (xi (k : ℕ)) ^ (e k) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_congr rfl (fun k _ => by rw [xi_pos k.pos]; rfl)

private lemma D_monomial_of_monoInK (hc : DualCalc) {J : ℕ} {e : ℕ+ →₀ ℕ} (he : monoInK J e) :
    (∀ m, 1 ≤ m → m < 2 ^ J → D m (MvPolynomial.monomial e (1 : ZMod 2)) = 0) ∧
    Dp J (MvPolynomial.monomial e (1 : ZMod 2)) =
      ∑ k ∈ Finset.range (J + 1),
        if (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) then
          MvPolynomial.monomial (stepMono J e k) (1 : ZMod 2)
        else 0 := by
  have hfac : ∀ x ∈ e.support, ∀ i, 1 ≤ i → i < 2 ^ J → D i ((xi (x : ℕ)) ^ (e x)) = 0 := by
    intro x _ i hi1 hilt
    by_cases hx : (x : ℕ) ≤ J
    · exact D_xi_pow_eq_zero_of_dvd_lt hc x.pos (he x hx) hi1
        (by rwa [show J + 1 - (x : ℕ) + (x : ℕ) - 1 = J by omega])
    · exact D_xi_pow_eq_zero_of_lt hc x.pos (e x) i hi1
        (lt_of_lt_of_le hilt (Nat.pow_le_pow_right (by norm_num) (by omega)))
  obtain ⟨hvan, htop⟩ := D_finset_prod_vanish hc e.support (fun x => (xi (x : ℕ)) ^ (e x))
    (Nat.one_le_pow _ _ (by norm_num)) hfac
  constructor
  · intro m hm1 hmlt; rw [monomial_eq_prod_xi]; exact hvan m hm1 hmlt
  · rw [Dp, monomial_eq_prod_xi, htop]
    -- Restrict `e.support` to `{x | (x : ℕ) ≤ J + 1}` since for `x ≥ J + 2`, `D (2^J) ((xi x)^(e x)) = 0`.
    have hkill : ∀ x ∈ e.support, J + 1 < (x : ℕ) → D (2 ^ J) ((xi (x : ℕ)) ^ (e x)) = 0 := by
      intro x _ hx
      exact D_xi_pow_eq_zero_of_lt hc x.pos (e x) (2 ^ J) (Nat.one_le_pow _ _ (by norm_num))
        (Nat.pow_lt_pow_right (by norm_num) (by omega))
    -- Compare the two sums by evaluating each term in `Finset.range (J + 1)`.
    let S : Finset ℕ+ := (Finset.range (J + 1)).image (fun k => ⟨k + 1, Nat.succ_pos k⟩)
    have hsum_eq : ∑ x ∈ e.support, D (2 ^ J) ((xi (x : ℕ)) ^ (e x)) * (∏ y ∈ e.support.erase x, (xi (y : ℕ)) ^ (e y)) =
        ∑ x ∈ e.support ∩ S, D (2 ^ J) ((xi (x : ℕ)) ^ (e x)) * (∏ y ∈ e.support.erase x, (xi (y : ℕ)) ^ (e y)) := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left (fun x hx hxnot => ?_)
      have hgt : J + 1 < (x : ℕ) := by
        by_contra hle; push_neg at hle
        apply hxnot
        refine Finset.mem_inter.mpr ⟨hx, Finset.mem_image.mpr ⟨(x : ℕ) - 1, Finset.mem_range.mpr (by have hx1 : 1 ≤ (x : ℕ) := x.pos; omega), ?_⟩⟩
        apply Subtype.ext; exact Nat.sub_add_cancel x.pos
      rw [hkill x hx hgt, zero_mul]
    rw [hsum_eq]
    have hsum_S : ∑ x ∈ e.support ∩ S, D (2 ^ J) ((xi (x : ℕ)) ^ (e x)) * (∏ y ∈ e.support.erase x, (xi (y : ℕ)) ^ (e y)) =
        ∑ x ∈ S, if x ∈ e.support then D (2 ^ J) ((xi (x : ℕ)) ^ (e x)) * (∏ y ∈ e.support.erase x, (xi (y : ℕ)) ^ (e y)) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp [and_comm]
    rw [hsum_S, Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj (congrArg PNat.val h))]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    let x : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    by_cases hx : x ∈ e.support
    · rw [if_pos hx]
      have hd : 2 ^ (J - k) ∣ e x := by
        by_cases hkj : k < J
        · have := he x (by show k + 1 ≤ J; omega)
          dsimp [x] at this
          rwa [show J + 1 - (k + 1) = J - k by omega] at this
        · have hkeq : k = J := by omega
          subst hkeq; simp
      have hDx := D_xi_pow_at_pow hc (k := k + 1) (a := J - k) (n := e x) (Nat.succ_pos k) hd
      rw [show J - k + (k + 1) - 1 = J by omega, Nat.add_sub_cancel] at hDx
      change D (2 ^ J) ((xi (k + 1)) ^ (e x)) * (∏ y ∈ e.support.erase x, (xi (y : ℕ)) ^ (e y)) = _
      rw [hDx]
      split_ifs with hb
      · -- Combine into `monomial (stepMono J e k) 1`
        have hprod_erase : (∏ y ∈ e.support.erase x, (xi (y : ℕ)) ^ (e y)) =
            MvPolynomial.monomial (e - Finsupp.single x (e x)) (1 : ZMod 2) := by
          rw [monomial_eq_prod_xi]
          have hsupp : (e - Finsupp.single x (e x)).support = e.support.erase x := by
            ext y; simp only [Finsupp.mem_support_iff, Finset.mem_erase, Finsupp.tsub_apply]
            by_cases hyx : y = x
            · subst hyx; simp
            · simp [hyx, Finsupp.single_eq_of_ne (Ne.symm hyx)]
          rw [hsupp]
          refine Finset.prod_congr rfl (fun y hy => ?_)
          have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
          simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hyx)]
        rw [hprod_erase, ← monomial_varShift (k + 1) (e x - 2 ^ (J - k)),
          ← monomial_varShift k (2 ^ (J - k)), MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
          one_mul, one_mul]
        refine congrArg (fun m => MvPolynomial.monomial m (1 : ZMod 2)) ?_
        ext y
        simp only [stepMono, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hyx : y = x
        · subst hyx
          have hle : 2 ^ (J - k) ≤ e x := pow_two_le_of_testBit hb
          have hzero : varShift k (2 ^ (J - k)) x = 0 := by
            cases k with
            | zero => simp [varShift_zero]
            | succ k' =>
              rw [varShift_succ, Finsupp.single_eq_of_ne]
              intro h; have := congrArg PNat.val h; dsimp [x] at this; omega
          simp only [x, if_pos rfl, ite_true, hzero]
          omega
        · have hne : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) ≠ y := fun h => hyx h.symm
          simp only [if_neg hne, if_neg (Ne.symm hyx), Nat.sub_zero, zero_add]
          ring
      · simp
    · rw [if_neg hx]
      have hex0 : e x = 0 := Finsupp.not_mem_support_iff.mp hx
      rw [hex0, Nat.zero_testBit, if_neg (by decide)]

private lemma stepMono_inj {J : ℕ} {e₁ e₂ : ℕ+ →₀ ℕ} {k₁ k₂ : ℕ}
    (he₁ : monoInK J e₁) (he₂ : monoInK J e₂)
    (hk₁ : k₁ < J + 1) (hk₂ : k₂ < J + 1)
    (hb₁ : (e₁ ⟨k₁ + 1, Nat.succ_pos k₁⟩).testBit (J - k₁) = true)
    (hb₂ : (e₂ ⟨k₂ + 1, Nat.succ_pos k₂⟩).testBit (J - k₂) = true)
    (heq : stepMono J e₁ k₁ = stepMono J e₂ k₂) :
    e₁ = e₂ ∧ k₁ = k₂ := by
  -- First show `k₁ = k₂` by checking which `r ∈ {1, ..., J}` fails `2 ^ (J + 1 - r) ∣ (stepMono ...) r`.
  have hbit : ∀ (e : ℕ+ →₀ ℕ) (k : ℕ), monoInK J e → k < J + 1 →
      (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = true →
      ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrJ : r ≤ J),
        (stepMono J e k ⟨r, hr1⟩).testBit (J - r) = decide (k = r) := by
    intro e k he hk hb r hr1 hrJ
    simp only [stepMono, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply]
    have hd_r : 2 ^ (J + 1 - r) ∣ e ⟨r, hr1⟩ := he ⟨r, hr1⟩ hrJ
    by_cases hkr : k = r
    · subst hkr
      have hne : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) ≠ ⟨k, hr1⟩ := by
        intro h; have := congrArg PNat.val h; dsimp at this; omega
      simp only [Finsupp.single_apply, if_neg hne, Nat.sub_zero]
      have hvs : varShift k (2 ^ (J - k)) ⟨k, hr1⟩ = 2 ^ (J - k) := by
        unfold varShift; rw [dif_pos hr1, Finsupp.single_eq_same]
      rw [hvs]
      simp only [decide_true]
      exact (testBit_add_pow_two_of_dvd (by rwa [show J - k + 1 = J + 1 - k by omega])).2.1
    · rw [decide_eq_false hkr]
      have hvs : varShift k (2 ^ (J - k)) ⟨r, hr1⟩ = 0 := by
        unfold varShift
        split_ifs with hk1
        · exact Finsupp.single_eq_of_ne (fun h => hkr (congrArg PNat.val h))
        · rfl
      rw [hvs, add_zero]
      by_cases hrk1 : r = k + 1
      · subst hrk1
        rw [Finsupp.single_eq_same]
        have hd_k1 : 2 ^ (J - k) ∣ e ⟨k + 1, hr1⟩ := by
          have := he ⟨k + 1, hr1⟩ hrJ
          dsimp at this
          rwa [show J + 1 - (k + 1) = J - k by omega] at this
        have hsub := testBit_sub_pow_two_of_dvd hd_k1 hb
        have hbit_r := hsub.2.1 (J - (k + 1)) (by omega)
        rw [hbit_r]
        have hd_orig : 2 ^ (J - (k + 1) + 1) ∣ e ⟨k + 1, hr1⟩ := by
          rwa [show J - (k + 1) + 1 = J + 1 - (k + 1) by omega]
        exact (dvd_pow_two_succ_iff (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ _)) hd_orig)).mp hd_orig
      · have hne : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) ≠ ⟨r, hr1⟩ := by
          intro h; have := congrArg PNat.val h; dsimp at this; omega
        simp only [Finsupp.single_apply, if_neg hne, Nat.sub_zero]
        have hd_orig : 2 ^ (J - r + 1) ∣ e ⟨r, hr1⟩ := by
          rwa [show J - r + 1 = J + 1 - r by omega]
        exact (dvd_pow_two_succ_iff (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ _)) hd_orig)).mp hd_orig
  have hk_eq : k₁ = k₂ := by
    by_cases hk10 : k₁ = 0
    · by_contra hne
      have hk2_pos : 1 ≤ k₂ := by omega
      have h1 := hbit e₁ k₁ he₁ hk₁ hb₁ k₂ hk2_pos (by omega)
      have h2 := hbit e₂ k₂ he₂ hk₂ hb₂ k₂ hk2_pos (by omega)
      rw [heq] at h1
      rw [h1] at h2
      simp [hne] at h2
    · have hk1_pos : 1 ≤ k₁ := by omega
      have h1 := hbit e₁ k₁ he₁ hk₁ hb₁ k₁ hk1_pos (by omega)
      have h2 := hbit e₂ k₂ he₂ hk₂ hb₂ k₁ hk1_pos (by omega)
      rw [heq] at h1
      rw [h1] at h2
      simp at h2
      exact h2.symm
  subst hk_eq
  refine ⟨?_, rfl⟩
  ext y
  have hy := congrArg (fun f : ℕ+ →₀ ℕ => f y) heq
  simp only [stepMono, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply] at hy
  by_cases hyx : y = ⟨k₁ + 1, Nat.succ_pos k₁⟩
  · subst hyx
    have hle1 : 2 ^ (J - k₁) ≤ e₁ ⟨k₁ + 1, Nat.succ_pos k₁⟩ := pow_two_le_of_testBit hb₁
    have hle2 : 2 ^ (J - k₁) ≤ e₂ ⟨k₁ + 1, Nat.succ_pos k₁⟩ := pow_two_le_of_testBit hb₂
    simp only [Finsupp.single_eq_same] at hy
    omega
  · simp only [Finsupp.single_eq_of_ne (Ne.symm hyx), Nat.sub_zero] at hy
    omega

private lemma inKJ_iff (hc : DualCalc) (J : ℕ) (p : MilnorDual) :
    inKJ J p ↔ ∀ r < J, Dp r p = 0 := by
  constructor
  · intro hp r hr
    rw [p.as_sum, map_sum]
    refine Finset.sum_eq_zero (fun e he => ?_)
    have hc_eq : MvPolynomial.monomial e (MvPolynomial.coeff e p) =
        MvPolynomial.coeff e p • MvPolynomial.monomial e (1 : ZMod 2) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hc_eq, map_smul, Dp,
      (D_monomial_of_monoInK hc (hp e he)).1 (2 ^ r) (Nat.one_le_pow _ _ (by norm_num))
        (Nat.pow_lt_pow_right (by norm_num) hr), smul_zero]
  · induction J with
    | zero =>
      intro _ e _; exact monoInK_zero e
    | succ J ih =>
      intro hzero
      have hKJ : inKJ J p := ih (fun r hr => hzero r (Nat.lt_succ_of_lt hr))
      have hDpJ : Dp J p = 0 := hzero J (Nat.lt_succ_self J)
      intro e he k hk
      have hd : 2 ^ (J + 1 - (k : ℕ)) ∣ e k := by
        by_cases hkj : (k : ℕ) ≤ J
        · exact hKJ e he k hkj
        · have hkeq : (k : ℕ) = J + 1 := by omega
          rw [hkeq, Nat.sub_self, pow_zero]; exact one_dvd _
      rw [show J + 1 + 1 - (k : ℕ) = J + 1 - (k : ℕ) + 1 by omega]
      rw [dvd_pow_two_succ_iff hd]
      by_contra htrue
      have hb : (e k).testBit (J + 1 - (k : ℕ)) = true := by
        cases h : (e k).testBit (J + 1 - (k : ℕ)) <;> simp_all
      let k0 : ℕ := (k : ℕ) - 1
      have hk1 : 1 ≤ (k : ℕ) := k.pos
      have hk0 : k0 < J + 1 := by dsimp [k0]; omega
      have hk_eq : k = ⟨k0 + 1, Nat.succ_pos k0⟩ := by
        apply Subtype.ext; exact (Nat.sub_add_cancel hk1).symm
      have hk0_sub : J - k0 = J + 1 - (k : ℕ) := by dsimp [k0]; omega
      have hb0 : (e ⟨k0 + 1, Nat.succ_pos k0⟩).testBit (J - k0) = true := by
        rwa [← hk_eq, hk0_sub]
      -- Compute `coeff (stepMono J e k0) (Dp J p)` = `coeff e p ≠ 0`, contradiction!
      have hcoeff : MvPolynomial.coeff (stepMono J e k0) (Dp J p) = MvPolynomial.coeff e p := by
        conv_lhs => rw [p.as_sum, map_sum, MvPolynomial.coeff_sum]
        have hterm : ∀ e' ∈ p.support,
            MvPolynomial.coeff (stepMono J e k0) (Dp J (MvPolynomial.monomial e' (MvPolynomial.coeff e' p))) =
              if e' = e then MvPolynomial.coeff e p else 0 := by
          intro e' he'
          have hc_eq : MvPolynomial.monomial e' (MvPolynomial.coeff e' p) =
              MvPolynomial.coeff e' p • MvPolynomial.monomial e' (1 : ZMod 2) := by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          rw [hc_eq, map_smul, (D_monomial_of_monoInK hc (hKJ e' he')).2, MvPolynomial.coeff_smul,
            MvPolynomial.coeff_sum]
          have hinner : ∑ k' ∈ Finset.range (J + 1),
              MvPolynomial.coeff (stepMono J e k0)
                (if (e' ⟨k' + 1, Nat.succ_pos k'⟩).testBit (J - k') then
                  MvPolynomial.monomial (stepMono J e' k') (1 : ZMod 2) else 0) =
              if e' = e then 1 else 0 := by
            by_cases hee : e' = e
            · subst hee
              rw [if_pos rfl]
              have hite : ∀ k' ∈ Finset.range (J + 1),
                  MvPolynomial.coeff (stepMono J e' k0)
                    (if (e' ⟨k' + 1, Nat.succ_pos k'⟩).testBit (J - k') then
                      MvPolynomial.monomial (stepMono J e' k') (1 : ZMod 2) else 0) =
                    if k' = k0 then 1 else 0 := by
                intro k' hk'
                rw [Finset.mem_range] at hk'
                by_cases hk'eq : k' = k0
                · subst hk'eq; rw [if_pos hb0, if_pos rfl, MvPolynomial.coeff_monomial, if_pos rfl]
                · rw [if_neg hk'eq]
                  split_ifs with hb'
                  · rw [MvPolynomial.coeff_monomial, if_neg]
                    intro heq_step
                    exact hk'eq (stepMono_inj (hKJ e' he') (hKJ e' he') hk' hk0 hb' hb0 heq_step).2
                  · simp
              rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hk0)]
            · rw [if_neg hee]
              refine Finset.sum_eq_zero (fun k' hk' => ?_)
              rw [Finset.mem_range] at hk'
              split_ifs with hb'
              · rw [MvPolynomial.coeff_monomial, if_neg]
                intro heq_step
                exact hee (stepMono_inj (hKJ e' he') (hKJ e he) hk' hk0 hb' hb0 heq_step).1
              · simp
          rw [hinner]
          split_ifs with hee
          · subst hee; simp
          · simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos he]
      rw [hDpJ, MvPolynomial.coeff_zero] at hcoeff
      exact MvPolynomial.mem_support_iff.mp he hcoeff.symm

/-! ### Part 5A: Action of `Dp (J' + 1)` on `K_{J'}` and `no_two_u_bits` -/

private lemma D_mul_double_vanish (hc : DualCalc) {M : ℕ} (hM : 1 ≤ M) {f g : MilnorDual}
    (hf : ∀ i, 1 ≤ i → i < M → D i f = 0)
    (hg : ∀ i, 1 ≤ i → i < M → D i g = 0) :
    D (2 * M) (f * g) = f * D (2 * M) g + D M f * D M g + D (2 * M) f * g := by
  rw [D_mul hc]
  have hsplit : Finset.range (2 * M + 1) =
      insert 0 (insert M (insert (2 * M) (Finset.Ico 1 M ∪ Finset.Ico (M + 1) (2 * M)))) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega)]
  have hrest : ∑ i ∈ Finset.Ico 1 M ∪ Finset.Ico (M + 1) (2 * M),
      D i f * D (2 * M - i) g = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rcases Finset.mem_union.mp hi with h1 | h2
    · rw [Finset.mem_Ico] at h1
      rw [hf i h1.1 h1.2, zero_mul]
    · rw [Finset.mem_Ico] at h2
      rw [hg (2 * M - i) (by omega) (by omega), mul_zero]
  rw [hrest, add_zero, D_zero hc, Nat.sub_zero, Nat.sub_self, D_zero hc,
    show 2 * M - M = M by omega]
  ring

private lemma D_finset_prod_double_vanish (hc : DualCalc)
    (s : Finset ℕ+) (f : ℕ+ → MilnorDual) {M : ℕ} (hM : 1 ≤ M)
    (hf : ∀ x ∈ s, ∀ i, 1 ≤ i → i < M → D i (f x) = 0) :
    D (2 * M) (∏ x ∈ s, f x) =
      (∑ x ∈ s, D (2 * M) (f x) * ∏ y ∈ s.erase x, f y) +
      (∑ x ∈ s, ∑ y ∈ s.filter (fun y => x < y),
        D M (f x) * D M (f y) * ∏ z ∈ (s.erase x).erase y, f z) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, D_one hc, if_neg (by omega), Finset.sum_empty, Finset.sum_empty, add_zero]
  | @insert a s ha ih =>
    have hf_s : ∀ x ∈ s, ∀ i, 1 ≤ i → i < M → D i (f x) = 0 :=
      fun x hx => hf x (Finset.mem_insert_of_mem hx)
    obtain ⟨hs_van, hs_M⟩ := D_finset_prod_vanish hc s f hM hf_s
    have hmul := D_mul_double_vanish hc hM (hf a (Finset.mem_insert_self a s)) hs_van
    rw [Finset.prod_insert ha, hmul, ih hf_s, hs_M]
    -- Expand single sum on `insert a s`
    have hsingle : ∑ x ∈ insert a s, D (2 * M) (f x) * ∏ y ∈ (insert a s).erase x, f y =
        D (2 * M) (f a) * ∏ y ∈ s, f y +
          f a * ∑ x ∈ s, D (2 * M) (f x) * ∏ y ∈ s.erase x, f y := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hxa : x ≠ a := fun h => ha (h ▸ hx)
      rw [Finset.erase_insert_of_ne hxa.symm, Finset.prod_insert (by simp [ha]), mul_left_comm]
    -- Expand pair sum on `insert a s`
    have hpair : ∑ x ∈ insert a s, ∑ y ∈ (insert a s).filter (fun y => x < y),
          D M (f x) * D M (f y) * ∏ z ∈ ((insert a s).erase x).erase y, f z =
        D M (f a) * (∑ y ∈ s, D M (f y) * ∏ z ∈ s.erase y, f z) +
          f a * ∑ x ∈ s, ∑ y ∈ s.filter (fun y => x < y),
            D M (f x) * D M (f y) * ∏ z ∈ (s.erase x).erase y, f z := by
      rw [Finset.sum_insert ha]
      have hfilt_a : (insert a s).filter (fun y => a < y) = s.filter (fun y => a < y) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hy, hlt⟩
          · exact absurd hlt (lt_irrefl _)
          · exact ⟨hy, hlt⟩
        · rintro ⟨hy, hlt⟩; exact ⟨Or.inr hy, hlt⟩
      have hfirst : ∑ y ∈ (insert a s).filter (fun y => a < y),
            D M (f a) * D M (f y) * ∏ z ∈ ((insert a s).erase a).erase y, f z =
          ∑ y ∈ s.filter (fun y => a < y),
            D M (f a) * (D M (f y) * ∏ z ∈ s.erase y, f z) := by
        rw [hfilt_a, Finset.erase_insert ha]
        refine Finset.sum_congr rfl (fun y _ => by ring)
      have hsecond : ∑ x ∈ s, ∑ y ∈ (insert a s).filter (fun y => x < y),
            D M (f x) * D M (f y) * ∏ z ∈ ((insert a s).erase x).erase y, f z =
          (∑ x ∈ s.filter (fun x => x < a),
            D M (f a) * (D M (f x) * ∏ z ∈ s.erase x, f z)) +
          f a * ∑ x ∈ s, ∑ y ∈ s.filter (fun y => x < y),
            D M (f x) * D M (f y) * ∏ z ∈ (s.erase x).erase y, f z := by
        have hstep : ∀ x ∈ s,
            ∑ y ∈ (insert a s).filter (fun y => x < y),
              D M (f x) * D M (f y) * ∏ z ∈ ((insert a s).erase x).erase y, f z =
            (if x < a then D M (f a) * (D M (f x) * ∏ z ∈ s.erase x, f z) else 0) +
              f a * ∑ y ∈ s.filter (fun y => x < y),
                D M (f x) * D M (f y) * ∏ z ∈ (s.erase x).erase y, f z := by
          intro x hx
          have hxa : x ≠ a := fun h => ha (h ▸ hx)
          have hinner : ∀ y ∈ s.filter (fun y => x < y),
              D M (f x) * D M (f y) * ∏ z ∈ ((insert a s).erase x).erase y, f z =
              f a * (D M (f x) * D M (f y) * ∏ z ∈ (s.erase x).erase y, f z) := by
            intro y hy
            have hys : y ∈ s := (Finset.mem_filter.mp hy).1
            have hya : y ≠ a := fun h => ha (h ▸ hys)
            rw [Finset.erase_insert_of_ne hxa.symm, Finset.erase_insert_of_ne hya.symm,
              Finset.prod_insert (by simp [ha])]
            ring
          by_cases hlt : x < a
          · rw [if_pos hlt]
            have hfilt : (insert a s).filter (fun y => x < y) =
                insert a (s.filter (fun y => x < y)) := by
              ext y; simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hy, hxy⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hy, hxy⟩
              · rintro (rfl | ⟨hy, hxy⟩)
                · exact ⟨Or.inl rfl, hlt⟩
                · exact ⟨Or.inr hy, hxy⟩
            rw [hfilt, Finset.sum_insert (by simp [ha]), Finset.mul_sum]
            congr 1
            · rw [Finset.erase_insert_of_ne hxa.symm, Finset.erase_insert (by simp [ha])]; ring
            · exact Finset.sum_congr rfl hinner
          · rw [if_neg hlt, zero_add]
            have hfilt : (insert a s).filter (fun y => x < y) = s.filter (fun y => x < y) := by
              ext y; simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hy, hxy⟩
                · exact absurd hxy hlt
                · exact ⟨hy, hxy⟩
              · rintro ⟨hy, hxy⟩; exact ⟨Or.inr hy, hxy⟩
            rw [hfilt, Finset.mul_sum]
            exact Finset.sum_congr rfl hinner
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.sum_filter,
          Finset.mul_sum]
      rw [hfirst, hsecond, ← add_assoc]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_union]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext y
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
        · intro hy
          have hya : y ≠ a := fun h => ha (h ▸ hy)
          rcases lt_or_gt_of_ne hya with h1 | h2
          · exact Or.inr ⟨hy, h1⟩
          · exact Or.inl ⟨hy, h2⟩
      · rw [Finset.disjoint_left]
        intro y hy1 hy2
        have h1 := (Finset.mem_filter.mp hy1).2
        have h2 := (Finset.mem_filter.mp hy2).2
        exact lt_asymm h1 h2
    rw [hsingle, hpair]; ring

private noncomputable def pairMono (J' : ℕ) (e : ℕ+ →₀ ℕ) (k₁ k₂ : ℕ) : ℕ+ →₀ ℕ :=
  stepMono J' (stepMono J' e k₁) k₂

private lemma Dp_monomial_of_monoInK_prev (hc : DualCalc) {J' : ℕ} {e : ℕ+ →₀ ℕ}
    (he : monoInK J' e) :
    Dp (J' + 1) (MvPolynomial.monomial e (1 : ZMod 2)) =
      (∑ k ∈ Finset.range (J' + 2),
        if (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J' + 1 - k) then
          MvPolynomial.monomial (stepMono (J' + 1) e k) (1 : ZMod 2)
        else 0) +
      (∑ k₁ ∈ Finset.range (J' + 1), ∑ k₂ ∈ Finset.Ico (k₁ + 1) (J' + 1),
        if (e ⟨k₁ + 1, Nat.succ_pos k₁⟩).testBit (J' - k₁) ∧
           (e ⟨k₂ + 1, Nat.succ_pos k₂⟩).testBit (J' - k₂) then
          MvPolynomial.monomial (pairMono J' e k₁ k₂) (1 : ZMod 2)
        else 0) := by
  have hfac : ∀ x ∈ e.support, ∀ i, 1 ≤ i → i < 2 ^ J' → D i ((xi (x : ℕ)) ^ (e x)) = 0 := by
    intro x _ i hi1 hilt
    by_cases hx : (x : ℕ) ≤ J'
    · exact D_xi_pow_eq_zero_of_dvd_lt hc x.pos (he x hx) hi1
        (by rwa [show J' + 1 - (x : ℕ) + (x : ℕ) - 1 = J' by omega])
    · exact D_xi_pow_eq_zero_of_lt hc x.pos (e x) i hi1
        (lt_of_lt_of_le hilt (Nat.pow_le_pow_right (by norm_num) (by omega)))
  rw [Dp, show 2 ^ (J' + 1) = 2 * 2 ^ J' by rw [pow_succ, mul_comm], monomial_eq_prod_xi,
    D_finset_prod_double_vanish hc e.support (fun x => (xi (x : ℕ)) ^ (e x))
      (Nat.one_le_pow _ _ (by norm_num)) hfac]
  rw [show 2 * 2 ^ J' = 2 ^ (J' + 1) by rw [pow_succ, mul_comm]]
  congr 1
  · -- Single-factor sum
    have hkill : ∀ x ∈ e.support, J' + 2 < (x : ℕ) → D (2 ^ (J' + 1)) ((xi (x : ℕ)) ^ (e x)) = 0 := by
      intro x _ hx
      exact D_xi_pow_eq_zero_of_lt hc x.pos (e x) (2 ^ (J' + 1)) (Nat.one_le_pow _ _ (by norm_num))
        (Nat.pow_lt_pow_right (by norm_num) (by omega))
    let S : Finset ℕ+ := (Finset.range (J' + 2)).image (fun k => ⟨k + 1, Nat.succ_pos k⟩)
    have hsum_eq : ∑ x ∈ e.support, D (2 ^ (J' + 1)) ((xi (x : ℕ)) ^ (e x)) * (∏ y ∈ e.support.erase x, (xi (y : ℕ)) ^ (e y)) =
        ∑ x ∈ e.support ∩ S, D (2 ^ (J' + 1)) ((xi (x : ℕ)) ^ (e x)) * (∏ y ∈ e.support.erase x, (xi (y : ℕ)) ^ (e y)) := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left (fun x hx hxnot => ?_)
      have hgt : J' + 2 < (x : ℕ) := by
        by_contra hle; push_neg at hle
        apply hxnot
        refine Finset.mem_inter.mpr ⟨hx, Finset.mem_image.mpr ⟨(x : ℕ) - 1, Finset.mem_range.mpr (by have hx1 : 1 ≤ (x : ℕ) := x.pos; omega), ?_⟩⟩
        apply Subtype.ext; exact Nat.sub_add_cancel x.pos
      rw [hkill x hx hgt, zero_mul]
    rw [hsum_eq]
    have hsum_S : ∑ x ∈ e.support ∩ S, D (2 ^ (J' + 1)) ((xi (x : ℕ)) ^ (e x)) * (∏ y ∈ e.support.erase x, (xi (y : ℕ)) ^ (e y)) =
        ∑ x ∈ S, if x ∈ e.support then D (2 ^ (J' + 1)) ((xi (x : ℕ)) ^ (e x)) * (∏ y ∈ e.support.erase x, (xi (y : ℕ)) ^ (e y)) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp [and_comm]
    rw [hsum_S, Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj (congrArg PNat.val h))]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    let x : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    by_cases hx : x ∈ e.support
    · rw [if_pos hx]
      have hDx : D (2 ^ (J' + 1)) ((xi (k + 1)) ^ (e x)) =
          if (e x).testBit (J' + 1 - k) then
            (xi (k + 1)) ^ (e x - 2 ^ (J' + 1 - k)) * (xi k) ^ (2 ^ (J' + 1 - k))
          else 0 := by
        by_cases hkj : k < J' + 1
        · have hd : 2 ^ (J' - k) ∣ e x := by
            by_cases hkj' : k < J'
            · have := he x (by show k + 1 ≤ J'; omega)
              dsimp [x] at this
              rwa [show J' + 1 - (k + 1) = J' - k by omega] at this
            · have hkeq : k = J' := by omega
              subst hkeq; simp
          have h := D_xi_pow_at_next_pow hc (k := k + 1) (a := J' - k) (n := e x) (Nat.succ_pos k) hd
          rw [show J' - k + (k + 1) = J' + 1 by omega, show J' - k + 1 = J' + 1 - k by omega,
            Nat.add_sub_cancel] at h
          exact h
        · have hkeq : k = J' + 1 := by omega
          subst hkeq
          have h := D_xi_pow_at_pow hc (k := J' + 2) (a := 0) (n := e x) (Nat.succ_pos _) (by simp)
          rw [show 0 + (J' + 2) - 1 = J' + 1 by omega] at h
          rw [Nat.sub_self, show J' + 1 + 1 = J' + 2 by omega]
          simpa using h
      change D (2 ^ (J' + 1)) ((xi (k + 1)) ^ (e x)) * (∏ y ∈ e.support.erase x, (xi (y : ℕ)) ^ (e y)) = _
      rw [hDx]
      split_ifs with hb
      · have hprod_erase : (∏ y ∈ e.support.erase x, (xi (y : ℕ)) ^ (e y)) =
            MvPolynomial.monomial (e - Finsupp.single x (e x)) (1 : ZMod 2) := by
          rw [monomial_eq_prod_xi]
          have hsupp : (e - Finsupp.single x (e x)).support = e.support.erase x := by
            ext y; simp only [Finsupp.mem_support_iff, Finset.mem_erase, Finsupp.tsub_apply]
            by_cases hyx : y = x
            · subst hyx; simp
            · simp [hyx, Finsupp.single_eq_of_ne (Ne.symm hyx)]
          rw [hsupp]
          refine Finset.prod_congr rfl (fun y hy => ?_)
          have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
          simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hyx)]
        rw [hprod_erase, ← monomial_varShift (k + 1) (e x - 2 ^ (J' + 1 - k)),
          ← monomial_varShift k (2 ^ (J' + 1 - k)), MvPolynomial.monomial_mul,
          MvPolynomial.monomial_mul, one_mul, one_mul]
        refine congrArg (fun m => MvPolynomial.monomial m (1 : ZMod 2)) ?_
        ext y
        simp only [stepMono, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hyx : y = x
        · subst hyx
          have hle : 2 ^ (J' + 1 - k) ≤ e x := pow_two_le_of_testBit hb
          have hzero : varShift k (2 ^ (J' + 1 - k)) x = 0 := by
            cases k with
            | zero => simp [varShift_zero]
            | succ k' =>
              rw [varShift_succ, Finsupp.single_eq_of_ne]
              intro h; have := congrArg PNat.val h; dsimp [x] at this; omega
          simp only [x, if_pos rfl, ite_true, hzero]
          omega
        · have hne : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) ≠ y := fun h => hyx h.symm
          simp only [if_neg hne, if_neg (Ne.symm hyx), Nat.sub_zero, zero_add]
          ring
      · simp
    · rw [if_neg hx]
      have hex0 : e x = 0 := Finsupp.not_mem_support_iff.mp hx
      rw [hex0, Nat.zero_testBit, if_neg (by decide)]
  · -- Pair-factor sum
    have hkill : ∀ x ∈ e.support, J' + 1 < (x : ℕ) → D (2 ^ J') ((xi (x : ℕ)) ^ (e x)) = 0 := by
      intro x _ hx
      exact D_xi_pow_eq_zero_of_lt hc x.pos (e x) (2 ^ J') (Nat.one_le_pow _ _ (by norm_num))
        (Nat.pow_lt_pow_right (by norm_num) (by omega))
    let S : Finset ℕ+ := (Finset.range (J' + 1)).image (fun k => ⟨k + 1, Nat.succ_pos k⟩)
    -- Restrict outer sum to `e.support ∩ S` and inner sum to `(e.support ∩ S).filter (x < ·)`
    have houter : ∑ x ∈ e.support, ∑ y ∈ e.support.filter (fun y => x < y),
          D (2 ^ J') ((xi (x : ℕ)) ^ (e x)) * D (2 ^ J') ((xi (y : ℕ)) ^ (e y)) *
            ∏ z ∈ (e.support.erase x).erase y, (xi (z : ℕ)) ^ (e z) =
        ∑ x ∈ e.support ∩ S, ∑ y ∈ (e.support ∩ S).filter (fun y => x < y),
          D (2 ^ J') ((xi (x : ℕ)) ^ (e x)) * D (2 ^ J') ((xi (y : ℕ)) ^ (e y)) *
            ∏ z ∈ (e.support.erase x).erase y, (xi (z : ℕ)) ^ (e z) := by
      have hinner_eq : ∀ x ∈ e.support,
          ∑ y ∈ e.support.filter (fun y => x < y),
            D (2 ^ J') ((xi (x : ℕ)) ^ (e x)) * D (2 ^ J') ((xi (y : ℕ)) ^ (e y)) *
              ∏ z ∈ (e.support.erase x).erase y, (xi (z : ℕ)) ^ (e z) =
          ∑ y ∈ (e.support ∩ S).filter (fun y => x < y),
            D (2 ^ J') ((xi (x : ℕ)) ^ (e x)) * D (2 ^ J') ((xi (y : ℕ)) ^ (e y)) *
              ∏ z ∈ (e.support.erase x).erase y, (xi (z : ℕ)) ^ (e z) := by
        intro x _
        symm
        refine Finset.sum_subset (Finset.filter_subset_filter _ Finset.inter_subset_left) (fun y hy hynot => ?_)
        have hys : y ∈ e.support := (Finset.mem_filter.mp hy).1
        have hxy : x < y := (Finset.mem_filter.mp hy).2
        have hgt : J' + 1 < (y : ℕ) := by
          by_contra hle; push_neg at hle
          apply hynot
          refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hys,
            Finset.mem_image.mpr ⟨(y : ℕ) - 1, Finset.mem_range.mpr (by have hy1 : 1 ≤ (y : ℕ) := y.pos; omega),
              Subtype.ext (Nat.sub_add_cancel y.pos)⟩⟩, hxy⟩
        rw [hkill y hys hgt, mul_zero, zero_mul]
      rw [Finset.sum_congr rfl hinner_eq]
      symm
      refine Finset.sum_subset Finset.inter_subset_left (fun x hx hxnot => ?_)
      have hgt : J' + 1 < (x : ℕ) := by
        by_contra hle; push_neg at hle
        apply hxnot
        exact Finset.mem_inter.mpr ⟨hx, Finset.mem_image.mpr ⟨(x : ℕ) - 1,
          Finset.mem_range.mpr (by have hx1 : 1 ≤ (x : ℕ) := x.pos; omega),
          Subtype.ext (Nat.sub_add_cancel x.pos)⟩⟩
      refine Finset.sum_eq_zero (fun y _ => ?_)
      rw [hkill x hx hgt, zero_mul, zero_mul]
    rw [houter]
    -- Rewrite sums over `S` using `if _ ∈ e.support`
    have hsum_S : ∑ x ∈ e.support ∩ S, ∑ y ∈ (e.support ∩ S).filter (fun y => x < y),
          D (2 ^ J') ((xi (x : ℕ)) ^ (e x)) * D (2 ^ J') ((xi (y : ℕ)) ^ (e y)) *
            ∏ z ∈ (e.support.erase x).erase y, (xi (z : ℕ)) ^ (e z) =
        ∑ x ∈ S, ∑ y ∈ S.filter (fun y => x < y),
          if x ∈ e.support ∧ y ∈ e.support then
            D (2 ^ J') ((xi (x : ℕ)) ^ (e x)) * D (2 ^ J') ((xi (y : ℕ)) ^ (e y)) *
              ∏ z ∈ (e.support.erase x).erase y, (xi (z : ℕ)) ^ (e z)
          else 0 := by
      have h1 : ∀ x ∈ S,
          ∑ y ∈ (e.support ∩ S).filter (fun y => x < y),
            D (2 ^ J') ((xi (x : ℕ)) ^ (e x)) * D (2 ^ J') ((xi (y : ℕ)) ^ (e y)) *
              ∏ z ∈ (e.support.erase x).erase y, (xi (z : ℕ)) ^ (e z) =
          ∑ y ∈ S.filter (fun y => x < y),
            if y ∈ e.support then
              D (2 ^ J') ((xi (x : ℕ)) ^ (e x)) * D (2 ^ J') ((xi (y : ℕ)) ^ (e y)) *
                ∏ z ∈ (e.support.erase x).erase y, (xi (z : ℕ)) ^ (e z)
            else 0 := by
        intro x _
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext y; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
      have h2 : ∑ x ∈ e.support ∩ S, ∑ y ∈ (e.support ∩ S).filter (fun y => x < y),
            D (2 ^ J') ((xi (x : ℕ)) ^ (e x)) * D (2 ^ J') ((xi (y : ℕ)) ^ (e y)) *
              ∏ z ∈ (e.support.erase x).erase y, (xi (z : ℕ)) ^ (e z) =
          ∑ x ∈ S, if x ∈ e.support then ∑ y ∈ (e.support ∩ S).filter (fun y => x < y),
            D (2 ^ J') ((xi (x : ℕ)) ^ (e x)) * D (2 ^ J') ((xi (y : ℕ)) ^ (e y)) *
              ∏ z ∈ (e.support.erase x).erase y, (xi (z : ℕ)) ^ (e z) else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x; simp [and_comm]
      rw [h2]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      by_cases hxe : x ∈ e.support
      · rw [if_pos hxe, h1 x hx]
        refine Finset.sum_congr rfl (fun y _ => by simp [hxe])
      · rw [if_neg hxe]
        symm
        refine Finset.sum_eq_zero (fun y _ => by simp [hxe])
    rw [hsum_S, Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj (congrArg PNat.val h))]
    refine Finset.sum_congr rfl (fun k₁ hk₁ => ?_)
    rw [Finset.mem_range] at hk₁
    let x₁ : ℕ+ := ⟨k₁ + 1, Nat.succ_pos k₁⟩
    have hfilt_S : S.filter (fun y => x₁ < y) =
        (Finset.Ico (k₁ + 1) (J' + 1)).image (fun k₂ => ⟨k₂ + 1, Nat.succ_pos k₂⟩) := by
      ext y
      simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨k₂, hk₂, rfl⟩, hlt⟩
        refine ⟨k₂, ⟨?_, hk₂⟩, rfl⟩
        exact Nat.lt_of_succ_lt_succ hlt
      · rintro ⟨k₂, ⟨h1, h2⟩, rfl⟩
        exact ⟨⟨k₂, h2, rfl⟩, Nat.succ_lt_succ h1⟩
    rw [hfilt_S, Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj (congrArg PNat.val h))]
    refine Finset.sum_congr rfl (fun k₂ hk₂ => ?_)
    rw [Finset.mem_Ico] at hk₂
    let x₂ : ℕ+ := ⟨k₂ + 1, Nat.succ_pos k₂⟩
    have hxne : x₁ ≠ x₂ := by intro h; have := congrArg PNat.val h; dsimp [x₁, x₂] at this; omega
    by_cases hmem : x₁ ∈ e.support ∧ x₂ ∈ e.support
    · rw [if_pos hmem]
      have hd₁ : 2 ^ (J' - k₁) ∣ e x₁ := by
        have := he x₁ (by show k₁ + 1 ≤ J'; omega)
        dsimp [x₁] at this
        rwa [show J' + 1 - (k₁ + 1) = J' - k₁ by omega] at this
      have hd₂ : 2 ^ (J' - k₂) ∣ e x₂ := by
        by_cases hk2j : k₂ < J'
        · have := he x₂ (by show k₂ + 1 ≤ J'; omega)
          dsimp [x₂] at this
          rwa [show J' + 1 - (k₂ + 1) = J' - k₂ by omega] at this
        · have hkeq : k₂ = J' := by omega
          subst hkeq; simp
      have hDx₁ := D_xi_pow_at_pow hc (k := k₁ + 1) (a := J' - k₁) (n := e x₁) (Nat.succ_pos k₁) hd₁
      rw [show J' - k₁ + (k₁ + 1) - 1 = J' by omega, Nat.add_sub_cancel] at hDx₁
      have hDx₂ := D_xi_pow_at_pow hc (k := k₂ + 1) (a := J' - k₂) (n := e x₂) (Nat.succ_pos k₂) hd₂
      rw [show J' - k₂ + (k₂ + 1) - 1 = J' by omega, Nat.add_sub_cancel] at hDx₂
      change D (2 ^ J') ((xi (k₁ + 1)) ^ (e x₁)) * D (2 ^ J') ((xi (k₂ + 1)) ^ (e x₂)) *
        (∏ z ∈ (e.support.erase x₁).erase x₂, (xi (z : ℕ)) ^ (e z)) = _
      rw [hDx₁, hDx₂]
      by_cases hb₁ : (e x₁).testBit (J' - k₁) = true
      · by_cases hb₂ : (e x₂).testBit (J' - k₂) = true
        · rw [if_pos hb₁, if_pos hb₂, if_pos ⟨hb₁, hb₂⟩]
          have hprod_erase : (∏ z ∈ (e.support.erase x₁).erase x₂, (xi (z : ℕ)) ^ (e z)) =
              MvPolynomial.monomial (e - Finsupp.single x₁ (e x₁) - Finsupp.single x₂ (e x₂)) (1 : ZMod 2) := by
            rw [monomial_eq_prod_xi]
            have hsupp : (e - Finsupp.single x₁ (e x₁) - Finsupp.single x₂ (e x₂)).support =
                (e.support.erase x₁).erase x₂ := by
              ext z; simp only [Finsupp.mem_support_iff, Finset.mem_erase, Finsupp.tsub_apply,
                Finsupp.single_apply]
              by_cases hz2 : z = x₂
              · subst hz2; simp [hxne]
              · by_cases hz1 : z = x₁
                · subst hz1; simp [hxne.symm]
                · simp [hz1, hz2, Ne.symm hz1, Ne.symm hz2]
            rw [hsupp]
            refine Finset.prod_congr rfl (fun z hz => ?_)
            have hz2 : z ≠ x₂ := (Finset.mem_erase.mp hz).1
            have hz1 : z ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
            simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hz1),
              Finsupp.single_eq_of_ne (Ne.symm hz2)]
          rw [hprod_erase, ← monomial_varShift (k₁ + 1) (e x₁ - 2 ^ (J' - k₁)),
            ← monomial_varShift k₁ (2 ^ (J' - k₁)),
            ← monomial_varShift (k₂ + 1) (e x₂ - 2 ^ (J' - k₂)),
            ← monomial_varShift k₂ (2 ^ (J' - k₂))]
          simp only [MvPolynomial.monomial_mul, one_mul]
          refine congrArg (fun m => MvPolynomial.monomial m (1 : ZMod 2)) ?_
          ext z
          simp only [pairMono, stepMono, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply,
            Finsupp.single_apply]
          have hle1 : 2 ^ (J' - k₁) ≤ e x₁ := pow_two_le_of_testBit hb₁
          have hle2 : 2 ^ (J' - k₂) ≤ e x₂ := pow_two_le_of_testBit hb₂
          by_cases hz1 : z = x₁
          · subst hz1
            have hv1 : varShift k₁ (2 ^ (J' - k₁)) x₁ = 0 := by
              cases k₁ with
              | zero => simp [varShift_zero]
              | succ k₁' =>
                rw [varShift_succ, Finsupp.single_eq_of_ne]
                intro h; have := congrArg PNat.val h; dsimp [x₁] at this; omega
            have hv2 : (⟨k₂ + 1, Nat.succ_pos k₂⟩ : ℕ+) ≠ x₁ := hxne.symm
            simp only [x₁, if_pos rfl, ite_true, if_neg hv2, if_neg hxne.symm, hv1, Nat.sub_zero,
              add_zero, zero_add]
            omega
          · by_cases hz2 : z = x₂
            · subst hz2
              have hv1 : (⟨k₁ + 1, Nat.succ_pos k₁⟩ : ℕ+) ≠ x₂ := hxne
              have hv1' : varShift k₁ (2 ^ (J' - k₁)) x₂ = 0 := by
                cases k₁ with
                | zero => simp [varShift_zero]
                | succ k₁' =>
                  rw [varShift_succ, Finsupp.single_eq_of_ne]
                  intro h; have := congrArg PNat.val h; dsimp [x₂] at this; omega
              have hv2' : varShift k₂ (2 ^ (J' - k₂)) x₂ = 0 := by
                cases k₂ with
                | zero => simp [varShift_zero]
                | succ k₂' =>
                  rw [varShift_succ, Finsupp.single_eq_of_ne]
                  intro h; have := congrArg PNat.val h; dsimp [x₂] at this; omega
              simp only [x₂, if_pos rfl, ite_true, if_neg hv1, if_neg hxne, hv1', hv2', Nat.sub_zero,
                add_zero, zero_add]
              omega
            · have hv1 : (⟨k₁ + 1, Nat.succ_pos k₁⟩ : ℕ+) ≠ z := fun h => hz1 h.symm
              have hv2 : (⟨k₂ + 1, Nat.succ_pos k₂⟩ : ℕ+) ≠ z := fun h => hz2 h.symm
              simp only [if_neg hv1, if_neg hv2, if_neg (Ne.symm hz1), if_neg (Ne.symm hz2),
                Nat.sub_zero, zero_add]
              ring
        · rw [if_pos hb₁, if_neg hb₂, mul_zero, zero_mul, if_neg (by tauto)]
      · rw [if_neg hb₁, zero_mul, zero_mul, if_neg (by tauto)]
    · rw [if_neg hmem]
      have hfalse : ¬((e x₁).testBit (J' - k₁) = true ∧ (e x₂).testBit (J' - k₂) = true) := by
        rintro ⟨h1, h2⟩
        apply hmem
        constructor
        · rw [Finsupp.mem_support_iff]; intro h0; rw [h0, Nat.zero_testBit] at h1; cases h1
        · rw [Finsupp.mem_support_iff]; intro h0; rw [h0, Nat.zero_testBit] at h2; cases h2
      rw [if_neg hfalse]

private lemma stepMono_succ_monoInK {J' : ℕ} {e : ℕ+ →₀ ℕ} {k : ℕ}
    (he : monoInK J' e) (_hk : k < J' + 2)
    (hb : (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J' + 1 - k) = true) :
    monoInK J' (stepMono (J' + 1) e k) := by
  intro r hr
  simp only [stepMono, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  have hd_r : 2 ^ (J' + 1 - (r : ℕ)) ∣ e r := he r hr
  have hd_sub : 2 ^ (J' + 1 - (r : ℕ)) ∣
      e r - if (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) = r then 2 ^ (J' + 1 - k) else 0 := by
    split_ifs with hkr
    · have hrk : (r : ℕ) = k + 1 := (congrArg PNat.val hkr).symm
      have hle : 2 ^ (J' + 1 - k) ≤ e r := by rw [← hkr]; exact pow_two_le_of_testBit hb
      exact Nat.dvd_sub hle hd_r (Nat.pow_dvd_pow 2 (by omega))
    · simpa using hd_r
  have hd_add : 2 ^ (J' + 1 - (r : ℕ)) ∣ varShift k (2 ^ (J' + 1 - k)) r := by
    unfold varShift
    split_ifs with hk1
    · simp only [Finsupp.single_apply]
      split_ifs with hkr
      · have hrk : (r : ℕ) = k := (congrArg PNat.val hkr).symm
        exact Nat.pow_dvd_pow 2 (by omega)
      · exact dvd_zero _
    · exact dvd_zero _
  exact dvd_add hd_sub hd_add

private lemma pairMono_bit {J' : ℕ} {e : ℕ+ →₀ ℕ} {k₁ k₂ : ℕ}
    (he : monoInK J' e) (hk₁₂ : k₁ < k₂) (hk₂ : k₂ < J' + 1)
    (hb₁ : (e ⟨k₁ + 1, Nat.succ_pos k₁⟩).testBit (J' - k₁) = true)
    (hb₂ : (e ⟨k₂ + 1, Nat.succ_pos k₂⟩).testBit (J' - k₂) = true)
    (r : ℕ) (hr1 : 1 ≤ r) (hrJ : r ≤ J') :
    (pairMono J' e k₁ k₂ ⟨r, hr1⟩).testBit (J' - r) = decide (r = k₁ ∨ r = k₂) := by
  simp only [pairMono, stepMono, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply,
    Finsupp.single_apply]
  have hd_r : 2 ^ (J' + 1 - r) ∣ e ⟨r, hr1⟩ := he ⟨r, hr1⟩ hrJ
  have hle1 : 2 ^ (J' - k₁) ≤ e ⟨k₁ + 1, Nat.succ_pos k₁⟩ := pow_two_le_of_testBit hb₁
  have hle2 : 2 ^ (J' - k₂) ≤ e ⟨k₂ + 1, Nat.succ_pos k₂⟩ := pow_two_le_of_testBit hb₂
  -- Helper for `varShift m s ⟨r, hr1⟩`
  have hvs : ∀ m s, varShift m s ⟨r, hr1⟩ = if m = r then s else 0 := by
    intro m s; unfold varShift
    split_ifs with hm1 hmr
    · rw [Finsupp.single_apply, if_pos (Subtype.ext hmr)]
    · rw [Finsupp.single_apply, if_neg (fun h : (⟨m, hm1⟩ : ℕ+) = ⟨r, hr1⟩ => hmr (congrArg PNat.val h))]
    · omega
    · rfl
  rw [hvs k₁, hvs k₂]
  by_cases hrk2 : r = k₂
  · subst hrk2
    have hne2 : (⟨r + 1, Nat.succ_pos r⟩ : ℕ+) ≠ ⟨r, hr1⟩ := by
      intro h; have := congrArg PNat.val h; dsimp at this; omega
    have hne1 : k₁ ≠ r := by omega
    rw [if_neg hne2, if_neg hne1, if_pos rfl, add_zero, Nat.sub_zero,
      decide_eq_true (Or.inr rfl)]
    -- Whether `k₁ + 1 = r` or not, the base before adding `2 ^ (J' - r)` is divisible by `2 ^ (J' + 1 - r)`.
    have hbase : 2 ^ (J' - r + 1) ∣
        e ⟨r, hr1⟩ - if (⟨k₁ + 1, Nat.succ_pos k₁⟩ : ℕ+) = ⟨r, hr1⟩ then 2 ^ (J' - k₁) else 0 := by
      rw [show J' - r + 1 = J' + 1 - r by omega]
      split_ifs with h1
      · have hk1r : k₁ + 1 = r := congrArg PNat.val h1
        have hle1' : 2 ^ (J' - k₁) ≤ e ⟨r, hr1⟩ := by rw [← h1]; exact hle1
        exact Nat.dvd_sub hle1' hd_r (Nat.pow_dvd_pow 2 (by omega))
      · simpa using hd_r
    exact (testBit_add_pow_two_of_dvd hbase).2.1
  · by_cases hrk1 : r = k₁
    · subst hrk1
      have hne1 : (⟨r + 1, Nat.succ_pos r⟩ : ℕ+) ≠ ⟨r, hr1⟩ := by
        intro h; have := congrArg PNat.val h; dsimp at this; omega
      have hne2 : (⟨k₂ + 1, Nat.succ_pos k₂⟩ : ℕ+) ≠ ⟨r, hr1⟩ := by
        intro h; have := congrArg PNat.val h; dsimp at this; omega
      rw [if_neg hne1, if_neg hne2, if_pos rfl, if_neg (Ne.symm hrk2),
        Nat.sub_zero, Nat.sub_zero, add_zero, decide_eq_true (Or.inl rfl)]
      exact (testBit_add_pow_two_of_dvd (by rwa [show J' - r + 1 = J' + 1 - r by omega])).2.1
    · rw [if_neg (Ne.symm hrk1), if_neg (Ne.symm hrk2), add_zero, add_zero,
        decide_eq_false (by tauto)]
      -- Only possible subtractions are `k₁ + 1 = r` or `k₂ + 1 = r`, both divisible by `2 ^ (J' + 1 - r)`
      have hbase1 : 2 ^ (J' + 1 - r) ∣
          e ⟨r, hr1⟩ - if (⟨k₁ + 1, Nat.succ_pos k₁⟩ : ℕ+) = ⟨r, hr1⟩ then 2 ^ (J' - k₁) else 0 := by
        split_ifs with h1
        · have hk1r : k₁ + 1 = r := congrArg PNat.val h1
          have hle1' : 2 ^ (J' - k₁) ≤ e ⟨r, hr1⟩ := by rw [← h1]; exact hle1
          exact Nat.dvd_sub hle1' hd_r (Nat.pow_dvd_pow 2 (by omega))
        · simpa using hd_r
      have hbase2 : 2 ^ (J' - r + 1) ∣
          e ⟨r, hr1⟩ - (if (⟨k₁ + 1, Nat.succ_pos k₁⟩ : ℕ+) = ⟨r, hr1⟩ then 2 ^ (J' - k₁) else 0) -
            (if (⟨k₂ + 1, Nat.succ_pos k₂⟩ : ℕ+) = ⟨r, hr1⟩ then 2 ^ (J' - k₂) else 0) := by
        rw [show J' - r + 1 = J' + 1 - r by omega]
        by_cases h2 : (⟨k₂ + 1, Nat.succ_pos k₂⟩ : ℕ+) = ⟨r, hr1⟩
        · rw [if_pos h2]
          have hk2r : k₂ + 1 = r := congrArg PNat.val h2
          have h1ne : (⟨k₁ + 1, Nat.succ_pos k₁⟩ : ℕ+) ≠ ⟨r, hr1⟩ := by
            intro h; have := congrArg PNat.val h; dsimp at this; omega
          rw [if_neg h1ne, Nat.sub_zero]
          have hle2' : 2 ^ (J' - k₂) ≤ e ⟨r, hr1⟩ := by rw [← h2]; exact hle2
          exact Nat.dvd_sub hle2' hd_r (Nat.pow_dvd_pow 2 (by omega))
        · rw [if_neg h2, Nat.sub_zero]
          exact hbase1
      exact (dvd_pow_two_succ_iff (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ _)) hbase2)).mp hbase2

private lemma pairMono_ne_stepMono_succ {J' : ℕ} {e₁ e₂ : ℕ+ →₀ ℕ} {k₁ k₂ k : ℕ}
    (he₁ : monoInK J' e₁) (he₂ : monoInK J' e₂)
    (hk₁₂ : k₁ < k₂) (hk₂ : k₂ < J' + 1) (hk : k < J' + 2)
    (hb₁ : (e₁ ⟨k₁ + 1, Nat.succ_pos k₁⟩).testBit (J' - k₁) = true)
    (hb₂ : (e₁ ⟨k₂ + 1, Nat.succ_pos k₂⟩).testBit (J' - k₂) = true)
    (hb : (e₂ ⟨k + 1, Nat.succ_pos k⟩).testBit (J' + 1 - k) = true) :
    pairMono J' e₁ k₁ k₂ ≠ stepMono (J' + 1) e₂ k := by
  intro heq
  have hk2_pos : 1 ≤ k₂ := by omega
  have h1 := pairMono_bit he₁ hk₁₂ hk₂ hb₁ hb₂ k₂ hk2_pos (by omega)
  have hmono := stepMono_succ_monoInK he₂ hk hb ⟨k₂, hk2_pos⟩ (by show k₂ ≤ J'; omega)
  have h2 : (stepMono (J' + 1) e₂ k ⟨k₂, hk2_pos⟩).testBit (J' - k₂) = false := by
    have hd : 2 ^ (J' - k₂ + 1) ∣ stepMono (J' + 1) e₂ k ⟨k₂, hk2_pos⟩ := by
      rwa [show J' - k₂ + 1 = J' + 1 - k₂ by omega]
    exact (dvd_pow_two_succ_iff (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ _)) hd)).mp hd
  rw [heq, h2] at h1
  simp at h1

private lemma pairMono_inj {J' : ℕ} {e₁ e₂ : ℕ+ →₀ ℕ} {k₁ k₂ k₁' k₂' : ℕ}
    (he₁ : monoInK J' e₁) (he₂ : monoInK J' e₂)
    (hk₁₂ : k₁ < k₂) (hk₂ : k₂ < J' + 1)
    (hk₁₂' : k₁' < k₂') (hk₂' : k₂' < J' + 1)
    (hb₁ : (e₁ ⟨k₁ + 1, Nat.succ_pos k₁⟩).testBit (J' - k₁) = true)
    (hb₂ : (e₁ ⟨k₂ + 1, Nat.succ_pos k₂⟩).testBit (J' - k₂) = true)
    (hb₁' : (e₂ ⟨k₁' + 1, Nat.succ_pos k₁'⟩).testBit (J' - k₁') = true)
    (hb₂' : (e₂ ⟨k₂' + 1, Nat.succ_pos k₂'⟩).testBit (J' - k₂') = true)
    (heq : pairMono J' e₁ k₁ k₂ = pairMono J' e₂ k₁' k₂') :
    e₁ = e₂ ∧ k₁ = k₁' ∧ k₂ = k₂' := by
  have hiff : ∀ r, 1 ≤ r → r ≤ J' → ((r = k₁ ∨ r = k₂) ↔ (r = k₁' ∨ r = k₂')) := by
    intro r hr1 hrJ
    have h1 := pairMono_bit he₁ hk₁₂ hk₂ hb₁ hb₂ r hr1 hrJ
    have h2 := pairMono_bit he₂ hk₁₂' hk₂' hb₁' hb₂' r hr1 hrJ
    rw [heq] at h1
    rw [h1] at h2
    simp only [decide_eq_decide] at h2
    exact h2
  have hk2_mem : k₂ = k₁' ∨ k₂ = k₂' := (hiff k₂ (by omega) (by omega)).mp (Or.inr rfl)
  have hk2'_mem : k₂' = k₁ ∨ k₂' = k₂ := (hiff k₂' (by omega) (by omega)).mpr (Or.inr rfl)
  have hk₂_eq : k₂ = k₂' := by omega
  subst hk₂_eq
  have hk₁_eq : k₁ = k₁' := by
    by_cases h0 : k₁ = 0
    · by_contra hne
      have hmem := (hiff k₁' (by omega) (by omega)).mpr (Or.inl rfl)
      omega
    · have hmem := (hiff k₁ (by omega) (by omega)).mp (Or.inl rfl)
      omega
  subst hk₁_eq
  refine ⟨?_, rfl, rfl⟩
  ext z
  have hz := congrArg (fun f : ℕ+ →₀ ℕ => f z) heq
  simp only [pairMono, stepMono, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply,
    Finsupp.single_apply] at hz
  have hle1 : 2 ^ (J' - k₁) ≤ e₁ ⟨k₁ + 1, Nat.succ_pos k₁⟩ := pow_two_le_of_testBit hb₁
  have hle2 : 2 ^ (J' - k₂) ≤ e₁ ⟨k₂ + 1, Nat.succ_pos k₂⟩ := pow_two_le_of_testBit hb₂
  have hle1' : 2 ^ (J' - k₁) ≤ e₂ ⟨k₁ + 1, Nat.succ_pos k₁⟩ := pow_two_le_of_testBit hb₁'
  have hle2' : 2 ^ (J' - k₂) ≤ e₂ ⟨k₂ + 1, Nat.succ_pos k₂⟩ := pow_two_le_of_testBit hb₂'
  by_cases hz1 : (⟨k₁ + 1, Nat.succ_pos k₁⟩ : ℕ+) = z
  · subst hz1
    have hne : (⟨k₂ + 1, Nat.succ_pos k₂⟩ : ℕ+) ≠ ⟨k₁ + 1, Nat.succ_pos k₁⟩ := by
      intro h; have := congrArg PNat.val h; dsimp at this; omega
    simp only [if_pos rfl, ite_true, if_neg hne, Nat.sub_zero] at hz
    omega
  · by_cases hz2 : (⟨k₂ + 1, Nat.succ_pos k₂⟩ : ℕ+) = z
    · subst hz2
      simp only [if_neg hz1, if_pos rfl, ite_true, Nat.sub_zero] at hz
      omega
    · simp only [if_neg hz1, if_neg hz2, Nat.sub_zero] at hz
      omega

private lemma no_two_u_bits (hc : DualCalc) {J' : ℕ} {q : MilnorDual}
    (hqK : inKJ J' q) (hqD : Dp (J' + 1) q = 0) :
    ∀ e ∈ q.support, ∀ k₁ < J' + 1, ∀ k₂ < J' + 1, k₁ < k₂ →
      ¬((e ⟨k₁ + 1, Nat.succ_pos k₁⟩).testBit (J' - k₁) = true ∧
        (e ⟨k₂ + 1, Nat.succ_pos k₂⟩).testBit (J' - k₂) = true) := by
  intro e he k₁ hk₁ k₂ hk₂ hk₁₂ ⟨hb₁, hb₂⟩
  have hcoeff : MvPolynomial.coeff (pairMono J' e k₁ k₂) (Dp (J' + 1) q) = MvPolynomial.coeff e q := by
    conv_lhs => rw [q.as_sum, map_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ e' ∈ q.support,
        MvPolynomial.coeff (pairMono J' e k₁ k₂)
          (Dp (J' + 1) (MvPolynomial.monomial e' (MvPolynomial.coeff e' q))) =
        if e' = e then MvPolynomial.coeff e q else 0 := by
      intro e' he'
      have hc_eq : MvPolynomial.monomial e' (MvPolynomial.coeff e' q) =
          MvPolynomial.coeff e' q • MvPolynomial.monomial e' (1 : ZMod 2) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hc_eq, map_smul, Dp_monomial_of_monoInK_prev hc (hqK e' he'), MvPolynomial.coeff_smul,
        MvPolynomial.coeff_add, MvPolynomial.coeff_sum]
      have hsingle_zero : ∑ k ∈ Finset.range (J' + 2),
          MvPolynomial.coeff (pairMono J' e k₁ k₂)
            (if (e' ⟨k + 1, Nat.succ_pos k⟩).testBit (J' + 1 - k) then
              MvPolynomial.monomial (stepMono (J' + 1) e' k) (1 : ZMod 2) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun k hk => ?_)
        rw [Finset.mem_range] at hk
        split_ifs with hb
        · rw [MvPolynomial.coeff_monomial, if_neg]
          intro hstep
          exact pairMono_ne_stepMono_succ (hqK e he) (hqK e' he') hk₁₂ hk₂ hk hb₁ hb₂ hb hstep.symm
        · simp
      rw [hsingle_zero, zero_add, MvPolynomial.coeff_sum]
      have hpair_val : ∑ a ∈ Finset.range (J' + 1),
          MvPolynomial.coeff (pairMono J' e k₁ k₂)
            (∑ b ∈ Finset.Ico (a + 1) (J' + 1),
              if (e' ⟨a + 1, Nat.succ_pos a⟩).testBit (J' - a) ∧
                 (e' ⟨b + 1, Nat.succ_pos b⟩).testBit (J' - b) then
                MvPolynomial.monomial (pairMono J' e' a b) (1 : ZMod 2) else 0) =
          if e' = e then 1 else 0 := by
        by_cases hee : e' = e
        · subst hee
          rw [if_pos rfl]
          have houter : ∀ a ∈ Finset.range (J' + 1),
              MvPolynomial.coeff (pairMono J' e' k₁ k₂)
                (∑ b ∈ Finset.Ico (a + 1) (J' + 1),
                  if (e' ⟨a + 1, Nat.succ_pos a⟩).testBit (J' - a) ∧
                     (e' ⟨b + 1, Nat.succ_pos b⟩).testBit (J' - b) then
                    MvPolynomial.monomial (pairMono J' e' a b) (1 : ZMod 2) else 0) =
              if a = k₁ then 1 else 0 := by
            intro a ha
            rw [MvPolynomial.coeff_sum]
            by_cases hak1 : a = k₁
            · subst hak1
              rw [if_pos rfl]
              have hinner : ∀ b ∈ Finset.Ico (a + 1) (J' + 1),
                  MvPolynomial.coeff (pairMono J' e' a k₂)
                    (if (e' ⟨a + 1, Nat.succ_pos a⟩).testBit (J' - a) ∧
                       (e' ⟨b + 1, Nat.succ_pos b⟩).testBit (J' - b) then
                      MvPolynomial.monomial (pairMono J' e' a b) (1 : ZMod 2) else 0) =
                  if b = k₂ then 1 else 0 := by
                intro b hb_mem
                rw [Finset.mem_Ico] at hb_mem
                by_cases hbk2 : b = k₂
                · subst hbk2; rw [if_pos ⟨hb₁, hb₂⟩, if_pos rfl, MvPolynomial.coeff_monomial, if_pos rfl]
                · rw [if_neg hbk2]
                  split_ifs with hbb
                  · rw [MvPolynomial.coeff_monomial, if_neg]
                    intro hpeq
                    exact hbk2 (pairMono_inj (hqK e' he') (hqK e' he') (by omega) hb_mem.2 hk₁₂ hk₂
                      hbb.1 hbb.2 hb₁ hb₂ hpeq).2.2
                  · simp
              rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
                if_pos (Finset.mem_Ico.mpr ⟨by omega, hk₂⟩)]
            · rw [if_neg hak1]
              refine Finset.sum_eq_zero (fun b hb_mem => ?_)
              rw [Finset.mem_Ico] at hb_mem
              split_ifs with hbb
              · rw [MvPolynomial.coeff_monomial, if_neg]
                intro hpeq
                exact hak1 (pairMono_inj (hqK e' he') (hqK e' he') (by omega) hb_mem.2 hk₁₂ hk₂
                  hbb.1 hbb.2 hb₁ hb₂ hpeq).2.1
              · simp
          rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hk₁)]
        · rw [if_neg hee]
          refine Finset.sum_eq_zero (fun a ha => ?_)
          rw [Finset.mem_range] at ha
          rw [MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero (fun b hb_mem => ?_)
          rw [Finset.mem_Ico] at hb_mem
          split_ifs with hbb
          · rw [MvPolynomial.coeff_monomial, if_neg]
            intro hpeq
            exact hee (pairMono_inj (hqK e' he') (hqK e he) (by omega) hb_mem.2 hk₁₂ hk₂
              hbb.1 hbb.2 hb₁ hb₂ hpeq).1
          · simp
      rw [hpair_val]
      split_ifs with hee
      · subst hee; simp
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos he]
  rw [hqD, MvPolynomial.coeff_zero] at hcoeff
  exact MvPolynomial.mem_support_iff.mp he hcoeff.symm

/-! ### Part 5B: `deltaOp`, Poincaré decomposition, and primitive construction -/

private noncomputable def uShift (J k : ℕ) : ℕ+ →₀ ℕ :=
  varShift k (2 ^ (J - k))

private noncomputable def vShift (J k : ℕ) : ℕ+ →₀ ℕ :=
  varShift (k + 1) (2 ^ (J - k))

private lemma monoInK_dvd_vShift {J k : ℕ} {e : ℕ+ →₀ ℕ} (he : monoInK J e) (hk : k < J + 1) :
    2 ^ (J - k) ∣ e ⟨k + 1, Nat.succ_pos k⟩ := by
  by_cases hkj : k < J
  · have := he ⟨k + 1, Nat.succ_pos k⟩ (by show k + 1 ≤ J; omega)
    dsimp at this
    rwa [show J + 1 - (k + 1) = J - k by omega] at this
  · have hkeq : k = J := by omega
    subst hkeq; simp

private lemma monoInK_add_vShift {J k : ℕ} {e : ℕ+ →₀ ℕ} (he : monoInK J e) (_hk : k < J + 1) :
    monoInK J (e + vShift J k) := by
  intro r hr
  simp only [vShift, varShift_succ, Finsupp.add_apply, Finsupp.single_apply]
  have hd_r := he r hr
  split_ifs with hkr
  · have hrk : (r : ℕ) = k + 1 := (congrArg PNat.val hkr).symm
    exact dvd_add hd_r (by rw [show J + 1 - (r : ℕ) = J - k by omega])
  · simpa using hd_r

private lemma monoInK_sub_vShift {J k : ℕ} {e : ℕ+ →₀ ℕ} (he : monoInK J e) (_hk : k < J + 1)
    (hb : (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = true) :
    monoInK J (e - vShift J k) := by
  intro r hr
  simp only [vShift, varShift_succ, Finsupp.tsub_apply, Finsupp.single_apply]
  have hd_r := he r hr
  split_ifs with hkr
  · have hrk : (r : ℕ) = k + 1 := (congrArg PNat.val hkr).symm
    have hle : 2 ^ (J - k) ≤ e r := by rw [← hkr]; exact pow_two_le_of_testBit hb
    exact Nat.dvd_sub hle hd_r (by rw [show J + 1 - (r : ℕ) = J - k by omega])
  · simpa using hd_r

private noncomputable def deltaOp (J k : ℕ) (p : MilnorDual) : MilnorDual :=
  ∑ e ∈ p.support,
    if (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) then
      MvPolynomial.monomial (e - vShift J k) (MvPolynomial.coeff e p)
    else 0

private lemma coeff_deltaOp {J k : ℕ} {p : MilnorDual} (hp : inKJ J p) (hk : k < J + 1)
    (e : ℕ+ →₀ ℕ) :
    MvPolynomial.coeff e (deltaOp J k p) =
      if (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = false then
        MvPolynomial.coeff (e + vShift J k) p
      else 0 := by
  unfold deltaOp
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ e' ∈ p.support,
      MvPolynomial.coeff e
        (if (e' ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) then
          MvPolynomial.monomial (e' - vShift J k) (MvPolynomial.coeff e' p) else 0) =
      if e' = e + vShift J k ∧ (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = false then
        MvPolynomial.coeff e' p
      else 0 := by
    intro e' he'
    have hd' : 2 ^ (J - k) ∣ e' ⟨k + 1, Nat.succ_pos k⟩ := monoInK_dvd_vShift (hp e' he') hk
    by_cases hb : (e' ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = true
    · rw [if_pos hb]
      by_cases hcond : e' = e + vShift J k ∧ (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = false
      · rw [if_pos hcond, MvPolynomial.coeff_monomial, if_pos]
        rcases hcond with ⟨rfl, _⟩
        ext y; simp only [vShift, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hky : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) = y
        · rw [if_pos hky]; omega
        · rw [if_neg hky]; omega
      · rw [if_neg hcond, MvPolynomial.coeff_monomial, if_neg]
        intro hsub
        apply hcond
        have hle : 2 ^ (J - k) ≤ e' ⟨k + 1, Nat.succ_pos k⟩ := pow_two_le_of_testBit hb
        constructor
        · ext y
          have hy := congrArg (fun f : ℕ+ →₀ ℕ => f y) hsub
          simp only [vShift, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at hy ⊢
          by_cases hky : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) = y
          · subst hky; simp only [if_pos rfl, ite_true] at hy ⊢; omega
          · rw [if_neg hky] at hy ⊢; omega
        · rw [← hsub]
          simp only [vShift, varShift_succ, Finsupp.tsub_apply, Finsupp.single_eq_same]
          exact (testBit_sub_pow_two_of_dvd hd' hb).2.2
    · rw [if_neg hb]
      by_cases hcond : e' = e + vShift J k ∧ (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = false
      · exfalso
        rcases hcond with ⟨rfl, hbf⟩
        simp only [vShift, varShift_succ, Finsupp.add_apply, Finsupp.single_eq_same] at hd' hb
        have hd_e : 2 ^ (J - k) ∣ e ⟨k + 1, Nat.succ_pos k⟩ := (Nat.dvd_add_left dvd_rfl).mp hd'
        have hd_e1 : 2 ^ (J - k + 1) ∣ e ⟨k + 1, Nat.succ_pos k⟩ := (dvd_pow_two_succ_iff hd_e).mpr hbf
        exact hb (testBit_add_pow_two_of_dvd hd_e1).2.1
      · rw [if_neg hcond, MvPolynomial.coeff_zero]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hbf
  · have hsimp : ∀ e' ∈ p.support,
        (if e' = e + vShift J k ∧ (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = false then
          MvPolynomial.coeff e' p else 0) =
        if e' = e + vShift J k then MvPolynomial.coeff e' p else 0 := by
      intro e' _; simp [hbf]
    rw [Finset.sum_congr rfl hsimp]
    by_cases hmem : e + vShift J k ∈ p.support
    · rw [Finset.sum_ite_eq', if_pos hmem]
    · rw [Finset.sum_ite_eq', if_neg hmem, MvPolynomial.not_mem_support_iff.mp hmem]
  · refine Finset.sum_eq_zero (fun e' _ => ?_)
    simp [hbf]

private lemma deltaOp_inKJ {J k : ℕ} {p : MilnorDual} (hp : inKJ J p) (hk : k < J + 1) :
    inKJ J (deltaOp J k p) := by
  intro e he
  rw [MvPolynomial.mem_support_iff, coeff_deltaOp hp hk] at he
  split_ifs at he with hbf
  · have hmem : e + vShift J k ∈ p.support := MvPolynomial.mem_support_iff.mpr he
    have hmono := hp (e + vShift J k) hmem
    intro r hr
    have hd := hmono r hr
    simp only [vShift, varShift_succ, Finsupp.add_apply, Finsupp.single_apply] at hd
    split_ifs at hd with hkr
    · have hrk : (r : ℕ) = k + 1 := (congrArg PNat.val hkr).symm
      rw [show J + 1 - (r : ℕ) = J - k by omega] at hd ⊢
      exact (Nat.dvd_add_left dvd_rfl).mp hd
    · simpa using hd
  · exact absurd rfl he

private lemma deltaOp_bit_false {J k : ℕ} {p : MilnorDual} (hp : inKJ J p) (hk : k < J + 1)
    {e : ℕ+ →₀ ℕ} (he : e ∈ (deltaOp J k p).support) :
    (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = false := by
  rw [MvPolynomial.mem_support_iff, coeff_deltaOp hp hk] at he
  by_contra h
  rw [if_neg h] at he
  exact he rfl

private lemma inKJ_add {J : ℕ} {p₁ p₂ : MilnorDual} (h1 : inKJ J p₁) (h2 : inKJ J p₂) :
    inKJ J (p₁ + p₂) := by
  intro e he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
  · exact h1 e h
  · exact h2 e h

private lemma inKJ_sum {ι : Type*} {J : ℕ} (s : Finset ι) (g : ι → MilnorDual)
    (hg : ∀ i ∈ s, inKJ J (g i)) : inKJ J (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro e he; simp at he
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inKJ_add (hg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))

private lemma deltaOp_sum {ι : Type*} {J k : ℕ} (hk : k < J + 1)
    (s : Finset ι) (g : ι → MilnorDual) (hg : ∀ i ∈ s, inKJ J (g i)) :
    deltaOp J k (∑ i ∈ s, g i) = ∑ i ∈ s, deltaOp J k (g i) := by
  ext e
  rw [coeff_deltaOp (inKJ_sum s g hg) hk, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  split_ifs with hbf
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [coeff_deltaOp (hg i hi) hk, if_pos hbf]
  · symm
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [coeff_deltaOp (hg i hi) hk, if_neg hbf]

private lemma Dp_eq_sum_deltaOp (hc : DualCalc) {J : ℕ} {p : MilnorDual} (hp : inKJ J p) :
    Dp J p = ∑ k ∈ Finset.range (J + 1), MvPolynomial.monomial (uShift J k) (1 : ZMod 2) * deltaOp J k p := by
  conv_lhs => rw [p.as_sum, map_sum]
  have h1 : ∀ e ∈ p.support,
      Dp J (MvPolynomial.monomial e (MvPolynomial.coeff e p)) =
      ∑ k ∈ Finset.range (J + 1),
        MvPolynomial.monomial (uShift J k) (1 : ZMod 2) *
          (if (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) then
            MvPolynomial.monomial (e - vShift J k) (MvPolynomial.coeff e p) else 0) := by
    intro e he
    have hc_eq : MvPolynomial.monomial e (MvPolynomial.coeff e p) =
        MvPolynomial.coeff e p • MvPolynomial.monomial e (1 : ZMod 2) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hc_eq, map_smul, (D_monomial_of_monoInK hc (hp e he)).2, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs with hb
    · rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one, MvPolynomial.monomial_mul, one_mul,
        stepMono, uShift, vShift, add_comm]
    · simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [deltaOp, Finset.mul_sum]

private lemma Dp_uShift_mul (hc : DualCalc) {J' k : ℕ} (hk : k < J' + 2)
    {g : MilnorDual} (hg : inKJ (J' + 1) g) :
    Dp (J' + 1) (MvPolynomial.monomial (uShift (J' + 1) k) (1 : ZMod 2) * g) =
      ∑ m ∈ Finset.range (J' + 2),
        MvPolynomial.monomial (uShift (J' + 1) k + uShift (J' + 1) m) (1 : ZMod 2) *
          deltaOp (J' + 1) m g := by
  let J := J' + 1
  cases k with
  | zero =>
    have hu0 : uShift (J' + 1) 0 = 0 := varShift_zero _
    simp only [hu0, zero_add]
    have hm0 : MvPolynomial.monomial (0 : ℕ+ →₀ ℕ) (1 : ZMod 2) = 1 := by
      rw [MvPolynomial.monomial_zero', map_one]
    rw [hm0, one_mul]
    exact Dp_eq_sum_deltaOp hc hg
  | succ i =>
    have hiJ : i < J := by omega
    have hu_eq : uShift J (i + 1) = Finsupp.single ⟨i + 1, Nat.succ_pos i⟩ (2 ^ (J' - i)) := by
      simp [uShift, J, varShift_succ]
    conv_lhs => rw [g.as_sum, Finset.mul_sum, map_sum]
    have hterm : ∀ e ∈ g.support,
        Dp J (MvPolynomial.monomial (uShift J (i + 1)) (1 : ZMod 2) *
          MvPolynomial.monomial e (MvPolynomial.coeff e g)) =
        ∑ m ∈ Finset.range (J' + 2),
          MvPolynomial.monomial (uShift J (i + 1) + uShift J m) (1 : ZMod 2) *
            (if (e ⟨m + 1, Nat.succ_pos m⟩).testBit (J - m) then
              MvPolynomial.monomial (e - vShift J m) (MvPolynomial.coeff e g) else 0) := by
      intro e he
      rw [MvPolynomial.monomial_mul, one_mul]
      let e' := uShift J (i + 1) + e
      have he_mono : monoInK J e := hg e he
      have he'_mono : monoInK J' e' := by
        intro r hr
        simp only [e', hu_eq, Finsupp.add_apply, Finsupp.single_apply]
        have hd_e : 2 ^ (J' + 1 - (r : ℕ)) ∣ e r :=
          dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (he_mono r (by omega))
        split_ifs with hir
        · have hri : (r : ℕ) = i + 1 := (congrArg PNat.val hir).symm
          exact dvd_add (by rw [show J' + 1 - (r : ℕ) = J' - i by omega]) hd_e
        · simpa using hd_e
      have hc_eq : MvPolynomial.monomial e' (MvPolynomial.coeff e g) =
          MvPolynomial.coeff e g • MvPolynomial.monomial e' (1 : ZMod 2) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hc_eq, map_smul, Dp_monomial_of_monoInK_prev hc he'_mono]
      -- The pair-factor sum vanishes because `e'` has ONLY ONE active `u`-bit (namely `i`)!
      have hpair_zero : ∑ k₁ ∈ Finset.range (J' + 1), ∑ k₂ ∈ Finset.Ico (k₁ + 1) (J' + 1),
          (if (e' ⟨k₁ + 1, Nat.succ_pos k₁⟩).testBit (J' - k₁) ∧
              (e' ⟨k₂ + 1, Nat.succ_pos k₂⟩).testBit (J' - k₂) then
            MvPolynomial.monomial (pairMono J' e' k₁ k₂) (1 : ZMod 2) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun k₁ hk₁ => Finset.sum_eq_zero (fun k₂ hk₂ => ?_))
        rw [Finset.mem_range] at hk₁; rw [Finset.mem_Ico] at hk₂
        have hfalse_of_ne : ∀ t < J' + 1, t ≠ i → (e' ⟨t + 1, Nat.succ_pos t⟩).testBit (J' - t) = false := by
          intro t ht hti
          have hne : (⟨i + 1, Nat.succ_pos i⟩ : ℕ+) ≠ ⟨t + 1, Nat.succ_pos t⟩ := by
            intro h; exact hti (Nat.succ.inj (congrArg PNat.val h)).symm
          have heq_t : e' ⟨t + 1, Nat.succ_pos t⟩ = e ⟨t + 1, Nat.succ_pos t⟩ := by
            simp only [e', hu_eq, Finsupp.add_apply, Finsupp.single_apply, if_neg hne, zero_add]
          rw [heq_t]
          have hd : 2 ^ (J' - t + 1) ∣ e ⟨t + 1, Nat.succ_pos t⟩ := by
            have := he_mono ⟨t + 1, Nat.succ_pos t⟩ (by show t + 1 ≤ J; omega)
            dsimp at this; rwa [show J + 1 - (t + 1) = J' - t + 1 by omega] at this
          exact (dvd_pow_two_succ_iff (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ _)) hd)).mp hd
        have hneg : ¬((e' ⟨k₁ + 1, Nat.succ_pos k₁⟩).testBit (J' - k₁) = true ∧
            (e' ⟨k₂ + 1, Nat.succ_pos k₂⟩).testBit (J' - k₂) = true) := by
          rintro ⟨h1, h2⟩
          by_cases hk1i : k₁ = i
          · rw [hfalse_of_ne k₂ hk₂.2 (by omega)] at h2; cases h2
          · rw [hfalse_of_ne k₁ hk₁ hk1i] at h1; cases h1
        rw [if_neg hneg]
      rw [hpair_zero, add_zero, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [Finset.mem_range] at hm
      -- Bit `J - m` of `e' (m + 1)` equals bit `J - m` of `e (m + 1)`.
      have hbit_eq : (e' ⟨m + 1, Nat.succ_pos m⟩).testBit (J - m) =
          (e ⟨m + 1, Nat.succ_pos m⟩).testBit (J - m) := by
        by_cases hmi : m = i
        · subst hmi
          have heq_m : e' ⟨m + 1, Nat.succ_pos m⟩ = e ⟨m + 1, Nat.succ_pos m⟩ + 2 ^ (J' - m) := by
            simp [e', hu_eq, add_comm]
          rw [heq_m]
          have hd : 2 ^ (J' - m + 1) ∣ e ⟨m + 1, Nat.succ_pos m⟩ := by
            have := he_mono ⟨m + 1, Nat.succ_pos m⟩ (by show m + 1 ≤ J; omega)
            dsimp at this; rwa [show J + 1 - (m + 1) = J' - m + 1 by omega] at this
          exact (testBit_add_pow_two_of_dvd hd).2.2 (J - m) (by omega)
        · have hne : (⟨i + 1, Nat.succ_pos i⟩ : ℕ+) ≠ ⟨m + 1, Nat.succ_pos m⟩ := by
            intro h; exact hmi (Nat.succ.inj (congrArg PNat.val h)).symm
          have heq_m : e' ⟨m + 1, Nat.succ_pos m⟩ = e ⟨m + 1, Nat.succ_pos m⟩ := by
            simp only [e', hu_eq, Finsupp.add_apply, Finsupp.single_apply, if_neg hne, zero_add]
          rw [heq_m]
      rw [hbit_eq]
      split_ifs with hb
      · rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one, MvPolynomial.monomial_mul, one_mul]
        refine congrArg (fun x => MvPolynomial.monomial x (MvPolynomial.coeff e g)) ?_
        ext y
        simp only [e', stepMono, uShift, vShift, varShift_succ, Finsupp.add_apply,
          Finsupp.tsub_apply, Finsupp.single_apply]
        dsimp only [J]
        have hle : 2 ^ (J' + 1 - m) ≤ e ⟨m + 1, Nat.succ_pos m⟩ := pow_two_le_of_testBit hb
        by_cases hmy : (⟨m + 1, Nat.succ_pos m⟩ : ℕ+) = y
        · subst hmy; simp only [if_pos rfl, ite_true]; omega
        · rw [if_neg hmy]; omega
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [deltaOp, Finset.mul_sum]

/-! ### Bit signature of `e + uShift J k + uShift J m` -/

private lemma uShift_add_self (J i : ℕ) (hi : i < J) :
    uShift J (i + 1) + uShift J (i + 1) = vShift J i := by
  ext y
  simp only [uShift, vShift, varShift_succ, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs
  · have : 2 ^ (J - (i + 1)) + 2 ^ (J - (i + 1)) = 2 ^ (J - i) := by
      have hsub : J - i = (J - (i + 1)) + 1 := by omega
      rw [hsub, pow_succ]; omega
    exact this
  · simp

private lemma active_u_bit_of_add_uShift {J' : ℕ} {e : ℕ+ →₀ ℕ} (he : monoInK (J' + 1) e)
    {k m : ℕ} (hk : k < J' + 2) (hm : m < J' + 2)
    (r : ℕ) (hr : r < J' + 1) :
    ((e + uShift (J' + 1) k + uShift (J' + 1) m) ⟨r + 1, Nat.succ_pos r⟩).testBit (J' - r) =
      decide ((k = r + 1 ∧ m ≠ r + 1) ∨ (m = r + 1 ∧ k ≠ r + 1)) := by
  have hd_e : 2 ^ (J' - r + 1) ∣ e ⟨r + 1, Nat.succ_pos r⟩ := by
    have := he ⟨r + 1, Nat.succ_pos r⟩ (by show r + 1 ≤ J' + 1; omega)
    dsimp at this; rwa [show J' + 1 + 1 - (r + 1) = J' - r + 1 by omega] at this
  have hu_at : ∀ t < J' + 2,
      uShift (J' + 1) t ⟨r + 1, Nat.succ_pos r⟩ = if t = r + 1 then 2 ^ (J' - r) else 0 := by
    intro t _
    unfold uShift varShift
    split_ifs with ht1 htr
    · rw [Finsupp.single_apply, if_pos (Subtype.ext htr)]
      congr 1; omega
    · rw [Finsupp.single_apply, if_neg (fun h : (⟨t, ht1⟩ : ℕ+) = ⟨r + 1, Nat.succ_pos r⟩ => htr (congrArg PNat.val h))]
    · omega
    · rfl
  simp only [Finsupp.add_apply, hu_at k hk, hu_at m hm]
  by_cases hkr : k = r + 1 <;> by_cases hmr : m = r + 1
  · simp only [hkr, hmr, if_pos rfl, ne_eq, not_true_eq_false, and_false, or_self, decide_false]
    have hd_sum : 2 ^ (J' - r + 1) ∣ e ⟨r + 1, Nat.succ_pos r⟩ + 2 ^ (J' - r) + 2 ^ (J' - r) := by
      have h2 : 2 ^ (J' - r) + 2 ^ (J' - r) = 2 ^ (J' - r + 1) := by rw [pow_succ]; omega
      rw [add_assoc, h2]; exact dvd_add hd_e dvd_rfl
    exact (dvd_pow_two_succ_iff (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ _)) hd_sum)).mp hd_sum
  · simp only [hkr, hmr, if_pos rfl, if_neg hmr, add_zero, ne_eq, not_false_eq_true, and_self,
      true_or, decide_true]
    exact (testBit_add_pow_two_of_dvd hd_e).2.1
  · simp only [hkr, hmr, if_neg hkr, if_pos rfl, add_zero, ne_eq, not_false_eq_true, and_self,
      or_true, decide_true]
    exact (testBit_add_pow_two_of_dvd hd_e).2.1
  · simp only [hkr, hmr, if_neg hkr, if_neg hmr, add_zero, false_and, or_self, decide_false]
    exact (dvd_pow_two_succ_iff (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ _)) hd_e)).mp hd_e

/-! ### Homogeneity helper for `vShift` and `uShift` -/

private lemma weightedDegree_add_vShift_sub_uShift (J k : ℕ) (hk : k < J + 1)
    (e : ℕ+ →₀ ℕ) (hdeg : Finsupp.weight milnorVarDeg (e + uShift J k) = d) :
    Finsupp.weight milnorVarDeg (e + vShift J k) = d + 2 ^ J := by
  have hlin : ∀ a b : ℕ+ →₀ ℕ,
      Finsupp.weight milnorVarDeg (a + b) =
        Finsupp.weight milnorVarDeg a + Finsupp.weight milnorVarDeg b := fun a b => map_add _ a b
  rw [hlin] at hdeg ⊢
  have hv : Finsupp.weight milnorVarDeg (vShift J k) = (2 ^ (k + 1) - 1) * 2 ^ (J - k) := by
    simp [vShift, varShift_succ, Finsupp.weight_single, milnorVarDeg, smul_eq_mul, mul_comm]
  have hu : Finsupp.weight milnorVarDeg (uShift J k) = (2 ^ k - 1) * 2 ^ (J - k) := by
    cases k with
    | zero => simp [uShift, varShift_zero]
    | succ k' =>
      simp [uShift, varShift_succ, Finsupp.weight_single, milnorVarDeg, smul_eq_mul, mul_comm]
  rw [hv]
  rw [hu] at hdeg
  have hdiff : (2 ^ (k + 1) - 1) * 2 ^ (J - k) = (2 ^ k - 1) * 2 ^ (J - k) + 2 ^ J := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by rw [pow_succ]; omega
    rw [h2, add_mul, ← pow_add, show k + (J - k) = J by omega]
  omega

/-! ### Factored Poincaré steps in `ξ`-coordinates -/

private lemma decomp_of_no_two_u_bits {J' : ℕ} {q : MilnorDual}
    (hqK : inKJ J' q)
    (hno2 : ∀ e ∈ q.support, ∀ k₁ < J' + 1, ∀ k₂ < J' + 1, k₁ < k₂ →
      ¬((e ⟨k₁ + 1, Nat.succ_pos k₁⟩).testBit (J' - k₁) = true ∧
        (e ⟨k₂ + 1, Nat.succ_pos k₂⟩).testBit (J' - k₂) = true)) :
    ∃ f : ℕ → MilnorDual,
      (∀ k < J' + 2, inKJ (J' + 1) (f k)) ∧
      (∀ k < J' + 2, ∀ e ∈ (f k).support, e + uShift (J' + 1) k ∈ q.support) ∧
      q = ∑ k ∈ Finset.range (J' + 2),
        MvPolynomial.monomial (uShift (J' + 1) k) (1 : ZMod 2) * f k := by
  classical
  let J := J' + 1
  let f : ℕ → MilnorDual := fun k =>
    match k with
    | 0 => ∑ e ∈ q.support.filter (fun e => monoInK J e),
        MvPolynomial.monomial e (MvPolynomial.coeff e q)
    | i + 1 => ∑ e ∈ q.support.filter (fun e => (e ⟨i + 1, Nat.succ_pos i⟩).testBit (J' - i) = true),
        MvPolynomial.monomial (e - uShift J (i + 1)) (MvPolynomial.coeff e q)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro k hk
    cases k with
    | zero =>
      refine inKJ_sum _ _ (fun e he => ?_)
      have hmono := (Finset.mem_filter.mp he).2
      intro e' he'
      have heq : e' = e := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at he'
        by_contra hne; rw [if_neg (Ne.symm hne)] at he'; exact he' rfl
      rwa [heq]
    | succ i =>
      have hiJ : i < J' + 1 := by omega
      refine inKJ_sum _ _ (fun e he => ?_)
      have hqe : e ∈ q.support := (Finset.mem_filter.mp he).1
      have hbi : (e ⟨i + 1, Nat.succ_pos i⟩).testBit (J' - i) = true := (Finset.mem_filter.mp he).2
      intro e' he'
      have heq : e' = e - uShift J (i + 1) := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at he'
        by_contra hne; rw [if_neg (Ne.symm hne)] at he'; exact he' rfl
      rw [heq]
      intro r hr
      have hd_prev : 2 ^ (J' + 1 - (r : ℕ)) ∣ e r := by
        by_cases hrJ' : (r : ℕ) ≤ J'
        · exact hqK e hqe r hrJ'
        · have hreq : (r : ℕ) = J' + 1 := by omega
          rw [hreq, Nat.sub_self, pow_zero]; exact one_dvd _
      have hu_eq : uShift J (i + 1) = Finsupp.single ⟨i + 1, Nat.succ_pos i⟩ (2 ^ (J' - i)) := by
        simp [uShift, J, varShift_succ]
      simp only [hu_eq, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hri : (⟨i + 1, Nat.succ_pos i⟩ : ℕ+) = r
      · rw [if_pos hri]
        have hr_val : (r : ℕ) = i + 1 := (congrArg PNat.val hri).symm
        rw [show J + 1 - (r : ℕ) = J' - i + 1 by dsimp [J]; omega, ← hri]
        have hd_i : 2 ^ (J' - i) ∣ e ⟨i + 1, Nat.succ_pos i⟩ := by
          rw [hri]; rwa [show J' - i = J' + 1 - (r : ℕ) by omega]
        exact (testBit_sub_pow_two_of_dvd hd_i hbi).1
      · rw [if_neg hri, Nat.sub_zero]
        rw [show J + 1 - (r : ℕ) = J' + 1 - (r : ℕ) + 1 by dsimp [J]; omega,
          dvd_pow_two_succ_iff hd_prev]
        let t : ℕ := (r : ℕ) - 1
        have hr1 : 1 ≤ (r : ℕ) := r.pos
        have ht : t < J' + 1 := by dsimp [t]; omega
        have hr_eq : r = ⟨t + 1, Nat.succ_pos t⟩ := Subtype.ext (Nat.sub_add_cancel hr1).symm
        have hti : t ≠ i := by
          intro h; apply hri; apply Subtype.ext
          change i + 1 = (r : ℕ); dsimp [t] at h; omega
        have hbt_false : (e ⟨t + 1, Nat.succ_pos t⟩).testBit (J' - t) = false := by
          by_contra h
          have hbt : (e ⟨t + 1, Nat.succ_pos t⟩).testBit (J' - t) = true := by
            cases hb' : (e ⟨t + 1, Nat.succ_pos t⟩).testBit (J' - t) <;> simp_all
          rcases lt_or_gt_of_ne hti with hlt | hgt
          · exact hno2 e hqe t ht i hiJ hlt ⟨hbt, hbi⟩
          · exact hno2 e hqe i hiJ t ht hgt ⟨hbi, hbt⟩
        have hsub : J' + 1 - (r : ℕ) = J' - t := by dsimp [t]; omega
        rw [hsub, hr_eq]
        exact hbt_false
  · intro k hk e he
    cases k with
    | zero =>
      have hu0 : uShift J 0 = 0 := varShift_zero _
      rw [hu0, add_zero]
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
      by_contra hnot
      apply he
      refine Finset.sum_eq_zero (fun e' he' => ?_)
      have hqe' : e' ∈ q.support := (Finset.mem_filter.mp he').1
      rw [MvPolynomial.coeff_monomial, if_neg (fun (h : e' = e) => hnot (h ▸ hqe'))]
    | succ i =>
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
      by_contra hnot
      apply he
      refine Finset.sum_eq_zero (fun e' he' => ?_)
      have hqe' : e' ∈ q.support := (Finset.mem_filter.mp he').1
      have hbi : (e' ⟨i + 1, Nat.succ_pos i⟩).testBit (J' - i) = true := (Finset.mem_filter.mp he').2
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro hsub
      apply hnot
      have heq : e + uShift J (i + 1) = e' := by
        rw [← hsub]
        ext y
        simp only [uShift, J, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hy : (⟨i + 1, Nat.succ_pos i⟩ : ℕ+) = y
        · subst hy; simp only [if_pos rfl, ite_true]
          have hle := pow_two_le_of_testBit hbi
          rw [show J' + 1 - (i + 1) = J' - i by omega]; omega
        · rw [if_neg hy]; omega
      rwa [heq]
  · have hsum_k : ∀ k ∈ Finset.range (J' + 2),
        MvPolynomial.monomial (uShift J k) (1 : ZMod 2) * f k =
        ∑ e ∈ q.support.filter (fun e =>
          match k with
          | 0 => monoInK J e
          | i + 1 => (e ⟨i + 1, Nat.succ_pos i⟩).testBit (J' - i) = true),
          MvPolynomial.monomial e (MvPolynomial.coeff e q) := by
      intro k _
      cases k with
      | zero =>
        have hu0 : uShift J 0 = 0 := varShift_zero _
        have hm0 : MvPolynomial.monomial (0 : ℕ+ →₀ ℕ) (1 : ZMod 2) = 1 := by
          rw [MvPolynomial.monomial_zero', map_one]
        simp [f, hu0, hm0]
      | succ i =>
        dsimp [f]
        rw [Finset.mul_sum]
        refine Finset.sum_congr (by ext e; simp) (fun e he => ?_)
        have hbi : (e ⟨i + 1, Nat.succ_pos i⟩).testBit (J' - i) = true := by
          simp only [Finset.mem_filter] at he; exact he.2
        rw [MvPolynomial.monomial_mul, one_mul]
        refine congrArg (fun m => MvPolynomial.monomial m (MvPolynomial.coeff e q)) ?_
        ext y
        simp only [uShift, J, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hy : (⟨i + 1, Nat.succ_pos i⟩ : ℕ+) = y
        · subst hy; simp only [if_pos rfl, ite_true]
          have hle := pow_two_le_of_testBit hbi
          rw [show J' + 1 - (i + 1) = J' - i by omega]; omega
        · rw [if_neg hy]; omega
    rw [Finset.sum_congr rfl hsum_k]
    conv_lhs => rw [q.as_sum]
    have hpart : ∀ e ∈ q.support,
        (∑ k ∈ Finset.range (J' + 2),
          if (match k with
              | 0 => monoInK J e
              | i + 1 => (e ⟨i + 1, Nat.succ_pos i⟩).testBit (J' - i) = true) then
            MvPolynomial.monomial e (MvPolynomial.coeff e q) else 0) =
        MvPolynomial.monomial e (MvPolynomial.coeff e q) := by
      intro e he
      by_cases hex : ∃ i < J' + 1, (e ⟨i + 1, Nat.succ_pos i⟩).testBit (J' - i) = true
      · obtain ⟨i, hi, hbi⟩ := hex
        have hnot0 : ¬ monoInK J e := by
          intro hmono
          have hd := hmono ⟨i + 1, Nat.succ_pos i⟩ (by show i + 1 ≤ J; omega)
          dsimp at hd
          have hd' : 2 ^ (J' - i + 1) ∣ e ⟨i + 1, Nat.succ_pos i⟩ := by
            rwa [show J + 1 - (i + 1) = J' - i + 1 by dsimp [J]; omega] at hd
          have hbf := (dvd_pow_two_succ_iff (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ _)) hd')).mp hd'
          rw [hbi] at hbf; cases hbf
        have hite : ∀ k ∈ Finset.range (J' + 2),
            (if (match k with
                | 0 => monoInK J e
                | j + 1 => (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J' - j) = true) then
              MvPolynomial.monomial e (MvPolynomial.coeff e q) else 0) =
            if k = i + 1 then MvPolynomial.monomial e (MvPolynomial.coeff e q) else 0 := by
          intro k hk
          rw [Finset.mem_range] at hk
          cases k with
          | zero => simp [hnot0]
          | succ j =>
            by_cases hji : j = i
            · subst hji; simp [hbi]
            · have hbj_false : ¬((e ⟨j + 1, Nat.succ_pos j⟩).testBit (J' - j) = true) := by
                intro hbj
                rcases lt_or_gt_of_ne hji with hlt | hgt
                · exact hno2 e he j (by omega) i hi hlt ⟨hbj, hbi⟩
                · exact hno2 e he i hi j (by omega) hgt ⟨hbi, hbj⟩
              simp [hbj_false, hji]
        rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
      · push_neg at hex
        have hmono0 : monoInK J e := by
          intro r hr
          have hd_prev : 2 ^ (J' + 1 - (r : ℕ)) ∣ e r := by
            by_cases hrJ' : (r : ℕ) ≤ J'
            · exact hqK e he r hrJ'
            · have hreq : (r : ℕ) = J' + 1 := by omega
              rw [hreq, Nat.sub_self, pow_zero]; exact one_dvd _
          rw [show J + 1 - (r : ℕ) = J' + 1 - (r : ℕ) + 1 by dsimp [J]; omega,
            dvd_pow_two_succ_iff hd_prev]
          let t : ℕ := (r : ℕ) - 1
          have hr1 : 1 ≤ (r : ℕ) := r.pos
          have hr_eq : r = ⟨t + 1, Nat.succ_pos t⟩ := Subtype.ext (Nat.sub_add_cancel hr1).symm
          have hnt := hex t (by dsimp [t]; omega)
          have hbf : (e ⟨t + 1, Nat.succ_pos t⟩).testBit (J' - t) = false := by
            cases h : (e ⟨t + 1, Nat.succ_pos t⟩).testBit (J' - t) <;> simp_all
          have hsub : J' + 1 - (r : ℕ) = J' - t := by dsimp [t]; omega
          rw [hsub, hr_eq]
          exact hbf
        have hite : ∀ k ∈ Finset.range (J' + 2),
            (if (match k with
                | 0 => monoInK J e
                | j + 1 => (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J' - j) = true) then
              MvPolynomial.monomial e (MvPolynomial.coeff e q) else 0) =
            if k = 0 then MvPolynomial.monomial e (MvPolynomial.coeff e q) else 0 := by
          intro k hk
          rw [Finset.mem_range] at hk
          cases k with
          | zero => simp [hmono0]
          | succ j => simp [hex j (by omega)]
        rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
    calc ∑ e ∈ q.support, MvPolynomial.monomial e (MvPolynomial.coeff e q)
        = ∑ e ∈ q.support, ∑ k ∈ Finset.range (J' + 2),
            if (match k with
                | 0 => monoInK J e
                | i + 1 => (e ⟨i + 1, Nat.succ_pos i⟩).testBit (J' - i) = true) then
              MvPolynomial.monomial e (MvPolynomial.coeff e q) else 0 :=
          Finset.sum_congr rfl (fun e he => (hpart e he).symm)
      _ = ∑ k ∈ Finset.range (J' + 2), ∑ e ∈ q.support,
            if (match k with
                | 0 => monoInK J e
                | i + 1 => (e ⟨i + 1, Nat.succ_pos i⟩).testBit (J' - i) = true) then
              MvPolynomial.monomial e (MvPolynomial.coeff e q) else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun k _ => by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun e _ => ?_)
            cases k <;> split_ifs <;> rfl)

private lemma poincare_curl_and_diag {J' : ℕ} {f : ℕ → MilnorDual}
    (hf_inKJ : ∀ k < J' + 2, inKJ (J' + 1) (f k))
    (hDp_sum : ∑ k ∈ Finset.range (J' + 2), ∑ m ∈ Finset.range (J' + 2),
      MvPolynomial.monomial (uShift (J' + 1) k + uShift (J' + 1) m) (1 : ZMod 2) *
        deltaOp (J' + 1) m (f k) = 0) :
    (∀ a < J' + 2, ∀ b < J' + 2, a ≠ b → deltaOp (J' + 1) b (f a) = deltaOp (J' + 1) a (f b)) ∧
    deltaOp (J' + 1) 0 (f 0) +
      ∑ i ∈ Finset.range (J' + 1),
        MvPolynomial.monomial (vShift (J' + 1) i) (1 : ZMod 2) *
          deltaOp (J' + 1) (i + 1) (f (i + 1)) = 0 := by
  let J := J' + 1
  have hcoeff_zero : ∀ e : ℕ+ →₀ ℕ,
      ∑ k ∈ Finset.range (J' + 2), ∑ m ∈ Finset.range (J' + 2),
        MvPolynomial.coeff e
          (MvPolynomial.monomial (uShift J k + uShift J m) (1 : ZMod 2) * deltaOp J m (f k)) = 0 := by
    intro e
    have h := congrArg (MvPolynomial.coeff e) hDp_sum
    simpa [MvPolynomial.coeff_sum] using h
  constructor
  · intro a ha b hb hab
    rw [← add_eq_zero_iff_eq]
    ext e
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_zero]
    by_cases hmono_e : monoInK J e
    · let e' := e + uShift J a + uShift J b
      have h0 := hcoeff_zero e'
      have hterm : ∀ k ∈ Finset.range (J' + 2), ∀ m ∈ Finset.range (J' + 2),
          MvPolynomial.coeff e'
            (MvPolynomial.monomial (uShift J k + uShift J m) (1 : ZMod 2) * deltaOp J m (f k)) =
          if (k = a ∧ m = b) ∨ (k = b ∧ m = a) then MvPolynomial.coeff e (deltaOp J m (f k)) else 0 := by
        intro k hk m hm
        rw [Finset.mem_range] at hk hm
        by_cases hpair : (k = a ∧ m = b) ∨ (k = b ∧ m = a)
        · rw [if_pos hpair]
          have hsum_eq : uShift J k + uShift J m = uShift J a + uShift J b := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact add_comm _ _
          rw [hsum_eq]
          have he'_eq : e' = (uShift J a + uShift J b) + e := by
            simp only [e', add_assoc, add_comm]
          rw [he'_eq, MvPolynomial.coeff_monomial_mul, one_mul]
        · rw [if_neg hpair]
          by_contra hne
          rw [(deltaOp J m (f k)).as_sum, Finset.mul_sum, MvPolynomial.coeff_sum] at hne
          have hex : ∃ e₀ ∈ (deltaOp J m (f k)).support,
              MvPolynomial.coeff e' (MvPolynomial.monomial (uShift J k + uShift J m) (1 : ZMod 2) *
                MvPolynomial.monomial e₀ (MvPolynomial.coeff e₀ (deltaOp J m (f k)))) ≠ 0 := by
            by_contra hall; push_neg at hall; exact hne (Finset.sum_eq_zero hall)
          obtain ⟨e₀, he₀, hnz⟩ := hex
          rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial] at hnz
          have heq_e' : uShift J k + uShift J m + e₀ = e' := by
            by_contra hne'; rw [if_neg hne'] at hnz; exact hnz rfl
          have he₀_mono : monoInK J e₀ := deltaOp_inKJ (hf_inKJ k hk) hm e₀ he₀
          have hiff : ∀ r < J' + 1,
              ((k = r + 1 ∧ m ≠ r + 1) ∨ (m = r + 1 ∧ k ≠ r + 1)) ↔
              ((a = r + 1 ∧ b ≠ r + 1) ∨ (b = r + 1 ∧ a ≠ r + 1)) := by
            intro r hr
            have h1 := active_u_bit_of_add_uShift he₀_mono hk hm r hr
            have h2 := active_u_bit_of_add_uShift hmono_e ha hb r hr
            have heq2 : e₀ + uShift J k + uShift J m = e' := by
              rw [← heq_e']; abel
            rw [heq2] at h1
            rw [h1] at h2
            simp only [decide_eq_decide] at h2
            exact h2
          have hkm : (k = a ∧ m = b) ∨ (k = b ∧ m = a) := by
            by_cases ha0 : a = 0
            · have hb1 : b - 1 + 1 = b := by omega
              have h1 := (hiff (b - 1) (by omega)).mpr (Or.inr ⟨hb1.symm, by omega⟩)
              rw [hb1] at h1
              rcases h1 with ⟨rfl, hmb⟩ | ⟨rfl, hkb⟩
              · by_cases hm0 : m = 0
                · omega
                · have hm1 : m - 1 + 1 = m := by omega
                  have h2 := (hiff (m - 1) (by omega)).mp (Or.inr ⟨hm1.symm, by omega⟩)
                  rw [hm1] at h2; omega
              · by_cases hk0 : k = 0
                · omega
                · have hk1 : k - 1 + 1 = k := by omega
                  have h2 := (hiff (k - 1) (by omega)).mp (Or.inl ⟨hk1.symm, by omega⟩)
                  rw [hk1] at h2; omega
            · by_cases hb0 : b = 0
              · have ha1 : a - 1 + 1 = a := by omega
                have h1 := (hiff (a - 1) (by omega)).mpr (Or.inl ⟨ha1.symm, by omega⟩)
                rw [ha1] at h1
                rcases h1 with ⟨rfl, hma⟩ | ⟨rfl, hka⟩
                · by_cases hm0 : m = 0
                  · omega
                  · have hm1 : m - 1 + 1 = m := by omega
                    have h2 := (hiff (m - 1) (by omega)).mp (Or.inr ⟨hm1.symm, by omega⟩)
                    rw [hm1] at h2; omega
                · by_cases hk0 : k = 0
                  · omega
                  · have hk1 : k - 1 + 1 = k := by omega
                    have h2 := (hiff (k - 1) (by omega)).mp (Or.inl ⟨hk1.symm, by omega⟩)
                    rw [hk1] at h2; omega
              · have ha1 : a - 1 + 1 = a := by omega
                have hb1 : b - 1 + 1 = b := by omega
                have h1 := (hiff (a - 1) (by omega)).mpr (Or.inl ⟨ha1.symm, by omega⟩)
                have h2 := (hiff (b - 1) (by omega)).mpr (Or.inr ⟨hb1.symm, by omega⟩)
                rw [ha1] at h1; rw [hb1] at h2; omega
          exact hpair hkm
      have h0' : ∑ k ∈ Finset.range (J' + 2), ∑ m ∈ Finset.range (J' + 2),
          (if (k = a ∧ m = b) ∨ (k = b ∧ m = a) then MvPolynomial.coeff e (deltaOp J m (f k)) else 0) = 0 := by
        calc _ = ∑ k ∈ Finset.range (J' + 2), ∑ m ∈ Finset.range (J' + 2),
              MvPolynomial.coeff e'
                (MvPolynomial.monomial (uShift J k + uShift J m) (1 : ZMod 2) * deltaOp J m (f k)) :=
            Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun m hm => (hterm k hk m hm).symm))
          _ = 0 := h0
      have houter : ∀ k ∈ Finset.range (J' + 2),
          (∑ m ∈ Finset.range (J' + 2),
            if (k = a ∧ m = b) ∨ (k = b ∧ m = a) then MvPolynomial.coeff e (deltaOp J m (f k)) else 0) =
          (if k = a then MvPolynomial.coeff e (deltaOp J b (f a)) else 0) +
          (if k = b then MvPolynomial.coeff e (deltaOp J a (f b)) else 0) := by
        intro k _
        by_cases hka : k = a
        · subst hka
          rw [if_pos rfl, if_neg hab, add_zero]
          have hinner : ∀ m ∈ Finset.range (J' + 2),
              (if (k = k ∧ m = b) ∨ (k = b ∧ m = k) then MvPolynomial.coeff e (deltaOp J m (f k)) else 0) =
              if m = b then MvPolynomial.coeff e (deltaOp J m (f k)) else 0 := by
            intro m _; simp [hab]
          rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hb)]
        · by_cases hkb : k = b
          · subst hkb
            rw [if_neg hka, if_pos rfl, zero_add]
            have hinner : ∀ m ∈ Finset.range (J' + 2),
                (if (k = a ∧ m = k) ∨ (k = k ∧ m = a) then MvPolynomial.coeff e (deltaOp J m (f k)) else 0) =
                if m = a then MvPolynomial.coeff e (deltaOp J m (f k)) else 0 := by
              intro m _; simp [hka]
            rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr ha)]
          · rw [if_neg hka, if_neg hkb, add_zero]
            refine Finset.sum_eq_zero (fun m _ => by simp [hka, hkb])
      rw [Finset.sum_congr rfl houter, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr ha), if_pos (Finset.mem_range.mpr hb)] at h0'
      exact h0'
    · have h1 : MvPolynomial.coeff e (deltaOp J b (f a)) = 0 := by
        by_contra h; exact hmono_e (deltaOp_inKJ (hf_inKJ a ha) hb e (MvPolynomial.mem_support_iff.mpr h))
      have h2 : MvPolynomial.coeff e (deltaOp J a (f b)) = 0 := by
        by_contra h; exact hmono_e (deltaOp_inKJ (hf_inKJ b hb) ha e (MvPolynomial.mem_support_iff.mpr h))
      rw [h1, h2, add_zero]
  · ext e
    rw [MvPolynomial.coeff_zero]
    by_cases hmono_e : monoInK J e
    · have h0 := hcoeff_zero e
      have hterm : ∀ k ∈ Finset.range (J' + 2), ∀ m ∈ Finset.range (J' + 2),
          MvPolynomial.coeff e
            (MvPolynomial.monomial (uShift J k + uShift J m) (1 : ZMod 2) * deltaOp J m (f k)) =
          if k = m then
            MvPolynomial.coeff e
              (MvPolynomial.monomial (uShift J k + uShift J k) (1 : ZMod 2) * deltaOp J k (f k))
          else 0 := by
        intro k hk m hm
        rw [Finset.mem_range] at hk hm
        by_cases hkm : k = m
        · subst hkm; rw [if_pos rfl]
        · rw [if_neg hkm]
          by_contra hne
          rw [(deltaOp J m (f k)).as_sum, Finset.mul_sum, MvPolynomial.coeff_sum] at hne
          have hex : ∃ e₀ ∈ (deltaOp J m (f k)).support,
              MvPolynomial.coeff e (MvPolynomial.monomial (uShift J k + uShift J m) (1 : ZMod 2) *
                MvPolynomial.monomial e₀ (MvPolynomial.coeff e₀ (deltaOp J m (f k)))) ≠ 0 := by
            by_contra hall; push_neg at hall; exact hne (Finset.sum_eq_zero hall)
          obtain ⟨e₀, he₀, hnz⟩ := hex
          rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial] at hnz
          have heq_e : e₀ + uShift J k + uShift J m = e := by
            by_contra hne'; rw [if_neg (by intro h; apply hne'; rw [← h]; abel)] at hnz; exact hnz rfl
          have he₀_mono : monoInK J e₀ := deltaOp_inKJ (hf_inKJ k hk) hm e₀ he₀
          let r : ℕ := max k m - 1
          have hr : r < J' + 1 := by dsimp [r]; omega
          have h1 := active_u_bit_of_add_uShift he₀_mono hk hm r hr
          rw [heq_e] at h1
          have h2 : (e ⟨r + 1, Nat.succ_pos r⟩).testBit (J' - r) = false := by
            have hd := hmono_e ⟨r + 1, Nat.succ_pos r⟩ (by show r + 1 ≤ J; omega)
            dsimp at hd
            have hd' : 2 ^ (J' - r + 1) ∣ e ⟨r + 1, Nat.succ_pos r⟩ := by
              rwa [show J + 1 - (r + 1) = J' - r + 1 by dsimp [J]; omega] at hd
            exact (dvd_pow_two_succ_iff (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ _)) hd')).mp hd'
          rw [h2] at h1
          have htrue : (k = r + 1 ∧ m ≠ r + 1) ∨ (m = r + 1 ∧ k ≠ r + 1) := by
            dsimp [r]; omega
          rw [decide_eq_true htrue] at h1
          cases h1
      have h0' : ∑ k ∈ Finset.range (J' + 2),
          MvPolynomial.coeff e
            (MvPolynomial.monomial (uShift J k + uShift J k) (1 : ZMod 2) * deltaOp J k (f k)) = 0 := by
        rw [← h0]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hin : ∑ m ∈ Finset.range (J' + 2),
            MvPolynomial.coeff e
              (MvPolynomial.monomial (uShift J k + uShift J m) (1 : ZMod 2) * deltaOp J m (f k)) =
            ∑ m ∈ Finset.range (J' + 2),
              if k = m then
                MvPolynomial.coeff e
                  (MvPolynomial.monomial (uShift J k + uShift J k) (1 : ZMod 2) * deltaOp J k (f k))
              else 0 :=
          Finset.sum_congr rfl (fun m hm => hterm k hk m hm)
        rw [hin, Finset.sum_ite_eq, if_pos hk]
      rw [Finset.sum_range_succ', add_comm] at h0'
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sum]
      trans (MvPolynomial.coeff e (MvPolynomial.monomial (uShift J 0 + uShift J 0) (1 : ZMod 2) * deltaOp J 0 (f 0)) +
        ∑ i ∈ Finset.range (J' + 1),
          MvPolynomial.coeff e (MvPolynomial.monomial (uShift J (i + 1) + uShift J (i + 1)) (1 : ZMod 2) *
            deltaOp J (i + 1) (f (i + 1))))
      · congr 1
        · have hu0 : uShift J 0 = 0 := varShift_zero _
          have hm0 : MvPolynomial.monomial (0 : ℕ+ →₀ ℕ) (1 : ZMod 2) = 1 := by
            rw [MvPolynomial.monomial_zero', map_one]
          rw [hu0, add_zero, hm0, one_mul]
        · refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [Finset.mem_range] at hi
          rw [uShift_add_self J i hi]
      · exact h0'
    · have hLHS_inKJ : inKJ J (deltaOp J 0 (f 0) +
          ∑ i ∈ Finset.range J, MvPolynomial.monomial (vShift J i) (1 : ZMod 2) * deltaOp J (i + 1) (f (i + 1))) := by
        refine inKJ_add (deltaOp_inKJ (hf_inKJ 0 (by omega)) (by omega)) ?_
        refine inKJ_sum _ _ (fun i hi => ?_)
        rw [Finset.mem_range] at hi
        intro e' he'
        rw [(deltaOp J (i + 1) (f (i + 1))).as_sum, Finset.mul_sum, MvPolynomial.mem_support_iff,
          MvPolynomial.coeff_sum] at he'
        have hex : ∃ e₀ ∈ (deltaOp J (i + 1) (f (i + 1))).support,
            MvPolynomial.coeff e' (MvPolynomial.monomial (vShift J i) (1 : ZMod 2) *
              MvPolynomial.monomial e₀ (MvPolynomial.coeff e₀ (deltaOp J (i + 1) (f (i + 1))))) ≠ 0 := by
          by_contra hall; push_neg at hall; exact he' (Finset.sum_eq_zero hall)
        obtain ⟨e₀, he₀, hnz⟩ := hex
        rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial] at hnz
        have heq : vShift J i + e₀ = e' := by
          by_contra hne; rw [if_neg hne] at hnz; exact hnz rfl
        rw [← heq, add_comm]
        exact monoInK_add_vShift (deltaOp_inKJ (hf_inKJ (i + 1) (by omega)) (by omega) e₀ he₀) (by omega)
      by_contra hnz
      exact hmono_e (hLHS_inKJ e (MvPolynomial.mem_support_iff.mpr hnz))

private lemma poincare_diag_zero {J : ℕ} {f : ℕ → MilnorDual}
    (hf_inKJ : ∀ k < J + 1, inKJ J (f k))
    (hcurl : ∀ a < J + 1, ∀ b < J + 1, a ≠ b → deltaOp J b (f a) = deltaOp J a (f b))
    (hdiag : deltaOp J 0 (f 0) +
      ∑ i ∈ Finset.range J, MvPolynomial.monomial (vShift J i) (1 : ZMod 2) * deltaOp J (i + 1) (f (i + 1)) = 0) :
    ∀ k < J + 1, deltaOp J k (f k) = 0 := by
  have hdiag_bits_false : ∀ k < J + 1, ∀ e ∈ (deltaOp J k (f k)).support,
      ∀ j < J + 1, (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = false := by
    intro k hk e he j hj
    by_cases hjk : j = k
    · subst j; exact deltaOp_bit_false (hf_inKJ k hk) hk he
    · by_contra htrue
      have hbj : (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = true := by
        cases h : (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) <;> simp_all
      have he_c : MvPolynomial.coeff (e + vShift J k) (f k) ≠ 0 := by
        rw [MvPolynomial.mem_support_iff, coeff_deltaOp (hf_inKJ k hk) hk] at he
        split_ifs at he with hbf
        · exact he
        · exact absurd rfl he
      have hbf_k : (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = false :=
        deltaOp_bit_false (hf_inKJ k hk) hk he
      let e₁ := e + vShift J k - vShift J j
      have hne_kj : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) ≠ ⟨j + 1, Nat.succ_pos j⟩ := by
        intro h; exact hjk (Nat.succ.inj (congrArg PNat.val h)).symm
      have he₁_j : (e₁ ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = false := by
        have heq_j : e₁ ⟨j + 1, Nat.succ_pos j⟩ = e ⟨j + 1, Nat.succ_pos j⟩ - 2 ^ (J - j) := by
          simp only [e₁, vShift, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply,
            Finsupp.single_apply, if_neg hne_kj, if_pos rfl, ite_true, add_zero]
        rw [heq_j]
        have hd_j : 2 ^ (J - j) ∣ e ⟨j + 1, Nat.succ_pos j⟩ :=
          monoInK_dvd_vShift (deltaOp_inKJ (hf_inKJ k hk) hk e he) hj
        exact (testBit_sub_pow_two_of_dvd hd_j hbj).2.2
      have he₁_add : e₁ + vShift J j = e + vShift J k := by
        ext y
        simp only [e₁, vShift, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        have hle : 2 ^ (J - j) ≤ e ⟨j + 1, Nat.succ_pos j⟩ := pow_two_le_of_testBit hbj
        by_cases h1 : (⟨j + 1, Nat.succ_pos j⟩ : ℕ+) = y
        · subst h1; simp only [if_pos rfl, ite_true, if_neg hne_kj]; omega
        · rw [if_neg h1]; omega
      have he₁_mem : e₁ ∈ (deltaOp J j (f k)).support := by
        rw [MvPolynomial.mem_support_iff, coeff_deltaOp (hf_inKJ k hk) hj, if_pos he₁_j, he₁_add]
        exact he_c
      rw [hcurl k hk j hj (Ne.symm hjk)] at he₁_mem
      have hcontr := deltaOp_bit_false (hf_inKJ j hj) hk he₁_mem
      have heq_k : e₁ ⟨k + 1, Nat.succ_pos k⟩ = e ⟨k + 1, Nat.succ_pos k⟩ + 2 ^ (J - k) := by
        simp only [e₁, vShift, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply,
          Finsupp.single_apply, if_pos rfl, ite_true, if_neg hne_kj.symm, Nat.sub_zero]
      rw [heq_k] at hcontr
      have hd_k : 2 ^ (J - k + 1) ∣ e ⟨k + 1, Nat.succ_pos k⟩ :=
        (dvd_pow_two_succ_iff (monoInK_dvd_vShift (deltaOp_inKJ (hf_inKJ k hk) hk e he) hk)).mpr hbf_k
      rw [(testBit_add_pow_two_of_dvd hd_k).2.1] at hcontr
      cases hcontr
  intro k hk
  ext e
  rw [MvPolynomial.coeff_zero]
  by_contra hnz
  have he_mem : e ∈ (deltaOp J k (f k)).support := MvPolynomial.mem_support_iff.mpr hnz
  cases k with
  | zero =>
    have h0 := congrArg (MvPolynomial.coeff e) hdiag
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_sum] at h0
    have hrest : ∑ i ∈ Finset.range J,
        MvPolynomial.coeff e (MvPolynomial.monomial (vShift J i) (1 : ZMod 2) *
          deltaOp J (i + 1) (f (i + 1))) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      rw [(deltaOp J (i + 1) (f (i + 1))).as_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero (fun e₀ he₀ => ?_)
      rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_neg]
      intro heq
      have hbf := hdiag_bits_false 0 (by omega) e he_mem i (by omega)
      rw [← heq] at hbf
      have hbf₀ := hdiag_bits_false (i + 1) (by omega) e₀ he₀ i (by omega)
      have hd₀ : 2 ^ (J - i + 1) ∣ e₀ ⟨i + 1, Nat.succ_pos i⟩ :=
        (dvd_pow_two_succ_iff (monoInK_dvd_vShift (deltaOp_inKJ (hf_inKJ (i + 1) (by omega)) (by omega) e₀ he₀) (by omega))).mpr hbf₀
      have heq_i : (vShift J i + e₀) ⟨i + 1, Nat.succ_pos i⟩ = e₀ ⟨i + 1, Nat.succ_pos i⟩ + 2 ^ (J - i) := by
        simp [vShift, varShift_succ, add_comm]
      rw [heq_i, (testBit_add_pow_two_of_dvd hd₀).2.1] at hbf
      cases hbf
    rw [hrest, add_zero] at h0
    exact hnz h0
  | succ i0 =>
    have hi0 : i0 < J := by omega
    let e' := vShift J i0 + e
    have h0 := congrArg (MvPolynomial.coeff e') hdiag
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_sum] at h0
    have hbf_e : ∀ j < J + 1, (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = false :=
      hdiag_bits_false (i0 + 1) hk e he_mem
    have hd_e : 2 ^ (J - i0 + 1) ∣ e ⟨i0 + 1, Nat.succ_pos i0⟩ :=
      (dvd_pow_two_succ_iff (monoInK_dvd_vShift (deltaOp_inKJ (hf_inKJ (i0 + 1) hk) hk e he_mem) (by omega))).mpr (hbf_e i0 (by omega))
    have he'_bit : (e' ⟨i0 + 1, Nat.succ_pos i0⟩).testBit (J - i0) = true := by
      have heq_i : e' ⟨i0 + 1, Nat.succ_pos i0⟩ = e ⟨i0 + 1, Nat.succ_pos i0⟩ + 2 ^ (J - i0) := by
        simp [e', vShift, varShift_succ, add_comm]
      rw [heq_i]
      exact (testBit_add_pow_two_of_dvd hd_e).2.1
    have hzero0 : MvPolynomial.coeff e' (deltaOp J 0 (f 0)) = 0 := by
      by_contra h
      have hbf0 := hdiag_bits_false 0 (by omega) e' (MvPolynomial.mem_support_iff.mpr h) i0 (by omega)
      rw [he'_bit] at hbf0; cases hbf0
    have hsum_eq : ∑ i ∈ Finset.range J,
        MvPolynomial.coeff e' (MvPolynomial.monomial (vShift J i) (1 : ZMod 2) *
          deltaOp J (i + 1) (f (i + 1))) = MvPolynomial.coeff e (deltaOp J (i0 + 1) (f (i0 + 1))) := by
      have hite : ∀ i ∈ Finset.range J,
          MvPolynomial.coeff e' (MvPolynomial.monomial (vShift J i) (1 : ZMod 2) *
            deltaOp J (i + 1) (f (i + 1))) =
          if i = i0 then MvPolynomial.coeff e (deltaOp J (i0 + 1) (f (i0 + 1))) else 0 := by
        intro i hi
        rw [Finset.mem_range] at hi
        by_cases hii : i = i0
        · subst hii
          rw [if_pos rfl, MvPolynomial.coeff_monomial_mul, one_mul]
        · rw [if_neg hii]
          rw [(deltaOp J (i + 1) (f (i + 1))).as_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero (fun e₀ he₀ => ?_)
          rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_neg]
          intro heq
          have hne : (⟨i + 1, Nat.succ_pos i⟩ : ℕ+) ≠ ⟨i0 + 1, Nat.succ_pos i0⟩ := by
            intro h; exact hii (Nat.succ.inj (congrArg PNat.val h))
          have heq_i0 : (vShift J i + e₀) ⟨i0 + 1, Nat.succ_pos i0⟩ = e₀ ⟨i0 + 1, Nat.succ_pos i0⟩ := by
            simp only [vShift, varShift_succ, Finsupp.add_apply, Finsupp.single_apply, if_neg hne,
              zero_add]
          have hbf₀ := hdiag_bits_false (i + 1) (by omega) e₀ he₀ i0 (by omega)
          rw [← heq, heq_i0, hbf₀] at he'_bit
          cases he'_bit
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hi0)]
    rw [hzero0, zero_add, hsum_eq] at h0
    exact hnz h0

private noncomputable def poincarePart (J : ℕ) (f : ℕ → MilnorDual) (k : ℕ) : MilnorDual :=
  ∑ e ∈ (f k).support,
    if (∀ j < k, (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = false) then
      MvPolynomial.monomial (e + vShift J k) (MvPolynomial.coeff e (f k))
    else 0

private lemma poincarePart_inKJ {J k : ℕ} {f : ℕ → MilnorDual}
    (hfk : inKJ J (f k)) (hk : k < J + 1) :
    inKJ J (poincarePart J f k) := by
  refine inKJ_sum _ _ (fun e he => ?_)
  split_ifs with hlt
  · intro e' he'
    have heq : e' = e + vShift J k := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at he'
      by_contra hne; rw [if_neg (Ne.symm hne)] at he'; exact he' rfl
    rw [heq]
    exact monoInK_add_vShift (hfk e he) hk
  · intro e' he'; simp at he'

private lemma deltaOp_poincarePart_raw {J k m : ℕ} {f : ℕ → MilnorDual}
    (hfk : inKJ J (f k)) (hk : k < J + 1) (hm : m < J + 1) :
    deltaOp J m (poincarePart J f k) =
      ∑ e ∈ (f k).support,
        if (∀ j < k, (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = false) ∧
           ((e + vShift J k) ⟨m + 1, Nat.succ_pos m⟩).testBit (J - m) = true then
          MvPolynomial.monomial (e + vShift J k - vShift J m) (MvPolynomial.coeff e (f k))
        else 0 := by
  unfold poincarePart
  rw [deltaOp_sum hm _ _ (fun e he => by
    split_ifs with hlt
    · intro e' he'
      have heq : e' = e + vShift J k := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at he'
        by_contra hne; rw [if_neg (Ne.symm hne)] at he'; exact he' rfl
      rw [heq]; exact monoInK_add_vShift (hfk e he) hk
    · intro e' he'; simp at he')]
  refine Finset.sum_congr rfl (fun e he => ?_)
  by_cases hlt : ∀ j < k, (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = false
  · rw [if_pos hlt]
    unfold deltaOp
    have hsupp : (MvPolynomial.monomial (e + vShift J k) (MvPolynomial.coeff e (f k))).support =
        {e + vShift J k} := by
      rw [MvPolynomial.support_monomial, if_neg (MvPolynomial.mem_support_iff.mp he)]
    rw [hsupp, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]
    by_cases hb : ((e + vShift J k) ⟨m + 1, Nat.succ_pos m⟩).testBit (J - m) = true
    · rw [if_pos hb, if_pos ⟨hlt, hb⟩]
    · rw [if_neg hb, if_neg (by tauto)]
  · rw [if_neg hlt, if_neg (fun h => hlt h.1)]
    simp [deltaOp]

private lemma deltaOp_poincarePart_lt {J k m : ℕ} {f : ℕ → MilnorDual}
    (hfk : inKJ J (f k)) (hk : k < J + 1) (hm : m < J + 1) (hmk : m < k) :
    deltaOp J m (poincarePart J f k) = 0 := by
  rw [deltaOp_poincarePart_raw hfk hk hm]
  refine Finset.sum_eq_zero (fun e _ => ?_)
  rw [if_neg]
  rintro ⟨hlt, hbm⟩
  have hne : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) ≠ ⟨m + 1, Nat.succ_pos m⟩ := by
    intro h; have := Nat.succ.inj (congrArg PNat.val h); omega
  have heq_m : (e + vShift J k) ⟨m + 1, Nat.succ_pos m⟩ = e ⟨m + 1, Nat.succ_pos m⟩ := by
    simp only [vShift, varShift_succ, Finsupp.add_apply, Finsupp.single_apply, if_neg hne,
      add_zero]
  rw [heq_m, hlt m hmk] at hbm; cases hbm

private lemma deltaOp_poincarePart_self {J m : ℕ} {f : ℕ → MilnorDual}
    (hfm : inKJ J (f m)) (hm : m < J + 1)
    (hbit : ∀ e ∈ (f m).support, (e ⟨m + 1, Nat.succ_pos m⟩).testBit (J - m) = false) :
    deltaOp J m (poincarePart J f m) =
      ∑ e ∈ (f m).support,
        if (∀ j < m, (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = false) then
          MvPolynomial.monomial e (MvPolynomial.coeff e (f m)) else 0 := by
  rw [deltaOp_poincarePart_raw hfm hm hm]
  refine Finset.sum_congr rfl (fun e he => ?_)
  have hd_m : 2 ^ (J - m + 1) ∣ e ⟨m + 1, Nat.succ_pos m⟩ :=
    (dvd_pow_two_succ_iff (monoInK_dvd_vShift (hfm e he) hm)).mpr (hbit e he)
  have hbm : ((e + vShift J m) ⟨m + 1, Nat.succ_pos m⟩).testBit (J - m) = true := by
    simp only [vShift, varShift_succ, Finsupp.add_apply, Finsupp.single_eq_same]
    exact (testBit_add_pow_two_of_dvd hd_m).2.1
  have hsub : e + vShift J m - vShift J m = e := by
    ext y; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
  rw [hbm, hsub]; simp

private lemma deltaOp_poincarePart_gt {J k m : ℕ} {f : ℕ → MilnorDual}
    (hfk : inKJ J (f k)) (hfm : inKJ J (f m)) (hk : k < J + 1) (hm : m < J + 1) (hkm : k < m)
    (hcurl_km : deltaOp J m (f k) = deltaOp J k (f m))
    (hbit_k : ∀ e ∈ (f k).support, (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = false) :
    deltaOp J m (poincarePart J f k) =
      ∑ e ∈ (f m).support,
        if (∀ j < k, (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = false) ∧
           (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = true then
          MvPolynomial.monomial e (MvPolynomial.coeff e (f m)) else 0 := by
  rw [deltaOp_poincarePart_raw hfk hk hm]
  ext e'
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  have hne_km : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) ≠ ⟨m + 1, Nat.succ_pos m⟩ := by
    intro h; have := Nat.succ.inj (congrArg PNat.val h); omega
  have hRHS : ∑ e ∈ (f m).support,
      MvPolynomial.coeff e'
        (if (∀ j < k, (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = false) ∧
            (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = true then
          MvPolynomial.monomial e (MvPolynomial.coeff e (f m)) else 0) =
      if (∀ j < k, (e' ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = false) ∧
         (e' ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = true then
        MvPolynomial.coeff e' (f m) else 0 := by
    have h1 : ∀ e ∈ (f m).support,
        MvPolynomial.coeff e'
          (if (∀ j < k, (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = false) ∧
              (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = true then
            MvPolynomial.monomial e (MvPolynomial.coeff e (f m)) else 0) =
        if e = e' then
          (if (∀ j < k, (e' ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = false) ∧
              (e' ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = true then
            MvPolynomial.coeff e' (f m) else 0)
        else 0 := by
      intro e _
      by_cases hee : e = e'
      · subst hee; rw [if_pos rfl]; split_ifs <;> simp [MvPolynomial.coeff_monomial]
      · rw [if_neg hee]; split_ifs <;> simp [MvPolynomial.coeff_monomial, hee]
    rw [Finset.sum_congr rfl h1]
    by_cases hmem : e' ∈ (f m).support
    · rw [Finset.sum_ite_eq', if_pos hmem]
    · rw [Finset.sum_ite_eq', if_neg hmem, MvPolynomial.not_mem_support_iff.mp hmem]
      split_ifs <;> rfl
  rw [hRHS]
  by_cases hcond : (∀ j < k, (e' ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = false) ∧
      (e' ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = true
  · rw [if_pos hcond]
    by_cases hmono_e' : monoInK J e'
    · let e₀ := e' - vShift J k
      have hd_k' := monoInK_dvd_vShift hmono_e' hk
      have he₀_k : (e₀ ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = false := by
        simp only [e₀, vShift, varShift_succ, Finsupp.tsub_apply, Finsupp.single_eq_same]
        exact (testBit_sub_pow_two_of_dvd hd_k' hcond.2).2.2
      have he₀_add : e₀ + vShift J k = e' := by
        ext y
        simp only [e₀, vShift, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hy : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) = y
        · subst hy; simp only [if_pos rfl, ite_true]; have := pow_two_le_of_testBit hcond.2; omega
        · rw [if_neg hy]; omega
      have hcurl_coeff : MvPolynomial.coeff e' (f m) = MvPolynomial.coeff e₀ (deltaOp J m (f k)) := by
        rw [hcurl_km, coeff_deltaOp hfm hk, if_pos he₀_k, he₀_add]
      rw [hcurl_coeff, deltaOp, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl (fun e he => ?_)
      have heq_m : (e + vShift J k) ⟨m + 1, Nat.succ_pos m⟩ = e ⟨m + 1, Nat.succ_pos m⟩ := by
        simp only [vShift, varShift_succ, Finsupp.add_apply, Finsupp.single_apply,
          if_neg hne_km, add_zero]
      rw [heq_m]
      by_cases hbm : (e ⟨m + 1, Nat.succ_pos m⟩).testBit (J - m) = true
      · have hsub_eq : (e + vShift J k - vShift J m = e') ↔ (e - vShift J m = e₀) := by
          have hle_m : 2 ^ (J - m) ≤ e ⟨m + 1, Nat.succ_pos m⟩ := pow_two_le_of_testBit hbm
          have hle_k' : 2 ^ (J - k) ≤ e' ⟨k + 1, Nat.succ_pos k⟩ := pow_two_le_of_testBit hcond.2
          constructor
          · intro h; ext y
            have hy := congrArg (fun f : ℕ+ →₀ ℕ => f y) h
            simp only [e₀, vShift, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply,
              Finsupp.single_apply] at hy ⊢
            by_cases h1 : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) = y
            · subst h1; simp only [if_pos rfl, ite_true, if_neg hne_km.symm] at hy ⊢; omega
            · by_cases h2 : (⟨m + 1, Nat.succ_pos m⟩ : ℕ+) = y
              · subst h2; simp only [if_neg h1, if_pos rfl, ite_true] at hy ⊢; omega
              · simp only [if_neg h1, if_neg h2] at hy ⊢; omega
          · intro h; ext y
            have hy := congrArg (fun f : ℕ+ →₀ ℕ => f y) h
            simp only [e₀, vShift, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply,
              Finsupp.single_apply] at hy ⊢
            by_cases h1 : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) = y
            · subst h1; simp only [if_pos rfl, ite_true, if_neg hne_km.symm] at hy ⊢; omega
            · by_cases h2 : (⟨m + 1, Nat.succ_pos m⟩ : ℕ+) = y
              · subst h2; simp only [if_neg h1, if_pos rfl, ite_true] at hy ⊢; omega
              · simp only [if_neg h1, if_neg h2] at hy ⊢; omega
        by_cases hlt : ∀ j < k, (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = false
        · rw [if_pos ⟨hlt, hbm⟩, if_pos hbm, MvPolynomial.coeff_monomial,
            MvPolynomial.coeff_monomial]
          simp only [hsub_eq]
        · rw [if_neg (by tauto), if_pos hbm, MvPolynomial.coeff_zero, MvPolynomial.coeff_monomial,
            if_neg]
          intro heq
          apply hlt
          intro j hj
          have hne_jm : (⟨m + 1, Nat.succ_pos m⟩ : ℕ+) ≠ ⟨j + 1, Nat.succ_pos j⟩ := by
            intro h; have := Nat.succ.inj (congrArg PNat.val h); omega
          have hne_jk : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) ≠ ⟨j + 1, Nat.succ_pos j⟩ := by
            intro h; have := Nat.succ.inj (congrArg PNat.val h); omega
          have hj_eq := congrArg (fun f : ℕ+ →₀ ℕ => f ⟨j + 1, Nat.succ_pos j⟩) heq
          simp only [e₀, vShift, varShift_succ, Finsupp.tsub_apply, Finsupp.single_apply,
            if_neg hne_jm, if_neg hne_jk, Nat.sub_zero] at hj_eq
          rw [hj_eq]
          exact hcond.1 j hj
      · simp [hbm]
    · have hfm0 : MvPolynomial.coeff e' (f m) = 0 := by
        by_contra h; exact hmono_e' (hfm e' (MvPolynomial.mem_support_iff.mpr h))
      rw [hfm0]
      refine Finset.sum_eq_zero (fun e he => ?_)
      split_ifs with h1
      · rw [MvPolynomial.coeff_monomial, if_neg]
        intro heq
        apply hmono_e'
        rw [← heq]
        exact monoInK_sub_vShift (monoInK_add_vShift (hfk e he) hk) hm h1.2
      · simp
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero (fun e he => ?_)
    split_ifs with h1
    · rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq
      apply hcond
      rw [← heq]
      constructor
      · intro j hj
        have hne_jm : (⟨m + 1, Nat.succ_pos m⟩ : ℕ+) ≠ ⟨j + 1, Nat.succ_pos j⟩ := by
          intro h; have := Nat.succ.inj (congrArg PNat.val h); omega
        have hne_jk : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) ≠ ⟨j + 1, Nat.succ_pos j⟩ := by
          intro h; have := Nat.succ.inj (congrArg PNat.val h); omega
        have hj_eq : (e + vShift J k - vShift J m) ⟨j + 1, Nat.succ_pos j⟩ = e ⟨j + 1, Nat.succ_pos j⟩ := by
          simp only [vShift, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply,
            Finsupp.single_apply, if_neg hne_jm, if_neg hne_jk, add_zero, Nat.sub_zero]
        rw [hj_eq]
        exact h1.1 j hj
      · have hk_eq : (e + vShift J k - vShift J m) ⟨k + 1, Nat.succ_pos k⟩ =
            e ⟨k + 1, Nat.succ_pos k⟩ + 2 ^ (J - k) := by
          simp only [vShift, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply,
            Finsupp.single_apply, if_pos rfl, ite_true, if_neg hne_km.symm, Nat.sub_zero]
        rw [hk_eq]
        have hd_k : 2 ^ (J - k + 1) ∣ e ⟨k + 1, Nat.succ_pos k⟩ :=
          (dvd_pow_two_succ_iff (monoInK_dvd_vShift (hfk e he) hk)).mpr (hbit_k e he)
        exact (testBit_add_pow_two_of_dvd hd_k).2.1
    · simp

private lemma poincare_primitive {J d : ℕ} {f : ℕ → MilnorDual}
    (hf_inKJ : ∀ k < J + 1, inKJ J (f k))
    (hf_deg : ∀ k < J + 1, ∀ e ∈ (f k).support, Finsupp.weight milnorVarDeg (e + uShift J k) = d)
    (hcurl : ∀ a < J + 1, ∀ b < J + 1, a ≠ b → deltaOp J b (f a) = deltaOp J a (f b))
    (hdiag_zero : ∀ k < J + 1, deltaOp J k (f k) = 0) :
    ∃ p' : MilnorDual,
      p' ∈ milnorDegreePiece (d + 2 ^ J) ∧
      inKJ J p' ∧
      (∀ m < J + 1, deltaOp J m p' = f m) := by
  let p' : MilnorDual := ∑ k ∈ Finset.range (J + 1), poincarePart J f k
  have hp'_inKJ : inKJ J p' :=
    inKJ_sum _ _ (fun k hk => poincarePart_inKJ (hf_inKJ k (Finset.mem_range.mp hk)) (Finset.mem_range.mp hk))
  have hp'_deg : p' ∈ milnorDegreePiece (d + 2 ^ J) := by
    refine Submodule.sum_mem _ (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    refine Submodule.sum_mem _ (fun e he => ?_)
    split_ifs with hlt
    · change MvPolynomial.IsWeightedHomogeneous milnorVarDeg
        (MvPolynomial.monomial (e + vShift J k) (MvPolynomial.coeff e (f k))) (d + 2 ^ J)
      refine MvPolynomial.isWeightedHomogeneous_monomial milnorVarDeg (e + vShift J k) _ ?_
      exact weightedDegree_add_vShift_sub_uShift J k hk e (hf_deg k hk e he)
    · exact Submodule.zero_mem _
  refine ⟨p', hp'_deg, hp'_inKJ, ?_⟩
  intro m hm
  rw [deltaOp_sum hm _ _ (fun k hk => poincarePart_inKJ (hf_inKJ k (Finset.mem_range.mp hk)) (Finset.mem_range.mp hk))]
  have hfk_bit_false : ∀ k < J + 1, ∀ e ∈ (f k).support,
      (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = false := by
    intro k hk e he
    by_contra h
    have hbt : (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = true := by
      cases hb' : (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) <;> simp_all
    have hd_k := monoInK_dvd_vShift (hf_inKJ k hk e he) hk
    let e₁ := e - vShift J k
    have he₁_f : (e₁ ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = false := by
      simp only [e₁, vShift, varShift_succ, Finsupp.tsub_apply, Finsupp.single_eq_same]
      exact (testBit_sub_pow_two_of_dvd hd_k hbt).2.2
    have he₁_add : e₁ + vShift J k = e := by
      ext y
      simp only [e₁, vShift, varShift_succ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hy : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) = y
      · subst hy; simp only [if_pos rfl, ite_true]; have := pow_two_le_of_testBit hbt; omega
      · rw [if_neg hy]; omega
    have h0 := congrArg (MvPolynomial.coeff e₁) (hdiag_zero k hk)
    rw [MvPolynomial.coeff_zero, coeff_deltaOp (hf_inKJ k hk) hk, if_pos he₁_f, he₁_add] at h0
    exact MvPolynomial.mem_support_iff.mp he h0
  have hsplit : Finset.range (J + 1) = Finset.range (m + 1) ∪ Finset.Ico (m + 1) (J + 1) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr (fun k h1 h2 => by
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega))]
  have hhi : ∑ k ∈ Finset.Ico (m + 1) (J + 1), deltaOp J m (poincarePart J f k) = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    rw [Finset.mem_Ico] at hk
    exact deltaOp_poincarePart_lt (hf_inKJ k hk.2) hk.2 hm (by omega)
  rw [hhi, add_zero, Finset.sum_range_succ,
    deltaOp_poincarePart_self (hf_inKJ m hm) hm (hfk_bit_false m hm)]
  have hlo : ∑ k ∈ Finset.range m, deltaOp J m (poincarePart J f k) =
      ∑ k ∈ Finset.range m, ∑ e ∈ (f m).support,
        if (∀ j < k, (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = false) ∧
           (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = true then
          MvPolynomial.monomial e (MvPolynomial.coeff e (f m)) else 0 := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    exact deltaOp_poincarePart_gt (hf_inKJ k (by omega)) (hf_inKJ m hm) (by omega) hm hk
      (hcurl k (by omega) m hm (ne_of_lt hk)) (hfk_bit_false k (by omega))
  rw [hlo, Finset.sum_comm, ← Finset.sum_add_distrib]
  conv_rhs => rw [(f m).as_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  by_cases hex : ∃ k < m, (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = true
  · let k0 := Nat.find hex
    have hk0_spec : k0 < m ∧ (e ⟨k0 + 1, Nat.succ_pos k0⟩).testBit (J - k0) = true := Nat.find_spec hex
    have hk0_min : ∀ j < k0, (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = false := by
      intro j hj
      have hnot := Nat.find_min hex hj
      cases hb : (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j)
      · rfl
      · exact absurd ⟨by omega, hb⟩ hnot
    have hnot_all : ¬(∀ j < m, (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = false) := by
      intro hall; have := hall k0 hk0_spec.1; rw [hk0_spec.2] at this; cases this
    rw [if_neg hnot_all, add_zero]
    have hite : ∀ k ∈ Finset.range m,
        (if (∀ j < k, (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = false) ∧
            (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = true then
          MvPolynomial.monomial e (MvPolynomial.coeff e (f m)) else 0) =
        if k = k0 then MvPolynomial.monomial e (MvPolynomial.coeff e (f m)) else 0 := by
      intro k _
      by_cases hkk : k = k0
      · subst hkk; rw [if_pos ⟨hk0_min, hk0_spec.2⟩, if_pos rfl]
      · rw [if_neg hkk, if_neg]
        rintro ⟨hlt, hbk⟩
        rcases lt_or_gt_of_ne hkk with h1 | h2
        · rw [hk0_min k h1] at hbk; cases hbk
        · have := hlt k0 h2; rw [hk0_spec.2] at this; cases this
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hk0_spec.1)]
  · push_neg at hex
    have hall : ∀ j < m, (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = false := by
      intro j hj
      have := hex j hj
      cases hb : (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) <;> simp_all
    rw [if_pos hall]
    have hzero : ∑ k ∈ Finset.range m,
        (if (∀ j < k, (e ⟨j + 1, Nat.succ_pos j⟩).testBit (J - j) = false) ∧
            (e ⟨k + 1, Nat.succ_pos k⟩).testBit (J - k) = true then
          MvPolynomial.monomial e (MvPolynomial.coeff e (f m)) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      rw [Finset.mem_range] at hk
      rw [if_neg]
      rintro ⟨_, hbk⟩
      exact hex k hk hbk
    rw [hzero, zero_add]

/-! ### Main exactness theorem in `ξ`-coordinates -/

private lemma exactness_in_xi (hc : DualCalc) {J' d : ℕ} {q : MilnorDual}
    (hq_deg : q ∈ milnorDegreePiece d)
    (hqK : inKJ J' q)
    (hqD : Dp (J' + 1) q = 0) :
    ∃ p' : MilnorDual,
      p' ∈ milnorDegreePiece (d + 2 ^ (J' + 1)) ∧
      inKJ (J' + 1) p' ∧
      Dp (J' + 1) p' = q := by
  obtain ⟨f, hf_inKJ, hf_orig, hq_decomp⟩ := decomp_of_no_two_u_bits hqK (no_two_u_bits hc hqK hqD)
  have hDp_sum : ∑ k ∈ Finset.range (J' + 2), ∑ m ∈ Finset.range (J' + 2),
      MvPolynomial.monomial (uShift (J' + 1) k + uShift (J' + 1) m) (1 : ZMod 2) *
        deltaOp (J' + 1) m (f k) = 0 := by
    rw [← hqD]
    conv_rhs => rw [hq_decomp, map_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    exact (Dp_uShift_mul hc hk (hf_inKJ k hk)).symm
  obtain ⟨hcurl, hdiag⟩ := poincare_curl_and_diag hf_inKJ hDp_sum
  have hdiag_zero := poincare_diag_zero hf_inKJ hcurl hdiag
  have hf_deg : ∀ k < J' + 2, ∀ e ∈ (f k).support,
      Finsupp.weight milnorVarDeg (e + uShift (J' + 1) k) = d :=
    fun k hk e he => hq_deg (MvPolynomial.mem_support_iff.mp (hf_orig k hk e he))
  obtain ⟨p', hp'_deg, hp'_inKJ, hdelta_p'⟩ := poincare_primitive hf_inKJ hf_deg hcurl hdiag_zero
  refine ⟨p', hp'_deg, hp'_inKJ, ?_⟩
  rw [Dp_eq_sum_deltaOp hc hp'_inKJ, hq_decomp]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [hdelta_p' m (Finset.mem_range.mp hm)]

private lemma Dp_apply (r : ℕ) (p : MilnorDual) :
    Dp r p = chiInv (dualPartial r (chi p)) := rfl

end Helpers

/-- Main theorem for `M10L_SECOPS_ALG_SPAN_P2D_SQ`: proves `DualSpanningExactnessOfSquare`
from `DualCalc` (in fact without needing the square hypothesis, by transporting through
the Milnor conjugation `χ` and solving the Poincaré system on the Frobenius kernels `K_J`). -/
theorem ofSquare (hc : DualCalc) : DualSpanningExactnessOfSquare := by
  intro J d hJ q _hq_sq hq_deg hq_low hq_top
  obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  have hq'_deg : chiInv q ∈ milnorDegreePiece d := chiInv_mem_degreePiece hq_deg
  have hq'_low : ∀ r < J', Dp r (chiInv q) = 0 := by
    intro r hr
    rw [Dp_apply, chi_chiInv, hq_low r (by omega), map_zero]
  have hq'_inKJ : inKJ J' (chiInv q) := (inKJ_iff hc J' (chiInv q)).mpr hq'_low
  have hq'_top : Dp (J' + 1) (chiInv q) = 0 := by
    rw [Dp_apply, chi_chiInv, hq_top, map_zero]
  obtain ⟨p', hp'_deg, hp'_inKJ, hp'_Dp⟩ := exactness_in_xi hc hq'_deg hq'_inKJ hq'_top
  refine ⟨chi p', chi_mem_degreePiece hp'_deg, ?_, ?_⟩
  · intro r hr
    have h0 := (inKJ_iff hc (J' + 1) p').mp hp'_inKJ r (by omega)
    rw [Dp_apply] at h0
    have h1 := congrArg chi h0
    rw [chi_chiInv, map_zero] at h1
    exact h1
  · rw [Dp_apply] at hp'_Dp
    have h1 := congrArg chi hp'_Dp
    rw [chi_chiInv, chi_chiInv] at h1
    exact h1


/-! ### Extracted full jet statement (all contractions `1 ≤ k < 2^N`) -/

/-- An element of `inKJ J` (Frobenius kernel in conjugate coordinates) is annihilated by
**every** transported contraction `D m` with `1 ≤ m < 2^J`. -/
private lemma D_apply_eq_zero_of_inKJ (hc : DualCalc) {J : ℕ} {p : MilnorDual}
    (hp : inKJ J p) : ∀ m : ℕ, 1 ≤ m → m < 2 ^ J → D m p = 0 := by
  intro m hm1 hm2
  rw [p.as_sum, map_sum]
  refine Finset.sum_eq_zero (fun e he => ?_)
  have hcoeff : MvPolynomial.monomial e (MvPolynomial.coeff e p) =
      MvPolynomial.coeff e p • MvPolynomial.monomial e (1 : ZMod 2) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hcoeff, map_smul, (D_monomial_of_monoInK hc (hp e he)).1 m hm1 hm2, smul_zero]

/-- Full jet exactness at level `N ≥ 1` in the original `ξ`-coordinates:
any `q ∈ A*_d` annihilated by `∂^{2^r}` for `r + 2 ≤ N` and by `∂^{2^N}` lifts along
`∂^{2^N}` to `P ∈ A*_{d + 2^N}` annihilated by **every** contraction `∂^k` with
`1 ≤ k < 2^N` (Adams 1960, §4.2 pp. 87–89, Lemma 2.2.1, dual form). -/
theorem jet_exactness (hc : DualCalc) {N d : ℕ} {q : MilnorDual} (hN : 1 ≤ N)
    (hq_deg : q ∈ milnorDegreePiece d)
    (hq_low : ∀ r : ℕ, r + 2 ≤ N → dualPartial r q = 0)
    (hq_top : dualPartial N q = 0) :
    ∃ P : MilnorDual,
      P ∈ milnorDegreePiece (d + 2 ^ N) ∧
      (∀ k : ℕ, 1 ≤ k → k < 2 ^ N → dualContraction k P = 0) ∧
      dualPartial N P = q := by
  obtain ⟨J', rfl⟩ : ∃ J', N = J' + 1 := ⟨N - 1, by omega⟩
  have hq'_deg : chiInv q ∈ milnorDegreePiece d := chiInv_mem_degreePiece hq_deg
  have hq'_low : ∀ r < J', Dp r (chiInv q) = 0 := by
    intro r hr
    rw [Dp_apply, chi_chiInv, hq_low r (by omega), map_zero]
  have hq'_inKJ : inKJ J' (chiInv q) := (inKJ_iff hc J' (chiInv q)).mpr hq'_low
  have hq'_top : Dp (J' + 1) (chiInv q) = 0 := by
    rw [Dp_apply, chi_chiInv, hq_top, map_zero]
  obtain ⟨p', hp'_deg, hp'_inKJ, hp'_Dp⟩ := exactness_in_xi hc hq'_deg hq'_inKJ hq'_top
  refine ⟨chi p', chi_mem_degreePiece hp'_deg, ?_, ?_⟩
  · intro k hk1 hk2
    have hDk : D k p' = 0 := D_apply_eq_zero_of_inKJ hc hp'_inKJ k hk1 hk2
    have hDk' : chi (D k p') = dualContraction k (chi p') := by
      simp only [D, LinearMap.comp_apply, AlgHom.toLinearMap_apply, chi_chiInv]
    rw [← hDk', hDk, map_zero]
  · rw [Dp_apply] at hp'_Dp
    have h1 := congrArg chi hp'_Dp
    rw [chi_chiInv, chi_chiInv] at h1
    exact h1

end HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetStep.Poincare


