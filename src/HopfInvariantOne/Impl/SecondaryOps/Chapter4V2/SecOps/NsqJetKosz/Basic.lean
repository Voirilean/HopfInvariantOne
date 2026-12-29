import HopfInvariantOne.Specs.SecOpsAlgSpanNsqJetAux

set_option linter.dupNamespace false

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetKosz

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SecOpsAlgSpan

private lemma zmod_two_eq_zero_iff (n : ℕ) : (n : ZMod 2) = 0 ↔ n % 2 = 0 := by
  rw [← ZMod.val_eq_zero, ZMod.val_natCast]

private lemma zmod_two_eq_one_iff (n : ℕ) : (n : ZMod 2) = 1 ↔ n % 2 = 1 := by
  constructor
  · intro h
    have := congrArg ZMod.val h
    simpa [ZMod.val_natCast] using this
  · intro h
    apply ZMod.val_injective 2
    rw [ZMod.val_natCast, h, ZMod.val_one]

private lemma coeff_xiEvenPart (s : ℕ+ →₀ ℕ) (f : MilnorDual) :
    MvPolynomial.coeff s (xiEvenPart f) =
      if s 1 % 2 = 0 then MvPolynomial.coeff s f else 0 := by
  classical
  rw [xiEvenPart, MvPolynomial.coeff_sum]
  have hpt : ∀ x ∈ MvPolynomial.support f,
      MvPolynomial.coeff s
        (if x 1 % 2 = 0 then MvPolynomial.monomial x (MvPolynomial.coeff x f) else 0) =
      if x = s then (if x 1 % 2 = 0 then MvPolynomial.coeff x f else 0) else 0 := by
    intro x hx
    by_cases hpar : x 1 % 2 = 0
    · simp [hpar, MvPolynomial.coeff_monomial]
    · simp [hpar]
  rw [Finset.sum_congr rfl hpt]
  by_cases hs : s ∈ MvPolynomial.support f
  · rw [Finset.sum_ite_eq']
    simp [hs]
  · have hcoeff : MvPolynomial.coeff s f = 0 := by
      simpa [MvPolynomial.mem_support_iff] using hs
    rw [Finset.sum_eq_zero]
    · simp [hcoeff]
    · intro x hx
      have hxs : x ≠ s := by
        intro h
        subst h
        exact hs hx
      simp [hxs]

private lemma xiEvenPart_add (f g : MilnorDual) :
    xiEvenPart (f + g) = xiEvenPart f + xiEvenPart g := by
  apply MvPolynomial.ext
  intro s
  rw [coeff_xiEvenPart, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
    coeff_xiEvenPart, coeff_xiEvenPart]
  by_cases h : s 1 % 2 = 0 <;> simp [h]

private lemma xiEvenPart_smul (c : ZMod 2) (f : MilnorDual) :
    xiEvenPart (c • f) = c • xiEvenPart f := by
  apply MvPolynomial.ext
  intro s
  rw [coeff_xiEvenPart, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, coeff_xiEvenPart]
  by_cases h : s 1 % 2 = 0 <;> simp [h]

private lemma xiHat_add (f g : MilnorDual) : xiHat (f + g) = xiHat f + xiHat g := by
  simp [xiHat, xiEvenPart_add, mul_add]

private lemma xiHat_smul (c : ZMod 2) (f : MilnorDual) : xiHat (c • f) = c • xiHat f := by
  calc
    xiHat (c • f) = xi 1 * xiEvenPart (c • f) := rfl
    _ = xi 1 * (c • xiEvenPart f) := by rw [xiEvenPart_smul]
    _ = xi 1 * (MvPolynomial.C c * xiEvenPart f) := by rw [MvPolynomial.smul_eq_C_mul]
    _ = MvPolynomial.C c * (xi 1 * xiEvenPart f) := by ring
    _ = c • (xi 1 * xiEvenPart f) := by rw [MvPolynomial.smul_eq_C_mul]
    _ = c • xiHat f := rfl

private def ParityXi1 (i : ZMod 2) (p : MilnorDual) : Prop :=
  ∀ s : ℕ+ →₀ ℕ, MvPolynomial.coeff s p ≠ 0 → ((s 1 : ℕ) : ZMod 2) = i

private lemma parity_zero (i : ZMod 2) : ParityXi1 i (0 : MilnorDual) := by
  intro s hs
  rw [MvPolynomial.coeff_zero] at hs
  exact absurd rfl hs

private lemma parity_monomial (s : ℕ+ →₀ ℕ) (c : ZMod 2) :
    ParityXi1 ((s 1 : ℕ) : ZMod 2) (MvPolynomial.monomial s c) := by
  intro t ht
  rw [MvPolynomial.coeff_monomial] at ht
  split_ifs at ht with h
  · rw [h]
  · exact absurd rfl ht

private lemma parity_add {i : ZMod 2} {p q : MilnorDual}
    (hp : ParityXi1 i p) (hq : ParityXi1 i q) : ParityXi1 i (p + q) := by
  intro s hs
  rw [MvPolynomial.coeff_add] at hs
  by_cases hp0 : MvPolynomial.coeff s p = 0
  · rw [hp0, zero_add] at hs
    exact hq s hs
  · exact hp s hp0

private lemma parity_smul (c : ZMod 2) {i : ZMod 2} {p : MilnorDual}
    (hp : ParityXi1 i p) : ParityXi1 i (c • p) := by
  intro s hs
  apply hp s
  intro h0
  apply hs
  rw [MvPolynomial.coeff_smul, h0, smul_zero]

private lemma parity_mul {i j : ZMod 2} {p q : MilnorDual}
    (hp : ParityXi1 i p) (hq : ParityXi1 j q) : ParityXi1 (i + j) (p * q) := by
  intro n hn
  rw [MvPolynomial.coeff_mul] at hn
  by_contra hne
  apply hn
  apply Finset.sum_eq_zero
  intro x hx
  have hxsum : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h1 : MvPolynomial.coeff x.1 p = 0
  · simp [h1]
  · by_cases h2 : MvPolynomial.coeff x.2 q = 0
    · simp [h2]
    · exfalso
      apply hne
      have hpar1 := hp x.1 h1
      have hpar2 := hq x.2 h2
      rw [← hxsum]
      simp [Finsupp.add_apply, Nat.cast_add, hpar1, hpar2]

private lemma xiEvenPart_eq_self_of_parity_zero {p : MilnorDual}
    (hp : ParityXi1 0 p) : xiEvenPart p = p := by
  classical
  rw [xiEvenPart]
  conv_rhs => rw [MvPolynomial.as_sum p]
  apply Finset.sum_congr rfl
  intro s hs
  have hpar : ((s 1 : ℕ) : ZMod 2) = 0 := hp s (MvPolynomial.mem_support_iff.mp hs)
  rw [zmod_two_eq_zero_iff] at hpar
  simp [hpar]

private lemma xiEvenPart_eq_zero_of_parity_one {p : MilnorDual}
    (hp : ParityXi1 1 p) : xiEvenPart p = 0 := by
  classical
  rw [xiEvenPart]
  apply Finset.sum_eq_zero
  intro s hs
  have hpar : ((s 1 : ℕ) : ZMod 2) = 1 := hp s (MvPolynomial.mem_support_iff.mp hs)
  have hodd : s 1 % 2 ≠ 0 := by
    intro h0
    have h0' : ((s 1 : ℕ) : ZMod 2) = 0 := (zmod_two_eq_zero_iff _).mpr h0
    rw [h0'] at hpar
    exact zero_ne_one hpar
  simp [hodd]

private lemma parity_xi1_pow (m : ℕ) :
    ParityXi1 ((m : ℕ) : ZMod 2) ((xi 1) ^ m) := by
  have h1 : xi 1 = MvPolynomial.X (1 : ℕ+) := by
    simpa using xi_pos (i := 1) Nat.one_pos
  rw [h1, MvPolynomial.X_pow_eq_monomial]
  have h := parity_monomial (Finsupp.single (1 : ℕ+) m) (1 : ZMod 2)
  simpa using h

private lemma parity_xi_pow_of_ne_one {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≠ 1) (m : ℕ) :
    ParityXi1 0 ((xi j) ^ m) := by
  have hjpos : 0 < j := by omega
  rw [xi_pos (i := j) hjpos, MvPolynomial.X_pow_eq_monomial]
  intro s hs
  rw [MvPolynomial.coeff_monomial] at hs
  split_ifs at hs with h
  · rw [← h]
    have hne1 : (⟨j, hjpos⟩ : ℕ+) ≠ 1 := by
      intro hcon
      apply hj
      have := congrArg (fun x : ℕ+ => (x : ℕ)) hcon
      simpa using this
    have hzval : (Finsupp.single (⟨j, hjpos⟩ : ℕ+) m) 1 = 0 :=
      Finsupp.single_eq_of_ne hne1
    exact (congrArg (fun n : ℕ => (n : ZMod 2)) hzval).trans Nat.cast_zero
  · exact absurd rfl hs


private lemma dc_one_mul (hc : DualCalc) (p q : MilnorDual) :
    dualContraction 1 (p * q) =
      p * dualContraction 1 q + dualContraction 1 p * q := by
  rw [hc.mul_apply 1 p q]
  simp [Finset.sum_range_succ, hc.zero_apply]

private lemma dc_one_xi_one_pow (h : MonoCalc) (m : ℕ) :
    dualContraction 1 ((xi 1) ^ m) = (m : ZMod 2) • ((xi 1) ^ (m - 1)) := by
  have hh := h.xi_pow_apply 1 m 1 (le_refl 1)
  simpa [Nat.choose_one_right] using hh

private lemma dc_one_xi_one_pow_even (h : MonoCalc) (k : ℕ) :
    dualContraction 1 ((xi 1) ^ (2 * k)) = 0 := by
  rw [dc_one_xi_one_pow h]
  have hcast : ((2 * k : ℕ) : ZMod 2) = 0 :=
    (zmod_two_eq_zero_iff (2 * k)).mpr (by omega)
  rw [hcast, zero_smul]

private lemma dc_one_xi_one_pow_odd (h : MonoCalc) (k : ℕ) :
    dualContraction 1 ((xi 1) ^ (2 * k + 1)) = (xi 1) ^ (2 * k) := by
  rw [dc_one_xi_one_pow h]
  have hcast : ((2 * k + 1 : ℕ) : ZMod 2) = 1 :=
    (zmod_two_eq_one_iff (2 * k + 1)).mpr (by omega)
  rw [hcast, one_smul, show 2 * k + 1 - 1 = 2 * k by omega]

private lemma dc_one_one_eq_zero (h : MonoCalc) :
    dualContraction 1 (1 : MilnorDual) = 0 := by
  simpa using dc_one_xi_one_pow_even h 0

private lemma parity_xi_pow_mul_xi_pred_sq (a : ℕ) (ha : 2 ≤ a) (m : ℕ) :
    ParityXi1 0 ((xi a) ^ m * (xi (a - 1)) ^ 2) := by
  have ha1 : 0 < a := by omega
  have hb1 : 0 < a - 1 := by omega
  let α : ℕ+ := ⟨a, ha1⟩
  let β : ℕ+ := ⟨a - 1, hb1⟩
  have hx1 : xi a = MvPolynomial.X α := xi_pos ha1
  have hx2 : xi (a - 1) = MvPolynomial.X β := xi_pos hb1
  rw [hx1, hx2, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul]
  have hpar := parity_monomial (Finsupp.single α m + Finsupp.single β 2) (1 * 1 : ZMod 2)
  have hidx : ((((Finsupp.single α m + Finsupp.single β 2 : ℕ+ →₀ ℕ) 1) : ℕ) : ZMod 2) = 0 := by
    have hne : α ≠ 1 := by
      intro hcon
      have h2 := congrArg (fun x : ℕ+ => (x : ℕ)) hcon
      simp [α] at h2
      omega
    have h1 : ((Finsupp.single α m + Finsupp.single β 2 : ℕ+ →₀ ℕ) 1) =
        (Finsupp.single β 2) 1 := by
      have hs0 : (Finsupp.single α m) 1 = 0 := Finsupp.single_eq_of_ne hne
      rw [Finsupp.add_apply, hs0, zero_add]
    rw [h1]
    by_cases hcase : β = 1
    · rw [hcase, Finsupp.single_eq_same]
      exact (zmod_two_eq_zero_iff 2).mpr (by norm_num)
    · rw [Finsupp.single_eq_of_ne hcase]
      exact Nat.cast_zero
  simpa only [hidx] using hpar

private lemma parity_zero_dc_one_free (hc : DualCalc) (h : MonoCalc) :
    ∀ t : ℕ+ →₀ ℕ, t 1 = 0 →
      ParityXi1 0 (dualContraction 1 (MvPolynomial.monomial t 1)) := by
  intro t
  refine Finsupp.induction t ?zero ?step
  · intro _
    have hm : (MvPolynomial.monomial (0 : ℕ+ →₀ ℕ) (1 : ZMod 2)) = (1 : MilnorDual) := by
      simp
    rw [hm, dc_one_one_eq_zero h]
    exact parity_zero 0
  · intro a b f ha_not_mem hb ih hsum
    have ha1 : a ≠ 1 := by
      intro hcon
      subst hcon
      have h1 : (Finsupp.single (1 : ℕ+) b + f) 1 = 0 := hsum
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at h1
      omega
    have hf1 : f 1 = 0 := by
      have h1 : (Finsupp.single a b + f) 1 = 0 := hsum
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne ha1, zero_add] at h1
      exact h1
    have ha_pos : 0 < (a : ℕ) := a.pos
    have hxi : xi (a : ℕ) = MvPolynomial.X a := by
      rw [xi_pos (i := (a : ℕ)) ha_pos]
      rfl
    have hfac : MvPolynomial.monomial (Finsupp.single a b + f) (1 : ZMod 2)
        = (xi (a : ℕ)) ^ b * MvPolynomial.monomial f (1 : ZMod 2) := by
      rw [hxi, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul]
      simp
    rw [hfac, dc_one_mul hc]
    have hane : (a : ℕ) ≠ 1 := by
      intro h
      apply ha1
      exact PNat.coe_inj.mp (by simpa using h)
    have hXb_parity : ParityXi1 0 ((xi (a : ℕ)) ^ b) :=
      parity_xi_pow_of_ne_one (by omega) hane b
    have hg_parity : ParityXi1 0 (MvPolynomial.monomial f (1 : ZMod 2)) := by
      simpa [hf1] using parity_monomial f (1 : ZMod 2)
    have hIh_parity : ParityXi1 0 (dualContraction 1 (MvPolynomial.monomial f 1)) :=
      ih hf1
    have hdcpar : ParityXi1 0 (dualContraction 1 ((xi (a : ℕ)) ^ b)) := by
      rw [h.xi_pow_apply (a : ℕ) b 1 ha_pos]
      apply parity_smul
      have hpar := parity_xi_pow_mul_xi_pred_sq (a : ℕ) (by omega) (b - 1)
      simpa using hpar
    refine parity_add ?_ ?_
    · exact parity_mul hXb_parity hIh_parity
    · simpa using parity_mul hdcpar hg_parity


private lemma monomial_smul_one (s : ℕ+ →₀ ℕ) (c : ZMod 2) :
    MvPolynomial.monomial s c = c • MvPolynomial.monomial s (1 : ZMod 2) := by
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_monomial, mul_one]

private lemma parity_sum {ι : Type*} (S : Finset ι) (f : ι → MilnorDual)
    (hf : ∀ i ∈ S, ParityXi1 0 (f i)) : ParityXi1 0 (∑ i ∈ S, f i) := by
  classical
  intro s hs
  rw [MvPolynomial.coeff_sum] at hs
  by_contra hne
  apply hs
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h0 : MvPolynomial.coeff s (f i) = 0
  · simp [h0]
  · exact absurd (hf i hi s h0) hne

private lemma parity_zero_dc_one_monomial (hc : DualCalc) (h : MonoCalc)
    {s : ℕ+ →₀ ℕ} {c : ZMod 2} (hs : ((s 1 : ℕ) : ZMod 2) = 0) :
    ParityXi1 0 (dualContraction 1 (MvPolynomial.monomial s c)) := by
  by_cases hc0 : c = 0
  · subst hc0
    have hm : MvPolynomial.monomial s (0 : ZMod 2) = 0 := by simp
    rw [hm, map_zero]
    exact parity_zero 0
  · have hmod : s 1 % 2 = 0 := (zmod_two_eq_zero_iff (s 1)).mp hs
    let k := s 1 / 2
    have hseq : s 1 = 2 * k := by omega
    let t : ℕ+ →₀ ℕ := Finsupp.erase 1 s
    have ht1 : t 1 = 0 := by
      dsimp only [t]
      exact Finsupp.erase_same
    have hsdecomp : s = Finsupp.single (1 : ℕ+) (s 1) + t := (Finsupp.single_add_erase 1 s).symm
    have hfac : (xi 1) ^ (s 1) * MvPolynomial.monomial t (1 : ZMod 2) =
        MvPolynomial.monomial s (1 : ZMod 2) := by
      rw [show xi 1 = MvPolynomial.X (1 : ℕ+) from by
            simpa using xi_pos (i := 1) Nat.one_pos,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul]
      conv_rhs => rw [hsdecomp]
      simp
    rw [monomial_smul_one, map_smul]
    apply parity_smul
    rw [← hfac, hseq, dc_one_mul hc, dc_one_xi_one_pow_even h k, zero_mul, add_zero]
    have hpow : ParityXi1 0 ((xi 1) ^ (2 * k)) := by
      have hcast : ((2 * k : ℕ) : ZMod 2) = 0 :=
        (zmod_two_eq_zero_iff (2 * k)).mpr (by omega)
      have hpp := parity_xi1_pow (2 * k)
      rwa [hcast] at hpp
    exact parity_mul hpow (parity_zero_dc_one_free hc h t ht1)

private lemma parity_zero_dc_one_even (hc : DualCalc) (h : MonoCalc)
    {p : MilnorDual} (hp : ParityXi1 0 p) :
    ParityXi1 0 (dualContraction 1 p) := by
  classical
  rw [show p = ∑ s ∈ MvPolynomial.support p,
      MvPolynomial.monomial s (MvPolynomial.coeff s p) from MvPolynomial.as_sum p]
  rw [map_sum]
  apply parity_sum
  intro s hs
  have hpar : ((s 1 : ℕ) : ZMod 2) = 0 := hp s (MvPolynomial.mem_support_iff.mp hs)
  exact parity_zero_dc_one_monomial hc h hpar


private lemma add_self_eq_zero' (x : MilnorDual) : x + x = 0 := by
  have hcast : ((2 : ℕ) : ZMod 2) = 0 := (zmod_two_eq_zero_iff 2).mpr (by norm_num)
  calc x + x = (2 : ℕ) • x := (two_nsmul x).symm
    _ = ((2 : ℕ) : ZMod 2) • x := (Nat.cast_smul_eq_nsmul (ZMod 2) 2 x).symm
    _ = (0 : ZMod 2) • x := by rw [hcast]
    _ = 0 := zero_smul _ _

private noncomputable def L (f : MilnorDual) : MilnorDual :=
  dualContraction 1 (xiHat f) + xiHat (dualContraction 1 f)

private lemma L_add (f g : MilnorDual) : L (f + g) = L f + L g := by
  simp only [L, xiHat_add, map_add]
  abel

private lemma L_smul (c : ZMod 2) (f : MilnorDual) : L (c • f) = c • L f := by
  unfold L
  rw [xiHat_smul, map_smul, map_smul, xiHat_smul, smul_add]

private lemma L_even (hc : DualCalc) (h : MonoCalc) (k : ℕ) (g : MilnorDual)
    (hg : ParityXi1 0 g) :
    L ((xi 1) ^ (2 * k) * g) = (xi 1) ^ (2 * k) * g := by
  have hpow_par : ParityXi1 0 ((xi 1) ^ (2 * k)) := by
    have hcast : ((2 * k : ℕ) : ZMod 2) = 0 :=
      (zmod_two_eq_zero_iff (2 * k)).mpr (by omega)
    have hpp := parity_xi1_pow (2 * k)
    rwa [hcast] at hpp
  have hPpar : ParityXi1 0 ((xi 1) ^ (2 * k) * g) := by
    simpa using parity_mul hpow_par hg
  have hEvenP : xiEvenPart ((xi 1) ^ (2 * k) * g) = (xi 1) ^ (2 * k) * g :=
    xiEvenPart_eq_self_of_parity_zero hPpar
  have hdcg_par : ParityXi1 0 (dualContraction 1 g) := parity_zero_dc_one_even hc h hg
  have hQpar : ParityXi1 0 ((xi 1) ^ (2 * k) * dualContraction 1 g) := by
    simpa using parity_mul hpow_par hdcg_par
  have hEvenQ : xiEvenPart ((xi 1) ^ (2 * k) * dualContraction 1 g) =
      (xi 1) ^ (2 * k) * dualContraction 1 g :=
    xiEvenPart_eq_self_of_parity_zero hQpar
  have hxiHatP : xiHat ((xi 1) ^ (2 * k) * g) = (xi 1) ^ (2 * k + 1) * g := by
    rw [xiHat, hEvenP, ← mul_assoc, ← pow_succ']
  have hdcxiHatP : dualContraction 1 (xiHat ((xi 1) ^ (2 * k) * g)) =
      (xi 1) ^ (2 * k + 1) * dualContraction 1 g + (xi 1) ^ (2 * k) * g := by
    rw [hxiHatP, dc_one_mul hc, dc_one_xi_one_pow_odd h k]
  have hdcP : dualContraction 1 ((xi 1) ^ (2 * k) * g) =
      (xi 1) ^ (2 * k) * dualContraction 1 g := by
    rw [dc_one_mul hc, dc_one_xi_one_pow_even h k, zero_mul, add_zero]
  have hxiHatdcP : xiHat (dualContraction 1 ((xi 1) ^ (2 * k) * g)) =
      (xi 1) ^ (2 * k + 1) * dualContraction 1 g := by
    rw [hdcP, xiHat, hEvenQ, ← mul_assoc, ← pow_succ']
  unfold L
  rw [hdcxiHatP, hxiHatdcP]
  have hXX := add_self_eq_zero' ((xi 1) ^ (2 * k + 1) * dualContraction 1 g)
  calc ((xi 1) ^ (2 * k + 1) * dualContraction 1 g + (xi 1) ^ (2 * k) * g) +
        (xi 1) ^ (2 * k + 1) * dualContraction 1 g
      = (xi 1) ^ (2 * k) * g +
          (((xi 1) ^ (2 * k + 1) * dualContraction 1 g) +
            ((xi 1) ^ (2 * k + 1) * dualContraction 1 g)) := by abel
    _ = (xi 1) ^ (2 * k) * g := by rw [hXX, add_zero]

private lemma L_odd (hc : DualCalc) (h : MonoCalc) (k : ℕ) (g : MilnorDual)
    (hg : ParityXi1 0 g) :
    L ((xi 1) ^ (2 * k + 1) * g) = (xi 1) ^ (2 * k + 1) * g := by
  have hpow_odd_par : ParityXi1 1 ((xi 1) ^ (2 * k + 1)) := by
    have hcast : ((2 * k + 1 : ℕ) : ZMod 2) = 1 :=
      (zmod_two_eq_one_iff (2 * k + 1)).mpr (by omega)
    have hpp := parity_xi1_pow (2 * k + 1)
    rwa [hcast] at hpp
  have hpow_even_par : ParityXi1 0 ((xi 1) ^ (2 * k)) := by
    have hcast : ((2 * k : ℕ) : ZMod 2) = 0 :=
      (zmod_two_eq_zero_iff (2 * k)).mpr (by omega)
    have hpp := parity_xi1_pow (2 * k)
    rwa [hcast] at hpp
  have hPpar : ParityXi1 1 ((xi 1) ^ (2 * k + 1) * g) := by
    simpa using parity_mul hpow_odd_par hg
  have hOddP : xiEvenPart ((xi 1) ^ (2 * k + 1) * g) = 0 :=
    xiEvenPart_eq_zero_of_parity_one hPpar
  have hdcg_par : ParityXi1 0 (dualContraction 1 g) := parity_zero_dc_one_even hc h hg
  have hA_par : ParityXi1 1 ((xi 1) ^ (2 * k + 1) * dualContraction 1 g) := by
    simpa using parity_mul hpow_odd_par hdcg_par
  have hEvenA : xiEvenPart ((xi 1) ^ (2 * k + 1) * dualContraction 1 g) = 0 :=
    xiEvenPart_eq_zero_of_parity_one hA_par
  have hB_par : ParityXi1 0 ((xi 1) ^ (2 * k) * g) := by
    simpa using parity_mul hpow_even_par hg
  have hEvenB : xiEvenPart ((xi 1) ^ (2 * k) * g) = (xi 1) ^ (2 * k) * g :=
    xiEvenPart_eq_self_of_parity_zero hB_par
  have hxiHatP : xiHat ((xi 1) ^ (2 * k + 1) * g) = 0 := by
    rw [xiHat, hOddP, mul_zero]
  have hdcP : dualContraction 1 ((xi 1) ^ (2 * k + 1) * g) =
      (xi 1) ^ (2 * k + 1) * dualContraction 1 g + (xi 1) ^ (2 * k) * g := by
    rw [dc_one_mul hc, dc_one_xi_one_pow_odd h k]
  have hEvenDCP : xiEvenPart (dualContraction 1 ((xi 1) ^ (2 * k + 1) * g)) =
      (xi 1) ^ (2 * k) * g := by
    rw [hdcP, xiEvenPart_add, hEvenA, zero_add, hEvenB]
  have hxiHatdcP : xiHat (dualContraction 1 ((xi 1) ^ (2 * k + 1) * g)) =
      (xi 1) ^ (2 * k + 1) * g := by
    rw [xiHat, hEvenDCP, ← mul_assoc, ← pow_succ']
  unfold L
  rw [hxiHatP, map_zero, hxiHatdcP, zero_add]

private lemma L_monomial (hc : DualCalc) (h : MonoCalc) (s : ℕ+ →₀ ℕ) :
    L (MvPolynomial.monomial s (1 : ZMod 2)) = MvPolynomial.monomial s (1 : ZMod 2) := by
  let a : ℕ := s 1
  let t : ℕ+ →₀ ℕ := Finsupp.erase 1 s
  let g : MilnorDual := MvPolynomial.monomial t (1 : ZMod 2)
  have ht1 : t 1 = 0 := by
    dsimp only [t]
    exact Finsupp.erase_same
  have hsdecomp : s = Finsupp.single (1 : ℕ+) a + t :=
    (Finsupp.single_add_erase 1 s).symm
  have hfac : (xi 1) ^ a * g = MvPolynomial.monomial s (1 : ZMod 2) := by
    dsimp only [g]
    rw [show xi 1 = MvPolynomial.X (1 : ℕ+) from by
          simpa using xi_pos (i := 1) Nat.one_pos,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul]
    conv_rhs => rw [hsdecomp]
    simp
  have hg_par : ParityXi1 0 g := by
    dsimp only [g]
    simpa [ht1] using parity_monomial t (1 : ZMod 2)
  by_cases ha : a % 2 = 0
  · have hEq : a = 2 * (a / 2) := by omega
    rw [← hfac, hEq]
    exact L_even hc h (a / 2) g hg_par
  · have ha1 : a % 2 = 1 := by omega
    have hEq : a = 2 * (a / 2) + 1 := by omega
    rw [← hfac, hEq]
    exact L_odd hc h (a / 2) g hg_par

private lemma homotopy_apply (hc : DualCalc) (h : MonoCalc) (f : MilnorDual) :
    dualContraction 1 (xiHat f) + xiHat (dualContraction 1 f) = f := by
  have hL : L f = f := by
    refine MvPolynomial.induction_on' f ?_ ?_
    · intro s c
      rw [monomial_smul_one, L_smul, L_monomial hc h s]
    · intro p q ihp ihq
      rw [L_add, ihp, ihq]
  exact hL

/-- **Card `M10L_SECOPS_ALG_SPAN_P2D_NSQ_JET_KOSZ`**: the Koszul contraction homotopy for the
dual contraction `∂¹ = dualContraction 1` on the Milnor dual `A* = ℤ₂[ξ₁, ξ₂, …]`,
derived from the divided-power calculus `DualCalc` and the monomial calculus `MonoCalc`
(Adams 1960, §2.4, §4.2 pp. 87–89). -/
theorem koszul (hc : DualCalc) (h : MonoCalc) : NsqKosz where
  add := xiHat_add
  smul := xiHat_smul
  homotopy := homotopy_apply hc h

end HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetKosz
