import HopfInvariantOne.Specs.CobarComplex
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Proof of Adams (1960), Theorem 2.5.1(1): Basis `{h_i}` of `H¹(A)`

Proves that `hClass : ℕ → CobarCohomology 1` (`h_i = {[ξ₁^{2^i}]}`) is linearly independent
over `ZMod 2` and spans `CobarCohomology 1`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.Part1

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex

/-! ### Characteristic-2 Helpers -/

private theorem zmod2_mul_self (c : ZMod 2) : c * c = c := by
  revert c; decide

private theorem zmod2_sq (c : ZMod 2) : c ^ 2 = c := by
  revert c; decide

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

private theorem sum_sq_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R] {ι : Type*}
    (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq_zmod2, ih]

private theorem nat_cast_zmod2_eq_zero_iff (n : ℕ) : ((n : ZMod 2) = 0) ↔ n % 2 = 0 := by
  rw [ZMod.natCast_zmod_eq_zero_iff_dvd, Nat.dvd_iff_mod_eq_zero]

/-! ### Monomial and Polynomial Helpers on `MilnorDual` -/

private theorem xi_pnat (k : ℕ+) : xi (k : ℕ) = MvPolynomial.X k := by
  rw [xi_pos k.pos]
  congr 1

private theorem X_pow_eq_monomial (k : ℕ+) (n : ℕ) :
    (MvPolynomial.X k : MilnorDual) ^ n =
      MvPolynomial.monomial (Finsupp.single k n) (1 : ZMod 2) := by
  induction n with
  | zero =>
      rw [pow_zero, Finsupp.single_zero]
      rfl
  | succ n ih =>
      rw [pow_succ, ih, MvPolynomial.X, MvPolynomial.monomial_mul, Finsupp.single_add, one_mul]

private theorem xiOnePowTwo_val_eq_monomial (i : ℕ) :
    (xiOnePowTwo i).1 =
      MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ i)) (1 : ZMod 2) := by
  change xi ((1 : ℕ+) : ℕ) ^ (2 ^ i) = _
  rw [xi_pnat (1 : ℕ+), X_pow_eq_monomial]

private theorem single_inj_left {a b : ℕ+} {n : ℕ} (hn : n ≠ 0)
    (h : Finsupp.single a n = Finsupp.single b n) : a = b := by
  by_contra hab
  have ha := Finsupp.ext_iff.mp h a
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hab)] at ha
  exact hn ha

private theorem milnorCounit_eq_coeff_zero (p : MilnorDual) :
    milnorCounit p = MvPolynomial.coeff 0 p := by
  induction p using MvPolynomial.induction_on' with
  | h1 m c =>
      by_cases hm : m = 0
      · subst hm
        change milnorCounit (MvPolynomial.C c) = MvPolynomial.coeff 0 (MvPolynomial.monomial 0 c)
        simp [milnorCounit]
      · have hne : ∃ k : ℕ+, m k ≠ 0 := by
          by_contra hall
          push_neg at hall
          apply hm
          ext k
          rw [Finsupp.coe_zero, Pi.zero_apply]
          exact hall k
        rcases hne with ⟨k, hk⟩
        have hk_mem : k ∈ m.support := Finsupp.mem_support_iff.mpr hk
        simp only [milnorCounit, MvPolynomial.aeval_monomial,
          MvPolynomial.coeff_monomial, if_neg hm]
        rw [Finsupp.prod]
        have hzero : ∏ x ∈ m.support, (0 : ZMod 2) ^ m x = 0 :=
          Finset.prod_eq_zero hk_mem (zero_pow hk)
        rw [hzero, mul_zero]
  | h2 p q ihp ihq =>
      rw [map_add, MvPolynomial.coeff_add, ihp, ihq]

private theorem single_one_ne_zero (r : ℕ+) : (Finsupp.single r 1 : ℕ+ →₀ ℕ) ≠ 0 := by
  intro h
  have hr : (Finsupp.single r 1 : ℕ+ →₀ ℕ) r = 0 := by rw [h]; rfl
  simp at hr

private theorem add_eq_single_one_iff (r : ℕ+) (a b : ℕ+ →₀ ℕ) :
    a + b = Finsupp.single r 1 ↔
      (a = Finsupp.single r 1 ∧ b = 0) ∨ (a = 0 ∧ b = Finsupp.single r 1) := by
  constructor
  · intro h
    have hr : a r + b r = 1 := by
      have := Finsupp.ext_iff.mp h r
      simpa using this
    have hother : ∀ k : ℕ+, k ≠ r → a k = 0 ∧ b k = 0 := by
      intro k hkr
      have hk := Finsupp.ext_iff.mp h k
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hkr)] at hk
      exact ⟨by omega, by omega⟩
    rcases (by omega : (a r = 1 ∧ b r = 0) ∨ (a r = 0 ∧ b r = 1)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      constructor
      · ext k
        by_cases hkr : k = r
        · subst hkr; simp [ha]
        · rw [Finsupp.single_eq_of_ne (Ne.symm hkr), (hother k hkr).1]
      · ext k
        rw [Finsupp.coe_zero, Pi.zero_apply]
        by_cases hkr : k = r
        · subst hkr; exact hb
        · exact (hother k hkr).2
    · right
      constructor
      · ext k
        rw [Finsupp.coe_zero, Pi.zero_apply]
        by_cases hkr : k = r
        · subst hkr; exact ha
        · exact (hother k hkr).1
      · ext k
        by_cases hkr : k = r
        · subst hkr; simp [hb]
        · rw [Finsupp.single_eq_of_ne (Ne.symm hkr), (hother k hkr).2]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

private theorem coeff_single_one_mul (r : ℕ+) (p₁ p₂ : MilnorDual) :
    MvPolynomial.coeff (Finsupp.single r 1) (p₁ * p₂) =
      MvPolynomial.coeff (Finsupp.single r 1) p₁ * MvPolynomial.coeff 0 p₂ +
      MvPolynomial.coeff 0 p₁ * MvPolynomial.coeff (Finsupp.single r 1) p₂ := by
  induction p₁ using MvPolynomial.induction_on' with
  | h1 a c₁ =>
    induction p₂ using MvPolynomial.induction_on' with
    | h1 b c₂ =>
      rw [MvPolynomial.monomial_mul]
      have hne : (Finsupp.single r 1 : ℕ+ →₀ ℕ) ≠ 0 := single_one_ne_zero r
      by_cases hab : a + b = Finsupp.single r 1
      · rcases (add_eq_single_one_iff r a b).mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [MvPolynomial.coeff_monomial, hne, Ne.symm hne]
        · simp [MvPolynomial.coeff_monomial, hne, Ne.symm hne]
      · have hnot1 : ¬ (a = Finsupp.single r 1 ∧ b = 0) := fun h =>
          hab ((add_eq_single_one_iff r a b).mpr (Or.inl h))
        have hnot2 : ¬ (a = 0 ∧ b = Finsupp.single r 1) := fun h =>
          hab ((add_eq_single_one_iff r a b).mpr (Or.inr h))
        rw [MvPolynomial.coeff_monomial, if_neg hab]
        have ht1 : MvPolynomial.coeff (Finsupp.single r 1) (MvPolynomial.monomial a c₁) *
            MvPolynomial.coeff 0 (MvPolynomial.monomial b c₂) = 0 := by
          by_cases ha : a = Finsupp.single r 1
          · have hb : b ≠ 0 := fun hb0 => hnot1 ⟨ha, hb0⟩
            simp [MvPolynomial.coeff_monomial, hb]
          · simp [MvPolynomial.coeff_monomial, ha]
        have ht2 : MvPolynomial.coeff 0 (MvPolynomial.monomial a c₁) *
            MvPolynomial.coeff (Finsupp.single r 1) (MvPolynomial.monomial b c₂) = 0 := by
          by_cases ha : a = 0
          · have hb : b ≠ Finsupp.single r 1 := fun hb1 => hnot2 ⟨ha, hb1⟩
            simp [MvPolynomial.coeff_monomial, hb]
          · simp [MvPolynomial.coeff_monomial, ha]
        rw [ht1, ht2, add_zero]
    | h2 q₁ q₂ ih₁ ih₂ =>
      simp only [mul_add, MvPolynomial.coeff_add, ih₁, ih₂]
      ring
  | h2 p₁' p₂' ih₁ ih₂ =>
    simp only [add_mul, MvPolynomial.coeff_add, ih₁, ih₂]
    ring

private theorem two_smul_eq_iff (a b : ℕ+ →₀ ℕ) : (2 • a = 2 • b) ↔ a = b := by
  constructor
  · intro h
    ext k
    have hk := Finsupp.ext_iff.mp h k
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hk
    omega
  · rintro rfl; rfl

private theorem coeff_two_smul_sq (m : ℕ+ →₀ ℕ) (p : MilnorDual) :
    MvPolynomial.coeff (2 • m) (p ^ 2) = MvPolynomial.coeff m p := by
  induction p using MvPolynomial.induction_on' with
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
  | h2 p₁ p₂ ih₁ ih₂ =>
    rw [add_sq_zmod2, MvPolynomial.coeff_add, MvPolynomial.coeff_add, ih₁, ih₂]

/-! ### Part I: Linear Independence of `hClass` -/

private noncomputable def h1ToDual : CobarCohomology 1 →ₗ[ZMod 2] MilnorDual :=
  Submodule.liftQ (LinearMap.range (cobarDiffToKer 0))
    ((milnorAugIdeal.subtype.comp (TensorProduct.lid (ZMod 2) milnorAugIdeal).toLinearMap).comp
      (LinearMap.ker (cobarDiff 1)).subtype)
    (by
      rintro _ ⟨a, rfl⟩
      have hz : cobarDiffToKer 0 a = 0 := by
        apply Subtype.ext
        change cobarDiff 0 a = 0
        rfl
      rw [hz]
      exact Submodule.zero_mem _)

private theorem h1ToDual_hClass (i : ℕ) :
    h1ToDual (hClass i) =
      MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ i)) (1 : ZMod 2) := by
  change milnorAugIdeal.subtype
      ((TensorProduct.lid (ZMod 2) milnorAugIdeal) ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i)) = _
  rw [TensorProduct.lid_tmul, one_smul]
  exact xiOnePowTwo_val_eq_monomial i

private theorem linearIndependent_hClass : LinearIndependent (ZMod 2) hClass := by
  rw [linearIndependent_iff']
  intro s g hsum i₀ hi₀
  have hdual : h1ToDual (∑ i ∈ s, g i • hClass i) = 0 := by rw [hsum, map_zero]
  rw [map_sum] at hdual
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single (1 : ℕ+) (2 ^ i₀))) hdual
  simp only [MvPolynomial.coeff_zero] at hcoeff
  have hlhs :
      MvPolynomial.coeff (Finsupp.single (1 : ℕ+) (2 ^ i₀))
        (∑ i ∈ s, h1ToDual (g i • hClass i)) = g i₀ := by
    have hlin :
        MvPolynomial.coeff (Finsupp.single (1 : ℕ+) (2 ^ i₀))
          (∑ i ∈ s, h1ToDual (g i • hClass i)) =
        ∑ i ∈ s, g i *
          MvPolynomial.coeff (Finsupp.single (1 : ℕ+) (2 ^ i₀))
            (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (2 ^ i)) (1 : ZMod 2)) := by
      let lc := MvPolynomial.lcoeff (ZMod 2) (Finsupp.single (1 : ℕ+) (2 ^ i₀))
      change lc (∑ i ∈ s, h1ToDual (g i • hClass i)) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [LinearMap.map_smul, h1ToDual_hClass, LinearMap.map_smul, smul_eq_mul]
      rfl
    rw [hlin, Finset.sum_eq_single i₀]
    · simp [MvPolynomial.coeff_monomial]
    · intro i _ hne
      have hsing :
          (Finsupp.single (1 : ℕ+) (2 ^ i) : ℕ+ →₀ ℕ) ≠
            Finsupp.single (1 : ℕ+) (2 ^ i₀) := by
        intro heq
        have hpow : 2 ^ i = 2 ^ i₀ := by
          have := Finsupp.ext_iff.mp heq (1 : ℕ+)
          simpa using this
        exact hne (Nat.pow_right_injective (by decide : 2 ≤ 2) hpow)
      simp [MvPolynomial.coeff_monomial, hsing]
    · intro hnot
      exact absurd hi₀ hnot
  exact hlhs.symm.trans hcoeff

/-! ### Part II: Tensor Coefficient Functionals and Primitivity -/

private noncomputable def tensorCoeff (m₁ m₂ : ℕ+ →₀ ℕ) :
    TensorProduct (ZMod 2) MilnorDual MilnorDual →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2)
      (fun p q => MvPolynomial.coeff m₁ p * MvPolynomial.coeff m₂ q)
      (fun _ _ _ => by simp [MvPolynomial.coeff_add, add_mul])
      (fun _ _ _ => by simp [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc])
      (fun _ _ _ => by simp [MvPolynomial.coeff_add, mul_add])
      (fun _ _ _ => by simp [MvPolynomial.coeff_smul, smul_eq_mul]; ring))

private def IsPrimWeak (f : MilnorDual) : Prop :=
  milnorCounit f = 0 ∧
    ∀ m₁ m₂ : ℕ+ →₀ ℕ, m₁ ≠ 0 → m₂ ≠ 0 → tensorCoeff m₁ m₂ (milnorComul f) = 0

private theorem isPrimWeak_zero : IsPrimWeak 0 := by
  refine ⟨map_zero _, fun _ _ _ _ => ?_⟩
  simp

private theorem isPrimWeak_add {f g : MilnorDual} (hf : IsPrimWeak f) (hg : IsPrimWeak g) :
    IsPrimWeak (f + g) := by
  refine ⟨by rw [map_add, hf.1, hg.1, add_zero], fun m₁ m₂ hm₁ hm₂ => ?_⟩
  rw [map_add, map_add, hf.2 m₁ m₂ hm₁ hm₂, hg.2 m₁ m₂ hm₁ hm₂, add_zero]

private theorem isPrimWeak_smul (c : ZMod 2) {f : MilnorDual} (hf : IsPrimWeak f) :
    IsPrimWeak (c • f) := by
  refine ⟨by rw [map_smul, hf.1, smul_zero], fun m₁ m₂ hm₁ hm₂ => ?_⟩
  rw [map_smul, LinearMap.map_smul, hf.2 m₁ m₂ hm₁ hm₂, smul_zero]

private theorem isPrimWeak_sub {f g : MilnorDual} (hf : IsPrimWeak f) (hg : IsPrimWeak g) :
    IsPrimWeak (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul (ZMod 2) g]
  exact isPrimWeak_add hf (isPrimWeak_smul (-1) hg)

private theorem coeff_augProj_of_ne_zero {m : ℕ+ →₀ ℕ} (hm : m ≠ 0) (p : MilnorDual) :
    MvPolynomial.coeff m (augProj p).1 = MvPolynomial.coeff m p := by
  change MvPolynomial.coeff m (p - algebraMap (ZMod 2) MilnorDual (milnorCounit p)) = _
  rw [MvPolynomial.coeff_sub]
  have hc : MvPolynomial.coeff m (algebraMap (ZMod 2) MilnorDual (milnorCounit p)) = 0 := by
    change MvPolynomial.coeff m (MvPolynomial.C (milnorCounit p)) = 0
    rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
  rw [hc, sub_zero]

private theorem isPrimWeak_of_milnorBarComul_eq_zero (x : milnorAugIdeal)
    (hx : milnorBarComul x = 0) : IsPrimWeak x.1 := by
  refine ⟨x.2, fun m₁ m₂ hm₁ hm₂ => ?_⟩
  let incl2 := TensorProduct.map milnorAugIdeal.subtype milnorAugIdeal.subtype
  have hzero : tensorCoeff m₁ m₂ (incl2 (milnorBarComul x)) = 0 := by
    rw [hx, map_zero, map_zero]
  have heq : ∀ u : TensorProduct (ZMod 2) MilnorDual MilnorDual,
      tensorCoeff m₁ m₂ (incl2 ((TensorProduct.map augProj augProj) u)) =
        tensorCoeff m₁ m₂ u := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
        change MvPolynomial.coeff m₁ (augProj p).1 * MvPolynomial.coeff m₂ (augProj q).1 =
          MvPolynomial.coeff m₁ p * MvPolynomial.coeff m₂ q
        rw [coeff_augProj_of_ne_zero hm₁, coeff_augProj_of_ne_zero hm₂]
    | add u₁ u₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂]
  have hbar : milnorBarComul x = (TensorProduct.map augProj augProj) (milnorComul x.1) := rfl
  rw [hbar, heq] at hzero
  exact hzero

private theorem isPrimWeak_xiOnePowTwo (i : ℕ) : IsPrimWeak (xiOnePowTwo i).1 :=
  isPrimWeak_of_milnorBarComul_eq_zero (xiOnePowTwo i) (milnorBarComul_xiOnePowTwo i)

private theorem tensorCoeff_two_smul_sq (m₁ m₂ : ℕ+ →₀ ℕ)
    (u : TensorProduct (ZMod 2) MilnorDual MilnorDual) :
    tensorCoeff (2 • m₁) (2 • m₂) (u ^ 2) = tensorCoeff m₁ m₂ u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
      rw [Algebra.TensorProduct.tmul_pow]
      change MvPolynomial.coeff (2 • m₁) (p ^ 2) * MvPolynomial.coeff (2 • m₂) (q ^ 2) =
        MvPolynomial.coeff m₁ p * MvPolynomial.coeff m₂ q
      rw [coeff_two_smul_sq, coeff_two_smul_sq]
  | add u₁ u₂ ih₁ ih₂ =>
      rw [add_sq_zmod2, map_add, map_add, ih₁, ih₂]

private theorem isPrimWeak_of_sq {g : MilnorDual} (hg : IsPrimWeak (g ^ 2)) : IsPrimWeak g := by
  refine ⟨?_, fun m₁ m₂ hm₁ hm₂ => ?_⟩
  · have h0 : (milnorCounit g) ^ 2 = 0 := by
      rw [← map_pow]
      exact hg.1
    rwa [zmod2_sq] at h0
  · have hm₁' : 2 • m₁ ≠ 0 := fun h => hm₁ ((two_smul_eq_iff m₁ 0).mp (by simpa using h))
    have hm₂' : 2 • m₂ ≠ 0 := fun h => hm₂ ((two_smul_eq_iff m₂ 0).mp (by simpa using h))
    have h2 := hg.2 (2 • m₁) (2 • m₂) hm₁' hm₂'
    rw [map_pow, tensorCoeff_two_smul_sq] at h2
    exact h2

/-! ### Part III: Counit Identities and Slice Derivations on `MilnorDual` -/

private noncomputable def leftEpsAlg :
    TensorProduct (ZMod 2) MilnorDual MilnorDual →ₐ[ZMod 2] MilnorDual :=
  Algebra.TensorProduct.lift
    ((Algebra.ofId (ZMod 2) MilnorDual).comp milnorCounit)
    (AlgHom.id (ZMod 2) MilnorDual)
    (fun _ _ => Commute.all _ _)

private noncomputable def rightEpsAlg :
    TensorProduct (ZMod 2) MilnorDual MilnorDual →ₐ[ZMod 2] MilnorDual :=
  Algebra.TensorProduct.lift
    (AlgHom.id (ZMod 2) MilnorDual)
    ((Algebra.ofId (ZMod 2) MilnorDual).comp milnorCounit)
    (fun _ _ => Commute.all _ _)

private theorem leftEpsAlg_tmul (p q : MilnorDual) :
    leftEpsAlg (p ⊗ₜ[ZMod 2] q) = MvPolynomial.coeff 0 p • q := by
  change algebraMap (ZMod 2) MilnorDual (milnorCounit p) * q = _
  rw [← Algebra.smul_def, milnorCounit_eq_coeff_zero]

private theorem rightEpsAlg_tmul (p q : MilnorDual) :
    rightEpsAlg (p ⊗ₜ[ZMod 2] q) = MvPolynomial.coeff 0 q • p := by
  change p * algebraMap (ZMod 2) MilnorDual (milnorCounit q) = _
  rw [mul_comm, ← Algebra.smul_def, milnorCounit_eq_coeff_zero]

private theorem leftEpsAlg_comp_milnorComul :
    leftEpsAlg.comp milnorComul = AlgHom.id (ZMod 2) MilnorDual := by
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, AlgHom.id_apply, milnorComul, MvPolynomial.aeval_X, map_sum]
  rw [Finset.sum_range_succ]
  have hlow :
      ∑ i ∈ Finset.range (k : ℕ),
        leftEpsAlg ((xi ((k : ℕ) - i) ^ (2 ^ i)) ⊗ₜ[ZMod 2] xi i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    have hpos : 0 < (k : ℕ) - i := by omega
    change algebraMap (ZMod 2) MilnorDual (milnorCounit (xi ((k : ℕ) - i) ^ (2 ^ i))) * xi i = 0
    rw [map_pow, xi_pos hpos, milnorCounit_xi_pos,
      zero_pow (pow_ne_zero i (by decide : (2 : ℕ) ≠ 0)), map_zero, zero_mul]
  rw [hlow, zero_add, Nat.sub_self, xi_zero, one_pow]
  change algebraMap (ZMod 2) MilnorDual (milnorCounit 1) * xi (k : ℕ) = MvPolynomial.X k
  rw [xi_pnat k, map_one, map_one, one_mul]

private theorem rightEpsAlg_comp_milnorComul :
    rightEpsAlg.comp milnorComul = AlgHom.id (ZMod 2) MilnorDual := by
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, AlgHom.id_apply, milnorComul, MvPolynomial.aeval_X, map_sum]
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero, pow_zero, pow_one, xi_zero]
    change xi (k : ℕ) * algebraMap (ZMod 2) MilnorDual (milnorCounit 1) = MvPolynomial.X k
    rw [xi_pnat k, map_one, map_one, mul_one]
  · intro i _ hi0
    have hpos : 0 < i := Nat.pos_of_ne_zero hi0
    change (xi ((k : ℕ) - i) ^ (2 ^ i)) *
      algebraMap (ZMod 2) MilnorDual (milnorCounit (xi i)) = 0
    rw [xi_pos hpos, milnorCounit_xi_pos, map_zero, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ (k : ℕ))) hnot

private theorem leftEpsAlg_milnorComul (f : MilnorDual) : leftEpsAlg (milnorComul f) = f :=
  AlgHom.congr_fun leftEpsAlg_comp_milnorComul f

private theorem rightEpsAlg_milnorComul (f : MilnorDual) : rightEpsAlg (milnorComul f) = f :=
  AlgHom.congr_fun rightEpsAlg_comp_milnorComul f

private noncomputable def leftSlice1 (r : ℕ+) :
    TensorProduct (ZMod 2) MilnorDual MilnorDual →ₗ[ZMod 2] MilnorDual :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2)
      (fun p q => MvPolynomial.coeff (Finsupp.single r 1) p • q)
      (fun p₁ p₂ q => by dsimp only; rw [MvPolynomial.coeff_add, add_smul])
      (fun c p q => by dsimp only; rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul])
      (fun p q₁ q₂ => smul_add (MvPolynomial.coeff (Finsupp.single r 1) p) q₁ q₂)
      (fun c p q => smul_comm (MvPolynomial.coeff (Finsupp.single r 1) p) c q))

private noncomputable def rightSlice1 :
    TensorProduct (ZMod 2) MilnorDual MilnorDual →ₗ[ZMod 2] MilnorDual :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2)
      (fun p q => MvPolynomial.coeff (Finsupp.single (1 : ℕ+) 1) q • p)
      (fun p₁ p₂ q => smul_add (MvPolynomial.coeff (Finsupp.single (1 : ℕ+) 1) q) p₁ p₂)
      (fun c p q => smul_comm (MvPolynomial.coeff (Finsupp.single (1 : ℕ+) 1) q) c p)
      (fun p q₁ q₂ => by dsimp only; rw [MvPolynomial.coeff_add, add_smul])
      (fun c p q => by dsimp only; rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]))

private theorem coeff_leftSlice1 (r : ℕ+) (m₂ : ℕ+ →₀ ℕ)
    (u : TensorProduct (ZMod 2) MilnorDual MilnorDual) :
    MvPolynomial.coeff m₂ (leftSlice1 r u) = tensorCoeff (Finsupp.single r 1) m₂ u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
      change MvPolynomial.coeff m₂ (MvPolynomial.coeff (Finsupp.single r 1) p • q) =
        MvPolynomial.coeff (Finsupp.single r 1) p * MvPolynomial.coeff m₂ q
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
  | add u₁ u₂ ih₁ ih₂ =>
      rw [map_add, MvPolynomial.coeff_add, map_add, ih₁, ih₂]

private theorem coeff_rightSlice1 (m₁ : ℕ+ →₀ ℕ)
    (u : TensorProduct (ZMod 2) MilnorDual MilnorDual) :
    MvPolynomial.coeff m₁ (rightSlice1 u) = tensorCoeff m₁ (Finsupp.single (1 : ℕ+) 1) u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
      change MvPolynomial.coeff m₁ (MvPolynomial.coeff (Finsupp.single (1 : ℕ+) 1) q • p) =
        MvPolynomial.coeff m₁ p * MvPolynomial.coeff (Finsupp.single (1 : ℕ+) 1) q
      rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
  | add u₁ u₂ ih₁ ih₂ =>
      rw [map_add, MvPolynomial.coeff_add, map_add, ih₁, ih₂]

private theorem leftSlice1_mul (r : ℕ+)
    (u₁ u₂ : TensorProduct (ZMod 2) MilnorDual MilnorDual) :
    leftSlice1 r (u₁ * u₂) =
      leftSlice1 r u₁ * leftEpsAlg u₂ + leftEpsAlg u₁ * leftSlice1 r u₂ := by
  induction u₁ using TensorProduct.induction_on with
  | zero => simp
  | tmul p₁ q₁ =>
    induction u₂ using TensorProduct.induction_on with
    | zero => simp
    | tmul p₂ q₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, leftEpsAlg_tmul, leftEpsAlg_tmul]
      change MvPolynomial.coeff (Finsupp.single r 1) (p₁ * p₂) • (q₁ * q₂) =
        (MvPolynomial.coeff (Finsupp.single r 1) p₁ • q₁) * (MvPolynomial.coeff 0 p₂ • q₂) +
        (MvPolynomial.coeff 0 p₁ • q₁) * (MvPolynomial.coeff (Finsupp.single r 1) p₂ • q₂)
      rw [coeff_single_one_mul, add_smul, smul_mul_smul_comm, smul_mul_smul_comm]
    | add v₁ v₂ ih₁ ih₂ =>
      simp only [mul_add, map_add, ih₁, ih₂]
      ring
  | add w₁ w₂ ih₁ ih₂ =>
    simp only [add_mul, map_add, ih₁, ih₂]
    ring

private theorem rightSlice1_mul
    (u₁ u₂ : TensorProduct (ZMod 2) MilnorDual MilnorDual) :
    rightSlice1 (u₁ * u₂) =
      rightSlice1 u₁ * rightEpsAlg u₂ + rightEpsAlg u₁ * rightSlice1 u₂ := by
  induction u₁ using TensorProduct.induction_on with
  | zero => simp
  | tmul p₁ q₁ =>
    induction u₂ using TensorProduct.induction_on with
    | zero => simp
    | tmul p₂ q₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, rightEpsAlg_tmul, rightEpsAlg_tmul]
      change MvPolynomial.coeff (Finsupp.single (1 : ℕ+) 1) (q₁ * q₂) • (p₁ * p₂) =
        (MvPolynomial.coeff (Finsupp.single (1 : ℕ+) 1) q₁ • p₁) * (MvPolynomial.coeff 0 q₂ • p₂) +
        (MvPolynomial.coeff 0 q₁ • p₁) * (MvPolynomial.coeff (Finsupp.single (1 : ℕ+) 1) q₂ • p₂)
      rw [coeff_single_one_mul, add_smul, smul_mul_smul_comm, smul_mul_smul_comm]
    | add v₁ v₂ ih₁ ih₂ =>
      simp only [mul_add, map_add, ih₁, ih₂]
      ring
  | add w₁ w₂ ih₁ ih₂ =>
    simp only [add_mul, map_add, ih₁, ih₂]
    ring

private noncomputable def leftDeriv (r : ℕ+) : MilnorDual →ₗ[ZMod 2] MilnorDual :=
  (leftSlice1 r).comp milnorComul.toLinearMap

private noncomputable def rightDeriv1 : MilnorDual →ₗ[ZMod 2] MilnorDual :=
  rightSlice1.comp milnorComul.toLinearMap

private theorem leftDeriv_one (r : ℕ+) : leftDeriv r 1 = 0 := by
  change leftSlice1 r (milnorComul 1) = 0
  rw [map_one, Algebra.TensorProduct.one_def]
  change MvPolynomial.coeff (Finsupp.single r 1) (1 : MilnorDual) • (1 : MilnorDual) = 0
  have hc : MvPolynomial.coeff (Finsupp.single r 1) (1 : MilnorDual) = 0 := by
    change MvPolynomial.coeff (Finsupp.single r 1) (MvPolynomial.C (1 : ZMod 2)) = 0
    rw [MvPolynomial.coeff_C, if_neg (Ne.symm (single_one_ne_zero r))]
  rw [hc, zero_smul]

private theorem rightDeriv1_one : rightDeriv1 1 = 0 := by
  change rightSlice1 (milnorComul 1) = 0
  rw [map_one, Algebra.TensorProduct.one_def]
  change MvPolynomial.coeff (Finsupp.single (1 : ℕ+) 1) (1 : MilnorDual) • (1 : MilnorDual) = 0
  have hc : MvPolynomial.coeff (Finsupp.single (1 : ℕ+) 1) (1 : MilnorDual) = 0 := by
    change MvPolynomial.coeff (Finsupp.single (1 : ℕ+) 1) (MvPolynomial.C (1 : ZMod 2)) = 0
    rw [MvPolynomial.coeff_C, if_neg (Ne.symm (single_one_ne_zero 1))]
  rw [hc, zero_smul]

private theorem leftDeriv_mul (r : ℕ+) (f g : MilnorDual) :
    leftDeriv r (f * g) = leftDeriv r f * g + f * leftDeriv r g := by
  change leftSlice1 r (milnorComul (f * g)) = _
  rw [map_mul, leftSlice1_mul, leftEpsAlg_milnorComul, leftEpsAlg_milnorComul]
  rfl

private theorem rightDeriv1_mul (f g : MilnorDual) :
    rightDeriv1 (f * g) = rightDeriv1 f * g + f * rightDeriv1 g := by
  change rightSlice1 (milnorComul (f * g)) = _
  rw [map_mul, rightSlice1_mul, rightEpsAlg_milnorComul, rightEpsAlg_milnorComul]
  rfl

private theorem rightDeriv1_sq (g : MilnorDual) : rightDeriv1 (g ^ 2) = 0 := by
  rw [_root_.sq, rightDeriv1_mul, mul_comm g (rightDeriv1 g), add_self_zmod2]

private theorem leftDeriv_X (r k : ℕ+) :
    leftDeriv r (MvPolynomial.X k) = if k = r then 1 else 0 := by
  change leftSlice1 r (milnorComul (MvPolynomial.X k)) = _
  simp only [milnorComul, MvPolynomial.aeval_X, map_sum]
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero, pow_zero, pow_one, xi_zero]
    change MvPolynomial.coeff (Finsupp.single r 1) (xi (k : ℕ)) • (1 : MilnorDual) = _
    rw [xi_pnat k, MvPolynomial.X, MvPolynomial.coeff_monomial]
    by_cases hkr : k = r
    · subst hkr; simp
    · have hne : Finsupp.single k 1 ≠ Finsupp.single r 1 :=
        fun heq => hkr (single_inj_left one_ne_zero heq)
      simp [hkr, hne]
  · intro i hi hi0
    rw [Finset.mem_range] at hi
    change MvPolynomial.coeff (Finsupp.single r 1) (xi ((k : ℕ) - i) ^ (2 ^ i)) • xi i = 0
    by_cases hik : i = (k : ℕ)
    · subst hik
      rw [Nat.sub_self, xi_zero, one_pow]
      have hc : MvPolynomial.coeff (Finsupp.single r 1) (1 : MilnorDual) = 0 := by
        change MvPolynomial.coeff (Finsupp.single r 1) (MvPolynomial.C (1 : ZMod 2)) = 0
        rw [MvPolynomial.coeff_C, if_neg (Ne.symm (single_one_ne_zero r))]
      rw [hc, zero_smul]
    · have hpos : 0 < (k : ℕ) - i := by omega
      let s : ℕ+ := ⟨(k : ℕ) - i, hpos⟩
      have hxi : xi ((k : ℕ) - i) ^ (2 ^ i) =
          MvPolynomial.monomial (Finsupp.single s (2 ^ i)) (1 : ZMod 2) := by
        rw [xi_pos hpos]
        exact X_pow_eq_monomial s (2 ^ i)
      rw [hxi, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single s (2 ^ i) ≠ Finsupp.single r 1 := by
        intro heq
        have hs := Finsupp.ext_iff.mp heq s
        have h2ge : 2 ≤ 2 ^ i := by
          have hipos : 1 ≤ i := Nat.pos_of_ne_zero hi0
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hipos
        by_cases hsr : s = r
        · subst hsr
          rw [Finsupp.single_eq_same, Finsupp.single_eq_same] at hs
          omega
        · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hsr)] at hs
          omega
      rw [if_neg hne, zero_smul]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ (k : ℕ))) hnot

private theorem leftDeriv_X_pow (r k : ℕ+) (n : ℕ) :
    leftDeriv r ((MvPolynomial.X k : MilnorDual) ^ n) =
      if k = r then (n : ZMod 2) • (MvPolynomial.X r : MilnorDual) ^ (n - 1) else 0 := by
  induction n with
  | zero =>
      rw [pow_zero, leftDeriv_one]
      simp
  | succ n ih =>
      rw [pow_succ, leftDeriv_mul, ih, leftDeriv_X]
      by_cases hkr : k = r
      · subst hkr
        simp only [↓reduceIte, mul_one]
        cases n with
        | zero =>
            simp
        | succ m =>
            simp only [Nat.add_sub_cancel, smul_mul_assoc, ← pow_succ, Nat.cast_add, Nat.cast_one,
              add_smul, one_smul]
            rw [add_mul, smul_mul_assoc, ← pow_succ]
      · simp [hkr]

private theorem leftDeriv_monomial_one (r : ℕ+) (m : ℕ+ →₀ ℕ) :
    leftDeriv r (MvPolynomial.monomial m (1 : ZMod 2)) =
      (m r : ZMod 2) • MvPolynomial.monomial (m - Finsupp.single r 1) (1 : ZMod 2) := by
  induction m using Finsupp.induction with
  | h0 =>
      change leftDeriv r 1 = _
      rw [leftDeriv_one]
      simp
  | @ha k n m' hk hn ih =>
      have hfac :
          MvPolynomial.monomial (Finsupp.single k n + m') (1 : ZMod 2) =
            (MvPolynomial.X k : MilnorDual) ^ n * MvPolynomial.monomial m' (1 : ZMod 2) := by
        rw [X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
      rw [hfac, leftDeriv_mul, leftDeriv_X_pow, ih]
      have hm'k : m' k = 0 := Finsupp.not_mem_support_iff.mp hk
      by_cases hkr : k = r
      · subst hkr
        rw [if_pos rfl, hm'k, Nat.cast_zero, zero_smul, mul_zero, add_zero,
          Finsupp.add_apply, Finsupp.single_eq_same, hm'k, add_zero,
          smul_mul_assoc, X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
        apply congrArg (fun e : ℕ+ →₀ ℕ => (n : ZMod 2) • MvPolynomial.monomial e (1 : ZMod 2))
        ext j
        by_cases hj : j = k
        · subst hj
          rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.add_apply,
            Finsupp.single_eq_same, Finsupp.single_eq_same, Finsupp.single_eq_same, hm'k]
          omega
        · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.add_apply,
            Finsupp.single_eq_of_ne (Ne.symm hj), Finsupp.single_eq_of_ne (Ne.symm hj),
            Finsupp.single_eq_of_ne (Ne.symm hj), Nat.sub_zero]
      · rw [if_neg hkr, zero_mul, zero_add, Finsupp.add_apply,
          Finsupp.single_eq_of_ne hkr, zero_add, mul_smul_comm,
          X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
        by_cases hmr : (m' r : ZMod 2) = 0
        · simp [hmr]
        · have hmr_pos : 1 ≤ m' r := by
            by_contra h0
            have : m' r = 0 := by omega
            rw [this, Nat.cast_zero] at hmr
            exact hmr rfl
          apply congrArg (fun e : ℕ+ →₀ ℕ => (m' r : ZMod 2) • MvPolynomial.monomial e (1 : ZMod 2))
          ext j
          by_cases hjr : j = r
          · subst hjr
            rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.tsub_apply,
              Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hkr]
            omega
          · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.tsub_apply,
              Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hjr), Nat.sub_zero, Nat.sub_zero]

private theorem coeff_leftDeriv (r : ℕ+) (m' : ℕ+ →₀ ℕ) (f : MilnorDual) :
    MvPolynomial.coeff m' (leftDeriv r f) =
      (((m' r + 1 : ℕ) : ZMod 2)) * MvPolynomial.coeff (m' + Finsupp.single r 1) f := by
  induction f using MvPolynomial.induction_on' with
  | h1 m c =>
      have hsc : MvPolynomial.monomial m c = c • MvPolynomial.monomial m (1 : ZMod 2) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsc, LinearMap.map_smul, leftDeriv_monomial_one, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      by_cases hm : m = m' + Finsupp.single r 1
      · subst hm
        have hsub : (m' + Finsupp.single r 1) - Finsupp.single r 1 = m' := by
          ext j
          by_cases hj : j = r
          · subst hj; simp
          · rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hj),
              add_zero, Nat.sub_zero]
        rw [hsub, if_pos rfl, if_pos rfl, Finsupp.add_apply, Finsupp.single_eq_same]
        ring
      · rw [if_neg hm, mul_zero, mul_zero]
        by_cases hmr0 : (m r : ZMod 2) = 0
        · simp [hmr0]
        · have hmr_pos : 1 ≤ m r := by
            by_contra h0
            have : m r = 0 := by omega
            rw [this, Nat.cast_zero] at hmr0
            exact hmr0 rfl
          have hsub_ne : m - Finsupp.single r 1 ≠ m' := by
            intro heq
            apply hm
            rw [← heq]
            ext j
            by_cases hj : j = r
            · subst hj
              rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
              omega
            · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hj),
                Nat.sub_zero, add_zero]
          rw [if_neg hsub_ne, mul_zero, mul_zero]
  | h2 p q ihp ihq =>
      rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, ihp, ihq, mul_add]

private theorem eq_single_one_of_odd_of_isPrimWeak {f : MilnorDual} (hf : IsPrimWeak f)
    {m : ℕ+ →₀ ℕ} {r : ℕ+} (hcoeff : MvPolynomial.coeff m f ≠ 0)
    (hodd : m r % 2 ≠ 0) : m = Finsupp.single r 1 := by
  by_contra hne
  have hmr_pos : 1 ≤ m r := by omega
  let m' : ℕ+ →₀ ℕ := m - Finsupp.single r 1
  have hm_eq : m' + Finsupp.single r 1 = m := by
    ext j
    by_cases hj : j = r
    · subst hj
      simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simp only [m', Finsupp.add_apply, Finsupp.tsub_apply,
        Finsupp.single_eq_of_ne (Ne.symm hj), Nat.sub_zero, add_zero]
  have hm'_ne : m' ≠ 0 := by
    intro hm'0
    apply hne
    rw [← hm_eq, hm'0, zero_add]
  have hd0 : MvPolynomial.coeff m' (leftDeriv r f) = 0 := by
    change MvPolynomial.coeff m' (leftSlice1 r (milnorComul f)) = 0
    rw [coeff_leftSlice1]
    exact hf.2 (Finsupp.single r 1) m' (single_one_ne_zero r) hm'_ne
  rw [coeff_leftDeriv, hm_eq] at hd0
  have hmr_cast : (((m' r + 1 : ℕ) : ZMod 2)) ≠ 0 := by
    have hmr_val : m' r + 1 = m r := by
      have := Finsupp.ext_iff.mp hm_eq r
      simpa using this
    rw [hmr_val]
    intro hz
    exact hodd ((nat_cast_zmod2_eq_zero_iff (m r)).mp hz)
  exact hcoeff ((mul_eq_zero.mp hd0).resolve_left hmr_cast)

private theorem rightDeriv1_X_of_ge_two {r : ℕ+} (hr : 2 ≤ (r : ℕ)) :
    rightDeriv1 (MvPolynomial.X r) =
      MvPolynomial.monomial (Finsupp.single ⟨(r : ℕ) - 1, by omega⟩ 2) (1 : ZMod 2) := by
  change rightSlice1 (milnorComul (MvPolynomial.X r)) = _
  simp only [milnorComul, MvPolynomial.aeval_X, map_sum]
  rw [Finset.sum_eq_single 1]
  · have hxi1 : MvPolynomial.coeff (Finsupp.single (1 : ℕ+) 1) (xi 1) = 1 := by
      change MvPolynomial.coeff (Finsupp.single (1 : ℕ+) 1) (xi ((1 : ℕ+) : ℕ)) = 1
      rw [xi_pnat (1 : ℕ+), MvPolynomial.X, MvPolynomial.coeff_monomial, if_pos rfl]
    change MvPolynomial.coeff (Finsupp.single (1 : ℕ+) 1) (xi 1) •
      (xi ((r : ℕ) - 1) ^ (2 ^ 1)) = _
    rw [hxi1, one_smul, pow_one, xi_pos (by omega : 0 < (r : ℕ) - 1), X_pow_eq_monomial]
  · intro i _ hi1
    change MvPolynomial.coeff (Finsupp.single (1 : ℕ+) 1) (xi i) •
      (xi ((r : ℕ) - i) ^ (2 ^ i)) = 0
    by_cases hi0 : i = 0
    · subst hi0
      rw [xi_zero]
      have hc : MvPolynomial.coeff (Finsupp.single (1 : ℕ+) 1) (1 : MilnorDual) = 0 := by
        change MvPolynomial.coeff (Finsupp.single (1 : ℕ+) 1) (MvPolynomial.C (1 : ZMod 2)) = 0
        rw [MvPolynomial.coeff_C, if_neg (Ne.symm (single_one_ne_zero 1))]
      rw [hc, zero_smul]
    · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
      rw [xi_pos hipos, MvPolynomial.X, MvPolynomial.coeff_monomial]
      have h1ne : (⟨i, hipos⟩ : ℕ+) ≠ (1 : ℕ+) := fun h => hi1 (congrArg Subtype.val h)
      have hne : Finsupp.single (⟨i, hipos⟩ : ℕ+) 1 ≠ Finsupp.single (1 : ℕ+) 1 :=
        fun heq => h1ne (single_inj_left one_ne_zero heq)
      rw [if_neg hne, zero_smul]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega : 1 < (r : ℕ) + 1)) hnot

/-! ### Part IV: Frobenius Square Decomposition and Strong Induction -/

private noncomputable def halfExp (m : ℕ+ →₀ ℕ) : ℕ+ →₀ ℕ :=
  m.mapRange (fun n => n / 2) (by simp)

private theorem two_smul_halfExp {m : ℕ+ →₀ ℕ} (heven : ∀ k ∈ m.support, m k % 2 = 0) :
    2 • halfExp m = m := by
  ext k
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, halfExp, Finsupp.mapRange_apply]
  by_cases hk : k ∈ m.support
  · have hmod := heven k hk
    omega
  · have hk0 : m k = 0 := Finsupp.not_mem_support_iff.mp hk
    rw [hk0]

private theorem halfExp_sum_mul_two_le (m : ℕ+ →₀ ℕ) :
    2 * ((halfExp m).sum fun _ e => e) ≤ (m.sum fun _ e => e) := by
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  have hsub : (halfExp m).support ⊆ m.support := by
    intro k hk
    rw [Finsupp.mem_support_iff] at hk ⊢
    simp only [halfExp, Finsupp.mapRange_apply] at hk
    omega
  calc ∑ k ∈ (halfExp m).support, 2 * (halfExp m k)
      ≤ ∑ k ∈ m.support, 2 * (halfExp m k) :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ k ∈ m.support, m k := by
        apply Finset.sum_le_sum
        intro k _
        simp only [halfExp, Finsupp.mapRange_apply]
        omega

private theorem sq_mem_span_xiOnePowTwo {g : MilnorDual}
    (hg : g ∈ Submodule.span (ZMod 2) (Set.range fun i : ℕ => (xiOnePowTwo i).1)) :
    g ^ 2 ∈ Submodule.span (ZMod 2) (Set.range fun i : ℕ => (xiOnePowTwo i).1) := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      have hsq : ((xiOnePowTwo i).1) ^ 2 = (xiOnePowTwo (i + 1)).1 := by
        change (xi 1 ^ (2 ^ i)) ^ 2 = xi 1 ^ (2 ^ (i + 1))
        rw [← pow_mul, pow_succ]
      rw [hsq]
      exact Submodule.subset_span ⟨i + 1, rfl⟩
  | zero =>
      simp [Submodule.zero_mem]
  | add x y _ _ ihx ihy =>
      rw [add_sq_zmod2]
      exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx =>
      rw [smul_pow, zmod2_sq]
      exact Submodule.smul_mem _ c ihx

private theorem pnat_ge_two_of_ne_one {r : ℕ+} (hne : r ≠ (1 : ℕ+)) : 2 ≤ (r : ℕ) := by
  have hpos : 0 < (r : ℕ) := r.pos
  have hne_val : (r : ℕ) ≠ 1 := fun h => hne (Subtype.ext h)
  omega

private theorem prim_mem_span_aux :
    ∀ (B : ℕ) (f : MilnorDual),
      (∀ m ∈ f.support, (m.sum fun _ e => e) ≤ B) →
      IsPrimWeak f →
      f ∈ Submodule.span (ZMod 2) (Set.range fun i : ℕ => (xiOnePowTwo i).1) := by
  intro B
  induction B using Nat.strong_induction_on with
  | h B ih =>
    intro f hB hf
    by_cases hB0 : B = 0
    · subst hB0
      have hf0 : f = 0 := by
        ext m
        rw [MvPolynomial.coeff_zero]
        by_cases hm : m ∈ f.support
        · have hsum0 : (m.sum fun _ e => e) ≤ 0 := hB m hm
          have hm0 : m = 0 := by
            ext k
            rw [Finsupp.coe_zero, Pi.zero_apply]
            by_cases hk : k ∈ m.support
            · have hle : m k ≤ (m.sum fun _ e => e) := by
                rw [Finsupp.sum]
                exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
              omega
            · exact Finsupp.not_mem_support_iff.mp hk
          subst hm0
          have hc0 : MvPolynomial.coeff 0 f = 0 := by
            rw [← milnorCounit_eq_coeff_zero]
            exact hf.1
          exact hc0
        · exact MvPolynomial.not_mem_support_iff.mp hm
      rw [hf0]
      exact Submodule.zero_mem _
    · have hBpos : 1 ≤ B := Nat.pos_of_ne_zero hB0
      let c₁ : ZMod 2 := MvPolynomial.coeff (Finsupp.single (1 : ℕ+) 1) f
      let f₁ : MilnorDual := f - c₁ • (xiOnePowTwo 0).1
      have hf₁_prim : IsPrimWeak f₁ :=
        isPrimWeak_sub hf (isPrimWeak_smul c₁ (isPrimWeak_xiOnePowTwo 0))
      have hxi0_mon : (xiOnePowTwo 0).1 =
          MvPolynomial.monomial (Finsupp.single (1 : ℕ+) 1) (1 : ZMod 2) := by
        simpa using xiOnePowTwo_val_eq_monomial 0
      have hf₁_c1 : MvPolynomial.coeff (Finsupp.single (1 : ℕ+) 1) f₁ = 0 := by
        dsimp only [f₁]
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_smul, hxi0_mon,
          MvPolynomial.coeff_monomial, if_pos rfl, smul_eq_mul, mul_one]
        exact sub_self c₁
      have hf₁_B : ∀ m ∈ f₁.support, (m.sum fun _ e => e) ≤ B := by
        intro m hm
        have hne : MvPolynomial.coeff m f₁ ≠ 0 := MvPolynomial.mem_support_iff.mp hm
        by_cases hm1 : m = Finsupp.single (1 : ℕ+) 1
        · subst hm1; exact absurd hf₁_c1 hne
        · have hcf : MvPolynomial.coeff m f = MvPolynomial.coeff m f₁ := by
            dsimp only [f₁]
            rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_smul, hxi0_mon,
              MvPolynomial.coeff_monomial, if_neg (Ne.symm hm1), smul_zero, sub_zero]
          exact hB m (MvPolynomial.mem_support_iff.mpr (hcf.symm ▸ hne))
      let E : Finset (ℕ+ →₀ ℕ) :=
        f₁.support.filter (fun m => ∀ k ∈ m.support, m k % 2 = 0)
      let S₂ : Finset ℕ+ :=
        (f₁.support.biUnion (fun m => m.support)).filter
          (fun r => r ≠ (1 : ℕ+) ∧ MvPolynomial.coeff (Finsupp.single r 1) f₁ ≠ 0)
      let linPart : MilnorDual :=
        ∑ r ∈ S₂, MvPolynomial.monomial (Finsupp.single r 1)
          (MvPolynomial.coeff (Finsupp.single r 1) f₁)
      let g : MilnorDual :=
        ∑ m ∈ E, MvPolynomial.monomial (halfExp m) (MvPolynomial.coeff m f₁)
      have hg_sq : g ^ 2 = ∑ m ∈ E, MvPolynomial.monomial m (MvPolynomial.coeff m f₁) := by
        dsimp only [g]
        rw [sum_sq_zmod2]
        apply Finset.sum_congr rfl
        intro m hm
        have heven : ∀ k ∈ m.support, m k % 2 = 0 := (Finset.mem_filter.mp hm).2
        rw [_root_.sq, MvPolynomial.monomial_mul, zmod2_mul_self]
        have h2 : halfExp m + halfExp m = m := by
          rw [← two_smul ℕ (halfExp m), two_smul_halfExp heven]
        rw [h2]
      have hf₁_decomp : f₁ = linPart + g ^ 2 := by
        ext m
        rw [MvPolynomial.coeff_add, hg_sq]
        have hcoeff_E :
            MvPolynomial.coeff m (∑ m₀ ∈ E, MvPolynomial.monomial m₀ (MvPolynomial.coeff m₀ f₁)) =
              if m ∈ E then MvPolynomial.coeff m f₁ else 0 := by
          let lc := MvPolynomial.lcoeff (ZMod 2) m
          change lc (∑ m₀ ∈ E, MvPolynomial.monomial m₀ (MvPolynomial.coeff m₀ f₁)) = _
          rw [map_sum]
          by_cases hmE : m ∈ E
          · rw [if_pos hmE, Finset.sum_eq_single m]
            · change MvPolynomial.coeff m (MvPolynomial.monomial m (MvPolynomial.coeff m f₁)) = _
              simp [MvPolynomial.coeff_monomial]
            · intro m₀ _ hne
              change MvPolynomial.coeff m (MvPolynomial.monomial m₀ (MvPolynomial.coeff m₀ f₁)) = 0
              simp [MvPolynomial.coeff_monomial, hne]
            · intro hnot; exact absurd hmE hnot
          · rw [if_neg hmE]
            apply Finset.sum_eq_zero
            intro m₀ hm₀
            have hne : m₀ ≠ m := fun h => hmE (h ▸ hm₀)
            change MvPolynomial.coeff m (MvPolynomial.monomial m₀ (MvPolynomial.coeff m₀ f₁)) = 0
            simp [MvPolynomial.coeff_monomial, hne]
        have hcoeff_lin :
            MvPolynomial.coeff m linPart =
              if ∃ r ∈ S₂, m = Finsupp.single r 1 then MvPolynomial.coeff m f₁ else 0 := by
          let lc := MvPolynomial.lcoeff (ZMod 2) m
          change lc (∑ r ∈ S₂, MvPolynomial.monomial (Finsupp.single r 1)
            (MvPolynomial.coeff (Finsupp.single r 1) f₁)) = _
          rw [map_sum]
          by_cases hex : ∃ r ∈ S₂, m = Finsupp.single r 1
          · rw [if_pos hex]
            rcases hex with ⟨r₀, hr₀, rfl⟩
            rw [Finset.sum_eq_single r₀]
            · change MvPolynomial.coeff (Finsupp.single r₀ 1)
                (MvPolynomial.monomial (Finsupp.single r₀ 1) _) = _
              simp [MvPolynomial.coeff_monomial]
            · intro r _ hne
              have hsing : Finsupp.single r 1 ≠ Finsupp.single r₀ 1 :=
                fun heq => hne (single_inj_left one_ne_zero heq)
              change MvPolynomial.coeff (Finsupp.single r₀ 1)
                (MvPolynomial.monomial (Finsupp.single r 1) _) = 0
              simp [MvPolynomial.coeff_monomial, hsing]
            · intro hnot; exact absurd hr₀ hnot
          · rw [if_neg hex]
            apply Finset.sum_eq_zero
            intro r hr
            have hsing : Finsupp.single r 1 ≠ m := fun h => hex ⟨r, hr, h.symm⟩
            change MvPolynomial.coeff m (MvPolynomial.monomial (Finsupp.single r 1) _) = 0
            simp [MvPolynomial.coeff_monomial, hsing]
        rw [hcoeff_lin, hcoeff_E]
        by_cases hmE : m ∈ E
        · have hnot_lin : ¬ (∃ r ∈ S₂, m = Finsupp.single r 1) := by
            rintro ⟨r, _, rfl⟩
            have heven := (Finset.mem_filter.mp hmE).2
            have hr_supp : r ∈ (Finsupp.single r 1 : ℕ+ →₀ ℕ).support := by simp
            have hmod := heven r hr_supp
            simp at hmod
          rw [if_pos hmE, if_neg hnot_lin, zero_add]
        · rw [if_neg hmE, add_zero]
          by_cases hex : ∃ r ∈ S₂, m = Finsupp.single r 1
          · rw [if_pos hex]
          · rw [if_neg hex]
            by_contra hcf_ne
            have hm_supp : m ∈ f₁.support := MvPolynomial.mem_support_iff.mpr hcf_ne
            have hnot_even : ¬ (∀ k ∈ m.support, m k % 2 = 0) :=
              fun hev => hmE (Finset.mem_filter.mpr ⟨hm_supp, hev⟩)
            push_neg at hnot_even
            rcases hnot_even with ⟨r, hr_supp, hodd⟩
            have hm_eq := eq_single_one_of_odd_of_isPrimWeak hf₁_prim hcf_ne hodd
            have hr_ne1 : r ≠ (1 : ℕ+) := by
              rintro rfl
              rw [hm_eq] at hcf_ne
              exact hcf_ne hf₁_c1
            have hr_bi : r ∈ f₁.support.biUnion (fun m₀ => m₀.support) :=
              Finset.mem_biUnion.mpr ⟨m, hm_supp, hr_supp⟩
            have hr_S2 : r ∈ S₂ :=
              Finset.mem_filter.mpr ⟨hr_bi, hr_ne1, hm_eq ▸ hcf_ne⟩
            exact hex ⟨r, hr_S2, hm_eq⟩
      have hlin_zero : linPart = 0 := by
        have hS2_empty : S₂ = ∅ := by
          ext r₀
          simp only [Finset.not_mem_empty, iff_false]
          intro hr₀
          have hr₀_filt := Finset.mem_filter.mp hr₀
          have hr₀_ne1 : r₀ ≠ (1 : ℕ+) := hr₀_filt.2.1
          have hr₀_cf : MvPolynomial.coeff (Finsupp.single r₀ 1) f₁ ≠ 0 := hr₀_filt.2.2
          have hr₀_ge2 : 2 ≤ (r₀ : ℕ) := pnat_ge_two_of_ne_one hr₀_ne1
          let r₀' : ℕ+ := ⟨(r₀ : ℕ) - 1, by omega⟩
          have hd_zero : MvPolynomial.coeff (Finsupp.single r₀' 2) (rightDeriv1 f₁) = 0 := by
            change MvPolynomial.coeff (Finsupp.single r₀' 2) (rightSlice1 (milnorComul f₁)) = 0
            rw [coeff_rightSlice1]
            have hm1_ne : (Finsupp.single r₀' 2 : ℕ+ →₀ ℕ) ≠ 0 := by
              intro h
              have := Finsupp.ext_iff.mp h r₀'
              simp at this
            exact hf₁_prim.2 _ _ hm1_ne (single_one_ne_zero 1)
          rw [hf₁_decomp, map_add, rightDeriv1_sq, add_zero] at hd_zero
          have hd_lin : MvPolynomial.coeff (Finsupp.single r₀' 2) (rightDeriv1 linPart) =
              MvPolynomial.coeff (Finsupp.single r₀ 1) f₁ := by
            let lc := MvPolynomial.lcoeff (ZMod 2) (Finsupp.single r₀' 2)
            change lc (rightDeriv1 (∑ r ∈ S₂, MvPolynomial.monomial (Finsupp.single r 1)
              (MvPolynomial.coeff (Finsupp.single r 1) f₁))) = _
            rw [map_sum, map_sum]
            rw [Finset.sum_eq_single r₀]
            · have hmon_X : MvPolynomial.monomial (Finsupp.single r₀ 1)
                  (MvPolynomial.coeff (Finsupp.single r₀ 1) f₁) =
                MvPolynomial.coeff (Finsupp.single r₀ 1) f₁ • (MvPolynomial.X r₀ : MilnorDual) := by
                rw [MvPolynomial.X, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
              rw [hmon_X, LinearMap.map_smul, rightDeriv1_X_of_ge_two hr₀_ge2,
                LinearMap.map_smul, smul_eq_mul]
              change MvPolynomial.coeff (Finsupp.single r₀ 1) f₁ *
                MvPolynomial.coeff (Finsupp.single r₀' 2)
                  (MvPolynomial.monomial (Finsupp.single r₀' 2) (1 : ZMod 2)) = _
              simp [MvPolynomial.coeff_monomial]
            · intro r hr hne
              have hr_ne1 : r ≠ (1 : ℕ+) := (Finset.mem_filter.mp hr).2.1
              have hr_ge2 : 2 ≤ (r : ℕ) := pnat_ge_two_of_ne_one hr_ne1
              let r' : ℕ+ := ⟨(r : ℕ) - 1, by omega⟩
              have hmon_X : MvPolynomial.monomial (Finsupp.single r 1)
                  (MvPolynomial.coeff (Finsupp.single r 1) f₁) =
                MvPolynomial.coeff (Finsupp.single r 1) f₁ • (MvPolynomial.X r : MilnorDual) := by
                rw [MvPolynomial.X, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
              rw [hmon_X, LinearMap.map_smul, rightDeriv1_X_of_ge_two hr_ge2,
                LinearMap.map_smul, smul_eq_mul]
              have hr'_ne : r' ≠ r₀' := by
                intro heq
                have hv : r.1 - 1 = r₀.1 - 1 := congrArg Subtype.val heq
                have hr1 : 2 ≤ r.1 := hr_ge2
                have hr01 : 2 ≤ r₀.1 := hr₀_ge2
                exact hne (Subtype.ext (by omega))
              have hsing : Finsupp.single r' 2 ≠ Finsupp.single r₀' 2 :=
                fun heq => hr'_ne (single_inj_left (by decide : (2 : ℕ) ≠ 0) heq)
              change MvPolynomial.coeff (Finsupp.single r 1) f₁ *
                MvPolynomial.coeff (Finsupp.single r₀' 2)
                  (MvPolynomial.monomial (Finsupp.single r' 2) (1 : ZMod 2)) = 0
              simp [MvPolynomial.coeff_monomial, hsing]
            · intro hnot; exact absurd hr₀ hnot
          exact hr₀_cf (hd_lin.symm.trans hd_zero)
        simp [linPart, hS2_empty]
      rw [hlin_zero, zero_add] at hf₁_decomp
      have hg_prim : IsPrimWeak g := isPrimWeak_of_sq (hf₁_decomp ▸ hf₁_prim)
      have hg_bound : ∀ m' ∈ g.support, (m'.sum fun _ e => e) ≤ B / 2 := by
        intro m' hm'
        have hcf_ne : MvPolynomial.coeff m' g ≠ 0 := MvPolynomial.mem_support_iff.mp hm'
        have hex_m : ∃ m ∈ E, halfExp m = m' := by
          by_contra hall
          push_neg at hall
          apply hcf_ne
          let lc := MvPolynomial.lcoeff (ZMod 2) m'
          change lc (∑ m ∈ E, MvPolynomial.monomial (halfExp m) (MvPolynomial.coeff m f₁)) = 0
          rw [map_sum]
          apply Finset.sum_eq_zero
          intro m hmE
          change MvPolynomial.coeff m'
            (MvPolynomial.monomial (halfExp m) (MvPolynomial.coeff m f₁)) = 0
          simp [MvPolynomial.coeff_monomial, hall m hmE]
        rcases hex_m with ⟨m, hmE, rfl⟩
        have hm_f1 : m ∈ f₁.support := (Finset.mem_filter.mp hmE).1
        have hm_le : (m.sum fun _ e => e) ≤ B := hf₁_B m hm_f1
        have h2le := halfExp_sum_mul_two_le m
        omega
      have hg_span := ih (B / 2) (by omega) g hg_bound hg_prim
      have hg2_span := sq_mem_span_xiOnePowTwo hg_span
      have hf_eq : f = c₁ • (xiOnePowTwo 0).1 + g ^ 2 := by
        calc f = c₁ • (xiOnePowTwo 0).1 + f₁ := by simp [f₁]
          _ = c₁ • (xiOnePowTwo 0).1 + g ^ 2 := by rw [hf₁_decomp]
      rw [hf_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ c₁ (Submodule.subset_span ⟨0, rfl⟩))
        hg2_span

private theorem augProj_mem_span_of_mem_span {y : MilnorDual}
    (hy : y ∈ Submodule.span (ZMod 2) (Set.range fun i : ℕ => (xiOnePowTwo i).1)) :
    augProj y ∈ Submodule.span (ZMod 2) (Set.range xiOnePowTwo) := by
  induction hy using Submodule.span_induction with
  | mem u hu =>
      rcases hu with ⟨i, rfl⟩
      rw [augProj_subtype]
      exact Submodule.subset_span ⟨i, rfl⟩
  | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
  | add u₁ u₂ _ _ ih₁ ih₂ =>
      rw [map_add]
      exact Submodule.add_mem _ ih₁ ih₂
  | smul c u _ ih =>
      rw [map_smul]
      exact Submodule.smul_mem _ c ih

private theorem ker_milnorBarComul_mem_span (x : milnorAugIdeal) (hx : milnorBarComul x = 0) :
    x ∈ Submodule.span (ZMod 2) (Set.range xiOnePowTwo) := by
  let B : ℕ := x.1.support.sup (fun m => m.sum fun _ e => e)
  have hB : ∀ m ∈ x.1.support, (m.sum fun _ e => e) ≤ B :=
    fun m hm => Finset.le_sup (f := fun m₀ : ℕ+ →₀ ℕ => m₀.sum fun _ e => e) hm
  have hx1_span :
      x.1 ∈ Submodule.span (ZMod 2) (Set.range fun i : ℕ => (xiOnePowTwo i).1) :=
    prim_mem_span_aux B x.1 hB (isPrimWeak_of_milnorBarComul_eq_zero x hx)
  have hmap := augProj_mem_span_of_mem_span hx1_span
  rwa [augProj_subtype] at hmap

/-! ### Part V: Spanning of `CobarCohomology 1` and Main Theorem -/

private theorem milnorBarComul_eq_zero_of_cobarDiff1 (x : milnorAugIdeal)
    (hx : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] x : CobarTerm 1) = 0) :
    milnorBarComul x = 0 := by
  have hdiff :
      cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] x : CobarTerm 1) =
        ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul x) : CobarTerm 2) := by
    change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] x : CobarTerm 2) +
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul x) : CobarTerm 2) = _
    rw [TensorProduct.zero_tmul, zero_add]
  rw [hdiff] at hx
  let eAssoc := TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal
  have h1 : ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul x) = 0 := by
    have := congrArg eAssoc hx
    rw [LinearEquiv.apply_symm_apply, eAssoc.map_zero] at this
    exact this
  let eLid := TensorProduct.lid (ZMod 2) (TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal)
  have h2 := congrArg eLid h1
  rw [TensorProduct.lid_tmul, one_smul, eLid.map_zero] at h2
  exact h2

private theorem lift_span_xiOnePowTwo_to_hClass {x : milnorAugIdeal}
    (hx_span : x ∈ Submodule.span (ZMod 2) (Set.range xiOnePowTwo)) :
    ∃ z : LinearMap.ker (cobarDiff 1),
      z.1 = ((1 : ZMod 2) ⊗ₜ[ZMod 2] x : CobarTerm 1) ∧
        toCobarClass 1 z ∈ Submodule.span (ZMod 2) (Set.range hClass) := by
  induction hx_span using Submodule.span_induction with
  | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      let z : LinearMap.ker (cobarDiff 1) :=
        ⟨((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 1), by
          change (((cobarDiff 0 (1 : ZMod 2)) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2) +
            ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
              ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo i)) : CobarTerm 2)) = 0
          rw [milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero,
            add_zero]
          change (0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiOnePowTwo i = 0
          exact TensorProduct.zero_tmul _ _⟩
      exact ⟨z, rfl, Submodule.subset_span ⟨i, rfl⟩⟩
  | zero =>
      refine ⟨0, ?_, ?_⟩
      · change (0 : CobarTerm 1) = (1 : ZMod 2) ⊗ₜ[ZMod 2] (0 : milnorAugIdeal)
        rw [TensorProduct.tmul_zero]
      · rw [map_zero]
        exact Submodule.zero_mem _
  | add y₁ y₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨z₁, hz₁, hm₁⟩
      rcases ih₂ with ⟨z₂, hz₂, hm₂⟩
      refine ⟨z₁ + z₂, ?_, ?_⟩
      · change z₁.1 + z₂.1 = (1 : ZMod 2) ⊗ₜ[ZMod 2] (y₁ + y₂)
        rw [hz₁, hz₂, TensorProduct.tmul_add]
      · rw [map_add]
        exact Submodule.add_mem _ hm₁ hm₂
  | smul c y _ ih =>
      rcases ih with ⟨z, hz, hm⟩
      refine ⟨c • z, ?_, ?_⟩
      · change c • z.1 = (1 : ZMod 2) ⊗ₜ[ZMod 2] (c • y)
        rw [hz, TensorProduct.tmul_smul]
      · rw [map_smul]
        exact Submodule.smul_mem _ c hm

private theorem span_hClass_eq_top :
    Submodule.span (ZMod 2) (Set.range hClass) = ⊤ := by
  rw [eq_top_iff]
  intro q _
  rcases Submodule.Quotient.mk_surjective _ q with ⟨w, rfl⟩
  let x : milnorAugIdeal := (TensorProduct.lid (ZMod 2) milnorAugIdeal) w.1
  have hw_eq : ((1 : ZMod 2) ⊗ₜ[ZMod 2] x : CobarTerm 1) = w.1 := by
    change (TensorProduct.lid (ZMod 2) milnorAugIdeal).symm
      ((TensorProduct.lid (ZMod 2) milnorAugIdeal) w.1) = w.1
    exact LinearEquiv.symm_apply_apply _ w.1
  have hx_diff : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] x : CobarTerm 1) = 0 := by
    rw [hw_eq]
    exact w.2
  have hx_span : x ∈ Submodule.span (ZMod 2) (Set.range xiOnePowTwo) :=
    ker_milnorBarComul_mem_span x (milnorBarComul_eq_zero_of_cobarDiff1 x hx_diff)
  rcases lift_span_xiOnePowTwo_to_hClass hx_span with ⟨z, hz, hmem⟩
  have hzw : z = w := Subtype.ext (hz.trans hw_eq)
  rw [← hzw]
  exact hmem

/-- Adams (1960), Theorem 2.5.1(1): `{h_i}` (`i = 0, 1, 2, ...`) is a `ℤ₂`-basis of `H¹(A)`. -/
theorem theorem_2_5_1_part1 :
    LinearIndependent (ZMod 2) hClass ∧
    Submodule.span (ZMod 2) (Set.range hClass) = ⊤ :=
  ⟨linearIndependent_hClass, span_hClass_eq_top⟩

end HopfInvariantOne.Impl.ExtCobar.Part1
