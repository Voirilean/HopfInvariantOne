import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Specs.SubCobarStepQn
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum

/-!
# Variable-Degree Coefficient Extraction on `F(A_{n+1}*)` (Card `M2E5C2`)

Provides the `ZMod 2`-linear functionals `comulCoeff` and `tensorCoeff`, the
`ξ_{n+1}`-degree filtration `mDegLe` on `MilnorDual ⊗ MilnorDual`, and the
leading-degree formula for `milnorComul` on `milnorSubalg (n + 1)`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H1H2Indep

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams
open HopfInvariantOne.Specs.SubCobarStepQn

/-! ### Basic `ZMod 2` polynomial helper & Lucas-style odd binomial coefficient -/

private lemma poly_add_self (P : Polynomial (ZMod 2)) : P + P = 0 := by
  ext k
  rw [Polynomial.coeff_add, Polynomial.coeff_zero, CharTwo.add_self_eq_zero]

private lemma choose_two_mul_zmod2 (n k : ℕ) :
    (Nat.choose (2 * n) (2 * k) : ZMod 2) = (Nat.choose n k : ZMod 2) := by
  have hsq : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ 2) = Polynomial.X ^ 2 + 1 := by
    have hX : (Polynomial.X : Polynomial (ZMod 2)) + Polynomial.X = 0 := poly_add_self _
    calc (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ 2
        = Polynomial.X ^ 2 + (Polynomial.X + Polynomial.X) + 1 := by ring
      _ = Polynomial.X ^ 2 + 1 := by rw [hX, add_zero]
  have hpow : (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 * n) =
      (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)) ^ n := by
    rw [pow_mul, hsq]
  have hcoeff : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 * n)).coeff (2 * k) =
      ((Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)) ^ n).coeff (2 * k) :=
    congrArg (fun P : Polynomial (ZMod 2) => P.coeff (2 * k)) hpow
  have hL : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 * n)).coeff (2 * k) =
      (Nat.choose (2 * n) (2 * k) : ZMod 2) := by
    rw [add_pow]
    simp only [one_pow, mul_one, Polynomial.finset_sum_coeff, Polynomial.coeff_mul_natCast,
      Polynomial.coeff_X_pow]
    by_cases hk : 2 * k ≤ 2 * n
    · rw [Finset.sum_eq_single (2 * k)]
      · simp
      · intro r _ hr
        simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk), Nat.cast_zero]
      apply Finset.sum_eq_zero
      intro r hr
      have hrlt : r < 2 * n + 1 := Finset.mem_range.mp hr
      have hne : 2 * k ≠ r := by omega
      simp [hne]
  have hR : ((Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)) ^ n).coeff (2 * k) =
      (Nat.choose n k : ZMod 2) := by
    rw [add_pow]
    simp only [one_pow, mul_one, ← pow_mul, Polynomial.finset_sum_coeff,
      Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
    by_cases hk : k ≤ n
    · rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hr
        have hne : 2 * k ≠ 2 * r := by omega
        simp [hne]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk), Nat.cast_zero]
      apply Finset.sum_eq_zero
      intro r hr
      have hrlt : r < n + 1 := Finset.mem_range.mp hr
      have hne : 2 * k ≠ 2 * r := by omega
      simp [hne]
  rw [hL, hR] at hcoeff
  exact hcoeff

lemma exists_odd_choose_of_not_pow_two :
    ∀ d : ℕ, 1 ≤ d → (¬ ∃ k : ℕ, d = 2 ^ k) →
      ∃ a : ℕ, 0 < a ∧ a < d ∧ (Nat.choose d a : ZMod 2) = 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hnot
    by_cases heven : d % 2 = 0
    · let d' := d / 2
      have hd_eq : d = 2 * d' := by omega
      have hd'_pos : 1 ≤ d' := by omega
      have hd'_lt : d' < d := by omega
      have hnot' : ¬ ∃ k : ℕ, d' = 2 ^ k := by
        rintro ⟨k, hk⟩
        apply hnot
        exact ⟨k + 1, by rw [hd_eq, hk, pow_succ, mul_comm]⟩
      rcases ih d' hd'_lt hd'_pos hnot' with ⟨a', ha'0, ha'lt, hch⟩
      refine ⟨2 * a', by omega, by omega, ?_⟩
      rw [hd_eq, choose_two_mul_zmod2, hch]
    · have hd1 : d ≠ 1 := by
        intro h1; exact hnot ⟨0, by simp [h1]⟩
      refine ⟨1, by omega, by omega, ?_⟩
      rw [Nat.choose_one_right]
      have hmod : d % 2 = 1 := by omega
      have hcast : (d : ZMod 2) = ((d % 2 : ℕ) : ZMod 2) := by
        rw [← ZMod.natCast_mod d 2]
      rw [hcast, hmod]
      rfl

/-! ### Characterizations of `milnorSubalg n` and `subCobar1 n` -/

lemma mem_milnorSubalg_iff (n : ℕ) (p : MilnorDual) :
    p ∈ milnorSubalg n ↔ ∀ s ∈ p.support, ∀ k : ℕ+, n < (k : ℕ) → s k = 0 := by
  constructor
  · intro hp
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨i, hi1, hin, rfl⟩ s hs k hk
      rw [xi_pos (by omega), MvPolynomial.support_X, Finset.mem_singleton] at hs
      subst hs
      have hne : (⟨i, by omega⟩ : ℕ+) ≠ k := by
        intro h; have := congrArg PNat.val h; dsimp at this; omega
      exact Finsupp.single_eq_of_ne hne
    · intro r s hs k _
      rw [MvPolynomial.mem_support_iff] at hs
      change MvPolynomial.coeff s (MvPolynomial.C r) ≠ 0 at hs
      rw [MvPolynomial.coeff_C] at hs
      split_ifs at hs with h0
      · subst h0; simp
      · exact absurd rfl hs
    · intro x y _ _ ihx ihy s hs k hk
      rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hx | hy
      · exact ihx s hx k hk
      · exact ihy s hy k hk
    · intro x y _ _ ihx ihy s hs k hk
      rcases Finset.mem_add.mp (MvPolynomial.support_mul x y hs) with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
      simp [ihx s₁ hs₁ k hk, ihy s₂ hs₂ k hk]
  · intro h
    rw [p.as_sum]
    refine Subalgebra.sum_mem _ fun s hs => ?_
    rw [MvPolynomial.monomial_eq]
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
    refine Subalgebra.prod_mem _ fun k hk => ?_
    refine Subalgebra.pow_mem _ ?_ _
    have hsk : s k ≠ 0 := Finsupp.mem_support_iff.mp hk
    have hkle : (k : ℕ) ≤ n := by
      by_contra hgt
      exact hsk (h s hs k (Nat.lt_of_not_ge hgt))
    have hxi : MvPolynomial.X k = xi (k : ℕ) := (xi_pos k.pos).symm
    rw [hxi]
    exact Algebra.subset_adjoin ⟨(k : ℕ), k.pos, hkle, rfl⟩

lemma subCobar1_mem_iff (n : ℕ) (z : CobarTerm 1) :
    z ∈ subCobar1 n ↔ (TensorProduct.lid (ZMod 2) milnorAugIdeal z).1 ∈ milnorSubalg n := by
  constructor
  · intro hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨a, ha, rfl⟩
      simpa using ha
    · rw [LinearEquiv.map_zero]
      exact Subalgebra.zero_mem _
    · intro x y _ _ ihx ihy
      rw [LinearEquiv.map_add]
      exact Subalgebra.add_mem _ ihx ihy
    · intro r x _ ihx
      rw [LinearEquiv.map_smul]
      exact Subalgebra.smul_mem _ ihx r
  · intro hz
    have hzeq : z = ((1 : ZMod 2) ⊗ₜ[ZMod 2] TensorProduct.lid (ZMod 2) milnorAugIdeal z : CobarTerm 1) := by
      apply (TensorProduct.lid (ZMod 2) milnorAugIdeal).injective
      simp
    rw [hzeq]
    exact Submodule.subset_span ⟨TensorProduct.lid (ZMod 2) milnorAugIdeal z, hz, rfl⟩

lemma cobarTerm1_eq_one_tmul (z : CobarTerm 1) :
    z = ((1 : ZMod 2) ⊗ₜ[ZMod 2] TensorProduct.lid (ZMod 2) milnorAugIdeal z : CobarTerm 1) := by
  apply (TensorProduct.lid (ZMod 2) milnorAugIdeal).injective
  simp

/-! ### Coefficient functionals `comulCoeff` and `tensorCoeff` -/

noncomputable def comulCoeff (s₁ s₂ : ℕ+ →₀ ℕ) :
    TensorProduct (ZMod 2) MilnorDual MilnorDual →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun x y => MvPolynomial.coeff s₁ x * MvPolynomial.coeff s₂ y)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp; ring))

@[simp]
lemma comulCoeff_tmul (s₁ s₂ : ℕ+ →₀ ℕ) (x y : MilnorDual) :
    comulCoeff s₁ s₂ (x ⊗ₜ[ZMod 2] y) = MvPolynomial.coeff s₁ x * MvPolynomial.coeff s₂ y := rfl

noncomputable def tensorCoeff (s₁ s₂ : ℕ+ →₀ ℕ) : CobarTerm 2 →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2)
      (fun u b =>
        MvPolynomial.coeff s₁ (TensorProduct.lid (ZMod 2) milnorAugIdeal u).1 *
        MvPolynomial.coeff s₂ b.1)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp; ring))

@[simp]
lemma tensorCoeff_tmul (s₁ s₂ : ℕ+ →₀ ℕ) (a b : milnorAugIdeal) :
    tensorCoeff s₁ s₂ ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2)) =
      MvPolynomial.coeff s₁ a.1 * MvPolynomial.coeff s₂ b.1 := by
  rw [tensorCoeff, TensorProduct.lift.tmul]
  simp

lemma coeff_augProj_of_ne_zero {s : ℕ+ →₀ ℕ} (hs : s ≠ 0) (p : MilnorDual) :
    MvPolynomial.coeff s (augProj p).1 = MvPolynomial.coeff s p := by
  change MvPolynomial.coeff s (p - MvPolynomial.C (milnorCounit p)) = MvPolynomial.coeff s p
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_neg hs.symm, sub_zero]

lemma tensorCoeff_cobarDiff1 {s₁ s₂ : ℕ+ →₀ ℕ} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (a : milnorAugIdeal) :
    tensorCoeff s₁ s₂ (cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1)) =
      comulCoeff s₁ s₂ (milnorComul a.1) := by
  change tensorCoeff s₁ s₂
      (((0 : CobarTerm 1) ⊗ₜ[ZMod 2] a : CobarTerm 2) +
        ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2]
            ((TensorProduct.map augProj augProj) (milnorComul a.1))) : CobarTerm 2)) = _
  rw [TensorProduct.zero_tmul, zero_add]
  generalize milnorComul a.1 = u
  induction u using TensorProduct.induction_on with
  | zero =>
      rw [map_zero, TensorProduct.tmul_zero, LinearEquiv.map_zero, map_zero, map_zero]
  | tmul x y =>
      rw [TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul, tensorCoeff_tmul,
        comulCoeff_tmul, coeff_augProj_of_ne_zero hs₁, coeff_augProj_of_ne_zero hs₂]
  | add u₁ u₂ ih₁ ih₂ =>
      rw [map_add, TensorProduct.tmul_add, LinearEquiv.map_add, map_add, map_add, ih₁, ih₂]

lemma coeff_zero_eq_milnorCounit (p : MilnorDual) :
    MvPolynomial.coeff 0 p = milnorCounit p := by
  rw [p.as_sum, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MvPolynomial.coeff_monomial, MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  simp only [milnorCounit, AlgHom.commutes, Algebra.id.map_eq_id, RingHom.id_apply]
  by_cases hs : s = 0
  · subst hs; simp
  · rw [if_neg hs]
    obtain ⟨k, hk⟩ : ∃ k, s k ≠ 0 := by
      by_contra hall; push_neg at hall
      exact hs (Finsupp.ext hall)
    have hmem : k ∈ s.support := Finsupp.mem_support_iff.mpr hk
    have hzero : ∏ i ∈ s.support,
        (MvPolynomial.aeval (fun _ : ℕ+ => (0 : ZMod 2)) ((MvPolynomial.X (R := ZMod 2) i) ^ s i)) = 0 := by
      refine Finset.prod_eq_zero hmem ?_
      simp [zero_pow hk]
    rw [hzero, mul_zero]

lemma comulCoeff_zero_right (t : ℕ+ →₀ ℕ) (p : MilnorDual) :
    comulCoeff t 0 (milnorComul p) = MvPolynomial.coeff t p := by
  let collapse : TensorProduct (ZMod 2) MilnorDual MilnorDual →ₐ[ZMod 2] MilnorDual :=
    Algebra.TensorProduct.lift (AlgHom.id (ZMod 2) MilnorDual)
      ((Algebra.ofId (ZMod 2) MilnorDual).comp milnorCounit)
      (fun _ _ => Commute.all _ _)
  have hcounit : collapse.comp milnorComul = AlgHom.id (ZMod 2) MilnorDual := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, AlgHom.id_apply, milnorComul, MvPolynomial.aeval_X, map_sum,
      collapse, Algebra.TensorProduct.lift_tmul, AlgHom.toLinearMap_apply]
    rw [Finset.sum_eq_single 0]
    · simp [xi_zero, xi_pos k.pos]
      rfl
    · intro r _ hr
      rw [xi_pos (Nat.pos_of_ne_zero hr), milnorCounit_xi_pos, map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  have hp : collapse (milnorComul p) = p := AlgHom.congr_fun hcounit p
  have haux : ∀ u : TensorProduct (ZMod 2) MilnorDual MilnorDual,
      comulCoeff t 0 u = MvPolynomial.coeff t (collapse u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
        simp only [comulCoeff_tmul, collapse, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
          AlgHom.comp_apply, Algebra.ofId_apply, coeff_zero_eq_milnorCounit]
        change MvPolynomial.coeff t x * milnorCounit y =
          MvPolynomial.coeff t (x * MvPolynomial.C (milnorCounit y))
        rw [mul_comm x, MvPolynomial.coeff_C_mul, mul_comm]
    | add u₁ u₂ ih₁ ih₂ =>
        simp only [map_add, MvPolynomial.coeff_add, ih₁, ih₂]
  rw [haux, hp]

/-! ### The `ξ_{n+1}`-degree filtration `mDegLe` on `MilnorDual ⊗ MilnorDual` -/

noncomputable def mDegLe (m : ℕ+) (k : ℕ) :
    Submodule (ZMod 2) (TensorProduct (ZMod 2) MilnorDual MilnorDual) :=
  Submodule.span (ZMod 2)
    { u | ∃ s₁ s₂ : ℕ+ →₀ ℕ, s₁ m + s₂ m ≤ k ∧
        u = MvPolynomial.monomial s₁ (1 : ZMod 2) ⊗ₜ[ZMod 2] MvPolynomial.monomial s₂ (1 : ZMod 2) }

lemma mDegLe_mono {m : ℕ+} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : mDegLe m k₁ ≤ mDegLe m k₂ := by
  refine Submodule.span_mono ?_
  rintro _ ⟨s₁, s₂, hle, rfl⟩
  exact ⟨s₁, s₂, le_trans hle h, rfl⟩

lemma comulCoeff_eq_zero_of_mem_mDegLe {m : ℕ+} {k : ℕ}
    {u : TensorProduct (ZMod 2) MilnorDual MilnorDual} (hu : u ∈ mDegLe m k)
    {s₁ s₂ : ℕ+ →₀ ℕ} (hgt : k < s₁ m + s₂ m) :
    comulCoeff s₁ s₂ u = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨a, b, hle, rfl⟩
    simp only [comulCoeff_tmul, MvPolynomial.coeff_monomial]
    by_cases ha : a = s₁
    · subst ha
      have hb : b ≠ s₂ := by intro hb; subst hb; omega
      simp [hb]
    · simp [ha]
  · simp
  · intro x y _ _ ihx ihy; simp [ihx, ihy]
  · intro r x _ ihx; simp [ihx]

lemma mDegLe_mul {m : ℕ+} {k₁ k₂ : ℕ}
    {u v : TensorProduct (ZMod 2) MilnorDual MilnorDual}
    (hu : u ∈ mDegLe m k₁) (hv : v ∈ mDegLe m k₂) :
    u * v ∈ mDegLe m (k₁ + k₂) := by
  refine Submodule.span_induction (p := fun x _ => x * v ∈ mDegLe m (k₁ + k₂)) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨a₁, b₁, h₁, rfl⟩
    refine Submodule.span_induction
      (p := fun y _ => (MvPolynomial.monomial a₁ 1 ⊗ₜ[ZMod 2] MvPolynomial.monomial b₁ 1) * y ∈ mDegLe m (k₁ + k₂))
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨a₂, b₂, h₂, rfl⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
        one_mul]
      refine Submodule.subset_span ⟨a₁ + a₂, b₁ + b₂, ?_, rfl⟩
      simp only [Finsupp.add_apply]
      omega
    · simp [Submodule.zero_mem]
    · intro y₁ y₂ _ _ ih₁ ih₂
      rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    · intro r y _ ih
      rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
  · simp [Submodule.zero_mem]
  · intro x₁ x₂ _ _ ih₁ ih₂
    rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  · intro r x _ ih
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih

lemma one_mem_mDegLe (m : ℕ+) (k : ℕ) :
    (1 : TensorProduct (ZMod 2) MilnorDual MilnorDual) ∈ mDegLe m k := by
  rw [Algebra.TensorProduct.one_def]
  have h1 : (1 : MilnorDual) = MvPolynomial.monomial 0 (1 : ZMod 2) := rfl
  rw [h1]
  exact Submodule.subset_span ⟨0, 0, by simp, rfl⟩

lemma mDegLe_pow {m : ℕ+} {k : ℕ}
    {u : TensorProduct (ZMod 2) MilnorDual MilnorDual} (hu : u ∈ mDegLe m k) :
    ∀ r : ℕ, u ^ r ∈ mDegLe m (k * r)
  | 0 => by simpa using one_mem_mDegLe m 0
  | r + 1 => by
      rw [pow_succ, Nat.mul_succ]
      exact mDegLe_mul (mDegLe_pow hu r) hu

lemma tmul_mem_mDegLe_zero {m : ℕ+} {x y : MilnorDual}
    (hx : ∀ s ∈ x.support, s m = 0) (hy : ∀ s ∈ y.support, s m = 0) :
    x ⊗ₜ[ZMod 2] y ∈ mDegLe m 0 := by
  rw [x.as_sum, y.as_sum, TensorProduct.sum_tmul]
  refine Submodule.sum_mem _ fun s₁ hs₁ => ?_
  rw [TensorProduct.tmul_sum]
  refine Submodule.sum_mem _ fun s₂ hs₂ => ?_
  have h1 : MvPolynomial.monomial s₁ (MvPolynomial.coeff s₁ x) =
      MvPolynomial.coeff s₁ x • MvPolynomial.monomial s₁ (1 : ZMod 2) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have h2 : MvPolynomial.monomial s₂ (MvPolynomial.coeff s₂ y) =
      MvPolynomial.coeff s₂ y • MvPolynomial.monomial s₂ (1 : ZMod 2) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h1, h2, TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨s₁, s₂, by simp [hx s₁ hs₁, hy s₂ hs₂], rfl⟩

lemma milnorComul_mem_mDegLe_zero (n : ℕ) {q : MilnorDual} (hq : q ∈ milnorSubalg n) :
    milnorComul q ∈ mDegLe ⟨n + 1, Nat.succ_pos n⟩ 0 := by
  have hxi_sub : ∀ i : ℕ, i ≤ n → xi i ∈ milnorSubalg n := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; exact Subalgebra.one_mem _
    · exact Algebra.subset_adjoin ⟨i, Nat.pos_of_ne_zero hi0, hi, rfl⟩
  refine Algebra.adjoin_induction
    (p := fun q _ => milnorComul q ∈ mDegLe ⟨n + 1, Nat.succ_pos n⟩ 0) ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨i, hi1, hin, rfl⟩
    rw [xi_pos (by omega)]
    simp only [milnorComul, MvPolynomial.aeval_X, PNat.mk_coe]
    refine Submodule.sum_mem _ fun r hr => ?_
    have hrle : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    refine tmul_mem_mDegLe_zero ?_ ?_
    · exact fun s hs => (mem_milnorSubalg_iff n _).mp
        (Subalgebra.pow_mem _ (hxi_sub (i - r) (by omega)) _) s hs ⟨n + 1, Nat.succ_pos n⟩
        (by show n < n + 1; omega)
    · exact fun s hs => (mem_milnorSubalg_iff n _).mp
        (hxi_sub r (by omega)) s hs ⟨n + 1, Nat.succ_pos n⟩
        (by show n < n + 1; omega)
  · intro r
    rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
    refine tmul_mem_mDegLe_zero ?_ ?_
    · intro s hs
      rw [MvPolynomial.mem_support_iff] at hs
      change MvPolynomial.coeff s (MvPolynomial.C r) ≠ 0 at hs
      rw [MvPolynomial.coeff_C] at hs
      split_ifs at hs with h0
      · subst h0; simp
      · exact absurd rfl hs
    · intro s hs
      have h1 : (1 : MilnorDual) = MvPolynomial.C 1 := rfl
      rw [h1, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hs
      split_ifs at hs with h0
      · subst h0; simp
      · exact absurd rfl hs
  · intro x y _ _ ihx ihy
    rw [map_add]; exact Submodule.add_mem _ ihx ihy
  · intro x y _ _ ihx ihy
    rw [map_mul]
    have hmul : milnorComul x * milnorComul y ∈ mDegLe ⟨n + 1, Nat.succ_pos n⟩ (0 + 0) :=
      mDegLe_mul ihx ihy
    exact mDegLe_mono (by omega : 0 + 0 ≤ 0) hmul

lemma milnorComul_X_succ_decomp (n : ℕ) :
    let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    ∃ Δ : TensorProduct (ZMod 2) MilnorDual MilnorDual,
      Δ ∈ mDegLe m 0 ∧
      milnorComul (MvPolynomial.X m) =
        (MvPolynomial.X m ⊗ₜ[ZMod 2] (1 : MilnorDual) +
          (1 : MilnorDual) ⊗ₜ[ZMod 2] MvPolynomial.X m) + Δ := by
  intro m
  let Δ : TensorProduct (ZMod 2) MilnorDual MilnorDual :=
    ∑ r ∈ Finset.Icc 1 n, (xi (n + 1 - r) ^ (2 ^ r)) ⊗ₜ[ZMod 2] xi r
  refine ⟨Δ, ?_, ?_⟩
  · have hxi_sub : ∀ i : ℕ, i ≤ n → xi i ∈ milnorSubalg n := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; exact Subalgebra.one_mem _
      · exact Algebra.subset_adjoin ⟨i, Nat.pos_of_ne_zero hi0, hi, rfl⟩
    refine Submodule.sum_mem _ fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrn : r ≤ n := (Finset.mem_Icc.mp hr).2
    refine tmul_mem_mDegLe_zero ?_ ?_
    · exact fun s hs => (mem_milnorSubalg_iff n _).mp
        (Subalgebra.pow_mem _ (hxi_sub (n + 1 - r) (by omega)) _) s hs m (by show n < n + 1; omega)
    · exact fun s hs => (mem_milnorSubalg_iff n _).mp
        (hxi_sub r hrn) s hs m (by show n < n + 1; omega)
  · simp only [milnorComul, MvPolynomial.aeval_X, m, PNat.mk_coe]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have h0 : (xi (n + 1 - 0) ^ (2 ^ 0)) ⊗ₜ[ZMod 2] xi 0 =
        MvPolynomial.X (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) ⊗ₜ[ZMod 2] (1 : MilnorDual) := by
      simp [xi_zero, xi_pos (Nat.succ_pos n)]
    have htop : (xi (n + 1 - (n + 1)) ^ (2 ^ (n + 1))) ⊗ₜ[ZMod 2] xi (n + 1) =
        (1 : MilnorDual) ⊗ₜ[ZMod 2] MvPolynomial.X (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) := by
      simp [xi_zero, xi_pos (Nat.succ_pos n)]
    have hmid : (∑ k ∈ Finset.range n, (xi (n + 1 - (k + 1)) ^ (2 ^ (k + 1))) ⊗ₜ[ZMod 2] xi (k + 1)) = Δ := by
      dsimp only [Δ]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; dsimp; omega
      · intro k₁ _ k₂ _ h; dsimp at h; omega
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact ⟨r - 1, Finset.mem_range.mpr (by omega), by dsimp; omega⟩
      · intro k _; rfl
    rw [h0, htop, hmid]
    abel

/-! ### Leading `ξ_{n+1}`-degree decomposition and `comulCoeff` top-degree formula -/

noncomputable def degM (m : ℕ+) (p : MilnorDual) : ℕ :=
  p.support.sup (fun s => s m)

noncomputable def pTop (m : ℕ+) (d : ℕ) (p : MilnorDual) : MilnorDual :=
  ∑ s ∈ p.support.filter (fun s => s m = d),
    MvPolynomial.monomial (s.erase m) (MvPolynomial.coeff s p)

noncomputable def pLow (m : ℕ+) (d : ℕ) (p : MilnorDual) : MilnorDual :=
  ∑ s ∈ p.support.filter (fun s => s m ≠ d),
    MvPolynomial.monomial s (MvPolynomial.coeff s p)

lemma degM_le_iff (m : ℕ+) (p : MilnorDual) (k : ℕ) :
    degM m p ≤ k ↔ ∀ s ∈ p.support, s m ≤ k :=
  Finset.sup_le_iff

lemma pTop_add_pLow (m : ℕ+) (d : ℕ) (p : MilnorDual) :
    p = pTop m d p * (MvPolynomial.X m) ^ d + pLow m d p := by
  conv_lhs => rw [p.as_sum]
  rw [← Finset.sum_filter_add_sum_filter_not p.support (fun s => s m = d)]
  congr 1
  rw [pTop, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsm : s m = d := (Finset.mem_filter.mp hs).2
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
  have hs_eq : s = s.erase m + Finsupp.single m d := by
    ext k
    by_cases hkm : k = m
    · subst hkm; simp [hsm]
    · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
  rw [← hs_eq]

lemma pTop_mem_milnorSubalg (n d : ℕ) {p : MilnorDual} (hp : p ∈ milnorSubalg (n + 1)) :
    pTop ⟨n + 1, Nat.succ_pos n⟩ d p ∈ milnorSubalg n := by
  let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  rw [mem_milnorSubalg_iff]
  intro t ht k hk
  rw [pTop, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at ht
  obtain ⟨s, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  rw [MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with hts
  · subst hts
    by_cases hkm : k = m
    · subst hkm; exact Finsupp.erase_same
    · rw [Finsupp.erase_ne hkm]
      have hgt : n + 1 < (k : ℕ) := by
        have hne_val : (k : ℕ) ≠ n + 1 := fun h => hkm (PNat.eq h)
        omega
      exact (mem_milnorSubalg_iff (n + 1) p).mp hp s (Finset.mem_filter.mp hs).1 k hgt
  · exact absurd rfl hne

lemma pTop_ne_zero_of_degM_pos (m : ℕ+) {p : MilnorDual} (hd : 1 ≤ degM m p) :
    pTop m (degM m p) p ≠ 0 := by
  have hne : p.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [degM, hemp] at hd
  obtain ⟨s, hs, hsm⟩ := Finset.exists_mem_eq_sup p.support hne (fun s => s m)
  intro hzero
  have hcoeff : MvPolynomial.coeff (s.erase m) (pTop m (degM m p) p) = 0 := by
    rw [hzero, MvPolynomial.coeff_zero]
  rw [pTop, MvPolynomial.coeff_sum] at hcoeff
  rw [Finset.sum_eq_single s] at hcoeff
  · simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hcoeff
    exact (MvPolynomial.mem_support_iff.mp hs) hcoeff
  · intro s' hs' hss'
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    apply hss'
    ext k
    by_cases hkm : k = m
    · rw [hkm]
      have hs'm : s' m = degM m p := (Finset.mem_filter.mp hs').2
      exact hs'm.trans hsm
    · have := congrArg (fun f : ℕ+ →₀ ℕ => f k) heq
      simpa [Finsupp.erase_ne hkm] using this
  · intro hnot
    exact absurd (Finset.mem_filter.mpr ⟨hs, hsm.symm⟩) hnot

lemma pLow_support_lt (m : ℕ+) (p : MilnorDual) :
    ∀ s ∈ (pLow m (degM m p) p).support, s m < degM m p := by
  intro s hs
  rw [pLow, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hs
  obtain ⟨s', hs', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with hss'
  · subst hss'
    have hmem : s' ∈ p.support := (Finset.mem_filter.mp hs').1
    have hneq : s' m ≠ degM m p := (Finset.mem_filter.mp hs').2
    have hle : s' m ≤ degM m p := (degM_le_iff m p (degM m p)).mp le_rfl s' hmem
    omega
  · exact absurd rfl hne

lemma milnorComul_mem_mDegLe_of_support (n k : ℕ) {p : MilnorDual}
    (hp : p ∈ milnorSubalg (n + 1)) (hk : ∀ s ∈ p.support, s ⟨n + 1, Nat.succ_pos n⟩ ≤ k) :
    milnorComul p ∈ mDegLe ⟨n + 1, Nat.succ_pos n⟩ k := by
  let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hsm : s m ≤ k := hk s hs
  have hmon : MvPolynomial.monomial s (MvPolynomial.coeff s p) =
      MvPolynomial.monomial (s.erase m) (MvPolynomial.coeff s p) * (MvPolynomial.X m) ^ (s m) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
    have hs_eq : s = s.erase m + Finsupp.single m (s m) := by
      ext j
      by_cases hjm : j = m
      · subst hjm; simp
      · simp [Finsupp.erase_ne hjm, Finsupp.single_eq_of_ne (Ne.symm hjm)]
    rw [← hs_eq]
  rw [hmon, map_mul, map_pow]
  have hq : MvPolynomial.monomial (s.erase m) (MvPolynomial.coeff s p) ∈ milnorSubalg n := by
    rw [mem_milnorSubalg_iff]
    intro t ht j hj
    have ht_eq : t = s.erase m := by
      have := MvPolynomial.support_monomial_subset ht
      simpa using this
    subst ht_eq
    by_cases hjm : j = m
    · subst hjm; exact Finsupp.erase_same
    · rw [Finsupp.erase_ne hjm]
      have hgt : n + 1 < (j : ℕ) := by
        have : (j : ℕ) ≠ n + 1 := fun h => hjm (PNat.eq h)
        omega
      exact (mem_milnorSubalg_iff (n + 1) p).mp hp s hs j hgt
  have h1 : milnorComul (MvPolynomial.monomial (s.erase m) (MvPolynomial.coeff s p)) ∈ mDegLe m 0 :=
    milnorComul_mem_mDegLe_zero n hq
  rcases milnorComul_X_succ_decomp n with ⟨Δ, hΔ, hX⟩
  have hX1 : milnorComul (MvPolynomial.X m) ∈ mDegLe m 1 := by
    rw [hX]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (mDegLe_mono (Nat.zero_le 1) hΔ)
    · have hL : MvPolynomial.X m = MvPolynomial.monomial (Finsupp.single m 1) (1 : ZMod 2) := rfl
      have h1' : (1 : MilnorDual) = MvPolynomial.monomial 0 (1 : ZMod 2) := rfl
      rw [hL, h1']
      exact Submodule.subset_span ⟨Finsupp.single m 1, 0, by simp, rfl⟩
    · have hL : MvPolynomial.X m = MvPolynomial.monomial (Finsupp.single m 1) (1 : ZMod 2) := rfl
      have h1' : (1 : MilnorDual) = MvPolynomial.monomial 0 (1 : ZMod 2) := rfl
      rw [hL, h1']
      exact Submodule.subset_span ⟨0, Finsupp.single m 1, by simp, rfl⟩
  have hpow : (milnorComul (MvPolynomial.X m)) ^ (s m) ∈ mDegLe m (1 * s m) :=
    mDegLe_pow hX1 (s m)
  have hmul := mDegLe_mul h1 hpow
  exact mDegLe_mono (by omega) hmul

lemma comulCoeff_mul_X_pow_tmul {m : ℕ+} {u : TensorProduct (ZMod 2) MilnorDual MilnorDual}
    (hu : u ∈ mDegLe m 0) (j l : ℕ) (s₁ s₂ : ℕ+ →₀ ℕ) :
    comulCoeff s₁ s₂ (u * (((MvPolynomial.X m) ^ j) ⊗ₜ[ZMod 2] ((MvPolynomial.X m) ^ l))) =
      if s₁ m = j ∧ s₂ m = l then comulCoeff (s₁.erase m) (s₂.erase m) u else 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨a, b, hab, rfl⟩
    have ha0 : a m = 0 := by omega
    have hb0 : b m = 0 := by omega
    rw [Algebra.TensorProduct.tmul_mul_tmul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
      one_mul, comulCoeff_tmul, comulCoeff_tmul, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have hiff1 : a + Finsupp.single m j = s₁ ↔ s₁ m = j ∧ a = s₁.erase m := by
      constructor
      · intro h; subst h
        refine ⟨by simp [ha0], ?_⟩
        ext k; by_cases hkm : k = m
        · subst hkm; simp [ha0]
        · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
      · rintro ⟨h1, rfl⟩
        ext k; by_cases hkm : k = m
        · subst hkm; simp [h1]
        · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
    have hiff2 : b + Finsupp.single m l = s₂ ↔ s₂ m = l ∧ b = s₂.erase m := by
      constructor
      · intro h; subst h
        refine ⟨by simp [hb0], ?_⟩
        ext k; by_cases hkm : k = m
        · subst hkm; simp [hb0]
        · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
      · rintro ⟨h2, rfl⟩
        ext k; by_cases hkm : k = m
        · subst hkm; simp [h2]
        · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
    by_cases h : s₁ m = j ∧ s₂ m = l
    · rw [if_pos h]
      simp [hiff1, hiff2, h.1, h.2]
    · rw [if_neg h]
      by_cases h1 : s₁ m = j
      · have h2 : s₂ m ≠ l := fun h2 => h ⟨h1, h2⟩
        simp [hiff1, hiff2, h1, h2]
      · simp [hiff1, h1]
  · simp
  · intro x y _ _ ihx ihy
    rw [add_mul, map_add, map_add, ihx, ihy]
    split_ifs <;> simp
  · intro r x _ ihx
    rw [smul_mul_assoc, map_smul, map_smul, ihx]
    split_ifs <;> simp

lemma comulCoeff_top_eq (n : ℕ) {p : MilnorDual} (hp : p ∈ milnorSubalg (n + 1))
    {s₁ s₂ : ℕ+ →₀ ℕ}
    (hdeg : s₁ ⟨n + 1, Nat.succ_pos n⟩ + s₂ ⟨n + 1, Nat.succ_pos n⟩ =
      degM ⟨n + 1, Nat.succ_pos n⟩ p) :
    comulCoeff s₁ s₂ (milnorComul p) =
      (Nat.choose (degM ⟨n + 1, Nat.succ_pos n⟩ p) (s₁ ⟨n + 1, Nat.succ_pos n⟩) : ZMod 2) *
        comulCoeff (s₁.erase ⟨n + 1, Nat.succ_pos n⟩) (s₂.erase ⟨n + 1, Nat.succ_pos n⟩)
          (milnorComul (pTop ⟨n + 1, Nat.succ_pos n⟩ (degM ⟨n + 1, Nat.succ_pos n⟩ p) p)) := by
  let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  let d := degM m p
  have hdeg' : s₁ m + s₂ m = d := hdeg
  have hp_decomp := pTop_add_pLow m d p
  conv_lhs => rw [hp_decomp]
  rw [map_add, map_add]
  have hlow_zero : comulCoeff s₁ s₂ (milnorComul (pLow m d p)) = 0 := by
    by_cases hd0 : d = 0
    · have hpl0 : pLow m d p = 0 := by
        rw [pLow]
        apply Finset.sum_eq_zero
        intro s hs
        have hmem := (Finset.mem_filter.mp hs).1
        have hne := (Finset.mem_filter.mp hs).2
        have hle := (degM_le_iff m p d).mp le_rfl s hmem
        omega
      simp [hpl0]
    · have hlow_mem : pLow m d p ∈ milnorSubalg (n + 1) := by
        rw [mem_milnorSubalg_iff]
        intro s hs k hk
        rw [pLow, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hs
        obtain ⟨s', hs', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
        rw [MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with hss'
        · subst hss'
          exact (mem_milnorSubalg_iff (n + 1) p).mp hp s' (Finset.mem_filter.mp hs').1 k hk
        · exact absurd rfl hne
      have hlow_deg : milnorComul (pLow m d p) ∈ mDegLe m (d - 1) :=
        milnorComul_mem_mDegLe_of_support n (d - 1) hlow_mem (fun s hs => by
          have hlt : s m < d := pLow_support_lt m p s hs
          change s m ≤ d - 1
          omega)
      exact comulCoeff_eq_zero_of_mem_mDegLe hlow_deg (by omega)
  rw [hlow_zero, add_zero, map_mul, map_pow]
  have htop_mem : milnorComul (pTop m d p) ∈ mDegLe m 0 :=
    milnorComul_mem_mDegLe_zero n (pTop_mem_milnorSubalg n d hp)
  rcases milnorComul_X_succ_decomp n with ⟨Δ, hΔ, hX⟩
  let A : TensorProduct (ZMod 2) MilnorDual MilnorDual :=
    MvPolynomial.X m ⊗ₜ[ZMod 2] (1 : MilnorDual) +
    (1 : MilnorDual) ⊗ₜ[ZMod 2] MvPolynomial.X m
  have hA1 : A ∈ mDegLe m 1 := by
    refine Submodule.add_mem _ ?_ ?_
    · have hL : MvPolynomial.X m = MvPolynomial.monomial (Finsupp.single m 1) (1 : ZMod 2) := rfl
      have h1' : (1 : MilnorDual) = MvPolynomial.monomial 0 (1 : ZMod 2) := rfl
      rw [hL, h1']
      exact Submodule.subset_span ⟨Finsupp.single m 1, 0, by simp, rfl⟩
    · have hL : MvPolynomial.X m = MvPolynomial.monomial (Finsupp.single m 1) (1 : ZMod 2) := rfl
      have h1' : (1 : MilnorDual) = MvPolynomial.monomial 0 (1 : ZMod 2) := rfl
      rw [hL, h1']
      exact Submodule.subset_span ⟨0, Finsupp.single m 1, by simp, rfl⟩
  change comulCoeff s₁ s₂ (milnorComul (pTop m d p) * (milnorComul (MvPolynomial.X m)) ^ d) =
    (Nat.choose d (s₁ m) : ZMod 2) *
      comulCoeff (s₁.erase m) (s₂.erase m) (milnorComul (pTop m d p))
  rw [hX, add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, mul_one, mul_add, map_add]
  have hrem_zero :
      comulCoeff s₁ s₂ (milnorComul (pTop m d p) *
        ∑ r ∈ Finset.range d, A ^ r * Δ ^ (d - r) *
          (Nat.choose d r : TensorProduct (ZMod 2) MilnorDual MilnorDual)) = 0 := by
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_eq_zero
    intro r hr
    have hrlt : r < d := Finset.mem_range.mp hr
    have hterm : milnorComul (pTop m d p) * (A ^ r * Δ ^ (d - r) * (Nat.choose d r : _)) ∈ mDegLe m r := by
      have h1 : A ^ r * Δ ^ (d - r) ∈ mDegLe m (1 * r + 0 * (d - r)) :=
        mDegLe_mul (mDegLe_pow hA1 r) (mDegLe_pow hΔ (d - r))
      have h2 : milnorComul (pTop m d p) * (A ^ r * Δ ^ (d - r)) ∈ mDegLe m r := by
        simpa using mDegLe_mul htop_mem h1
      have hnat : ∀ (c : ℕ) (x : TensorProduct (ZMod 2) MilnorDual MilnorDual),
          x ∈ mDegLe m r → x * (c : TensorProduct (ZMod 2) MilnorDual MilnorDual) ∈ mDegLe m r := by
        intro c x hx
        have : x * (c : TensorProduct (ZMod 2) MilnorDual MilnorDual) = (c : ZMod 2) • x := by
          rw [mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
        rw [this]
        exact Submodule.smul_mem _ _ hx
      rw [← mul_assoc]
      exact hnat (Nat.choose d r) _ h2
    exact comulCoeff_eq_zero_of_mem_mDegLe hterm (by omega)
  rw [hrem_zero, zero_add]
  change comulCoeff s₁ s₂ (milnorComul (pTop m d p) *
    (MvPolynomial.X m ⊗ₜ[ZMod 2] (1 : MilnorDual) +
      (1 : MilnorDual) ⊗ₜ[ZMod 2] MvPolynomial.X m) ^ d) = _
  rw [add_pow, Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single (s₁ m)]
  · rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hnat : ∀ (c : ℕ) (x : TensorProduct (ZMod 2) MilnorDual MilnorDual),
        comulCoeff s₁ s₂ (x * (c : TensorProduct (ZMod 2) MilnorDual MilnorDual)) =
          (c : ZMod 2) * comulCoeff s₁ s₂ x := by
      intro c x
      have : x * (c : TensorProduct (ZMod 2) MilnorDual MilnorDual) = (c : ZMod 2) • x := by
        rw [mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
      rw [this, map_smul, smul_eq_mul]
    rw [← mul_assoc, hnat, comulCoeff_mul_X_pow_tmul htop_mem]
    have hs2 : s₂ m = d - s₁ m := by omega
    rw [if_pos ⟨rfl, hs2⟩]
  · intro r _ hne
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hnat : ∀ (c : ℕ) (x : TensorProduct (ZMod 2) MilnorDual MilnorDual),
        comulCoeff s₁ s₂ (x * (c : TensorProduct (ZMod 2) MilnorDual MilnorDual)) =
          (c : ZMod 2) * comulCoeff s₁ s₂ x := by
      intro c x
      have : x * (c : TensorProduct (ZMod 2) MilnorDual MilnorDual) = (c : ZMod 2) • x := by
        rw [mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
      rw [this, map_smul, smul_eq_mul]
    rw [← mul_assoc, hnat, comulCoeff_mul_X_pow_tmul htop_mem]
    rw [if_neg (fun h => hne h.1.symm), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

end HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H1H2Indep
