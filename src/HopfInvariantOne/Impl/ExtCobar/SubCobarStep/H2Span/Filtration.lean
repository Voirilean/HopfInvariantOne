import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H2Span.GradedCobar

/-!
# Filtration Submodules and Top-Degree Compatibility (`M2E5C4`)

Defines the `ξ_{n+1}`-degree filtration submodules `polyDegLe`, `cobar1Le`,
`cobar2Le`, `cobar3Le` and proves that `cobarDiff 1` and `cobarDiff 2` preserve
the filtration with associated graded differentials `grDiff1 n` and `grDiff2 n`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H2Span

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams
open HopfInvariantOne.Specs.SubCobarStepQn

/-- Polynomials in `A_{n+1}*` of `ξ_{n+1}`-degree `≤ D`. -/
noncomputable def polyDegLe (n D : ℕ) : Submodule (ZMod 2) MilnorDual where
  carrier := { p | p ∈ milnorSubalg (n + 1) ∧ ∀ d ∈ p.support, d (vIdx n) ≤ D }
  add_mem' := by
    rintro p q ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
    refine ⟨Subalgebra.add_mem _ hp1 hq1, fun d hd => ?_⟩
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
    · exact hp2 d h
    · exact hq2 d h
  zero_mem' := ⟨Subalgebra.zero_mem _, fun d hd => by simp at hd⟩
  smul_mem' := by
    rintro r p ⟨hp1, hp2⟩
    refine ⟨Subalgebra.smul_mem _ hp1 r, fun d hd => ?_⟩
    exact hp2 d (MvPolynomial.support_smul hd)

lemma polyDegLe_mono {n D₁ D₂ : ℕ} (h : D₁ ≤ D₂) : polyDegLe n D₁ ≤ polyDegLe n D₂ :=
  fun _ ⟨hp1, hp2⟩ => ⟨hp1, fun d hd => le_trans (hp2 d hd) h⟩

lemma polyDegLe_zero_iff (n : ℕ) (p : MilnorDual) :
    p ∈ polyDegLe n 0 ↔ p ∈ milnorSubalg n := by
  constructor
  · rintro ⟨hp1, hp2⟩
    rw [mem_milnorSubalg_iff] at hp1 ⊢
    intro d hd v hv
    have hle := hp1 d hd v hv
    have h0 : d (vIdx n) = 0 := Nat.le_zero.mp (hp2 d hd)
    have hne : v ≠ vIdx n := fun h => hv (by rw [h]; exact h0)
    have hne' : (v : ℕ) ≠ n + 1 := fun h => hne (Subtype.ext h)
    omega
  · intro hp
    rw [mem_milnorSubalg_iff] at hp
    refine ⟨(mem_milnorSubalg_iff (n + 1) p).mpr (fun d hd v hv => le_trans (hp d hd v hv) (Nat.le_succ n)),
      fun d hd => ?_⟩
    by_contra hne
    have hpos : d (vIdx n) ≠ 0 := by omega
    have hle := hp d hd (vIdx n) hpos
    dsimp [vIdx] at hle
    omega

lemma polyDegProj_mem_polyDegLe {n D k : ℕ} {p : MilnorDual} (hp : p ∈ milnorSubalg (n + 1))
    (hk : k ≤ D) : polyDegProj n k p ∈ polyDegLe n D := by
  refine ⟨polyDegProj_mem_milnorSubalg hp, fun d hd => ?_⟩
  rw [MvPolynomial.mem_support_iff, coeff_polyDegProj] at hd
  split_ifs at hd with h
  · omega
  · exact absurd rfl hd

lemma polyDegProj_eq_zero_of_polyDegLe {n D k : ℕ} {p : MilnorDual}
    (hp : p ∈ polyDegLe n D) (hk : D < k) : polyDegProj n k p = 0 := by
  ext d
  rw [coeff_polyDegProj, MvPolynomial.coeff_zero]
  split_ifs with h
  · by_contra hne
    have hle := hp.2 d (MvPolynomial.mem_support_iff.mpr hne)
    omega
  · rfl

lemma polyDegProj_self_of_polyDegLe {n D : ℕ} {p : MilnorDual}
    (hp : p ∈ polyDegLe n D) (h0 : polyDegProj n D p = 0) :
    ∀ d ∈ p.support, d (vIdx n) < D := by
  intro d hd
  have hle := hp.2 d hd
  refine lt_of_le_of_ne hle fun heq => ?_
  have hc := congrArg (MvPolynomial.coeff d) h0
  rw [coeff_polyDegProj, if_pos heq, MvPolynomial.coeff_zero] at hc
  exact MvPolynomial.mem_support_iff.mp hd hc

lemma mul_mem_polyDegLe {n D₁ D₂ : ℕ} {p q : MilnorDual}
    (hp : p ∈ polyDegLe n D₁) (hq : q ∈ polyDegLe n D₂) :
    p * q ∈ polyDegLe n (D₁ + D₂) := by
  refine ⟨Subalgebra.mul_mem _ hp.1 hq.1, fun d hd => ?_⟩
  rcases Finset.mem_add.mp (MvPolynomial.support_mul p q hd) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
  rw [Finsupp.add_apply]
  exact Nat.add_le_add (hp.2 d₁ hd₁) (hq.2 d₂ hd₂)

lemma polyDegProj_mul_top {n D₁ D₂ : ℕ} {p q : MilnorDual}
    (hp : p ∈ polyDegLe n D₁) (hq : q ∈ polyDegLe n D₂) :
    polyDegProj n (D₁ + D₂) (p * q) = polyDegProj n D₁ p * polyDegProj n D₂ q := by
  ext d
  rw [coeff_polyDegProj, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [coeff_polyDegProj, coeff_polyDegProj]
    by_cases h1 : x.1 ∈ p.support
    · by_cases h2 : x.2 ∈ q.support
      · have hle1 := hp.2 x.1 h1
        have hle2 := hq.2 x.2 h2
        have hsum : x.1 (vIdx n) + x.2 (vIdx n) = D₁ + D₂ := by
          rw [← Finsupp.add_apply, hx, hd]
        have heq1 : x.1 (vIdx n) = D₁ := by omega
        have heq2 : x.2 (vIdx n) = D₂ := by omega
        rw [if_pos heq1, if_pos heq2]
      · have h0 := MvPolynomial.not_mem_support_iff.mp h2
        simp [h0]
    · have h0 := MvPolynomial.not_mem_support_iff.mp h1
      simp [h0]
  · symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [coeff_polyDegProj, coeff_polyDegProj]
    split_ifs with h1 h2
    · exfalso; apply hd
      rw [← hx, Finsupp.add_apply, h1, h2]
    · simp
    · simp
    · simp

lemma polyDegProj_mul_pure {n k : ℕ} {a : MilnorDual} (ha : a ∈ milnorSubalg n) (p : MilnorDual) :
    polyDegProj n k (a * p) = a * polyDegProj n k p := by
  have ha0 : a ∈ polyDegLe n 0 := (polyDegLe_zero_iff n a).mpr ha
  ext d
  rw [coeff_polyDegProj, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [coeff_polyDegProj]
    by_cases h1 : x.1 ∈ a.support
    · have hx1 : x.1 (vIdx n) = 0 := Nat.le_zero.mp (ha0.2 x.1 h1)
      have hx2 : x.2 (vIdx n) = k := by
        have : x.1 (vIdx n) + x.2 (vIdx n) = k := by rw [← Finsupp.add_apply, hx, hd]
        omega
      rw [if_pos hx2]
    · simp [MvPolynomial.not_mem_support_iff.mp h1]
  · symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [coeff_polyDegProj]
    by_cases h1 : x.1 ∈ a.support
    · have hx1 : x.1 (vIdx n) = 0 := Nat.le_zero.mp (ha0.2 x.1 h1)
      split_ifs with h2
      · exfalso; apply hd; rw [← hx, Finsupp.add_apply, hx1, h2, zero_add]
      · simp
    · simp [MvPolynomial.not_mem_support_iff.mp h1]

/-- Filtration submodule on `MilnorDual ⊗ MilnorDual` of total `ξ_{n+1}`-degree `≤ D`. -/
noncomputable def tensor2Le (n D : ℕ) :
    Submodule (ZMod 2) (MilnorDual ⊗[ZMod 2] MilnorDual) :=
  Submodule.span (ZMod 2)
    { t | ∃ (p q : ℕ) (a b : MilnorDual), p + q ≤ D ∧
        a ∈ polyDegLe n p ∧ b ∈ polyDegLe n q ∧ t = a ⊗ₜ[ZMod 2] b }

lemma tensor2Le_mono {n D₁ D₂ : ℕ} (h : D₁ ≤ D₂) : tensor2Le n D₁ ≤ tensor2Le n D₂ := by
  refine Submodule.span_le.mpr ?_
  rintro t ⟨p, q, a, b, hpq, ha, hb, rfl⟩
  exact Submodule.subset_span ⟨p, q, a, b, le_trans hpq h, ha, hb, rfl⟩

lemma tensor2Le_mul {n D₁ D₂ : ℕ} {t₁ t₂ : MilnorDual ⊗[ZMod 2] MilnorDual}
    (h1 : t₁ ∈ tensor2Le n D₁) (h2 : t₂ ∈ tensor2Le n D₂) :
    t₁ * t₂ ∈ tensor2Le n (D₁ + D₂) := by
  refine Submodule.span_induction (p := fun x _ => x * t₂ ∈ tensor2Le n (D₁ + D₂)) ?_ ?_ ?_ ?_ h1
  · rintro _ ⟨p₁, q₁, a₁, b₁, hpq₁, ha₁, hb₁, rfl⟩
    refine Submodule.span_induction
      (p := fun y _ => (a₁ ⊗ₜ[ZMod 2] b₁) * y ∈ tensor2Le n (D₁ + D₂)) ?_ ?_ ?_ ?_ h2
    · rintro _ ⟨p₂, q₂, a₂, b₂, hpq₂, ha₂, hb₂, rfl⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact Submodule.subset_span
        ⟨p₁ + p₂, q₁ + q₂, a₁ * a₂, b₁ * b₂, by omega,
          mul_mem_polyDegLe ha₁ ha₂, mul_mem_polyDegLe hb₁ hb₂, rfl⟩
    · simp
    · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
    · intro r x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
  · simp
  · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

lemma tmul_mem_tensor2Le {n D p q : ℕ} {a b : MilnorDual}
    (hpq : p + q ≤ D) (ha : a ∈ polyDegLe n p) (hb : b ∈ polyDegLe n q) :
    a ⊗ₜ[ZMod 2] b ∈ tensor2Le n D :=
  Submodule.subset_span ⟨p, q, a, b, hpq, ha, hb, rfl⟩

lemma tensor2DegProj_tmul (n D : ℕ) (a b : MilnorDual) :
    tensor2DegProj n D (a ⊗ₜ[ZMod 2] b) =
      ∑ p ∈ Finset.range (D + 1),
        polyDegProj n p a ⊗ₜ[ZMod 2] polyDegProj n (D - p) b := by
  simp [tensor2DegProj, LinearMap.sum_apply]

lemma tensor2DegProj_eq_zero_of_lt {n D k : ℕ} {t : MilnorDual ⊗[ZMod 2] MilnorDual}
    (ht : t ∈ tensor2Le n D) (hk : D < k) :
    tensor2DegProj n k t = 0 := by
  refine Submodule.span_induction (p := fun x _ => tensor2DegProj n k x = 0) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨p, q, a, b, hpq, ha, hb, rfl⟩
    rw [tensor2DegProj_tmul]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_range] at hr
    by_cases h1 : p < r
    · rw [polyDegProj_eq_zero_of_polyDegLe ha h1, TensorProduct.zero_tmul]
    · have h2 : q < k - r := by omega
      rw [polyDegProj_eq_zero_of_polyDegLe hb h2, TensorProduct.tmul_zero]
  · simp
  · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
  · intro r x _ hx; rw [map_smul, hx, smul_zero]

lemma tensor2DegProj_tmul_top {n D p q : ℕ} {a b : MilnorDual}
    (hpq : p + q = D) (ha : a ∈ polyDegLe n p) (hb : b ∈ polyDegLe n q) :
    tensor2DegProj n D (a ⊗ₜ[ZMod 2] b) =
      polyDegProj n p a ⊗ₜ[ZMod 2] polyDegProj n q b := by
  rw [tensor2DegProj_tmul]
  rw [Finset.sum_eq_single p]
  · have : D - p = q := by omega
    rw [this]
  · intro r hr hrne
    rw [Finset.mem_range] at hr
    by_cases hlt : p < r
    · rw [polyDegProj_eq_zero_of_polyDegLe ha hlt, TensorProduct.zero_tmul]
    · have hlt2 : q < D - r := by omega
      rw [polyDegProj_eq_zero_of_polyDegLe hb hlt2, TensorProduct.tmul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

lemma tensor2DegProj_mul_top {n D₁ D₂ : ℕ} {t₁ t₂ : MilnorDual ⊗[ZMod 2] MilnorDual}
    (h1 : t₁ ∈ tensor2Le n D₁) (h2 : t₂ ∈ tensor2Le n D₂) :
    tensor2DegProj n (D₁ + D₂) (t₁ * t₂) =
      tensor2DegProj n D₁ t₁ * tensor2DegProj n D₂ t₂ := by
  refine Submodule.span_induction
    (p := fun x _ => tensor2DegProj n (D₁ + D₂) (x * t₂) =
      tensor2DegProj n D₁ x * tensor2DegProj n D₂ t₂) ?_ ?_ ?_ ?_ h1
  · rintro _ ⟨p₁, q₁, a₁, b₁, hpq₁, ha₁, hb₁, rfl⟩
    refine Submodule.span_induction
      (p := fun y _ => tensor2DegProj n (D₁ + D₂) ((a₁ ⊗ₜ[ZMod 2] b₁) * y) =
        tensor2DegProj n D₁ (a₁ ⊗ₜ[ZMod 2] b₁) * tensor2DegProj n D₂ y) ?_ ?_ ?_ ?_ h2
    · rintro _ ⟨p₂, q₂, a₂, b₂, hpq₂, ha₂, hb₂, rfl⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      by_cases hsum : p₁ + q₁ = D₁ ∧ p₂ + q₂ = D₂
      · rcases hsum with ⟨h1eq, h2eq⟩
        rw [tensor2DegProj_tmul_top (by omega : (p₁ + p₂) + (q₁ + q₂) = D₁ + D₂)
              (mul_mem_polyDegLe ha₁ ha₂) (mul_mem_polyDegLe hb₁ hb₂),
            tensor2DegProj_tmul_top h1eq ha₁ hb₁,
            tensor2DegProj_tmul_top h2eq ha₂ hb₂,
            Algebra.TensorProduct.tmul_mul_tmul,
            polyDegProj_mul_top ha₁ ha₂, polyDegProj_mul_top hb₁ hb₂]
      · have hlt : (p₁ + p₂) + (q₁ + q₂) < D₁ + D₂ := by omega
        have hlhs : tensor2DegProj n (D₁ + D₂) ((a₁ * a₂) ⊗ₜ[ZMod 2] (b₁ * b₂)) = 0 :=
          tensor2DegProj_eq_zero_of_lt
            (tmul_mem_tensor2Le (le_refl _) (mul_mem_polyDegLe ha₁ ha₂)
              (mul_mem_polyDegLe hb₁ hb₂)) hlt
        rw [hlhs]
        by_cases h1lt : p₁ + q₁ < D₁
        · rw [tensor2DegProj_eq_zero_of_lt
            (tmul_mem_tensor2Le (le_refl _) ha₁ hb₁) h1lt, zero_mul]
        · have h2lt : p₂ + q₂ < D₂ := by omega
          rw [tensor2DegProj_eq_zero_of_lt
            (tmul_mem_tensor2Le (le_refl _) ha₂ hb₂) h2lt, mul_zero]
    · simp
    · intro x y _ _ hx hy; rw [mul_add, map_add, hx, hy, map_add, mul_add]
    · intro r x _ hx; rw [mul_smul_comm, map_smul, hx, map_smul, mul_smul_comm]
  · simp
  · intro x y _ _ hx hy; rw [add_mul, map_add, hx, hy, map_add, add_mul]
  · intro r x _ hx; rw [smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc]

private lemma polyDegProj_zero_of_polyDegLe_zero {n : ℕ} {a : MilnorDual}
    (ha : a ∈ polyDegLe n 0) : polyDegProj n 0 a = a := by
  ext d; rw [coeff_polyDegProj]
  by_cases hd : d ∈ a.support
  · rw [if_pos (Nat.le_zero.mp (ha.2 d hd))]
  · simp [MvPolynomial.not_mem_support_iff.mp hd]

private lemma tensor2DegProj_zero_of_mem {n : ℕ} {t : MilnorDual ⊗[ZMod 2] MilnorDual}
    (ht : t ∈ tensor2Le n 0) : tensor2DegProj n 0 t = t := by
  refine Submodule.span_induction (p := fun x _ => tensor2DegProj n 0 x = x) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨p, q, a, b, hpq, ha, hb, rfl⟩
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0; subst hq0
    rw [tensor2DegProj_tmul_top (by rfl) ha hb,
      polyDegProj_zero_of_polyDegLe_zero ha, polyDegProj_zero_of_polyDegLe_zero hb]
  · simp
  · intro x y _ _ hx hy; rw [map_add, hx, hy]
  · intro r x _ hx; rw [map_smul, hx]

private lemma xi_mem_milnorSubalg {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    xi k ∈ milnorSubalg n :=
  Algebra.subset_adjoin ⟨k, hk1, hkn, rfl⟩

private lemma milnorComul_xi_le_mem_and_top {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    milnorComul (xi k) ∈ tensor2Le n 0 ∧
      tensor2DegProj n 0 (milnorComul (xi k)) = grComul n (xi k) := by
  have hmem : xi k ∈ milnorSubalg n := xi_mem_milnorSubalg hk1 hkn
  have hgr : grComul n (xi k) = milnorComul (xi k) := grComul_eq_milnorComul_of_mem_subalg hmem
  have hten : milnorComul (xi k) ∈ tensor2Le n 0 := by
    rw [xi_pos (by omega)]
    simp only [milnorComul, MvPolynomial.aeval_X, PNat.mk_coe]
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    refine tmul_mem_tensor2Le (by omega : 0 + 0 ≤ 0) ?_ ?_
    · rw [polyDegLe_zero_iff]
      by_cases hkj : k - j = 0
      · rw [hkj, xi_zero, one_pow]; exact Subalgebra.one_mem _
      · exact Subalgebra.pow_mem _ (xi_mem_milnorSubalg (by omega) (by omega)) _
    · rw [polyDegLe_zero_iff]
      by_cases hj0 : j = 0
      · rw [hj0, xi_zero]; exact Subalgebra.one_mem _
      · exact xi_mem_milnorSubalg (by omega) (by omega)
  exact ⟨hten, by rw [hgr, tensor2DegProj_zero_of_mem hten]⟩

private lemma milnorComul_subalg_mem_and_top {n : ℕ} {x : MilnorDual} (hx : x ∈ milnorSubalg n) :
    milnorComul x ∈ tensor2Le n 0 ∧
      tensor2DegProj n 0 (milnorComul x) = grComul n x := by
  have hten : milnorComul x ∈ tensor2Le n 0 := by
    refine Algebra.adjoin_induction
      (p := fun y _ => milnorComul y ∈ tensor2Le n 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, hk1, hkn, rfl⟩; exact (milnorComul_xi_le_mem_and_top hk1 hkn).1
    · intro r
      fin_cases r
      · change milnorComul (algebraMap (ZMod 2) MilnorDual 0) ∈ tensor2Le n 0
        rw [map_zero, map_zero]; exact Submodule.zero_mem _
      · change milnorComul (algebraMap (ZMod 2) MilnorDual 1) ∈ tensor2Le n 0
        rw [map_one, map_one, Algebra.TensorProduct.one_def]
        have h10 : (1 : MilnorDual) ∈ polyDegLe n 0 :=
          (polyDegLe_zero_iff n 1).mpr (Subalgebra.one_mem _)
        exact tmul_mem_tensor2Le (by omega : 0 + 0 ≤ 0) h10 h10
    · intro a b _ _ ha hb
      rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro a b _ _ ha hb
      rw [map_mul milnorComul]
      have h := tensor2Le_mul ha hb
      rw [zero_add] at h
      exact h
  exact ⟨hten, by rw [tensor2DegProj_zero_of_mem hten, grComul_eq_milnorComul_of_mem_subalg hx]⟩

private lemma milnorComul_xi_succ_mem_and_top (n : ℕ) :
    milnorComul (xi (n + 1)) ∈ tensor2Le n 1 ∧
      tensor2DegProj n 1 (milnorComul (xi (n + 1))) = grComul n (xi (n + 1)) := by
  have hdecomp : milnorComul (xi (n + 1)) =
      grComul n (xi (n + 1)) +
      ∑ j ∈ Finset.Ico 1 (n + 1), (xi (n + 1 - j) ^ (2 ^ j)) ⊗ₜ[ZMod 2] (xi j) := by
    rw [xi_pos (Nat.succ_pos n)]
    simp only [milnorComul, MvPolynomial.aeval_X, PNat.mk_coe]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, xi_zero, one_pow, Nat.sub_zero, pow_zero, pow_one,
      ← xi_pos (Nat.succ_pos n)]
    rw [grComul_xi_succ]
    have hico : ∑ k ∈ Finset.range n, (xi (n + 1 - (k + 1)) ^ 2 ^ (k + 1)) ⊗ₜ[ZMod 2] xi (k + 1) =
        ∑ j ∈ Finset.Ico 1 (n + 1), (xi (n + 1 - j) ^ 2 ^ j) ⊗ₜ[ZMod 2] xi j := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; dsimp only; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; exact ⟨by omega, by omega⟩
      · intro a _ b _ h; exact Nat.succ.inj h
      · intro j hj; rw [Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro k _; rfl
    rw [hico]
    abel
  have hxi1 : xi (n + 1) ∈ polyDegLe n 1 := by
    refine ⟨xi_mem_milnorSubalg (Nat.succ_pos n) (le_refl _), fun d hd => ?_⟩
    rw [xi_pos (Nat.succ_pos n), MvPolynomial.support_X, Finset.mem_singleton] at hd
    subst hd; simp [vIdx]
  have h10 : (1 : MilnorDual) ∈ polyDegLe n 0 :=
    (polyDegLe_zero_iff n 1).mpr (Subalgebra.one_mem _)
  have hgr_mem : grComul n (xi (n + 1)) ∈ tensor2Le n 1 := by
    rw [grComul_xi_succ]
    exact Submodule.add_mem _
      (tmul_mem_tensor2Le (by omega : 1 + 0 ≤ 1) hxi1 h10)
      (tmul_mem_tensor2Le (by omega : 0 + 1 ≤ 1) h10 hxi1)
  have hrem_mem :
      (∑ j ∈ Finset.Ico 1 (n + 1), (xi (n + 1 - j) ^ (2 ^ j)) ⊗ₜ[ZMod 2] (xi j)) ∈ tensor2Le n 0 := by
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    refine tmul_mem_tensor2Le (by omega : 0 + 0 ≤ 0) ?_ ?_
    · rw [polyDegLe_zero_iff]
      exact Subalgebra.pow_mem _ (xi_mem_milnorSubalg (by omega) (by omega)) _
    · rw [polyDegLe_zero_iff]
      exact xi_mem_milnorSubalg (by omega) (by omega)
  have hxi_deg1 : polyDegProj n 1 (xi (n + 1)) = xi (n + 1) := by
    ext d; rw [coeff_polyDegProj, xi_pos (Nat.succ_pos n), MvPolynomial.coeff_X']
    split_ifs with h1 h2 h2
    · rfl
    · rfl
    · subst h2; simp [vIdx] at h1
    · rfl
  have hone_deg0 : polyDegProj n 0 (1 : MilnorDual) = 1 :=
    polyDegProj_zero_of_polyDegLe_zero h10
  refine ⟨?_, ?_⟩
  · rw [hdecomp]
    exact Submodule.add_mem _ hgr_mem (tensor2Le_mono (Nat.zero_le 1) hrem_mem)
  · rw [hdecomp, map_add, tensor2DegProj_eq_zero_of_lt hrem_mem (by omega), add_zero]
    rw [grComul_xi_succ, map_add,
      tensor2DegProj_tmul_top (by omega : 1 + 0 = 1) hxi1 h10,
      tensor2DegProj_tmul_top (by omega : 0 + 1 = 1) h10 hxi1,
      hxi_deg1, hone_deg0]

private lemma milnorComul_xi_succ_pow_mem_and_top (n k : ℕ) :
    milnorComul (xi (n + 1) ^ k) ∈ tensor2Le n k ∧
      tensor2DegProj n k (milnorComul (xi (n + 1) ^ k)) = grComul n (xi (n + 1) ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, map_one]
    have h10 : (1 : MilnorDual) ∈ polyDegLe n 0 :=
      (polyDegLe_zero_iff n 1).mpr (Subalgebra.one_mem _)
    have hten : (1 : MilnorDual ⊗[ZMod 2] MilnorDual) ∈ tensor2Le n 0 :=
      tmul_mem_tensor2Le (by omega : 0 + 0 ≤ 0) h10 h10
    exact ⟨hten, tensor2DegProj_zero_of_mem hten⟩
  | succ k ih =>
    have hs := milnorComul_xi_succ_mem_and_top n
    rw [pow_succ, map_mul milnorComul, map_mul (grComul n)]
    refine ⟨tensor2Le_mul ih.1 hs.1, ?_⟩
    rw [tensor2DegProj_mul_top ih.1 hs.1, ih.2, hs.2]

/-- Key coproduct filtration theorem: for `p ∈ polyDegLe n D`, `milnorComul p ∈ tensor2Le n D`
and its top-degree (`D`) component is `grComul n (polyDegProj n D p)`. -/
theorem milnorComul_mem_tensor2Le_and_top {n D : ℕ} {p : MilnorDual} (hp : p ∈ polyDegLe n D) :
    milnorComul p ∈ tensor2Le n D ∧
      tensor2DegProj n D (milnorComul p) = grComul n (polyDegProj n D p) := by
  have hmon : ∀ d : ℕ+ →₀ ℕ,
      (∀ v : ℕ+, d v ≠ 0 → (v : ℕ) ≤ n + 1) →
      milnorComul (MvPolynomial.monomial d (1 : ZMod 2)) ∈ tensor2Le n (d (vIdx n)) ∧
      tensor2DegProj n (d (vIdx n)) (milnorComul (MvPolynomial.monomial d (1 : ZMod 2))) =
        grComul n (MvPolynomial.monomial d (1 : ZMod 2)) := by
    intro d hd_sub
    let d₀ : ℕ+ →₀ ℕ := d.erase (vIdx n)
    have hd_add : d = d₀ + Finsupp.single (vIdx n) (d (vIdx n)) := by
      ext v; rw [Finsupp.add_apply]
      by_cases hv : v = vIdx n
      · subst hv; simp [d₀]
      · simp [d₀, hv, Finsupp.single_eq_of_ne (Ne.symm hv)]
    have hd_eq : MvPolynomial.monomial d (1 : ZMod 2) =
        MvPolynomial.monomial d₀ 1 * xi (n + 1) ^ (d (vIdx n)) := by
      conv_lhs => rw [hd_add]
      rw [xi_pos (Nat.succ_pos n), MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, one_mul]
      rfl
    have hd₀_mem : MvPolynomial.monomial d₀ (1 : ZMod 2) ∈ milnorSubalg n := by
      rw [mem_milnorSubalg_iff]
      intro e he v hv
      rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at he
      subst he
      by_cases hveq : v = vIdx n
      · subst hveq; simp [d₀] at hv
      · rw [Finsupp.erase_ne hveq] at hv
        have hle := hd_sub v hv
        have hne' : (v : ℕ) ≠ n + 1 := fun h => hveq (Subtype.ext h)
        omega
    have hd₀_comul := milnorComul_subalg_mem_and_top hd₀_mem
    have hpow_comul := milnorComul_xi_succ_pow_mem_and_top n (d (vIdx n))
    rw [hd_eq, map_mul milnorComul, map_mul (grComul n)]
    refine ⟨?_, ?_⟩
    · have h := tensor2Le_mul hd₀_comul.1 hpow_comul.1
      rw [zero_add] at h; exact h
    · have h := tensor2DegProj_mul_top hd₀_comul.1 hpow_comul.1
      rw [zero_add, hd₀_comul.2, hpow_comul.2] at h; exact h
  have hsum : p = ∑ d ∈ p.support, MvPolynomial.coeff d p • MvPolynomial.monomial d (1 : ZMod 2) := by
    conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hsumD : polyDegProj n D p =
      ∑ d ∈ p.support, if d (vIdx n) = D then
        MvPolynomial.coeff d p • MvPolynomial.monomial d (1 : ZMod 2) else 0 := by
    ext e
    rw [coeff_polyDegProj, MvPolynomial.coeff_sum]
    by_cases he : e ∈ p.support
    · rw [Finset.sum_eq_single e]
      · split_ifs with h <;> simp [MvPolynomial.coeff_monomial]
      · intro d _ hde
        split_ifs <;> simp [MvPolynomial.coeff_monomial, hde]
      · intro hnot; exact absurd he hnot
    · have h0 := MvPolynomial.not_mem_support_iff.mp he
      rw [h0, ite_self]
      symm
      refine Finset.sum_eq_zero fun d hd => ?_
      have hde : d ≠ e := fun h => he (h ▸ hd)
      split_ifs <;> simp [MvPolynomial.coeff_monomial, hde]
  have hsub := (mem_milnorSubalg_iff (n + 1) p).mp hp.1
  refine ⟨?_, ?_⟩
  · rw [hsum, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (tensor2Le_mono (hp.2 d hd) (hmon d (hsub d hd)).1)
  · conv_lhs => rw [hsum]
    rw [map_sum, map_sum, hsumD, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hmd := hmon d (hsub d hd)
    by_cases hdeg : d (vIdx n) = D
    · rw [if_pos hdeg, map_smul, map_smul, map_smul]
      congr 1
      rw [← hdeg]
      exact hmd.2
    · rw [if_neg hdeg, map_zero, map_smul, map_smul]
      have hlt : d (vIdx n) < D := lt_of_le_of_ne (hp.2 d hd) hdeg
      rw [tensor2DegProj_eq_zero_of_lt hmd.1 hlt, smul_zero]

/-! ### Cobar filtration submodules `cobar1Le`, `cobar2Le`, `cobar3Le` -/

/-- Augmentation-ideal elements in `A_{n+1}*` of `ξ_{n+1}`-degree `≤ D`. -/
noncomputable def augDegLe (n D : ℕ) : Submodule (ZMod 2) milnorAugIdeal where
  carrier := { a | a.1 ∈ polyDegLe n D }
  add_mem' ha hb := Submodule.add_mem (polyDegLe n D) ha hb
  zero_mem' := Submodule.zero_mem (polyDegLe n D)
  smul_mem' r _ ha := Submodule.smul_mem (polyDegLe n D) r ha

@[simp] lemma mem_augDegLe {n D : ℕ} {a : milnorAugIdeal} :
    a ∈ augDegLe n D ↔ a.1 ∈ polyDegLe n D := Iff.rfl

lemma augProj_mem_augDegLe {n D : ℕ} {p : MilnorDual} (hp : p ∈ polyDegLe n D) :
    augProj p ∈ augDegLe n D := by
  rw [mem_augDegLe]
  change p - MvPolynomial.C (milnorCounit p) ∈ polyDegLe n D
  refine Submodule.sub_mem _ hp ?_
  exact polyDegLe_mono (Nat.zero_le D)
    ((polyDegLe_zero_iff n _).mpr (Subalgebra.algebraMap_mem _ _))

lemma augDegProj_augProj (n k : ℕ) (p : MilnorDual) :
    augDegProj n k (augProj p) = augProj (polyDegProj n k p) := by
  apply Subtype.ext
  ext d
  change MvPolynomial.coeff d (polyDegProj n k (p - MvPolynomial.C (milnorCounit p))) =
    MvPolynomial.coeff d (polyDegProj n k p - MvPolynomial.C (milnorCounit (polyDegProj n k p)))
  simp only [map_sub, MvPolynomial.coeff_sub, coeff_polyDegProj,
    MvPolynomial.coeff_C, milnorCounit_eq_coeff_zero]
  by_cases hd0 : d = 0
  · subst hd0; simp
  · simp [hd0, Ne.symm hd0]

lemma augTensor2DegProj_map_augProj (n D : ℕ) (t : MilnorDual ⊗[ZMod 2] MilnorDual) :
    augTensor2DegProj n D (TensorProduct.map augProj augProj t) =
      TensorProduct.map augProj augProj (tensor2DegProj n D t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [augTensor2DegProj, tensor2DegProj, LinearMap.sum_apply,
      TensorProduct.map_tmul, map_sum, augDegProj_augProj]
  | add x y hx hy => simp [map_add, hx, hy]

/-- Cobar-1 filtration submodule of `ξ_{n+1}`-degree `≤ D`. -/
noncomputable def cobar1Le (n D : ℕ) : Submodule (ZMod 2) (CobarTerm 1) :=
  Submodule.span (ZMod 2)
    { x : CobarTerm 1 | ∃ a : milnorAugIdeal, a ∈ augDegLe n D ∧
        x = ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) }

/-- Cobar-2 filtration submodule of total `ξ_{n+1}`-degree `≤ D`. -/
noncomputable def cobar2Le (n D : ℕ) : Submodule (ZMod 2) (CobarTerm 2) :=
  Submodule.span (ZMod 2)
    { x : CobarTerm 2 | ∃ (p q : ℕ) (a b : milnorAugIdeal), p + q ≤ D ∧
        a ∈ augDegLe n p ∧ b ∈ augDegLe n q ∧
        x = (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) }

/-- Cobar-3 filtration submodule of total `ξ_{n+1}`-degree `≤ D`. -/
noncomputable def cobar3Le (n D : ℕ) : Submodule (ZMod 2) (CobarTerm 3) :=
  Submodule.span (ZMod 2)
    { x : CobarTerm 3 | ∃ (p q r : ℕ) (a b c : milnorAugIdeal), p + q + r ≤ D ∧
        a ∈ augDegLe n p ∧ b ∈ augDegLe n q ∧ c ∈ augDegLe n r ∧
        x = ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c : CobarTerm 3) }

lemma cobar1Le_mono {n D₁ D₂ : ℕ} (h : D₁ ≤ D₂) : cobar1Le n D₁ ≤ cobar1Le n D₂ := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨a, ha, rfl⟩
  exact Submodule.subset_span ⟨a, mem_augDegLe.mpr (polyDegLe_mono h (mem_augDegLe.mp ha)), rfl⟩

lemma cobar2Le_mono {n D₁ D₂ : ℕ} (h : D₁ ≤ D₂) : cobar2Le n D₁ ≤ cobar2Le n D₂ := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨p, q, a, b, hpq, ha, hb, rfl⟩
  exact Submodule.subset_span ⟨p, q, a, b, le_trans hpq h, ha, hb, rfl⟩

lemma cobar3Le_mono {n D₁ D₂ : ℕ} (h : D₁ ≤ D₂) : cobar3Le n D₁ ≤ cobar3Le n D₂ := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨p, q, r, a, b, c, hpqr, ha, hb, hc, rfl⟩
  exact Submodule.subset_span ⟨p, q, r, a, b, c, le_trans hpqr h, ha, hb, hc, rfl⟩

lemma cobar1Le_zero_eq_subCobar1 (n : ℕ) : cobar1Le n 0 = subCobar1 n := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨a, ha, rfl⟩
    exact Submodule.subset_span ⟨a, (polyDegLe_zero_iff n a.1).mp (mem_augDegLe.mp ha), rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨a, ha, rfl⟩
    exact Submodule.subset_span ⟨a, mem_augDegLe.mpr ((polyDegLe_zero_iff n a.1).mpr ha), rfl⟩

lemma cobar2Le_zero_eq_subCobar2 (n : ℕ) : cobar2Le n 0 = subCobar2 n := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨p, q, a, b, hpq, ha, hb, rfl⟩
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0; subst hq0
    exact Submodule.subset_span ⟨a, b, (polyDegLe_zero_iff n a.1).mp (mem_augDegLe.mp ha),
      (polyDegLe_zero_iff n b.1).mp (mem_augDegLe.mp hb), rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨a, b, ha, hb, rfl⟩
    exact Submodule.subset_span ⟨0, 0, a, b, le_refl 0,
      mem_augDegLe.mpr ((polyDegLe_zero_iff n a.1).mpr ha),
      mem_augDegLe.mpr ((polyDegLe_zero_iff n b.1).mpr hb), rfl⟩

lemma cobar3Le_zero_eq_subCobar3 (n : ℕ) : cobar3Le n 0 = subCobar3 n := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨p, q, r, a, b, c, hpqr, ha, hb, hc, rfl⟩
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hp0; subst hq0; subst hr0
    exact Submodule.subset_span ⟨a, b, c, (polyDegLe_zero_iff n a.1).mp (mem_augDegLe.mp ha),
      (polyDegLe_zero_iff n b.1).mp (mem_augDegLe.mp hb),
      (polyDegLe_zero_iff n c.1).mp (mem_augDegLe.mp hc), rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨a, b, c, ha, hb, hc, rfl⟩
    exact Submodule.subset_span ⟨0, 0, 0, a, b, c, le_refl 0,
      mem_augDegLe.mpr ((polyDegLe_zero_iff n a.1).mpr ha),
      mem_augDegLe.mpr ((polyDegLe_zero_iff n b.1).mpr hb),
      mem_augDegLe.mpr ((polyDegLe_zero_iff n c.1).mpr hc), rfl⟩

lemma cobar1Le_le_subCobar1_succ (n D : ℕ) : cobar1Le n D ≤ subCobar1 (n + 1) := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨a, ha, rfl⟩
  exact Submodule.subset_span ⟨a, (mem_augDegLe.mp ha).1, rfl⟩

lemma cobar2Le_le_subCobar2_succ (n D : ℕ) : cobar2Le n D ≤ subCobar2 (n + 1) := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨p, q, a, b, _, ha, hb, rfl⟩
  exact Submodule.subset_span ⟨a, b, (mem_augDegLe.mp ha).1, (mem_augDegLe.mp hb).1, rfl⟩

lemma exists_cobar2Le_of_mem_subCobar2 {n : ℕ} {z : CobarTerm 2} (hz : z ∈ subCobar2 (n + 1)) :
    ∃ D : ℕ, z ∈ cobar2Le n D := by
  refine Submodule.span_induction (p := fun x _ => ∃ D, x ∈ cobar2Le n D) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    refine ⟨polyMaxDeg n a.1 + polyMaxDeg n b.1, Submodule.subset_span
      ⟨polyMaxDeg n a.1, polyMaxDeg n b.1, a, b, le_refl _, ?_, ?_, rfl⟩⟩
    · exact mem_augDegLe.mpr ⟨ha, fun d hd => Finset.le_sup (f := fun d => d (vIdx n)) hd⟩
    · exact mem_augDegLe.mpr ⟨hb, fun d hd => Finset.le_sup (f := fun d => d (vIdx n)) hd⟩
  · exact ⟨0, Submodule.zero_mem _⟩
  · rintro x y _ _ ⟨D₁, h₁⟩ ⟨D₂, h₂⟩
    exact ⟨max D₁ D₂, Submodule.add_mem _ (cobar2Le_mono (le_max_left _ _) h₁)
      (cobar2Le_mono (le_max_right _ _) h₂)⟩
  · rintro r x _ ⟨D, h⟩
    exact ⟨D, Submodule.smul_mem _ r h⟩

lemma cobar2DegProj_mem_cobar2Le {n D k : ℕ} {z : CobarTerm 2}
    (hz : z ∈ cobar2Le n D) : cobar2DegProj n k z ∈ cobar2Le n k := by
  refine Submodule.span_induction
    (p := fun x _ => cobar2DegProj n k x ∈ cobar2Le n k) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨p, q, a, b, _, ha, hb, rfl⟩
    simp only [cobar2DegProj, cobar1DegProj, LinearMap.sum_apply, TensorProduct.map_tmul,
      LinearMap.id_apply]
    refine Submodule.sum_mem _ fun r hr => ?_
    rw [Finset.mem_range] at hr
    exact Submodule.subset_span ⟨r, k - r, augDegProj n r a, augDegProj n (k - r) b,
      by omega, mem_augDegLe.mpr (polyDegProj_mem_polyDegLe (mem_augDegLe.mp ha).1 (le_refl r)),
      mem_augDegLe.mpr (polyDegProj_mem_polyDegLe (mem_augDegLe.mp hb).1 (le_refl (k - r))), rfl⟩
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx

lemma augDegProj_comp (n k₁ k₂ : ℕ) (x : milnorAugIdeal) :
    augDegProj n k₁ (augDegProj n k₂ x) = if k₁ = k₂ then augDegProj n k₂ x else 0 := by
  split_ifs with h
  · subst h; apply Subtype.ext; ext d
    change MvPolynomial.coeff d (polyDegProj n k₁ (polyDegProj n k₁ x.1)) =
      MvPolynomial.coeff d (polyDegProj n k₁ x.1)
    simp only [coeff_polyDegProj]; split_ifs <;> rfl
  · apply Subtype.ext; ext d
    change MvPolynomial.coeff d (polyDegProj n k₁ (polyDegProj n k₂ x.1)) = 0
    simp only [coeff_polyDegProj]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) h
    · rfl
    · rfl

lemma sub_cobar2DegProj_mem_cobar2Le_pred {n D : ℕ} {z : CobarTerm 2}
    (hz : z ∈ cobar2Le n (D + 1)) :
    z - cobar2DegProj n (D + 1) z ∈ cobar2Le n D := by
  refine Submodule.span_induction
    (p := fun x _ => x - cobar2DegProj n (D + 1) x ∈ cobar2Le n D) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨p, q, a, b, hpq, ha, hb, rfl⟩
    have ha_sum : a = ∑ i ∈ Finset.range (p + 1), augDegProj n i a := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      have hM : polyMaxDeg n a.1 < p + 1 :=
        Nat.lt_succ_of_le (Finset.sup_le fun d hd => (mem_augDegLe.mp ha).2 d hd)
      exact (sum_polyDegProj n a.1 hM).symm
    have hb_sum : b = ∑ j ∈ Finset.range (q + 1), augDegProj n j b := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      have hM : polyMaxDeg n b.1 < q + 1 :=
        Nat.lt_succ_of_le (Finset.sup_le fun d hd => (mem_augDegLe.mp hb).2 d hd)
      exact (sum_polyDegProj n b.1 hM).symm
    have hsplit : (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) =
        ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
          (((1 : ZMod 2) ⊗ₜ[ZMod 2] augDegProj n i a) ⊗ₜ[ZMod 2] augDegProj n j b : CobarTerm 2) := by
      conv_lhs => rw [ha_sum, hb_sum]
      simp only [TensorProduct.tmul_sum, TensorProduct.sum_tmul]
      exact Finset.sum_comm
    rw [hsplit, map_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [Finset.mem_range] at hi hj
    have hproj_ij : cobar2DegProj n (D + 1)
        ((((1 : ZMod 2) ⊗ₜ[ZMod 2] augDegProj n i a) ⊗ₜ[ZMod 2] augDegProj n j b : CobarTerm 2)) =
        if i + j = D + 1 then
          (((1 : ZMod 2) ⊗ₜ[ZMod 2] augDegProj n i a) ⊗ₜ[ZMod 2] augDegProj n j b : CobarTerm 2)
        else 0 := by
      simp only [cobar2DegProj, cobar1DegProj, LinearMap.sum_apply, TensorProduct.map_tmul,
        LinearMap.id_apply]
      split_ifs with hij
      · rw [Finset.sum_eq_single i]
        · have hsub : D + 1 - i = j := by omega
          rw [hsub, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
            augDegProj_comp, if_pos rfl, augDegProj_comp, if_pos rfl]
        · intro r _ hri
          rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
            augDegProj_comp, if_neg hri, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · refine Finset.sum_eq_zero fun r _ => ?_
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
        by_cases hri : r = i
        · subst hri
          have hne : D + 1 - r ≠ j := by omega
          rw [augDegProj_comp, if_pos rfl, augDegProj_comp, if_neg hne, TensorProduct.tmul_zero]
        · rw [augDegProj_comp, if_neg hri, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
    rw [hproj_ij]
    split_ifs with hij
    · rw [sub_self]; exact Submodule.zero_mem _
    · rw [sub_zero]
      exact Submodule.subset_span ⟨i, j, augDegProj n i a, augDegProj n j b, by omega,
        mem_augDegLe.mpr (polyDegProj_mem_polyDegLe (mem_augDegLe.mp ha).1 (le_refl i)),
        mem_augDegLe.mpr (polyDegProj_mem_polyDegLe (mem_augDegLe.mp hb).1 (le_refl j)), rfl⟩
  · simp
  · intro x y _ _ hx hy
    have : (x + y) - cobar2DegProj n (D + 1) (x + y) =
        (x - cobar2DegProj n (D + 1) x) + (y - cobar2DegProj n (D + 1) y) := by
      rw [map_add]; abel
    rw [this]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    have : (r • x) - cobar2DegProj n (D + 1) (r • x) =
        r • (x - cobar2DegProj n (D + 1) x) := by
      rw [map_smul, smul_sub]
    rw [this]; exact Submodule.smul_mem _ r hx

lemma cobar2DegProj_tmul (n D : ℕ) (a b : milnorAugIdeal) :
    cobar2DegProj n D (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) =
      ∑ p ∈ Finset.range (D + 1),
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] augDegProj n p a) ⊗ₜ[ZMod 2] augDegProj n (D - p) b : CobarTerm 2) := by
  rw [cobar2DegProj, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [TensorProduct.map_tmul, cobar1DegProj, TensorProduct.map_tmul, LinearMap.id_apply]

lemma cobar3DegProj_tmul (n D : ℕ) (w : CobarTerm 2) (b : milnorAugIdeal) :
    cobar3DegProj n D (w ⊗ₜ[ZMod 2] b : CobarTerm 3) =
      ∑ p ∈ Finset.range (D + 1),
        (cobar2DegProj n p w ⊗ₜ[ZMod 2] augDegProj n (D - p) b : CobarTerm 3) := by
  rw [cobar3DegProj, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [TensorProduct.map_tmul]

/-- Top-degree compatibility of `cobarDiff 1` with `grDiff1 n`. -/
theorem cobarDiff1_mem_and_top {n D : ℕ} {u : CobarTerm 1} (hu : u ∈ cobar1Le n D) :
    cobarDiff 1 u ∈ cobar2Le n D ∧
      cobar2DegProj n D (cobarDiff 1 u) = grDiff1 n (cobar1DegProj n D u) := by
  refine Submodule.span_induction
    (p := fun x _ => cobarDiff 1 x ∈ cobar2Le n D ∧
      cobar2DegProj n D (cobarDiff 1 x) = grDiff1 n (cobar1DegProj n D x)) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨a, ha, rfl⟩
    have hcom := milnorComul_mem_tensor2Le_and_top (mem_augDegLe.mp ha)
    have hdiff1 : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) =
        (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] (TensorProduct.map augProj augProj (milnorComul a.1))) := by
      change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] a : CobarTerm 2) + _ = _
      rw [TensorProduct.zero_tmul, zero_add]
      rfl
    have hmem : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) ∈ cobar2Le n D := by
      rw [hdiff1]
      refine Submodule.span_induction
        (p := fun t _ =>
          (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
            ((1 : ZMod 2) ⊗ₜ[ZMod 2] (TensorProduct.map augProj augProj t)) ∈ cobar2Le n D)
        ?_ ?_ ?_ ?_ hcom.1
      · rintro _ ⟨p, q, x, y, hpq, hx, hy, rfl⟩
        simp only [TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul]
        exact Submodule.subset_span ⟨p, q, augProj x, augProj y, hpq,
          augProj_mem_augDegLe hx, augProj_mem_augDegLe hy, rfl⟩
      · dsimp only
        rw [map_zero, TensorProduct.tmul_zero, LinearEquiv.map_zero]
        exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        dsimp only at hx hy ⊢
        rw [map_add, TensorProduct.tmul_add, LinearEquiv.map_add]
        exact Submodule.add_mem _ hx hy
      · intro r x _ hx
        dsimp only at hx ⊢
        rw [map_smul, TensorProduct.tmul_smul, LinearEquiv.map_smul]
        exact Submodule.smul_mem _ r hx
    refine ⟨hmem, ?_⟩
    rw [hdiff1]
    have hcomm : ∀ t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal,
        cobar2DegProj n D
          ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
            ((1 : ZMod 2) ⊗ₜ[ZMod 2] t)) =
          (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
            ((1 : ZMod 2) ⊗ₜ[ZMod 2] augTensor2DegProj n D t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => rw [TensorProduct.tmul_zero, LinearEquiv.map_zero, map_zero, map_zero,
          TensorProduct.tmul_zero, LinearEquiv.map_zero]
      | tmul x y =>
        rw [TensorProduct.assoc_symm_tmul, cobar2DegProj_tmul, augTensor2DegProj,
          LinearMap.sum_apply, TensorProduct.tmul_sum]
        change _ = (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm.toLinearMap _
        rw [map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [TensorProduct.map_tmul]
        exact (TensorProduct.assoc_symm_tmul (1 : ZMod 2) (augDegProj n p x) (augDegProj n (D - p) y)).symm
      | add x y hx hy =>
        rw [TensorProduct.tmul_add, LinearEquiv.map_add, map_add, hx, hy, map_add,
          TensorProduct.tmul_add, LinearEquiv.map_add]
    rw [hcomm, augTensor2DegProj_map_augProj, hcom.2]
    rfl
  · exact ⟨by rw [LinearMap.map_zero]; exact Submodule.zero_mem _,
      by rw [LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero]⟩
  · intro x y _ _ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨by rw [map_add]; exact Submodule.add_mem _ hx1 hy1,
      by rw [map_add, map_add, map_add, map_add, hx2, hy2]⟩
  · intro r x _ ⟨hx1, hx2⟩
    exact ⟨by rw [map_smul]; exact Submodule.smul_mem _ r hx1,
      by rw [map_smul, map_smul, map_smul, map_smul, hx2]⟩

private lemma cobar3DegProj_assoc_symm (n D : ℕ) (a : milnorAugIdeal)
    (t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal) :
    cobar3DegProj n D
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] t)) =
    ∑ r ∈ Finset.range (D + 1),
      (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] augDegProj n r a) ⊗ₜ[ZMod 2]
          augTensor2DegProj n (D - r) t) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [TensorProduct.tmul_zero, LinearEquiv.map_zero, map_zero]
    symm
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [map_zero, TensorProduct.tmul_zero, LinearEquiv.map_zero]
  | tmul x y =>
    rw [TensorProduct.assoc_symm_tmul, cobar3DegProj_tmul]
    have hlhs : ∀ p ∈ Finset.range (D + 1),
        (cobar2DegProj n p (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] x : CobarTerm 2) ⊗ₜ[ZMod 2]
          augDegProj n (D - p) y : CobarTerm 3) =
        ∑ q ∈ Finset.range (p + 1),
          ((((1 : ZMod 2) ⊗ₜ[ZMod 2] augDegProj n q a) ⊗ₜ[ZMod 2] augDegProj n (p - q) x) ⊗ₜ[ZMod 2]
            augDegProj n (D - p) y : CobarTerm 3) := by
      intro p _
      rw [cobar2DegProj_tmul, TensorProduct.sum_tmul]
    rw [Finset.sum_congr rfl hlhs]
    have hrhs : ∀ r ∈ Finset.range (D + 1),
        (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
          (((1 : ZMod 2) ⊗ₜ[ZMod 2] augDegProj n r a) ⊗ₜ[ZMod 2]
            augTensor2DegProj n (D - r) (x ⊗ₜ[ZMod 2] y)) =
        ∑ q ∈ Finset.range (D - r + 1),
          ((((1 : ZMod 2) ⊗ₜ[ZMod 2] augDegProj n r a) ⊗ₜ[ZMod 2] augDegProj n q x) ⊗ₜ[ZMod 2]
            augDegProj n (D - r - q) y : CobarTerm 3) := by
      intro r _
      rw [augTensor2DegProj, LinearMap.sum_apply, TensorProduct.tmul_sum]
      change (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm.toLinearMap _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [TensorProduct.map_tmul]
      exact TensorProduct.assoc_symm_tmul ((1 : ZMod 2) ⊗ₜ[ZMod 2] augDegProj n r a)
        (augDegProj n q x) (augDegProj n (D - r - q) y)
    rw [Finset.sum_congr rfl hrhs]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun u _ => (⟨u.2, u.1 - u.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_sigma, Finset.mem_range] at hu ⊢
      exact ⟨by omega, by omega⟩
    · rintro ⟨a₁, b₁⟩ hu₁ ⟨a₂, b₂⟩ hu₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hu₁ hu₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨h2, h12⟩
      subst h2
      have h1 : a₁ = a₂ := by omega
      subst h1; rfl
    · rintro ⟨v₁, v₂⟩ hv
      simp only [Finset.mem_sigma, Finset.mem_range] at hv
      refine ⟨⟨v₁ + v₂, v₁⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]
        exact ⟨by omega, by omega⟩
      · dsimp only
        have : v₁ + v₂ - v₁ = v₂ := by omega
        rw [this]
    · intro u hu
      simp only [Finset.mem_sigma, Finset.mem_range] at hu
      have hsub : D - u.2 - (u.1 - u.2) = D - u.1 := by omega
      rw [hsub]
  | add x y hx hy =>
    rw [TensorProduct.tmul_add, LinearEquiv.map_add, map_add, hx, hy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_add, TensorProduct.tmul_add, LinearEquiv.map_add]

set_option maxHeartbeats 400000 in
/-- Top-degree compatibility of `cobarDiff 2` with `grDiff2 n`. -/
theorem cobarDiff2_mem_and_top {n D : ℕ} {z : CobarTerm 2} (hz : z ∈ cobar2Le n D) :
    cobarDiff 2 z ∈ cobar3Le n D ∧
      cobar3DegProj n D (cobarDiff 2 z) = grDiff2 n (cobar2DegProj n D z) := by
  refine Submodule.span_induction
    (p := fun x _ => cobarDiff 2 x ∈ cobar3Le n D ∧
      cobar3DegProj n D (cobarDiff 2 x) = grDiff2 n (cobar2DegProj n D x)) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨p, q, a, b, hpq, ha, hb, rfl⟩
    have h1 := cobarDiff1_mem_and_top (Submodule.subset_span ⟨a, ha, rfl⟩ :
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) ∈ cobar1Le n p)
    have hcom_b := milnorComul_mem_tensor2Le_and_top (mem_augDegLe.mp hb)
    have hdiff2 : cobarDiff 2 ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2)) =
        (cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) ⊗ₜ[ZMod 2] b : CobarTerm 3) +
        (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
          (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2]
            (TensorProduct.map augProj augProj (milnorComul b.1))) := rfl
    have hterm1_mem :
        (cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) ⊗ₜ[ZMod 2] b : CobarTerm 3) ∈
          cobar3Le n D := by
      refine Submodule.span_induction
        (p := fun w _ => (w ⊗ₜ[ZMod 2] b : CobarTerm 3) ∈ cobar3Le n D) ?_ ?_ ?_ ?_ h1.1
      · rintro _ ⟨p₁, p₂, x, y, hp12, hx, hy, rfl⟩
        exact Submodule.subset_span ⟨p₁, p₂, q, x, y, b, by omega, hx, hy, hb, rfl⟩
      · dsimp only; rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy; dsimp only at hx hy ⊢; rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ hx hy
      · intro r x _ hx; dsimp only at hx ⊢; rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ r hx
    have hterm2_mem :
        (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
          (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2]
            (TensorProduct.map augProj augProj (milnorComul b.1))) ∈ cobar3Le n D := by
      refine Submodule.span_induction
        (p := fun t _ =>
          (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
            (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2]
              (TensorProduct.map augProj augProj t)) ∈ cobar3Le n D) ?_ ?_ ?_ ?_ hcom_b.1
      · rintro _ ⟨q₁, q₂, x, y, hq12, hx, hy, rfl⟩
        simp only [TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul]
        exact Submodule.subset_span ⟨p, q₁, q₂, a, augProj x, augProj y, by omega,
          ha, augProj_mem_augDegLe hx, augProj_mem_augDegLe hy, rfl⟩
      · dsimp only
        rw [map_zero, TensorProduct.tmul_zero, LinearEquiv.map_zero]
        exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        dsimp only at hx hy ⊢
        rw [map_add, TensorProduct.tmul_add, LinearEquiv.map_add]
        exact Submodule.add_mem _ hx hy
      · intro r x _ hx
        dsimp only at hx ⊢
        rw [map_smul, TensorProduct.tmul_smul, LinearEquiv.map_smul]
        exact Submodule.smul_mem _ r hx
    refine ⟨by rw [hdiff2]; exact Submodule.add_mem _ hterm1_mem hterm2_mem, ?_⟩
    have hproj2_zero : ∀ {k : ℕ} {w : CobarTerm 2}, w ∈ cobar2Le n p → p < k →
        cobar2DegProj n k w = 0 := by
      intro k w hw hpk
      refine Submodule.span_induction (p := fun x _ => cobar2DegProj n k x = 0) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨p₁, p₂, x, y, hp12, hx, hy, rfl⟩
        rw [cobar2DegProj_tmul]
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [Finset.mem_range] at hr
        by_cases h1lt : p₁ < r
        · have : augDegProj n r x = 0 := by
            apply Subtype.ext; exact polyDegProj_eq_zero_of_polyDegLe (mem_augDegLe.mp hx) h1lt
          rw [this, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
        · have h2lt : p₂ < k - r := by omega
          have : augDegProj n (k - r) y = 0 := by
            apply Subtype.ext; exact polyDegProj_eq_zero_of_polyDegLe (mem_augDegLe.mp hy) h2lt
          rw [this, TensorProduct.tmul_zero]
      · simp
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro r x _ hx; rw [map_smul, hx, smul_zero]
    have hproj1_zero : ∀ {k : ℕ}, p < k → augDegProj n k a = 0 := fun hpk => by
      apply Subtype.ext; exact polyDegProj_eq_zero_of_polyDegLe (mem_augDegLe.mp ha) hpk
    have hprojb_zero : ∀ {k : ℕ}, q < k → augDegProj n k b = 0 := fun hqk => by
      apply Subtype.ext; exact polyDegProj_eq_zero_of_polyDegLe (mem_augDegLe.mp hb) hqk
    have hproj_lhs_top : cobar2DegProj n D
        ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2)) =
        if p + q = D then
          (((1 : ZMod 2) ⊗ₜ[ZMod 2] augDegProj n p a) ⊗ₜ[ZMod 2] augDegProj n q b : CobarTerm 2)
        else 0 := by
      rw [cobar2DegProj_tmul]
      split_ifs with hpq_eq
      · rw [Finset.sum_eq_single p]
        · have : D - p = q := by omega
          rw [this]
        · intro r hr hrp
          rw [Finset.mem_range] at hr
          by_cases hlt : p < r
          · rw [hproj1_zero hlt, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
          · rw [hprojb_zero (by omega : q < D - r), TensorProduct.tmul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · refine Finset.sum_eq_zero fun r hr => ?_
        rw [Finset.mem_range] at hr
        by_cases hlt : p < r
        · rw [hproj1_zero hlt, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
        · rw [hprojb_zero (by omega : q < D - r), TensorProduct.tmul_zero]
    have hterm1_proj : cobar3DegProj n D
        (cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) ⊗ₜ[ZMod 2] b : CobarTerm 3) =
        if p + q = D then
          (grDiff1 n ((1 : ZMod 2) ⊗ₜ[ZMod 2] augDegProj n p a) ⊗ₜ[ZMod 2]
            augDegProj n q b : CobarTerm 3)
        else 0 := by
      rw [cobar3DegProj_tmul]
      split_ifs with hpq_eq
      · rw [Finset.sum_eq_single p]
        · have : D - p = q := by omega
          rw [this, h1.2]; rfl
        · intro r hr hrp
          rw [Finset.mem_range] at hr
          by_cases hlt : p < r
          · rw [hproj2_zero h1.1 hlt, TensorProduct.zero_tmul]
          · rw [hprojb_zero (by omega : q < D - r), TensorProduct.tmul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · refine Finset.sum_eq_zero fun r hr => ?_
        rw [Finset.mem_range] at hr
        by_cases hlt : p < r
        · rw [hproj2_zero h1.1 hlt, TensorProduct.zero_tmul]
        · rw [hprojb_zero (by omega : q < D - r), TensorProduct.tmul_zero]
    have hterm2_proj : cobar3DegProj n D
        ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
          (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2]
            (TensorProduct.map augProj augProj (milnorComul b.1)))) =
        if p + q = D then
          (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
            (((1 : ZMod 2) ⊗ₜ[ZMod 2] augDegProj n p a) ⊗ₜ[ZMod 2]
              grBarComul n (augDegProj n q b))
        else 0 := by
      rw [cobar3DegProj_assoc_symm]
      simp_rw [augTensor2DegProj_map_augProj]
      split_ifs with hpq_eq
      · rw [Finset.sum_eq_single p]
        · have : D - p = q := by omega
          rw [this, hcom_b.2]; rfl
        · intro r hr hrp
          rw [Finset.mem_range] at hr
          by_cases hlt : p < r
          · rw [hproj1_zero hlt, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
              LinearEquiv.map_zero]
          · rw [tensor2DegProj_eq_zero_of_lt hcom_b.1 (by omega : q < D - r), map_zero,
              TensorProduct.tmul_zero, LinearEquiv.map_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · refine Finset.sum_eq_zero fun r hr => ?_
        rw [Finset.mem_range] at hr
        by_cases hlt : p < r
        · rw [hproj1_zero hlt, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
            LinearEquiv.map_zero]
        · rw [tensor2DegProj_eq_zero_of_lt hcom_b.1 (by omega : q < D - r), map_zero,
            TensorProduct.tmul_zero, LinearEquiv.map_zero]
    rw [hdiff2, map_add, hterm1_proj, hterm2_proj, hproj_lhs_top]
    split_ifs with hpq_eq
    · rfl
    · rw [add_zero, LinearMap.map_zero]
  · refine ⟨by rw [LinearMap.map_zero (cobarDiff 2)]; exact Submodule.zero_mem _, ?_⟩
    rw [LinearMap.map_zero (cobarDiff 2), LinearMap.map_zero (cobar3DegProj n D),
      LinearMap.map_zero (cobar2DegProj n D), LinearMap.map_zero (grDiff2 n)]
  · intro x y _ _ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨by rw [map_add]; exact Submodule.add_mem _ hx1 hy1,
      by rw [map_add, map_add, map_add, map_add, hx2, hy2]⟩
  · intro r x _ ⟨hx1, hx2⟩
    exact ⟨by rw [map_smul]; exact Submodule.smul_mem _ r hx1,
      by rw [map_smul, map_smul, map_smul, map_smul, hx2]⟩

end HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H2Span
