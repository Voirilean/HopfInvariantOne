import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H2Span.KunnethH2

/-!
# Künneth Normal Form for Degree-2 Associated Graded Cocycles (`M2E5C4`)

Completes the classification of `ξ_{n+1}`-homogeneous 2-cocycles `r ∈ cobar2Le n D`
(`D ≥ 1`, `grDiff2 n r = 0`) modulo `grDiff1 n (cobar1Le n D)`:
1. `toXi1` / `fromXi1` transport between `V_B = ℤ₂[ξ_{n+1}]⁺` and `ℤ₂[ξ₁]⁺ = Q₁`.
2. Classification of `proj2 n .B .A r'` via `extractA`, `hn.h1_span`, and `theorem_base_q1.h1_span`.
3. Classification of `proj2 n .B .B r'` via `toXi1`/`fromXi1` and `theorem_base_q1.h2_span`.
4. Main theorem `kunneth_h2_normal_form`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H2Span

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams
open HopfInvariantOne.Specs.SubCobarStepQn
open HopfInvariantOne.Impl.ExtCobar.SubCobarBaseQ1

/-! ### Section 1: Basis elements and `grDiff1` degree preservation -/

/-- `V_B ⊗ V_A` basis element `[ξ_{n+1}^{2^j} | ξ₁^{2^i}]`. -/
noncomputable def xiSuccHB (n j i : ℕ) : CobarTerm 2 :=
  (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n j) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2)

/-- `V_B ⊗ V_B` basis element `[ξ_{n+1}^{2^k} | ξ_{n+1}^{2^j}]`. -/
noncomputable def xiSuccPair (n k j : ℕ) : CobarTerm 2 :=
  (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n k) ⊗ₜ[ZMod 2] xiSuccPowTwo n j : CobarTerm 2)

lemma cobar2DegProj_idem (n D : ℕ) (w : CobarTerm 2) :
    cobar2DegProj n D (cobar2DegProj n D w) = cobar2DegProj n D w := by
  have haug : ∀ k₁ k₂ (a : milnorAugIdeal),
      augDegProj n k₁ (augDegProj n k₂ a) = if k₁ = k₂ then augDegProj n k₂ a else 0 := by
    intro k₁ k₂ a
    by_cases h12 : k₁ = k₂
    · subst h12; rw [if_pos rfl]
      apply Subtype.ext; ext d
      change MvPolynomial.coeff d (polyDegProj n k₁ (polyDegProj n k₁ a.1)) =
        MvPolynomial.coeff d (polyDegProj n k₁ a.1)
      rw [coeff_polyDegProj, coeff_polyDegProj]; split_ifs <;> rfl
    · rw [if_neg h12]
      apply Subtype.ext; ext d
      change MvPolynomial.coeff d (polyDegProj n k₁ (polyDegProj n k₂ a.1)) = 0
      rw [coeff_polyDegProj, coeff_polyDegProj]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) h12
      · rfl
      · rfl
  induction w using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | tmul u b =>
    induction u using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, LinearMap.map_zero]
    | tmul r a =>
      have hr : (r : ZMod 2) = 0 ∨ (r : ZMod 2) = 1 := zmod2_eq_one_or_zero r
      rcases hr with hr0 | hr1
      · change cobar2DegProj n D (cobar2DegProj n D (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b)) =
          cobar2DegProj n D (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b)
        rw [hr0, TensorProduct.zero_tmul, TensorProduct.zero_tmul, LinearMap.map_zero,
          LinearMap.map_zero]
      · change cobar2DegProj n D (cobar2DegProj n D (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b)) =
          cobar2DegProj n D (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b)
        rw [hr1, cobar2DegProj_tmul, map_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [cobar2DegProj_tmul, Finset.sum_eq_single p]
        · rw [haug, if_pos rfl, haug, if_pos rfl]
        · intro q hq hqp
          rw [haug, if_neg hqp, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
        · intro hnot; exact absurd hp hnot
    | add u₁ u₂ hu₁ hu₂ => simp only [TensorProduct.add_tmul, LinearMap.map_add, hu₁, hu₂]
  | add x y hx hy => simp only [LinearMap.map_add, hx, hy]

lemma grDiff1_mem_and_hom {n D : ℕ} {u : CobarTerm 1}
    (hu : u ∈ cobar1Le n D) (hhom : cobar1DegProj n D u = u) :
    grDiff1 n u ∈ cobar2Le n D ∧ cobar2DegProj n D (grDiff1 n u) = grDiff1 n u := by
  have h1 := cobarDiff1_mem_and_top hu
  rw [hhom] at h1
  refine ⟨?_, ?_⟩
  · rw [← h1.2]; exact cobar2DegProj_mem_cobar2Le h1.1
  · rw [← h1.2]; exact cobar2DegProj_idem n D (cobarDiff 1 u)

lemma cobar1DegProj_mem_cobar1Le {n D : ℕ} {u : CobarTerm 1} (hu : u ∈ subCobar1 (n + 1)) :
    cobar1DegProj n D u ∈ cobar1Le n D := by
  refine Submodule.span_induction
    (p := fun u _ => cobar1DegProj n D u ∈ cobar1Le n D) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨a, ha, rfl⟩
    change ((1 : ZMod 2) ⊗ₜ[ZMod 2] augDegProj n D a : CobarTerm 1) ∈ cobar1Le n D
    refine Submodule.subset_span ⟨augDegProj n D a, ?_, rfl⟩
    rw [mem_augDegLe]
    refine ⟨?_, fun d hd => ?_⟩
    · rw [mem_milnorSubalg_iff]
      intro d hd v hv
      rw [MvPolynomial.mem_support_iff] at hd
      change MvPolynomial.coeff d (polyDegProj n D a.1) ≠ 0 at hd
      rw [coeff_polyDegProj] at hd
      split_ifs at hd
      · exact (mem_milnorSubalg_iff (n + 1) a.1).mp ha d (MvPolynomial.mem_support_iff.mpr hd) v hv
      · exact (hd rfl).elim
    · rw [MvPolynomial.mem_support_iff] at hd
      change MvPolynomial.coeff d (polyDegProj n D a.1) ≠ 0 at hd
      rw [coeff_polyDegProj] at hd
      split_ifs at hd with h
      · omega
      · exact (hd rfl).elim
  · change cobar1DegProj n D 0 ∈ cobar1Le n D
    rw [LinearMap.map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [LinearMap.map_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [LinearMap.map_smul]; exact Submodule.smul_mem _ r hx

lemma cobar1DegProj_idem (n D : ℕ) (u : CobarTerm 1) :
    cobar1DegProj n D (cobar1DegProj n D u) = cobar1DegProj n D u := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | tmul r a =>
    change r ⊗ₜ[ZMod 2] augDegProj n D (augDegProj n D a) = r ⊗ₜ[ZMod 2] augDegProj n D a
    congr 1; apply Subtype.ext; ext d
    change MvPolynomial.coeff d (polyDegProj n D (polyDegProj n D a.1)) =
      MvPolynomial.coeff d (polyDegProj n D a.1)
    rw [coeff_polyDegProj, coeff_polyDegProj]
    split_ifs <;> rfl
  | add x y hx hy => simp only [LinearMap.map_add, hx, hy]

/-! ### Section 2: Transport `toXi1` / `fromXi1` between `V_B = ℤ₂[ξ_{n+1}]⁺` and `Q₁ = ℤ₂[ξ₁]⁺` -/

/-- Algebra homomorphism `A* → A*` sending `ξ_{n+1} ↦ ξ₁` and all other generators to `0`. -/
noncomputable def toXi1Alg (n : ℕ) : MilnorDual →ₐ[ZMod 2] MilnorDual :=
  MvPolynomial.aeval (fun v : ℕ+ => if v = vIdx n then xi 1 else 0)

/-- Algebra homomorphism `A* → A*` sending `ξ₁ ↦ ξ_{n+1}` and all other generators to `0`. -/
noncomputable def fromXi1Alg (n : ℕ) : MilnorDual →ₐ[ZMod 2] MilnorDual :=
  MvPolynomial.aeval (fun v : ℕ+ => if v = (1 : ℕ+) then xi (n + 1) else 0)

lemma toXi1Alg_xi_succ (n : ℕ) : toXi1Alg n (xi (n + 1)) = xi 1 := by
  rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
    toXi1Alg, MvPolynomial.aeval_X, if_pos rfl]

lemma fromXi1Alg_xi_one (n : ℕ) : fromXi1Alg n (xi 1) = xi (n + 1) := by
  rw [xi_pos Nat.one_pos, fromXi1Alg, MvPolynomial.aeval_X]
  simp

lemma milnorCounit_toXi1Alg (n : ℕ) (p : MilnorDual) :
    milnorCounit (toXi1Alg n p) = milnorCounit p := by
  have h : milnorCounit.comp (toXi1Alg n) = milnorCounit := by
    apply MvPolynomial.algHom_ext; intro v
    simp only [AlgHom.comp_apply, toXi1Alg, MvPolynomial.aeval_X, milnorCounit_xi_pos]
    split_ifs
    · rw [xi_pos Nat.one_pos, milnorCounit_xi_pos]
    · exact map_zero milnorCounit
  exact AlgHom.congr_fun h p

lemma milnorCounit_fromXi1Alg (n : ℕ) (p : MilnorDual) :
    milnorCounit (fromXi1Alg n p) = milnorCounit p := by
  have h : milnorCounit.comp (fromXi1Alg n) = milnorCounit := by
    apply MvPolynomial.algHom_ext; intro v
    simp only [AlgHom.comp_apply, fromXi1Alg, MvPolynomial.aeval_X, milnorCounit_xi_pos]
    split_ifs
    · rw [xi_pos (Nat.succ_pos n), milnorCounit_xi_pos]
    · exact map_zero milnorCounit
  exact AlgHom.congr_fun h p

lemma toXi1Alg_mem_subalg1 (n : ℕ) (p : MilnorDual) : toXi1Alg n p ∈ milnorSubalg 1 := by
  induction p using MvPolynomial.induction_on with
  | h_C c =>
    rw [toXi1Alg, MvPolynomial.aeval_C]; exact Subalgebra.algebraMap_mem _ c
  | h_add p q hp hq =>
    rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | h_X p v hp =>
    rw [map_mul]; refine Subalgebra.mul_mem _ hp ?_
    rw [toXi1Alg, MvPolynomial.aeval_X]
    split_ifs
    · rw [mem_milnorSubalg_iff]
      intro d hd w hw
      rw [xi_pos Nat.one_pos, MvPolynomial.support_X, Finset.mem_singleton] at hd
      subst hd
      by_cases hw1 : w = 1
      · subst hw1; exact le_rfl
      · exfalso; exact hw (Finsupp.single_eq_of_ne (Ne.symm hw1))
    · exact Subalgebra.zero_mem _

lemma fromXi1Alg_mem_subalg (n : ℕ) (p : MilnorDual) : fromXi1Alg n p ∈ milnorSubalg (n + 1) := by
  induction p using MvPolynomial.induction_on with
  | h_C c =>
    rw [fromXi1Alg, MvPolynomial.aeval_C]; exact Subalgebra.algebraMap_mem _ c
  | h_add p q hp hq =>
    rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | h_X p v hp =>
    rw [map_mul]; refine Subalgebra.mul_mem _ hp ?_
    rw [fromXi1Alg, MvPolynomial.aeval_X]
    split_ifs
    · rw [mem_milnorSubalg_iff]
      intro d hd w hw
      rw [xi_pos (Nat.succ_pos n), MvPolynomial.support_X, Finset.mem_singleton] at hd
      subst hd
      by_cases hwn : w = vIdx n
      · subst hwn; exact le_rfl
      · exfalso; exact hw (Finsupp.single_eq_of_ne (Ne.symm hwn))
    · exact Subalgebra.zero_mem _

/-- Induced linear map `toXi1Aug n : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal`. -/
noncomputable def toXi1Aug (n : ℕ) : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal where
  toFun a := ⟨toXi1Alg n a.1, by
    change milnorCounit (toXi1Alg n a.1) = 0
    rw [milnorCounit_toXi1Alg]; exact a.2⟩
  map_add' a b := by apply Subtype.ext; exact map_add (toXi1Alg n) a.1 b.1
  map_smul' r a := by apply Subtype.ext; exact map_smul (toXi1Alg n) r a.1

/-- Induced linear map `fromXi1Aug n : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal`. -/
noncomputable def fromXi1Aug (n : ℕ) : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal where
  toFun a := ⟨fromXi1Alg n a.1, by
    change milnorCounit (fromXi1Alg n a.1) = 0
    rw [milnorCounit_fromXi1Alg]; exact a.2⟩
  map_add' a b := by apply Subtype.ext; exact map_add (fromXi1Alg n) a.1 b.1
  map_smul' r a := by apply Subtype.ext; exact map_smul (fromXi1Alg n) r a.1

noncomputable def toXi1Cobar1 (n : ℕ) : CobarTerm 1 →ₗ[ZMod 2] CobarTerm 1 :=
  TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (toXi1Aug n)

noncomputable def toXi1Cobar2 (n : ℕ) : CobarTerm 2 →ₗ[ZMod 2] CobarTerm 2 :=
  TensorProduct.map (toXi1Cobar1 n) (toXi1Aug n)

noncomputable def toXi1Cobar3 (n : ℕ) : CobarTerm 3 →ₗ[ZMod 2] CobarTerm 3 :=
  TensorProduct.map (toXi1Cobar2 n) (toXi1Aug n)

noncomputable def fromXi1Cobar1 (n : ℕ) : CobarTerm 1 →ₗ[ZMod 2] CobarTerm 1 :=
  TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (fromXi1Aug n)

noncomputable def fromXi1Cobar2 (n : ℕ) : CobarTerm 2 →ₗ[ZMod 2] CobarTerm 2 :=
  TensorProduct.map (fromXi1Cobar1 n) (fromXi1Aug n)

lemma fromXi1Aug_toXi1Aug_projB (n : ℕ) (a : milnorAugIdeal) :
    fromXi1Aug n (toXi1Aug n (augProjB n a)) = augProjB n a := by
  apply Subtype.ext
  change fromXi1Alg n (toXi1Alg n (augProjB n a).1) = (augProjB n a).1
  have hsum : (augProjB n a).1 =
      ∑ d ∈ (augProjB n a).1.support,
        MvPolynomial.coeff d (augProjB n a).1 • xi (n + 1) ^ (d (vIdx n)) := by
    conv_lhs => rw [(augProjB n a).1.as_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_cond : d (vIdx n) ≠ 0 ∧ d.erase (vIdx n) = 0 := by
      rw [MvPolynomial.mem_support_iff, coeff_augProjB] at hd
      split_ifs at hd with h
      · exact h
      · exact (hd rfl).elim
    have hd_eq : d = Finsupp.single (vIdx n) (d (vIdx n)) := by
      ext v
      by_cases hv : v = vIdx n
      · subst hv; simp
      · have h0 : d v = 0 := by
          have := congrArg (fun f : ℕ+ →₀ ℕ => f v) hd_cond.2
          dsimp only at this
          rwa [Finsupp.erase_ne hv, Finsupp.zero_apply] at this
        rw [h0, Finsupp.single_eq_of_ne (Ne.symm hv)]
    rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one, ← hd_eq]
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, map_smul, map_pow, map_pow, toXi1Alg_xi_succ, fromXi1Alg_xi_one]

lemma toXi1_intertwines_grBarComul (n : ℕ) (a : milnorAugIdeal) :
    TensorProduct.map (toXi1Aug n) (toXi1Aug n) (grBarComul n (augProjB n a)) =
      milnorBarComul (toXi1Aug n (augProjB n a)) := by
  have halg : Algebra.TensorProduct.map (toXi1Alg n) (toXi1Alg n) (grComul n (augProjB n a).1) =
      milnorComul (toXi1Alg n (augProjB n a).1) := by
    have hsum : (augProjB n a).1 =
        ∑ d ∈ (augProjB n a).1.support,
          MvPolynomial.coeff d (augProjB n a).1 • xi (n + 1) ^ (d (vIdx n)) := by
      conv_lhs => rw [(augProjB n a).1.as_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_cond : d (vIdx n) ≠ 0 ∧ d.erase (vIdx n) = 0 := by
        rw [MvPolynomial.mem_support_iff, coeff_augProjB] at hd
        split_ifs at hd with h
        · exact h
        · exact (hd rfl).elim
      have hd_eq : d = Finsupp.single (vIdx n) (d (vIdx n)) := by
        ext v
        by_cases hv : v = vIdx n
        · subst hv; simp
        · have h0 : d v = 0 := by
            have := congrArg (fun f : ℕ+ →₀ ℕ => f v) hd_cond.2
            dsimp only at this
            rwa [Finsupp.erase_ne hv, Finsupp.zero_apply] at this
          rw [h0, Finsupp.single_eq_of_ne (Ne.symm hv)]
      rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one, ← hd_eq]
    rw [hsum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_smul, map_smul, map_smul, map_smul, map_pow, map_pow, map_pow, map_pow,
      toXi1Alg_xi_succ, grComul_xi_succ, milnorComul_xi_one, map_add,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, toXi1Alg_xi_succ, map_one]
  have haug_comm : ∀ p : MilnorDual, toXi1Aug n (augProj p) = augProj (toXi1Alg n p) := by
    intro p; apply Subtype.ext
    change toXi1Alg n (p - MvPolynomial.C (milnorCounit p)) =
      toXi1Alg n p - MvPolynomial.C (milnorCounit (toXi1Alg n p))
    rw [map_sub, milnorCounit_toXi1Alg]
    congr 1
    exact AlgHom.commutes (toXi1Alg n) (milnorCounit p)
  have hstep : ∀ t : MilnorDual ⊗[ZMod 2] MilnorDual,
      TensorProduct.map (toXi1Aug n) (toXi1Aug n) (TensorProduct.map augProj augProj t) =
      TensorProduct.map augProj augProj
        (Algebra.TensorProduct.map (toXi1Alg n) (toXi1Alg n) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [LinearMap.map_zero, map_zero]
    | tmul p q =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        TensorProduct.map_tmul, haug_comm, haug_comm]
    | add x y hx hy => simp only [LinearMap.map_add, map_add, hx, hy]
  change TensorProduct.map (toXi1Aug n) (toXi1Aug n)
      (TensorProduct.map augProj augProj (grComul n (augProjB n a).1)) =
    TensorProduct.map augProj augProj (milnorComul (toXi1Alg n (augProjB n a).1))
  rw [hstep, halg]

lemma fromXi1_intertwines_milnorBarComul (n : ℕ) (a : milnorAugIdeal) (ha : a.1 ∈ milnorSubalg 1) :
    TensorProduct.map (fromXi1Aug n) (fromXi1Aug n) (milnorBarComul a) =
      grBarComul n (fromXi1Aug n a) := by
  have halg : ∀ p ∈ milnorSubalg 1,
      Algebra.TensorProduct.map (fromXi1Alg n) (fromXi1Alg n) (milnorComul p) =
      grComul n (fromXi1Alg n p) := by
    intro p hp
    have hsum : p = ∑ d ∈ p.support, MvPolynomial.coeff d p • xi 1 ^ (d (1 : ℕ+)) := by
      conv_lhs => rw [p.as_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_eq : d = Finsupp.single (1 : ℕ+) (d (1 : ℕ+)) := by
        ext v
        by_cases hv : v = 1
        · subst hv; simp
        · have h0 : d v = 0 := by
            by_contra hne
            have hle := (mem_milnorSubalg_iff 1 p).mp hp d hd v hne
            have : (v : ℕ) = 1 := by have := v.pos; omega
            exact hv (Subtype.ext this)
          rw [h0, Finsupp.single_eq_of_ne (Ne.symm hv)]
      rw [xi_pos Nat.one_pos, show (⟨1, Nat.one_pos⟩ : ℕ+) = (1 : ℕ+) from rfl,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one, ← hd_eq]
    rw [hsum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_smul, map_smul, map_smul, map_smul, map_pow, map_pow, map_pow, map_pow,
      fromXi1Alg_xi_one, milnorComul_xi_one, grComul_xi_succ, map_add,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, fromXi1Alg_xi_one, map_one]
  have haug_comm : ∀ p : MilnorDual, fromXi1Aug n (augProj p) = augProj (fromXi1Alg n p) := by
    intro p; apply Subtype.ext
    change fromXi1Alg n (p - MvPolynomial.C (milnorCounit p)) =
      fromXi1Alg n p - MvPolynomial.C (milnorCounit (fromXi1Alg n p))
    rw [map_sub, milnorCounit_fromXi1Alg]
    congr 1
    exact AlgHom.commutes (fromXi1Alg n) (milnorCounit p)
  have hstep : ∀ t : MilnorDual ⊗[ZMod 2] MilnorDual,
      TensorProduct.map (fromXi1Aug n) (fromXi1Aug n) (TensorProduct.map augProj augProj t) =
      TensorProduct.map augProj augProj
        (Algebra.TensorProduct.map (fromXi1Alg n) (fromXi1Alg n) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [LinearMap.map_zero, map_zero]
    | tmul p q =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        TensorProduct.map_tmul, haug_comm, haug_comm]
    | add x y hx hy => simp only [LinearMap.map_add, map_add, hx, hy]
  change TensorProduct.map (fromXi1Aug n) (fromXi1Aug n)
      (TensorProduct.map augProj augProj (milnorComul a.1)) =
    TensorProduct.map augProj augProj (grComul n (fromXi1Alg n a.1))
  rw [hstep, halg a.1 ha]

lemma fromXi1Cobar2_cobarDiff1 (n : ℕ) {v : CobarTerm 1} (hv : v ∈ subCobar1 1) :
    fromXi1Cobar2 n (cobarDiff 1 v) = grDiff1 n (fromXi1Cobar1 n v) := by
  refine Submodule.span_induction
    (p := fun v _ => fromXi1Cobar2 n (cobarDiff 1 v) = grDiff1 n (fromXi1Cobar1 n v))
    ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨a, ha, rfl⟩
    have hcomm : ∀ t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal,
        fromXi1Cobar2 n ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] t)) =
        (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] TensorProduct.map (fromXi1Aug n) (fromXi1Aug n) t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero]
      | tmul x y =>
        rw [TensorProduct.assoc_symm_tmul, fromXi1Cobar2, TensorProduct.map_tmul, fromXi1Cobar1,
          TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.map_tmul,
          TensorProduct.assoc_symm_tmul]
      | add x y hx hy =>
        simp only [TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add, hx, hy]
    change fromXi1Cobar2 n (((0 : CobarTerm 1) ⊗ₜ[ZMod 2] a : CobarTerm 2) +
      (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul a)) =
      (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] grBarComul n (fromXi1Aug n a))
    rw [TensorProduct.zero_tmul, zero_add, hcomm, fromXi1_intertwines_milnorBarComul n a ha]
  · simp only [LinearMap.map_zero]
  · intro x y _ _ hx hy; simp only [LinearMap.map_add, hx, hy]
  · intro r x _ hx; simp only [LinearMap.map_smul, hx]

lemma toXi1Cobar3_grDiff2_projBB (n : ℕ) (w : CobarTerm 2) :
    toXi1Cobar3 n (grDiff2 n (proj2 n .B .B w)) = cobarDiff 2 (toXi1Cobar2 n (proj2 n .B .B w)) := by
  have h1 : ∀ t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal,
      toXi1Cobar2 n ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] t)) =
      (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] TensorProduct.map (toXi1Aug n) (toXi1Aug n) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero]
    | tmul x y =>
      rw [TensorProduct.assoc_symm_tmul, toXi1Cobar2, TensorProduct.map_tmul, toXi1Cobar1,
        TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.map_tmul,
        TensorProduct.assoc_symm_tmul]
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add, hx, hy]
  have h2 : ∀ (u : CobarTerm 1) (t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal),
      toXi1Cobar3 n ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (u ⊗ₜ[ZMod 2] t)) =
      (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (toXi1Cobar1 n u ⊗ₜ[ZMod 2] TensorProduct.map (toXi1Aug n) (toXi1Aug n) t) := by
    intro u t
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero]
    | tmul x y =>
      rw [TensorProduct.assoc_symm_tmul, toXi1Cobar3, TensorProduct.map_tmul, toXi1Cobar2,
        TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul]
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add, hx, hy]
  induction w using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | tmul u b =>
    induction u using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, LinearMap.map_zero]
    | tmul r a =>
      have hr : (r : ZMod 2) = 0 ∨ (r : ZMod 2) = 1 := zmod2_eq_one_or_zero r
      rcases hr with hr0 | hr1
      · change toXi1Cobar3 n (grDiff2 n (proj2 n .B .B (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b))) =
          cobarDiff 2 (toXi1Cobar2 n (proj2 n .B .B (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b)))
        rw [hr0, TensorProduct.zero_tmul, TensorProduct.zero_tmul, LinearMap.map_zero,
          LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero]
      · change toXi1Cobar3 n (grDiff2 n (proj2 n .B .B (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b))) =
          cobarDiff 2 (toXi1Cobar2 n (proj2 n .B .B (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b)))
        rw [hr1, proj2_tmul, grDiff2_eq_left_add_right, LinearMap.map_add]
        have hL : toXi1Cobar3 n (grDiff2Left n (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjK n .B a) ⊗ₜ[ZMod 2] augProjK n .B b)) =
            cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] toXi1Aug n (augProjB n a)) ⊗ₜ[ZMod 2]
              toXi1Aug n (augProjB n b) := by
          rw [grDiff2Left, TensorProduct.map_tmul, LinearMap.id_apply, toXi1Cobar3,
            TensorProduct.map_tmul]
          congr 1
          change toXi1Cobar2 n ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
            ((1 : ZMod 2) ⊗ₜ[ZMod 2] grBarComul n (augProjB n a))) =
            ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] toXi1Aug n (augProjB n a) : CobarTerm 2) +
            (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
              ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (toXi1Aug n (augProjB n a)))
          rw [TensorProduct.zero_tmul, zero_add, h1, toXi1_intertwines_grBarComul]
        have hR : toXi1Cobar3 n (grDiff2Right n (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjK n .B a) ⊗ₜ[ZMod 2] augProjK n .B b)) =
            (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
              (((1 : ZMod 2) ⊗ₜ[ZMod 2] toXi1Aug n (augProjB n a)) ⊗ₜ[ZMod 2]
                milnorBarComul (toXi1Aug n (augProjB n b))) := by
          rw [grDiff2Right, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
          change toXi1Cobar3 n ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
            (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjB n a) ⊗ₜ[ZMod 2] grBarComul n (augProjB n b))) = _
          rw [h2, toXi1_intertwines_grBarComul]
          rfl
        rw [hL, hR]
        rw [toXi1Cobar2, TensorProduct.map_tmul, toXi1Cobar1, TensorProduct.map_tmul, LinearMap.id_apply]
        rfl
    | add u₁ u₂ hu₁ hu₂ => simp only [TensorProduct.add_tmul, LinearMap.map_add, hu₁, hu₂]
  | add x y hx hy => simp only [LinearMap.map_add, hx, hy]

lemma toXi1Cobar2_mem_subCobar2_one (n : ℕ) (w : CobarTerm 2) :
    toXi1Cobar2 n w ∈ subCobar2 1 := by
  induction w using TensorProduct.induction_on with
  | zero => rw [LinearMap.map_zero]; exact Submodule.zero_mem _
  | tmul u b =>
    induction u using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, LinearMap.map_zero]; exact Submodule.zero_mem _
    | tmul r a =>
      have hr : (r : ZMod 2) = 0 ∨ (r : ZMod 2) = 1 := zmod2_eq_one_or_zero r
      rcases hr with hr0 | hr1
      · change toXi1Cobar2 n (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ∈ subCobar2 1
        rw [hr0, TensorProduct.zero_tmul, TensorProduct.zero_tmul, LinearMap.map_zero]
        exact Submodule.zero_mem _
      · change toXi1Cobar2 n (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ∈ subCobar2 1
        rw [hr1, toXi1Cobar2, TensorProduct.map_tmul, toXi1Cobar1, TensorProduct.map_tmul,
          LinearMap.id_apply]
        exact Submodule.subset_span ⟨toXi1Aug n a, toXi1Aug n b,
          toXi1Alg_mem_subalg1 n a.1, toXi1Alg_mem_subalg1 n b.1, rfl⟩
    | add u₁ u₂ hu₁ hu₂ =>
      rw [TensorProduct.add_tmul, LinearMap.map_add]; exact Submodule.add_mem _ hu₁ hu₂
  | add x y hx hy => rw [LinearMap.map_add]; exact Submodule.add_mem _ hx hy

lemma fromXi1Cobar2_toXi1Cobar2_projBB (n : ℕ) (w : CobarTerm 2) :
    fromXi1Cobar2 n (toXi1Cobar2 n (proj2 n .B .B w)) = proj2 n .B .B w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | tmul u b =>
    induction u using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, LinearMap.map_zero]
    | tmul r a =>
      have hr : (r : ZMod 2) = 0 ∨ (r : ZMod 2) = 1 := zmod2_eq_one_or_zero r
      rcases hr with hr0 | hr1
      · change fromXi1Cobar2 n (toXi1Cobar2 n (proj2 n .B .B (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b))) =
          proj2 n .B .B (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b)
        rw [hr0, TensorProduct.zero_tmul, TensorProduct.zero_tmul, LinearMap.map_zero,
          LinearMap.map_zero, LinearMap.map_zero]
      · change fromXi1Cobar2 n (toXi1Cobar2 n (proj2 n .B .B (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b))) =
          proj2 n .B .B (((r : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b)
        rw [hr1, proj2_tmul, toXi1Cobar2, TensorProduct.map_tmul, toXi1Cobar1,
          TensorProduct.map_tmul, LinearMap.id_apply, fromXi1Cobar2, TensorProduct.map_tmul,
          fromXi1Cobar1, TensorProduct.map_tmul, LinearMap.id_apply]
        change (((1 : ZMod 2) ⊗ₜ[ZMod 2] fromXi1Aug n (toXi1Aug n (augProjB n a))) ⊗ₜ[ZMod 2]
          fromXi1Aug n (toXi1Aug n (augProjB n b)) : CobarTerm 2) = _
        rw [fromXi1Aug_toXi1Aug_projB, fromXi1Aug_toXi1Aug_projB]
        rfl
    | add u₁ u₂ hu₁ hu₂ => simp only [TensorProduct.add_tmul, LinearMap.map_add, hu₁, hu₂]
  | add x y hx hy => simp only [LinearMap.map_add, hx, hy]

lemma fromXi1Cobar1_mem_subCobar1 (n : ℕ) (v : CobarTerm 1) :
    fromXi1Cobar1 n v ∈ subCobar1 (n + 1) := by
  induction v using TensorProduct.induction_on with
  | zero => rw [LinearMap.map_zero]; exact Submodule.zero_mem _
  | tmul r a =>
    have hr : (r : ZMod 2) = 0 ∨ (r : ZMod 2) = 1 := zmod2_eq_one_or_zero r
    rcases hr with hr0 | hr1
    · change fromXi1Cobar1 n ((r : ZMod 2) ⊗ₜ[ZMod 2] a) ∈ subCobar1 (n + 1)
      rw [hr0, TensorProduct.zero_tmul, LinearMap.map_zero]; exact Submodule.zero_mem _
    · change fromXi1Cobar1 n ((r : ZMod 2) ⊗ₜ[ZMod 2] a) ∈ subCobar1 (n + 1)
      rw [hr1, fromXi1Cobar1, TensorProduct.map_tmul, LinearMap.id_apply]
      exact Submodule.subset_span ⟨fromXi1Aug n a, fromXi1Alg_mem_subalg n a.1, rfl⟩
  | add x y hx hy => rw [LinearMap.map_add]; exact Submodule.add_mem _ hx hy

/-! ### Section 3: Classification of `V_B ⊗ V_A` and `V_B ⊗ V_B` -/

/-- Coefficient of `ξ_{n+1}^D` in an augmentation-ideal element. -/
noncomputable def coeffB (n D : ℕ) : milnorAugIdeal →ₗ[ZMod 2] ZMod 2 where
  toFun b := MvPolynomial.coeff (Finsupp.single (vIdx n) D) b.1
  map_add' x y := MvPolynomial.coeff_add _ x.1 y.1
  map_smul' r x := by
    change MvPolynomial.coeff _ (r • x.1) = r * MvPolynomial.coeff _ x.1
    rw [MvPolynomial.coeff_smul, smul_eq_mul]

lemma coeffB_xiSuccPow (n D : ℕ) (hD : 1 ≤ D) : coeffB n D (xiSuccPow n D hD) = 1 := by
  change MvPolynomial.coeff (Finsupp.single (vIdx n) D) (xi (n + 1) ^ D) = 1
  rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, if_pos rfl]

lemma augProjB_augDegProj_eq_smul {n D : ℕ} (hD : 1 ≤ D) (b : milnorAugIdeal) :
    augProjB n (augDegProj n D b) = coeffB n D b • xiSuccPow n D hD := by
  apply Subtype.ext; ext d
  rw [coeff_augProjB]
  change (if d (vIdx n) ≠ 0 ∧ d.erase (vIdx n) = 0 then MvPolynomial.coeff d (polyDegProj n D b.1) else 0) =
    MvPolynomial.coeff d (coeffB n D b • (xi (n + 1) ^ D))
  rw [coeff_polyDegProj, MvPolynomial.coeff_smul, smul_eq_mul, xi_pos (Nat.succ_pos n),
    show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases hsing : Finsupp.single (vIdx n) D = d
  · subst hsing
    rw [if_pos rfl, mul_one, if_pos, if_pos (Finsupp.single_eq_same)]
    · rfl
    · refine ⟨by rw [Finsupp.single_eq_same]; omega, ?_⟩
      ext v; by_cases hv : v = vIdx n
      · subst hv; exact Finsupp.erase_same
      · rw [Finsupp.erase_ne hv, Finsupp.single_eq_of_ne (Ne.symm hv), Finsupp.zero_apply]
  · rw [if_neg hsing, mul_zero]
    split_ifs with hcond hdeg
    · exfalso; apply hsing; ext v
      by_cases hv : v = vIdx n
      · subst hv; rw [Finsupp.single_eq_same, hdeg]
      · have := congrArg (fun f : ℕ+ →₀ ℕ => f v) hcond.2
        dsimp only at this
        rw [Finsupp.erase_ne hv, Finsupp.zero_apply] at this
        rw [this, Finsupp.single_eq_of_ne (Ne.symm hv)]
    · rfl
    · rfl

/-- Extract the `V_A` factor paired with `ξ_{n+1}^D` in `proj2 n .B .A w`. -/
noncomputable def extractA (n D : ℕ) : CobarTerm 2 →ₗ[ZMod 2] milnorAugIdeal :=
  TensorProduct.lift
    { toFun := fun u =>
        (TensorProduct.lid (ZMod 2) (ZMod 2) (TensorProduct.map LinearMap.id (coeffB n D) u)) •
          augProjA n
      map_add' := fun u₁ u₂ => by
        dsimp only
        rw [LinearMap.map_add, (TensorProduct.lid (ZMod 2) (ZMod 2)).map_add, add_smul]
      map_smul' := fun r u => by
        dsimp only
        rw [LinearMap.map_smul, (TensorProduct.lid (ZMod 2) (ZMod 2)).map_smul, smul_smul,
          smul_eq_mul, RingHom.id_apply] }

lemma extractA_tmul (n D : ℕ) (b a : milnorAugIdeal) :
    extractA n D (((1 : ZMod 2) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] a : CobarTerm 2) =
      coeffB n D b • augProjA n a := by
  change ((TensorProduct.lid (ZMod 2) (ZMod 2))
    ((TensorProduct.map LinearMap.id (coeffB n D)) ((1 : ZMod 2) ⊗ₜ[ZMod 2] b))) • augProjA n a = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul, one_smul]

lemma proj2_BA_eq_tmul {n D : ℕ} (hD : 1 ≤ D) {w : CobarTerm 2}
    (hw : cobar2DegProj n D w = w) :
    proj2 n .B .A w =
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPow n D hD) ⊗ₜ[ZMod 2] extractA n D w : CobarTerm 2) := by
  rw [← hw]
  have h0 : ∀ x : CobarTerm 2,
      proj2 n .B .A (cobar2DegProj n D x) =
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPow n D hD) ⊗ₜ[ZMod 2]
          extractA n D (cobar2DegProj n D x) : CobarTerm 2) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [LinearMap.map_zero, TensorProduct.tmul_zero]
    | tmul u a =>
      induction u using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, LinearMap.map_zero, TensorProduct.tmul_zero]
      | tmul r b =>
        have hr : (r : ZMod 2) = 0 ∨ (r : ZMod 2) = 1 := zmod2_eq_one_or_zero r
        rcases hr with hr0 | hr1
        · change proj2 n .B .A (cobar2DegProj n D (((r : ZMod 2) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] a)) =
            (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPow n D hD) ⊗ₜ[ZMod 2]
              extractA n D (cobar2DegProj n D (((r : ZMod 2) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] a)))
          rw [hr0, TensorProduct.zero_tmul, TensorProduct.zero_tmul, LinearMap.map_zero,
            LinearMap.map_zero, LinearMap.map_zero, TensorProduct.tmul_zero]
        · change proj2 n .B .A (cobar2DegProj n D (((r : ZMod 2) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] a)) =
            (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPow n D hD) ⊗ₜ[ZMod 2]
              extractA n D (cobar2DegProj n D (((r : ZMod 2) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] a)))
          rw [hr1, cobar2DegProj_tmul, map_sum, map_sum, TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mem_range] at hp
          rw [proj2_tmul, extractA_tmul]
          by_cases hpD : p = D
          · subst hpD
            change (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjB n (augDegProj n p b)) ⊗ₜ[ZMod 2]
                augProjA n (augDegProj n (p - p) a) : CobarTerm 2) = _
            rw [augProjB_augDegProj_eq_smul hD b]
            have hcb : coeffB n p (augDegProj n p b) = coeffB n p b := by
              change MvPolynomial.coeff (Finsupp.single (vIdx n) p) (polyDegProj n p b.1) = _
              rw [coeff_polyDegProj, Finsupp.single_eq_same, if_pos rfl]
              rfl
            rw [hcb, TensorProduct.tmul_smul, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
          · have hDp : 1 ≤ D - p := by omega
            rw [augProjK, augProjA_eq_zero_of_deg_pos hDp a, smul_zero, TensorProduct.tmul_zero,
              TensorProduct.tmul_zero]
      | add u₁ u₂ hu₁ hu₂ =>
        simp only [TensorProduct.add_tmul, LinearMap.map_add, TensorProduct.tmul_add, hu₁, hu₂]
    | add x y hx hy =>
      simp only [LinearMap.map_add, TensorProduct.tmul_add, hx, hy]
  exact h0 w

lemma extractA_mem_augDegLe_zero {n D : ℕ} {w : CobarTerm 2} (hw : w ∈ cobar2Le n D) :
    extractA n D w ∈ augDegLe n 0 := by
  refine Submodule.span_induction (p := fun w _ => extractA n D w ∈ augDegLe n 0) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨p, q, b, a, _, _, ha, rfl⟩
    rw [extractA_tmul]
    refine Submodule.smul_mem _ _ ?_
    have ha' := augProjK_mem_augDegLe .A ha
    rw [mem_augDegLe] at ha' ⊢
    refine ⟨ha'.1, fun d hd => ?_⟩
    rw [MvPolynomial.mem_support_iff, coeff_augProjA] at hd
    split_ifs at hd with h0
    · omega
    · exact (hd rfl).elim
  · change extractA n D 0 ∈ augDegLe n 0
    rw [LinearMap.map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [LinearMap.map_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [LinearMap.map_smul]; exact Submodule.smul_mem _ r hx

private lemma add_pow_two_pow_tensor (x y : MilnorDual ⊗[ZMod 2] MilnorDual) (i : ℕ) :
    (x + y) ^ (2 ^ i) = x ^ (2 ^ i) + y ^ (2 ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, pow_two, pow_two, pow_two,
      mul_add, add_mul, add_mul, mul_comm (y ^ (2 ^ i)) (x ^ (2 ^ i))]
    have h2 : ∀ z : MilnorDual ⊗[ZMod 2] MilnorDual, z + z = 0 := fun z => by
      have : z + z = (1 + 1 : ZMod 2) • z := by rw [add_smul, one_smul]
      rw [this, show (1 + 1 : ZMod 2) = 0 by decide, zero_smul]
    rw [add_assoc, ← add_assoc (x ^ (2 ^ i) * y ^ (2 ^ i)), h2, zero_add]

/-- `gCocycle 1 i = hPairCocycle i (i + 1)` in `Q₁`. -/
lemma gCocycle_one_eq_hPair (i : ℕ) : gCocycle 1 i = hPairCocycle i (i + 1) := by
  have hcom2 : milnorComul (xi 2) =
      xi 2 ⊗ₜ[ZMod 2] (1 : MilnorDual) +
      (xi 1 ^ 2) ⊗ₜ[ZMod 2] xi 1 +
      (1 : MilnorDual) ⊗ₜ[ZMod 2] xi 2 := by
    have h2 : xi 2 = MvPolynomial.X (2 : ℕ+) := xi_pos (by omega)
    rw [h2]
    simp only [milnorComul, MvPolynomial.aeval_X, PNat.val_ofNat, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    simp [xi_zero, h2]
  have hpow : milnorComul (xi 2 ^ (2 ^ i)) =
      (xi 2 ^ (2 ^ i)) ⊗ₜ[ZMod 2] (1 : MilnorDual) +
      (xi 1 ^ (2 ^ (i + 1))) ⊗ₜ[ZMod 2] (xi 1 ^ (2 ^ i)) +
      (1 : MilnorDual) ⊗ₜ[ZMod 2] (xi 2 ^ (2 ^ i)) := by
    rw [map_pow, hcom2, add_pow_two_pow_tensor, add_pow_two_pow_tensor,
      Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_pow, one_pow, ← pow_mul, show 2 * 2 ^ i = 2 ^ (i + 1) by ring]
  have hbar : milnorBarComul (xiSuccPowTwo 1 i) =
      xiOnePowTwo (i + 1) ⊗ₜ[ZMod 2] xiOnePowTwo i := by
    unfold milnorBarComul
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, AlgHom.toLinearMap_apply]
    have hval : (xiSuccPowTwo 1 i).1 = xi 2 ^ (2 ^ i) := rfl
    rw [hval, hpow, LinearMap.map_add, LinearMap.map_add, TensorProduct.map_tmul,
      TensorProduct.map_tmul, TensorProduct.map_tmul]
    have h1 : augProj (1 : MilnorDual) = 0 := by
      apply Subtype.ext; change (1 : MilnorDual) - MvPolynomial.C (milnorCounit 1) = 0; simp
    have hxi : ∀ k, augProj (xi 1 ^ (2 ^ k)) = xiOnePowTwo k := fun k => by
      apply Subtype.ext
      change xi 1 ^ (2 ^ k) - MvPolynomial.C (milnorCounit (xi 1 ^ (2 ^ k))) = xi 1 ^ (2 ^ k)
      rw [map_pow, xi_pos Nat.one_pos, milnorCounit_xi_pos, zero_pow (pow_ne_zero k (by decide)),
        map_zero, sub_zero]
    rw [h1, TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add, add_zero, hxi, hxi]
  unfold gCocycle hPairCocycle
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiSuccPowTwo 1 i : CobarTerm 2) +
    (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiSuccPowTwo 1 i)) = _
  rw [TensorProduct.zero_tmul, zero_add, hbar, TensorProduct.assoc_symm_tmul]

/-- `fromXi1Cobar2 n` maps `adamsH2Cocycle 1 x` to `xiSuccPair n k j` with `j ≤ k`. -/
def adamsH2IdxToPair : AdamsH2Idx → ℕ × ℕ
  | .g i => (i + 1, i)
  | .hh i j _ _ => (j, i)

lemma adamsH2IdxToPair_injective : Function.Injective adamsH2IdxToPair := by
  intro x y h
  cases x with
  | g i =>
    cases y with
    | g i' =>
      simp only [adamsH2IdxToPair, Prod.mk.injEq] at h
      rw [h.2]
    | hh i' j' hle hne =>
      simp only [adamsH2IdxToPair, Prod.mk.injEq] at h
      exact absurd (h.1.symm.trans (congrArg (· + 1) h.2)) hne
  | hh i j hle hne =>
    cases y with
    | g i' =>
      simp only [adamsH2IdxToPair, Prod.mk.injEq] at h
      exact absurd (h.1.trans (congrArg (· + 1) h.2.symm)) hne
    | hh i' j' hle' hne' =>
      simp only [adamsH2IdxToPair, Prod.mk.injEq] at h
      cases h.1; cases h.2; rfl

lemma fromXi1Cobar2_adamsH2Cocycle_one (n : ℕ) (x : AdamsH2Idx) :
    fromXi1Cobar2 n (adamsH2Cocycle 1 x) =
      xiSuccPair n (adamsH2IdxToPair x).1 (adamsH2IdxToPair x).2 := by
  have h1 : ∀ k, fromXi1Aug n (xiOnePowTwo k) = xiSuccPowTwo n k := fun k => by
    apply Subtype.ext
    change fromXi1Alg n (xi 1 ^ (2 ^ k)) = xi (n + 1) ^ (2 ^ k)
    rw [map_pow, fromXi1Alg_xi_one]
  cases x with
  | g i =>
    change fromXi1Cobar2 n (gCocycle 1 i) = xiSuccPair n (i + 1) i
    rw [gCocycle_one_eq_hPair, hPairCocycle, fromXi1Cobar2, TensorProduct.map_tmul,
      fromXi1Cobar1, TensorProduct.map_tmul, LinearMap.id_apply, h1, h1]
    rfl
  | hh i j hle hne =>
    change fromXi1Cobar2 n (hPairCocycle i j) = xiSuccPair n j i
    rw [hPairCocycle, fromXi1Cobar2, TensorProduct.map_tmul,
      fromXi1Cobar1, TensorProduct.map_tmul, LinearMap.id_apply, h1, h1]
    rfl

lemma cobar2DegProj_xiSuccPair (n D k j : ℕ) :
    cobar2DegProj n D (xiSuccPair n k j) =
      if 2 ^ k + 2 ^ j = D then xiSuccPair n k j else 0 := by
  have haug : ∀ m p, augDegProj n p (xiSuccPowTwo n m) =
      if p = 2 ^ m then xiSuccPowTwo n m else 0 := by
    intro m p
    apply Subtype.ext; ext d
    change MvPolynomial.coeff d (polyDegProj n p (xi (n + 1) ^ (2 ^ m))) = _
    rw [coeff_polyDegProj, xi_pos (Nat.succ_pos n),
      show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    by_cases hsing : Finsupp.single (vIdx n) (2 ^ m) = d
    · subst hsing
      rw [Finsupp.single_eq_same, if_pos rfl]
      split_ifs with h1 h2 h2
      · change 1 = MvPolynomial.coeff (Finsupp.single (vIdx n) (2 ^ m)) (xi (n + 1) ^ (2 ^ m))
        rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, if_pos rfl]
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
    · rw [if_neg hsing, ite_self]
      split_ifs
      · change 0 = MvPolynomial.coeff d (xi (n + 1) ^ (2 ^ m))
        rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, if_neg hsing]
      · simp
  rw [xiSuccPair, cobar2DegProj_tmul]
  have hposj : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  split_ifs with hsum
  · rw [Finset.sum_eq_single (2 ^ k)]
    · rw [haug, if_pos rfl, show D - 2 ^ k = 2 ^ j by omega, haug, if_pos rfl]
    · intro p hp hne
      rw [haug, if_neg hne, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_range] at hp
    by_cases hpk : p = 2 ^ k
    · subst hpk
      rw [haug (m := j), if_neg (by omega), TensorProduct.tmul_zero]
    · rw [haug (m := k), if_neg hpk, TensorProduct.tmul_zero, TensorProduct.zero_tmul]

private lemma augDegProj_xiSuccPow {n k p : ℕ} (hk : 1 ≤ k) :
    augDegProj n p (xiSuccPow n k hk) = if p = k then xiSuccPow n k hk else 0 := by
  apply Subtype.ext; ext d
  change MvPolynomial.coeff d (polyDegProj n p (xi (n + 1) ^ k)) = _
  rw [coeff_polyDegProj, xi_pos (Nat.succ_pos n),
    show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases hsing : Finsupp.single (vIdx n) k = d
  · subst hsing
    rw [Finsupp.single_eq_same, if_pos rfl]
    split_ifs with h1 h2 h2
    · change 1 = MvPolynomial.coeff (Finsupp.single (vIdx n) k) (xi (n + 1) ^ k)
      rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, if_pos rfl]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  · rw [if_neg hsing, ite_self]
    split_ifs
    · change 0 = MvPolynomial.coeff d (xi (n + 1) ^ k)
      rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, if_neg hsing]
    · simp

private lemma cobar2DegProj_grDiff1_xiSuccPow (n D k : ℕ) (hk : 1 ≤ k) :
    cobar2DegProj n D (grDiff1 n ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPow n k hk)) =
      grDiff1 n (cobar1DegProj n D ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPow n k hk)) := by
  have hgr : grBarComul n (xiSuccPow n k hk) =
      ∑ m ∈ Finset.range (k + 1),
        (Nat.choose k m) • (augProj (xi (n + 1) ^ m) ⊗ₜ[ZMod 2] augProj (xi (n + 1) ^ (k - m))) := by
    change TensorProduct.map augProj augProj (grComul n (xi (n + 1) ^ k)) = _
    rw [map_pow, grComul_xi_succ, add_pow, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_pow, mul_one, one_mul,
      (Nat.commute_cast _ (Nat.choose k m)).eq, ← nsmul_eq_mul, map_nsmul, TensorProduct.map_tmul]
  have hgr1 : grDiff1 n ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPow n k hk) =
      ∑ m ∈ Finset.range (k + 1),
        (Nat.choose k m) • (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProj (xi (n + 1) ^ m)) ⊗ₜ[ZMod 2]
          augProj (xi (n + 1) ^ (k - m)) : CobarTerm 2) := by
    change (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] grBarComul n (xiSuccPow n k hk)) = _
    rw [hgr, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hns : (1 : ZMod 2) ⊗ₜ[ZMod 2]
        ((Nat.choose k m) • (augProj (xi (n + 1) ^ m) ⊗ₜ[ZMod 2] augProj (xi (n + 1) ^ (k - m)))) =
        (Nat.choose k m) • ((1 : ZMod 2) ⊗ₜ[ZMod 2]
          (augProj (xi (n + 1) ^ m) ⊗ₜ[ZMod 2] augProj (xi (n + 1) ^ (k - m)))) :=
      map_nsmul (TensorProduct.mk (ZMod 2) (ZMod 2) _ (1 : ZMod 2)) _ _
    rw [hns, map_nsmul]
    exact congrArg ((Nat.choose k m) • ·) (TensorProduct.assoc_symm_tmul _ _ _)
  have hdeg1 : cobar1DegProj n D ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPow n k hk) =
      if D = k then ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPow n k hk) else 0 := by
    change (1 : ZMod 2) ⊗ₜ[ZMod 2] augDegProj n D (xiSuccPow n k hk) = _
    rw [augDegProj_xiSuccPow hk]
    split_ifs <;> simp
  rw [hdeg1]
  have hterm : ∀ m ∈ Finset.range (k + 1),
      cobar2DegProj n D (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProj (xi (n + 1) ^ m)) ⊗ₜ[ZMod 2]
        augProj (xi (n + 1) ^ (k - m))) =
      if D = k then (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProj (xi (n + 1) ^ m)) ⊗ₜ[ZMod 2]
        augProj (xi (n + 1) ^ (k - m))) else 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    by_cases hm0 : m = 0
    · subst hm0
      have h0 : augProj (1 : MilnorDual) = 0 := by
        apply Subtype.ext; change (1 : MilnorDual) - MvPolynomial.C (milnorCounit 1) = 0; simp
      rw [pow_zero, h0, TensorProduct.tmul_zero, TensorProduct.zero_tmul, LinearMap.map_zero,
        ite_self]
    · by_cases hkm0 : k - m = 0
      · rw [hkm0, pow_zero]
        have h0 : augProj (1 : MilnorDual) = 0 := by
          apply Subtype.ext; change (1 : MilnorDual) - MvPolynomial.C (milnorCounit 1) = 0; simp
        rw [h0, TensorProduct.tmul_zero, LinearMap.map_zero, ite_self]
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hkm1 : 1 ≤ k - m := Nat.pos_of_ne_zero hkm0
        have haug_m : augProj (xi (n + 1) ^ m) = xiSuccPow n m hm1 := by
          apply Subtype.ext
          change xi (n + 1) ^ m - MvPolynomial.C (milnorCounit (xi (n + 1) ^ m)) = xi (n + 1) ^ m
          rw [map_pow, xi_pos (Nat.succ_pos n), milnorCounit_xi_pos, zero_pow (by omega),
            map_zero, sub_zero]
        have haug_km : augProj (xi (n + 1) ^ (k - m)) = xiSuccPow n (k - m) hkm1 := by
          apply Subtype.ext
          change xi (n + 1) ^ (k - m) - MvPolynomial.C (milnorCounit (xi (n + 1) ^ (k - m))) =
            xi (n + 1) ^ (k - m)
          rw [map_pow, xi_pos (Nat.succ_pos n), milnorCounit_xi_pos, zero_pow (by omega),
            map_zero, sub_zero]
        rw [haug_m, haug_km, cobar2DegProj_tmul]
        split_ifs with hDk
        · subst hDk
          rw [Finset.sum_eq_single m]
          · rw [augDegProj_xiSuccPow hm1, if_pos rfl, augDegProj_xiSuccPow hkm1, if_pos rfl]
          · intro p _ hpm
            rw [augDegProj_xiSuccPow hm1, if_neg hpm, TensorProduct.tmul_zero,
              TensorProduct.zero_tmul]
          · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
        · refine Finset.sum_eq_zero fun p _ => ?_
          by_cases hpm : p = m
          · subst hpm
            rw [augDegProj_xiSuccPow hkm1, if_neg (by omega), TensorProduct.tmul_zero]
          · rw [augDegProj_xiSuccPow hm1, if_neg hpm, TensorProduct.tmul_zero,
              TensorProduct.zero_tmul]
  rw [hgr1, map_sum]
  split_ifs with hDk
  · rw [hgr1]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [map_nsmul, hterm m hm, if_pos hDk]
  · rw [LinearMap.map_zero]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [map_nsmul, hterm m hm, if_neg hDk, smul_zero]

lemma cobar2DegProj_grDiff1_fromXi1 (n D : ℕ) {v : CobarTerm 1} (hv : v ∈ subCobar1 1) :
    cobar2DegProj n D (grDiff1 n (fromXi1Cobar1 n v)) =
      grDiff1 n (cobar1DegProj n D (fromXi1Cobar1 n v)) := by
  refine Submodule.span_induction
    (p := fun v _ => cobar2DegProj n D (grDiff1 n (fromXi1Cobar1 n v)) =
      grDiff1 n (cobar1DegProj n D (fromXi1Cobar1 n v))) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨a, ha, rfl⟩
    rw [fromXi1Cobar1, TensorProduct.map_tmul, LinearMap.id_apply]
    have hsum : fromXi1Aug n a = ∑ d ∈ a.1.support.attach,
        MvPolynomial.coeff d.1 a.1 • xiSuccPow n (d.1 (1 : ℕ+)) (by
          by_contra hlt
          have h0 : d.1 (1 : ℕ+) = 0 := by omega
          have hd0 : d.1 = 0 := by
            ext v; by_cases hv : v = 1
            · subst hv; exact h0
            · by_contra hne
              have hle := (mem_milnorSubalg_iff 1 a.1).mp ha d.1 d.2 v hne
              have : (v : ℕ) = 1 := by have := v.pos; omega
              exact hv (Subtype.ext this)
          have hmem := d.2
          rw [hd0, MvPolynomial.mem_support_iff, ← milnorCounit_eq_coeff_zero] at hmem
          exact hmem a.2) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      change fromXi1Alg n a.1 = _
      conv_lhs => rw [a.1.as_sum, ← Finset.sum_attach]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hd_eq : d.1 = Finsupp.single (1 : ℕ+) (d.1 (1 : ℕ+)) := by
        ext v
        by_cases hv : v = 1
        · subst hv; simp
        · have h0 : d.1 v = 0 := by
            by_contra hne
            have hle := (mem_milnorSubalg_iff 1 a.1).mp ha d.1 d.2 v hne
            have : (v : ℕ) = 1 := by have := v.pos; omega
            exact hv (Subtype.ext this)
          rw [h0, Finsupp.single_eq_of_ne (Ne.symm hv)]
      have hmon : MvPolynomial.monomial d.1 (MvPolynomial.coeff d.1 a.1) =
          MvPolynomial.coeff d.1 a.1 • xi 1 ^ (d.1 (1 : ℕ+)) := by
        rw [xi_pos Nat.one_pos, show (⟨1, Nat.one_pos⟩ : ℕ+) = (1 : ℕ+) from rfl,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one, ← hd_eq]
      rw [hmon, map_smul, map_pow, fromXi1Alg_xi_one]
      rfl
    rw [hsum, TensorProduct.tmul_sum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hsm : ∀ (c : ZMod 2) (k : ℕ) (hk : 1 ≤ k),
        cobar2DegProj n D (grDiff1 n ((1 : ZMod 2) ⊗ₜ[ZMod 2] (c • xiSuccPow n k hk))) =
          grDiff1 n (cobar1DegProj n D ((1 : ZMod 2) ⊗ₜ[ZMod 2] (c • xiSuccPow n k hk))) := by
      intro c k hk
      rw [TensorProduct.tmul_smul, LinearMap.map_smul (grDiff1 n),
        LinearMap.map_smul (cobar2DegProj n D), LinearMap.map_smul (cobar1DegProj n D),
        LinearMap.map_smul (grDiff1 n), cobar2DegProj_grDiff1_xiSuccPow n D k hk]
    exact hsm _ _ _
  · simp only [LinearMap.map_zero]
  · intro x y _ _ hx hy; simp only [LinearMap.map_add, hx, hy]
  · intro r x _ hx; simp only [LinearMap.map_smul, hx]

/-! ### Section 4: Main theorem `kunneth_h2_normal_form` -/

/-- Projection `CobarTerm 3 →ₗ[ZMod 2] CobarTerm 2` taking `coeffB n D` on slot 1. -/
noncomputable def coeffBSlot1 (n D : ℕ) : CobarTerm 3 →ₗ[ZMod 2] CobarTerm 2 :=
  TensorProduct.map
    (TensorProduct.map
      ((TensorProduct.lid (ZMod 2) (ZMod 2)).toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (coeffB n D))
      (LinearMap.id : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal))
    (LinearMap.id : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal)

lemma coeffBSlot1_tmul (n D : ℕ) (b x y : milnorAugIdeal) :
    coeffBSlot1 n D ((((1 : ZMod 2) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y : CobarTerm 3) =
      (((coeffB n D b) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y : CobarTerm 2) := by
  rw [coeffBSlot1, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply, LinearMap.id_apply]
  change ((TensorProduct.lid (ZMod 2) (ZMod 2) (1 ⊗ₜ[ZMod 2] coeffB n D b)) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y = _
  rw [TensorProduct.lid_tmul, one_smul]

/-- Projection `CobarTerm 3 →ₗ[ZMod 2] CobarTerm 2` taking `MvPolynomial.coeff d` on slot 3. -/
noncomputable def coeffSlot3 (d : ℕ+ →₀ ℕ) : CobarTerm 3 →ₗ[ZMod 2] CobarTerm 2 :=
  (TensorProduct.rid (ZMod 2) (CobarTerm 2)).toLinearMap.comp
    (TensorProduct.map (LinearMap.id : CobarTerm 2 →ₗ[ZMod 2] CobarTerm 2)
      { toFun := fun c => MvPolynomial.coeff d c.1
        map_add' := fun x y => MvPolynomial.coeff_add d x.1 y.1
        map_smul' := fun r x => by
          change MvPolynomial.coeff d (r • x.1) = r * MvPolynomial.coeff d x.1
          rw [MvPolynomial.coeff_smul, smul_eq_mul] })

lemma coeffSlot3_tmul (d : ℕ+ →₀ ℕ) (w : CobarTerm 2) (c : milnorAugIdeal) :
    coeffSlot3 d (w ⊗ₜ[ZMod 2] c : CobarTerm 3) = MvPolynomial.coeff d c.1 • w := by
  change (TensorProduct.rid (ZMod 2) (CobarTerm 2)) (w ⊗ₜ[ZMod 2] MvPolynomial.coeff d c.1) = _
  rw [TensorProduct.rid_tmul]

private lemma proj3_BBB_grDiff2_projBB (n : ℕ) (w : CobarTerm 2) :
    proj3 n .B .B .B (grDiff2 n (proj2 n .B .B w)) = grDiff2 n (proj2 n .B .B w) := by
  have hcomm : ∀ t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal,
      proj2 n .B .B ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] t)) =
      (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] TensorProduct.map (augProjK n .B) (augProjK n .B) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero]
    | tmul x y =>
      rw [TensorProduct.assoc_symm_tmul, proj2_tmul, TensorProduct.map_tmul,
        TensorProduct.assoc_symm_tmul]
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add, hx, hy]
  induction w using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | tmul u b =>
    induction u using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, LinearMap.map_zero]
    | tmul r0 a0 =>
      have hr0 : (r0 : ZMod 2) = 0 ∨ (r0 : ZMod 2) = 1 := zmod2_eq_one_or_zero r0
      rcases hr0 with hr0 | hr1
      · change proj3 n .B .B .B (grDiff2 n (proj2 n .B .B (((r0 : ZMod 2) ⊗ₜ[ZMod 2] a0) ⊗ₜ[ZMod 2] b))) =
          grDiff2 n (proj2 n .B .B (((r0 : ZMod 2) ⊗ₜ[ZMod 2] a0) ⊗ₜ[ZMod 2] b))
        rw [hr0, TensorProduct.zero_tmul, TensorProduct.zero_tmul, LinearMap.map_zero,
          LinearMap.map_zero, LinearMap.map_zero]
      · change proj3 n .B .B .B (grDiff2 n (proj2 n .B .B (((r0 : ZMod 2) ⊗ₜ[ZMod 2] a0) ⊗ₜ[ZMod 2] b))) =
          grDiff2 n (proj2 n .B .B (((r0 : ZMod 2) ⊗ₜ[ZMod 2] a0) ⊗ₜ[ZMod 2] b))
        rw [hr1, proj2_tmul, grDiff2_eq_left_add_right, LinearMap.map_add]
        congr 1
        · rw [proj3_grDiff2Left_comm_proj2, grDiff2Left, TensorProduct.map_tmul,
            TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, augProjK_comp,
            if_pos rfl]
          congr 1
          change proj2 n .B .B ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
            ((1 : ZMod 2) ⊗ₜ[ZMod 2] grBarComul n (augProjB n a0))) = _
          rw [hcomm, grBarComul_projB]
          rfl
        · rw [proj3_grDiff2Right_comm_proj2, grDiff2Right, LinearMap.comp_apply,
            TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
            LinearMap.id_apply, LinearMap.id_apply, LinearMap.comp_apply, augProjK_comp,
            if_pos rfl]
          rw [show augProjK n .B b = augProjB n b from rfl, grBarComul_projB n b]
          rfl
    | add u₁ u₂ hu₁ hu₂ => simp only [TensorProduct.add_tmul, LinearMap.map_add, hu₁, hu₂]
  | add x y hx hy => simp only [LinearMap.map_add, hx, hy]

/-- **Degree-2 Künneth Normal Form**: for `n ≥ 1`, `AdamsQnInvariant n`, `D ≥ 1`,
and any `ξ_{n+1}`-homogeneous 2-cochain `r ∈ cobar2Le n D` with `grDiff2 n r = 0`,
modulo `grDiff1 n (cobar1Le n D)` the cochain `r` is a sum of:
- mixed terms `xiSuccHB n j i = [ξ_{n+1}^{2^j} | ξ₁^{2^i}]` with `2^j = D`, and
- pure `ξ_{n+1}` terms `xiSuccPair n k j = [ξ_{n+1}^{2^k} | ξ_{n+1}^{2^j}]` with `j ≤ k` and `2^k + 2^j = D`. -/
theorem kunneth_h2_normal_form {n D : ℕ} (_hn1 : 1 ≤ n) (hn : AdamsQnInvariant n)
    (hD : 1 ≤ D) {r : CobarTerm 2}
    (hr : r ∈ cobar2Le n D) (hhom : cobar2DegProj n D r = r)
    (hgr : grDiff2 n r = 0) :
    ∃ (u : CobarTerm 1) (sBA : Finset (ℕ × ℕ)) (sBB : Finset (ℕ × ℕ)),
      u ∈ cobar1Le n D ∧
      cobar1DegProj n D u = u ∧
      (∀ p ∈ sBA, 2 ^ p.1 = D) ∧
      (∀ p ∈ sBB, p.2 ≤ p.1 ∧ 2 ^ p.1 + 2 ^ p.2 = D) ∧
      r = (∑ p ∈ sBA, xiSuccHB n p.1 p.2) +
          (∑ p ∈ sBB, xiSuccPair n p.1 p.2) +
          grDiff1 n u := by
  -- Step 1: Subtract `grDiff1 n u₁` where `u₁ = muMap n r` to kill `proj2 n .A .B`
  let u₁ : CobarTerm 1 := muMap n r
  have hu₁_mem : u₁ ∈ cobar1Le n D := muMap_mem_cobar1Le hr
  have hu₁_hom : cobar1DegProj n D u₁ = u₁ := muMap_hom hhom
  have hgu₁ := grDiff1_mem_and_hom hu₁_mem hu₁_hom
  let r' : CobarTerm 2 := r + grDiff1 n u₁
  have hr'_mem : r' ∈ cobar2Le n D := Submodule.add_mem _ hr hgu₁.1
  have hr'_hom : cobar2DegProj n D r' = r' := by
    change cobar2DegProj n D (r + grDiff1 n u₁) = r + grDiff1 n u₁
    rw [LinearMap.map_add, hhom, hgu₁.2]
  have hr'_gr : grDiff2 n r' = 0 := by
    change grDiff2 n (r + grDiff1 n u₁) = 0
    rw [LinearMap.map_add, hgr, grDiff2_grDiff1_eq_zero hu₁_mem hu₁_hom, add_zero]
  have hAA : proj2 n .A .A r' = 0 := proj2_AA_eq_zero_of_deg_pos hD hr'_hom
  have hAB : proj2 n .A .B r' = 0 := by
    change proj2 n .A .B (r + grDiff1 n u₁) = 0
    rw [LinearMap.map_add, proj2_AB_grDiff1_muMap hr, add_self_z2]
  -- Step 2: 5-step domino kills all 5 AB-blocks
  have hdom := proj2_domino hr'_mem hr'_gr hAA hAB
  -- Step 3: Classify `proj2 n .B .A r'`
  let a : milnorAugIdeal := extractA n D r'
  have ha_mem : a ∈ augDegLe n 0 := extractA_mem_augDegLe_zero hr'_mem
  have ha_sub : a.1 ∈ milnorSubalg n := (polyDegLe_zero_iff n a.1).mp (mem_augDegLe.mp ha_mem)
  have hBA_eq : proj2 n .B .A r' =
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPow n D hD) ⊗ₜ[ZMod 2] a : CobarTerm 2) :=
    proj2_BA_eq_tmul hD hr'_hom
  have hB_xi_pow : augProjB n (xiSuccPow n D hD) = xiSuccPow n D hD := by
    have := augProjB_augDegProj_eq_smul (n := n) hD (xiSuccPow n D hD)
    rw [augDegProj_xiSuccPow hD, if_pos rfl, coeffB_xiSuccPow, one_smul] at this
    exact this
  have ha_cocycle : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) = 0 := by
    have h1 : proj3 n .B .A .A (grDiff2Left n r') + proj3 n .B .A .A (grDiff2Right n r') = 0 := by
      rw [← LinearMap.map_add, ← grDiff2_eq_left_add_right, hr'_gr, LinearMap.map_zero]
    rw [(proj3_grDiff2Left_reduction hr'_mem .A).2.2.1, hdom.2.1, LinearMap.map_zero,
      LinearMap.map_zero, zero_add] at h1
    rw [(proj3_grDiff2Right_reduction hr'_mem .B).1, hBA_eq] at h1
    have h2 : coeffBSlot1 n D (proj3 n .B .A .A (grDiff2Right n
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPow n D hD) ⊗ₜ[ZMod 2] a))) =
        cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) := by
      rw [proj3_grDiff2Right_comm_proj2, TensorProduct.map_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply, LinearMap.comp_apply]
      have hA_a : augProjA n a = a := by
        apply Subtype.ext; ext d; rw [coeff_augProjA]
        by_cases hd : d ∈ a.1.support
        · rw [if_pos (Nat.le_zero.mp ((mem_augDegLe.mp ha_mem).2 d hd))]
        · rw [MvPolynomial.not_mem_support_iff.mp hd, ite_self]
      have hcom_a : TensorProduct.map (augProjK n .A) (augProjK n .A) (grBarComul n a) =
          milnorBarComul a := by
        conv_lhs => rw [← hA_a]
        rw [grBarComul_projA (mem_augDegLe.mp ha_mem).1, hA_a]
        change TensorProduct.map augProj augProj (grComul n a.1) =
          TensorProduct.map augProj augProj (milnorComul a.1)
        rw [grComul_eq_milnorComul_of_mem_subalg ha_sub]
      rw [hcom_a, augProjK, hB_xi_pow]
      have hslot : ∀ t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal,
          coeffBSlot1 n D ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
            (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPow n D hD) ⊗ₜ[ZMod 2] t)) =
          (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
            ((1 : ZMod 2) ⊗ₜ[ZMod 2] t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp only [TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero]
        | tmul x y =>
          rw [TensorProduct.assoc_symm_tmul, coeffBSlot1_tmul, coeffB_xiSuccPow,
            TensorProduct.assoc_symm_tmul]
        | add x y hx hy =>
          simp only [TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add, hx, hy]
      rw [hslot]
      change _ = ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] a : CobarTerm 2) +
        (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul a)
      rw [TensorProduct.zero_tmul, zero_add]
    rw [← h2, h1, LinearMap.map_zero]
  have ha_sub1 : ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) ∈ subCobar1 n :=
    Submodule.subset_span ⟨a, ha_sub, rfl⟩
  rcases hn.h1_span _ ha_sub1 ha_cocycle with ⟨sA, hsA⟩
  have ha_eq : a = ∑ i ∈ sA, xiOnePowTwo i := by
    have h1 := congrArg (TensorProduct.lid (ZMod 2) milnorAugIdeal).toLinearMap hsA
    rw [map_sum] at h1
    change (TensorProduct.lid (ZMod 2) milnorAugIdeal) (1 ⊗ₜ[ZMod 2] a) = _ at h1
    rw [TensorProduct.lid_tmul, one_smul] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (TensorProduct.lid (ZMod 2) milnorAugIdeal) (1 ⊗ₜ[ZMod 2] xiOnePowTwo i) = _
    rw [TensorProduct.lid_tmul, one_smul]
  have hBA_res : ∃ sBA : Finset (ℕ × ℕ), (∀ p ∈ sBA, 2 ^ p.1 = D) ∧
      proj2 n .B .A r' = ∑ p ∈ sBA, xiSuccHB n p.1 p.2 := by
    by_cases hsA_empty : sA = ∅
    · subst hsA_empty
      rw [Finset.sum_empty] at ha_eq
      refine ⟨∅, by simp, ?_⟩
      rw [hBA_eq, ha_eq, TensorProduct.tmul_zero, Finset.sum_empty]
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hsA_empty
      have hcoeff_a : MvPolynomial.coeff (Finsupp.single (1 : ℕ+) (2 ^ i₀)) a.1 = 1 := by
        rw [ha_eq, Submodule.coe_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single i₀]
        · change MvPolynomial.coeff (Finsupp.single (1 : ℕ+) (2 ^ i₀)) (xi 1 ^ (2 ^ i₀)) = 1
          rw [xi_pos Nat.one_pos, show (⟨1, Nat.one_pos⟩ : ℕ+) = (1 : ℕ+) from rfl,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, if_pos rfl]
        · intro i _ hne
          change MvPolynomial.coeff (Finsupp.single (1 : ℕ+) (2 ^ i₀)) (xi 1 ^ (2 ^ i)) = 0
          rw [xi_pos Nat.one_pos, show (⟨1, Nat.one_pos⟩ : ℕ+) = (1 : ℕ+) from rfl,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, if_neg]
          intro heq
          have hpow := congrArg (fun f : ℕ+ →₀ ℕ => f (1 : ℕ+)) heq
          simp only [Finsupp.single_eq_same] at hpow
          exact hne (Nat.pow_right_injective (by omega : 1 < 2) hpow)
        · intro hnot; exact absurd hi₀ hnot
      -- Project `grDiff2 n r' = 0` onto `(B, B, A)` to get `grDiff1 n (1 ⊗ₜ xiSuccPow n D hD) = 0`
      have hgr_xi : grDiff1 n ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPow n D hD) = 0 := by
        have h1 : proj3 n .B .B .A (grDiff2Left n r') + proj3 n .B .B .A (grDiff2Right n r') = 0 := by
          rw [← LinearMap.map_add, ← grDiff2_eq_left_add_right, hr'_gr, LinearMap.map_zero]
        rw [(proj3_grDiff2Right_reduction hr'_mem .B).2.2.1, hdom.2.2.2.1, LinearMap.map_zero,
          LinearMap.map_zero, add_zero] at h1
        rw [(proj3_grDiff2Left_reduction hr'_mem .A).2.1, hBA_eq] at h1
        have h2 := congrArg (coeffSlot3 (Finsupp.single (1 : ℕ+) (2 ^ i₀))) h1
        rw [LinearMap.map_zero, proj3_grDiff2Left_comm_proj2, TensorProduct.map_tmul,
          LinearMap.comp_apply, coeffSlot3_tmul] at h2
        have hA_a : augProjK n .A a = a := by
          apply Subtype.ext; ext d; rw [augProjK, coeff_augProjA]
          by_cases hd : d ∈ a.1.support
          · rw [if_pos (Nat.le_zero.mp ((mem_augDegLe.mp ha_mem).2 d hd))]
          · rw [MvPolynomial.not_mem_support_iff.mp hd, ite_self]
        rw [hA_a, hcoeff_a, one_smul] at h2
        have hcomm : ∀ t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal,
            proj2 n .B .B ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
              ((1 : ZMod 2) ⊗ₜ[ZMod 2] t)) =
            (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
              ((1 : ZMod 2) ⊗ₜ[ZMod 2] TensorProduct.map (augProjK n .B) (augProjK n .B) t) := by
          intro t
          induction t using TensorProduct.induction_on with
          | zero => simp only [TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero]
          | tmul x y =>
            rw [TensorProduct.assoc_symm_tmul, proj2_tmul, TensorProduct.map_tmul,
              TensorProduct.assoc_symm_tmul]
          | add x y hx hy =>
            simp only [TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add, hx, hy]
        change proj2 n .B .B ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] grBarComul n (xiSuccPow n D hD))) = 0 at h2
        rw [hcomm] at h2
        conv_lhs at h2 => rw [← hB_xi_pow]
        rw [grBarComul_projB, hB_xi_pow] at h2
        exact h2
      -- Transport `xiSuccPow n D hD` to `Q₁` via `toXi1` to conclude `∃ j, 2 ^ j = D`
      have hxi1_cocycle : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] toXi1Aug n (xiSuccPow n D hD) : CobarTerm 1) = 0 := by
        have h1 : toXi1Cobar2 n (grDiff1 n ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPow n D hD)) = 0 := by
          rw [hgr_xi, LinearMap.map_zero]
        have hcomm : ∀ t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal,
            toXi1Cobar2 n ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
              ((1 : ZMod 2) ⊗ₜ[ZMod 2] t)) =
            (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
              ((1 : ZMod 2) ⊗ₜ[ZMod 2] TensorProduct.map (toXi1Aug n) (toXi1Aug n) t) := by
          intro t
          induction t using TensorProduct.induction_on with
          | zero => simp only [TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero]
          | tmul x y =>
            rw [TensorProduct.assoc_symm_tmul, toXi1Cobar2, TensorProduct.map_tmul, toXi1Cobar1,
              TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.map_tmul,
              TensorProduct.assoc_symm_tmul]
          | add x y hx hy =>
            simp only [TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add, hx, hy]
        change toXi1Cobar2 n ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] grBarComul n (xiSuccPow n D hD))) = 0 at h1
        rw [hcomm, ← hB_xi_pow, toXi1_intertwines_grBarComul, hB_xi_pow] at h1
        change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] toXi1Aug n (xiSuccPow n D hD) : CobarTerm 2) +
          (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
            ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (toXi1Aug n (xiSuccPow n D hD))) = 0
        rw [TensorProduct.zero_tmul, zero_add, h1]
      have hxi1_sub : ((1 : ZMod 2) ⊗ₜ[ZMod 2] toXi1Aug n (xiSuccPow n D hD) : CobarTerm 1) ∈ subCobar1 1 :=
        Submodule.subset_span ⟨toXi1Aug n (xiSuccPow n D hD), toXi1Alg_mem_subalg1 n _, rfl⟩
      rcases theorem_base_q1.h1_span _ hxi1_sub hxi1_cocycle with ⟨t, ht⟩
      have ht_aug : toXi1Aug n (xiSuccPow n D hD) = ∑ j ∈ t, xiOnePowTwo j := by
        have h1 := congrArg (TensorProduct.lid (ZMod 2) milnorAugIdeal).toLinearMap ht
        rw [map_sum] at h1
        change (TensorProduct.lid (ZMod 2) milnorAugIdeal) (1 ⊗ₜ[ZMod 2] toXi1Aug n (xiSuccPow n D hD)) = _ at h1
        rw [TensorProduct.lid_tmul, one_smul] at h1
        rw [h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (TensorProduct.lid (ZMod 2) milnorAugIdeal) (1 ⊗ₜ[ZMod 2] xiOnePowTwo j) = _
        rw [TensorProduct.lid_tmul, one_smul]
      have hto_val : (toXi1Aug n (xiSuccPow n D hD)).1 = xi 1 ^ D := by
        change toXi1Alg n (xi (n + 1) ^ D) = xi 1 ^ D
        rw [map_pow, toXi1Alg_xi_succ]
      have hD_pow2 : ∃ j, 2 ^ j = D := by
        have hc := congrArg (fun x : milnorAugIdeal => MvPolynomial.coeff (Finsupp.single (1 : ℕ+) D) x.1) ht_aug
        dsimp only at hc
        rw [hto_val, xi_pos Nat.one_pos, show (⟨1, Nat.one_pos⟩ : ℕ+) = (1 : ℕ+) from rfl,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, if_pos rfl,
          Submodule.coe_sum, MvPolynomial.coeff_sum] at hc
        by_contra hno
        push_neg at hno
        have h0 : ∑ j ∈ t, MvPolynomial.coeff (Finsupp.single (1 : ℕ+) D) (xiOnePowTwo j).1 = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          change MvPolynomial.coeff (Finsupp.single (1 : ℕ+) D) (xi 1 ^ (2 ^ j)) = 0
          rw [xi_pos Nat.one_pos, show (⟨1, Nat.one_pos⟩ : ℕ+) = (1 : ℕ+) from rfl,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, if_neg]
          intro heq
          have hp := congrArg (fun f : ℕ+ →₀ ℕ => f (1 : ℕ+)) heq
          simp only [Finsupp.single_eq_same] at hp
          exact hno j hp
        rw [h0] at hc
        exact one_ne_zero hc
      rcases hD_pow2 with ⟨j, hj⟩
      refine ⟨sA.image (fun i => (j, i)), ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        exact hj
      · rw [Finset.sum_image (fun i₁ _ i₂ _ h => (Prod.mk.inj h).2)]
        rw [hBA_eq, ha_eq, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hxi_eq : xiSuccPow n D hD = xiSuccPowTwo n j := by
          apply Subtype.ext; change xi (n + 1) ^ D = xi (n + 1) ^ (2 ^ j); rw [hj]
        rw [hxi_eq]; rfl
  -- Step 4: Classify `proj2 n .B .B r'` via `toXi1`/`fromXi1` and `theorem_base_q1.h2_span`
  have hBB_gr : grDiff2 n (proj2 n .B .B r') = 0 := by
    have h1 : proj3 n .B .B .B (grDiff2Left n r') + proj3 n .B .B .B (grDiff2Right n r') = 0 := by
      rw [← LinearMap.map_add, ← grDiff2_eq_left_add_right, hr'_gr, LinearMap.map_zero]
    rw [(proj3_grDiff2Left_reduction hr'_mem .B).2.1,
      (proj3_grDiff2Right_reduction hr'_mem .B).2.1, ← LinearMap.map_add,
      ← grDiff2_eq_left_add_right] at h1
    rw [← proj3_BBB_grDiff2_projBB n r', h1]
  have hBB_q1_cocycle : cobarDiff 2 (toXi1Cobar2 n (proj2 n .B .B r')) = 0 := by
    rw [← toXi1Cobar3_grDiff2_projBB, hBB_gr, LinearMap.map_zero]
  rcases theorem_base_q1.h2_span _ (toXi1Cobar2_mem_subCobar2_one n _) hBB_q1_cocycle with
    ⟨s₁, v, hv_sub1, hv_eq⟩
  have hBB_from : proj2 n .B .B r' =
      (∑ x ∈ s₁, xiSuccPair n (adamsH2IdxToPair x).1 (adamsH2IdxToPair x).2) +
      grDiff1 n (fromXi1Cobar1 n v) := by
    have h1 := congrArg (fromXi1Cobar2 n) hv_eq
    rw [fromXi1Cobar2_toXi1Cobar2_projBB, LinearMap.map_add (fromXi1Cobar2 n), map_sum,
      fromXi1Cobar2_cobarDiff1 n hv_sub1] at h1
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun x _ => fromXi1Cobar2_adamsH2Cocycle_one n x
  have hBB_hom : cobar2DegProj n D (proj2 n .B .B r') = proj2 n .B .B r' := by
    rw [← proj2_comm_deg, hr'_hom]
  let u₂ : CobarTerm 1 := cobar1DegProj n D (fromXi1Cobar1 n v)
  have hu₂_mem : u₂ ∈ cobar1Le n D := cobar1DegProj_mem_cobar1Le (fromXi1Cobar1_mem_subCobar1 n v)
  have hu₂_hom : cobar1DegProj n D u₂ = u₂ := cobar1DegProj_idem n D _
  let sBB : Finset (ℕ × ℕ) := (s₁.image adamsH2IdxToPair).filter (fun p => 2 ^ p.1 + 2 ^ p.2 = D)
  have hBB_eq : proj2 n .B .B r' = (∑ p ∈ sBB, xiSuccPair n p.1 p.2) + grDiff1 n u₂ := by
    have h1 := congrArg (cobar2DegProj n D) hBB_from
    rw [hBB_hom, LinearMap.map_add (cobar2DegProj n D), map_sum,
      cobar2DegProj_grDiff1_fromXi1 n D hv_sub1] at h1
    rw [h1]
    congr 1
    rw [Finset.sum_filter, Finset.sum_image (fun x _ y _ h => adamsH2IdxToPair_injective h)]
    refine Finset.sum_congr rfl fun x _ => cobar2DegProj_xiSuccPair n D _ _
  -- Step 5: Assemble `u = u₁ + u₂`, `sBA`, `sBB`
  rcases hBA_res with ⟨sBA, hsBA_deg, hBA_sum⟩
  refine ⟨u₁ + u₂, sBA, sBB, Submodule.add_mem _ hu₁_mem hu₂_mem, ?_, hsBA_deg, ?_, ?_⟩
  · rw [LinearMap.map_add, hu₁_hom, hu₂_hom]
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_image] at hp
    rcases hp with ⟨⟨x, _, rfl⟩, hdeg⟩
    refine ⟨?_, hdeg⟩
    cases x with
    | g i => exact Nat.le_succ i
    | hh i j hle _ => exact hle
  · have hr_eq : r = r' + grDiff1 n u₁ := by
      change r = (r + grDiff1 n u₁) + grDiff1 n u₁
      rw [add_assoc, add_self_z2, add_zero]
    rw [hr_eq, hdom.2.2.2.2.2, hBA_sum, hBB_eq, LinearMap.map_add]
    abel

end HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H2Span
