import HopfInvariantOne.Specs.CobarReduceLead

/-!
# Milnor-degree decomposition of cobar 2-cochains (`M2D3AA`)

Proves `HopfInvariantOne.Specs.CobarReduceLead.CobarGradeDecomp` by constructing explicit
`ℤ₂`-linear Milnor-degree projections on `Ā*`, `F¹(A*)`, `F²(A*)`, and `F³(A*)`, and
verifying that the Milnor reduced coproduct `milnorBarComul` and the cobar differentials
`cobarDiff 1`, `cobarDiff 2` commute with total Milnor degree.
-/

open scoped TensorProduct

namespace HopfInvariantOne.Impl.ExtCobar.Part2ReduceGrade

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.CobarPart2
open HopfInvariantOne.Specs.CobarReduceLead

/-! ### Weighted degree projections on `MilnorDual` and `milnorAugIdeal` -/

/-- Projection onto the degree-`n` Milnor homogeneous component of `MilnorDual`. -/
private noncomputable def polyDegProj (n : ℕ) : MilnorDual →ₗ[ZMod 2] MilnorDual :=
  MvPolynomial.weightedHomogeneousComponent milnorVarDeg n

private lemma milnorCounit_eq_coeff_zero (p : MilnorDual) :
    milnorCounit p = MvPolynomial.coeff 0 p := by
  have hring : milnorCounit.toRingHom = MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [milnorCounit]
    · intro k
      simp [milnorCounit]
  have h := RingHom.congr_fun hring p
  simpa [MvPolynomial.constantCoeff_eq] using h

private lemma polyDegProj_mem_augIdeal (n : ℕ) (a : milnorAugIdeal) :
    polyDegProj n a.1 ∈ milnorAugIdeal := by
  change milnorCounit (polyDegProj n a.1) = 0
  rw [milnorCounit_eq_coeff_zero]
  unfold polyDegProj
  rw [MvPolynomial.coeff_weightedHomogeneousComponent]
  have ha0 : MvPolynomial.coeff 0 a.1 = 0 := by
    rw [← milnorCounit_eq_coeff_zero]
    exact a.2
  simp [ha0]

private lemma polyDegProj_eq_of_isWeightedHomogeneous {p : MilnorDual} {k : ℕ}
    (hp : MvPolynomial.IsWeightedHomogeneous milnorVarDeg p k) (n : ℕ) :
    polyDegProj n p = if n = k then p else 0 := by
  ext d
  unfold polyDegProj
  rw [MvPolynomial.coeff_weightedHomogeneousComponent]
  by_cases hnk : n = k
  · subst hnk
    rw [if_pos rfl]
    by_cases hwd : Finsupp.weight milnorVarDeg d = n
    · simp [hwd]
    · rw [if_neg hwd]
      by_contra hne
      exact hwd (hp (Ne.symm hne))
  · rw [if_neg hnk, MvPolynomial.coeff_zero]
    split_ifs with hwd
    · by_contra hne
      have hk := hp hne
      omega
    · rfl

private lemma polyDegProj_eq_zero_of_lt {p : MilnorDual} {N : ℕ}
    (hN : ∀ d ∈ p.support, Finsupp.weight milnorVarDeg d < N) {n : ℕ} (hn : N ≤ n) :
    polyDegProj n p = 0 := by
  ext d
  unfold polyDegProj
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_zero]
  split_ifs with hwd
  · by_contra hne
    have hlt := hN d (MvPolynomial.mem_support_iff.mpr hne)
    omega
  · rfl

private lemma sum_polyDegProj_eq (p : MilnorDual) (N : ℕ)
    (hN : ∀ d ∈ p.support, Finsupp.weight milnorVarDeg d < N) :
    ∑ n ∈ Finset.range N, polyDegProj n p = p := by
  ext d
  rw [MvPolynomial.coeff_sum]
  simp only [polyDegProj, MvPolynomial.coeff_weightedHomogeneousComponent]
  by_cases hd : d ∈ p.support
  · have hlt : Finsupp.weight milnorVarDeg d < N := hN d hd
    rw [Finset.sum_eq_single (Finsupp.weight milnorVarDeg d)]
    · simp
    · intro n _ hne
      rw [if_neg hne.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hlt) hnot
  · have h0 : MvPolynomial.coeff d p = 0 := MvPolynomial.not_mem_support_iff.mp hd
    rw [h0]
    apply Finset.sum_eq_zero
    intro n _
    simp [h0]

private lemma exists_bound_polyDegProj (p : MilnorDual) :
    ∃ N : ℕ, (∀ n ≥ N, polyDegProj n p = 0) ∧
      (∀ M ≥ N, ∑ n ∈ Finset.range M, polyDegProj n p = p) := by
  let N : ℕ := p.support.sup (fun d => Finsupp.weight milnorVarDeg d) + 1
  have hN : ∀ d ∈ p.support, Finsupp.weight milnorVarDeg d < N := by
    intro d hd
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun d => Finsupp.weight milnorVarDeg d) hd)
  refine ⟨N, fun n hn => polyDegProj_eq_zero_of_lt hN hn, fun M hM => ?_⟩
  exact sum_polyDegProj_eq p M (fun d hd => lt_of_lt_of_le (hN d hd) hM)

/-- Projection onto the degree-`n` Milnor homogeneous component of `milnorAugIdeal`. -/
private noncomputable def augDegProj (n : ℕ) : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal where
  toFun a := ⟨polyDegProj n a.1, polyDegProj_mem_augIdeal n a⟩
  map_add' a b := Subtype.ext (map_add (polyDegProj n) a.1 b.1)
  map_smul' r a := Subtype.ext (map_smul (polyDegProj n) r a.1)

private lemma augDegProj_mem_augHomog (n : ℕ) (a : milnorAugIdeal) :
    augDegProj n a ∈ augHomog n := by
  change polyDegProj n a.1 ∈ milnorDegreePiece n
  rw [milnorDegreePiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
  exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous n a.1

private lemma augDegProj_augProj (n : ℕ) (p : MilnorDual) :
    augDegProj n (augProj p) = augProj (polyDegProj n p) := by
  apply Subtype.ext
  ext d
  simp only [augDegProj, LinearMap.coe_mk, AddHom.coe_mk, augProj, polyDegProj,
    map_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_weightedHomogeneousComponent]
  rw [milnorCounit_eq_coeff_zero, milnorCounit_eq_coeff_zero,
    MvPolynomial.coeff_weightedHomogeneousComponent]
  simp only [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
  by_cases hd0 : d = 0
  · subst hd0
    simp
  · have hne : (0 : ℕ+ →₀ ℕ) ≠ d := Ne.symm hd0
    simp [hne]

private lemma exists_bound_augDegProj (a : milnorAugIdeal) :
    ∃ N : ℕ, (∀ n ≥ N, augDegProj n a = 0) ∧
      (∀ M ≥ N, ∑ n ∈ Finset.range M, augDegProj n a = a) := by
  obtain ⟨N, hzero, hsum⟩ := exists_bound_polyDegProj a.1
  refine ⟨N, ?_, ?_⟩
  · intro n hn
    apply Subtype.ext
    exact hzero n hn
  · intro M hM
    apply Subtype.ext
    have hval : (∑ n ∈ Finset.range M, augDegProj n a).1 =
        ∑ n ∈ Finset.range M, (augDegProj n a).1 :=
      map_sum milnorAugIdeal.subtype _ _
    rw [hval]
    exact hsum M hM

/-! ### Homogeneity of `milnorComul` and `milnorBarComul` -/

/-- Total Milnor-degree-`t` projection on `MilnorDual ⊗ MilnorDual`. -/
private noncomputable def tensorPolyDegProj (t : ℕ) :
    TensorProduct (ZMod 2) MilnorDual MilnorDual →ₗ[ZMod 2]
      TensorProduct (ZMod 2) MilnorDual MilnorDual :=
  ∑ i ∈ Finset.range (t + 1), TensorProduct.map (polyDegProj i) (polyDegProj (t - i))

private lemma tensorPolyDegProj_tmul (t : ℕ) (x y : MilnorDual) :
    tensorPolyDegProj t (x ⊗ₜ[ZMod 2] y) =
      ∑ i ∈ Finset.range (t + 1), (polyDegProj i x) ⊗ₜ[ZMod 2] (polyDegProj (t - i) y) := by
  rw [tensorPolyDegProj, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact TensorProduct.map_tmul _ _ x y

/-- Submodule of `MilnorDual ⊗ MilnorDual` of total Milnor degree `k`. -/
private noncomputable def tensorPolyHomog (k : ℕ) :
    Submodule (ZMod 2) (TensorProduct (ZMod 2) MilnorDual MilnorDual) :=
  Submodule.span (ZMod 2)
    { u | ∃ a b : ℕ, a + b = k ∧
      ∃ x y : MilnorDual,
        MvPolynomial.IsWeightedHomogeneous milnorVarDeg x a ∧
        MvPolynomial.IsWeightedHomogeneous milnorVarDeg y b ∧
        u = x ⊗ₜ[ZMod 2] y }

private lemma tmul_mem_tensorPolyHomog {a b k : ℕ} (hab : a + b = k)
    {x y : MilnorDual}
    (hx : MvPolynomial.IsWeightedHomogeneous milnorVarDeg x a)
    (hy : MvPolynomial.IsWeightedHomogeneous milnorVarDeg y b) :
    (x ⊗ₜ[ZMod 2] y : TensorProduct (ZMod 2) MilnorDual MilnorDual) ∈ tensorPolyHomog k :=
  Submodule.subset_span ⟨a, b, hab, x, y, hx, hy, rfl⟩

private lemma one_mem_tensorPolyHomog :
    (1 : TensorProduct (ZMod 2) MilnorDual MilnorDual) ∈ tensorPolyHomog 0 := by
  have h1 : (1 : TensorProduct (ZMod 2) MilnorDual MilnorDual) =
      (1 : MilnorDual) ⊗ₜ[ZMod 2] (1 : MilnorDual) :=
    Algebra.TensorProduct.one_def (R := ZMod 2) (A := MilnorDual) (B := MilnorDual)
  rw [h1]
  have hone : MvPolynomial.IsWeightedHomogeneous milnorVarDeg (1 : MilnorDual) 0 :=
    MvPolynomial.isWeightedHomogeneous_one (ZMod 2) milnorVarDeg
  exact tmul_mem_tensorPolyHomog (a := 0) (b := 0) (k := 0) rfl hone hone

private lemma tensorPolyDegProj_eq_of_mem {k : ℕ}
    {u : TensorProduct (ZMod 2) MilnorDual MilnorDual} (hu : u ∈ tensorPolyHomog k) (t : ℕ) :
    tensorPolyDegProj t u = if t = k then u else 0 := by
  refine Submodule.span_induction (p := fun u _ => tensorPolyDegProj t u = if t = k then u else 0)
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨a, b, hab, x, y, hx, hy, rfl⟩
    rw [tensorPolyDegProj_tmul]
    by_cases htk : t = k
    · subst htk
      rw [if_pos rfl]
      rw [Finset.sum_eq_single a]
      · have hba : t - a = b := by omega
        rw [polyDegProj_eq_of_isWeightedHomogeneous hx, if_pos rfl,
          polyDegProj_eq_of_isWeightedHomogeneous hy, if_pos hba]
      · intro i _ hia
        rw [polyDegProj_eq_of_isWeightedHomogeneous hx, if_neg hia, TensorProduct.zero_tmul]
      · intro ha
        exact absurd (Finset.mem_range.mpr (by omega)) ha
    · rw [if_neg htk]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      by_cases hia : i = a
      · subst hia
        have hne : t - i ≠ b := by omega
        rw [polyDegProj_eq_of_isWeightedHomogeneous hy, if_neg hne, TensorProduct.tmul_zero]
      · rw [polyDegProj_eq_of_isWeightedHomogeneous hx, if_neg hia, TensorProduct.zero_tmul]
  · simp
  · intro u₁ u₂ _ _ ih₁ ih₂
    rw [map_add, ih₁, ih₂]
    split_ifs <;> simp
  · intro r u _ ih
    rw [map_smul, ih]
    split_ifs <;> simp

private lemma tensorPolyHomog_mul {k₁ k₂ : ℕ}
    {u v : TensorProduct (ZMod 2) MilnorDual MilnorDual}
    (hu : u ∈ tensorPolyHomog k₁) (hv : v ∈ tensorPolyHomog k₂) :
    u * v ∈ tensorPolyHomog (k₁ + k₂) := by
  refine Submodule.span_induction (p := fun u _ => u * v ∈ tensorPolyHomog (k₁ + k₂))
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨a₁, b₁, hab₁, x₁, y₁, hx₁, hy₁, rfl⟩
    refine Submodule.span_induction
      (p := fun v _ => (x₁ ⊗ₜ[ZMod 2] y₁) * v ∈ tensorPolyHomog (k₁ + k₂))
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨a₂, b₂, hab₂, x₂, y₂, hx₂, hy₂, rfl⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact tmul_mem_tensorPolyHomog (by omega : (a₁ + a₂) + (b₁ + b₂) = k₁ + k₂)
        (hx₁.mul hx₂) (hy₁.mul hy₂)
    · simp
    · intro v₁ v₂ _ _ ih₁ ih₂
      rw [mul_add]
      exact Submodule.add_mem _ ih₁ ih₂
    · intro r v _ ih
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r ih
  · simp
  · intro u₁ u₂ _ _ ih₁ ih₂
    rw [add_mul]
    exact Submodule.add_mem _ ih₁ ih₂
  · intro r u _ ih
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r ih

private lemma tensorPolyHomog_pow {k : ℕ}
    {u : TensorProduct (ZMod 2) MilnorDual MilnorDual}
    (hu : u ∈ tensorPolyHomog k) :
    ∀ r : ℕ, u ^ r ∈ tensorPolyHomog (r * k)
  | 0 => by
    simpa using one_mem_tensorPolyHomog
  | r + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact tensorPolyHomog_mul (tensorPolyHomog_pow hu r) hu

private lemma isWeightedHomogeneous_xi (i : ℕ) :
    MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi i) (2 ^ i - 1) := by
  by_cases hi : i = 0
  · subst hi
    simp only [xi_zero, pow_zero, Nat.sub_self]
    exact MvPolynomial.isWeightedHomogeneous_one (ZMod 2) milnorVarDeg
  · rw [xi_pos (Nat.pos_of_ne_zero hi)]
    exact MvPolynomial.isWeightedHomogeneous_X (ZMod 2) milnorVarDeg ⟨i, Nat.pos_of_ne_zero hi⟩

private lemma milnorComul_X_mem_tensorPolyHomog (k : ℕ+) :
    milnorComul (MvPolynomial.X k) ∈ tensorPolyHomog (milnorVarDeg k) := by
  simp only [milnorComul, MvPolynomial.aeval_X]
  apply Submodule.sum_mem
  intro i hi
  rw [Finset.mem_range] at hi
  have h1 : MvPolynomial.IsWeightedHomogeneous milnorVarDeg
      (xi ((k : ℕ) - i) ^ (2 ^ i)) (2 ^ i * (2 ^ ((k : ℕ) - i) - 1)) := by
    have hpow := (isWeightedHomogeneous_xi ((k : ℕ) - i)).pow (2 ^ i)
    simpa [smul_eq_mul] using hpow
  have h2 : MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi i) (2 ^ i - 1) :=
    isWeightedHomogeneous_xi i
  have hdeg : 2 ^ i * (2 ^ ((k : ℕ) - i) - 1) + (2 ^ i - 1) = milnorVarDeg k := by
    unfold milnorVarDeg
    have hle : i ≤ (k : ℕ) := Nat.le_of_lt_succ hi
    have hpow_i_ge1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hmul : 2 ^ i * 2 ^ ((k : ℕ) - i) = 2 ^ (k : ℕ) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    have hsub : 2 ^ i * (2 ^ ((k : ℕ) - i) - 1) = 2 ^ (k : ℕ) - 2 ^ i := by
      rw [Nat.mul_sub_left_distrib, mul_one, hmul]
    have hle_pow : 2 ^ i ≤ 2 ^ (k : ℕ) := Nat.pow_le_pow_right (by decide) hle
    rw [hsub]
    omega
  exact tmul_mem_tensorPolyHomog hdeg h1 h2

private lemma milnorComul_monomial_mem_tensorPolyHomog (d : ℕ+ →₀ ℕ) (c : ZMod 2) :
    milnorComul (MvPolynomial.monomial d c) ∈ tensorPolyHomog (Finsupp.weight milnorVarDeg d) := by
  induction d using Finsupp.induction with
  | h0 =>
    have h1 : MvPolynomial.monomial (0 : ℕ+ →₀ ℕ) c = algebraMap (ZMod 2) MilnorDual c := by
      rw [MvPolynomial.algebraMap_eq, MvPolynomial.monomial_zero']
    rw [h1, AlgHom.commutes, Finsupp.weight_apply]
    simp only [Finsupp.sum_zero_index]
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c one_mem_tensorPolyHomog
  | ha k m d' hk hm ih =>
    have hmon : MvPolynomial.monomial (Finsupp.single k m + d') c =
        (MvPolynomial.X k) ^ m * MvPolynomial.monomial d' c := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
    rw [hmon, map_mul, map_pow]
    have hweight : Finsupp.weight milnorVarDeg (Finsupp.single k m + d') =
        m * milnorVarDeg k + Finsupp.weight milnorVarDeg d' := by
      rw [map_add, Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul]
    rw [hweight]
    exact tensorPolyHomog_mul (tensorPolyHomog_pow (milnorComul_X_mem_tensorPolyHomog k) m) ih

private lemma milnorComul_mem_tensorPolyHomog {p : MilnorDual} {k : ℕ}
    (hp : MvPolynomial.IsWeightedHomogeneous milnorVarDeg p k) :
    milnorComul p ∈ tensorPolyHomog k := by
  rw [p.as_sum, map_sum]
  apply Submodule.sum_mem
  intro d hd
  have hwd : Finsupp.weight milnorVarDeg d = k :=
    hp (MvPolynomial.mem_support_iff.mp hd)
  rw [← hwd]
  exact milnorComul_monomial_mem_tensorPolyHomog d (MvPolynomial.coeff d p)

private lemma tensorPolyDegProj_milnorComul (t : ℕ) (p : MilnorDual) :
    tensorPolyDegProj t (milnorComul p) = milnorComul (polyDegProj t p) := by
  obtain ⟨N, _, hsum⟩ := exists_bound_polyDegProj p
  let M := max N (t + 1)
  have hp : ∑ k ∈ Finset.range M, polyDegProj k p = p := hsum M (le_max_left _ _)
  conv_lhs => rw [← hp]
  rw [map_sum, map_sum]
  have hterm : ∀ k ∈ Finset.range M,
      tensorPolyDegProj t (milnorComul (polyDegProj k p)) =
        if t = k then milnorComul (polyDegProj k p) else 0 := by
    intro k _
    exact tensorPolyDegProj_eq_of_mem
      (milnorComul_mem_tensorPolyHomog
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k p)) t
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_eq_single t]
  · simp
  · intro k _ hkt
    rw [if_neg (Ne.symm hkt)]
  · intro ht
    exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self t) (le_max_right _ _))) ht

/-- Total Milnor-degree-`t` projection on `milnorAugIdeal ⊗ milnorAugIdeal`. -/
private noncomputable def tensorAugDegProj (t : ℕ) :
    TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal →ₗ[ZMod 2]
      TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal :=
  ∑ i ∈ Finset.range (t + 1), TensorProduct.map (augDegProj i) (augDegProj (t - i))

private lemma tensorAugDegProj_tmul (t : ℕ) (a b : milnorAugIdeal) :
    tensorAugDegProj t (a ⊗ₜ[ZMod 2] b) =
      ∑ i ∈ Finset.range (t + 1), (augDegProj i a) ⊗ₜ[ZMod 2] (augDegProj (t - i) b) := by
  rw [tensorAugDegProj, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact TensorProduct.map_tmul _ _ a b

private lemma tensorAugDegProj_map_augProj (t : ℕ)
    (u : TensorProduct (ZMod 2) MilnorDual MilnorDual) :
    tensorAugDegProj t (TensorProduct.map augProj augProj u) =
      TensorProduct.map augProj augProj (tensorPolyDegProj t u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    rw [TensorProduct.map_tmul, tensorAugDegProj_tmul, tensorPolyDegProj_tmul, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [TensorProduct.map_tmul, augDegProj_augProj, augDegProj_augProj]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]

private lemma tensorAugDegProj_milnorBarComul (t : ℕ) (a : milnorAugIdeal) :
    tensorAugDegProj t (milnorBarComul a) = milnorBarComul (augDegProj t a) := by
  simp only [milnorBarComul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Submodule.coe_subtype]
  rw [tensorAugDegProj_map_augProj, tensorPolyDegProj_milnorComul]
  rfl

/-! ### Degree projections on `CobarTerm 1`, `CobarTerm 2`, and `CobarTerm 3` -/

/-- Degree-`t` projection on `CobarTerm 1 = ℤ₂ ⊗ Ā*`. -/
private noncomputable def proj1 (t : ℕ) : CobarTerm 1 →ₗ[ZMod 2] CobarTerm 1 :=
  TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (augDegProj t)

private lemma proj1_tmul (t : ℕ) (c : ZMod 2) (a : milnorAugIdeal) :
    proj1 t (c ⊗ₜ[ZMod 2] a : CobarTerm 1) = (c ⊗ₜ[ZMod 2] augDegProj t a : CobarTerm 1) :=
  TensorProduct.map_tmul _ _ c a

/-- Total-degree-`t` projection on `CobarTerm 2 = F¹ ⊗ Ā*`. -/
private noncomputable def proj2 (t : ℕ) : CobarTerm 2 →ₗ[ZMod 2] CobarTerm 2 :=
  ∑ i ∈ Finset.range (t + 1), TensorProduct.map (proj1 i) (augDegProj (t - i))

private lemma proj2_tmul (t : ℕ) (u : CobarTerm 1) (b : milnorAugIdeal) :
    proj2 t (u ⊗ₜ[ZMod 2] b : CobarTerm 2) =
      ∑ i ∈ Finset.range (t + 1), ((proj1 i u) ⊗ₜ[ZMod 2] (augDegProj (t - i) b) : CobarTerm 2) := by
  rw [proj2, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact TensorProduct.map_tmul _ _ u b

/-- Total-degree-`t` projection on `CobarTerm 3 = F² ⊗ Ā*`. -/
private noncomputable def proj3 (t : ℕ) : CobarTerm 3 →ₗ[ZMod 2] CobarTerm 3 :=
  ∑ i ∈ Finset.range (t + 1), TensorProduct.map (proj2 i) (augDegProj (t - i))

private lemma proj3_tmul (t : ℕ) (z : CobarTerm 2) (b : milnorAugIdeal) :
    proj3 t (z ⊗ₜ[ZMod 2] b : CobarTerm 3) =
      ∑ i ∈ Finset.range (t + 1), ((proj2 i z) ⊗ₜ[ZMod 2] (augDegProj (t - i) b) : CobarTerm 3) := by
  rw [proj3, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact TensorProduct.map_tmul _ _ z b

private lemma proj1_mem_cobar1Homog (t : ℕ) (u : CobarTerm 1) :
    proj1 t u ∈ cobar1Homog t := by
  induction u using TensorProduct.induction_on with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | tmul c a =>
    change proj1 t ((c : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) ∈ cobar1Homog t
    rw [proj1_tmul]
    have hsmul : ((c : ZMod 2) ⊗ₜ[ZMod 2] augDegProj t a : CobarTerm 1) =
        (c : ZMod 2) • ((1 : ZMod 2) ⊗ₜ[ZMod 2] augDegProj t a : CobarTerm 1) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsmul]
    exact Submodule.smul_mem _ (c : ZMod 2)
      (Submodule.subset_span ⟨augDegProj t a, augDegProj_mem_augHomog t a, rfl⟩)
  | add u₁ u₂ ih₁ ih₂ =>
    rw [map_add]
    exact Submodule.add_mem _ ih₁ ih₂

private lemma proj2_mem_cobar2Homog (t : ℕ) (z : CobarTerm 2) :
    proj2 t z ∈ cobar2Homog t := by
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | tmul u b =>
    change proj2 t (u ⊗ₜ[ZMod 2] b : CobarTerm 2) ∈ cobar2Homog t
    rw [proj2_tmul]
    apply Submodule.sum_mem
    intro i hi
    rw [Finset.mem_range] at hi
    exact Submodule.subset_span
      ⟨i, t - i, by omega, proj1 i u, proj1_mem_cobar1Homog i u,
        augDegProj (t - i) b, augDegProj_mem_augHomog (t - i) b, rfl⟩
  | add z₁ z₂ ih₁ ih₂ =>
    rw [map_add]
    exact Submodule.add_mem _ ih₁ ih₂

private lemma exists_bound_proj1 (u : CobarTerm 1) :
    ∃ N : ℕ, (∀ i ≥ N, proj1 i u = 0) ∧
      (∀ M ≥ N, ∑ i ∈ Finset.range M, proj1 i u = u) := by
  induction u using TensorProduct.induction_on with
  | zero =>
    exact ⟨0, fun _ _ => map_zero _, fun _ _ => by simp⟩
  | tmul c a =>
    obtain ⟨N, hzero, hsum⟩ := exists_bound_augDegProj a
    refine ⟨N, ?_, ?_⟩
    · intro i hi
      rw [proj1_tmul, hzero i hi, TensorProduct.tmul_zero]
    · intro M hM
      have hcongr : ∀ i ∈ Finset.range M,
          proj1 i ((c : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) =
            ((c : ZMod 2) ⊗ₜ[ZMod 2] augDegProj i a : CobarTerm 1) :=
        fun i _ => proj1_tmul i c a
      change ∑ i ∈ Finset.range M, proj1 i ((c : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) = _
      rw [Finset.sum_congr rfl hcongr, ← TensorProduct.tmul_sum, hsum M hM]
  | add u₁ u₂ ih₁ ih₂ =>
    obtain ⟨N₁, hz₁, hs₁⟩ := ih₁
    obtain ⟨N₂, hz₂, hs₂⟩ := ih₂
    refine ⟨max N₁ N₂, ?_, ?_⟩
    · intro i hi
      rw [map_add, hz₁ i (le_trans (le_max_left _ _) hi),
        hz₂ i (le_trans (le_max_right _ _) hi), add_zero]
    · intro M hM
      simp only [map_add, Finset.sum_add_distrib]
      rw [hs₁ M (le_trans (le_max_left _ _) hM), hs₂ M (le_trans (le_max_right _ _) hM)]

private lemma exists_bound_proj2 (z : CobarTerm 2) :
    ∃ N : ℕ, ∀ M ≥ N, ∑ t ∈ Finset.range M, proj2 t z = z := by
  induction z using TensorProduct.induction_on with
  | zero =>
    exact ⟨0, fun _ _ => by simp⟩
  | tmul u b =>
    obtain ⟨N₁, hz₁, hs₁⟩ := exists_bound_proj1 u
    obtain ⟨N₂, hz₂, hs₂⟩ := exists_bound_augDegProj b
    refine ⟨N₁ + N₂, fun M hM => ?_⟩
    have hcongr : ∀ t ∈ Finset.range M,
        proj2 t (u ⊗ₜ[ZMod 2] b : CobarTerm 2) =
          ∑ i ∈ Finset.range (t + 1), (proj1 i u ⊗ₜ[ZMod 2] augDegProj (t - i) b : CobarTerm 2) :=
      fun t _ => proj2_tmul t u b
    rw [Finset.sum_congr rfl hcongr, Finset.sum_sigma']
    have hbij :
        ∑ p ∈ (Finset.range M).sigma (fun t => Finset.range (t + 1)),
          (proj1 p.2 u ⊗ₜ[ZMod 2] augDegProj (p.1 - p.2) b : CobarTerm 2) =
        ∑ q ∈ (Finset.range M ×ˢ Finset.range M).filter (fun q => q.1 + q.2 < M),
          (proj1 q.1 u ⊗ₜ[ZMod 2] augDegProj q.2 b : CobarTerm 2) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
        simp only [Prod.mk.injEq] at heq
        exact Sigma.ext (by omega) (heq_of_eq heq.1)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · exact Prod.ext rfl (by dsimp only; omega)
      · intro p _
        rfl
    rw [hbij]
    have hsub : Finset.range N₁ ×ˢ Finset.range N₂ ⊆
        (Finset.range M ×ˢ Finset.range M).filter (fun q => q.1 + q.2 < M) := by
      intro q hq
      simp only [Finset.mem_product, Finset.mem_range] at hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_product]
      simp only [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul]
      rw [hs₁ N₁ le_rfl, hs₂ N₂ le_rfl]
    · intro q _ hnot
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hnot
      rcases hnot with hi | hj
      · rw [hz₁ q.1 hi, TensorProduct.zero_tmul]
      · rw [hz₂ q.2 hj, TensorProduct.tmul_zero]
  | add z₁ z₂ ih₁ ih₂ =>
    obtain ⟨N₁, hs₁⟩ := ih₁
    obtain ⟨N₂, hs₂⟩ := ih₂
    refine ⟨max N₁ N₂, fun M hM => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [hs₁ M (le_trans (le_max_left _ _) hM), hs₂ M (le_trans (le_max_right _ _) hM)]

/-! ### Commutation of `proj2` / `proj3` with `cobarDiff 1` / `cobarDiff 2` -/

private lemma proj2_assoc_symm (t : ℕ) (c : ZMod 2)
    (v : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal) :
    proj2 t
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        (c ⊗ₜ[ZMod 2] v)) =
    (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      (c ⊗ₜ[ZMod 2] tensorAugDegProj t v) := by
  induction v using TensorProduct.induction_on with
  | zero =>
    rw [LinearMap.map_zero, TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero]
  | tmul a b =>
    rw [TensorProduct.assoc_symm_tmul, proj2_tmul, tensorAugDegProj_tmul,
      TensorProduct.tmul_sum]
    rw [← LinearEquiv.coe_toLinearMap, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [proj1_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_symm_tmul]
  | add v₁ v₂ ih₁ ih₂ =>
    rw [TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add, ih₁, ih₂,
      LinearMap.map_add, TensorProduct.tmul_add, LinearEquiv.map_add]

private lemma proj2_cobarDiff1 (t : ℕ) (u : CobarTerm 1) :
    proj2 t (cobarDiff 1 u) = cobarDiff 1 (proj1 t u) := by
  induction u using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
  | tmul c a =>
    change proj2 t (((0 : CobarTerm 1) ⊗ₜ[ZMod 2] a : CobarTerm 2) +
        (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((c : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul a)) =
      cobarDiff 1 (proj1 t ((c : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1))
    rw [proj1_tmul]
    change proj2 t (((0 : CobarTerm 1) ⊗ₜ[ZMod 2] a : CobarTerm 2) +
        (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((c : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul a)) =
      ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] augDegProj t a : CobarTerm 2) +
        (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((c : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (augDegProj t a))
    rw [TensorProduct.zero_tmul, zero_add, TensorProduct.zero_tmul, zero_add]
    rw [proj2_assoc_symm, tensorAugDegProj_milnorBarComul]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [LinearMap.map_add, ih₁, ih₂]

private lemma proj3_assoc_symm (t : ℕ) (u : CobarTerm 1)
    (v : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal) :
    proj3 t
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (u ⊗ₜ[ZMod 2] v)) =
    ∑ j ∈ Finset.range (t + 1),
      (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        ((proj1 j u) ⊗ₜ[ZMod 2] tensorAugDegProj (t - j) v) := by
  induction v using TensorProduct.induction_on with
  | zero =>
    rw [TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [LinearMap.map_zero, TensorProduct.tmul_zero, LinearEquiv.map_zero]
  | tmul b₁ b₂ =>
    rw [TensorProduct.assoc_symm_tmul, proj3_tmul]
    have hL :
        ∑ i ∈ Finset.range (t + 1),
          ((proj2 i (u ⊗ₜ[ZMod 2] b₁ : CobarTerm 2)) ⊗ₜ[ZMod 2] augDegProj (t - i) b₂ : CobarTerm 3) =
        ∑ i ∈ Finset.range (t + 1), ∑ j ∈ Finset.range (i + 1),
          (((proj1 j u) ⊗ₜ[ZMod 2] augDegProj (i - j) b₁) ⊗ₜ[ZMod 2] augDegProj (t - i) b₂ : CobarTerm 3) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [proj2_tmul, TensorProduct.sum_tmul]
    have hR :
        ∑ j ∈ Finset.range (t + 1),
          (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
            ((proj1 j u) ⊗ₜ[ZMod 2] tensorAugDegProj (t - j) (b₁ ⊗ₜ[ZMod 2] b₂)) =
        ∑ j ∈ Finset.range (t + 1), ∑ k ∈ Finset.range (t - j + 1),
          (((proj1 j u) ⊗ₜ[ZMod 2] augDegProj k b₁) ⊗ₜ[ZMod 2] augDegProj (t - j - k) b₂ : CobarTerm 3) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [tensorAugDegProj_tmul, TensorProduct.tmul_sum, ← LinearEquiv.coe_toLinearMap, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      exact TensorProduct.assoc_symm_tmul _ _ _
    rw [hL, hR, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff] at heq
      rcases heq with ⟨h2, h12⟩
      have h12' : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by simpa using h12
      exact Sigma.ext (by omega) (heq_of_eq h2)
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · refine Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hsub : t - p.2 - (p.1 - p.2) = t - p.1 := by omega
      rw [hsub]
  | add v₁ v₂ ih₁ ih₂ =>
    rw [TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add, ih₁, ih₂,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [LinearMap.map_add, TensorProduct.tmul_add, LinearEquiv.map_add]

private lemma proj3_cobarDiff2 (t : ℕ) (z : CobarTerm 2) :
    proj3 t (cobarDiff 2 z) = cobarDiff 2 (proj2 t z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
  | tmul u b =>
    have hL1 : proj3 t ((cobarDiff 1 u) ⊗ₜ[ZMod 2] b : CobarTerm 3) =
        ∑ i ∈ Finset.range (t + 1),
          ((cobarDiff 1 (proj1 i u)) ⊗ₜ[ZMod 2] augDegProj (t - i) b : CobarTerm 3) := by
      rw [proj3_tmul]
      apply Finset.sum_congr rfl
      intro i _
      rw [proj2_cobarDiff1]
    have hL2 :
        proj3 t
          ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
            (u ⊗ₜ[ZMod 2] milnorBarComul b)) =
        ∑ i ∈ Finset.range (t + 1),
          (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
            ((proj1 i u) ⊗ₜ[ZMod 2] milnorBarComul (augDegProj (t - i) b)) := by
      rw [proj3_assoc_symm]
      apply Finset.sum_congr rfl
      intro i _
      rw [tensorAugDegProj_milnorBarComul]
    change proj3 t
        (((cobarDiff 1 u) ⊗ₜ[ZMod 2] b : CobarTerm 3) +
          (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
            (u ⊗ₜ[ZMod 2] milnorBarComul b)) =
      cobarDiff 2 (proj2 t (u ⊗ₜ[ZMod 2] b : CobarTerm 2))
    rw [LinearMap.map_add, hL1, hL2, ← Finset.sum_add_distrib, proj2_tmul, map_sum]
    rfl
  | add z₁ z₂ ih₁ ih₂ =>
    simp only [LinearMap.map_add, ih₁, ih₂]

/-! ### Main theorem -/

/-- Milnor-degree decomposition of cobar `2`-cochains (`M2D3AA`). -/
theorem grade_decomp : CobarGradeDecomp where
  decomp z := by
    obtain ⟨N, hsum⟩ := exists_bound_proj2 z
    refine ⟨Finset.range N, fun t => proj2 t z, (hsum N le_rfl).symm, ?_, ?_⟩
    · intro t _
      exact proj2_mem_cobar2Homog t z
    · intro hz t _
      rw [← proj3_cobarDiff2, hz, map_zero]
  diff_sum s w := map_sum (cobarDiff 1) w s

end HopfInvariantOne.Impl.ExtCobar.Part2ReduceGrade
