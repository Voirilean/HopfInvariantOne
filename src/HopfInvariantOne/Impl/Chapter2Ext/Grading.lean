import HopfInvariantOne.Specs.Chapter2ExtBundles

/-!
# Internal-degree direct-sum gradings of `F(A*)`, `M(k)*`, and `C^*(M(k)*)` (`M8B`)

Proves `HopfInvariantOne.Specs.Chapter2ExtBundles.Grading k` for all `k ≥ 2` by constructing
explicit `ℤ₂`-linear internal-degree projections on `Ā*`, `F^s(A*)` (inductively on `s`),
`M(k)*`, and `C^s(M(k)*) = M(k)* ⊗ F^s(A*)`, showing that the projections satisfy the
internal direct-sum axioms (`DirectSum.Decomposition`), that the cobar differential
`cobarDiff s` commutes with `cobarProj`, and extracting the coordinate decomposition of a
homogeneous cochain along `(m₁*, m₂*, m₃*)`.
-/

open scoped TensorProduct DirectSum Classical

namespace HopfInvariantOne.Impl.Chapter2Ext.Grading

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.Chapter2ExtBundles

/-! ### General direct-sum decomposition from degree projections -/

/-- Build a `DirectSum.Decomposition` for a `ℕ`-indexed family of submodules from a
locally finite family of linear projections. -/
private noncomputable def decompositionOfProj {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (P : ℕ → Submodule (ZMod 2) M)
    (proj : ℕ → M →ₗ[ZMod 2] M)
    (hmem : ∀ t x, proj t x ∈ P t)
    (hproj_of_mem : ∀ {t} t' {x}, x ∈ P t → proj t' x = if t' = t then x else 0)
    (hbound : ∀ x, ∃ N : ℕ, (∀ t ≥ N, proj t x = 0) ∧
      (∀ K ≥ N, ∑ t ∈ Finset.range K, proj t x = x)) :
    DirectSum.Decomposition P where
  decompose' x :=
    ∑ t ∈ Finset.range (Classical.choose (hbound x)),
      DirectSum.of (fun i => P i) t ⟨proj t x, hmem t x⟩
  left_inv x := by
    let N := Classical.choose (hbound x)
    have hN := Classical.choose_spec (hbound x)
    change DirectSum.coeAddMonoidHom P
        (∑ t ∈ Finset.range N, DirectSum.of (fun i => P i) t ⟨proj t x, hmem t x⟩) = x
    rw [map_sum]
    have hterm : ∀ t ∈ Finset.range N,
        DirectSum.coeAddMonoidHom P (DirectSum.of (fun i => P i) t ⟨proj t x, hmem t x⟩) =
          proj t x := fun t _ => DirectSum.coeAddMonoidHom_of P t ⟨proj t x, hmem t x⟩
    rw [Finset.sum_congr rfl hterm]
    exact hN.2 N le_rfl
  right_inv y := by
    ext t
    let x := DirectSum.coeAddMonoidHom P y
    let N := Classical.choose (hbound x)
    have hN := Classical.choose_spec (hbound x)
    have hproj_x : proj t x = (y t).1 := by
      have hx : x = ∑ j ∈ y.support, (y j).1 := by
        change DirectSum.coeAddMonoidHom P y = _
        conv_lhs => rw [← DFinsupp.sum_single (f := y)]
        rw [DFinsupp.sum, map_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact DirectSum.coeAddMonoidHom_of P j (y j)
      rw [hx, map_sum]
      by_cases ht : t ∈ y.support
      · rw [Finset.sum_eq_single t]
        · rw [hproj_of_mem t (y t).2, if_pos rfl]
        · intro j _ hjt
          rw [hproj_of_mem t (y j).2, if_neg hjt.symm]
        · intro hnot; exact absurd ht hnot
      · have hyt : (y t).1 = 0 := by
          have h0 : y t = 0 := DFinsupp.not_mem_support_iff.mp ht
          simp [h0]
        rw [hyt]
        apply Finset.sum_eq_zero
        intro j hj
        have hjt : t ≠ j := fun h => ht (h ▸ hj)
        rw [hproj_of_mem t (y j).2, if_neg hjt]
    change ((∑ i ∈ Finset.range N, DirectSum.of (fun j => P j) i ⟨proj i x, hmem i x⟩) t).1 =
      (y t).1
    rw [DFinsupp.finset_sum_apply, AddSubmonoid.coe_finset_sum]
    have hterm : ∀ i ∈ Finset.range N,
        ((DirectSum.of (fun j => P j) i ⟨proj i x, hmem i x⟩) t).1 =
          if i = t then proj t x else 0 := by
      intro i _
      by_cases hit : i = t
      · subst hit; simp [DirectSum.of_eq_same]
      · simp [DirectSum.of_eq_of_ne i t _ hit, hit]
    rw [Finset.sum_congr rfl hterm]
    by_cases ht : t ∈ Finset.range N
    · rw [Finset.sum_eq_single t]
      · simp [hproj_x]
      · intro i _ hit; rw [if_neg hit]
      · intro hnot; exact absurd ht hnot
    · have hge : N ≤ t := by rw [Finset.mem_range] at ht; omega
      have h0 : proj t x = 0 := hN.1 t hge
      rw [hproj_x] at h0
      rw [h0]
      apply Finset.sum_eq_zero
      intro i hi
      have hit : i ≠ t := fun h => ht (h ▸ hi)
      rw [if_neg hit]

/-! ### Weighted degree projections on `MilnorDual` and `milnorAugIdeal` -/

private noncomputable def polyDegProj (n : ℕ) : MilnorDual →ₗ[ZMod 2] MilnorDual :=
  MvPolynomial.weightedHomogeneousComponent milnorVarDeg n

private lemma milnorCounit_eq_coeff_zero (p : MilnorDual) :
    milnorCounit p = MvPolynomial.coeff 0 p := by
  have hring : milnorCounit.toRingHom = MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [milnorCounit]
    · intro k; simp [milnorCounit]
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
    · intro n _ hne; rw [if_neg hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
  · have h0 : MvPolynomial.coeff d p = 0 := MvPolynomial.not_mem_support_iff.mp hd
    rw [h0]
    apply Finset.sum_eq_zero
    intro n _; simp [h0]

private lemma exists_bound_polyDegProj (p : MilnorDual) :
    ∃ N : ℕ, (∀ n ≥ N, polyDegProj n p = 0) ∧
      (∀ K ≥ N, ∑ n ∈ Finset.range K, polyDegProj n p = p) := by
  let N : ℕ := p.support.sup (fun d => Finsupp.weight milnorVarDeg d) + 1
  have hN : ∀ d ∈ p.support, Finsupp.weight milnorVarDeg d < N := fun d hd =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun d => Finsupp.weight milnorVarDeg d) hd)
  exact ⟨N, fun n hn => polyDegProj_eq_zero_of_lt hN hn,
    fun K hK => sum_polyDegProj_eq p K (fun d hd => lt_of_lt_of_le (hN d hd) hK)⟩

private noncomputable def augDegProj (n : ℕ) : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal where
  toFun a := ⟨polyDegProj n a.1, polyDegProj_mem_augIdeal n a⟩
  map_add' a b := Subtype.ext (map_add (polyDegProj n) a.1 b.1)
  map_smul' r a := Subtype.ext (map_smul (polyDegProj n) r a.1)

private lemma augDegProj_mem_augDegreePiece (n : ℕ) (a : milnorAugIdeal) :
    augDegProj n a ∈ augDegreePiece n := by
  change polyDegProj n a.1 ∈ milnorDegreePiece n
  rw [milnorDegreePiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
  exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous n a.1

private lemma augDegProj_eq_of_mem {t : ℕ} (t' : ℕ) {a : milnorAugIdeal}
    (ha : a ∈ augDegreePiece t) :
    augDegProj t' a = if t' = t then a else 0 := by
  have hhom : MvPolynomial.IsWeightedHomogeneous milnorVarDeg a.1 t := by
    change a.1 ∈ milnorDegreePiece t at ha
    rw [milnorDegreePiece, MvPolynomial.mem_weightedHomogeneousSubmodule] at ha
    exact ha
  apply Subtype.ext
  have h := polyDegProj_eq_of_isWeightedHomogeneous hhom t'
  by_cases hEq : t' = t
  · subst hEq; simp [augDegProj, h]
  · simp [augDegProj, h, hEq]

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
  · subst hd0; simp
  · have hne : (0 : ℕ+ →₀ ℕ) ≠ d := Ne.symm hd0
    simp [hne]

private lemma exists_bound_augDegProj (a : milnorAugIdeal) :
    ∃ N : ℕ, (∀ n ≥ N, augDegProj n a = 0) ∧
      (∀ K ≥ N, ∑ n ∈ Finset.range K, augDegProj n a = a) := by
  obtain ⟨N, hzero, hsum⟩ := exists_bound_polyDegProj a.1
  refine ⟨N, fun n hn => Subtype.ext (hzero n hn), fun K hK => Subtype.ext ?_⟩
  have hval : (∑ n ∈ Finset.range K, augDegProj n a).1 =
      ∑ n ∈ Finset.range K, (augDegProj n a).1 :=
    map_sum milnorAugIdeal.subtype _ _
  rw [hval]
  exact hsum K hK

/-! ### Homogeneity of `milnorComul` and `milnorBarComul` -/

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
      rw [if_pos rfl, Finset.sum_eq_single a]
      · rw [polyDegProj_eq_of_isWeightedHomogeneous hx, if_pos rfl,
          polyDegProj_eq_of_isWeightedHomogeneous hy, if_pos (by omega)]
      · intro i _ hia
        rw [polyDegProj_eq_of_isWeightedHomogeneous hx, if_neg hia, TensorProduct.zero_tmul]
      · intro ha; exact absurd (Finset.mem_range.mpr (by omega)) ha
    · rw [if_neg htk]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      by_cases hia : i = a
      · subst hia
        rw [polyDegProj_eq_of_isWeightedHomogeneous hy, if_neg (by omega), TensorProduct.tmul_zero]
      · rw [polyDegProj_eq_of_isWeightedHomogeneous hx, if_neg hia, TensorProduct.zero_tmul]
  · simp
  · intro u₁ u₂ _ _ ih₁ ih₂; rw [map_add, ih₁, ih₂]; split_ifs <;> simp
  · intro r u _ ih; rw [map_smul, ih]; split_ifs <;> simp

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
    · intro v₁ v₂ _ _ ih₁ ih₂; rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    · intro r v _ ih; rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
  · simp
  · intro u₁ u₂ _ _ ih₁ ih₂; rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  · intro r u _ ih; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih

private lemma tensorPolyHomog_pow {k : ℕ}
    {u : TensorProduct (ZMod 2) MilnorDual MilnorDual}
    (hu : u ∈ tensorPolyHomog k) :
    ∀ r : ℕ, u ^ r ∈ tensorPolyHomog (r * k)
  | 0 => by simpa using one_mem_tensorPolyHomog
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
  have h2 := isWeightedHomogeneous_xi i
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
  | ha k m d' _ _ ih =>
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
  have hwd := hp (MvPolynomial.mem_support_iff.mp hd)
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
        if t = k then milnorComul (polyDegProj k p) else 0 := fun k _ =>
    tensorPolyDegProj_eq_of_mem
      (milnorComul_mem_tensorPolyHomog
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k p)) t
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single t]
  · simp
  · intro k _ hkt; rw [if_neg (Ne.symm hkt)]
  · intro ht
    exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self t) (le_max_right _ _))) ht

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
  | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private lemma tensorAugDegProj_milnorBarComul (t : ℕ) (a : milnorAugIdeal) :
    tensorAugDegProj t (milnorBarComul a) = milnorBarComul (augDegProj t a) := by
  simp only [milnorBarComul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Submodule.coe_subtype]
  rw [tensorAugDegProj_map_augProj, tensorPolyDegProj_milnorComul]
  rfl

/-! ### Generic tensor-product degree projection helper -/

private lemma exists_bound_tensorProj
    {A B : Type*} [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B] [Module (ZMod 2) B]
    (pA : ℕ → A →ₗ[ZMod 2] A) (pB : ℕ → B →ₗ[ZMod 2] B)
    (hA : ∀ a, ∃ N, (∀ i ≥ N, pA i a = 0) ∧ (∀ K ≥ N, ∑ i ∈ Finset.range K, pA i a = a))
    (hB : ∀ b, ∃ N, (∀ j ≥ N, pB j b = 0) ∧ (∀ K ≥ N, ∑ j ∈ Finset.range K, pB j b = b))
    (x : TensorProduct (ZMod 2) A B) :
    let pT : ℕ → TensorProduct (ZMod 2) A B →ₗ[ZMod 2] TensorProduct (ZMod 2) A B :=
      fun t => ∑ i ∈ Finset.range (t + 1), TensorProduct.map (pA i) (pB (t - i))
    ∃ N : ℕ, (∀ t ≥ N, pT t x = 0) ∧ (∀ K ≥ N, ∑ t ∈ Finset.range K, pT t x = x) := by
  intro pT
  have hpT_tmul : ∀ t a b,
      pT t (a ⊗ₜ[ZMod 2] b) = ∑ i ∈ Finset.range (t + 1), (pA i a) ⊗ₜ[ZMod 2] (pB (t - i) b) := by
    intro t a b
    simp only [pT, LinearMap.sum_apply, TensorProduct.map_tmul]
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, fun _ _ => map_zero _, fun _ _ => by simp⟩
  | tmul a b =>
    obtain ⟨N₁, hz₁, hs₁⟩ := hA a
    obtain ⟨N₂, hz₂, hs₂⟩ := hB b
    refine ⟨N₁ + N₂, ?_, ?_⟩
    · intro t ht
      rw [hpT_tmul]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      by_cases hi1 : N₁ ≤ i
      · rw [hz₁ i hi1, TensorProduct.zero_tmul]
      · rw [hz₂ (t - i) (by omega), TensorProduct.tmul_zero]
    · intro K hK
      have hcongr : ∀ t ∈ Finset.range K,
          pT t (a ⊗ₜ[ZMod 2] b) =
            ∑ i ∈ Finset.range (t + 1), (pA i a) ⊗ₜ[ZMod 2] (pB (t - i) b) :=
        fun t _ => hpT_tmul t a b
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sigma']
      have hbij :
          ∑ p ∈ (Finset.range K).sigma (fun t => Finset.range (t + 1)),
            (pA p.2 a) ⊗ₜ[ZMod 2] (pB (p.1 - p.2) b) =
          ∑ q ∈ (Finset.range K ×ˢ Finset.range K).filter (fun q => q.1 + q.2 < K),
            (pA q.1 a) ⊗ₜ[ZMod 2] (pB q.2 b) := by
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
        · intro _ _; rfl
      rw [hbij]
      have hsub : Finset.range N₁ ×ˢ Finset.range N₂ ⊆
          (Finset.range K ×ˢ Finset.range K).filter (fun q => q.1 + q.2 < K) := by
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
  | add x₁ x₂ ih₁ ih₂ =>
    obtain ⟨N₁, hz₁, hs₁⟩ := ih₁
    obtain ⟨N₂, hz₂, hs₂⟩ := ih₂
    refine ⟨max N₁ N₂, ?_, ?_⟩
    · intro t ht
      rw [map_add, hz₁ t (le_trans (le_max_left _ _) ht),
        hz₂ t (le_trans (le_max_right _ _) ht), add_zero]
    · intro K hK
      simp only [map_add, Finset.sum_add_distrib]
      rw [hs₁ K (le_trans (le_max_left _ _) hK), hs₂ K (le_trans (le_max_right _ _) hK)]

/-! ### Recursive degree projections on `CobarTerm s` -/

/-- Degree-`t` projection on `CobarTerm s = (Ā*)^{⊗ s}`. -/
private noncomputable def cobarProj : (s : ℕ) → ℕ → CobarTerm s →ₗ[ZMod 2] CobarTerm s
  | 0, t => if t = 0 then LinearMap.id else 0
  | s + 1, t =>
      ∑ i ∈ Finset.range (t + 1), TensorProduct.map (cobarProj s i) (augDegProj (t - i))

private lemma cobarProj_succ_tmul (s t : ℕ) (u : CobarTerm s) (b : milnorAugIdeal) :
    cobarProj (s + 1) t (u ⊗ₜ[ZMod 2] b : CobarTerm (s + 1)) =
      ∑ i ∈ Finset.range (t + 1),
        ((cobarProj s i u) ⊗ₜ[ZMod 2] (augDegProj (t - i) b) : CobarTerm (s + 1)) := by
  rw [cobarProj, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact TensorProduct.map_tmul _ _ u b

private lemma cobarProj_mem : ∀ (s t : ℕ) (x : CobarTerm s),
    cobarProj s t x ∈ cobarDegreePiece s t
  | 0, t, x => by
    by_cases ht : t = 0
    · subst ht; simp [cobarDegreePiece]
    · simp [cobarProj, ht, cobarDegreePiece]
  | s + 1, t, x => by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul u b =>
      change cobarProj (s + 1) t (u ⊗ₜ[ZMod 2] b : CobarTerm (s + 1)) ∈ cobarDegreePiece (s + 1) t
      rw [cobarProj_succ_tmul]
      apply Submodule.sum_mem
      intro i hi
      rw [Finset.mem_range] at hi
      exact Submodule.subset_span
        ⟨i, t - i, by omega, cobarProj s i u, cobarProj_mem s i u,
          augDegProj (t - i) b, augDegProj_mem_augDegreePiece (t - i) b, rfl⟩
    | add x₁ x₂ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂

private lemma cobarProj_eq_of_mem : ∀ (s : ℕ) {t : ℕ} (t' : ℕ) {x : CobarTerm s},
    x ∈ cobarDegreePiece s t → cobarProj s t' x = if t' = t then x else 0
  | 0, t, t', x, hx => by
    by_cases ht : t = 0
    · subst ht
      by_cases ht' : t' = 0
      · subst ht'; simp [cobarProj]
      · simp [cobarProj, ht']
    · simp [cobarDegreePiece, ht] at hx
      subst hx
      simp
  | s + 1, t, t', x, hx => by
    refine Submodule.span_induction
      (p := fun x _ => cobarProj (s + 1) t' x = if t' = t then x else 0)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, j, hij, a, ha, b, hb, rfl⟩
      rw [cobarProj_succ_tmul]
      by_cases hEq : t' = t
      · subst hEq
        rw [if_pos rfl, Finset.sum_eq_single i]
        · rw [cobarProj_eq_of_mem s i ha, if_pos rfl,
            augDegProj_eq_of_mem (t' - i) hb, if_pos (by omega)]
        · intro r _ hri
          rw [cobarProj_eq_of_mem s r ha, if_neg hri, TensorProduct.zero_tmul]
        · intro hi; exact absurd (Finset.mem_range.mpr (by omega)) hi
      · rw [if_neg hEq]
        apply Finset.sum_eq_zero
        intro r hr
        rw [Finset.mem_range] at hr
        by_cases hri : r = i
        · subst hri
          rw [augDegProj_eq_of_mem (t' - r) hb, if_neg (by omega), TensorProduct.tmul_zero]
        · rw [cobarProj_eq_of_mem s r ha, if_neg hri, TensorProduct.zero_tmul]
    · simp
    · intro x₁ x₂ _ _ ih₁ ih₂; rw [map_add, ih₁, ih₂]; split_ifs <;> simp
    · intro r x _ ih; rw [map_smul, ih]; split_ifs <;> simp

private lemma exists_bound_cobarProj : ∀ (s : ℕ) (x : CobarTerm s),
    ∃ N : ℕ, (∀ t ≥ N, cobarProj s t x = 0) ∧
      (∀ K ≥ N, ∑ t ∈ Finset.range K, cobarProj s t x = x)
  | 0, x => by
    refine ⟨1, ?_, ?_⟩
    · intro t ht; simp [cobarProj, show t ≠ 0 by omega]
    · intro K hK
      have h0 : 0 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 0]
      · simp [cobarProj]
      · intro t _ ht; simp [cobarProj, ht]
      · intro h; exact absurd h0 h
  | s + 1, x =>
    exists_bound_tensorProj (cobarProj s) augDegProj
      (exists_bound_cobarProj s) exists_bound_augDegProj x

private lemma cobarProj_assoc_symm (s t : ℕ) (u : CobarTerm s)
    (v : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal) :
    cobarProj (s + 2) t
      ((TensorProduct.assoc (ZMod 2) (CobarTerm s) milnorAugIdeal milnorAugIdeal).symm
        (u ⊗ₜ[ZMod 2] v)) =
    ∑ j ∈ Finset.range (t + 1),
      (TensorProduct.assoc (ZMod 2) (CobarTerm s) milnorAugIdeal milnorAugIdeal).symm
        ((cobarProj s j u) ⊗ₜ[ZMod 2] tensorAugDegProj (t - j) v) := by
  induction v using TensorProduct.induction_on with
  | zero =>
    rw [TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [LinearMap.map_zero, TensorProduct.tmul_zero, LinearEquiv.map_zero]
  | tmul b₁ b₂ =>
    rw [TensorProduct.assoc_symm_tmul, cobarProj_succ_tmul]
    have hL :
        ∑ i ∈ Finset.range (t + 1),
          ((cobarProj (s + 1) i (u ⊗ₜ[ZMod 2] b₁ : CobarTerm (s + 1))) ⊗ₜ[ZMod 2]
            augDegProj (t - i) b₂ : CobarTerm (s + 2)) =
        ∑ i ∈ Finset.range (t + 1), ∑ j ∈ Finset.range (i + 1),
          (((cobarProj s j u) ⊗ₜ[ZMod 2] augDegProj (i - j) b₁) ⊗ₜ[ZMod 2]
            augDegProj (t - i) b₂ : CobarTerm (s + 2)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [cobarProj_succ_tmul, TensorProduct.sum_tmul]
    have hR :
        ∑ j ∈ Finset.range (t + 1),
          (TensorProduct.assoc (ZMod 2) (CobarTerm s) milnorAugIdeal milnorAugIdeal).symm
            ((cobarProj s j u) ⊗ₜ[ZMod 2] tensorAugDegProj (t - j) (b₁ ⊗ₜ[ZMod 2] b₂)) =
        ∑ j ∈ Finset.range (t + 1), ∑ k ∈ Finset.range (t - j + 1),
          (((cobarProj s j u) ⊗ₜ[ZMod 2] augDegProj k b₁) ⊗ₜ[ZMod 2]
            augDegProj (t - j - k) b₂ : CobarTerm (s + 2)) := by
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
      · exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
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

private lemma cobarProj_cobarDiff : ∀ (s t : ℕ) (x : CobarTerm s),
    cobarProj (s + 1) t (cobarDiff s x) = cobarDiff s (cobarProj s t x)
  | 0, _, _ => by simp [cobarDiff]
  | s + 1, t, x => by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul u b =>
      have hL1 : cobarProj (s + 2) t ((cobarDiff s u) ⊗ₜ[ZMod 2] b : CobarTerm (s + 2)) =
          ∑ i ∈ Finset.range (t + 1),
            ((cobarDiff s (cobarProj s i u)) ⊗ₜ[ZMod 2] augDegProj (t - i) b : CobarTerm (s + 2)) := by
        rw [cobarProj_succ_tmul]
        apply Finset.sum_congr rfl
        intro i _
        rw [cobarProj_cobarDiff s i u]
      have hL2 :
          cobarProj (s + 2) t
            ((TensorProduct.assoc (ZMod 2) (CobarTerm s) milnorAugIdeal milnorAugIdeal).symm
              (u ⊗ₜ[ZMod 2] milnorBarComul b)) =
          ∑ i ∈ Finset.range (t + 1),
            (TensorProduct.assoc (ZMod 2) (CobarTerm s) milnorAugIdeal milnorAugIdeal).symm
              ((cobarProj s i u) ⊗ₜ[ZMod 2] milnorBarComul (augDegProj (t - i) b)) := by
        rw [cobarProj_assoc_symm]
        apply Finset.sum_congr rfl
        intro i _
        rw [tensorAugDegProj_milnorBarComul]
      change cobarProj (s + 2) t
          (((cobarDiff s u) ⊗ₜ[ZMod 2] b : CobarTerm (s + 2)) +
            (TensorProduct.assoc (ZMod 2) (CobarTerm s) milnorAugIdeal milnorAugIdeal).symm
              (u ⊗ₜ[ZMod 2] milnorBarComul b)) =
        cobarDiff (s + 1) (cobarProj (s + 1) t (u ⊗ₜ[ZMod 2] b : CobarTerm (s + 1)))
      rw [LinearMap.map_add, hL1, hL2, ← Finset.sum_add_distrib, cobarProj_succ_tmul, map_sum]
      rfl
    | add x₁ x₂ ih₁ ih₂ => simp only [LinearMap.map_add, ih₁, ih₂]

/-! ### Degree projections on `MStar k` -/

private def mStarProj (k t : ℕ) : MStar k →ₗ[ZMod 2] MStar k where
  toFun f j := if mStarDeg k j = t then f j else 0
  map_add' f g := by ext j; by_cases h : mStarDeg k j = t <;> simp [h]
  map_smul' r f := by ext j; by_cases h : mStarDeg k j = t <;> simp [h]

private lemma mStarProj_mem (k t : ℕ) (f : MStar k) :
    mStarProj k t f ∈ mStarPiece k t := by
  have heq : mStarProj k t f =
      ∑ i : Fin 3,
        if mStarDeg k i = t then f i • (fun j : Fin 3 => if j = i then (1 : ZMod 2) else 0)
        else 0 := by
    ext j
    simp only [mStarProj, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
    by_cases hj : mStarDeg k j = t
    · rw [if_pos hj, Finset.sum_eq_single j]
      · simp [hj]
      · intro i _ hij; split_ifs <;> simp [Ne.symm hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    · rw [if_neg hj]
      symm
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with hi
      · have hij : j ≠ i := fun h => hj (h ▸ hi)
        simp [hij]
      · rfl
  rw [heq]
  apply Submodule.sum_mem
  intro i _
  split_ifs with hi
  · exact Submodule.smul_mem _ (f i) (Submodule.subset_span ⟨i, hi, rfl⟩)
  · exact Submodule.zero_mem _

private lemma mStarProj_eq_of_mem (k : ℕ) {t : ℕ} (t' : ℕ) {f : MStar k}
    (hf : f ∈ mStarPiece k t) :
    mStarProj k t' f = if t' = t then f else 0 := by
  refine Submodule.span_induction
    (p := fun f _ => mStarProj k t' f = if t' = t then f else 0)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨i, hi, rfl⟩
    ext j
    simp only [mStarProj, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hEq : t' = t
    · subst hEq
      by_cases hji : j = i
      · subst hji; simp [hi]
      · simp [hji]
    · by_cases hji : j = i
      · subst hji; simp [hi, hEq, Ne.symm hEq]
      · simp [hji, hEq]
  · simp
  · intro f₁ f₂ _ _ ih₁ ih₂; rw [map_add, ih₁, ih₂]; split_ifs <;> simp
  · intro r f _ ih; rw [map_smul, ih]; split_ifs <;> simp

private lemma mStarDeg_lt (k : ℕ) (i : Fin 3) : mStarDeg k i < 2 ^ (k + 1) + 1 := by
  unfold mStarDeg
  have hpow : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
  split_ifs <;> omega

private lemma exists_bound_mStarProj (k : ℕ) (f : MStar k) :
    ∃ N : ℕ, (∀ t ≥ N, mStarProj k t f = 0) ∧
      (∀ K ≥ N, ∑ t ∈ Finset.range K, mStarProj k t f = f) := by
  refine ⟨2 ^ (k + 1) + 1, ?_, ?_⟩
  · intro t ht
    ext j
    simp only [mStarProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    have hlt := mStarDeg_lt k j
    rw [if_neg (by omega)]
  · intro K hK
    ext j
    rw [Finset.sum_apply]
    simp only [mStarProj, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (mStarDeg k j)]
    · simp
    · intro t _ htj; rw [if_neg htj.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (mStarDeg_lt k j) hK)) hnot

/-! ### Degree projections on `MCochain k s` -/

private noncomputable def mCochainProj (k s t : ℕ) : MCochain k s →ₗ[ZMod 2] MCochain k s :=
  ∑ i ∈ Finset.range (t + 1), TensorProduct.map (mStarProj k i) (cobarProj s (t - i))

private lemma mCochainProj_tmul (k s t : ℕ) (f : MStar k) (w : CobarTerm s) :
    mCochainProj k s t (f ⊗ₜ[ZMod 2] w) =
      ∑ i ∈ Finset.range (t + 1), (mStarProj k i f) ⊗ₜ[ZMod 2] (cobarProj s (t - i) w) := by
  simp only [mCochainProj, LinearMap.sum_apply, TensorProduct.map_tmul]

private lemma mCochainProj_mem (k s t : ℕ) (z : MCochain k s) :
    mCochainProj k s t z ∈ mCochainPiece k s t := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | tmul f w =>
    rw [mCochainProj_tmul]
    apply Submodule.sum_mem
    intro i hi
    rw [Finset.mem_range] at hi
    exact Submodule.subset_span
      ⟨i, t - i, mStarProj k i f, cobarProj s (t - i) w, by omega,
        mStarProj_mem k i f, cobarProj_mem s (t - i) w, rfl⟩
  | add z₁ z₂ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂

private lemma mCochainProj_eq_of_mem (k s : ℕ) {t : ℕ} (t' : ℕ) {z : MCochain k s}
    (hz : z ∈ mCochainPiece k s t) :
    mCochainProj k s t' z = if t' = t then z else 0 := by
  refine Submodule.span_induction
    (p := fun z _ => mCochainProj k s t' z = if t' = t then z else 0)
    ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i, j, f, w, hij, hf, hw, rfl⟩
    rw [mCochainProj_tmul]
    by_cases hEq : t' = t
    · subst hEq
      rw [if_pos rfl, Finset.sum_eq_single i]
      · rw [mStarProj_eq_of_mem k i hf, if_pos rfl,
          cobarProj_eq_of_mem s (t' - i) hw, if_pos (by omega)]
      · intro r _ hri
        rw [mStarProj_eq_of_mem k r hf, if_neg hri, TensorProduct.zero_tmul]
      · intro hi; exact absurd (Finset.mem_range.mpr (by omega)) hi
    · rw [if_neg hEq]
      apply Finset.sum_eq_zero
      intro r hr
      rw [Finset.mem_range] at hr
      by_cases hri : r = i
      · subst hri
        rw [cobarProj_eq_of_mem s (t' - r) hw, if_neg (by omega), TensorProduct.tmul_zero]
      · rw [mStarProj_eq_of_mem k r hf, if_neg hri, TensorProduct.zero_tmul]
  · simp
  · intro z₁ z₂ _ _ ih₁ ih₂; rw [map_add, ih₁, ih₂]; split_ifs <;> simp
  · intro r z _ ih; rw [map_smul, ih]; split_ifs <;> simp

private lemma exists_bound_mCochainProj (k s : ℕ) (z : MCochain k s) :
    ∃ N : ℕ, (∀ t ≥ N, mCochainProj k s t z = 0) ∧
      (∀ K ≥ N, ∑ t ∈ Finset.range K, mCochainProj k s t z = z) :=
  exists_bound_tensorProj (mStarProj k) (cobarProj s)
    (exists_bound_mStarProj k) (exists_bound_cobarProj s) z

/-! ### Coordinate decomposition along `(m₁*, m₂*, m₃*)` -/

private noncomputable def coord (k s : ℕ) (i : Fin 3) : MCochain k s →ₗ[ZMod 2] CobarTerm s :=
  (TensorProduct.lid (ZMod 2) (CobarTerm s)).toLinearMap.comp
    (TensorProduct.map (LinearMap.proj i) LinearMap.id)

private lemma coord_tmul (k s : ℕ) (i : Fin 3) (f : MStar k) (w : CobarTerm s) :
    coord k s i (f ⊗ₜ[ZMod 2] w) = f i • w := by
  simp [coord]

private lemma mCochain_eq_sum_coords (k s : ℕ) (z : MCochain k s) :
    z = (mStarOne k ⊗ₜ[ZMod 2] coord k s 0 z) +
        (mStarTwo k ⊗ₜ[ZMod 2] coord k s 1 z) +
        (mStarThree k ⊗ₜ[ZMod 2] coord k s 2 z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f w =>
    simp only [coord_tmul]
    have hf : f = f 0 • mStarOne k + f 1 • mStarTwo k + f 2 • mStarThree k := by
      ext j
      fin_cases j <;> simp [mStarOne, mStarTwo, mStarThree]
    conv_lhs => rw [hf]
    simp only [TensorProduct.add_tmul, TensorProduct.smul_tmul]
  | add z₁ z₂ ih₁ ih₂ =>
    simp only [map_add, TensorProduct.tmul_add]
    conv_lhs => rw [ih₁, ih₂]
    abel

private lemma mStarPiece_coord_eq_zero (k t : ℕ) (i : Fin 3) (hne : t ≠ mStarDeg k i)
    {f : MStar k} (hf : f ∈ mStarPiece k t) : f i = 0 := by
  have hle : mStarPiece k t ≤ LinearMap.ker (LinearMap.proj (R := ZMod 2) i) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    refine LinearMap.mem_ker.2 ?_
    change (if i = j then (1 : ZMod 2) else 0) = 0
    have hij : i ≠ j := fun h => hne (by rw [← hj, h])
    simp [hij]
  exact LinearMap.mem_ker.1 (hle hf)

private lemma coord_mem_cobarDegreePiece (k s t : ℕ) (i : Fin 3) {z : MCochain k s}
    (hz : z ∈ mCochainPiece k s t) :
    coord k s i z ∈ cobarDegreePiece s (t - mStarDeg k i) ∧
      (t < mStarDeg k i → coord k s i z = 0) := by
  refine Submodule.span_induction
    (p := fun z _ => coord k s i z ∈ cobarDegreePiece s (t - mStarDeg k i) ∧
      (t < mStarDeg k i → coord k s i z = 0))
    ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a, b, f, w, hab, hf, hw, rfl⟩
    rw [coord_tmul]
    by_cases ha : a = mStarDeg k i
    · have hjb : b = t - mStarDeg k i := by omega
      constructor
      · rw [← hjb]
        exact Submodule.smul_mem _ (f i) hw
      · intro hlt; omega
    · have h0 : f i = 0 := mStarPiece_coord_eq_zero k a i ha hf
      rw [h0, zero_smul]
      exact ⟨Submodule.zero_mem _, fun _ => rfl⟩
  · exact ⟨by rw [map_zero]; exact Submodule.zero_mem _, fun _ => map_zero _⟩
  · intro z₁ z₂ _ _ ih₁ ih₂
    rw [map_add]
    exact ⟨Submodule.add_mem _ ih₁.1 ih₂.1, fun hlt => by rw [ih₁.2 hlt, ih₂.2 hlt, add_zero]⟩
  · intro r z _ ih
    rw [map_smul]
    exact ⟨Submodule.smul_mem _ r ih.1, fun hlt => by rw [ih.2 hlt, smul_zero]⟩

/-! ### Main theorem -/

/-- Internal-degree direct-sum gradings of `F(A*)`, `M(k)*`, and `C^*(M(k)*)` (`M8B`). -/
theorem grading (k : ℕ) (_hk : 2 ≤ k) : Grading k where
  cobarDecomp s :=
    ⟨decompositionOfProj (fun t => cobarDegreePiece (s := s) t) (cobarProj s)
      (cobarProj_mem s) (cobarProj_eq_of_mem s) (exists_bound_cobarProj s)⟩
  mCochainDecomp s :=
    ⟨decompositionOfProj (fun t => mCochainPiece k s t) (mCochainProj k s)
      (mCochainProj_mem k s) (mCochainProj_eq_of_mem k s) (exists_bound_mCochainProj k s)⟩
  mStarDecomp :=
    ⟨decompositionOfProj (fun t => mStarPiece k t) (mStarProj k)
      (mStarProj_mem k) (mStarProj_eq_of_mem k) (exists_bound_mStarProj k)⟩
  homog_coboundary s t w hw hr := by
    obtain ⟨x, rfl⟩ := hr
    refine ⟨cobarProj s t x, cobarProj_mem s t x, ?_⟩
    rw [← cobarProj_cobarDiff s t x, cobarProj_eq_of_mem (s + 1) t hw, if_pos rfl]
  coord_mem_piece s t z hz := by
    refine ⟨fun i => coord k s i z, mCochain_eq_sum_coords k s z, ?_, ?_, ?_, ?_, ?_⟩
    · have h := (coord_mem_cobarDegreePiece k s t 0 hz).1
      simpa [mStarDeg] using h
    · have h := (coord_mem_cobarDegreePiece k s t 1 hz).1
      simpa [mStarDeg] using h
    · have h := (coord_mem_cobarDegreePiece k s t 2 hz).1
      simpa [mStarDeg] using h
    · intro hlt
      exact (coord_mem_cobarDegreePiece k s t 1 hz).2 (by simpa [mStarDeg] using hlt)
    · intro hlt
      exact (coord_mem_cobarDegreePiece k s t 2 hz).2 (by simpa [mStarDeg] using hlt)

end HopfInvariantOne.Impl.Chapter2Ext.Grading
