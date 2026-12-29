import HopfInvariantOne.Specs.Chapter2ExtBundles

/-!
# Primitive of the cobar coboundary `h_{k-2} h_k² = 0` in `H³(A)` (Adams 1960, Theorem 2.5.1(3))

Constructs `NullTripleData k` for all `k ≥ 2`: with `i = k - 2`,
`x_m = ξ₁^{2^m}`, `y_m = ξ₂^{2^m}`, `z_m = ξ₃^{2^m}` in `Ā*`,
the homogeneous `2`-cochain of internal degree `2^{k-2} + 2^{k+1} = 9 · 2^i`,
```
wTriple = [x_{i+2} | x_{i+1} y_i] + [y_{i+1} | y_i] + [z_i | x_{i+1}]
        + [y_{i+1} | x_{i+1} x_i] + [x_{i+2} | x_{i+2} x_i] + [x_{i+2} x_i | x_{i+2}],
```
satisfies `δ² wTriple = [x_i | x_{i+2} | x_{i+2}] = cobarMul 2 1 (hPairCocycle (k - 2) k) (hCocycle k)`.
-/

namespace HopfInvariantOne.Impl.Chapter2Ext.NullTriple

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.Chapter2ExtBundles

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
    (x y : R) : ∀ m : ℕ, (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, pow_mul, add_pow_two_pow_zmod2 x y m, add_sq_zmod2, ← pow_mul, ← pow_mul]

private lemma add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : ZMod 2) • x = 0 := by rw [h2z, zero_smul]
  rwa [two_smul] at h2

private noncomputable def bar1 (a : milnorAugIdeal) : CobarTerm 1 :=
  (1 : ZMod 2) ⊗ₜ[ZMod 2] a

private noncomputable def bar2 (a b : milnorAugIdeal) : CobarTerm 2 :=
  bar1 a ⊗ₜ[ZMod 2] b

private noncomputable def bar3 (a b c : milnorAugIdeal) : CobarTerm 3 :=
  bar2 a b ⊗ₜ[ZMod 2] c

private noncomputable def xiTwoPow (m : ℕ) : milnorAugIdeal :=
  ⟨xi 2 ^ (2 ^ m), by
    change milnorCounit (xi 2 ^ (2 ^ m)) = 0
    rw [map_pow, xi_pos (by omega), milnorCounit_xi_pos]
    exact zero_pow (pow_ne_zero m (by decide))⟩

private noncomputable def xiThreePow (m : ℕ) : milnorAugIdeal :=
  ⟨xi 3 ^ (2 ^ m), by
    change milnorCounit (xi 3 ^ (2 ^ m)) = 0
    rw [map_pow, xi_pos (by omega), milnorCounit_xi_pos]
    exact zero_pow (pow_ne_zero m (by decide))⟩

private noncomputable def augMul (a b : milnorAugIdeal) : milnorAugIdeal :=
  ⟨a.1 * b.1, by
    change milnorCounit (a.1 * b.1) = 0
    have ha : milnorCounit a.1 = 0 := a.2
    rw [map_mul, ha, zero_mul]⟩

private lemma xiOnePowTwo_mul_self (m : ℕ) :
    (xiOnePowTwo m).1 * (xiOnePowTwo m).1 = (xiOnePowTwo (m + 1)).1 := by
  change xi 1 ^ (2 ^ m) * xi 1 ^ (2 ^ m) = xi 1 ^ (2 ^ (m + 1))
  rw [← pow_add, pow_succ, mul_two]

private lemma milnorComul_xiOnePowTwo (m : ℕ) :
    milnorComul (xiOnePowTwo m).1 =
      (xiOnePowTwo m).1 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xiOnePowTwo m).1 := by
  change milnorComul (xi 1 ^ (2 ^ m)) =
    (xi 1 ^ (2 ^ m)) ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xi 1 ^ (2 ^ m))
  rw [map_pow, milnorComul_xi_one, add_pow_two_pow_zmod2,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]

private lemma milnorComul_xiTwoPow (m : ℕ) :
    milnorComul (xiTwoPow m).1 =
      (xiTwoPow m).1 ⊗ₜ[ZMod 2] 1 +
      (xiOnePowTwo (m + 1)).1 ⊗ₜ[ZMod 2] (xiOnePowTwo m).1 +
      1 ⊗ₜ[ZMod 2] (xiTwoPow m).1 := by
  change milnorComul (xi 2 ^ (2 ^ m)) =
    (xi 2 ^ (2 ^ m)) ⊗ₜ[ZMod 2] 1 +
    (xi 1 ^ (2 ^ (m + 1))) ⊗ₜ[ZMod 2] (xi 1 ^ (2 ^ m)) +
    1 ⊗ₜ[ZMod 2] (xi 2 ^ (2 ^ m))
  rw [map_pow]
  have hxi2_eq : xi 2 = MvPolynomial.X (⟨2, by omega⟩ : ℕ+) := xi_pos (by omega)
  have hxi2 : milnorComul (xi 2) =
      xi 2 ⊗ₜ[ZMod 2] 1 + (xi 1 ^ 2) ⊗ₜ[ZMod 2] xi 1 + 1 ⊗ₜ[ZMod 2] xi 2 := by
    rw [hxi2_eq]
    simp only [milnorComul, MvPolynomial.aeval_X, PNat.mk_coe, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    simp [xi_zero, hxi2_eq]
  rw [hxi2, add_pow_two_pow_zmod2, add_pow_two_pow_zmod2,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, one_pow, ← pow_mul]
  have hexp : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
  rw [hexp]

private lemma milnorBarComul_xiTwoPow (m : ℕ) :
    milnorBarComul (xiTwoPow m) =
      xiOnePowTwo (m + 1) ⊗ₜ[ZMod 2] xiOnePowTwo m := by
  simp only [milnorBarComul, LinearMap.comp_apply, Submodule.coe_subtype,
    AlgHom.toLinearMap_apply]
  rw [milnorComul_xiTwoPow]
  simp only [map_add, TensorProduct.map_tmul, augProj_one, augProj_subtype,
    TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add, add_zero]

private lemma milnorBarComul_xiThreePow (m : ℕ) :
    milnorBarComul (xiThreePow m) =
      xiTwoPow (m + 1) ⊗ₜ[ZMod 2] xiOnePowTwo m +
      xiOnePowTwo (m + 2) ⊗ₜ[ZMod 2] xiTwoPow m := by
  simp only [milnorBarComul, LinearMap.comp_apply, Submodule.coe_subtype,
    AlgHom.toLinearMap_apply, xiThreePow]
  rw [map_pow]
  have hxi3_eq : xi 3 = MvPolynomial.X (⟨3, by omega⟩ : ℕ+) := xi_pos (by omega)
  have hxi3 : milnorComul (xi 3) =
      xi 3 ⊗ₜ[ZMod 2] 1 +
      (xi 2 ^ 2) ⊗ₜ[ZMod 2] xi 1 +
      (xi 1 ^ 4) ⊗ₜ[ZMod 2] xi 2 +
      1 ⊗ₜ[ZMod 2] xi 3 := by
    rw [hxi3_eq]
    simp only [milnorComul, MvPolynomial.aeval_X, PNat.mk_coe, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    simp [xi_zero, hxi3_eq]
  rw [hxi3, add_pow_two_pow_zmod2, add_pow_two_pow_zmod2, add_pow_two_pow_zmod2,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
    ← pow_mul, ← pow_mul]
  have hexp1 : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
  have hexp2 : 4 * 2 ^ m = 2 ^ (m + 2) := by
    rw [pow_succ, pow_succ]
    ring
  rw [hexp1, hexp2, map_add, map_add, map_add,
    TensorProduct.map_tmul, TensorProduct.map_tmul,
    TensorProduct.map_tmul, TensorProduct.map_tmul, augProj_one]
  simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add, add_zero]
  congr 1
  · congr 1
    · exact augProj_subtype (xiTwoPow (m + 1))
    · exact augProj_subtype (xiOnePowTwo m)
  · congr 1
    · exact augProj_subtype (xiOnePowTwo (m + 2))
    · exact augProj_subtype (xiTwoPow m)

private lemma milnorBarComul_augMul_xi1 (a b : ℕ) :
    milnorBarComul (augMul (xiOnePowTwo a) (xiOnePowTwo b)) =
      xiOnePowTwo a ⊗ₜ[ZMod 2] xiOnePowTwo b +
      xiOnePowTwo b ⊗ₜ[ZMod 2] xiOnePowTwo a := by
  simp only [milnorBarComul, LinearMap.comp_apply, Submodule.coe_subtype,
    AlgHom.toLinearMap_apply, augMul]
  rw [map_mul, milnorComul_xiOnePowTwo a, milnorComul_xiOnePowTwo b,
    mul_add, add_mul, add_mul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  simp only [mul_one, one_mul, map_add, TensorProduct.map_tmul,
    augProj_one, augProj_subtype, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
    zero_add, add_zero]
  rw [add_comm]

private lemma milnorBarComul_x1_mul_y0 (i : ℕ) :
    milnorBarComul (augMul (xiOnePowTwo (i + 1)) (xiTwoPow i)) =
      xiOnePowTwo (i + 2) ⊗ₜ[ZMod 2] xiOnePowTwo i +
      xiOnePowTwo (i + 1) ⊗ₜ[ZMod 2] xiTwoPow i +
      xiTwoPow i ⊗ₜ[ZMod 2] xiOnePowTwo (i + 1) +
      xiOnePowTwo (i + 1) ⊗ₜ[ZMod 2] augMul (xiOnePowTwo (i + 1)) (xiOnePowTwo i) := by
  simp only [milnorBarComul, LinearMap.comp_apply, Submodule.coe_subtype,
    AlgHom.toLinearMap_apply, augMul]
  rw [map_mul, milnorComul_xiOnePowTwo (i + 1), milnorComul_xiTwoPow i,
    add_mul, mul_add, mul_add, mul_add, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  simp only [mul_one, one_mul, map_add, TensorProduct.map_tmul,
    augProj_one, augProj_subtype, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
    zero_add, add_zero]
  rw [xiOnePowTwo_mul_self (i + 1), augProj_subtype (xiOnePowTwo (i + 2))]
  have hmul : augProj ((xiOnePowTwo (i + 1)).1 * (xiOnePowTwo i).1) =
      augMul (xiOnePowTwo (i + 1)) (xiOnePowTwo i) :=
    augProj_subtype (augMul (xiOnePowTwo (i + 1)) (xiOnePowTwo i))
  rw [hmul]
  abel

private lemma cobarDiff_one_bar1 (a : milnorAugIdeal) :
    cobarDiff 1 (bar1 a) =
      (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul a) := by
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] a : CobarTerm 2) +
    ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm 2) = _
  rw [TensorProduct.zero_tmul, zero_add]

private lemma cobarDiff_two_bar2 (a b : milnorAugIdeal) :
    cobarDiff 2 (bar2 a b) =
      ((cobarDiff 1 (bar1 a)) ⊗ₜ[ZMod 2] b : CobarTerm 3) +
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (bar1 a ⊗ₜ[ZMod 2] milnorBarComul b) : CobarTerm 3) :=
  rfl

private lemma xi_weightedHomogeneous (n : ℕ) (hn : 0 < n) :
    MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi n) (2 ^ n - 1) := by
  have h := MvPolynomial.isWeightedHomogeneous_X (ZMod 2) milnorVarDeg (⟨n, hn⟩ : ℕ+)
  have hdeg : milnorVarDeg ⟨n, hn⟩ = 2 ^ n - 1 := rfl
  rw [hdeg] at h
  rwa [← xi_pos hn] at h

private lemma xiOnePowTwo_mem_augDegreePiece (m : ℕ) :
    xiOnePowTwo m ∈ augDegreePiece (2 ^ m) := by
  show (xiOnePowTwo m).1 ∈ milnorDegreePiece (2 ^ m)
  have h1 : MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi 1) 1 := by
    simpa using xi_weightedHomogeneous 1 (by omega)
  simpa [xiOnePowTwo] using h1.pow (2 ^ m)

private lemma xiTwoPow_mem_augDegreePiece (m : ℕ) :
    xiTwoPow m ∈ augDegreePiece (3 * 2 ^ m) := by
  show (xiTwoPow m).1 ∈ milnorDegreePiece (3 * 2 ^ m)
  have h2 : MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi 2) 3 := by
    simpa using xi_weightedHomogeneous 2 (by omega)
  have hpow := h2.pow (2 ^ m)
  have hdeg : 2 ^ m * 3 = 3 * 2 ^ m := by ring
  simpa [xiTwoPow, smul_eq_mul, hdeg] using hpow

private lemma xiThreePow_mem_augDegreePiece (m : ℕ) :
    xiThreePow m ∈ augDegreePiece (7 * 2 ^ m) := by
  show (xiThreePow m).1 ∈ milnorDegreePiece (7 * 2 ^ m)
  have h3 : MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi 3) 7 := by
    simpa using xi_weightedHomogeneous 3 (by omega)
  have hpow := h3.pow (2 ^ m)
  have hdeg : 2 ^ m * 7 = 7 * 2 ^ m := by ring
  simpa [xiThreePow, smul_eq_mul, hdeg] using hpow

private lemma augMul_mem_augDegreePiece {a b : milnorAugIdeal} {da db : ℕ}
    (ha : a ∈ augDegreePiece da) (hb : b ∈ augDegreePiece db) :
    augMul a b ∈ augDegreePiece (da + db) := by
  show a.1 * b.1 ∈ milnorDegreePiece (da + db)
  exact ha.mul hb

private lemma bar2_mem_cobarDegreePiece {a b : milnorAugIdeal} {da db t : ℕ}
    (ha : a ∈ augDegreePiece da) (hb : b ∈ augDegreePiece db) (ht : da + db = t) :
    bar2 a b ∈ cobarDegreePiece 2 t := by
  subst ht
  have hbar1 : bar1 a ∈ cobarDegreePiece 1 da := by
    refine Submodule.subset_span
      ⟨0, da, by omega, (1 : ZMod 2), ?_, a, ha, rfl⟩
    simp [cobarDegreePiece]
  exact Submodule.subset_span ⟨da, db, rfl, bar1 a, hbar1, b, hb, rfl⟩

private lemma cobarMul_triple_hCocycle (a b c : ℕ) :
    cobarMul 2 1 (hPairCocycle a b) (hCocycle c) =
      bar3 (xiOnePowTwo a) (xiOnePowTwo b) (xiOnePowTwo c) := by
  have hpair : hPairCocycle a b = bar2 (xiOnePowTwo a) (xiOnePowTwo b) := by
    change ((1 : ZMod 2) • bar1 (xiOnePowTwo a)) ⊗ₜ[ZMod 2] xiOnePowTwo b = _
    rw [one_smul]; rfl
  rw [hpair]
  change ((1 : ZMod 2) • bar2 (xiOnePowTwo a) (xiOnePowTwo b)) ⊗ₜ[ZMod 2] xiOnePowTwo c = _
  rw [one_smul]; rfl

/-- Explicit `NullTripleData k` for all `k ≥ 2` (Adams 1960, Theorem 2.5.1(3),
relation `h_{i+2}² h_i = 0` with `i = k - 2`). -/
noncomputable def nullTripleData (k : ℕ) (hk : 2 ≤ k) : NullTripleData k := by
  let i := k - 2
  have hk2 : i + 2 = k := by omega
  have hdeg_total : 2 ^ (k - 2) + 2 ^ (k + 1) = 9 * 2 ^ i := by
    have hk3 : k + 1 = i + 3 := by omega
    rw [hk3]
    change 2 ^ i + 2 ^ (i + 3) = 9 * 2 ^ i
    rw [pow_succ, pow_succ, pow_succ]
    ring
  let x0 := xiOnePowTwo i
  let x1 := xiOnePowTwo (i + 1)
  let x2 := xiOnePowTwo (i + 2)
  let y0 := xiTwoPow i
  let y1 := xiTwoPow (i + 1)
  let z0 := xiThreePow i
  let x1x0 := augMul x1 x0
  let x1y0 := augMul x1 y0
  let x2x0 := augMul x2 x0
  let w : CobarTerm 2 :=
    bar2 x2 x1y0 + bar2 y1 y0 + bar2 z0 x1 + bar2 y1 x1x0 +
      bar2 x2 x2x0 + bar2 x2x0 x2
  refine ⟨w, ?_, ?_⟩
  · rw [cobarMul_triple_hCocycle, ← hk2]
    change cobarDiff 2 w = bar3 x0 x2 x2
    have hd1 : cobarDiff 2 (bar2 x2 x1y0) =
        bar3 x2 x2 x0 + bar3 x2 x1 y0 + bar3 x2 y0 x1 + bar3 x2 x1 x1x0 := by
      rw [cobarDiff_two_bar2, cobarDiff_one_bar1, milnorBarComul_xiOnePowTwo,
        TensorProduct.tmul_zero, LinearEquiv.map_zero, TensorProduct.zero_tmul, zero_add]
      change (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (bar1 x2 ⊗ₜ[ZMod 2] milnorBarComul (augMul (xiOnePowTwo (i + 1)) (xiTwoPow i))) = _
      rw [milnorBarComul_x1_mul_y0]
      simp only [TensorProduct.tmul_add, LinearEquiv.map_add, TensorProduct.assoc_symm_tmul]
      rfl
    have hd2 : cobarDiff 2 (bar2 y1 y0) =
        bar3 x2 x1 y0 + bar3 y1 x1 x0 := by
      rw [cobarDiff_two_bar2, cobarDiff_one_bar1]
      change (((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiTwoPow (i + 1)))) ⊗ₜ[ZMod 2] y0 : CobarTerm 3) +
        ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
          (bar1 y1 ⊗ₜ[ZMod 2] milnorBarComul (xiTwoPow i)) : CobarTerm 3) = _
      rw [milnorBarComul_xiTwoPow (i + 1), milnorBarComul_xiTwoPow i]
      simp only [TensorProduct.assoc_symm_tmul]
      rfl
    have hd3 : cobarDiff 2 (bar2 z0 x1) =
        bar3 y1 x0 x1 + bar3 x2 y0 x1 := by
      rw [cobarDiff_two_bar2, cobarDiff_one_bar1, milnorBarComul_xiOnePowTwo,
        TensorProduct.tmul_zero, LinearEquiv.map_zero, add_zero]
      change ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiThreePow i))) ⊗ₜ[ZMod 2] x1 = _
      rw [milnorBarComul_xiThreePow i]
      simp only [TensorProduct.tmul_add, LinearEquiv.map_add, TensorProduct.assoc_symm_tmul,
        TensorProduct.add_tmul]
      rfl
    have hd4 : cobarDiff 2 (bar2 y1 x1x0) =
        bar3 x2 x1 x1x0 + bar3 y1 x1 x0 + bar3 y1 x0 x1 := by
      rw [cobarDiff_two_bar2, cobarDiff_one_bar1]
      change (((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiTwoPow (i + 1)))) ⊗ₜ[ZMod 2] x1x0 : CobarTerm 3) +
        ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
          (bar1 y1 ⊗ₜ[ZMod 2] milnorBarComul (augMul (xiOnePowTwo (i + 1)) (xiOnePowTwo i))) :
          CobarTerm 3) = _
      rw [milnorBarComul_xiTwoPow (i + 1), milnorBarComul_augMul_xi1 (i + 1) i]
      simp only [TensorProduct.tmul_add, LinearEquiv.map_add, TensorProduct.assoc_symm_tmul]
      change bar3 x2 x1 x1x0 + (bar3 y1 x1 x0 + bar3 y1 x0 x1) = _
      abel
    have hd5 : cobarDiff 2 (bar2 x2 x2x0) =
        bar3 x2 x2 x0 + bar3 x2 x0 x2 := by
      rw [cobarDiff_two_bar2, cobarDiff_one_bar1, milnorBarComul_xiOnePowTwo,
        TensorProduct.tmul_zero, LinearEquiv.map_zero, TensorProduct.zero_tmul, zero_add]
      change (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (bar1 x2 ⊗ₜ[ZMod 2] milnorBarComul (augMul (xiOnePowTwo (i + 2)) (xiOnePowTwo i))) = _
      rw [milnorBarComul_augMul_xi1 (i + 2) i]
      simp only [TensorProduct.tmul_add, LinearEquiv.map_add, TensorProduct.assoc_symm_tmul]
      rfl
    have hd6 : cobarDiff 2 (bar2 x2x0 x2) =
        bar3 x2 x0 x2 + bar3 x0 x2 x2 := by
      rw [cobarDiff_two_bar2, cobarDiff_one_bar1, milnorBarComul_xiOnePowTwo,
        TensorProduct.tmul_zero, LinearEquiv.map_zero, add_zero]
      change ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (augMul (xiOnePowTwo (i + 2)) (xiOnePowTwo i))))
          ⊗ₜ[ZMod 2] x2 = _
      rw [milnorBarComul_augMul_xi1 (i + 2) i]
      simp only [TensorProduct.tmul_add, LinearEquiv.map_add, TensorProduct.assoc_symm_tmul,
        TensorProduct.add_tmul]
      rfl
    simp only [w, LinearMap.map_add, hd1, hd2, hd3, hd4, hd5, hd6]
    have hrearr :
        bar3 x2 x2 x0 + bar3 x2 x1 y0 + bar3 x2 y0 x1 + bar3 x2 x1 x1x0 +
        (bar3 x2 x1 y0 + bar3 y1 x1 x0) +
        (bar3 y1 x0 x1 + bar3 x2 y0 x1) +
        (bar3 x2 x1 x1x0 + bar3 y1 x1 x0 + bar3 y1 x0 x1) +
        (bar3 x2 x2 x0 + bar3 x2 x0 x2) +
        (bar3 x2 x0 x2 + bar3 x0 x2 x2) =
        bar3 x0 x2 x2 +
        (bar3 x2 x2 x0 + bar3 x2 x2 x0) +
        (bar3 x2 x1 y0 + bar3 x2 x1 y0) +
        (bar3 x2 y0 x1 + bar3 x2 y0 x1) +
        (bar3 x2 x1 x1x0 + bar3 x2 x1 x1x0) +
        (bar3 y1 x1 x0 + bar3 y1 x1 x0) +
        (bar3 y1 x0 x1 + bar3 y1 x0 x1) +
        (bar3 x2 x0 x2 + bar3 x2 x0 x2) := by
      abel
    rw [hrearr]
    simp only [add_self_zmod2, add_zero]
  · rw [hdeg_total]
    have hx0 : x0 ∈ augDegreePiece (2 ^ i) := xiOnePowTwo_mem_augDegreePiece i
    have hx1 : x1 ∈ augDegreePiece (2 ^ (i + 1)) := xiOnePowTwo_mem_augDegreePiece (i + 1)
    have hx2 : x2 ∈ augDegreePiece (2 ^ (i + 2)) := xiOnePowTwo_mem_augDegreePiece (i + 2)
    have hy0 : y0 ∈ augDegreePiece (3 * 2 ^ i) := xiTwoPow_mem_augDegreePiece i
    have hy1 : y1 ∈ augDegreePiece (3 * 2 ^ (i + 1)) := xiTwoPow_mem_augDegreePiece (i + 1)
    have hz0 : z0 ∈ augDegreePiece (7 * 2 ^ i) := xiThreePow_mem_augDegreePiece i
    have hx1x0 : x1x0 ∈ augDegreePiece (2 ^ (i + 1) + 2 ^ i) :=
      augMul_mem_augDegreePiece hx1 hx0
    have hx1y0 : x1y0 ∈ augDegreePiece (2 ^ (i + 1) + 3 * 2 ^ i) :=
      augMul_mem_augDegreePiece hx1 hy0
    have hx2x0 : x2x0 ∈ augDegreePiece (2 ^ (i + 2) + 2 ^ i) :=
      augMul_mem_augDegreePiece hx2 hx0
    have ht1 : bar2 x2 x1y0 ∈ cobarDegreePiece 2 (9 * 2 ^ i) :=
      bar2_mem_cobarDegreePiece hx2 hx1y0 (by rw [pow_succ, pow_succ]; ring)
    have ht2 : bar2 y1 y0 ∈ cobarDegreePiece 2 (9 * 2 ^ i) :=
      bar2_mem_cobarDegreePiece hy1 hy0 (by rw [pow_succ]; ring)
    have ht3 : bar2 z0 x1 ∈ cobarDegreePiece 2 (9 * 2 ^ i) :=
      bar2_mem_cobarDegreePiece hz0 hx1 (by rw [pow_succ]; ring)
    have ht4 : bar2 y1 x1x0 ∈ cobarDegreePiece 2 (9 * 2 ^ i) :=
      bar2_mem_cobarDegreePiece hy1 hx1x0 (by rw [pow_succ]; ring)
    have ht5 : bar2 x2 x2x0 ∈ cobarDegreePiece 2 (9 * 2 ^ i) :=
      bar2_mem_cobarDegreePiece hx2 hx2x0 (by rw [pow_succ, pow_succ]; ring)
    have ht6 : bar2 x2x0 x2 ∈ cobarDegreePiece 2 (9 * 2 ^ i) :=
      bar2_mem_cobarDegreePiece hx2x0 hx2 (by rw [pow_succ, pow_succ]; ring)
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.add_mem _ (Submodule.add_mem _ ht1 ht2) ht3) ht4) ht5) ht6

/-- Existence of a homogeneous primitive for `h_{k-2} h_k² = 0` in `H³(A)` for all `k ≥ 2`. -/
theorem exists_triple (k : ℕ) (hk : 2 ≤ k) : Nonempty (NullTripleData k) :=
  ⟨nullTripleData k hk⟩

end HopfInvariantOne.Impl.Chapter2Ext.NullTriple
