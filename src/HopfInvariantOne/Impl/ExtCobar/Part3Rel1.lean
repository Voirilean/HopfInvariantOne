import HopfInvariantOne.Specs.CobarComplex

/-!
# Proof of Adams (1960), Theorem 2.5.1(3): `h_{i+2} h_i^2 = h_{i+1}^3` in `H³(A)`

For any `i : ℕ`, with `x_k = ξ₁^{2^k}` and `y_i = ξ₂^{2^i}` in `milnorAugIdeal`,
we construct the explicit 2-cochain witness
  `w = [y_i · x_{i+1} | x_i] + [x_{i+1} | y_i · x_i] + [y_i | y_i] ∈ F²(A*)`
and verify directly in the cobar complex that
  `δ²(w) = [x_{i+2} | x_i | x_i] + [x_{i+1} | x_{i+1} | x_{i+1}]`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.Part3Rel1

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex

private theorem add_sq_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (x y : R) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : R) = 0 := by
    calc (2 : R) = algebraMap (ZMod 2) R 2 := by rw [map_ofNat]
      _ = algebraMap (ZMod 2) R 0 := by rw [h2z]
      _ = 0 := map_zero _
  calc (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
    _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, add_zero]

private theorem add_pow_two_pow_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (x y : R) : ∀ m : ℕ, (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, pow_mul, add_pow_two_pow_zmod2 x y m, add_sq_zmod2, ← pow_mul, ← pow_mul]

private theorem add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : ZMod 2) • x = 0 := by rw [h2z, zero_smul]
  rwa [two_smul] at h2

private theorem sub_eq_add_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  have hneg : -y = y := (eq_neg_of_add_eq_zero_left (add_self_zmod2 y)).symm
  rw [sub_eq_add_neg, hneg]

private noncomputable def augMul (a b : milnorAugIdeal) : milnorAugIdeal :=
  ⟨a.1 * b.1, by
    change milnorCounit (a.1 * b.1) = 0
    have ha : milnorCounit a.1 = 0 := a.2
    rw [map_mul, ha, zero_mul]⟩

private noncomputable def xiTwoPowTwo (i : ℕ) : milnorAugIdeal :=
  ⟨xi 2 ^ (2 ^ i), by
    change milnorCounit (xi 2 ^ (2 ^ i)) = 0
    rw [map_pow, xi_pos (by omega), milnorCounit_xi_pos]
    exact zero_pow (pow_ne_zero i (by decide))⟩

private theorem xiOnePowTwo_mul_self (k : ℕ) :
    (xiOnePowTwo k).1 * (xiOnePowTwo k).1 = (xiOnePowTwo (k + 1)).1 := by
  change xi 1 ^ (2 ^ k) * xi 1 ^ (2 ^ k) = xi 1 ^ (2 ^ (k + 1))
  rw [← pow_add, ← two_mul, pow_succ, mul_comm]

private theorem milnorComul_xiOnePowTwo (k : ℕ) :
    milnorComul (xiOnePowTwo k).1 =
      (xiOnePowTwo k).1 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xiOnePowTwo k).1 := by
  change milnorComul (xi 1 ^ (2 ^ k)) =
    (xi 1 ^ (2 ^ k)) ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xi 1 ^ (2 ^ k))
  rw [map_pow, milnorComul_xi_one, add_pow_two_pow_zmod2,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]

private theorem milnorComul_xiTwoPowTwo (i : ℕ) :
    milnorComul (xiTwoPowTwo i).1 =
      (xiTwoPowTwo i).1 ⊗ₜ[ZMod 2] 1 +
      (xiOnePowTwo (i + 1)).1 ⊗ₜ[ZMod 2] (xiOnePowTwo i).1 +
      1 ⊗ₜ[ZMod 2] (xiTwoPowTwo i).1 := by
  change milnorComul (xi 2 ^ (2 ^ i)) =
    (xi 2 ^ (2 ^ i)) ⊗ₜ[ZMod 2] 1 +
    (xi 1 ^ (2 ^ (i + 1))) ⊗ₜ[ZMod 2] (xi 1 ^ (2 ^ i)) +
    1 ⊗ₜ[ZMod 2] (xi 2 ^ (2 ^ i))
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
  have hexp : 2 * 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ, mul_comm]
  rw [hexp]

private theorem milnorBarComul_xiTwoPowTwo (i : ℕ) :
    milnorBarComul (xiTwoPowTwo i) = xiOnePowTwo (i + 1) ⊗ₜ[ZMod 2] xiOnePowTwo i := by
  simp only [milnorBarComul, LinearMap.comp_apply, Submodule.coe_subtype,
    AlgHom.toLinearMap_apply]
  rw [milnorComul_xiTwoPowTwo]
  simp only [map_add, TensorProduct.map_tmul, augProj_one, augProj_subtype,
    TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add, add_zero]

private theorem milnorBarComul_y_mul_x_succ (i : ℕ) :
    milnorBarComul (augMul (xiTwoPowTwo i) (xiOnePowTwo (i + 1))) =
      xiTwoPowTwo i ⊗ₜ[ZMod 2] xiOnePowTwo (i + 1) +
      xiOnePowTwo (i + 2) ⊗ₜ[ZMod 2] xiOnePowTwo i +
      xiOnePowTwo (i + 1) ⊗ₜ[ZMod 2] augMul (xiOnePowTwo (i + 1)) (xiOnePowTwo i) +
      xiOnePowTwo (i + 1) ⊗ₜ[ZMod 2] xiTwoPowTwo i := by
  simp only [milnorBarComul, LinearMap.comp_apply, Submodule.coe_subtype,
    AlgHom.toLinearMap_apply]
  change (TensorProduct.map augProj augProj)
    (milnorComul ((xiTwoPowTwo i).1 * (xiOnePowTwo (i + 1)).1)) = _
  rw [map_mul, milnorComul_xiTwoPowTwo i, milnorComul_xiOnePowTwo (i + 1)]
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    map_add, TensorProduct.map_tmul, augProj_one, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, zero_add, add_zero]
  have h1 : (xiOnePowTwo (i + 1)).1 * (xiOnePowTwo (i + 1)).1 = (xiOnePowTwo (i + 2)).1 :=
    xiOnePowTwo_mul_self (i + 1)
  have h2 : (xiOnePowTwo i).1 * (xiOnePowTwo (i + 1)).1 =
      (augMul (xiOnePowTwo (i + 1)) (xiOnePowTwo i)).1 := mul_comm _ _
  rw [h1, h2]
  simp only [augProj_subtype]
  abel

private theorem milnorBarComul_y_mul_x (i : ℕ) :
    milnorBarComul (augMul (xiTwoPowTwo i) (xiOnePowTwo i)) =
      xiTwoPowTwo i ⊗ₜ[ZMod 2] xiOnePowTwo i +
      augMul (xiOnePowTwo (i + 1)) (xiOnePowTwo i) ⊗ₜ[ZMod 2] xiOnePowTwo i +
      xiOnePowTwo (i + 1) ⊗ₜ[ZMod 2] xiOnePowTwo (i + 1) +
      xiOnePowTwo i ⊗ₜ[ZMod 2] xiTwoPowTwo i := by
  simp only [milnorBarComul, LinearMap.comp_apply, Submodule.coe_subtype,
    AlgHom.toLinearMap_apply]
  change (TensorProduct.map augProj augProj)
    (milnorComul ((xiTwoPowTwo i).1 * (xiOnePowTwo i).1)) = _
  rw [map_mul, milnorComul_xiTwoPowTwo i, milnorComul_xiOnePowTwo i]
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    map_add, TensorProduct.map_tmul, augProj_one, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, zero_add, add_zero]
  have h1 : (xiOnePowTwo i).1 * (xiOnePowTwo i).1 = (xiOnePowTwo (i + 1)).1 :=
    xiOnePowTwo_mul_self i
  have h2 : (xiOnePowTwo (i + 1)).1 * (xiOnePowTwo i).1 =
      (augMul (xiOnePowTwo (i + 1)) (xiOnePowTwo i)).1 := rfl
  rw [h1, h2]
  simp only [augProj_subtype]
  abel

private noncomputable def bar2 (a b : milnorAugIdeal) : CobarTerm 2 :=
  ((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b

private noncomputable def bar3 (a b c : milnorAugIdeal) : CobarTerm 3 :=
  (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c

private theorem cobarDiff_bar1 (a : milnorAugIdeal) :
    cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) =
      (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul a) := by
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] a : CobarTerm 2) +
    ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm 2) = _
  rw [TensorProduct.zero_tmul, zero_add]

private theorem cobarDiff_bar2 (a b : milnorAugIdeal) :
    cobarDiff 2 (bar2 a b) =
      (((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul a)) ⊗ₜ[ZMod 2] b : CobarTerm 3) +
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
          (((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) ⊗ₜ[ZMod 2] milnorBarComul b) : CobarTerm 3) := by
  change ((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1)) ⊗ₜ[ZMod 2] b : CobarTerm 3) +
    ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) ⊗ₜ[ZMod 2] milnorBarComul b) : CobarTerm 3) = _
  rw [cobarDiff_bar1]

/-- Adams (1960), Theorem 2.5.1(3): `h_{i+2} h_i^2 = h_{i+1}^3` in `H³(A)`. -/
theorem theorem_rel1 :
    ∀ i : ℕ,
      cobarCup 1 2 (hClass (i + 2)) (cobarCup 1 1 (hClass i) (hClass i)) =
      cobarCup 1 2 (hClass (i + 1)) (cobarCup 1 1 (hClass (i + 1)) (hClass (i + 1))) := by
  intro i
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  let xi0 := xiOnePowTwo i
  let xi1 := xiOnePowTwo (i + 1)
  let xi2 := xiOnePowTwo (i + 2)
  let y := xiTwoPowTwo i
  let yx1 := augMul y xi1
  let yx0 := augMul y xi0
  let x10 := augMul xi1 xi0
  let w : CobarTerm 2 := bar2 yx1 xi0 + bar2 xi1 yx0 + bar2 y y
  refine ⟨w, Subtype.ext ?_⟩
  change cobarDiff 2 w = bar3 xi2 xi0 xi0 - bar3 xi1 xi1 xi1
  rw [sub_eq_add_zmod2]
  have hw1 : cobarDiff 2 (bar2 yx1 xi0) =
      bar3 y xi1 xi0 + bar3 xi2 xi0 xi0 + bar3 xi1 x10 xi0 + bar3 xi1 y xi0 := by
    rw [cobarDiff_bar2, milnorBarComul_y_mul_x_succ, milnorBarComul_xiOnePowTwo]
    simp only [TensorProduct.tmul_zero, LinearEquiv.map_zero, add_zero,
      TensorProduct.tmul_add, LinearEquiv.map_add, TensorProduct.assoc_symm_tmul,
      TensorProduct.add_tmul]
    rfl
  have hw2 : cobarDiff 2 (bar2 xi1 yx0) =
      bar3 xi1 y xi0 + bar3 xi1 x10 xi0 + bar3 xi1 xi1 xi1 + bar3 xi1 xi0 y := by
    rw [cobarDiff_bar2, milnorBarComul_xiOnePowTwo, milnorBarComul_y_mul_x]
    simp only [TensorProduct.tmul_zero, LinearEquiv.map_zero, TensorProduct.zero_tmul, zero_add,
      TensorProduct.tmul_add, LinearEquiv.map_add, TensorProduct.assoc_symm_tmul]
    rfl
  have hw3 : cobarDiff 2 (bar2 y y) =
      bar3 xi1 xi0 y + bar3 y xi1 xi0 := by
    rw [cobarDiff_bar2, milnorBarComul_xiTwoPowTwo]
    simp only [TensorProduct.assoc_symm_tmul]
    rfl
  change cobarDiff 2 (bar2 yx1 xi0 + bar2 xi1 yx0 + bar2 y y) = _
  rw [LinearMap.map_add, LinearMap.map_add, hw1, hw2, hw3]
  have hcancel : ∀ (a b c d e f : CobarTerm 3),
      (a + e + b + c) + (c + b + f + d) + (d + a) = e + f := by
    intro a b c d e f
    calc (a + e + b + c) + (c + b + f + d) + (d + a)
        = (a + a) + (b + b) + (c + c) + (d + d) + (e + f) := by abel
      _ = e + f := by simp only [add_self_zmod2, zero_add]
  exact hcancel (bar3 y xi1 xi0) (bar3 xi1 x10 xi0) (bar3 xi1 y xi0) (bar3 xi1 xi0 y)
    (bar3 xi2 xi0 xi0) (bar3 xi1 xi1 xi1)

end HopfInvariantOne.Impl.ExtCobar.Part3Rel1
