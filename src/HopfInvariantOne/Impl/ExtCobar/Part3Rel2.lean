import HopfInvariantOne.Specs.CobarComplex

/-!
# Proof of Adams (1960), Theorem 2.5.1(3): `h_{i+2}^2 h_i = 0` in `H^3(A)`

Proves the second cubic relation in the cobar cohomology `H^3(A) = Ext_A^3(ℤ₂, ℤ₂)`:
for all `i : ℕ`,
`cobarCup 1 2 (hClass (i + 2)) (cobarCup 1 1 (hClass (i + 2)) (hClass i)) = 0`.

Let `x_k = ξ₁^{2^k}`, `y_k = ξ₂^{2^k}`, `z_k = ξ₃^{2^k}` in `Ā*`.
The 3-cocycle `[x_{i+2} | x_{i+2} | x_i]` is the coboundary `δ²(b)` of the explicit
2-cochain
`b = [x_{i+2} | x_{i+1} y_i] + [y_{i+1} | y_i] + [z_i | x_{i+1}] + [y_{i+1} | x_{i+1} x_i] ∈ F²(A*)`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.Part3Rel2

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

private theorem add_self_zmod2_mod {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (z : M) :
    z + z = 0 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : ZMod 2) • z = 0 := by rw [h2z, zero_smul]
  rwa [two_smul] at h2

private noncomputable def bar1 (a : milnorAugIdeal) : CobarTerm 1 :=
  (1 : ZMod 2) ⊗ₜ[ZMod 2] a

private noncomputable def bar2 (a b : milnorAugIdeal) : CobarTerm 2 :=
  bar1 a ⊗ₜ[ZMod 2] b

private noncomputable def bar3 (a b c : milnorAugIdeal) : CobarTerm 3 :=
  bar2 a b ⊗ₜ[ZMod 2] c

private noncomputable def xiTwoPow (k : ℕ) : milnorAugIdeal :=
  ⟨xi 2 ^ (2 ^ k), by
    change milnorCounit (xi 2 ^ (2 ^ k)) = 0
    rw [map_pow, xi_pos (by omega), milnorCounit_xi_pos]
    exact zero_pow (pow_ne_zero k (by decide))⟩

private noncomputable def xiThreePow (k : ℕ) : milnorAugIdeal :=
  ⟨xi 3 ^ (2 ^ k), by
    change milnorCounit (xi 3 ^ (2 ^ k)) = 0
    rw [map_pow, xi_pos (by omega), milnorCounit_xi_pos]
    exact zero_pow (pow_ne_zero k (by decide))⟩

private noncomputable def augMul (a b : milnorAugIdeal) : milnorAugIdeal :=
  ⟨a.1 * b.1, by
    change milnorCounit (a.1 * b.1) = 0
    have ha : milnorCounit a.1 = 0 := a.2
    rw [map_mul, ha, zero_mul]⟩

private theorem xiOnePowTwo_mul_self (k : ℕ) :
    (xiOnePowTwo k).1 * (xiOnePowTwo k).1 = (xiOnePowTwo (k + 1)).1 := by
  change xi 1 ^ (2 ^ k) * xi 1 ^ (2 ^ k) = xi 1 ^ (2 ^ (k + 1))
  rw [← pow_add, pow_succ, mul_two]

private theorem milnorComul_xiOnePowTwo (k : ℕ) :
    milnorComul (xiOnePowTwo k).1 =
      (xiOnePowTwo k).1 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xiOnePowTwo k).1 := by
  change milnorComul (xi 1 ^ (2 ^ k)) =
    (xi 1 ^ (2 ^ k)) ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xi 1 ^ (2 ^ k))
  rw [map_pow, milnorComul_xi_one, add_pow_two_pow_zmod2,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]

private theorem milnorComul_xiTwoPow (k : ℕ) :
    milnorComul (xiTwoPow k).1 =
      (xiTwoPow k).1 ⊗ₜ[ZMod 2] 1 +
      (xiOnePowTwo (k + 1)).1 ⊗ₜ[ZMod 2] (xiOnePowTwo k).1 +
      1 ⊗ₜ[ZMod 2] (xiTwoPow k).1 := by
  change milnorComul (xi 2 ^ (2 ^ k)) =
    (xi 2 ^ (2 ^ k)) ⊗ₜ[ZMod 2] 1 +
    (xi 1 ^ (2 ^ (k + 1))) ⊗ₜ[ZMod 2] (xi 1 ^ (2 ^ k)) +
    1 ⊗ₜ[ZMod 2] (xi 2 ^ (2 ^ k))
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
  have hexp : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
  rw [hexp]

private theorem milnorBarComul_xiTwoPow (k : ℕ) :
    milnorBarComul (xiTwoPow k) =
      xiOnePowTwo (k + 1) ⊗ₜ[ZMod 2] xiOnePowTwo k := by
  simp only [milnorBarComul, LinearMap.comp_apply, Submodule.coe_subtype,
    AlgHom.toLinearMap_apply]
  rw [milnorComul_xiTwoPow]
  simp only [map_add, TensorProduct.map_tmul, augProj_one, augProj_subtype,
    TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add, add_zero]

private theorem milnorBarComul_xiThreePow (k : ℕ) :
    milnorBarComul (xiThreePow k) =
      xiTwoPow (k + 1) ⊗ₜ[ZMod 2] xiOnePowTwo k +
      xiOnePowTwo (k + 2) ⊗ₜ[ZMod 2] xiTwoPow k := by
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
  have hexp1 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
  have hexp2 : 4 * 2 ^ k = 2 ^ (k + 2) := by
    rw [pow_succ, pow_succ]
    ring
  rw [hexp1, hexp2, map_add, map_add, map_add,
    TensorProduct.map_tmul, TensorProduct.map_tmul,
    TensorProduct.map_tmul, TensorProduct.map_tmul, augProj_one]
  simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add, add_zero]
  congr 1
  · congr 1
    · exact augProj_subtype (xiTwoPow (k + 1))
    · exact augProj_subtype (xiOnePowTwo k)
  · congr 1
    · exact augProj_subtype (xiOnePowTwo (k + 2))
    · exact augProj_subtype (xiTwoPow k)

private theorem milnorBarComul_x1_mul_x0 (i : ℕ) :
    milnorBarComul (augMul (xiOnePowTwo (i + 1)) (xiOnePowTwo i)) =
      xiOnePowTwo (i + 1) ⊗ₜ[ZMod 2] xiOnePowTwo i +
      xiOnePowTwo i ⊗ₜ[ZMod 2] xiOnePowTwo (i + 1) := by
  simp only [milnorBarComul, LinearMap.comp_apply, Submodule.coe_subtype,
    AlgHom.toLinearMap_apply, augMul]
  rw [map_mul, milnorComul_xiOnePowTwo (i + 1), milnorComul_xiOnePowTwo i,
    mul_add, add_mul, add_mul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  simp only [mul_one, one_mul, map_add, TensorProduct.map_tmul,
    augProj_one, augProj_subtype, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
    zero_add, add_zero]
  rw [add_comm]

private theorem milnorBarComul_x1_mul_y0 (i : ℕ) :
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

private theorem cobarDiff_one_bar1 (a : milnorAugIdeal) :
    cobarDiff 1 (bar1 a) =
      (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul a) := by
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] a : CobarTerm 2) +
    ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm 2) = _
  rw [TensorProduct.zero_tmul, zero_add]

private theorem cobarDiff_two_bar2 (a b : milnorAugIdeal) :
    cobarDiff 2 (bar2 a b) =
      ((cobarDiff 1 (bar1 a)) ⊗ₜ[ZMod 2] b : CobarTerm 3) +
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (bar1 a ⊗ₜ[ZMod 2] milnorBarComul b) : CobarTerm 3) :=
  rfl

/-- Adams (1960), Theorem 2.5.1(3), p. 45: `h_{i+2}^2 h_i = 0` in `H^3(A)` for all `i : ℕ`. -/
theorem theorem_rel2 :
    ∀ i : ℕ,
      cobarCup 1 2 (hClass (i + 2)) (cobarCup 1 1 (hClass (i + 2)) (hClass i)) = 0 := by
  intro i
  change Submodule.Quotient.mk _ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  let x0 := xiOnePowTwo i
  let x1 := xiOnePowTwo (i + 1)
  let x2 := xiOnePowTwo (i + 2)
  let y0 := xiTwoPow i
  let y1 := xiTwoPow (i + 1)
  let z0 := xiThreePow i
  let x1x0 := augMul x1 x0
  let x1y0 := augMul x1 y0
  let b : CobarTerm 2 :=
    bar2 x2 x1y0 + bar2 y1 y0 + bar2 z0 x1 + bar2 y1 x1x0
  refine ⟨b, Subtype.ext ?_⟩
  change cobarDiff 2 b = bar3 x2 x2 x0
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
    rw [milnorBarComul_xiTwoPow (i + 1), milnorBarComul_x1_mul_x0 i]
    simp only [TensorProduct.tmul_add, LinearEquiv.map_add, TensorProduct.assoc_symm_tmul]
    change bar3 x2 x1 x1x0 + (bar3 y1 x1 x0 + bar3 y1 x0 x1) = _
    abel
  simp only [b, LinearMap.map_add, hd1, hd2, hd3, hd4]
  have hrearr :
      bar3 x2 x2 x0 + bar3 x2 x1 y0 + bar3 x2 y0 x1 + bar3 x2 x1 x1x0 +
      (bar3 x2 x1 y0 + bar3 y1 x1 x0) +
      (bar3 y1 x0 x1 + bar3 x2 y0 x1) +
      (bar3 x2 x1 x1x0 + bar3 y1 x1 x0 + bar3 y1 x0 x1) =
      bar3 x2 x2 x0 +
      (bar3 x2 x1 y0 + bar3 x2 x1 y0) +
      (bar3 x2 y0 x1 + bar3 x2 y0 x1) +
      (bar3 x2 x1 x1x0 + bar3 x2 x1 x1x0) +
      (bar3 y1 x1 x0 + bar3 y1 x1 x0) +
      (bar3 y1 x0 x1 + bar3 y1 x0 x1) := by
    abel
  rw [hrearr]
  simp only [add_self_zmod2_mod, add_zero]

end HopfInvariantOne.Impl.ExtCobar.Part3Rel2
