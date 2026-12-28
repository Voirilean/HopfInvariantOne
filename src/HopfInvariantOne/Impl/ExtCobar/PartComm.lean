import HopfInvariantOne.Specs.CobarComplex
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Proof of Adams (1960), §2.2 & Theorem 2.5.1(2): `h_j h_i = h_i h_j`

Proves commutativity of the cup product on `H¹(A)` generators `h_i = {[ξ₁^{2^i}]}`:
for any `i, j : ℕ`, `cobarCup 1 1 (hClass j) (hClass i) = cobarCup 1 1 (hClass i) (hClass j)`.

The coboundary witness is `[ξ₁^{2^j} · ξ₁^{2^i}] ∈ F¹(A*)`, whose reduced coproduct is
`ξ₁^{2^j} ⊗ ξ₁^{2^i} + ξ₁^{2^i} ⊗ ξ₁^{2^j}`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.PartComm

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

private theorem sub_eq_add_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have hy : y + y = 0 := by
    have h2 : (2 : ZMod 2) • y = 0 := by rw [h2z, zero_smul]
    rwa [two_smul] at h2
  have hneg : -y = y := (eq_neg_of_add_eq_zero_left hy).symm
  rw [sub_eq_add_neg, hneg]

private theorem milnorComul_xiOnePowTwo (k : ℕ) :
    milnorComul (xiOnePowTwo k).1 =
      (xiOnePowTwo k).1 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xiOnePowTwo k).1 := by
  change milnorComul (xi 1 ^ (2 ^ k)) =
    (xi 1 ^ (2 ^ k)) ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xi 1 ^ (2 ^ k))
  rw [map_pow, milnorComul_xi_one, add_pow_two_pow_zmod2,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]

/-- Adams (1960), §2.2 & Theorem 2.5.1(2): `h_j h_i = h_i h_j` in `H²(A)`. -/
theorem cobarCup_h_comm (i j : ℕ) :
    cobarCup 1 1 (hClass j) (hClass i) = cobarCup 1 1 (hClass i) (hClass j) := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  let prod : milnorAugIdeal := ⟨(xiOnePowTwo j).1 * (xiOnePowTwo i).1, by
    change milnorCounit ((xiOnePowTwo j).1 * (xiOnePowTwo i).1) = 0
    have hj : milnorCounit (xiOnePowTwo j).1 = 0 := (xiOnePowTwo j).2
    rw [map_mul, hj, zero_mul]⟩
  refine ⟨((1 : ZMod 2) ⊗ₜ[ZMod 2] prod : CobarTerm 1), Subtype.ext ?_⟩
  have hbar : milnorBarComul prod =
      xiOnePowTwo j ⊗ₜ[ZMod 2] xiOnePowTwo i + xiOnePowTwo i ⊗ₜ[ZMod 2] xiOnePowTwo j := by
    simp only [milnorBarComul, LinearMap.comp_apply, Submodule.coe_subtype,
      AlgHom.toLinearMap_apply, prod]
    rw [map_mul, milnorComul_xiOnePowTwo j, milnorComul_xiOnePowTwo i,
      mul_add, add_mul, add_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    simp only [mul_one, one_mul, map_add, TensorProduct.map_tmul,
      augProj_one, augProj_subtype, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
      zero_add, add_zero]
    rw [add_comm]
  change cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] prod : CobarTerm 1) =
    (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo j) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2) -
    (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i) ⊗ₜ[ZMod 2] xiOnePowTwo j : CobarTerm 2)
  rw [sub_eq_add_zmod2]
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] prod : CobarTerm 2) +
    ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul prod) : CobarTerm 2) = _
  rw [TensorProduct.zero_tmul, zero_add, hbar, TensorProduct.tmul_add,
    LinearEquiv.map_add, TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul]

end HopfInvariantOne.Impl.ExtCobar.PartComm
