import HopfInvariantOne.Specs.SubCobarStepQn

/-!
# Adams (1960), Lemma 2.5.4: Relations in `H²(Q_n)` and `H³(Q₂)`

Proves `AdamsQnRelations`:
1. For `n ≥ 2`, `h_{i+1} h_i = [ξ₁^{2^{i+1}} | ξ₁^{2^i}]` is the coboundary of `[ξ₂^{2^i}] ∈ F¹(A_n*)`.
2. In `F³(A₂*)`, `g_{2,i} h_{i+1} + h_{i+2}² h_i` is the coboundary of the explicit 2-cochain
   `u = [ξ₁^{2^{i+2}} | ξ₂^{2^i} ξ₁^{2^{i+1}}] + [ξ₂^{2^{i+1}} | ξ₁^{2^i} ξ₁^{2^{i+1}}] + [ξ₂^{2^{i+1}} | ξ₂^{2^i}] ∈ F²(A₂*)`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.SubCobarStep.Relations

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams
open HopfInvariantOne.Specs.SubCobarStepQn

private lemma add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h : x + x = ((2 : ZMod 2)) • x := by
    rw [show (2 : ZMod 2) = 1 + 1 by rfl, add_smul, one_smul]
  rw [h, show (2 : ZMod 2) = 0 by decide, zero_smul]

private lemma add_pow_two_pow_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (a b : R) : ∀ k : ℕ, (a + b) ^ (2 ^ k) = a ^ (2 ^ k) + b ^ (2 ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_mul, add_pow_two_pow_zmod2 a b k, pow_mul, pow_mul]
    have h2 : (2 : R) = 0 := by
      have : (2 : R) = algebraMap (ZMod 2) R 2 := by rw [map_ofNat]
      rw [this, show (2 : ZMod 2) = 0 by decide, map_zero]
    have hsq : ∀ x y : R, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
      have : (x + y) ^ 2 = x ^ 2 + y ^ 2 + (2 : R) * (x * y) := by ring
      rw [this, h2, zero_mul, add_zero]
    exact hsq _ _

private lemma augProj_one : augProj (1 : MilnorDual) = 0 := by
  apply Subtype.ext
  change (1 : MilnorDual) - algebraMap (ZMod 2) MilnorDual (milnorCounit 1) = 0
  rw [map_one, map_one, sub_self]

private lemma augProj_subtype (a : milnorAugIdeal) : augProj a.1 = a := by
  apply Subtype.ext
  change a.1 - algebraMap (ZMod 2) MilnorDual (milnorCounit a.1) = a.1
  have h : milnorCounit a.1 = 0 := a.2
  rw [h, map_zero, sub_zero]

private lemma xi_mem_milnorSubalg {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    xi k ∈ milnorSubalg n :=
  Algebra.subset_adjoin ⟨k, hk, hkn, rfl⟩

private lemma xiOnePowTwo_mem_milnorSubalg {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    (xiOnePowTwo i).1 ∈ milnorSubalg n :=
  Subalgebra.pow_mem _ (xi_mem_milnorSubalg (le_refl 1) hn) _

private lemma xiTwoPowTwo_mem_milnorSubalg {n : ℕ} (hn : 2 ≤ n) (i : ℕ) :
    (xiSuccPowTwo 1 i).1 ∈ milnorSubalg n :=
  Subalgebra.pow_mem _ (xi_mem_milnorSubalg (by omega) hn) _

private lemma milnorComul_xi1PowTwo (k : ℕ) :
    milnorComul (xiOnePowTwo k).1 =
      (xiOnePowTwo k).1 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xiOnePowTwo k).1 := by
  change milnorComul (xi 1 ^ (2 ^ k)) = _
  rw [map_pow, milnorComul_xi_one, add_pow_two_pow_zmod2,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]
  rfl

private lemma milnorComul_xi2PowTwo (i : ℕ) :
    milnorComul (xiSuccPowTwo 1 i).1 =
      (xiSuccPowTwo 1 i).1 ⊗ₜ[ZMod 2] 1 +
      (xiOnePowTwo (i + 1)).1 ⊗ₜ[ZMod 2] (xiOnePowTwo i).1 +
      1 ⊗ₜ[ZMod 2] (xiSuccPowTwo 1 i).1 := by
  change milnorComul (xi 2 ^ (2 ^ i)) = _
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
  rw [hexp]; rfl

private lemma milnorBarComul_xi2PowTwo (i : ℕ) :
    milnorBarComul (xiSuccPowTwo 1 i) = xiOnePowTwo (i + 1) ⊗ₜ[ZMod 2] xiOnePowTwo i := by
  change (TensorProduct.map augProj augProj) (milnorComul (xiSuccPowTwo 1 i).1) = _
  rw [milnorComul_xi2PowTwo, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
    TensorProduct.map_tmul, augProj_one]
  simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add, add_zero]
  congr 1
  · exact augProj_subtype (xiOnePowTwo (i + 1))
  · exact augProj_subtype (xiOnePowTwo i)

private lemma milnorComul_xi3PowTwo (i : ℕ) :
    milnorComul (xiSuccPowTwo 2 i).1 =
      (xiSuccPowTwo 2 i).1 ⊗ₜ[ZMod 2] 1 +
      (xiSuccPowTwo 1 (i + 1)).1 ⊗ₜ[ZMod 2] (xiOnePowTwo i).1 +
      (xiOnePowTwo (i + 2)).1 ⊗ₜ[ZMod 2] (xiSuccPowTwo 1 i).1 +
      1 ⊗ₜ[ZMod 2] (xiSuccPowTwo 2 i).1 := by
  change milnorComul (xi 3 ^ (2 ^ i)) = _
  rw [map_pow]
  have hxi3_eq : xi 3 = MvPolynomial.X (⟨3, by omega⟩ : ℕ+) := xi_pos (by omega)
  have hxi3 : milnorComul (xi 3) =
      xi 3 ⊗ₜ[ZMod 2] 1 + (xi 2 ^ 2) ⊗ₜ[ZMod 2] xi 1 +
      (xi 1 ^ 4) ⊗ₜ[ZMod 2] xi 2 + 1 ⊗ₜ[ZMod 2] xi 3 := by
    rw [hxi3_eq]
    simp only [milnorComul, MvPolynomial.aeval_X, PNat.mk_coe, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    simp [xi_zero, hxi3_eq]
  rw [hxi3, add_pow_two_pow_zmod2, add_pow_two_pow_zmod2, add_pow_two_pow_zmod2,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    one_pow, ← pow_mul, ← pow_mul]
  have hexp1 : 2 * 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ, mul_comm]
  have hexp2 : 4 * 2 ^ i = 2 ^ (i + 2) := by rw [pow_succ, pow_succ]; ring
  rw [hexp1, hexp2]; rfl

private lemma milnorBarComul_xi3PowTwo (i : ℕ) :
    milnorBarComul (xiSuccPowTwo 2 i) =
      xiSuccPowTwo 1 (i + 1) ⊗ₜ[ZMod 2] xiOnePowTwo i +
      xiOnePowTwo (i + 2) ⊗ₜ[ZMod 2] xiSuccPowTwo 1 i := by
  change (TensorProduct.map augProj augProj) (milnorComul (xiSuccPowTwo 2 i).1) = _
  rw [milnorComul_xi3PowTwo, map_add, map_add, map_add,
    TensorProduct.map_tmul, TensorProduct.map_tmul,
    TensorProduct.map_tmul, TensorProduct.map_tmul, augProj_one]
  simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add, add_zero]
  rw [augProj_subtype, augProj_subtype, augProj_subtype, augProj_subtype]

private lemma milnorBarComul_augMul_x2_y1 (i : ℕ) :
    milnorBarComul (augMul (xiSuccPowTwo 1 i) (xiOnePowTwo (i + 1))) =
      xiSuccPowTwo 1 i ⊗ₜ[ZMod 2] xiOnePowTwo (i + 1) +
      xiOnePowTwo (i + 1) ⊗ₜ[ZMod 2] xiSuccPowTwo 1 i +
      xiOnePowTwo (i + 2) ⊗ₜ[ZMod 2] xiOnePowTwo i +
      xiOnePowTwo (i + 1) ⊗ₜ[ZMod 2] augMul (xiOnePowTwo i) (xiOnePowTwo (i + 1)) := by
  change (TensorProduct.map augProj augProj)
    (milnorComul ((xiSuccPowTwo 1 i).1 * (xiOnePowTwo (i + 1)).1)) = _
  rw [map_mul, milnorComul_xi2PowTwo i, milnorComul_xi1PowTwo (i + 1)]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    map_add, TensorProduct.map_tmul, augProj_one, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, zero_add, add_zero]
  have hy1sq : (xiOnePowTwo (i + 1)).1 * (xiOnePowTwo (i + 1)).1 = (xiOnePowTwo (i + 2)).1 := by
    change xi 1 ^ (2 ^ (i + 1)) * xi 1 ^ (2 ^ (i + 1)) = xi 1 ^ (2 ^ (i + 2))
    rw [← pow_add, show 2 ^ (i + 1) + 2 ^ (i + 1) = 2 ^ (i + 2) by rw [pow_succ]; ring]
  have hy01 : augProj ((xiOnePowTwo i).1 * (xiOnePowTwo (i + 1)).1) =
      augMul (xiOnePowTwo i) (xiOnePowTwo (i + 1)) :=
    augProj_subtype (augMul (xiOnePowTwo i) (xiOnePowTwo (i + 1)))
  rw [hy1sq, augProj_subtype, augProj_subtype, augProj_subtype, augProj_subtype, hy01]
  abel

private lemma milnorBarComul_augMul_y0_y1 (i : ℕ) :
    milnorBarComul (augMul (xiOnePowTwo i) (xiOnePowTwo (i + 1))) =
      xiOnePowTwo i ⊗ₜ[ZMod 2] xiOnePowTwo (i + 1) +
      xiOnePowTwo (i + 1) ⊗ₜ[ZMod 2] xiOnePowTwo i := by
  change (TensorProduct.map augProj augProj)
    (milnorComul ((xiOnePowTwo i).1 * (xiOnePowTwo (i + 1)).1)) = _
  rw [map_mul, milnorComul_xi1PowTwo i, milnorComul_xi1PowTwo (i + 1)]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    map_add, TensorProduct.map_tmul, augProj_one, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, zero_add, add_zero]
  rw [augProj_subtype, augProj_subtype]
  abel

private lemma cobarDiff1_xi1 (k : ℕ) :
    cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo k : CobarTerm 1) = 0 := by
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiOnePowTwo k : CobarTerm 2) +
    ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo k)) : CobarTerm 2) = 0
  rw [milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero,
    TensorProduct.zero_tmul, add_zero]

private lemma cobarDiff1_xi2 (i : ℕ) :
    cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo 1 i : CobarTerm 1) =
      hPairCocycle i (i + 1) := by
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiSuccPowTwo 1 i : CobarTerm 2) +
    ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiSuccPowTwo 1 i)) : CobarTerm 2) = _
  rw [TensorProduct.zero_tmul, zero_add, milnorBarComul_xi2PowTwo,
    TensorProduct.assoc_symm_tmul]
  rfl

private lemma gCocycle_two (i : ℕ) :
    gCocycle 2 i =
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo 1 (i + 1)) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2) +
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo (i + 2)) ⊗ₜ[ZMod 2] xiSuccPowTwo 1 i : CobarTerm 2) := by
  let f := (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiSuccPowTwo 2 i : CobarTerm 2) +
    (f ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiSuccPowTwo 2 i)) : CobarTerm 2) = _
  rw [TensorProduct.zero_tmul, zero_add, milnorBarComul_xi3PowTwo,
    TensorProduct.tmul_add, LinearMap.map_add]
  dsimp only [f, LinearEquiv.coe_toLinearMap]
  rw [TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul]

private lemma cobarMul_two_one_apply (x : CobarTerm 2) (a : milnorAugIdeal) :
    cobarMul 2 1 x ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) =
      (x ⊗ₜ[ZMod 2] a : CobarTerm 3) := by
  change ((1 : ZMod 2) • x) ⊗ₜ[ZMod 2] a = x ⊗ₜ[ZMod 2] a
  rw [one_smul]

private lemma assocSymm_tmul_add2 (u : CobarTerm 1) (a₁ b₁ a₂ b₂ : milnorAugIdeal) :
    (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
      (u ⊗ₜ[ZMod 2] (a₁ ⊗ₜ[ZMod 2] b₁ + a₂ ⊗ₜ[ZMod 2] b₂)) =
    ((u ⊗ₜ[ZMod 2] a₁) ⊗ₜ[ZMod 2] b₁) + ((u ⊗ₜ[ZMod 2] a₂) ⊗ₜ[ZMod 2] b₂) := by
  let f := (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
  change f _ = _
  rw [TensorProduct.tmul_add, LinearMap.map_add]
  dsimp only [f, LinearEquiv.coe_toLinearMap]
  rw [TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul]

private lemma assocSymm_tmul_add4 (u : CobarTerm 1) (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : milnorAugIdeal) :
    (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
      (u ⊗ₜ[ZMod 2] (a₁ ⊗ₜ[ZMod 2] b₁ + a₂ ⊗ₜ[ZMod 2] b₂ + a₃ ⊗ₜ[ZMod 2] b₃ + a₄ ⊗ₜ[ZMod 2] b₄)) =
    ((u ⊗ₜ[ZMod 2] a₁) ⊗ₜ[ZMod 2] b₁) + ((u ⊗ₜ[ZMod 2] a₂) ⊗ₜ[ZMod 2] b₂) +
    ((u ⊗ₜ[ZMod 2] a₃) ⊗ₜ[ZMod 2] b₃) + ((u ⊗ₜ[ZMod 2] a₄) ⊗ₜ[ZMod 2] b₄) := by
  let f := (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
  have hadd : ∀ x y : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal,
      f (u ⊗ₜ[ZMod 2] (x + y)) = f (u ⊗ₜ[ZMod 2] x) + f (u ⊗ₜ[ZMod 2] y) := by
    intro x y
    rw [TensorProduct.tmul_add, LinearMap.map_add]
  change f _ = _
  rw [hadd, hadd, hadd]
  dsimp only [f, LinearEquiv.coe_toLinearMap]
  rw [TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul,
    TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul]

private lemma zmod2_cancel_rel {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (a b c p q r : M) :
    (a + b) + c = (b + p + c + q) + (q + (a + r)) + (p + r) := by
  have hp := add_self_zmod2 p
  have hq := add_self_zmod2 q
  have hr := add_self_zmod2 r
  calc (a + b) + c
      = (a + b + c) + (p + p) + (q + q) + (r + r) := by rw [hp, hq, hr]; simp
    _ = (b + p + c + q) + (q + (a + r)) + (p + r) := by abel

private lemma hSucc_h_coboundary_proof :
    ∀ n i : ℕ, 2 ≤ n →
      ∃ u ∈ subCobar1 n, hPairCocycle i (i + 1) = cobarDiff 1 u := by
  intro n i hn
  refine ⟨((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo 1 i : CobarTerm 1), ?_, (cobarDiff1_xi2 i).symm⟩
  exact Submodule.subset_span ⟨xiSuccPowTwo 1 i, xiTwoPowTwo_mem_milnorSubalg hn i, rfl⟩

private lemma g2_h_eq_triple_proof :
    ∀ i : ℕ,
      ∃ u ∈ subCobar2 2,
        gHCocycle 2 i (i + 1) + hTripleCocycle i (i + 2) (i + 2) =
          cobarDiff 2 u := by
  intro i
  let y0 : milnorAugIdeal := xiOnePowTwo i
  let y1 : milnorAugIdeal := xiOnePowTwo (i + 1)
  let y2 : milnorAugIdeal := xiOnePowTwo (i + 2)
  let x2 : milnorAugIdeal := xiSuccPowTwo 1 i
  let z2 : milnorAugIdeal := xiSuccPowTwo 1 (i + 1)
  let u1 : CobarTerm 2 := (((1 : ZMod 2) ⊗ₜ[ZMod 2] y2) ⊗ₜ[ZMod 2] augMul x2 y1 : CobarTerm 2)
  let u2 : CobarTerm 2 := (((1 : ZMod 2) ⊗ₜ[ZMod 2] z2) ⊗ₜ[ZMod 2] augMul y0 y1 : CobarTerm 2)
  let u3 : CobarTerm 2 := (((1 : ZMod 2) ⊗ₜ[ZMod 2] z2) ⊗ₜ[ZMod 2] x2 : CobarTerm 2)
  refine ⟨u1 + u2 + u3, ?_, ?_⟩
  · have hy0 : y0.1 ∈ milnorSubalg 2 := xiOnePowTwo_mem_milnorSubalg (by omega) i
    have hy1 : y1.1 ∈ milnorSubalg 2 := xiOnePowTwo_mem_milnorSubalg (by omega) (i + 1)
    have hy2 : y2.1 ∈ milnorSubalg 2 := xiOnePowTwo_mem_milnorSubalg (by omega) (i + 2)
    have hx2 : x2.1 ∈ milnorSubalg 2 := xiTwoPowTwo_mem_milnorSubalg (le_refl 2) i
    have hz2 : z2.1 ∈ milnorSubalg 2 := xiTwoPowTwo_mem_milnorSubalg (le_refl 2) (i + 1)
    have hu1 : u1 ∈ subCobar2 2 :=
      Submodule.subset_span ⟨y2, augMul x2 y1, hy2, Subalgebra.mul_mem _ hx2 hy1, rfl⟩
    have hu2 : u2 ∈ subCobar2 2 :=
      Submodule.subset_span ⟨z2, augMul y0 y1, hz2, Subalgebra.mul_mem _ hy0 hy1, rfl⟩
    have hu3 : u3 ∈ subCobar2 2 :=
      Submodule.subset_span ⟨z2, x2, hz2, hx2, rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ hu1 hu2) hu3
  · let T : milnorAugIdeal → milnorAugIdeal → milnorAugIdeal → CobarTerm 3 :=
      fun a b c => ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c : CobarTerm 3)
    have hlhs : gHCocycle 2 i (i + 1) = T z2 y0 y1 + T y2 x2 y1 := by
      rw [gHCocycle, cobarMul_two_one_apply, gCocycle_two, TensorProduct.add_tmul]
    have hdu1 : cobarDiff 2 u1 =
        T y2 x2 y1 + T y2 y1 x2 + T y2 y2 y0 + T y2 y1 (augMul y0 y1) := by
      let v : CobarTerm 1 := (1 : ZMod 2) ⊗ₜ[ZMod 2] y2
      change ((cobarDiff 1 v) ⊗ₜ[ZMod 2] augMul x2 y1 : CobarTerm 3) +
        ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
          (v ⊗ₜ[ZMod 2] milnorBarComul (augMul x2 y1)) : CobarTerm 3) = _
      rw [cobarDiff1_xi1 (i + 2), TensorProduct.zero_tmul, zero_add,
        milnorBarComul_augMul_x2_y1 i]
      exact assocSymm_tmul_add4 v _ _ _ _ _ _ _ _
    have hdu2 : cobarDiff 2 u2 =
        T y2 y1 (augMul y0 y1) + (T z2 y0 y1 + T z2 y1 y0) := by
      let v : CobarTerm 1 := (1 : ZMod 2) ⊗ₜ[ZMod 2] z2
      change ((cobarDiff 1 v) ⊗ₜ[ZMod 2] augMul y0 y1 : CobarTerm 3) +
        ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
          (v ⊗ₜ[ZMod 2] milnorBarComul (augMul y0 y1)) : CobarTerm 3) = _
      rw [cobarDiff1_xi2 (i + 1), milnorBarComul_augMul_y0_y1 i, assocSymm_tmul_add2 v]
      rfl
    have hdu3 : cobarDiff 2 u3 = T y2 y1 x2 + T z2 y1 y0 := by
      let v : CobarTerm 1 := (1 : ZMod 2) ⊗ₜ[ZMod 2] z2
      change ((cobarDiff 1 v) ⊗ₜ[ZMod 2] x2 : CobarTerm 3) +
        ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
          (v ⊗ₜ[ZMod 2] milnorBarComul x2) : CobarTerm 3) = _
      rw [cobarDiff1_xi2 (i + 1), milnorBarComul_xi2PowTwo i, TensorProduct.assoc_symm_tmul]
      rfl
    rw [map_add, map_add, hlhs, hdu1, hdu2, hdu3]
    exact zmod2_cancel_rel (T z2 y0 y1) (T y2 x2 y1) (T y2 y2 y0)
      (T y2 y1 x2) (T y2 y1 (augMul y0 y1)) (T z2 y1 y0)

/-- Adams (1960), Lemma 2.5.4 (pp. 47–48). -/
theorem adams_qn_relations : AdamsQnRelations where
  hSucc_h_coboundary := hSucc_h_coboundary_proof
  g2_h_eq_triple := g2_h_eq_triple_proof

end HopfInvariantOne.Impl.ExtCobar.SubCobarStep.Relations
