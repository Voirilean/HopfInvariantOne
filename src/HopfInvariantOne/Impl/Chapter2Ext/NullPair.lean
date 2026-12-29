import HopfInvariantOne.Specs.Chapter2ExtBundles
import HopfInvariantOne.Specs.SubCobarAdams

/-!
# Primitive of the cobar coboundary `h_{k-1} h_k = 0` in `H²(A)` (Adams 1960, Theorem 2.5.1(2))

Constructs `NullPairData k` for all `k ≥ 2`: the homogeneous `1`-cochain
`wPair = [ξ₁^{2^{k-1}} · ξ₁^{2^k} + ξ₂^{2^{k-1}}] ∈ F¹(A*)` of internal degree
`2^{k-1} + 2^k` satisfies `δ wPair = [ξ₁^{2^{k-1}} | ξ₁^{2^k}] = hPairCocycle (k - 1) k`.
-/

namespace HopfInvariantOne.Impl.Chapter2Ext.NullPair

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.Chapter2ExtBundles
open HopfInvariantOne.Specs.SubCobarAdams

private lemma add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h : x + x = ((2 : ZMod 2)) • x := by
    rw [show (2 : ZMod 2) = 1 + 1 by rfl, add_smul, one_smul]
  rw [h, show (2 : ZMod 2) = 0 by decide, zero_smul]

private lemma add_pow_two_pow_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (a b : R) : ∀ m : ℕ, (a + b) ^ (2 ^ m) = a ^ (2 ^ m) + b ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, pow_mul, add_pow_two_pow_zmod2 a b m, pow_mul, pow_mul]
    have h2 : (2 : R) = 0 := by
      have : (2 : R) = algebraMap (ZMod 2) R 2 := by rw [map_ofNat]
      rw [this, show (2 : ZMod 2) = 0 by decide, map_zero]
    have hsq : ∀ x y : R, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
      have : (x + y) ^ 2 = x ^ 2 + y ^ 2 + (2 : R) * (x * y) := by ring
      rw [this, h2, zero_mul, add_zero]
    exact hsq _ _

private lemma milnorComul_xi1PowTwo (i : ℕ) :
    milnorComul (xiOnePowTwo i).1 =
      (xiOnePowTwo i).1 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xiOnePowTwo i).1 := by
  change milnorComul (xi 1 ^ (2 ^ i)) = _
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
  simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add, add_zero, augProj_subtype]

private lemma milnorBarComul_augMul_xi1 (i j : ℕ) :
    milnorBarComul (augMul (xiOnePowTwo i) (xiOnePowTwo j)) =
      xiOnePowTwo i ⊗ₜ[ZMod 2] xiOnePowTwo j +
      xiOnePowTwo j ⊗ₜ[ZMod 2] xiOnePowTwo i := by
  change (TensorProduct.map augProj augProj)
    (milnorComul ((xiOnePowTwo i).1 * (xiOnePowTwo j).1)) = _
  rw [map_mul, milnorComul_xi1PowTwo i, milnorComul_xi1PowTwo j]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    map_add, TensorProduct.map_tmul, augProj_one, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, zero_add, add_zero, augProj_subtype]
  abel

private lemma xi_weightedHomogeneous (n : ℕ) (hn : 0 < n) :
    MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi n) (2 ^ n - 1) := by
  have h := MvPolynomial.isWeightedHomogeneous_X (ZMod 2) milnorVarDeg (⟨n, hn⟩ : ℕ+)
  have hdeg : milnorVarDeg ⟨n, hn⟩ = 2 ^ n - 1 := rfl
  rw [hdeg] at h
  rwa [← xi_pos hn] at h

private lemma xiOnePowTwo_weightedHomogeneous (i : ℕ) :
    MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xiOnePowTwo i).1 (2 ^ i) := by
  have h1 : MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi 1) 1 := by
    simpa using xi_weightedHomogeneous 1 (by omega)
  simpa [xiOnePowTwo] using h1.pow (2 ^ i)

private lemma xiTwoPowTwo_weightedHomogeneous (i : ℕ) :
    MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xiSuccPowTwo 1 i).1 (2 ^ i + 2 ^ (i + 1)) := by
  have h2 : MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi 2) 3 := by
    simpa using xi_weightedHomogeneous 2 (by omega)
  have hpow := h2.pow (2 ^ i)
  have hdeg : 2 ^ i * 3 = 2 ^ i + 2 ^ (i + 1) := by rw [pow_succ]; ring
  simpa [xiSuccPowTwo, smul_eq_mul, hdeg] using hpow

/-- The explicit witness `a_k = ξ₁^{2^{k-1}} · ξ₁^{2^k} + ξ₂^{2^{k-1}} ∈ Ā*`. -/
noncomputable def witnessAug (k : ℕ) : milnorAugIdeal :=
  augMul (xiOnePowTwo (k - 1)) (xiOnePowTwo k) + xiSuccPowTwo 1 (k - 1)

private lemma witnessAug_mem_augDegreePiece (k : ℕ) (hk : 2 ≤ k) :
    witnessAug k ∈ augDegreePiece (2 ^ (k - 1) + 2 ^ k) := by
  have hk1 : (k - 1) + 1 = k := by omega
  have h1 : augMul (xiOnePowTwo (k - 1)) (xiOnePowTwo k) ∈
      augDegreePiece (2 ^ (k - 1) + 2 ^ k) := by
    show (xiOnePowTwo (k - 1)).1 * (xiOnePowTwo k).1 ∈ milnorDegreePiece (2 ^ (k - 1) + 2 ^ k)
    exact (xiOnePowTwo_weightedHomogeneous (k - 1)).mul (xiOnePowTwo_weightedHomogeneous k)
  have h2 : xiSuccPowTwo 1 (k - 1) ∈ augDegreePiece (2 ^ (k - 1) + 2 ^ k) := by
    show (xiSuccPowTwo 1 (k - 1)).1 ∈ milnorDegreePiece (2 ^ (k - 1) + 2 ^ k)
    simpa [hk1] using xiTwoPowTwo_weightedHomogeneous (k - 1)
  exact Submodule.add_mem _ h1 h2

private lemma milnorBarComul_witnessAug (k : ℕ) (hk : 2 ≤ k) :
    milnorBarComul (witnessAug k) = xiOnePowTwo (k - 1) ⊗ₜ[ZMod 2] xiOnePowTwo k := by
  have hk1 : (k - 1) + 1 = k := by omega
  unfold witnessAug
  rw [map_add, milnorBarComul_augMul_xi1, milnorBarComul_xi2PowTwo, hk1,
    add_assoc, add_self_zmod2, add_zero]

private lemma cobarMul_one_one_hCocycle (i j : ℕ) :
    HopfInvariantOne.Specs.Chapter2Ext.hPairCocycle i j =
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i) ⊗ₜ[ZMod 2] xiOnePowTwo j : CobarTerm 2) := by
  change ((1 : ZMod 2) • ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 1)) ⊗ₜ[ZMod 2]
      xiOnePowTwo j = _
  rw [one_smul]

/-- Explicit `NullPairData k` for all `k ≥ 2` (Adams 1960, Theorem 2.5.1(2)). -/
noncomputable def nullPairData (k : ℕ) (hk : 2 ≤ k) : NullPairData k where
  wPair := (1 : ZMod 2) ⊗ₜ[ZMod 2] witnessAug k
  wPair_diff := by
    rw [cobarMul_one_one_hCocycle]
    change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] witnessAug k : CobarTerm 2) +
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (witnessAug k)) : CobarTerm 2) = _
    rw [TensorProduct.zero_tmul, zero_add, milnorBarComul_witnessAug k hk,
      TensorProduct.assoc_symm_tmul]
  wPair_degree := by
    refine Submodule.subset_span
      ⟨0, 2 ^ (k - 1) + 2 ^ k, by omega, (1 : ZMod 2), ?_, witnessAug k,
        witnessAug_mem_augDegreePiece k hk, rfl⟩
    simp [cobarDegreePiece]

/-- Existence of a homogeneous primitive for `h_{k-1} h_k = 0` in `H²(A)` for all `k ≥ 2`. -/
theorem exists_pair (k : ℕ) (hk : 2 ≤ k) : Nonempty (NullPairData k) :=
  ⟨nullPairData k hk⟩

end HopfInvariantOne.Impl.Chapter2Ext.NullPair
