import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.M2D1Aux
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Nat.Choose.Sum

/-!
# Bilinear Pairing from a Good Weight Function (`M2D1C`, Adams 1960, Theorem 2.5.1(2))

Constructs `HasGoodB i j` from `HasGoodF i j` by pulling back a weighted coefficient
pairing on `ℤ₂[X] ⊗ ℤ₂[X]` along the projection `ρ : A* → ℤ₂[X]` sending `ξ₁ ↦ X`
and `ξ_k ↦ 0` for `k ≥ 2`, and evaluating `(ρ ⊗ ρ) ∘ φ*` on monomials of `A*`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.Part2NonvanishBilinear

open scoped TensorProduct BigOperators
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.M2D1Aux

/-- Projection `ρ : A* → ℤ₂[X]` sending `ξ₁ ↦ X` and `ξ_k ↦ 0` for `k ≥ 2`. -/
private noncomputable def rho : MilnorDual →ₐ[ZMod 2] Polynomial (ZMod 2) :=
  MvPolynomial.aeval (fun k : ℕ+ => if (k : ℕ) = 1 then Polynomial.X else 0)

private lemma rho_xi_zero : rho (xi 0) = 1 := by
  simp [xi_zero]

private lemma rho_xi_one : rho (xi 1) = Polynomial.X := by
  rw [xi_pos Nat.one_pos]
  simp [rho]

private lemma rho_xi_ge_two {k : ℕ} (hk : 2 ≤ k) : rho (xi k) = 0 := by
  rw [xi_pos (by omega)]
  have hne : k ≠ 1 := by omega
  simp only [rho, MvPolynomial.aeval_X, PNat.mk_coe, if_neg hne]

/-- The composite algebra map `Ψ = (ρ ⊗ ρ) ∘ φ* : A* → ℤ₂[X] ⊗ ℤ₂[X]`. -/
private noncomputable def psi :
    MilnorDual →ₐ[ZMod 2] TensorProduct (ZMod 2) (Polynomial (ZMod 2)) (Polynomial (ZMod 2)) :=
  (Algebra.TensorProduct.map rho rho).comp milnorComul

private lemma psi_X_one :
    psi (MvPolynomial.X (1 : ℕ+)) =
      (Polynomial.X : Polynomial (ZMod 2)) ⊗ₜ[ZMod 2] (1 : Polynomial (ZMod 2)) +
      (1 : Polynomial (ZMod 2)) ⊗ₜ[ZMod 2] (Polynomial.X : Polynomial (ZMod 2)) := by
  have hx : MvPolynomial.X (1 : ℕ+) = xi 1 := (xi_pos Nat.one_pos).symm
  rw [hx]
  simp only [psi, AlgHom.comp_apply, milnorComul_xi_one, map_add,
    Algebra.TensorProduct.map_tmul, rho_xi_one, map_one]

private lemma psi_X_two :
    psi (MvPolynomial.X (⟨2, by decide⟩ : ℕ+)) =
      ((Polynomial.X : Polynomial (ZMod 2)) ^ 2) ⊗ₜ[ZMod 2] (Polynomial.X : Polynomial (ZMod 2)) := by
  simp only [psi, AlgHom.comp_apply, milnorComul, MvPolynomial.aeval_X, PNat.mk_coe,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    map_add, Algebra.TensorProduct.map_tmul, map_pow]
  norm_num [rho_xi_zero, rho_xi_one, rho_xi_ge_two (k := 2) le_rfl]

private lemma psi_X_ge_three {k : ℕ+} (hk : 3 ≤ (k : ℕ)) :
    psi (MvPolynomial.X k) = 0 := by
  simp only [psi, AlgHom.comp_apply, milnorComul, MvPolynomial.aeval_X, map_sum,
    Algebra.TensorProduct.map_tmul, map_pow]
  apply Finset.sum_eq_zero
  intro r hr
  have hr' : r < (k : ℕ) + 1 := Finset.mem_range.mp hr
  by_cases h2 : 2 ≤ r
  · rw [rho_xi_ge_two h2, TensorProduct.tmul_zero]
  · have hge : 2 ≤ (k : ℕ) - r := by omega
    rw [rho_xi_ge_two hge, zero_pow (pow_ne_zero r (by decide)), TensorProduct.zero_tmul]

/-- Weighted bilinear pairing on `ℤ₂[X]`:
`Bpoly n f P Q = ∑ p ∈ range (n + 1), f p * P.coeff p * Q.coeff (n - p)`. -/
private noncomputable def Bpoly (n : ℕ) (f : ℕ → ZMod 2) :
    Polynomial (ZMod 2) →ₗ[ZMod 2] Polynomial (ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun P :=
    { toFun := fun Q => ∑ p ∈ Finset.range (n + 1), f p * P.coeff p * Q.coeff (n - p)
      map_add' := fun Q₁ Q₂ => by
        simp only [Polynomial.coeff_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r Q => by
        simp only [Polynomial.coeff_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring }
  map_add' P₁ P₂ := by
    apply LinearMap.ext; intro Q
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      Polynomial.coeff_add, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r P := by
    apply LinearMap.ext; intro Q
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, Polynomial.coeff_smul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring

private lemma Bpoly_C_left {n : ℕ} {f : ℕ → ZMod 2} (hf0 : f 0 = 0)
    (c : ZMod 2) (Q : Polynomial (ZMod 2)) :
    Bpoly n f (Polynomial.C c) Q = 0 := by
  change ∑ p ∈ Finset.range (n + 1), f p * (Polynomial.C c).coeff p * Q.coeff (n - p) = 0
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : p = 0
  · subst hp; simp [hf0]
  · simp [Polynomial.coeff_C, hp]

private lemma Bpoly_C_right {n : ℕ} {f : ℕ → ZMod 2} (hfn : f n = 0)
    (P : Polynomial (ZMod 2)) (c : ZMod 2) :
    Bpoly n f P (Polynomial.C c) = 0 := by
  change ∑ p ∈ Finset.range (n + 1), f p * P.coeff p * (Polynomial.C c).coeff (n - p) = 0
  apply Finset.sum_eq_zero
  intro p hp
  have hple : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  by_cases hpn : p = n
  · subst hpn; simp [hfn]
  · have hne : n - p ≠ 0 := by omega
    simp [Polynomial.coeff_C, hne]

private lemma Bpoly_X_pow {n : ℕ} {f : ℕ → ZMod 2} (a b : ℕ) :
    Bpoly n f (Polynomial.X ^ a) (Polynomial.X ^ b) = if a + b = n then f a else 0 := by
  change ∑ p ∈ Finset.range (n + 1),
    f p * (Polynomial.X ^ a : Polynomial (ZMod 2)).coeff p *
      (Polynomial.X ^ b : Polynomial (ZMod 2)).coeff (n - p) = _
  by_cases hab : a + b = n
  · rw [if_pos hab]
    rw [Finset.sum_eq_single a]
    · have hsub : n - a = b := by omega
      simp [Polynomial.coeff_X_pow, hsub]
    · intro p _ hpa
      simp [Polynomial.coeff_X_pow, hpa]
    · intro hnot
      have ha : a ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      exact (hnot ha).elim
  · rw [if_neg hab]
    apply Finset.sum_eq_zero
    intro p hp
    have hple : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    by_cases hpa : p = a
    · subst hpa
      have hne : n - p ≠ b := by omega
      simp [Polynomial.coeff_X_pow, hne]
    · simp [Polynomial.coeff_X_pow, hpa]

/-- Construct a good bilinear pairing `HasGoodB i j` from a good weight function `HasGoodF i j`. -/
theorem goodB_of_goodF (i j : ℕ) (hF : HasGoodF i j) : HasGoodB i j := by
  classical
  rcases hF with ⟨f, hf0, hfn, hft, hcons⟩
  let n : ℕ := 2 ^ j + 2 ^ i
  let Bmap : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u =>
        (Bpoly n f (rho u.1)).comp (rho.toLinearMap.comp milnorAugIdeal.subtype)
      map_add' := fun u₁ u₂ => by
        apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Submodule.coe_subtype,
          LinearMap.add_apply, Submodule.coe_add, map_add]
      map_smul' := fun r u => by
        apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Submodule.coe_subtype,
          LinearMap.smul_apply, Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply] }
  -- Step 1: On any tensor `t : A* ⊗ A*`, projecting via `augProj ⊗ augProj` does not change the pairing.
  have hlift_eq : ∀ t : TensorProduct (ZMod 2) MilnorDual MilnorDual,
      TensorProduct.lift Bmap (TensorProduct.map augProj augProj t) =
        TensorProduct.lift (Bpoly n f) (Algebra.TensorProduct.map rho rho t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
        simp only [map_zero]
    | tmul u v =>
        simp only [TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
          TensorProduct.lift.tmul]
        change Bpoly n f (rho (augProj u).1) (rho (augProj v).1) = Bpoly n f (rho u) (rho v)
        have hru : rho (augProj u).1 = rho u - Polynomial.C (milnorCounit u) := by
          change rho (u - algebraMap (ZMod 2) MilnorDual (milnorCounit u)) = _
          rw [map_sub, AlgHom.commutes]
          rfl
        have hrv : rho (augProj v).1 = rho v - Polynomial.C (milnorCounit v) := by
          change rho (v - algebraMap (ZMod 2) MilnorDual (milnorCounit v)) = _
          rw [map_sub, AlgHom.commutes]
          rfl
        rw [hru, hrv, map_sub, Bpoly_C_right hfn, sub_zero, map_sub, LinearMap.sub_apply,
          Bpoly_C_left hf0, sub_zero]
    | add t₁ t₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂]
  -- Step 2: `TensorProduct.lift (Bpoly n f)` vanishes on `psi ((X 1)^a * (X 2)^b)`.
  have hmonom_12 : ∀ (a b : ℕ),
      TensorProduct.lift (Bpoly n f)
        (psi (MvPolynomial.X (1 : ℕ+) ^ a * MvPolynomial.X (⟨2, by decide⟩ : ℕ+) ^ b)) = 0 := by
    intro a b
    rw [map_mul, map_pow, map_pow, psi_X_one, psi_X_two]
    rw [add_pow]
    rw [Finset.sum_mul, map_sum]
    have hterm : ∀ r ∈ Finset.range (a + 1),
        TensorProduct.lift (Bpoly n f)
          (((Polynomial.X : Polynomial (ZMod 2)) ⊗ₜ[ZMod 2] (1 : Polynomial (ZMod 2))) ^ r *
            ((1 : Polynomial (ZMod 2)) ⊗ₜ[ZMod 2] (Polynomial.X : Polynomial (ZMod 2))) ^ (a - r) *
            (Nat.choose a r : TensorProduct (ZMod 2) (Polynomial (ZMod 2)) (Polynomial (ZMod 2))) *
            (((Polynomial.X : Polynomial (ZMod 2)) ^ 2) ⊗ₜ[ZMod 2]
              (Polynomial.X : Polynomial (ZMod 2))) ^ b) =
          if a + 3 * b = n then (Nat.choose a r : ZMod 2) * f (2 * b + r) else 0 := by
      intro r hr
      have hrle : r ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hcast :
          (Nat.choose a r : TensorProduct (ZMod 2) (Polynomial (ZMod 2)) (Polynomial (ZMod 2))) =
            (Nat.choose a r : ZMod 2) • (1 : TensorProduct (ZMod 2) (Polynomial (ZMod 2)) (Polynomial (ZMod 2))) := by
        rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
      rw [hcast, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
        Algebra.TensorProduct.tmul_pow, one_pow, one_pow, ← pow_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        mul_smul_comm, mul_one, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
        ← pow_add, ← pow_add, map_smul, TensorProduct.lift.tmul, Bpoly_X_pow]
      have hdeg : (r + 2 * b) + (a - r + b) = a + 3 * b := by omega
      have hcomm : r + 2 * b = 2 * b + r := Nat.add_comm r (2 * b)
      rw [hdeg, hcomm]
      by_cases hab : a + 3 * b = n
      · simp [hab, smul_eq_mul]
      · simp [hab]
    rw [Finset.sum_congr rfl hterm]
    by_cases hab : a + 3 * b = n
    · simp only [if_pos hab]
      exact hcons a b hab
    · simp [hab]
  -- Step 3: `TensorProduct.lift (Bpoly n f)` vanishes on `psi p` for every `p : MilnorDual`.
  have hpsi_zero : ∀ p : MilnorDual, TensorProduct.lift (Bpoly n f) (psi p) = 0 := by
    intro p
    rw [p.as_sum, map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro d _
    rw [MvPolynomial.monomial_eq, map_mul]
    have hC : psi (MvPolynomial.C (MvPolynomial.coeff d p)) =
        algebraMap (ZMod 2) _ (MvPolynomial.coeff d p) := by
      change psi (algebraMap (ZMod 2) MilnorDual (MvPolynomial.coeff d p)) = _
      exact AlgHom.commutes psi (MvPolynomial.coeff d p)
    rw [hC, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul]
    change (MvPolynomial.coeff d p) •
      TensorProduct.lift (Bpoly n f) (psi (∏ k ∈ d.support, MvPolynomial.X k ^ d k)) = 0
    suffices hprod : TensorProduct.lift (Bpoly n f)
        (psi (∏ k ∈ d.support, MvPolynomial.X k ^ d k)) = 0 by
      rw [hprod, smul_zero]
    by_cases hge3 : ∃ k ∈ d.support, 3 ≤ (k : ℕ)
    · rcases hge3 with ⟨k, hk, hk3⟩
      have hdk : d k ≠ 0 := Finsupp.mem_support_iff.mp hk
      have hzero : psi (∏ m ∈ d.support, MvPolynomial.X m ^ d m) = 0 := by
        rw [map_prod]
        apply Finset.prod_eq_zero hk
        rw [map_pow, psi_X_ge_three hk3, zero_pow hdk]
      rw [hzero, map_zero]
    · push_neg at hge3
      let k1 : ℕ+ := 1
      let k2 : ℕ+ := ⟨2, by decide⟩
      have hsub : d.support ⊆ {k1, k2} := by
        intro k hk
        have hklt : (k : ℕ) < 3 := hge3 k hk
        have hkpos : 0 < (k : ℕ) := k.pos
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have h12 : (k : ℕ) = 1 ∨ (k : ℕ) = 2 := by omega
        rcases h12 with h1 | h2
        · left; exact Subtype.ext h1
        · right; exact Subtype.ext h2
      have hprod_eq : (∏ k ∈ d.support, MvPolynomial.X k ^ d k : MilnorDual) =
          MvPolynomial.X k1 ^ d k1 * MvPolynomial.X k2 ^ d k2 := by
        rw [Finset.prod_subset hsub]
        · have hne : k1 ≠ k2 := by decide
          rw [Finset.prod_pair hne]
        · intro k _ hknot
          have h0 : d k = 0 := Finsupp.not_mem_support_iff.mp hknot
          rw [h0, pow_zero]
      rw [hprod_eq]
      exact hmonom_12 (d k1) (d k2)
  -- Assemble `GoodBData i j`.
  refine ⟨⟨Bmap, ?_, ?_⟩⟩
  · intro a
    change TensorProduct.lift Bmap (TensorProduct.map augProj augProj (milnorComul a.1)) = 0
    rw [hlift_eq]
    exact hpsi_zero a.1
  · simp only [Bmap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, Submodule.coe_subtype, xiOnePowTwo]
    rw [map_pow rho, map_pow rho, rho_xi_one, Bpoly_X_pow, if_pos rfl]
    exact hft

end HopfInvariantOne.Impl.ExtCobar.Part2NonvanishBilinear
