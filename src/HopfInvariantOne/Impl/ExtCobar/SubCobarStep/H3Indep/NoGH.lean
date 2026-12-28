import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Specs.SubCobarStepQn
import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H1H2Indep.Main
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Stage 2 (`E₂^{1,2}`) of `M2E5C5`: Elimination of Surviving `g_{n+1, j} h_i`

Given a coboundary relation `∑ x ∈ s, adamsH3Cocycle (n + 1) x = cobarDiff 2 w`
with `w ∈ subCobar2 (n + 1)` and no `.f i` in `s`, we prove that no `.gh j i hne`
with `2 ≤ n ∨ i ≠ j + 1` can belong to `s`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep.NoGH

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams
open HopfInvariantOne.Specs.SubCobarStepQn
open HopfInvariantOne.Specs.TripleIndex

private abbrev Poly2 := Polynomial (ZMod 2)

/-! ### Characteristic-2 helpers -/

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

/-! ### Coordinate projection `projVar` and `alpha` -/

noncomputable def projVar (r : ℕ+) : MilnorDual →ₐ[ZMod 2] Poly2 :=
  MvPolynomial.aeval (fun j : ℕ+ => if j = r then (Polynomial.X : Poly2) else 0)

lemma projVar_xi_eq (r : ℕ+) : projVar r (xi r.1) = Polynomial.X := by
  rw [xi_pos r.2, projVar, MvPolynomial.aeval_X]
  simp

lemma projVar_xi_ne {r : ℕ+} {j : ℕ} (hj : j ≠ r.1) (hj1 : 1 ≤ j := by omega) :
    projVar r (xi j) = 0 := by
  rw [xi_pos (by omega), projVar, MvPolynomial.aeval_X]
  have hne : (⟨j, by omega⟩ : ℕ+) ≠ r := by
    intro h; exact hj (congrArg Subtype.val h)
  simp [hne]

lemma projVar_xi_zero (r : ℕ+) : projVar r (xi 0) = 1 := by
  rw [xi_zero, map_one]

noncomputable def alpha (n k : ℕ) : milnorAugIdeal →ₗ[ZMod 2] ZMod 2 :=
  (Polynomial.lcoeff (ZMod 2) (2 ^ k)).comp
    ((projVar ⟨n + 1, Nat.succ_pos n⟩).toLinearMap.comp milnorAugIdeal.subtype)

lemma alpha_augProj (n k : ℕ) (p : MilnorDual) :
    alpha n k (augProj p) = (projVar ⟨n + 1, Nat.succ_pos n⟩ p).coeff (2 ^ k) := by
  change (projVar ⟨n + 1, Nat.succ_pos n⟩
      (p - algebraMap (ZMod 2) MilnorDual (milnorCounit p))).coeff (2 ^ k) = _
  rw [map_sub, AlgHom.commutes, Polynomial.coeff_sub,
    show (algebraMap (ZMod 2) Poly2 (milnorCounit p)) = Polynomial.C (milnorCounit p) from rfl,
    Polynomial.coeff_C, if_neg (pow_ne_zero k (by decide : (2 : ℕ) ≠ 0)), sub_zero]

lemma alpha_xiOnePowTwo {n : ℕ} (hn : 1 ≤ n) (k a : ℕ) :
    alpha n k (xiOnePowTwo a) = 0 := by
  change (projVar ⟨n + 1, Nat.succ_pos n⟩ (xi 1 ^ (2 ^ a))).coeff (2 ^ k) = 0
  rw [map_pow, projVar_xi_ne (by omega : 1 ≠ n + 1),
    zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)), Polynomial.coeff_zero]

/-! ### Symmetry of `(projVar (n+1) ⊗ id) ∘ Δ` on `milnorSubalg (n + 1)` -/

private noncomputable def mapIdProj (n : ℕ) :
    MilnorDual →ₐ[ZMod 2] (MilnorDual ⊗[ZMod 2] Poly2) :=
  (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDual)
    (projVar ⟨n + 1, Nat.succ_pos n⟩)).comp milnorComul

private noncomputable def mapProjId (n : ℕ) :
    MilnorDual →ₐ[ZMod 2] (Poly2 ⊗[ZMod 2] MilnorDual) :=
  (Algebra.TensorProduct.map (projVar ⟨n + 1, Nat.succ_pos n⟩)
    (AlgHom.id (ZMod 2) MilnorDual)).comp milnorComul

private lemma milnorComul_xi_pos {m : ℕ} (hm : 1 ≤ m) :
    milnorComul (xi m) =
      ∑ r ∈ Finset.range (m + 1), (xi (m - r) ^ (2 ^ r)) ⊗ₜ[ZMod 2] xi r := by
  rw [xi_pos (by omega), milnorComul, MvPolynomial.aeval_X]
  rfl

private lemma mapIdProj_xi_le {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    mapIdProj n (xi m) = xi m ⊗ₜ[ZMod 2] (1 : Poly2) := by
  rw [mapIdProj, AlgHom.comp_apply, milnorComul_xi_pos hm1, map_sum]
  rw [Finset.sum_eq_single 0]
  · rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Nat.sub_zero, pow_zero, pow_one,
      projVar_xi_zero]
  · intro r hr hr0
    rw [Finset.mem_range] at hr
    rw [Algebra.TensorProduct.map_tmul, projVar_xi_ne (by omega : r ≠ n + 1),
      TensorProduct.tmul_zero]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos _))

private lemma mapProjId_xi_le {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    mapProjId n (xi m) = (1 : Poly2) ⊗ₜ[ZMod 2] xi m := by
  rw [mapProjId, AlgHom.comp_apply, milnorComul_xi_pos hm1, map_sum]
  rw [Finset.sum_eq_single m]
  · rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Nat.sub_self, map_pow,
      projVar_xi_zero, one_pow]
  · intro r hr hrm
    rw [Finset.mem_range] at hr
    rw [Algebra.TensorProduct.map_tmul, map_pow, projVar_xi_ne (by omega : m - r ≠ n + 1),
      zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)), TensorProduct.zero_tmul]
  · intro hm; exfalso; exact hm (Finset.mem_range.mpr (Nat.lt_succ_self _))

private lemma mapIdProj_xi_succ (n : ℕ) :
    mapIdProj n (xi (n + 1)) =
      xi (n + 1) ⊗ₜ[ZMod 2] (1 : Poly2) + (1 : MilnorDual) ⊗ₜ[ZMod 2] (Polynomial.X : Poly2) := by
  rw [mapIdProj, AlgHom.comp_apply, milnorComul_xi_pos (Nat.succ_pos n), map_sum,
    Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∑ k ∈ Finset.range n,
      Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDual) (projVar ⟨n + 1, Nat.succ_pos n⟩)
        ((xi (n + 1 - (k + 1)) ^ (2 ^ (k + 1))) ⊗ₜ[ZMod 2] xi (k + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Algebra.TensorProduct.map_tmul, projVar_xi_ne (by omega : k + 1 ≠ n + 1),
      TensorProduct.tmul_zero]
  rw [hmid, zero_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, AlgHom.id_apply, Nat.sub_zero, pow_zero, pow_one, projVar_xi_zero,
    Nat.sub_self, xi_zero, one_pow, projVar_xi_eq ⟨n + 1, Nat.succ_pos n⟩]

private lemma mapProjId_xi_succ (n : ℕ) :
    mapProjId n (xi (n + 1)) =
      (1 : Poly2) ⊗ₜ[ZMod 2] xi (n + 1) + (Polynomial.X : Poly2) ⊗ₜ[ZMod 2] (1 : MilnorDual) := by
  rw [mapProjId, AlgHom.comp_apply, milnorComul_xi_pos (Nat.succ_pos n), map_sum,
    Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∑ k ∈ Finset.range n,
      Algebra.TensorProduct.map (projVar ⟨n + 1, Nat.succ_pos n⟩) (AlgHom.id (ZMod 2) MilnorDual)
        ((xi (n + 1 - (k + 1)) ^ (2 ^ (k + 1))) ⊗ₜ[ZMod 2] xi (k + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Algebra.TensorProduct.map_tmul, map_pow,
      projVar_xi_ne (by omega : n + 1 - (k + 1) ≠ n + 1),
      zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)), TensorProduct.zero_tmul]
  rw [hmid, zero_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, AlgHom.id_apply, Nat.sub_zero, pow_zero, pow_one, xi_zero,
    projVar_xi_eq ⟨n + 1, Nat.succ_pos n⟩, Nat.sub_self, map_pow, projVar_xi_zero, one_pow,
    add_comm]

private lemma mapProjId_eq_comm_mapIdProj {n : ℕ} {u : MilnorDual}
    (hu : u ∈ milnorSubalg (n + 1)) :
    mapProjId n u = Algebra.TensorProduct.comm (ZMod 2) MilnorDual Poly2 (mapIdProj n u) := by
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨m, hm1, hmn, rfl⟩
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rw [mapProjId_xi_succ, mapIdProj_xi_succ, map_add,
        Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul, add_comm]
    · rw [mapProjId_xi_le hm1 (by omega : m ≤ n), mapIdProj_xi_le hm1 (by omega : m ≤ n),
        Algebra.TensorProduct.comm_tmul]
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgEquiv.commutes]
  | add x y _ _ ihx ihy =>
    rw [map_add, map_add, map_add, ihx, ihy]
  | mul x y _ _ ihx ihy =>
    rw [map_mul, map_mul, map_mul, ihx, ihy]

/-! ### Extraction maps on `milnorAugIdeal ⊗ milnorAugIdeal` -/

private noncomputable def extractLeft (n k : ℕ) :
    milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
    (fun x y => alpha n k x • y)
    (fun x₁ x₂ y => by dsimp only; rw [map_add, add_smul])
    (fun r x y => by dsimp only; rw [map_smul, smul_assoc])
    (fun x y₁ y₂ => by dsimp only; rw [smul_add])
    (fun r x y => by dsimp only; rw [smul_comm]))

private noncomputable def extractRight (n k : ℕ) :
    milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
    (fun x y => alpha n k y • x)
    (fun x₁ x₂ y => by dsimp only; rw [smul_add])
    (fun r x y => by dsimp only; rw [smul_comm])
    (fun x y₁ y₂ => by dsimp only; rw [map_add, add_smul])
    (fun r x y => by dsimp only; rw [map_smul, smul_assoc]))

private lemma extractLeft_tmul (n k : ℕ) (x y : milnorAugIdeal) :
    extractLeft n k (x ⊗ₜ[ZMod 2] y) = alpha n k x • y := by
  erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]

private lemma extractRight_tmul (n k : ℕ) (x y : milnorAugIdeal) :
    extractRight n k (x ⊗ₜ[ZMod 2] y) = alpha n k y • x := by
  erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]

private noncomputable def coeffRight (k : ℕ) :
    MilnorDual ⊗[ZMod 2] Poly2 →ₗ[ZMod 2] milnorAugIdeal :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
    (fun x p => p.coeff (2 ^ k) • augProj x)
    (fun x₁ x₂ p => by dsimp only; rw [map_add, smul_add])
    (fun r x p => by dsimp only; rw [map_smul, smul_comm])
    (fun x p₁ p₂ => by dsimp only; rw [Polynomial.coeff_add, add_smul])
    (fun r x p => by dsimp only; rw [Polynomial.coeff_smul, smul_assoc]))

private noncomputable def coeffLeft (k : ℕ) :
    Poly2 ⊗[ZMod 2] MilnorDual →ₗ[ZMod 2] milnorAugIdeal :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
    (fun p x => p.coeff (2 ^ k) • augProj x)
    (fun p₁ p₂ x => by dsimp only; rw [Polynomial.coeff_add, add_smul])
    (fun r p x => by dsimp only; rw [Polynomial.coeff_smul, smul_assoc])
    (fun p x₁ x₂ => by dsimp only; rw [map_add, smul_add])
    (fun r p x => by dsimp only; rw [map_smul, smul_comm]))

private lemma coeffRight_tmul (k : ℕ) (x : MilnorDual) (p : Poly2) :
    coeffRight k (x ⊗ₜ[ZMod 2] p) = p.coeff (2 ^ k) • augProj x := by
  erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]

private lemma coeffLeft_tmul (k : ℕ) (p : Poly2) (x : MilnorDual) :
    coeffLeft k (p ⊗ₜ[ZMod 2] x) = p.coeff (2 ^ k) • augProj x := by
  erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]

private lemma coeffLeft_comm (k : ℕ) (t : MilnorDual ⊗[ZMod 2] Poly2) :
    coeffLeft k (Algebra.TensorProduct.comm (ZMod 2) MilnorDual Poly2 t) = coeffRight k t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x p => rw [Algebra.TensorProduct.comm_tmul, coeffLeft_tmul, coeffRight_tmul]
  | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private lemma extractRight_milnorBarComul (n k : ℕ) (u : milnorAugIdeal) :
    extractRight n k (milnorBarComul u) = coeffRight k (mapIdProj n u.1) := by
  rw [milnorBarComul, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.coe_subtype,
    AlgHom.toLinearMap_apply, mapIdProj, AlgHom.comp_apply]
  generalize milnorComul u.1 = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    rw [TensorProduct.map_tmul, extractRight_tmul, alpha_augProj,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, coeffRight_tmul]
  | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private lemma extractLeft_milnorBarComul (n k : ℕ) (u : milnorAugIdeal) :
    extractLeft n k (milnorBarComul u) = coeffLeft k (mapProjId n u.1) := by
  rw [milnorBarComul, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.coe_subtype,
    AlgHom.toLinearMap_apply, mapProjId, AlgHom.comp_apply]
  generalize milnorComul u.1 = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    rw [TensorProduct.map_tmul, extractLeft_tmul, alpha_augProj,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, coeffLeft_tmul]
  | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private lemma extract_add_milnorBarComul_eq_zero {n k : ℕ} {u : milnorAugIdeal}
    (hu : u.1 ∈ milnorSubalg (n + 1)) :
    extractLeft n k (milnorBarComul u) + extractRight n k (milnorBarComul u) = 0 := by
  rw [extractLeft_milnorBarComul, extractRight_milnorBarComul,
    mapProjId_eq_comm_mapIdProj hu, coeffLeft_comm, add_self_zmod2]

/-! ### The symmetric contraction `piSym : CobarTerm 3 →ₗ CobarTerm 2` -/

private noncomputable def drop1Left (n k : ℕ) : CobarTerm 2 →ₗ[ZMod 2] CobarTerm 1 :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
    (fun a1 b => alpha n k (TensorProduct.lid (ZMod 2) milnorAugIdeal a1) •
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] b : CobarTerm 1))
    (fun x₁ x₂ b => by dsimp only; rw [map_add, map_add, add_smul])
    (fun r x b => by dsimp only; rw [map_smul, map_smul, smul_assoc])
    (fun x b₁ b₂ => by dsimp only; rw [TensorProduct.tmul_add, smul_add])
    (fun r x b => by dsimp only; rw [TensorProduct.tmul_smul, smul_comm]))

private noncomputable def drop2Left (n k : ℕ) : CobarTerm 2 →ₗ[ZMod 2] CobarTerm 1 :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
    (fun a1 b => alpha n k b • a1)
    (fun x₁ x₂ b => by dsimp only; rw [smul_add])
    (fun r x b => by dsimp only; rw [smul_comm])
    (fun x b₁ b₂ => by dsimp only; rw [map_add, add_smul])
    (fun r x b => by dsimp only; rw [map_smul, smul_assoc]))

private noncomputable def drop1 (n k : ℕ) : CobarTerm 3 →ₗ[ZMod 2] CobarTerm 2 :=
  TensorProduct.map (drop1Left n k) (LinearMap.id : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal)

private noncomputable def drop2 (n k : ℕ) : CobarTerm 3 →ₗ[ZMod 2] CobarTerm 2 :=
  TensorProduct.map (drop2Left n k) (LinearMap.id : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal)

private noncomputable def drop3 (n k : ℕ) : CobarTerm 3 →ₗ[ZMod 2] CobarTerm 2 :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
    (fun uv c => alpha n k c • uv)
    (fun uv₁ uv₂ c => by dsimp only; rw [smul_add])
    (fun r uv c => by dsimp only; rw [smul_comm])
    (fun uv c₁ c₂ => by dsimp only; rw [map_add, add_smul])
    (fun r uv c => by dsimp only; rw [map_smul, smul_assoc]))

noncomputable def piSym (n k : ℕ) : CobarTerm 3 →ₗ[ZMod 2] CobarTerm 2 :=
  drop1 n k + drop2 n k + drop3 n k

lemma piSym_tmul (n k : ℕ) (a b c : milnorAugIdeal) :
    piSym n k ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c : CobarTerm 3) =
      alpha n k a • (((1 : ZMod 2) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c : CobarTerm 2) +
      alpha n k b • (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] c : CobarTerm 2) +
      alpha n k c • (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) := by
  dsimp only [piSym]
  rw [LinearMap.add_apply, LinearMap.add_apply]
  have h1 : drop1 n k ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c : CobarTerm 3) =
      alpha n k a • (((1 : ZMod 2) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c : CobarTerm 2) := by
    rw [drop1, TensorProduct.map_tmul, LinearMap.id_apply]
    erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, TensorProduct.lid_tmul, one_smul]
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    rw [← TensorProduct.smul_tmul']
  have h2 : drop2 n k ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c : CobarTerm 3) =
      alpha n k b • (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] c : CobarTerm 2) := by
    rw [drop2, TensorProduct.map_tmul, LinearMap.id_apply]
    erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    rw [← TensorProduct.smul_tmul']
  have h3 : drop3 n k ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c : CobarTerm 3) =
      alpha n k c • (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) := by
    erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  rw [h1, h2, h3]

noncomputable def psiSym (n k : ℕ) : CobarTerm 2 →ₗ[ZMod 2] CobarTerm 1 :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
    (fun u1 v =>
      alpha n k v • u1 +
      alpha n k (TensorProduct.lid (ZMod 2) milnorAugIdeal u1) •
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] v : CobarTerm 1))
    (fun x₁ x₂ v => by dsimp only; rw [smul_add, map_add, map_add, add_smul]; abel)
    (fun r x v => by
      dsimp only
      rw [smul_comm (alpha n k v) r x, map_smul, map_smul, smul_assoc, ← smul_add])
    (fun x v₁ v₂ => by dsimp only; rw [map_add, add_smul, TensorProduct.tmul_add, smul_add]; abel)
    (fun r x v => by
      dsimp only
      rw [map_smul, smul_assoc, TensorProduct.tmul_smul,
        smul_comm (alpha n k _) r, ← smul_add]))

lemma psiSym_tmul (n k : ℕ) (u v : milnorAugIdeal) :
    psiSym n k (((1 : ZMod 2) ⊗ₜ[ZMod 2] u) ⊗ₜ[ZMod 2] v : CobarTerm 2) =
      alpha n k v • ((1 : ZMod 2) ⊗ₜ[ZMod 2] u : CobarTerm 1) +
      alpha n k u • ((1 : ZMod 2) ⊗ₜ[ZMod 2] v : CobarTerm 1) := by
  erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, TensorProduct.lid_tmul, one_smul]

lemma psiSym_mem_subCobar1 {n k : ℕ} {w : CobarTerm 2} (hw : w ∈ subCobar2 (n + 1)) :
    psiSym n k w ∈ subCobar1 (n + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨u, v, hu, hv, rfl⟩
    rw [psiSym_tmul]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv, rfl⟩))
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ ihx ihy; rw [map_add]; exact Submodule.add_mem _ ihx ihy
  · intro r x _ ihx; rw [map_smul]; exact Submodule.smul_mem _ r ihx

private lemma piSym_left_tmul (n k : ℕ) (v : milnorAugIdeal)
    (t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal) :
    piSym n k
      ((((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] t)) : CobarTerm 2) ⊗ₜ[ZMod 2] v : CobarTerm 3) =
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] (extractLeft n k t + extractRight n k t)) ⊗ₜ[ZMod 2] v : CobarTerm 2) +
      alpha n k v •
        ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] t) : CobarTerm 2) := by
  let assoc1 := (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
  change piSym n k ((assoc1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] t)) ⊗ₜ[ZMod 2] v) =
    (((1 : ZMod 2) ⊗ₜ[ZMod 2] (extractLeft n k t + extractRight n k t)) ⊗ₜ[ZMod 2] v : CobarTerm 2) +
    alpha n k v • assoc1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] t)
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [TensorProduct.tmul_zero, LinearEquiv.map_zero, TensorProduct.zero_tmul, map_zero,
      map_zero, map_zero, add_zero, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
      smul_zero, add_zero]
  | tmul x y =>
    have h1 : assoc1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] (x ⊗ₜ[ZMod 2] y)) =
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y :=
      TensorProduct.assoc_symm_tmul (1 : ZMod 2) x y
    rw [h1, piSym_tmul, extractLeft_tmul, extractRight_tmul,
      TensorProduct.tmul_add, TensorProduct.add_tmul,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul']
  | add t₁ t₂ ih₁ ih₂ =>
    rw [TensorProduct.tmul_add, LinearEquiv.map_add, TensorProduct.add_tmul, map_add, ih₁, ih₂,
      map_add, map_add, smul_add]
    have hadd :
        (((1 : ZMod 2) ⊗ₜ[ZMod 2]
          (extractLeft n k t₁ + extractLeft n k t₂ + (extractRight n k t₁ + extractRight n k t₂)))
          ⊗ₜ[ZMod 2] v : CobarTerm 2) =
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] (extractLeft n k t₁ + extractRight n k t₁)) ⊗ₜ[ZMod 2] v) +
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] (extractLeft n k t₂ + extractRight n k t₂)) ⊗ₜ[ZMod 2] v) := by
      rw [show extractLeft n k t₁ + extractLeft n k t₂ + (extractRight n k t₁ + extractRight n k t₂) =
            (extractLeft n k t₁ + extractRight n k t₁) + (extractLeft n k t₂ + extractRight n k t₂) by abel,
        TensorProduct.tmul_add, TensorProduct.add_tmul]
    rw [hadd]
    abel

private lemma piSym_right_tmul (n k : ℕ) (u : milnorAugIdeal)
    (t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal) :
    piSym n k
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] u : CobarTerm 1) ⊗ₜ[ZMod 2] t) : CobarTerm 3) =
      alpha n k u •
        ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] t) : CobarTerm 2) +
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] u) ⊗ₜ[ZMod 2] (extractLeft n k t + extractRight n k t) : CobarTerm 2) := by
  let assoc2 := (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
  let assoc1 := (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
  change piSym n k (assoc2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] u : CobarTerm 1) ⊗ₜ[ZMod 2] t)) =
    alpha n k u • assoc1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] t) +
    (((1 : ZMod 2) ⊗ₜ[ZMod 2] u) ⊗ₜ[ZMod 2] (extractLeft n k t + extractRight n k t) : CobarTerm 2)
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [TensorProduct.tmul_zero, LinearEquiv.map_zero, map_zero, TensorProduct.tmul_zero,
      LinearEquiv.map_zero, smul_zero, map_zero, map_zero, add_zero, TensorProduct.tmul_zero, add_zero]
  | tmul x y =>
    have h1 : assoc2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] u : CobarTerm 1) ⊗ₜ[ZMod 2] (x ⊗ₜ[ZMod 2] y)) =
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] u) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y :=
      TensorProduct.assoc_symm_tmul ((1 : ZMod 2) ⊗ₜ[ZMod 2] u : CobarTerm 1) x y
    have h2 : assoc1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] (x ⊗ₜ[ZMod 2] y)) =
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y :=
      TensorProduct.assoc_symm_tmul (1 : ZMod 2) x y
    rw [h1, h2, piSym_tmul, extractLeft_tmul, extractRight_tmul,
      TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
    abel
  | add t₁ t₂ ih₁ ih₂ =>
    rw [TensorProduct.tmul_add, LinearEquiv.map_add, map_add, ih₁, ih₂]
    conv_rhs => rw [TensorProduct.tmul_add, LinearEquiv.map_add, smul_add, map_add, map_add]
    have hadd :
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] u) ⊗ₜ[ZMod 2]
          (extractLeft n k t₁ + extractLeft n k t₂ + (extractRight n k t₁ + extractRight n k t₂)) : CobarTerm 2) =
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] u) ⊗ₜ[ZMod 2] (extractLeft n k t₁ + extractRight n k t₁)) +
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] u) ⊗ₜ[ZMod 2] (extractLeft n k t₂ + extractRight n k t₂)) := by
      rw [show extractLeft n k t₁ + extractLeft n k t₂ + (extractRight n k t₁ + extractRight n k t₂) =
            (extractLeft n k t₁ + extractRight n k t₁) + (extractLeft n k t₂ + extractRight n k t₂) by abel,
        TensorProduct.tmul_add]
    rw [hadd]
    abel

private lemma cobarDiff1_tmul (u : milnorAugIdeal) :
    cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] u : CobarTerm 1) =
      (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul u) := by
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] u : CobarTerm 2) + _ = _
  rw [TensorProduct.zero_tmul, zero_add, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply]
  rfl

lemma piSym_cobarDiff2 {n k : ℕ} {w : CobarTerm 2} (hw : w ∈ subCobar2 (n + 1)) :
    piSym n k (cobarDiff 2 w) = cobarDiff 1 (psiSym n k w) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨u, v, hu, hv, rfl⟩
    change piSym n k (((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] u : CobarTerm 1)) ⊗ₜ[ZMod 2] v : CobarTerm 3) +
        ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
          (((1 : ZMod 2) ⊗ₜ[ZMod 2] u : CobarTerm 1) ⊗ₜ[ZMod 2] milnorBarComul v) : CobarTerm 3)) = _
    rw [cobarDiff1_tmul, map_add, piSym_left_tmul, piSym_right_tmul,
      extract_add_milnorBarComul_eq_zero hu, extract_add_milnorBarComul_eq_zero hv,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      zero_add, add_zero, psiSym_tmul, map_add, map_smul, map_smul,
      cobarDiff1_tmul, cobarDiff1_tmul]
  · simp only [map_zero]
  · intro x y _ _ ihx ihy; simp only [map_add, ihx, ihy]
  · intro r x _ ihx; simp only [map_smul, ihx]

/-! ### Evaluation of `piSym n k` on `hTripleCocycle` and `gHCocycle (n + 1)` -/

private lemma piSym_hTripleCocycle {n : ℕ} (hn : 1 ≤ n) (k a b c : ℕ) :
    piSym n k (hTripleCocycle a b c) = 0 := by
  rw [hTripleCocycle, piSym_tmul, alpha_xiOnePowTwo hn, alpha_xiOnePowTwo hn,
    alpha_xiOnePowTwo hn, zero_smul, zero_smul, zero_smul, add_zero, add_zero]

private lemma milnorBarComul_xiSucc2PowTwo (n j : ℕ) :
    milnorBarComul (xiSuccPowTwo (n + 1) j) =
      ∑ r ∈ Finset.Ico 1 (n + 2),
        augProj (xi (n + 2 - r) ^ (2 ^ (r + j))) ⊗ₜ[ZMod 2] augProj (xi r ^ (2 ^ j)) := by
  have hx : (xiSuccPowTwo (n + 1) j).1 = xi (n + 2) ^ (2 ^ j) := rfl
  rw [milnorBarComul, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.coe_subtype, hx,
    AlgHom.toLinearMap_apply, map_pow, milnorComul_xi_pos (by omega : 1 ≤ n + 2)]
  have hsum_pow : ∀ (s : Finset ℕ) (f : ℕ → MilnorDual ⊗[ZMod 2] MilnorDual),
      (∑ r ∈ s, f r) ^ (2 ^ j) = ∑ r ∈ s, (f r) ^ (2 ^ j) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [zero_pow (pow_ne_zero j (by decide : (2 : ℕ) ≠ 0))]
    | cons a s ha ih =>
      rw [Finset.sum_cons, add_pow_two_pow_zmod2, ih, Finset.sum_cons]
  have haug1 : augProj (1 : MilnorDual) = 0 := by
    apply Subtype.ext
    change (1 : MilnorDual) - algebraMap (ZMod 2) MilnorDual (milnorCounit 1) = 0
    rw [map_one, map_one, sub_self]
  rw [hsum_pow, map_sum, Finset.sum_range_succ, Finset.sum_range_succ']
  have h0 : (TensorProduct.map augProj augProj)
      (((xi (n + 2 - 0) ^ (2 ^ 0)) ⊗ₜ[ZMod 2] xi 0) ^ (2 ^ j)) = 0 := by
    rw [Algebra.TensorProduct.tmul_pow, xi_zero, one_pow, TensorProduct.map_tmul,
      haug1, TensorProduct.tmul_zero]
  have hlast : (TensorProduct.map augProj augProj)
      (((xi (n + 2 - (n + 2)) ^ (2 ^ (n + 2))) ⊗ₜ[ZMod 2] xi (n + 2)) ^ (2 ^ j)) = 0 := by
    rw [show n + 2 - (n + 2) = 0 by omega, xi_zero, one_pow, Algebra.TensorProduct.tmul_pow,
      one_pow, TensorProduct.map_tmul, haug1, TensorProduct.zero_tmul]
  rw [h0, hlast, add_zero, add_zero]
  rw [show Finset.Ico 1 (n + 2) = (Finset.range (n + 1)).map
      ⟨(· + 1), fun _ _ h => Nat.succ.inj h⟩ by
    ext r; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨r - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Function.Embedding.coeFn_mk]
  rw [Algebra.TensorProduct.tmul_pow, ← pow_mul, ← pow_add, TensorProduct.map_tmul]

private lemma augProj_xiOnePowTwo (a : ℕ) : augProj (xi 1 ^ (2 ^ a)) = xiOnePowTwo a := by
  apply Subtype.ext
  change xi 1 ^ (2 ^ a) - algebraMap (ZMod 2) MilnorDual (milnorCounit (xi 1 ^ (2 ^ a))) =
    xi 1 ^ (2 ^ a)
  rw [map_pow, show milnorCounit (xi 1) = 0 by rw [xi_pos Nat.one_pos, milnorCounit, MvPolynomial.aeval_X],
    zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)), map_zero, sub_zero]

private lemma cobarMul_two_one (u : CobarTerm 2) (v : milnorAugIdeal) :
    cobarMul 2 1 u ((1 : ZMod 2) ⊗ₜ[ZMod 2] v : CobarTerm 1) = (u ⊗ₜ[ZMod 2] v : CobarTerm 3) := by
  change TensorProduct.map (TensorProduct.rid (ZMod 2) (CobarTerm 2)).toLinearMap LinearMap.id
    ((u ⊗ₜ[ZMod 2] (1 : ZMod 2)) ⊗ₜ[ZMod 2] v) = (u ⊗ₜ[ZMod 2] v : CobarTerm 3)
  rw [TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul, one_smul,
    LinearMap.id_apply]

private lemma piSym_gHCocycle {n : ℕ} (hn : 1 ≤ n) (k j i : ℕ) :
    piSym n k (gHCocycle (n + 1) j i) =
      (if k = j + 1 then hPairCocycle i j else 0) +
      (if k = j then hPairCocycle i (n + 1 + j) else 0) := by
  have hassoc_sum :
      (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        (∑ r ∈ Finset.Ico 1 (n + 2),
          (1 : ZMod 2) ⊗ₜ[ZMod 2]
            (augProj (xi (n + 2 - r) ^ (2 ^ (r + j))) ⊗ₜ[ZMod 2] augProj (xi r ^ (2 ^ j)))) =
      ∑ r ∈ Finset.Ico 1 (n + 2),
        (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2]
            (augProj (xi (n + 2 - r) ^ (2 ^ (r + j))) ⊗ₜ[ZMod 2] augProj (xi r ^ (2 ^ j)))) :=
    map_sum (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm.toLinearMap _ _
  rw [gHCocycle, cobarMul_two_one, gCocycle, cobarDiff1_tmul, milnorBarComul_xiSucc2PowTwo,
    TensorProduct.tmul_sum, hassoc_sum, TensorProduct.sum_tmul, map_sum]
  have hterm : ∀ r ∈ Finset.Ico 1 (n + 2),
      piSym n k
        (((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2]
            (augProj (xi (n + 2 - r) ^ (2 ^ (r + j))) ⊗ₜ[ZMod 2] augProj (xi r ^ (2 ^ j)))))
          ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 3) =
        (if r = 1 then (if k = j + 1 then hPairCocycle i j else 0) else 0) +
        (if r = n + 1 then (if k = j then hPairCocycle i (n + 1 + j) else 0) else 0) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    rw [TensorProduct.assoc_symm_tmul, piSym_tmul, alpha_xiOnePowTwo hn, zero_smul, add_zero,
      alpha_augProj, alpha_augProj,
      map_pow (projVar ⟨n + 1, Nat.succ_pos n⟩), map_pow (projVar ⟨n + 1, Nat.succ_pos n⟩)]
    have hL : (projVar ⟨n + 1, Nat.succ_pos n⟩ (xi (n + 2 - r)) ^ (2 ^ (r + j))).coeff (2 ^ k) =
        if r = 1 ∧ k = j + 1 then 1 else 0 := by
      by_cases hr1 : r = 1
      · subst hr1
        rw [show n + 2 - 1 = n + 1 by omega, projVar_xi_eq ⟨n + 1, Nat.succ_pos n⟩,
          Polynomial.coeff_X_pow]
        by_cases hk : k = j + 1
        · subst hk; rw [if_pos (by ring), if_pos ⟨rfl, rfl⟩]
        · rw [if_neg (by intro h; apply hk; have := Nat.pow_right_injective (by decide : 1 < 2) h; omega),
            if_neg (by intro h; exact hk h.2)]
      · rw [projVar_xi_ne (by omega : n + 2 - r ≠ n + 1),
          zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)), Polynomial.coeff_zero,
          if_neg (by intro h; exact hr1 h.1)]
    have hR : (projVar ⟨n + 1, Nat.succ_pos n⟩ (xi r) ^ (2 ^ j)).coeff (2 ^ k) =
        if r = n + 1 ∧ k = j then 1 else 0 := by
      by_cases hrn : r = n + 1
      · subst hrn
        rw [projVar_xi_eq ⟨n + 1, Nat.succ_pos n⟩, Polynomial.coeff_X_pow]
        by_cases hk : k = j
        · subst hk; rw [if_pos rfl, if_pos ⟨rfl, rfl⟩]
        · rw [if_neg (by intro h; apply hk; exact Nat.pow_right_injective (by decide : 1 < 2) h),
            if_neg (by intro h; exact hk h.2)]
      · rw [projVar_xi_ne (by omega : r ≠ n + 1),
          zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)), Polynomial.coeff_zero,
          if_neg (by intro h; exact hrn h.1)]
    rw [hL, hR]
    congr 1
    · by_cases hr1 : r = 1
      · subst hr1
        rw [if_pos rfl, augProj_xiOnePowTwo]
        by_cases hk : k = j + 1
        · subst hk; simp [hPairCocycle]
        · simp [hk]
      · simp [hr1]
    · by_cases hrn : r = n + 1
      · subst hrn
        rw [if_pos rfl, show n + 2 - (n + 1) = 1 by omega, augProj_xiOnePowTwo]
        by_cases hk : k = j
        · subst hk; simp [hPairCocycle]
        · simp [hk]
      · simp [hrn]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩),
    if_pos (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]

/-! ### `hPairCocycle` reduction modulo `δ¹(subCobar1 (n + 1))` -/

private lemma hPairCocycle_swap {n : ℕ} (a b : ℕ) :
    ∃ u ∈ subCobar1 (n + 1), hPairCocycle a b + hPairCocycle b a = cobarDiff 1 u := by
  have hxi1 : xi 1 ∈ milnorSubalg (n + 1) :=
    Algebra.subset_adjoin ⟨1, le_refl 1, by omega, rfl⟩
  let p : MilnorDual := xi 1 ^ (2 ^ a) * xi 1 ^ (2 ^ b)
  have hp_mem : p ∈ milnorSubalg (n + 1) :=
    Subalgebra.mul_mem (milnorSubalg (n + 1))
      (Subalgebra.pow_mem (milnorSubalg (n + 1)) hxi1 (2 ^ a))
      (Subalgebra.pow_mem (milnorSubalg (n + 1)) hxi1 (2 ^ b))
  have hp_counit : milnorCounit p = 0 := by
    dsimp only [p]
    rw [map_mul, map_pow, show milnorCounit (xi 1) = 0 by
      rw [xi_pos Nat.one_pos, milnorCounit, MvPolynomial.aeval_X],
      zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)), zero_mul]
  let x : milnorAugIdeal := ⟨p, hp_counit⟩
  refine ⟨((1 : ZMod 2) ⊗ₜ[ZMod 2] x : CobarTerm 1), Submodule.subset_span ⟨x, hp_mem, rfl⟩, ?_⟩
  rw [cobarDiff1_tmul, milnorBarComul, LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.coe_subtype, AlgHom.toLinearMap_apply]
  have hcomul : milnorComul x.1 =
      (xi 1 ^ (2 ^ a) * xi 1 ^ (2 ^ b)) ⊗ₜ[ZMod 2] 1 +
      (xi 1 ^ (2 ^ a)) ⊗ₜ[ZMod 2] (xi 1 ^ (2 ^ b)) +
      (xi 1 ^ (2 ^ b)) ⊗ₜ[ZMod 2] (xi 1 ^ (2 ^ a)) +
      1 ⊗ₜ[ZMod 2] (xi 1 ^ (2 ^ a) * xi 1 ^ (2 ^ b)) := by
    change milnorComul (xi 1 ^ (2 ^ a) * xi 1 ^ (2 ^ b)) = _
    rw [map_mul, map_pow, map_pow, milnorComul_xi_one, add_pow_two_pow_zmod2, add_pow_two_pow_zmod2,
      Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow]
    rw [add_mul, mul_add, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    simp only [one_mul, mul_one]
    abel
  have haug1 : augProj (1 : MilnorDual) = 0 := by
    apply Subtype.ext
    change (1 : MilnorDual) - algebraMap (ZMod 2) MilnorDual (milnorCounit 1) = 0
    rw [map_one, map_one, sub_self]
  rw [hcomul, map_add, map_add, map_add,
    TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
    haug1, TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add, add_zero,
    augProj_xiOnePowTwo, augProj_xiOnePowTwo, TensorProduct.tmul_add, LinearEquiv.map_add,
    TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul]
  rw [hPairCocycle, hPairCocycle, add_comm]

private lemma hPairCocycle_adj_coboundary {n : ℕ} (hn : 1 ≤ n) (hRel : AdamsQnRelations) (a b : ℕ)
    (hadj : a + 1 = b ∨ b + 1 = a) :
    ∃ u ∈ subCobar1 (n + 1), hPairCocycle a b = cobarDiff 1 u := by
  rcases hadj with rfl | rfl
  · exact hRel.hSucc_h_coboundary (n + 1) a (by omega)
  · rcases hRel.hSucc_h_coboundary (n + 1) b (by omega) with ⟨u1, hu1, h1⟩
    rcases hPairCocycle_swap (n := n) (b + 1) b with ⟨u2, hu2, h2⟩
    refine ⟨u1 + u2, Submodule.add_mem _ hu1 hu2, ?_⟩
    rw [map_add, ← h1, ← h2]
    calc hPairCocycle (b + 1) b
        = hPairCocycle (b + 1) b + (hPairCocycle b (b + 1) + hPairCocycle b (b + 1)) := by
            rw [add_self_zmod2, add_zero]
      _ = hPairCocycle b (b + 1) + (hPairCocycle (b + 1) b + hPairCocycle b (b + 1)) := by abel

private lemma hPairCocycle_to_hh {n : ℕ} (a b : ℕ) (hne1 : a + 1 ≠ b) (hne2 : b + 1 ≠ a) :
    ∃ u ∈ subCobar1 (n + 1),
      hPairCocycle a b +
        adamsH2Cocycle (n + 1) (.hh (min a b) (max a b) min_le_max (by omega)) =
      cobarDiff 1 u := by
  by_cases hle : a ≤ b
  · have hval : adamsH2Cocycle (n + 1) (.hh (min a b) (max a b) min_le_max (by omega)) =
        hPairCocycle a b := by
      dsimp only [adamsH2Cocycle]
      rw [min_eq_left hle, max_eq_right hle]
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [hval, map_zero]
    exact add_self_zmod2 _
  · have hlt : b ≤ a := by omega
    have hval : adamsH2Cocycle (n + 1) (.hh (min a b) (max a b) min_le_max (by omega)) =
        hPairCocycle b a := by
      dsimp only [adamsH2Cocycle]
      rw [min_eq_right hlt, max_eq_left hlt]
    rw [hval]
    exact hPairCocycle_swap a b

private lemma coboundary_of_sum_add_mem {n : ℕ} {ι : Type*} (s : Finset ι)
    (f g : ι → CobarTerm 2)
    (h : ∀ x ∈ s, ∃ u ∈ subCobar1 (n + 1), f x + g x = cobarDiff 1 u) :
    ∃ u ∈ subCobar1 (n + 1), (∑ x ∈ s, f x) + (∑ x ∈ s, g x) = cobarDiff 1 u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | @insert a s ha ih =>
    rcases h a (Finset.mem_insert_self a s) with ⟨u1, hu1, h1⟩
    rcases ih (fun x hx => h x (Finset.mem_insert_of_mem hx)) with ⟨u2, hu2, h2⟩
    refine ⟨u1 + u2, Submodule.add_mem _ hu1 hu2, ?_⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ← h1, ← h2]
    abel

private lemma sum_filterMap_eq {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → Option β)
    (hf : ∀ a₁ a₂ b, b ∈ f a₁ → b ∈ f a₂ → a₁ = a₂) (g : β → M) :
    ∑ b ∈ s.filterMap f hf, g b = ∑ a ∈ s, match f a with | some b => g b | none => 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    cases hfa : f a with
    | none =>
      have hset : (insert a s).filterMap f hf = s.filterMap f hf := by
        ext b
        simp only [Finset.mem_filterMap, Finset.mem_insert]
        constructor
        · rintro ⟨x, rfl | hx, hfx⟩
          · rw [hfa] at hfx; cases hfx
          · exact ⟨x, hx, hfx⟩
        · rintro ⟨x, hx, hfx⟩
          exact ⟨x, Or.inr hx, hfx⟩
      rw [hset, zero_add]
      exact ih
    | some b =>
      have hset : (insert a s).filterMap f hf = insert b (s.filterMap f hf) := by
        ext y
        simp only [Finset.mem_filterMap, Finset.mem_insert]
        constructor
        · rintro ⟨x, rfl | hx, hfx⟩
          · rw [hfa] at hfx; exact Or.inl (Option.some.inj hfx).symm
          · exact Or.inr ⟨x, hx, hfx⟩
        · rintro (rfl | ⟨x, hx, hfx⟩)
          · exact ⟨a, Or.inl rfl, hfa⟩
          · exact ⟨x, Or.inr hx, hfx⟩
      have hb : b ∉ s.filterMap f hf := by
        intro hmem
        rw [Finset.mem_filterMap] at hmem
        rcases hmem with ⟨a', ha', hfa'⟩
        have heq := hf a a' b (by rw [hfa]; rfl) hfa'
        subst heq
        exact ha ha'
      rw [hset, Finset.sum_insert hb, ih]

/-! ### Stage 2 main theorem (split by `n = 1` and `2 ≤ n` for fast elaboration) -/

private lemma step_h3_no_gh_n1
    (hQn : AdamsQnInvariant 1) (hTrans : AdamsTransgressiveCocycles) (hRel : AdamsQnRelations)
    (s : Finset AdamsH3Idx) (w : CobarTerm 2) (hw : w ∈ subCobar2 2)
    (hnoF : ∀ i : ℕ, AdamsH3Idx.f i ∉ s)
    (hpi : ∀ k : ℕ,
      (∑ x ∈ s, match x with
        | .gh j i _ =>
            (if k = j + 1 then hPairCocycle i j else 0) +
            (if k = j then hPairCocycle i (1 + 1 + j) else 0)
        | _ => 0) = cobarDiff 1 (psiSym 1 k w)) :
    ∀ j₀ i₀ : ℕ, ∀ hne₀ : j₀ ≠ i₀ + 1, i₀ ≠ j₀ + 1 →
      AdamsH3Idx.gh j₀ i₀ hne₀ ∉ s := by
  classical
  have hH2Indep := (H1H2Indep.step_h1_h2_indep 1 (le_refl 1) hQn hTrans).2
  intro j₀ i₀ hne₀ hi₀ hmem₀
  let T : Finset ℕ := s.biUnion (fun x => match x with
    | .gh j i _ => if i ≠ j + 1 then {j} else ∅
    | _ => ∅)
  have hTne : T.Nonempty := by
    refine ⟨j₀, Finset.mem_biUnion.mpr ⟨.gh j₀ i₀ hne₀, hmem₀, ?_⟩⟩
    simp [hi₀]
  let j_max := T.max' hTne
  have hj_max_mem : j_max ∈ T := Finset.max'_mem T hTne
  have hj_le : ∀ j i hne, AdamsH3Idx.gh j i hne ∈ s → i ≠ j + 1 → j ≤ j_max := by
    intro j i hne hmem hi
    apply Finset.le_max' T j
    exact Finset.mem_biUnion.mpr ⟨.gh j i hne, hmem, by simp [hi]⟩
  let fH2 : AdamsH3Idx → Option AdamsH2Idx := fun x =>
    match x with
    | .gh j i hne =>
        if h : j = j_max ∧ i ≠ j_max + 1 then
          some (.hh (min i j_max) (max i j_max) min_le_max (by have := h.1; omega))
        else none
    | _ => none
  have hfH2_inj : ∀ x₁ x₂ y, y ∈ fH2 x₁ → y ∈ fH2 x₂ → x₁ = x₂ := by
    intro x₁ x₂ y h1 h2
    cases x₁ <;> cases x₂ <;> simp only [fH2] at h1 h2
    all_goals try (simp at h1; done)
    all_goals try (simp at h2; done)
    rename_i j₁ i₁ hne₁ j₂ i₂ hne₂
    by_cases c1 : j₁ = j_max ∧ i₁ ≠ j_max + 1
    · by_cases c2 : j₂ = j_max ∧ i₂ ≠ j_max + 1
      · rw [dif_pos c1] at h1; rw [dif_pos c2] at h2
        rw [Option.mem_def] at h1 h2
        have heq' := h1.trans h2.symm
        simp only [Option.some.injEq, AdamsH2Idx.hh.injEq] at heq'
        have hi_eq : i₁ = i₂ := by omega
        have hj_eq : j₁ = j₂ := c1.1.trans c2.1.symm
        subst hj_eq; subst hi_eq; rfl
      · rw [dif_neg c2] at h2; simp at h2
    · rw [dif_neg c1] at h1; simp at h1
  let sH2 : Finset AdamsH2Idx := s.filterMap fH2 hfH2_inj
  have hsH2_ne : sH2.Nonempty := by
    rw [Finset.mem_biUnion] at hj_max_mem
    rcases hj_max_mem with ⟨x, hx, hxm⟩
    cases x with
    | f _ => simp at hxm
    | triple _ => simp at hxm
    | gh j i hne =>
      dsimp only at hxm
      split_ifs at hxm with hi
      · simp only [Finset.mem_singleton] at hxm
        have hjeq : j = j_max := hxm.symm
        subst hjeq
        refine ⟨.hh (min i j_max) (max i j_max) min_le_max (by omega), ?_⟩
        rw [Finset.mem_filterMap]
        exact ⟨.gh j_max i hne, hx, by simp [fH2, hi]⟩
      · simp at hxm
  have hred : ∃ u ∈ subCobar1 2,
      (∑ x ∈ s, match x with
        | .gh j i _ =>
            (if j_max + 1 = j + 1 then hPairCocycle i j else 0) +
            (if j_max + 1 = j then hPairCocycle i (1 + 1 + j) else 0)
        | _ => 0) +
      (∑ x ∈ s, match fH2 x with
        | some y => adamsH2Cocycle 2 y
        | none => 0) = cobarDiff 1 u := by
    apply coboundary_of_sum_add_mem
    intro x hx
    cases x with
    | f i => exact absurd hx (hnoF i)
    | triple t => exact ⟨0, Submodule.zero_mem _, by simp [fH2]⟩
    | gh j i hne =>
      dsimp only [fH2]
      by_cases hi : i = j + 1
      · subst hi
        rw [dif_neg (by intro h; exact h.2 (by rw [h.1])), add_zero]
        have h1 : ∃ u1 ∈ subCobar1 2,
            (if j_max + 1 = j + 1 then hPairCocycle (j + 1) j else 0) = cobarDiff 1 u1 := by
          split_ifs
          · exact hPairCocycle_adj_coboundary (le_refl 1) hRel (j + 1) j (Or.inr rfl)
          · exact ⟨0, Submodule.zero_mem _, by simp⟩
        have h2 : ∃ u2 ∈ subCobar1 2,
            (if j_max + 1 = j then hPairCocycle (j + 1) (1 + 1 + j) else 0) = cobarDiff 1 u2 := by
          split_ifs
          · exact hPairCocycle_adj_coboundary (le_refl 1) hRel (j + 1) (1 + 1 + j) (Or.inl (by omega))
          · exact ⟨0, Submodule.zero_mem _, by simp⟩
        rcases h1 with ⟨u1, hu1, hu1e⟩
        rcases h2 with ⟨u2, hu2, hu2e⟩
        exact ⟨u1 + u2, Submodule.add_mem _ hu1 hu2, by rw [map_add, ← hu1e, ← hu2e]⟩
      · have hle := hj_le j i hne hx hi
        rw [if_neg (by omega : j_max + 1 ≠ j), add_zero]
        by_cases hjeq : j = j_max
        · subst hjeq
          rw [if_pos rfl, dif_pos ⟨rfl, hi⟩]
          exact hPairCocycle_to_hh (n := 1) i j_max (by omega) (by omega)
        · rw [if_neg (by omega), dif_neg (by intro h; exact hjeq h.1)]
          exact ⟨0, Submodule.zero_mem _, by simp⟩
  rcases hred with ⟨u1, hu1, hred_eq⟩
  have hfm : ∑ y ∈ sH2, adamsH2Cocycle 2 y =
      ∑ x ∈ s, match fH2 x with | some y => adamsH2Cocycle 2 y | none => 0 := by
    rw [sum_filterMap_eq]
    apply Finset.sum_congr rfl
    intro x _
    cases fH2 x <;> rfl
  rw [hpi (j_max + 1), ← hfm] at hred_eq
  have hcob : ∑ y ∈ sH2, adamsH2Cocycle 2 y = cobarDiff 1 (psiSym 1 (j_max + 1) w + u1) := by
    rw [map_add, ← hred_eq]
    calc ∑ y ∈ sH2, adamsH2Cocycle 2 y
        = (cobarDiff 1 (psiSym 1 (j_max + 1) w) + cobarDiff 1 (psiSym 1 (j_max + 1) w)) +
            ∑ y ∈ sH2, adamsH2Cocycle 2 y := by rw [add_self_zmod2, zero_add]
      _ = cobarDiff 1 (psiSym 1 (j_max + 1) w) +
            (cobarDiff 1 (psiSym 1 (j_max + 1) w) + ∑ y ∈ sH2, adamsH2Cocycle 2 y) := by abel
  exact hH2Indep sH2 hsH2_ne
    ⟨psiSym 1 (j_max + 1) w + u1, Submodule.add_mem _ (psiSym_mem_subCobar1 hw) hu1, hcob.symm⟩

private lemma step_h3_no_gh_ge2_other {n : ℕ} (hn : 1 ≤ n)
    (hQn : AdamsQnInvariant n) (hTrans : AdamsTransgressiveCocycles) (hRel : AdamsQnRelations)
    (s : Finset AdamsH3Idx) (w : CobarTerm 2) (hw : w ∈ subCobar2 (n + 1))
    (hnoF : ∀ i : ℕ, AdamsH3Idx.f i ∉ s)
    (hpi : ∀ k : ℕ,
      (∑ x ∈ s, match x with
        | .gh j i _ =>
            (if k = j + 1 then hPairCocycle i j else 0) +
            (if k = j then hPairCocycle i (n + 1 + j) else 0)
        | _ => 0) = cobarDiff 1 (psiSym n k w))
    (j_max : ℕ) (hj_le : ∀ j i hne, AdamsH3Idx.gh j i hne ∈ s → j ≤ j_max) :
    ∀ i₁ (hne₁ : j_max ≠ i₁ + 1), i₁ ≠ j_max + 1 →
      AdamsH3Idx.gh j_max i₁ hne₁ ∉ s := by
  classical
  have hH2Indep := (H1H2Indep.step_h1_h2_indep n hn hQn hTrans).2
  intro i₁ hne₁ hi₁ hmem₁
  let fH2 : AdamsH3Idx → Option AdamsH2Idx := fun x =>
    match x with
    | .gh j i hne =>
        if h : j = j_max ∧ i ≠ j_max + 1 then
          some (.hh (min i j_max) (max i j_max) min_le_max (by have := h.1; omega))
        else none
    | _ => none
  have hfH2_inj : ∀ x₁ x₂ y, y ∈ fH2 x₁ → y ∈ fH2 x₂ → x₁ = x₂ := by
    intro x₁ x₂ y h1 h2
    cases x₁ <;> cases x₂ <;> simp only [fH2] at h1 h2
    all_goals try (simp at h1; done)
    all_goals try (simp at h2; done)
    rename_i j₁ i₁' hne₁' j₂ i₂' hne₂'
    by_cases c1 : j₁ = j_max ∧ i₁' ≠ j_max + 1
    · by_cases c2 : j₂ = j_max ∧ i₂' ≠ j_max + 1
      · rw [dif_pos c1] at h1; rw [dif_pos c2] at h2
        rw [Option.mem_def] at h1 h2
        have heq' := h1.trans h2.symm
        simp only [Option.some.injEq, AdamsH2Idx.hh.injEq] at heq'
        have hi_eq : i₁' = i₂' := by omega
        have hj_eq : j₁ = j₂ := c1.1.trans c2.1.symm
        subst hj_eq; subst hi_eq; rfl
      · rw [dif_neg c2] at h2; simp at h2
    · rw [dif_neg c1] at h1; simp at h1
  let sH2 : Finset AdamsH2Idx := s.filterMap fH2 hfH2_inj
  have hsH2_ne : sH2.Nonempty := by
    refine ⟨.hh (min i₁ j_max) (max i₁ j_max) min_le_max (by omega), ?_⟩
    rw [Finset.mem_filterMap]
    exact ⟨.gh j_max i₁ hne₁, hmem₁, by simp [fH2, hi₁]⟩
  have hred : ∃ u ∈ subCobar1 (n + 1),
      (∑ x ∈ s, match x with
        | .gh j i _ =>
            (if j_max + 1 = j + 1 then hPairCocycle i j else 0) +
            (if j_max + 1 = j then hPairCocycle i (n + 1 + j) else 0)
        | _ => 0) +
      (∑ x ∈ s, match fH2 x with
        | some y => adamsH2Cocycle (n + 1) y
        | none => 0) = cobarDiff 1 u := by
    apply coboundary_of_sum_add_mem
    intro x hx
    cases x with
    | f i => exact absurd hx (hnoF i)
    | triple t => exact ⟨0, Submodule.zero_mem _, by simp [fH2]⟩
    | gh j i hne =>
      dsimp only [fH2]
      have hle := hj_le j i hne hx
      rw [if_neg (by omega : j_max + 1 ≠ j), add_zero]
      by_cases hjeq : j = j_max
      · subst hjeq
        rw [if_pos rfl]
        by_cases hi : i = j + 1
        · subst hi
          rw [dif_neg (by intro h; exact h.2 rfl), add_zero]
          exact hPairCocycle_adj_coboundary hn hRel (j + 1) j (Or.inr rfl)
        · rw [dif_pos ⟨rfl, hi⟩]
          exact hPairCocycle_to_hh (n := n) i j (by omega) (by omega)
      · rw [if_neg (by omega), dif_neg (by intro h; exact hjeq h.1)]
        exact ⟨0, Submodule.zero_mem _, by simp⟩
  rcases hred with ⟨u1, hu1, hred_eq⟩
  have hfm : ∑ y ∈ sH2, adamsH2Cocycle (n + 1) y =
      ∑ x ∈ s, match fH2 x with | some y => adamsH2Cocycle (n + 1) y | none => 0 := by
    rw [sum_filterMap_eq]
    apply Finset.sum_congr rfl
    intro x _
    cases fH2 x <;> rfl
  rw [hpi (j_max + 1), ← hfm] at hred_eq
  have hcob : ∑ y ∈ sH2, adamsH2Cocycle (n + 1) y = cobarDiff 1 (psiSym n (j_max + 1) w + u1) := by
    rw [map_add, ← hred_eq]
    calc ∑ y ∈ sH2, adamsH2Cocycle (n + 1) y
        = (cobarDiff 1 (psiSym n (j_max + 1) w) + cobarDiff 1 (psiSym n (j_max + 1) w)) +
            ∑ y ∈ sH2, adamsH2Cocycle (n + 1) y := by rw [add_self_zmod2, zero_add]
      _ = cobarDiff 1 (psiSym n (j_max + 1) w) +
            (cobarDiff 1 (psiSym n (j_max + 1) w) + ∑ y ∈ sH2, adamsH2Cocycle (n + 1) y) := by abel
  exact hH2Indep sH2 hsH2_ne
    ⟨psiSym n (j_max + 1) w + u1, Submodule.add_mem _ (psiSym_mem_subCobar1 hw) hu1, hcob.symm⟩

private lemma step_h3_no_gh_ge2 {n : ℕ} (hn2 : 2 ≤ n)
    (hQn : AdamsQnInvariant n) (hTrans : AdamsTransgressiveCocycles) (hRel : AdamsQnRelations)
    (s : Finset AdamsH3Idx) (w : CobarTerm 2) (hw : w ∈ subCobar2 (n + 1))
    (hnoF : ∀ i : ℕ, AdamsH3Idx.f i ∉ s)
    (hpi : ∀ k : ℕ,
      (∑ x ∈ s, match x with
        | .gh j i _ =>
            (if k = j + 1 then hPairCocycle i j else 0) +
            (if k = j then hPairCocycle i (n + 1 + j) else 0)
        | _ => 0) = cobarDiff 1 (psiSym n k w)) :
    ∀ j₀ i₀ : ℕ, ∀ hne₀ : j₀ ≠ i₀ + 1, AdamsH3Idx.gh j₀ i₀ hne₀ ∉ s := by
  classical
  have hn : 1 ≤ n := by omega
  have hH2Indep := (H1H2Indep.step_h1_h2_indep n hn hQn hTrans).2
  intro j₀ i₀ hne₀ hmem₀
  let T : Finset ℕ := s.biUnion (fun x => match x with
    | .gh j _ _ => {j}
    | _ => ∅)
  have hTne : T.Nonempty := ⟨j₀, Finset.mem_biUnion.mpr ⟨.gh j₀ i₀ hne₀, hmem₀, Finset.mem_singleton_self _⟩⟩
  let j_max := T.max' hTne
  have hj_max_mem : j_max ∈ T := Finset.max'_mem T hTne
  have hj_le : ∀ j i hne, AdamsH3Idx.gh j i hne ∈ s → j ≤ j_max := by
    intro j i hne hmem
    apply Finset.le_max' T j
    exact Finset.mem_biUnion.mpr ⟨.gh j i hne, hmem, Finset.mem_singleton_self _⟩
  have hno_other := step_h3_no_gh_ge2_other hn hQn hTrans hRel s w hw hnoF hpi j_max hj_le
  have hmax_gh_mem : AdamsH3Idx.gh j_max (j_max + 1) (by omega) ∈ s := by
    rw [Finset.mem_biUnion] at hj_max_mem
    rcases hj_max_mem with ⟨x, hx, hxm⟩
    cases x with
    | f _ => simp at hxm
    | triple _ => simp at hxm
    | gh j i hne =>
      dsimp only at hxm
      simp only [Finset.mem_singleton] at hxm
      have hjeq : j = j_max := hxm.symm
      subst hjeq
      by_cases hi : i = j_max + 1
      · subst hi; exact hx
      · exact absurd hx (hno_other i hne hi)
  let fH2 : AdamsH3Idx → Option AdamsH2Idx := fun x =>
    match x with
    | .gh j i hne =>
        if h1 : j = j_max ∧ i = j_max + 1 then
          some (.hh (j_max + 1) (n + 1 + j_max) (by omega) (by omega))
        else if h2 : j + 1 = j_max ∧ i ≠ j + 1 then
          some (.hh (min i j) (max i j) min_le_max (by omega))
        else none
    | _ => none
  have hfH2_inj : ∀ x₁ x₂ y, y ∈ fH2 x₁ → y ∈ fH2 x₂ → x₁ = x₂ := by
    intro x₁ x₂ y h1 h2
    cases x₁ <;> cases x₂ <;> simp only [fH2] at h1 h2
    all_goals try (simp at h1; done)
    all_goals try (simp at h2; done)
    rename_i j₁ i₁ hne₁ j₂ i₂ hne₂
    by_cases c1 : j₁ = j_max ∧ i₁ = j_max + 1
    · by_cases c2 : j₂ = j_max ∧ i₂ = j_max + 1
      · rcases c1 with ⟨rfl, rfl⟩; rcases c2 with ⟨rfl, rfl⟩; rfl
      · rw [dif_pos c1] at h1; rw [dif_neg c2] at h2
        by_cases d2 : j₂ + 1 = j_max ∧ i₂ ≠ j₂ + 1
        · rw [dif_pos d2] at h2
          rw [Option.mem_def] at h1 h2
          have heq' := h1.trans h2.symm
          simp only [Option.some.injEq, AdamsH2Idx.hh.injEq] at heq'
          omega
        · rw [dif_neg d2] at h2; simp at h2
    · by_cases c2 : j₂ = j_max ∧ i₂ = j_max + 1
      · rw [dif_neg c1] at h1; rw [dif_pos c2] at h2
        by_cases d1 : j₁ + 1 = j_max ∧ i₁ ≠ j₁ + 1
        · rw [dif_pos d1] at h1
          rw [Option.mem_def] at h1 h2
          have heq' := h1.trans h2.symm
          simp only [Option.some.injEq, AdamsH2Idx.hh.injEq] at heq'
          omega
        · rw [dif_neg d1] at h1; simp at h1
      · rw [dif_neg c1] at h1; rw [dif_neg c2] at h2
        by_cases d1 : j₁ + 1 = j_max ∧ i₁ ≠ j₁ + 1
        · by_cases d2 : j₂ + 1 = j_max ∧ i₂ ≠ j₂ + 1
          · rw [dif_pos d1] at h1; rw [dif_pos d2] at h2
            rw [Option.mem_def] at h1 h2
            have heq' := h1.trans h2.symm
            simp only [Option.some.injEq, AdamsH2Idx.hh.injEq] at heq'
            have hj_eq : j₁ = j₂ := by omega
            subst hj_eq
            have hi_eq : i₁ = i₂ := by omega
            subst hi_eq; rfl
          · rw [dif_neg d2] at h2; simp at h2
        · rw [dif_neg d1] at h1; simp at h1
  let sH2 : Finset AdamsH2Idx := s.filterMap fH2 hfH2_inj
  have hsH2_ne : sH2.Nonempty := by
    refine ⟨.hh (j_max + 1) (n + 1 + j_max) (by omega) (by omega), ?_⟩
    rw [Finset.mem_filterMap]
    exact ⟨.gh j_max (j_max + 1) (by omega), hmax_gh_mem, by simp [fH2]⟩
  have hred : ∃ u ∈ subCobar1 (n + 1),
      (∑ x ∈ s, match x with
        | .gh j i _ =>
            (if j_max = j + 1 then hPairCocycle i j else 0) +
            (if j_max = j then hPairCocycle i (n + 1 + j) else 0)
        | _ => 0) +
      (∑ x ∈ s, match fH2 x with
        | some y => adamsH2Cocycle (n + 1) y
        | none => 0) = cobarDiff 1 u := by
    apply coboundary_of_sum_add_mem
    intro x hx
    cases x with
    | f i => exact absurd hx (hnoF i)
    | triple t => exact ⟨0, Submodule.zero_mem _, by simp [fH2]⟩
    | gh j i hne =>
      dsimp only [fH2]
      by_cases hj : j = j_max
      · subst hj
        have hi : i = j_max + 1 := by
          by_contra hni; exact hno_other i hne hni hx
        subst hi
        rw [if_neg (by omega), zero_add, if_pos rfl, dif_pos ⟨rfl, rfl⟩]
        refine ⟨0, Submodule.zero_mem _, ?_⟩
        rw [map_zero]
        exact add_self_zmod2 _
      · rw [if_neg (Ne.symm hj), add_zero]
        by_cases hj1 : j + 1 = j_max
        · rw [if_pos hj1.symm]
          by_cases hi : i = j + 1
          · subst hi
            rw [dif_neg (by intro h; exact hj h.1), dif_neg (by intro h; exact h.2 rfl), add_zero]
            exact hPairCocycle_adj_coboundary hn hRel (j + 1) j (Or.inr rfl)
          · rw [dif_neg (by intro h; exact hj h.1), dif_pos ⟨hj1, hi⟩]
            exact hPairCocycle_to_hh (n := n) i j (by omega) (by omega)
        · rw [if_neg (by omega), dif_neg (by intro h; exact hj h.1),
            dif_neg (by intro h; exact hj1 h.1)]
          exact ⟨0, Submodule.zero_mem _, by simp⟩
  rcases hred with ⟨u1, hu1, hred_eq⟩
  have hfm : ∑ y ∈ sH2, adamsH2Cocycle (n + 1) y =
      ∑ x ∈ s, match fH2 x with | some y => adamsH2Cocycle (n + 1) y | none => 0 := by
    rw [sum_filterMap_eq]
    apply Finset.sum_congr rfl
    intro x _
    cases fH2 x <;> rfl
  rw [hpi j_max, ← hfm] at hred_eq
  have hcob : ∑ y ∈ sH2, adamsH2Cocycle (n + 1) y = cobarDiff 1 (psiSym n j_max w + u1) := by
    rw [map_add, ← hred_eq]
    calc ∑ y ∈ sH2, adamsH2Cocycle (n + 1) y
        = (cobarDiff 1 (psiSym n j_max w) + cobarDiff 1 (psiSym n j_max w)) +
            ∑ y ∈ sH2, adamsH2Cocycle (n + 1) y := by rw [add_self_zmod2, zero_add]
      _ = cobarDiff 1 (psiSym n j_max w) +
            (cobarDiff 1 (psiSym n j_max w) + ∑ y ∈ sH2, adamsH2Cocycle (n + 1) y) := by abel
  exact hH2Indep sH2 hsH2_ne
    ⟨psiSym n j_max w + u1, Submodule.add_mem _ (psiSym_mem_subCobar1 hw) hu1, hcob.symm⟩

/-- Stage 2 (`E₂^{1,2}`): once all `.f i` terms are absent from `s`, no `.gh j i hne`
with `2 ≤ n ∨ i ≠ j + 1` can appear in a coboundary relation in `subCobar2 (n + 1)`. -/
theorem step_h3_no_gh_surviving :
    ∀ n : ℕ, 1 ≤ n →
      AdamsQnInvariant n → AdamsTransgressiveCocycles → AdamsQnRelations →
      ∀ s : Finset AdamsH3Idx, ∀ w ∈ subCobar2 (n + 1),
        (∀ i : ℕ, AdamsH3Idx.f i ∉ s) →
        ∑ x ∈ s, adamsH3Cocycle (n + 1) x = cobarDiff 2 w →
        ∀ j i : ℕ, ∀ hne : j ≠ i + 1,
          (2 ≤ n ∨ i ≠ j + 1) →
          AdamsH3Idx.gh j i hne ∉ s := by
  intro n hn hQn hTrans hRel s w hw hnoF heq
  have hpi : ∀ k : ℕ,
      (∑ x ∈ s, match x with
        | .gh j i _ =>
            (if k = j + 1 then hPairCocycle i j else 0) +
            (if k = j then hPairCocycle i (n + 1 + j) else 0)
        | _ => 0) = cobarDiff 1 (psiSym n k w) := by
    intro k
    have h1 := congrArg (piSym n k) heq
    rw [map_sum, piSym_cobarDiff2 hw] at h1
    rw [← h1]
    apply Finset.sum_congr rfl
    intro x hx
    cases x with
    | f i => exact absurd hx (hnoF i)
    | gh j i hne => exact (piSym_gHCocycle hn k j i).symm
    | triple t => exact (piSym_hTripleCocycle hn k t.1.1 t.1.2.1 t.1.2.2).symm
  rcases eq_or_lt_of_le hn with rfl | hn2
  · intro j₀ i₀ hne₀ hcond
    exact step_h3_no_gh_n1 hQn hTrans hRel s w hw hnoF hpi j₀ i₀ hne₀ (by omega)
  · intro j₀ i₀ hne₀ _
    exact step_h3_no_gh_ge2 (by omega) hQn hTrans hRel s w hw hnoF hpi j₀ i₀ hne₀

end HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep.NoGH
