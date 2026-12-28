import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Specs.SubCobarStepQn
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Stage 1 (`E₂^{2,1}`) of `M2E5C5`: Eliminating `f_{n+1, i}`

Defines the scalar linear functional `phiSym n i : CobarTerm 3 →ₗ[ZMod 2] ZMod 2` given on pure
tensors `[a | b | c]` by
`α_{i+1}(a) α_{i+1}(b) β_{i+1}(c) + α_{i+1}(a) β_{i+1}(b) α_{i+1}(c) + β_{i+1}(a) α_{i+1}(b) α_{i+1}(c)`,
where `α_k` extracts the coefficient of `ξ_{n+1}^{2^k}` and `β_m` extracts the coefficient of
`ξ₁^{2^m}`.

We prove:
1. `phiSym n i (cobarDiff 2 w) = 0` for all `w ∈ subCobar2 (n + 1)` (`1 ≤ n`).
2. `phiSym n i (hTripleCocycle a b c) = 0` and `phiSym n i (gHCocycle (n + 1) j a) = 0`.
3. `phiSym n i (fCocycle (n + 1) j) = if j = i then 1 else 0`.

Hence no `AdamsH3Idx.f i` can appear in any coboundary relation in `subCobar2 (n + 1)`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep.NoF

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams

private abbrev Poly2 := Polynomial (ZMod 2)
private abbrev Poly2Sq := Poly2 ⊗[ZMod 2] Poly2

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

private lemma choose_two_mul_self_zmod2 (m : ℕ) (hm : 1 ≤ m) :
    (Nat.choose (2 * m) m : ZMod 2) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  have hsymm : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1)]
    congr 1; omega
  have hrec : Nat.choose (2 * (k + 1)) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
    rw [h1, Nat.choose_succ_succ, hsymm, two_mul]
    ring
  rw [hrec, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]

/-- Tensor product of two `ZMod 2`-linear functionals `f : M →ₗ ZMod 2`, `g : N →ₗ ZMod 2`. -/
private noncomputable def mulLift {M N : Type*}
    [AddCommGroup M] [Module (ZMod 2) M] [AddCommGroup N] [Module (ZMod 2) N]
    (f : M →ₗ[ZMod 2] ZMod 2) (g : N →ₗ[ZMod 2] ZMod 2) :
    M ⊗[ZMod 2] N →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
    (fun x y => f x * g y)
    (fun x₁ x₂ y => by dsimp only; rw [map_add, add_mul])
    (fun r x y => by dsimp only; rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
    (fun x y₁ y₂ => by dsimp only; rw [map_add, mul_add])
    (fun r x y => by dsimp only; rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]))

private lemma mulLift_tmul {M N : Type*}
    [AddCommGroup M] [Module (ZMod 2) M] [AddCommGroup N] [Module (ZMod 2) N]
    (f : M →ₗ[ZMod 2] ZMod 2) (g : N →ₗ[ZMod 2] ZMod 2) (x : M) (y : N) :
    mulLift f g (x ⊗ₜ[ZMod 2] y) = f x * g y := by
  erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]

/-! ### Coordinate projections `projVar` and algebra maps `mapNN`, `mapL`, `mapR` -/

private noncomputable def projVar (r : ℕ+) : MilnorDual →ₐ[ZMod 2] Poly2 :=
  MvPolynomial.aeval (fun j : ℕ+ => if j = r then (Polynomial.X : Poly2) else 0)

private lemma projVar_xi_eq (r : ℕ+) : projVar r (xi r.1) = Polynomial.X := by
  rw [xi_pos r.2, projVar, MvPolynomial.aeval_X]
  simp

private lemma projVar_xi_ne {r : ℕ+} {j : ℕ} (hj : j ≠ r.1) (hj1 : 1 ≤ j := by omega) :
    projVar r (xi j) = 0 := by
  rw [xi_pos (by omega), projVar, MvPolynomial.aeval_X]
  have hne : (⟨j, by omega⟩ : ℕ+) ≠ r := by
    intro h; exact hj (congrArg Subtype.val h)
  simp [hne]

private lemma projVar_xi_zero (r : ℕ+) : projVar r (xi 0) = 1 := by
  rw [xi_zero, map_one]

private noncomputable def coordVar (r : ℕ+) (d : ℕ) : milnorAugIdeal →ₗ[ZMod 2] ZMod 2 :=
  (Polynomial.lcoeff (ZMod 2) d).comp ((projVar r).toLinearMap.comp milnorAugIdeal.subtype)

private noncomputable def alpha (n k : ℕ) : milnorAugIdeal →ₗ[ZMod 2] ZMod 2 :=
  coordVar ⟨n + 1, Nat.succ_pos n⟩ (2 ^ k)

private noncomputable def beta (m : ℕ) : milnorAugIdeal →ₗ[ZMod 2] ZMod 2 :=
  coordVar ⟨1, Nat.one_pos⟩ (2 ^ m)

private noncomputable def polyPairCoeff (a b : ℕ) : Poly2Sq →ₗ[ZMod 2] ZMod 2 :=
  mulLift (Polynomial.lcoeff (ZMod 2) a) (Polynomial.lcoeff (ZMod 2) b)

private lemma polyPairCoeff_tmul (a b : ℕ) (p q : Poly2) :
    polyPairCoeff a b (p ⊗ₜ[ZMod 2] q) = Polynomial.coeff p a * Polynomial.coeff q b :=
  mulLift_tmul (Polynomial.lcoeff (ZMod 2) a) (Polynomial.lcoeff (ZMod 2) b) p q

private lemma pair_milnorBarComul (r₁ r₂ : ℕ+) {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (u : milnorAugIdeal) :
    mulLift (coordVar r₁ d₁) (coordVar r₂ d₂) (milnorBarComul u) =
      polyPairCoeff d₁ d₂
        ((Algebra.TensorProduct.map (projVar r₁) (projVar r₂)) (milnorComul u.1)) := by
  have hcoeff_aug : ∀ (r : ℕ+) (d : ℕ), 1 ≤ d → ∀ p : MilnorDual,
      coordVar r d (augProj p) = Polynomial.coeff (projVar r p) d := by
    intro r d hd p
    change Polynomial.coeff (projVar r (p - algebraMap (ZMod 2) MilnorDual (milnorCounit p))) d = _
    rw [map_sub, AlgHom.commutes, Polynomial.algebraMap_eq, Polynomial.coeff_sub,
      Polynomial.coeff_C, if_neg (by omega : d ≠ 0), sub_zero]
  change mulLift (coordVar r₁ d₁) (coordVar r₂ d₂)
      ((TensorProduct.map augProj augProj) (milnorComul u.1)) = _
  generalize milnorComul u.1 = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul p q =>
    rw [TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, mulLift_tmul, polyPairCoeff_tmul,
      hcoeff_aug r₁ d₁ hd₁ p, hcoeff_aug r₂ d₂ hd₂ q]
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]

private noncomputable def mapNN (n : ℕ) : MilnorDual →ₐ[ZMod 2] Poly2Sq :=
  (Algebra.TensorProduct.map (projVar ⟨n + 1, Nat.succ_pos n⟩)
    (projVar ⟨n + 1, Nat.succ_pos n⟩)).comp milnorComul

private noncomputable def mapL (n : ℕ) : MilnorDual →ₐ[ZMod 2] Poly2Sq :=
  (Algebra.TensorProduct.map (projVar ⟨n + 1, Nat.succ_pos n⟩)
    (projVar ⟨1, Nat.one_pos⟩)).comp milnorComul

private noncomputable def mapR (n : ℕ) : MilnorDual →ₐ[ZMod 2] Poly2Sq :=
  (Algebra.TensorProduct.map (projVar ⟨1, Nat.one_pos⟩)
    (projVar ⟨n + 1, Nat.succ_pos n⟩)).comp milnorComul

private lemma milnorComul_xi_pos {m : ℕ} (hm : 1 ≤ m) :
    milnorComul (xi m) =
      ∑ r ∈ Finset.range (m + 1), (xi (m - r) ^ (2 ^ r)) ⊗ₜ[ZMod 2] xi r := by
  rw [xi_pos (by omega), milnorComul, MvPolynomial.aeval_X]
  rfl

private lemma mapNN_xi_le {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    mapNN n (xi m) = 0 := by
  rw [mapNN, AlgHom.comp_apply, milnorComul_xi_pos hm1, map_sum]
  apply Finset.sum_eq_zero
  intro r hr
  rw [Finset.mem_range] at hr
  rw [Algebra.TensorProduct.map_tmul]
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [map_pow, projVar_xi_ne (by omega : m - 0 ≠ n + 1), zero_pow (pow_ne_zero _ (by decide)),
      TensorProduct.zero_tmul]
  · rw [projVar_xi_ne (by omega : r ≠ n + 1), TensorProduct.tmul_zero]

private lemma mapNN_xi_succ (n : ℕ) :
    mapNN n (xi (n + 1)) = (Polynomial.X : Poly2) ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (Polynomial.X : Poly2) := by
  rw [mapNN, AlgHom.comp_apply, milnorComul_xi_pos (Nat.succ_pos n), map_sum]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∑ k ∈ Finset.range n,
      Algebra.TensorProduct.map (projVar ⟨n + 1, Nat.succ_pos n⟩) (projVar ⟨n + 1, Nat.succ_pos n⟩)
        ((xi (n + 1 - (k + 1)) ^ (2 ^ (k + 1))) ⊗ₜ[ZMod 2] xi (k + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Algebra.TensorProduct.map_tmul, projVar_xi_ne (by omega : k + 1 ≠ n + 1),
      TensorProduct.tmul_zero]
  rw [hmid, zero_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
  rw [Nat.sub_zero, pow_zero, pow_one, projVar_xi_eq ⟨n + 1, Nat.succ_pos n⟩, projVar_xi_zero,
    Nat.sub_self, map_pow, projVar_xi_zero, one_pow]

private lemma mapNN_xi_succ2 {n : ℕ} (hn : 1 ≤ n) :
    mapNN n (xi (n + 2)) = 0 := by
  rw [mapNN, AlgHom.comp_apply, milnorComul_xi_pos (by omega), map_sum]
  apply Finset.sum_eq_zero
  intro r hr
  rw [Finset.mem_range] at hr
  rw [Algebra.TensorProduct.map_tmul]
  rcases eq_or_ne r (n + 1) with rfl | hrne
  · rw [show n + 2 - (n + 1) = 1 by omega, map_pow, projVar_xi_ne (by omega : 1 ≠ n + 1),
      zero_pow (pow_ne_zero _ (by decide)), TensorProduct.zero_tmul]
  · rcases eq_or_ne r 0 with rfl | hr0
    · rw [map_pow, projVar_xi_ne (by omega : n + 2 - 0 ≠ n + 1),
        zero_pow (pow_ne_zero _ (by decide)), TensorProduct.zero_tmul]
    · rw [projVar_xi_ne (by omega : r ≠ n + 1), TensorProduct.tmul_zero]

private lemma mapL_xi_one {n : ℕ} (hn : 1 ≤ n) :
    mapL n (xi 1) = 1 ⊗ₜ[ZMod 2] (Polynomial.X : Poly2) := by
  rw [mapL, AlgHom.comp_apply, milnorComul_xi_one, map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    projVar_xi_ne (by omega : 1 ≠ n + 1), map_one, map_one,
    projVar_xi_eq ⟨1, Nat.one_pos⟩, TensorProduct.zero_tmul, zero_add]

private lemma mapR_xi_one {n : ℕ} (hn : 1 ≤ n) :
    mapR n (xi 1) = (Polynomial.X : Poly2) ⊗ₜ[ZMod 2] 1 := by
  rw [mapR, AlgHom.comp_apply, milnorComul_xi_one, map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    projVar_xi_eq ⟨1, Nat.one_pos⟩, map_one, map_one,
    projVar_xi_ne (by omega : 1 ≠ n + 1), TensorProduct.tmul_zero, add_zero]

private lemma mapL_xi_mid {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    mapL n (xi m) = 0 := by
  rw [mapL, AlgHom.comp_apply, milnorComul_xi_pos (by omega), map_sum]
  apply Finset.sum_eq_zero
  intro r hr
  rw [Finset.mem_range] at hr
  rw [Algebra.TensorProduct.map_tmul]
  rcases eq_or_ne r m with rfl | hrm
  · rw [projVar_xi_ne (by omega : r ≠ 1), TensorProduct.tmul_zero]
  · rw [map_pow, projVar_xi_ne (by omega : m - r ≠ n + 1),
      zero_pow (pow_ne_zero _ (by decide)), TensorProduct.zero_tmul]

private lemma mapR_xi_mid {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    mapR n (xi m) = 0 := by
  rw [mapR, AlgHom.comp_apply, milnorComul_xi_pos (by omega), map_sum]
  apply Finset.sum_eq_zero
  intro r hr
  rw [Finset.mem_range] at hr
  rw [Algebra.TensorProduct.map_tmul]
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [map_pow, projVar_xi_ne (by omega : m - 0 ≠ 1),
      zero_pow (pow_ne_zero _ (by decide)), TensorProduct.zero_tmul]
  · rw [projVar_xi_ne (by omega : r ≠ n + 1), TensorProduct.tmul_zero]

private lemma mapL_xi_succ {n : ℕ} (hn : 1 ≤ n) :
    mapL n (xi (n + 1)) = (Polynomial.X : Poly2) ⊗ₜ[ZMod 2] 1 := by
  rw [mapL, AlgHom.comp_apply, milnorComul_xi_pos (Nat.succ_pos n), map_sum]
  rw [Finset.sum_eq_single 0]
  · rw [Algebra.TensorProduct.map_tmul, Nat.sub_zero, pow_zero, pow_one,
      projVar_xi_eq ⟨n + 1, Nat.succ_pos n⟩, projVar_xi_zero]
  · intro r hr hr0
    rw [Finset.mem_range] at hr
    rw [Algebra.TensorProduct.map_tmul]
    rcases eq_or_ne r (n + 1) with rfl | hrn
    · rw [projVar_xi_ne (by omega : n + 1 ≠ 1), TensorProduct.tmul_zero]
    · rw [map_pow, projVar_xi_ne (by omega : n + 1 - r ≠ n + 1),
        zero_pow (pow_ne_zero _ (by decide)), TensorProduct.zero_tmul]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos _))

private lemma mapR_xi_succ {n : ℕ} (hn : 1 ≤ n) :
    mapR n (xi (n + 1)) = 1 ⊗ₜ[ZMod 2] (Polynomial.X : Poly2) := by
  rw [mapR, AlgHom.comp_apply, milnorComul_xi_pos (Nat.succ_pos n), map_sum]
  rw [Finset.sum_eq_single (n + 1)]
  · rw [Algebra.TensorProduct.map_tmul, Nat.sub_self, map_pow, projVar_xi_zero, one_pow,
      projVar_xi_eq ⟨n + 1, Nat.succ_pos n⟩]
  · intro r hr hrn
    rw [Finset.mem_range] at hr
    rw [Algebra.TensorProduct.map_tmul]
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [map_pow, projVar_xi_ne (by omega : n + 1 - 0 ≠ 1),
        zero_pow (pow_ne_zero _ (by decide)), TensorProduct.zero_tmul]
    · rw [projVar_xi_ne (by omega : r ≠ n + 1), TensorProduct.tmul_zero]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.lt_succ_self _))

private lemma mapL_xi_succ2 {n : ℕ} (hn : 1 ≤ n) :
    mapL n (xi (n + 2)) = (Polynomial.X ^ 2 : Poly2) ⊗ₜ[ZMod 2] (Polynomial.X : Poly2) := by
  rw [mapL, AlgHom.comp_apply, milnorComul_xi_pos (by omega), map_sum]
  rw [Finset.sum_eq_single 1]
  · rw [Algebra.TensorProduct.map_tmul, show n + 2 - 1 = n + 1 by omega, pow_one, map_pow,
      projVar_xi_eq ⟨n + 1, Nat.succ_pos n⟩, projVar_xi_eq ⟨1, Nat.one_pos⟩]
  · intro r hr hr1
    rw [Finset.mem_range] at hr
    rw [Algebra.TensorProduct.map_tmul]
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [map_pow, projVar_xi_ne (by omega : n + 2 - 0 ≠ n + 1),
        zero_pow (pow_ne_zero _ (by decide)), TensorProduct.zero_tmul]
    · rw [projVar_xi_ne (by omega : r ≠ 1), TensorProduct.tmul_zero]
  · intro h1; exfalso; exact h1 (Finset.mem_range.mpr (by omega))

private lemma mapR_xi_succ2 {n : ℕ} (hn : 1 ≤ n) :
    mapR n (xi (n + 2)) = (Polynomial.X ^ (2 ^ (n + 1)) : Poly2) ⊗ₜ[ZMod 2] (Polynomial.X : Poly2) := by
  rw [mapR, AlgHom.comp_apply, milnorComul_xi_pos (by omega), map_sum]
  rw [Finset.sum_eq_single (n + 1)]
  · rw [Algebra.TensorProduct.map_tmul, show n + 2 - (n + 1) = 1 by omega, map_pow,
      projVar_xi_eq ⟨1, Nat.one_pos⟩, projVar_xi_eq ⟨n + 1, Nat.succ_pos n⟩]
  · intro r hr hrn
    rw [Finset.mem_range] at hr
    rw [Algebra.TensorProduct.map_tmul]
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [map_pow, projVar_xi_ne (by omega : n + 2 - 0 ≠ 1),
        zero_pow (pow_ne_zero _ (by decide)), TensorProduct.zero_tmul]
    · rw [projVar_xi_ne (by omega : r ≠ n + 1), TensorProduct.tmul_zero]
  · intro hn1; exfalso; exact hn1 (Finset.mem_range.mpr (by omega))

/-! ### Vanishing of `fnA` and `fnB` on `milnorSubalg (n + 1)` -/

private noncomputable def fnA (n k : ℕ) (u : MilnorDual) : ZMod 2 :=
  polyPairCoeff (2 ^ k) (2 ^ k) (mapNN n u)

private noncomputable def fnB (n k m : ℕ) (u : MilnorDual) : ZMod 2 :=
  polyPairCoeff (2 ^ k) (2 ^ m) (mapL n u) + polyPairCoeff (2 ^ m) (2 ^ k) (mapR n u)

private lemma mapNN_eq_polyComul {n : ℕ} {u : MilnorDual} (hu : u ∈ milnorSubalg (n + 1)) :
    mapNN n u =
      Polynomial.aeval ((Polynomial.X : Poly2) ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (Polynomial.X : Poly2))
        (projVar ⟨n + 1, Nat.succ_pos n⟩ u) := by
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨m, hm1, hmn, rfl⟩
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rw [mapNN_xi_succ n, projVar_xi_eq ⟨n + 1, Nat.succ_pos n⟩, Polynomial.aeval_X]
    · rw [mapNN_xi_le hm1 (by omega), projVar_xi_ne (by omega : m ≠ n + 1), map_zero]
  | algebraMap r =>
    simp [AlgHom.commutes]
  | add x y _ _ ihx ihy =>
    rw [map_add, map_add, map_add, ihx, ihy]
  | mul x y _ _ ihx ihy =>
    rw [map_mul, map_mul, map_mul, ihx, ihy]

private lemma fnA_eq_zero_of_mem {n k : ℕ} {u : MilnorDual} (hu : u ∈ milnorSubalg (n + 1)) :
    fnA n k u = 0 := by
  rw [fnA, mapNN_eq_polyComul hu]
  generalize projVar ⟨n + 1, Nat.succ_pos n⟩ u = p
  induction p using Polynomial.induction_on' with
  | h_add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, add_zero]
  | h_monomial d c =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, map_smul]
    have hpow : polyPairCoeff (2 ^ k) (2 ^ k)
        (((Polynomial.X : Poly2) ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (Polynomial.X : Poly2)) ^ d) = 0 := by
      rw [add_pow, map_sum]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        show (d.choose j : Poly2Sq) = (d.choose j : ZMod 2) • (1 : Poly2Sq) by
          rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one],
        mul_smul_comm, mul_one, map_smul, polyPairCoeff_tmul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X_pow, smul_eq_mul]
      by_cases h1 : 2 ^ k = j
      · by_cases h2 : 2 ^ k = d - j
        · have hd : d = 2 * 2 ^ k := by omega
          rw [hd, ← h1, choose_two_mul_self_zmod2 (2 ^ k) Nat.one_le_two_pow, zero_mul]
        · rw [if_neg h2, mul_zero, mul_zero]
      · rw [if_neg h1, zero_mul, mul_zero]
    rw [hpow, smul_zero]

private lemma mapR_eq_comm_mapL {n : ℕ} (hn : 1 ≤ n) {u : MilnorDual}
    (hu : u ∈ milnorSubalg (n + 1)) :
    mapR n u = Algebra.TensorProduct.comm (ZMod 2) Poly2 Poly2 (mapL n u) := by
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨m, hm1, hmn, rfl⟩
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rw [mapR_xi_succ hn, mapL_xi_succ hn, Algebra.TensorProduct.comm_tmul]
    · rcases eq_or_lt_of_le hm1 with rfl | hm2
      · rw [mapR_xi_one hn, mapL_xi_one hn, Algebra.TensorProduct.comm_tmul]
      · rw [mapR_xi_mid (by omega) (by omega), mapL_xi_mid (by omega) (by omega), map_zero]
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgEquiv.commutes]
  | add x y _ _ ihx ihy =>
    rw [map_add, map_add, map_add, ihx, ihy]
  | mul x y _ _ ihx ihy =>
    rw [map_mul, map_mul, map_mul, ihx, ihy]

private lemma polyPairCoeff_comm (a b : ℕ) (t : Poly2Sq) :
    polyPairCoeff b a (Algebra.TensorProduct.comm (ZMod 2) Poly2 Poly2 t) =
      polyPairCoeff a b t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul p q =>
    rw [Algebra.TensorProduct.comm_tmul, polyPairCoeff_tmul, polyPairCoeff_tmul, mul_comm]
  | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private lemma fnB_eq_zero_of_mem {n k m : ℕ} (hn : 1 ≤ n) {u : MilnorDual}
    (hu : u ∈ milnorSubalg (n + 1)) :
    fnB n k m u = 0 := by
  rw [fnB, mapR_eq_comm_mapL hn hu, polyPairCoeff_comm, add_self_zmod2]

/-! ### The symmetric functional `phiSym` on `CobarTerm 3` -/

private noncomputable def tripleLift (f g h : milnorAugIdeal →ₗ[ZMod 2] ZMod 2) :
    CobarTerm 3 →ₗ[ZMod 2] ZMod 2 :=
  mulLift (mulLift (f.comp (TensorProduct.lid (ZMod 2) milnorAugIdeal).toLinearMap) g) h

private lemma tripleLift_tmul (f g h : milnorAugIdeal →ₗ[ZMod 2] ZMod 2)
    (x y z : milnorAugIdeal) :
    tripleLift f g h ((((1 : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y) ⊗ₜ[ZMod 2] z : CobarTerm 3) =
      f x * g y * h z := by
  rw [tripleLift, mulLift_tmul, mulLift_tmul]
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  erw [TensorProduct.lid_tmul, one_smul]

private noncomputable def phiSym (n i : ℕ) : CobarTerm 3 →ₗ[ZMod 2] ZMod 2 :=
  let a := alpha n (i + 1)
  let b := beta (i + 1)
  tripleLift a a b + tripleLift a b a + tripleLift b a a

private lemma phiSym_tmul (n i : ℕ) (x y z : milnorAugIdeal) :
    phiSym n i ((((1 : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y) ⊗ₜ[ZMod 2] z : CobarTerm 3) =
      alpha n (i + 1) x * alpha n (i + 1) y * beta (i + 1) z +
      alpha n (i + 1) x * beta (i + 1) y * alpha n (i + 1) z +
      beta (i + 1) x * alpha n (i + 1) y * alpha n (i + 1) z := by
  dsimp only [phiSym]
  rw [LinearMap.add_apply, LinearMap.add_apply, tripleLift_tmul, tripleLift_tmul, tripleLift_tmul]

private lemma phiSym_left_tmul (n i : ℕ) (v : milnorAugIdeal)
    (t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal) :
    phiSym n i
      ((((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] t)) : CobarTerm 2) ⊗ₜ[ZMod 2] v : CobarTerm 3) =
      mulLift (alpha n (i + 1)) (alpha n (i + 1)) t * beta (i + 1) v +
      (mulLift (alpha n (i + 1)) (beta (i + 1)) t +
       mulLift (beta (i + 1)) (alpha n (i + 1)) t) * alpha n (i + 1) v := by
  let assoc1 := (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
  change phiSym n i ((assoc1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] t)) ⊗ₜ[ZMod 2] v) = _
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [TensorProduct.tmul_zero, map_zero, TensorProduct.zero_tmul, map_zero,
      map_zero, map_zero, map_zero, zero_mul, add_zero, zero_mul, add_zero]
  | tmul x y =>
    have h1 : assoc1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] (x ⊗ₜ[ZMod 2] y)) =
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y :=
      TensorProduct.assoc_symm_tmul (1 : ZMod 2) x y
    rw [h1, phiSym_tmul, mulLift_tmul, mulLift_tmul, mulLift_tmul]
    ring
  | add t₁ t₂ ih₁ ih₂ =>
    rw [TensorProduct.tmul_add, map_add, TensorProduct.add_tmul, map_add, ih₁, ih₂,
      map_add, map_add, map_add]
    ring

private lemma phiSym_right_tmul (n i : ℕ) (u : milnorAugIdeal)
    (t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal) :
    phiSym n i
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] u : CobarTerm 1) ⊗ₜ[ZMod 2] t) : CobarTerm 3) =
      alpha n (i + 1) u *
        (mulLift (alpha n (i + 1)) (beta (i + 1)) t +
         mulLift (beta (i + 1)) (alpha n (i + 1)) t) +
      beta (i + 1) u * mulLift (alpha n (i + 1)) (alpha n (i + 1)) t := by
  let assoc2 := (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
  change phiSym n i (assoc2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] u : CobarTerm 1) ⊗ₜ[ZMod 2] t)) = _
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero, map_zero, map_zero,
      add_zero, mul_zero, mul_zero, add_zero]
  | tmul x y =>
    have h1 : assoc2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] u : CobarTerm 1) ⊗ₜ[ZMod 2] (x ⊗ₜ[ZMod 2] y)) =
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] u) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y :=
      TensorProduct.assoc_symm_tmul ((1 : ZMod 2) ⊗ₜ[ZMod 2] u : CobarTerm 1) x y
    rw [h1, phiSym_tmul, mulLift_tmul, mulLift_tmul, mulLift_tmul]
    ring
  | add t₁ t₂ ih₁ ih₂ =>
    rw [TensorProduct.tmul_add, map_add, map_add, ih₁, ih₂, map_add, map_add, map_add]
    ring

private lemma phiSym_cobarDiff2_tmul (n i : ℕ) (u v : milnorAugIdeal) :
    phiSym n i (cobarDiff 2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] u) ⊗ₜ[ZMod 2] v : CobarTerm 2)) =
      fnA n (i + 1) u.1 * beta (i + 1) v +
      fnB n (i + 1) (i + 1) u.1 * alpha n (i + 1) v +
      alpha n (i + 1) u * fnB n (i + 1) (i + 1) v.1 +
      beta (i + 1) u * fnA n (i + 1) v.1 := by
  have hd1 : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] u : CobarTerm 1) =
      (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul u) := by
    change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] u : CobarTerm 2) + _ = _
    rw [TensorProduct.zero_tmul, zero_add, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.id_apply]
    rfl
  change phiSym n i (((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] u : CobarTerm 1)) ⊗ₜ[ZMod 2] v : CobarTerm 3) +
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] u : CobarTerm 1) ⊗ₜ[ZMod 2] milnorBarComul v) : CobarTerm 3)) = _
  rw [hd1, map_add, phiSym_left_tmul, phiSym_right_tmul]
  have h1 := pair_milnorBarComul ⟨n + 1, Nat.succ_pos n⟩ ⟨n + 1, Nat.succ_pos n⟩
    (Nat.one_le_two_pow : 1 ≤ 2 ^ (i + 1)) (Nat.one_le_two_pow : 1 ≤ 2 ^ (i + 1))
  have h2 := pair_milnorBarComul ⟨n + 1, Nat.succ_pos n⟩ ⟨1, Nat.one_pos⟩
    (Nat.one_le_two_pow : 1 ≤ 2 ^ (i + 1)) (Nat.one_le_two_pow : 1 ≤ 2 ^ (i + 1))
  have h3 := pair_milnorBarComul ⟨1, Nat.one_pos⟩ ⟨n + 1, Nat.succ_pos n⟩
    (Nat.one_le_two_pow : 1 ≤ 2 ^ (i + 1)) (Nat.one_le_two_pow : 1 ≤ 2 ^ (i + 1))
  rw [alpha, beta, h1 u, h2 u, h3 u, h1 v, h2 v, h3 v]
  dsimp only [fnA, fnB, mapNN, mapL, mapR, AlgHom.comp_apply]
  ring

private lemma phiSym_cobarDiff2_subCobar2 {n i : ℕ} (hn : 1 ≤ n) {w : CobarTerm 2}
    (hw : w ∈ subCobar2 (n + 1)) :
    phiSym n i (cobarDiff 2 w) = 0 := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨u, v, hu, hv, rfl⟩
    rw [phiSym_cobarDiff2_tmul, fnA_eq_zero_of_mem hu, fnA_eq_zero_of_mem hv,
      fnB_eq_zero_of_mem hn hu, fnB_eq_zero_of_mem hn hv]
    simp
  | zero => simp only [map_zero]
  | add x y _ _ ihx ihy => rw [map_add, map_add, ihx, ihy, add_zero]
  | smul r x _ ih => rw [map_smul, map_smul, ih, smul_zero]

/-! ### Evaluation of `phiSym` on the `AdamsH3Idx` cocycles -/

private lemma alpha_xiOnePowTwo {n k j : ℕ} (hn : 1 ≤ n) :
    alpha n k (xiOnePowTwo j) = 0 := by
  change Polynomial.coeff (projVar ⟨n + 1, Nat.succ_pos n⟩ (xi 1 ^ (2 ^ j))) (2 ^ k) = 0
  rw [map_pow, projVar_xi_ne (by omega : 1 ≠ n + 1), zero_pow (pow_ne_zero _ (by decide)),
    Polynomial.coeff_zero]

private lemma alpha_xiSucc2PowTwo {n k j : ℕ} :
    alpha n k (xiSuccPowTwo (n + 1) j) = 0 := by
  change Polynomial.coeff (projVar ⟨n + 1, Nat.succ_pos n⟩ (xi (n + 2) ^ (2 ^ j))) (2 ^ k) = 0
  rw [map_pow, projVar_xi_ne (by omega : n + 2 ≠ n + 1), zero_pow (pow_ne_zero _ (by decide)),
    Polynomial.coeff_zero]

private lemma beta_xiSucc2PowTwo {n m j : ℕ} :
    beta m (xiSuccPowTwo (n + 1) j) = 0 := by
  change Polynomial.coeff (projVar ⟨1, Nat.one_pos⟩ (xi (n + 2) ^ (2 ^ j))) (2 ^ m) = 0
  rw [map_pow, projVar_xi_ne (by omega : n + 2 ≠ 1), zero_pow (pow_ne_zero _ (by decide)),
    Polynomial.coeff_zero]

private lemma phiSym_hTripleCocycle {n i a b c : ℕ} (hn : 1 ≤ n) :
    phiSym n i (hTripleCocycle a b c) = 0 := by
  rw [hTripleCocycle, phiSym_tmul, alpha_xiOnePowTwo hn, alpha_xiOnePowTwo hn,
    alpha_xiOnePowTwo hn]
  simp

private lemma cobarMul_two_one_apply (x : CobarTerm 2) (a : milnorAugIdeal) :
    cobarMul 2 1 x ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) =
      (x ⊗ₜ[ZMod 2] a : CobarTerm 3) := by
  change ((1 : ZMod 2) • x) ⊗ₜ[ZMod 2] a = x ⊗ₜ[ZMod 2] a
  rw [one_smul]

private lemma phiSym_gHCocycle {n i j a : ℕ} (hn : 1 ≤ n) :
    phiSym n i (gHCocycle (n + 1) j a) = 0 := by
  rw [gHCocycle, cobarMul_two_one_apply, gCocycle]
  have h1 : cobarDiff 2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo (n + 1) j) ⊗ₜ[ZMod 2]
      xiOnePowTwo a : CobarTerm 2) =
      ((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo (n + 1) j : CobarTerm 1)) ⊗ₜ[ZMod 2]
        xiOnePowTwo a : CobarTerm 3) := by
    change ((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo (n + 1) j : CobarTerm 1)) ⊗ₜ[ZMod 2]
        xiOnePowTwo a : CobarTerm 3) +
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo (n + 1) j) ⊗ₜ[ZMod 2]
          milnorBarComul (xiOnePowTwo a)) : CobarTerm 3) = _
    rw [milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero, add_zero]
  rw [← h1, phiSym_cobarDiff2_tmul, alpha_xiOnePowTwo hn, alpha_xiSucc2PowTwo,
    beta_xiSucc2PowTwo]
  have hA : fnA n (i + 1) (xiSuccPowTwo (n + 1) j).1 = 0 := by
    change polyPairCoeff (2 ^ (i + 1)) (2 ^ (i + 1)) (mapNN n (xi (n + 2) ^ (2 ^ j))) = 0
    rw [map_pow, mapNN_xi_succ2 hn, zero_pow (pow_ne_zero _ (by decide)), map_zero]
  rw [hA]
  simp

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

private lemma cobarCup1Right_tmul (x a b : milnorAugIdeal) :
    cobarCup1Right x ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2)) =
      ((((1 : ZMod 2) ⊗ₜ[ZMod 2] augMul a x) ⊗ₜ[ZMod 2] b : CobarTerm 2)) +
      ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] augMul b x : CobarTerm 2)) := by
  change (TensorProduct.map
        (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (augMul.flip x))
        (LinearMap.id : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal))
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) +
      (TensorProduct.map
        (LinearMap.id : CobarTerm 1 →ₗ[ZMod 2] CobarTerm 1)
        (augMul.flip x))
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) = _
  erw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
  rfl

set_option maxHeartbeats 800000 in
private lemma phiSym_fCocycle {n i j : ℕ} (hn : 1 ≤ n) :
    phiSym n i (fCocycle (n + 1) j) = if j = i then 1 else 0 := by
  let x : milnorAugIdeal := xiSuccPowTwo (n + 1) j
  have hA_mul : ∀ a : milnorAugIdeal, fnA n (i + 1) (augMul a x).1 = 0 := by
    intro a
    change polyPairCoeff (2 ^ (i + 1)) (2 ^ (i + 1)) (mapNN n (a.1 * xi (n + 2) ^ (2 ^ j))) = 0
    rw [map_mul, map_pow, mapNN_xi_succ2 hn, zero_pow (pow_ne_zero _ (by decide)),
      mul_zero, map_zero]
  have halpha_mul : ∀ a : milnorAugIdeal, alpha n (i + 1) (augMul a x) = 0 := by
    intro a
    change Polynomial.coeff (projVar ⟨n + 1, Nat.succ_pos n⟩ (a.1 * xi (n + 2) ^ (2 ^ j))) (2 ^ (i + 1)) = 0
    rw [map_mul, map_pow, projVar_xi_ne (by omega : n + 2 ≠ n + 1),
      zero_pow (pow_ne_zero _ (by decide)), mul_zero, Polynomial.coeff_zero]
  have hbeta_mul : ∀ a : milnorAugIdeal, beta (i + 1) (augMul a x) = 0 := by
    intro a
    change Polynomial.coeff (projVar ⟨1, Nat.one_pos⟩ (a.1 * xi (n + 2) ^ (2 ^ j))) (2 ^ (i + 1)) = 0
    rw [map_mul, map_pow, projVar_xi_ne (by omega : n + 2 ≠ 1),
      zero_pow (pow_ne_zero _ (by decide)), mul_zero, Polynomial.coeff_zero]
  have hLx : mapL n x.1 = (Polynomial.X ^ (2 ^ (j + 1)) : Poly2) ⊗ₜ[ZMod 2] (Polynomial.X ^ (2 ^ j) : Poly2) := by
    change mapL n (xi (n + 2) ^ (2 ^ j)) = _
    rw [map_pow, mapL_xi_succ2 hn, Algebra.TensorProduct.tmul_pow, ← pow_mul,
      show 2 * 2 ^ j = 2 ^ (j + 1) by rw [pow_succ, mul_comm]]
  have hRx : mapR n x.1 = (Polynomial.X ^ (2 ^ (n + 1 + j)) : Poly2) ⊗ₜ[ZMod 2] (Polynomial.X ^ (2 ^ j) : Poly2) := by
    change mapR n (xi (n + 2) ^ (2 ^ j)) = _
    rw [map_pow, mapR_xi_succ2 hn, Algebra.TensorProduct.tmul_pow, ← pow_mul,
      show 2 ^ (n + 1) * 2 ^ j = 2 ^ (n + 1 + j) by rw [← pow_add]]
  rw [fCocycle, fWitness, map_add, map_add]
  have hxx : phiSym n i (cobarDiff 2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] x : CobarTerm 2)) = 0 := by
    rw [phiSym_cobarDiff2_tmul, alpha_xiSucc2PowTwo, beta_xiSucc2PowTwo]
    simp
  rw [hxx, zero_add]
  have hlid : TensorProduct.lid (ZMod 2) milnorAugIdeal ((1 : ZMod 2) ⊗ₜ[ZMod 2] x : CobarTerm 1) = x := by
    erw [TensorProduct.lid_tmul, one_smul]
  rw [cobarCup1_21, hlid]
  let assoc1 := (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
  have hg : gCocycle (n + 1) j = assoc1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul x) := by
    change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] x : CobarTerm 2) +
      (assoc1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul x) : CobarTerm 2) = _
    rw [TensorProduct.zero_tmul, zero_add]
  rw [hg]
  have hcup_tmul : ∀ a b : milnorAugIdeal,
      phiSym n i (cobarDiff 2 (cobarCup1Right x ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2)))) =
        fnB n (i + 1) (i + 1) (augMul a x).1 * alpha n (i + 1) b +
        alpha n (i + 1) a * fnB n (i + 1) (i + 1) (augMul b x).1 := by
    intro a b
    rw [cobarCup1Right_tmul, map_add, map_add, phiSym_cobarDiff2_tmul, phiSym_cobarDiff2_tmul,
      hA_mul a, hA_mul b, halpha_mul a, halpha_mul b, hbeta_mul a, hbeta_mul b]
    simp
  rw [milnorBarComul_xiSucc2PowTwo n j, TensorProduct.tmul_sum, map_sum, map_sum, map_sum, map_sum]
  have hterm : ∀ r ∈ Finset.Ico 1 (n + 2),
      phiSym n i (cobarDiff 2 (cobarCup1Right x (assoc1
        ((1 : ZMod 2) ⊗ₜ[ZMod 2]
          (augProj (xi (n + 2 - r) ^ (2 ^ (r + j))) ⊗ₜ[ZMod 2] augProj (xi r ^ (2 ^ j))))))) =
      if r = 1 then (if j = i then 1 else 0) else 0 := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hassoc : assoc1 ((1 : ZMod 2) ⊗ₜ[ZMod 2]
        (augProj (xi (n + 2 - r) ^ (2 ^ (r + j))) ⊗ₜ[ZMod 2] augProj (xi r ^ (2 ^ j)))) =
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] augProj (xi (n + 2 - r) ^ (2 ^ (r + j)))) ⊗ₜ[ZMod 2]
          augProj (xi r ^ (2 ^ j)) :=
      TensorProduct.assoc_symm_tmul (1 : ZMod 2) _ _
    rw [hassoc, hcup_tmul]
    have haug_xi : ∀ (q d : ℕ), 1 ≤ q → 1 ≤ d → (augProj (xi q ^ d)).1 = xi q ^ d := by
      intro q d hq hd
      change xi q ^ d - algebraMap (ZMod 2) MilnorDual (milnorCounit (xi q ^ d)) = xi q ^ d
      rw [map_pow, xi_pos (by omega), milnorCounit_xi_pos, zero_pow (by omega), map_zero, sub_zero]
    have ha_val : (augProj (xi (n + 2 - r) ^ (2 ^ (r + j)))).1 = xi (n + 2 - r) ^ (2 ^ (r + j)) :=
      haug_xi (n + 2 - r) (2 ^ (r + j)) (by omega) Nat.one_le_two_pow
    have hb_val : (augProj (xi r ^ (2 ^ j))).1 = xi r ^ (2 ^ j) :=
      haug_xi r (2 ^ j) hr.1 Nat.one_le_two_pow
    rcases eq_or_ne r 1 with rfl | hr1
    · rw [if_pos rfl]
      have hab : alpha n (i + 1) (augProj (xi 1 ^ (2 ^ j))) = 0 := by
        change Polynomial.coeff (projVar ⟨n + 1, Nat.succ_pos n⟩ (augProj (xi 1 ^ (2 ^ j))).1) (2 ^ (i + 1)) = 0
        rw [hb_val, map_pow, projVar_xi_ne (by omega : 1 ≠ n + 1),
          zero_pow (pow_ne_zero _ (by decide)), Polynomial.coeff_zero]
      have haa : alpha n (i + 1) (augProj (xi (n + 2 - 1) ^ (2 ^ (1 + j)))) =
          if j = i then 1 else 0 := by
        change Polynomial.coeff (projVar ⟨n + 1, Nat.succ_pos n⟩
          (augProj (xi (n + 2 - 1) ^ (2 ^ (1 + j)))).1) (2 ^ (i + 1)) = _
        rw [ha_val, show n + 2 - 1 = n + 1 by omega, map_pow,
          projVar_xi_eq ⟨n + 1, Nat.succ_pos n⟩, Polynomial.coeff_X_pow]
        by_cases hji : j = i
        · subst hji; rw [if_pos (by ring), if_pos rfl]
        · rw [if_neg (by intro h; apply hji; have := Nat.pow_right_injective (by decide : 1 < 2) h; omega),
            if_neg hji]
      rw [hab, mul_zero, zero_add, haa]
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl, one_mul]
        change polyPairCoeff (2 ^ (j + 1)) (2 ^ (j + 1))
            (mapL n ((augProj (xi 1 ^ (2 ^ j))).1 * x.1)) +
          polyPairCoeff (2 ^ (j + 1)) (2 ^ (j + 1))
            (mapR n ((augProj (xi 1 ^ (2 ^ j))).1 * x.1)) = 1
        rw [hb_val, map_mul (mapL n), map_mul (mapR n), map_pow (mapL n), map_pow (mapR n),
          mapL_xi_one hn, mapR_xi_one hn,
          hLx, hRx, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, one_mul, ← pow_add, ← pow_add,
          show 2 ^ j + 2 ^ j = 2 ^ (j + 1) by rw [pow_succ]; ring,
          polyPairCoeff_tmul, polyPairCoeff_tmul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
          Polynomial.coeff_X_pow,
          if_pos rfl, if_neg (by
            intro h
            have h1 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
            have h2 : 2 ^ j < 2 ^ (n + 1 + j) := Nat.pow_lt_pow_right (by decide) (by omega)
            omega)]
        simp
      · rw [if_neg hji, zero_mul]
    · rw [if_neg hr1]
      rcases eq_or_ne r (n + 1) with rfl | hrn
      · have haa : alpha n (i + 1) (augProj (xi (n + 2 - (n + 1)) ^ (2 ^ (n + 1 + j)))) = 0 := by
          change Polynomial.coeff (projVar ⟨n + 1, Nat.succ_pos n⟩
            (augProj (xi (n + 2 - (n + 1)) ^ (2 ^ (n + 1 + j)))).1) (2 ^ (i + 1)) = 0
          rw [ha_val, show n + 2 - (n + 1) = 1 by omega, map_pow,
            projVar_xi_ne (by omega : 1 ≠ n + 1), zero_pow (pow_ne_zero _ (by decide)),
            Polynomial.coeff_zero]
        rw [haa, zero_mul, add_zero]
        have hB : fnB n (i + 1) (i + 1) (augMul (augProj (xi (n + 2 - (n + 1)) ^ (2 ^ (n + 1 + j)))) x).1 = 0 := by
          change polyPairCoeff (2 ^ (i + 1)) (2 ^ (i + 1))
              (mapL n ((augProj (xi (n + 2 - (n + 1)) ^ (2 ^ (n + 1 + j)))).1 * x.1)) +
            polyPairCoeff (2 ^ (i + 1)) (2 ^ (i + 1))
              (mapR n ((augProj (xi (n + 2 - (n + 1)) ^ (2 ^ (n + 1 + j)))).1 * x.1)) = 0
          rw [ha_val, show n + 2 - (n + 1) = 1 by omega, map_mul (mapL n), map_mul (mapR n),
            map_pow (mapL n), map_pow (mapR n),
            mapL_xi_one hn, mapR_xi_one hn, hLx, hRx,
            Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
            Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            one_mul, one_mul, ← pow_add, ← pow_add,
            polyPairCoeff_tmul, polyPairCoeff_tmul,
            Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
            Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
          have hne1 : 2 ^ (i + 1) ≠ 2 ^ (n + 1 + j) + 2 ^ j := by
            intro h
            have hlt : 2 ^ (n + 1 + j) < 2 ^ (n + 1 + j) + 2 ^ j :=
              Nat.lt_add_of_pos_right (Nat.two_pow_pos j)
            have hlt2 : 2 ^ (n + 1 + j) + 2 ^ j < 2 ^ (n + 2 + j) := by
              have : 2 ^ j < 2 ^ (n + 1 + j) := Nat.pow_lt_pow_right (by decide) (by omega)
              have : 2 ^ (n + 2 + j) = 2 ^ (n + 1 + j) + 2 ^ (n + 1 + j) := by
                rw [show n + 2 + j = (n + 1 + j) + 1 by omega, pow_succ]; ring
              omega
            rw [← h] at hlt hlt2
            have h1 : n + 1 + j < i + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
            have h2 : i + 1 < n + 2 + j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2
            omega
          have hne2 : ¬ (2 ^ (i + 1) = 2 ^ (n + 1 + j) + 2 ^ (n + 1 + j) ∧ 2 ^ (i + 1) = 2 ^ j) := by
            rintro ⟨h1, h2⟩
            have h3 : 2 ^ j = 2 ^ (n + 1 + j) + 2 ^ (n + 1 + j) := h2.symm.trans h1
            have hlt : 2 ^ j < 2 ^ (n + 1 + j) := Nat.pow_lt_pow_right (by decide) (by omega)
            have hpos : 0 < 2 ^ (n + 1 + j) := Nat.two_pow_pos _
            omega
          rw [if_neg hne1, mul_zero, zero_add]
          by_cases hc : 2 ^ (i + 1) = 2 ^ j
          · rw [if_pos hc, mul_one, if_neg (fun h => hne2 ⟨h, hc⟩)]
          · rw [if_neg hc, mul_zero]
        rw [hB, zero_mul]
      · have haa : alpha n (i + 1) (augProj (xi (n + 2 - r) ^ (2 ^ (r + j)))) = 0 := by
          change Polynomial.coeff (projVar ⟨n + 1, Nat.succ_pos n⟩
            (augProj (xi (n + 2 - r) ^ (2 ^ (r + j)))).1) (2 ^ (i + 1)) = 0
          rw [ha_val, map_pow, projVar_xi_ne (by omega : n + 2 - r ≠ n + 1),
            zero_pow (pow_ne_zero _ (by decide)), Polynomial.coeff_zero]
        have hab : alpha n (i + 1) (augProj (xi r ^ (2 ^ j))) = 0 := by
          change Polynomial.coeff (projVar ⟨n + 1, Nat.succ_pos n⟩
            (augProj (xi r ^ (2 ^ j))).1) (2 ^ (i + 1)) = 0
          rw [hb_val, map_pow, projVar_xi_ne (by omega : r ≠ n + 1),
            zero_pow (pow_ne_zero _ (by decide)), Polynomial.coeff_zero]
        rw [haa, hab, mul_zero, zero_mul, add_zero]
  have hsum : (∑ r ∈ Finset.Ico 1 (n + 2),
      phiSym n i (cobarDiff 2 (cobarCup1Right x
        (assoc1 ((1 : ZMod 2) ⊗ₜ[ZMod 2]
          (augProj (xi (n + 2 - r) ^ (2 ^ (r + j))) ⊗ₜ[ZMod 2]
           augProj (xi r ^ (2 ^ j)))))))) =
      ∑ r ∈ Finset.Ico 1 (n + 2), if r = 1 then (if j = i then (1 : ZMod 2) else 0) else 0 :=
    Finset.sum_congr rfl hterm
  rw [hsum, Finset.sum_ite_eq', if_pos (Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩)]

/-- Stage 1 (`E₂^{2,1}`): no `f_{n+1, i}` can appear in a coboundary relation in `subCobar2 (n+1)`. -/
theorem step_h3_no_f :
    ∀ n : ℕ, 1 ≤ n →
      ∀ s : Finset AdamsH3Idx, ∀ w ∈ subCobar2 (n + 1),
        ∑ x ∈ s, adamsH3Cocycle (n + 1) x = cobarDiff 2 w →
        ∀ i : ℕ, AdamsH3Idx.f i ∉ s := by
  intro n hn s w hw heq i hfi
  have hphi := congrArg (phiSym n i) heq
  rw [phiSym_cobarDiff2_subCobar2 hn hw, map_sum] at hphi
  have hsum : ∑ x ∈ s, phiSym n i (adamsH3Cocycle (n + 1) x) = 1 := by
    rw [Finset.sum_eq_single (AdamsH3Idx.f i)]
    · rw [adamsH3Cocycle, phiSym_fCocycle hn, if_pos rfl]
    · intro x _ hxne
      cases x with
      | f j =>
        have hji : j ≠ i := fun h => hxne (by rw [h])
        rw [adamsH3Cocycle, phiSym_fCocycle hn, if_neg hji]
      | gh j a _ =>
        rw [adamsH3Cocycle, phiSym_gHCocycle hn]
      | triple t =>
        rw [adamsH3Cocycle, phiSym_hTripleCocycle hn]
    · intro hnot; exact absurd hfi hnot
  rw [hsum] at hphi
  exact one_ne_zero hphi

end HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep.NoF
