import HopfInvariantOne.Specs.ProjectiveSpaces
import HopfInvariantOne.Specs.SecondaryOpsV2
import HopfInvariantOne.Specs.SteenrodMilnorFacts
import HopfInvariantOne.Impl.SteenrodMilnor.Main
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum

/-!
# Steenrod Algebra Action on Products of `ℝP^∞` via the Milnor Pairing

Defines the `m`-fold product `(ℝP^∞)^m` (`RPProd RP m`), the exterior-product monomial classes
`monomClass RP m e ∈ H^{∑ 2^{e_j}}((ℝP^∞)^m; ℤ₂)`, and proves the Milnor formula (`act_monomClass`):
for any `a ∈ A_d`,
`a · (∏_j x_j^{2^{e_j}}) = ∑_r P(∏_j ξ_{r_j}^{2^{e_j}}, a) · (∏_j x_j^{2^{e_j + r_j}})`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.RPAction

open scoped TensorProduct
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2

noncomputable section

/-- The `m`-fold Cartesian product `(ℝP^∞)^m`. -/
def RPProd (RP : RealProjectiveSpaceData) : ℕ → Type
  | 0 => PUnit
  | m + 1 => RP.space × RPProd RP m

instance instTopRPProd (RP : RealProjectiveSpaceData) : ∀ m : ℕ, TopologicalSpace (RPProd RP m)
  | 0 => inferInstanceAs (TopologicalSpace PUnit)
  | m + 1 => @instTopologicalSpaceProd RP.space (RPProd RP m) RP.top (instTopRPProd RP m)

/-- Total cohomological degree `∑ j, 2 ^ (e j)` of the monomial class `∏_j x_j^{2^{e_j}}`. -/
def monomDeg (m : ℕ) (e : Fin m → ℕ) : ℕ :=
  ∑ j : Fin m, 2 ^ (e j)

/-- Total Milnor degree `∑ j, (2 ^ (r j) - 1) * 2 ^ (e j)` of `∏_j ξ_{r_j}^{2^{e_j}}`. -/
def xiDeg (m : ℕ) (e r : Fin m → ℕ) : ℕ :=
  ∑ j : Fin m, (2 ^ (r j) - 1) * 2 ^ (e j)

lemma monomDeg_add (m : ℕ) (e r : Fin m → ℕ) :
    monomDeg m (fun j => e j + r j) = monomDeg m e + xiDeg m e r := by
  unfold monomDeg xiDeg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : 1 ≤ 2 ^ (r j) := Nat.one_le_pow _ _ (by omega)
  rw [pow_add, mul_comm (2 ^ (e j)) (2 ^ (r j))]
  have h2 : 2 ^ (r j) * 2 ^ (e j) = 2 ^ (e j) + (2 ^ (r j) - 1) * 2 ^ (e j) := by
    zify [h1]; ring
  exact h2

lemma monomDeg_succ (m : ℕ) (e : Fin (m + 1) → ℕ) :
    monomDeg (m + 1) e = 2 ^ (e 0) + monomDeg m (Fin.tail e) := by
  simp [monomDeg, Fin.sum_univ_succ, Fin.tail]

lemma xiDeg_succ (m : ℕ) (e r : Fin (m + 1) → ℕ) :
    xiDeg (m + 1) e r = (2 ^ (r 0) - 1) * 2 ^ (e 0) + xiDeg m (Fin.tail e) (Fin.tail r) := by
  simp [xiDeg, Fin.sum_univ_succ, Fin.tail]

lemma le_xiDeg_of_mem (m : ℕ) (e r : Fin m → ℕ) (j : Fin m) :
    r j ≤ xiDeg m e r := by
  have h1 : r j ≤ 2 ^ (r j) - 1 := by
    induction r j with
    | zero => omega
    | succ n ih =>
      have : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ]; omega
  have h2 : 1 ≤ 2 ^ (e j) := Nat.one_le_pow _ _ (by omega)
  have h3 : (2 ^ (r j) - 1) * 2 ^ (e j) ≤ xiDeg m e r :=
    Finset.single_le_sum (f := fun i => (2 ^ (r i) - 1) * 2 ^ (e i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  nlinarith

/-- Exterior-product cohomology class `∏_j x_j^{2^{e_j}} ∈ H^{∑ 2^{e_j}}((ℝP^∞)^m; ℤ₂)`. -/
def monomClass (RP : RealProjectiveSpaceData) :
    ∀ (m : ℕ) (e : Fin m → ℕ), SingCohomology (RPProd RP m) (monomDeg m e)
  | 0, _ => cohomologyCast (by simp [monomDeg]) (cohomologyOne PUnit)
  | m + 1, e =>
      cohomologyCast (monomDeg_succ m e).symm
        (cupProduct (2 ^ (e 0)) (monomDeg m (Fin.tail e))
          (cohomologyMap ContinuousMap.fst (2 ^ (e 0)) (cupPowOdd RP.x (2 ^ (e 0))))
          (cohomologyMap ContinuousMap.snd (monomDeg m (Fin.tail e)) (monomClass RP m (Fin.tail e))))

/-- Milnor dual product `∏_j ξ_{r_j}^{2^{e_j}} ∈ A*`. -/
def xiPowProd (m : ℕ) (e r : Fin m → ℕ) : MilnorDual :=
  ∏ j : Fin m, (xi (r j)) ^ (2 ^ (e j))

lemma xiPowProd_succ (m : ℕ) (e r : Fin (m + 1) → ℕ) :
    xiPowProd (m + 1) e r = (xi (r 0)) ^ (2 ^ (e 0)) * xiPowProd m (Fin.tail e) (Fin.tail r) := by
  simp [xiPowProd, Fin.prod_univ_succ, Fin.tail]

/-! ### Mod 2 Binomial and Frobenius Helpers -/

private lemma zmod2_add_pow_two_pow {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (a b : R) (e : ℕ) :
    (a + b) ^ (2 ^ e) = a ^ (2 ^ e) + b ^ (2 ^ e) := by
  induction e with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ih, pow_mul, pow_mul, add_sq]
    have h2 : (2 : R) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) R) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
    rw [show 2 * a ^ (2 ^ n) * b ^ (2 ^ n) = 0 by rw [h2, zero_mul, zero_mul], add_zero]

private lemma zmod2_sum_pow_two_pow {R : Type*} [CommRing R] [Algebra (ZMod 2) R] {ι : Type*}
    (s : Finset ι) (f : ι → R) (e : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ e) = ∑ i ∈ s, (f i) ^ (2 ^ e) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero_pow (Nat.ne_of_gt (Nat.one_le_pow _ _ (by omega)))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, zmod2_add_pow_two_pow, ih, Finset.sum_insert ha]

private lemma choose_two_pow_zmod2 (e k : ℕ) :
    ((Nat.choose (2 ^ e) k : ℕ) : ZMod 2) = if k = 0 ∨ k = 2 ^ e then 1 else 0 := by
  have hpoly : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ e)) =
      Polynomial.X ^ (2 ^ e) + 1 := by
    have h := zmod2_add_pow_two_pow (Polynomial.X : Polynomial (ZMod 2)) 1 e
    simpa [one_pow] using h
  have hcoeff := congrArg (fun p : Polynomial (ZMod 2) => p.coeff k) hpoly
  rw [add_pow] at hcoeff
  simp only [one_pow, mul_one, Polynomial.finset_sum_coeff, Polynomial.coeff_mul_natCast,
    Polynomial.coeff_X_pow, Polynomial.coeff_add, Polynomial.coeff_one] at hcoeff
  have hLHS : (∑ x ∈ Finset.range (2 ^ e + 1), (if k = x then (1 : ZMod 2) else 0) *
      ((Nat.choose (2 ^ e) x : ℕ) : ZMod 2)) = ((Nat.choose (2 ^ e) k : ℕ) : ZMod 2) := by
    by_cases hk : k < 2 ^ e + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro x _ hxk; simp [Ne.symm hxk]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · rw [Finset.sum_eq_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      · intro x hx; rw [Finset.mem_range] at hx
        have : k ≠ x := by omega
        simp [this]
  rw [hLHS] at hcoeff
  rw [hcoeff]
  have hne : 2 ^ e ≠ 0 := Nat.ne_of_gt (Nat.one_le_pow _ _ (by omega))
  by_cases h0 : k = 0
  · subst h0; simp [hne.symm]
  · by_cases h1 : k = 2 ^ e
    · subst h1; simp [h0]
    · simp [h0, h1]

/-! ### Pairing `P` on `xiPowProd` and `sq k` / `a * b` -/

private lemma P_xi_pow_sq
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (r e k : ℕ) :
    P ((xi r) ^ (2 ^ e)) (sq k) =
      if (r = 0 ∧ k = 0) ∨ (r = 1 ∧ k = 2 ^ e) then 1 else 0 := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [xi_zero, one_pow]
    have h1 : (1 : MilnorDual) = MvPolynomial.monomial 0 1 := by simp
    rw [h1, hP.monomial_sq]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp [hk0, eq_comm]
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    rw [xi_pos hrpos, MvPolynomial.X_pow_eq_monomial, hP.monomial_sq]
    have hne : 2 ^ e ≠ 0 := Nat.ne_of_gt (Nat.one_le_pow _ _ (by omega))
    by_cases hcond : r = 1 ∧ k = 2 ^ e
    · rcases hcond with ⟨rfl, rfl⟩
      simp
    · rw [if_neg, if_neg (by tauto)]
      intro hEq
      have hsingle := (Finsupp.single_eq_single_iff _ _ _ _).mp hEq
      rcases hsingle with ⟨h1, h2⟩ | ⟨h1, _⟩
      · apply hcond
        exact ⟨congrArg PNat.val h1, h2.symm⟩
      · exact hne h1

private lemma xi_pow_mem_milnorDegreePiece (r e : ℕ) :
    (xi r) ^ (2 ^ e) ∈ milnorDegreePiece ((2 ^ r - 1) * 2 ^ e) := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [xi_zero, one_pow, pow_zero, Nat.sub_self, zero_mul]
    exact MvPolynomial.isWeightedHomogeneous_one _ _
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    rw [xi_pos hrpos]
    have hX : MvPolynomial.IsWeightedHomogeneous milnorVarDeg
        (MvPolynomial.X (⟨r, hrpos⟩ : ℕ+) : MilnorDual) (2 ^ r - 1) :=
      MvPolynomial.isWeightedHomogeneous_X _ _ _
    have hpow := hX.pow (2 ^ e)
    rw [smul_eq_mul, mul_comm] at hpow
    exact hpow

lemma xiPowProd_mem_milnorDegreePiece (m : ℕ) (e r : Fin m → ℕ) :
    xiPowProd m e r ∈ milnorDegreePiece (xiDeg m e r) := by
  unfold xiPowProd xiDeg
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty]
    exact MvPolynomial.isWeightedHomogeneous_one _ _
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    exact (xi_pow_mem_milnorDegreePiece (r 0) (e 0)).mul (ih (Fin.tail e) (Fin.tail r))

private lemma milnorComul_xi_pow (r e : ℕ) :
    milnorComul ((xi r) ^ (2 ^ e)) =
      ∑ i ∈ Finset.range (r + 1),
        ((xi (r - i)) ^ (2 ^ (e + i))) ⊗ₜ[ZMod 2] ((xi i) ^ (2 ^ e)) := by
  rw [map_pow]
  by_cases hr0 : r = 0
  · subst hr0
    simp [xi_zero, Algebra.TensorProduct.one_def]
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    rw [xi_pos hrpos]
    have hcom : milnorComul (MvPolynomial.X (⟨r, hrpos⟩ : ℕ+)) =
        ∑ i ∈ Finset.range (r + 1),
          ((xi (r - i)) ^ (2 ^ i)) ⊗ₜ[ZMod 2] (xi i) := by
      simp [milnorComul]
    rw [hcom, zmod2_sum_pow_two_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.TensorProduct.tmul_pow, ← pow_mul, ← pow_add, add_comm i e]

private lemma P_xiPowProd_mul
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    (m : ℕ) (e r : Fin m → ℕ) (a b : SteenrodAlgebra) :
    P (xiPowProd m e r) (a * b) =
      ∑ r₂ ∈ Fintype.piFinset (fun j : Fin m => Finset.range (r j + 1)),
        P (xiPowProd m (fun j => e j + r₂ j) (fun j => r j - r₂ j)) a *
          P (xiPowProd m e r₂) b := by
  rw [hP.coprod]
  have hcom : milnorComul (xiPowProd m e r) =
      ∑ r₂ ∈ Fintype.piFinset (fun j : Fin m => Finset.range (r j + 1)),
        (xiPowProd m (fun j => e j + r₂ j) (fun j => r j - r₂ j)) ⊗ₜ[ZMod 2]
          (xiPowProd m e r₂) := by
    unfold xiPowProd
    rw [map_prod]
    simp_rw [milnorComul_xi_pow]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    have hprod_tmul : ∀ (n : ℕ) (f g : Fin n → MilnorDual),
        (∏ i : Fin n, (f i) ⊗ₜ[ZMod 2] (g i)) = (∏ i : Fin n, f i) ⊗ₜ[ZMod 2] (∏ i : Fin n, g i) := by
      intro n
      induction n with
      | zero => intro f g; simp [Algebra.TensorProduct.one_def]
      | succ n ih =>
        intro f g
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, ih]
        exact Algebra.TensorProduct.tmul_mul_tmul (R := ZMod 2) (A := MilnorDual) (B := MilnorDual) _ _ _ _
    exact hprod_tmul m (fun j => (xi (r j - r₂ j)) ^ (2 ^ (e j + r₂ j))) (fun j => (xi (r₂ j)) ^ (2 ^ (e j)))
  rw [hcom, map_sum]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  simp [evalTensorPairing]

/-! ### Action of `Sq^k` and `A_d` on `monomClass RP m e` -/

private lemma sq_cohomologyCast {S : SteenrodSquareOperations}
    {X : Type} [TopologicalSpace X] {n n' : ℕ} (h : n = n') (k : ℕ)
    (u : SingCohomology X n) :
    S.sq k n' (cohomologyCast h u) = cohomologyCast (by omega : n + k = n' + k) (S.sq k n u) := by
  subst h; simp [cohomologyCast]

private lemma act_cohomologyCast {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {X : Type} [TopologicalSpace X] {n n' : ℕ} (h : n = n') (d : ℕ)
    (a : steenrodDegreePiece d) (u : SingCohomology X n) :
    α.act d a n' (cohomologyCast h u) =
      cohomologyCast (by omega : n + d = n' + d) (α.act d a n u) := by
  subst h; simp [cohomologyCast]

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (u : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 u) = cohomologyCast (h1.trans h2) u := by
  subst h1; subst h2; rfl

private lemma cohomologyCast_cupProduct {X : Type} [TopologicalSpace X]
    {p p' q q' : ℕ} (hp : p = p') (hq : q = q')
    (u : SingCohomology X p) (v : SingCohomology X q) :
    cupProduct p' q' (cohomologyCast hp u) (cohomologyCast hq v) =
      cohomologyCast (by omega : p + q = p' + q') (cupProduct p q u v) := by
  subst hp; subst hq; rfl

private lemma cohomologyMap_cohomologyCast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {n n' : ℕ} (h : n = n') (u : SingCohomology Y n) :
    cohomologyMap f n' (cohomologyCast h u) = cohomologyCast h (cohomologyMap f n u) := by
  subst h; rfl

set_option maxHeartbeats 800000 in
private lemma sq_monomClass
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {RP : RealProjectiveSpaceData} (hRP : RealProjectiveSpaceAxioms S RP)
    (m : ℕ) (e : Fin m → ℕ) (k : ℕ) :
    S.sq k (monomDeg m e) (monomClass RP m e) =
      ∑ r : Fin m → Fin (k + 1),
        if h : xiDeg m e (fun j => (r j).1) = k then
          P (xiPowProd m e (fun j => (r j).1)) (sq k) •
            cohomologyCast (by rw [monomDeg_add, h]) (monomClass RP m (fun j => e j + (r j).1))
        else 0 := by
  induction m generalizing k with
  | zero =>
    have hdeg0 : monomDeg 0 e = 0 := by simp [monomDeg]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [monomClass, sq_cohomologyCast, hS.sq_zero, cohomologyCast_trans]
      rw [Fintype.sum_eq_single (fun j : Fin 0 => Fin.elim0 j)]
      · have hxi : xiDeg 0 e (fun j => (Fin.elim0 j : Fin 1).1) = 0 := by simp [xiDeg]
        rw [dif_pos hxi]
        have hP1 : P (xiPowProd 0 e (fun j => (Fin.elim0 j : Fin 1).1)) (sq 0) = 1 := by
          have : xiPowProd 0 e (fun j => (Fin.elim0 j : Fin 1).1) = (xi 0) ^ (2 ^ 0) := by
            simp [xiPowProd, xi_zero]
          rw [this, P_xi_pow_sq P hP]; simp
        rw [hP1, one_smul]
        exact cohomologyCast_trans _ _ _
      · intro r _; exact absurd (Subsingleton.elim r _) (by tauto)
    · have hlt : monomDeg 0 e < k := by omega
      rw [hS.sq_instability k _ hlt]
      symm; apply Finset.sum_eq_zero; intro r _
      have hne : xiDeg 0 e (fun j => (r j).1) ≠ k := by simp [xiDeg, Ne.symm hk0]
      rw [dif_neg hne]
  | succ m ih =>
    conv_lhs => rw [monomClass, sq_cohomologyCast]; dsimp only [RPProd]; rw [hS.sq_cartan, map_sum]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        cohomologyCast (by rw [monomDeg_succ m e] : 2 ^ (e 0) + monomDeg m (Fin.tail e) + k = monomDeg (m + 1) e + k)
          (if hi : i ≤ k then
            cohomologyCast (by omega : 2 ^ (e 0) + i + (monomDeg m (Fin.tail e) + (k - i)) =
              2 ^ (e 0) + monomDeg m (Fin.tail e) + k)
              (cupProduct (2 ^ (e 0) + i) (monomDeg m (Fin.tail e) + (k - i))
                (S.sq i (2 ^ (e 0)) (cohomologyMap ContinuousMap.fst (2 ^ (e 0)) (cupPowOdd RP.x (2 ^ (e 0)))))
                (S.sq (k - i) (monomDeg m (Fin.tail e)) (cohomologyMap ContinuousMap.snd (monomDeg m (Fin.tail e)) (monomClass RP m (Fin.tail e)))))
          else 0) =
        if hcond : (i = 0 ∨ i = 2 ^ (e 0)) ∧ i ≤ k then
          let r0 : ℕ := if i = 0 then 0 else 1
          ∑ r' : Fin m → Fin (k - i + 1),
            if h' : xiDeg m (Fin.tail e) (fun j => (r' j).1) = k - i then
              P (xiPowProd m (Fin.tail e) (fun j => (r' j).1)) (sq (k - i)) •
                cohomologyCast (by
                  have := monomDeg_add (m + 1) e (Fin.cons (α := fun _ => ℕ) r0 (fun j => (r' j).1))
                  have hxs := xiDeg_succ m e (Fin.cons (α := fun _ => ℕ) r0 (fun j => (r' j).1))
                  simp only [Fin.cons_zero, Fin.tail_cons] at hxs
                  have hr0 : (2 ^ r0 - 1) * 2 ^ (e 0) = i := by
                    by_cases hi0 : i = 0
                    · simp [r0, hi0]
                    · have hi1 : i = 2 ^ (e 0) := by tauto
                      simp [r0, hi0, hi1]
                  have hle := hcond.2
                  rw [this, hxs, hr0, h']; omega)
                  (monomClass RP (m + 1) (fun j => e j + Fin.cons (α := fun _ => ℕ) r0 (fun l => (r' l).1) j))
            else 0
        else 0 := by
      intro i hi_mem
      have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
      rw [dif_pos hi, cohomologyCast_trans, hS.natural, hS.natural, hRP.sq, choose_two_pow_zmod2]
      by_cases hcond : i = 0 ∨ i = 2 ^ (e 0)
      · rw [if_pos hcond, dif_pos ⟨hcond, hi⟩, one_smul, ih (Fin.tail e) (k - i)]
        rw [map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun r' _ => ?_
        by_cases h' : xiDeg m (Fin.tail e) (fun j => (r' j).1) = k - i
        · rw [dif_pos h', dif_pos h', map_smul, map_smul, map_smul]
          congr 1
          let r0 : ℕ := if i = 0 then 0 else 1
          have hpow : 2 ^ (e 0) + i = 2 ^ (e 0 + r0) := by
            by_cases hi0 : i = 0
            · simp [r0, hi0]
            · have hi1 : i = 2 ^ (e 0) := by tauto
              simp [r0, hi0, hi1, pow_succ]; ring
          have hcup_aux : ∀ {a b : ℕ} (h : a = b),
              cupPowOdd RP.x a = cohomologyCast h.symm (cupPowOdd RP.x b) := fun h => by
            subst h; rfl
          rw [hcup_aux hpow, cohomologyMap_cohomologyCast, cohomologyMap_cohomologyCast,
            cohomologyCast_cupProduct, cohomologyCast_trans]
          simp only [monomClass, cohomologyCast_trans, r0, Fin.tail, Fin.cons_zero, Fin.cons_succ]
          rfl
        · rw [dif_neg h', dif_neg h', map_zero, map_zero, map_zero]
      · rw [if_neg hcond, dif_neg (fun hc => hcond hc.1), zero_smul, map_zero, map_zero, LinearMap.zero_apply, map_zero]
    rw [Finset.sum_congr rfl hterm]
    -- Split RHS over `r 0` and `Fin.tail r`
    have hRHS_split :
        (∑ r : Fin (m + 1) → Fin (k + 1),
          if h : xiDeg (m + 1) e (fun j => (r j).1) = k then
            P (xiPowProd (m + 1) e (fun j => (r j).1)) (sq k) •
              cohomologyCast (by rw [monomDeg_add, h]) (monomClass RP (m + 1) (fun j => e j + (r j).1))
          else 0) =
        ∑ r0 : Fin (k + 1), ∑ r' : Fin m → Fin (k + 1),
          if h : (2 ^ r0.1 - 1) * 2 ^ (e 0) + xiDeg m (Fin.tail e) (fun j => (r' j).1) = k then
            P ((xi r0.1) ^ (2 ^ (e 0)) * xiPowProd m (Fin.tail e) (fun j => (r' j).1)) (sq k) •
              cohomologyCast (by
                have h1 := monomDeg_add (m + 1) e (Fin.cons (α := fun _ => ℕ) r0.1 (fun j => (r' j).1))
                have h2 := xiDeg_succ m e (Fin.cons (α := fun _ => ℕ) r0.1 (fun j => (r' j).1))
                simp only [Fin.cons_zero, Fin.tail_cons] at h2
                rw [h1, h2, h])
                (monomClass RP (m + 1) (fun j => e j + Fin.cons (α := fun _ => ℕ) r0.1 (fun l => (r' l).1) j))
          else 0 := by
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => Fin (k + 1))) _ _ fun p => ?_).symm
      have hfn : (fun j : Fin (m + 1) => (Fin.cons (α := fun _ => Fin (k + 1)) p.1 p.2 j).1) =
          Fin.cons (α := fun _ => ℕ) p.1.1 (fun j => (p.2 j).1) := by
        ext j; refine Fin.cases ?_ ?_ j <;> simp
      have hadd : (fun j : Fin (m + 1) => e j + (Fin.cons (α := fun _ => Fin (k + 1)) p.1 p.2 j).1) =
          (fun j : Fin (m + 1) => e j + Fin.cons (α := fun _ => ℕ) p.1.1 (fun l => (p.2 l).1) j) := by
        funext j; exact congrArg (e j + ·) (congrFun hfn j)
      have hdeg : xiDeg (m + 1) e (fun j => (Fin.cons (α := fun _ => Fin (k + 1)) p.1 p.2 j).1) =
          (2 ^ p.1.1 - 1) * 2 ^ (e 0) + xiDeg m (Fin.tail e) (fun j => (p.2 j).1) := by
        rw [hfn, xiDeg_succ]; simp
      have hprod : xiPowProd (m + 1) e (fun j => (Fin.cons (α := fun _ => Fin (k + 1)) p.1 p.2 j).1) =
          (xi p.1.1) ^ (2 ^ (e 0)) * xiPowProd m (Fin.tail e) (fun j => (p.2 j).1) := by
        rw [hfn, xiPowProd_succ]; simp
      simp only [Fin.consEquiv_apply]
      by_cases h : (2 ^ p.1.1 - 1) * 2 ^ (e 0) + xiDeg m (Fin.tail e) (fun j => (p.2 j).1) = k
      · have h' : xiDeg (m + 1) e (fun j => (Fin.cons (α := fun _ => Fin (k + 1)) p.1 p.2 j).1) = k :=
          hdeg.trans h
        rw [dif_pos h, dif_pos h', hprod]
        congr 1
        have hcast : ∀ (f1 f2 : Fin (m + 1) → ℕ) (hf : f1 = f2) (d : ℕ)
            (h1 : monomDeg (m + 1) f1 = d) (h2 : monomDeg (m + 1) f2 = d),
            cohomologyCast h1 (monomClass RP (m + 1) f1) =
              cohomologyCast h2 (monomClass RP (m + 1) f2) := by
          rintro f _ rfl d h1 h2; rfl
        exact hcast _ _ hadd.symm _ _ _
      · have h' : xiDeg (m + 1) e (fun j => (Fin.cons (α := fun _ => Fin (k + 1)) p.1 p.2 j).1) ≠ k :=
          fun hc => h (hdeg.symm.trans hc)
        rw [dif_neg h, dif_neg h']
    refine Eq.trans ?_ hRHS_split.symm
    -- Evaluate `P ((xi r0)^(2^(e 0)) * xiPowProd ...) (sq k)` via `hP.sq_prod`
    have hP_eval : ∀ (r0 : Fin (k + 1)) (r' : Fin m → Fin (k + 1)),
        P ((xi r0.1) ^ (2 ^ (e 0)) * xiPowProd m (Fin.tail e) (fun j => (r' j).1)) (sq k) =
          if r0.1 = 0 then P (xiPowProd m (Fin.tail e) (fun j => (r' j).1)) (sq k)
          else if r0.1 = 1 ∧ 2 ^ (e 0) ≤ k then
            P (xiPowProd m (Fin.tail e) (fun j => (r' j).1)) (sq (k - 2 ^ (e 0)))
          else 0 := by
      intro r0 r'
      rw [hP.sq_prod]
      simp_rw [P_xi_pow_sq P hP]
      by_cases h0 : r0.1 = 0
      · rw [if_pos h0, Finset.sum_eq_single 0]
        · simp [h0]
        · intro i _ hi0; simp [h0, hi0]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h
      · rw [if_neg h0]
        by_cases h1 : r0.1 = 1 ∧ 2 ^ (e 0) ≤ k
        · rw [if_pos h1, Finset.sum_eq_single (2 ^ (e 0))]
          · simp [h0, h1.1]
          · intro i _ hi; simp [h0, h1.1, hi]
          · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h1.2)) h
        · rw [if_neg h1]
          apply Finset.sum_eq_zero; intro i hi
          rw [Finset.mem_range] at hi
          have : ¬ ((r0.1 = 0 ∧ i = 0) ∨ (r0.1 = 1 ∧ i = 2 ^ (e 0))) := by omega
          simp [this]
    -- Use `Finset.sum_bij_ne_zero` for clean reindexing
    have hreidx' : ∀ (d : ℕ) (hd : d ≤ k) (r0 : ℕ) (hr0 : (2 ^ r0 - 1) * 2 ^ (e 0) = k - d),
        (∑ r' : Fin m → Fin (d + 1),
          if h' : xiDeg m (Fin.tail e) (fun j => (r' j).1) = d then
            P (xiPowProd m (Fin.tail e) (fun j => (r' j).1)) (sq d) •
              cohomologyCast (show monomDeg (m + 1) (fun j => e j + Fin.cons (α := fun _ => ℕ) r0 (fun l => (r' l).1) j) = monomDeg (m + 1) e + k by
                have h1 := monomDeg_add (m + 1) e (Fin.cons (α := fun _ => ℕ) r0 (fun j => (r' j).1))
                have h2 := xiDeg_succ m e (Fin.cons (α := fun _ => ℕ) r0 (fun j => (r' j).1))
                simp only [Fin.cons_zero, Fin.tail_cons] at h2
                rw [h1, h2, hr0, h']; omega)
                (monomClass RP (m + 1) (fun j => e j + Fin.cons (α := fun _ => ℕ) r0 (fun l => (r' l).1) j))
          else 0) =
        ∑ r' : Fin m → Fin (k + 1),
          if h : (2 ^ r0 - 1) * 2 ^ (e 0) + xiDeg m (Fin.tail e) (fun j => (r' j).1) = k then
            P (xiPowProd m (Fin.tail e) (fun j => (r' j).1)) (sq d) •
              cohomologyCast (show monomDeg (m + 1) (fun j => e j + Fin.cons (α := fun _ => ℕ) r0 (fun l => (r' l).1) j) = monomDeg (m + 1) e + k by
                have h1 := monomDeg_add (m + 1) e (Fin.cons (α := fun _ => ℕ) r0 (fun j => (r' j).1))
                have h2 := xiDeg_succ m e (Fin.cons (α := fun _ => ℕ) r0 (fun j => (r' j).1))
                simp only [Fin.cons_zero, Fin.tail_cons] at h2
                rw [h1, h2, h])
                (monomClass RP (m + 1) (fun j => e j + Fin.cons (α := fun _ => ℕ) r0 (fun l => (r' l).1) j))
          else 0 := by
      intro d hd r0 hr0
      refine Finset.sum_bij_ne_zero (fun r' _ _ j => ⟨(r' j).1, by omega⟩) ?_ ?_ ?_ ?_
      · intro r' _ _; exact Finset.mem_univ _
      · intro r₁ _ _ r₂ _ _ heq; ext j; exact Fin.mk.inj (congrFun heq j)
      · intro r' _ hne
        have h : (2 ^ r0 - 1) * 2 ^ (e 0) + xiDeg m (Fin.tail e) (fun j => (r' j).1) = k := by
          by_contra hc; exact hne (dif_neg hc)
        refine ⟨fun j => ⟨(r' j).1, by
          have := le_xiDeg_of_mem m (Fin.tail e) (fun l => (r' l).1) j; omega⟩,
          Finset.mem_univ _, ?_, by ext j; rfl⟩
        have h' : xiDeg m (Fin.tail e) (fun j => (r' j).1) = d := by omega
        simpa [dif_pos h, dif_pos h'] using hne
      · intro r' _ hne
        have h' : xiDeg m (Fin.tail e) (fun j => (r' j).1) = d := by
          by_contra hc; exact hne (dif_neg hc)
        have h : (2 ^ r0 - 1) * 2 ^ (e 0) + xiDeg m (Fin.tail e) (fun j => (r' j).1) = k := by omega
        rw [dif_pos h', dif_pos h]
    have hreidx_eq : ∀ (a b : ℕ) (hab : a = b) (d : ℕ) (hd : d ≤ k)
        (hb : (2 ^ b - 1) * 2 ^ (e 0) = k - d),
        (∑ r' : Fin m → Fin (d + 1),
          if h' : xiDeg m (Fin.tail e) (fun j => (r' j).1) = d then
            P (xiPowProd m (Fin.tail e) (fun j => (r' j).1)) (sq d) •
              cohomologyCast (show monomDeg (m + 1) (fun j => e j + Fin.cons (α := fun _ => ℕ) a (fun l => (r' l).1) j) = monomDeg (m + 1) e + k by
                have h1 := monomDeg_add (m + 1) e (Fin.cons (α := fun _ => ℕ) a (fun j => (r' j).1))
                have h2 := xiDeg_succ m e (Fin.cons (α := fun _ => ℕ) a (fun j => (r' j).1))
                simp only [Fin.cons_zero, Fin.tail_cons] at h2
                rw [h1, h2, hab, hb, h']; omega)
                (monomClass RP (m + 1) (fun j => e j + Fin.cons (α := fun _ => ℕ) a (fun l => (r' l).1) j))
          else 0) =
        ∑ r' : Fin m → Fin (k + 1),
          if h : (2 ^ b - 1) * 2 ^ (e 0) + xiDeg m (Fin.tail e) (fun j => (r' j).1) = k then
            P (xiPowProd m (Fin.tail e) (fun j => (r' j).1)) (sq d) •
              cohomologyCast (show monomDeg (m + 1) (fun j => e j + Fin.cons (α := fun _ => ℕ) b (fun l => (r' l).1) j) = monomDeg (m + 1) e + k by
                have h1 := monomDeg_add (m + 1) e (Fin.cons (α := fun _ => ℕ) b (fun j => (r' j).1))
                have h2 := xiDeg_succ m e (Fin.cons (α := fun _ => ℕ) b (fun j => (r' j).1))
                simp only [Fin.cons_zero, Fin.tail_cons] at h2
                rw [h1, h2, h])
                (monomClass RP (m + 1) (fun j => e j + Fin.cons (α := fun _ => ℕ) b (fun l => (r' l).1) j))
          else 0 := by
      rintro a _ rfl d hd hb; exact hreidx' d hd a hb
    have hpow_pos : 0 < 2 ^ (e 0) := Nat.one_le_pow _ _ (by omega)
    by_cases hk_ge : 2 ^ (e 0) ≤ k
    · -- Both `i = 0` and `i = 2^(e 0)` appear in LHS, and `r0 = 0`, `r0 = 1` appear in RHS
      have hLHS_two :
          (∑ i ∈ Finset.range (k + 1),
            if hcond : (i = 0 ∨ i = 2 ^ (e 0)) ∧ i ≤ k then
              let r0 : ℕ := if i = 0 then 0 else 1
              ∑ r' : Fin m → Fin (k - i + 1),
                if h' : xiDeg m (Fin.tail e) (fun j => (r' j).1) = k - i then
                  P (xiPowProd m (Fin.tail e) (fun j => (r' j).1)) (sq (k - i)) •
                    cohomologyCast (show monomDeg (m + 1) (fun j => e j + Fin.cons (α := fun _ => ℕ) r0 (fun l => (r' l).1) j) = monomDeg (m + 1) e + k by
                      have hmd := monomDeg_add (m + 1) e (Fin.cons (α := fun _ => ℕ) r0 (fun j => (r' j).1))
                      have hxs := xiDeg_succ m e (Fin.cons (α := fun _ => ℕ) r0 (fun j => (r' j).1))
                      simp only [Fin.cons_zero, Fin.tail_cons] at hxs
                      have hr0 : (2 ^ r0 - 1) * 2 ^ (e 0) = i := by
                        by_cases hi0 : i = 0
                        · simp [r0, hi0]
                        · have hi1 : i = 2 ^ (e 0) := by tauto
                          simp [r0, hi0, hi1]
                      have hik := hcond.2
                      rw [hmd, hxs, hr0, h']; omega)
                      (monomClass RP (m + 1) (fun j => e j + Fin.cons (α := fun _ => ℕ) r0 (fun l => (r' l).1) j))
                else 0
            else 0) =
          (∑ r' : Fin m → Fin (k + 1),
            if h : (2 ^ 0 - 1) * 2 ^ (e 0) + xiDeg m (Fin.tail e) (fun j => (r' j).1) = k then
              P (xiPowProd m (Fin.tail e) (fun j => (r' j).1)) (sq k) •
                cohomologyCast (show monomDeg (m + 1) (fun j => e j + Fin.cons (α := fun _ => ℕ) 0 (fun l => (r' l).1) j) = monomDeg (m + 1) e + k by
                  have h1 := monomDeg_add (m + 1) e (Fin.cons (α := fun _ => ℕ) 0 (fun j => (r' j).1))
                  have h2 := xiDeg_succ m e (Fin.cons (α := fun _ => ℕ) 0 (fun j => (r' j).1))
                  simp only [Fin.cons_zero, Fin.tail_cons] at h2; rw [h1, h2, h])
                  (monomClass RP (m + 1) (fun j => e j + Fin.cons (α := fun _ => ℕ) 0 (fun l => (r' l).1) j))
            else 0) +
          (∑ r' : Fin m → Fin (k + 1),
            if h : (2 ^ 1 - 1) * 2 ^ (e 0) + xiDeg m (Fin.tail e) (fun j => (r' j).1) = k then
              P (xiPowProd m (Fin.tail e) (fun j => (r' j).1)) (sq (k - 2 ^ (e 0))) •
                cohomologyCast (show monomDeg (m + 1) (fun j => e j + Fin.cons (α := fun _ => ℕ) 1 (fun l => (r' l).1) j) = monomDeg (m + 1) e + k by
                  have h1 := monomDeg_add (m + 1) e (Fin.cons (α := fun _ => ℕ) 1 (fun j => (r' j).1))
                  have h2 := xiDeg_succ m e (Fin.cons (α := fun _ => ℕ) 1 (fun j => (r' j).1))
                  simp only [Fin.cons_zero, Fin.tail_cons] at h2; rw [h1, h2, h])
                  (monomClass RP (m + 1) (fun j => e j + Fin.cons (α := fun _ => ℕ) 1 (fun l => (r' l).1) j))
            else 0) := by
        rw [Finset.sum_eq_add 0 (2 ^ (e 0))]
        · rw [dif_pos ⟨Or.inl rfl, Nat.zero_le k⟩, dif_pos ⟨Or.inr rfl, hk_ge⟩]
          dsimp only
          congr 1
          · exact hreidx_eq _ 0 (if_pos rfl) k (le_refl k) (by simp)
          · exact hreidx_eq _ 1 (if_neg (Nat.ne_of_gt hpow_pos)) (k - 2 ^ (e 0)) (Nat.sub_le _ _) (by omega)
        · exact Nat.ne_of_lt hpow_pos
        · intro i _ ⟨hi0, hi1⟩; simp [hi0, hi1]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_ge)) h
      rw [hLHS_two]
      symm
      rw [Finset.sum_eq_add (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) (⟨1, by omega⟩ : Fin (k + 1))]
      · congr 1
        · refine Finset.sum_congr rfl fun r' _ => ?_
          rw [hP_eval]; simp
        · refine Finset.sum_congr rfl fun r' _ => ?_
          rw [hP_eval]; simp [hk_ge]
      · intro h; have := Fin.mk.inj h; omega
      · intro r0 _ ⟨h0, h1⟩
        apply Finset.sum_eq_zero; intro r' _
        rw [hP_eval]
        have h0' : r0.1 ≠ 0 := fun hc => h0 (Fin.ext hc)
        have h1' : r0.1 ≠ 1 := fun hc => h1 (Fin.ext hc)
        simp [h0', h1']
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    · -- Only `i = 0` appears in LHS, and only `r0 = 0` survives in RHS
      have hLHS_one :
          (∑ i ∈ Finset.range (k + 1),
            if hcond : (i = 0 ∨ i = 2 ^ (e 0)) ∧ i ≤ k then
              let r0 : ℕ := if i = 0 then 0 else 1
              ∑ r' : Fin m → Fin (k - i + 1),
                if h' : xiDeg m (Fin.tail e) (fun j => (r' j).1) = k - i then
                  P (xiPowProd m (Fin.tail e) (fun j => (r' j).1)) (sq (k - i)) •
                    cohomologyCast (show monomDeg (m + 1) (fun j => e j + Fin.cons (α := fun _ => ℕ) r0 (fun l => (r' l).1) j) = monomDeg (m + 1) e + k by
                      have hmd := monomDeg_add (m + 1) e (Fin.cons (α := fun _ => ℕ) r0 (fun j => (r' j).1))
                      have hxs := xiDeg_succ m e (Fin.cons (α := fun _ => ℕ) r0 (fun j => (r' j).1))
                      simp only [Fin.cons_zero, Fin.tail_cons] at hxs
                      have hr0 : (2 ^ r0 - 1) * 2 ^ (e 0) = i := by
                        by_cases hi0 : i = 0
                        · simp [r0, hi0]
                        · have hi1 : i = 2 ^ (e 0) := by tauto
                          simp [r0, hi0, hi1]
                      have hik := hcond.2
                      rw [hmd, hxs, hr0, h']; omega)
                      (monomClass RP (m + 1) (fun j => e j + Fin.cons (α := fun _ => ℕ) r0 (fun l => (r' l).1) j))
                else 0
            else 0) =
          ∑ r' : Fin m → Fin (k + 1),
            if h : (2 ^ 0 - 1) * 2 ^ (e 0) + xiDeg m (Fin.tail e) (fun j => (r' j).1) = k then
              P (xiPowProd m (Fin.tail e) (fun j => (r' j).1)) (sq k) •
                cohomologyCast (show monomDeg (m + 1) (fun j => e j + Fin.cons (α := fun _ => ℕ) 0 (fun l => (r' l).1) j) = monomDeg (m + 1) e + k by
                  have h1 := monomDeg_add (m + 1) e (Fin.cons (α := fun _ => ℕ) 0 (fun j => (r' j).1))
                  have h2 := xiDeg_succ m e (Fin.cons (α := fun _ => ℕ) 0 (fun j => (r' j).1))
                  simp only [Fin.cons_zero, Fin.tail_cons] at h2; rw [h1, h2, h])
                  (monomClass RP (m + 1) (fun j => e j + Fin.cons (α := fun _ => ℕ) 0 (fun l => (r' l).1) j))
            else 0 := by
        rw [Finset.sum_eq_single 0]
        · rw [dif_pos ⟨Or.inl rfl, Nat.zero_le k⟩]
          dsimp only
          exact hreidx_eq _ 0 (if_pos rfl) k (le_refl k) (by simp)
        · intro i hi hi0
          rw [Finset.mem_range] at hi
          have hi1 : i ≠ 2 ^ (e 0) := by omega
          simp [hi0, hi1]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h
      rw [hLHS_one]
      symm
      rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1))]
      · refine Finset.sum_congr rfl fun r' _ => ?_
        rw [hP_eval]; simp
      · intro r0 _ h0
        apply Finset.sum_eq_zero; intro r' _
        rw [hP_eval]
        have h0' : r0.1 ≠ 0 := fun hc => h0 (Fin.ext hc)
        simp [h0', hk_ge]
      · intro h; exact absurd (Finset.mem_univ _) h

private lemma act_sqMonomial_monomClass
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {RP : RealProjectiveSpaceData} (hRP : RealProjectiveSpaceAxioms S RP)
    (m : ℕ) (I : List ℕ) (e : Fin m → ℕ) :
    α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩ (monomDeg m e) (monomClass RP m e) =
      ∑ r : Fin m → Fin (I.sum + 1),
        if h : xiDeg m e (fun j => (r j).1) = I.sum then
          P (xiPowProd m e (fun j => (r j).1)) (sqMonomial I) •
            cohomologyCast (by rw [monomDeg_add, h]) (monomClass RP m (fun j => e j + (r j).1))
        else 0 := by
  induction I generalizing e with
  | nil =>
    have h0 : (⟨sqMonomial [], sqMonomial_mem_degreePiece []⟩ : steenrodDegreePiece 0) =
        ⟨sq 0, sq_mem_degreePiece 0⟩ := by
      apply Subtype.ext; simp [sqMonomial, sq_zero]
    change α.act 0 ⟨sqMonomial [], sqMonomial_mem_degreePiece []⟩ _ _ = _
    rw [h0, hα.act_sq]
    simpa [sqMonomial, sq_zero] using sq_monomClass P hP hS hRP m e 0
  | cons k J ih =>
    have hmul : (⟨sqMonomial (k :: J), sqMonomial_mem_degreePiece (k :: J)⟩ :
        steenrodDegreePiece (k + J.sum)) =
        ⟨Specs.SteenrodAlgebra.sq k * sqMonomial J, by
          change sqMonomial (k :: J) ∈ steenrodDegreePiece (k + J.sum)
          exact sqMonomial_mem_degreePiece (k :: J)⟩ := rfl
    have hact := hα.act_mul k J.sum ⟨sq k, sq_mem_degreePiece k⟩
      ⟨sqMonomial J, sqMonomial_mem_degreePiece J⟩ (monomDeg m e) (monomClass RP m e)
      (by change sqMonomial (k :: J) ∈ steenrodDegreePiece (k + J.sum); exact sqMonomial_mem_degreePiece (k :: J))
    have hact' : α.act (k + J.sum) ⟨sqMonomial (k :: J), sqMonomial_mem_degreePiece (k :: J)⟩
        (monomDeg m e) (monomClass RP m e) =
        cohomologyCast (by omega : monomDeg m e + J.sum + k = monomDeg m e + (k + J.sum))
          (α.act k ⟨sq k, sq_mem_degreePiece k⟩ (monomDeg m e + J.sum)
            (α.act J.sum ⟨sqMonomial J, sqMonomial_mem_degreePiece J⟩ (monomDeg m e) (monomClass RP m e))) := by
      rw [← hact, cohomologyCast_trans]; rfl
    change α.act (k + J.sum) _ _ _ = _
    rw [hact', ih e, hα.act_sq, map_sum, map_sum]
    have hinner : ∀ r₂ : Fin m → Fin (J.sum + 1),
        cohomologyCast (by omega : monomDeg m e + J.sum + k = monomDeg m e + (k + J.sum))
          (S.sq k (monomDeg m e + J.sum)
            (if h₂ : xiDeg m e (fun j => (r₂ j).1) = J.sum then
              P (xiPowProd m e (fun j => (r₂ j).1)) (sqMonomial J) •
                cohomologyCast (by rw [monomDeg_add, h₂]) (monomClass RP m (fun j => e j + (r₂ j).1))
            else 0)) =
        if h₂ : xiDeg m e (fun j => (r₂ j).1) = J.sum then
          ∑ r₁ : Fin m → Fin (k + 1),
            if h₁ : xiDeg m (fun j => e j + (r₂ j).1) (fun j => (r₁ j).1) = k then
              (P (xiPowProd m (fun j => e j + (r₂ j).1) (fun j => (r₁ j).1)) (sq k) *
                P (xiPowProd m e (fun j => (r₂ j).1)) (sqMonomial J)) •
                cohomologyCast (by
                  have hadd1 := monomDeg_add m e (fun j => (r₂ j).1 + (r₁ j).1)
                  have hadd2 := monomDeg_add m (fun j => e j + (r₂ j).1) (fun j => (r₁ j).1)
                  have hadd3 := monomDeg_add m e (fun j => (r₂ j).1)
                  have heq : (fun j => e j + (r₂ j).1 + (r₁ j).1) =
                      (fun j => e j + ((r₂ j).1 + (r₁ j).1)) := by ext j; omega
                  rw [← heq, hadd2, hadd3, h₂, h₁]; omega)
                  (monomClass RP m (fun j => e j + ((r₂ j).1 + (r₁ j).1)))
            else 0
        else 0 := by
      intro r₂
      by_cases h₂ : xiDeg m e (fun j => (r₂ j).1) = J.sum
      · rw [dif_pos h₂, dif_pos h₂, map_smul, map_smul, sq_cohomologyCast,
          sq_monomClass P hP hS hRP m (fun j => e j + (r₂ j).1) k,
          map_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        by_cases h₁ : xiDeg m (fun j => e j + (r₂ j).1) (fun j => (r₁ j).1) = k
        · rw [dif_pos h₁, dif_pos h₁, map_smul, map_smul, smul_smul, mul_comm,
            cohomologyCast_trans, cohomologyCast_trans]
          congr 1
          have heq : (fun j => e j + (r₂ j).1 + (r₁ j).1) =
              (fun j => e j + ((r₂ j).1 + (r₁ j).1)) := by ext j; omega
          have hcast : ∀ {f g : Fin m → ℕ} (hfg : f = g) {d : ℕ} (hf : monomDeg m f = d)
              (hg : monomDeg m g = d),
              cohomologyCast hf (monomClass RP m f) = cohomologyCast hg (monomClass RP m g) := by
            intro f g hfg; subst hfg; intro _ _ _; rfl
          exact hcast heq _ _
        · rw [dif_neg h₁, dif_neg h₁, map_zero, map_zero, smul_zero]
      · rw [dif_neg h₂, dif_neg h₂, map_zero, map_zero]
    simp_rw [hinner]
    -- Expand RHS using `P_xiPowProd_mul` and match the double sum over `(r₂, r₁)` with `r = r₂ + r₁`
    have hRHS_expand :
        (∑ r : Fin m → Fin (k + J.sum + 1),
          if h : xiDeg m e (fun j => (r j).1) = k + J.sum then
            P (xiPowProd m e (fun j => (r j).1)) (Specs.SteenrodAlgebra.sq k * sqMonomial J) •
              cohomologyCast (by rw [monomDeg_add, h]) (monomClass RP m (fun j => e j + (r j).1))
          else 0) =
        ∑ r : Fin m → Fin (k + J.sum + 1),
          if h : xiDeg m e (fun j => (r j).1) = k + J.sum then
            ∑ r₂ ∈ Fintype.piFinset (fun j : Fin m => Finset.range ((r j).1 + 1)),
              (P (xiPowProd m (fun j => e j + r₂ j) (fun j => (r j).1 - r₂ j)) (Specs.SteenrodAlgebra.sq k) *
                P (xiPowProd m e r₂) (sqMonomial J)) •
                cohomologyCast (by rw [monomDeg_add, h]) (monomClass RP m (fun j => e j + (r j).1))
          else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs
      · rw [P_xiPowProd_mul P hP m e (fun j => (r j).1) (Specs.SteenrodAlgebra.sq k) (sqMonomial J), Finset.sum_smul]
      · rfl
    change _ = ∑ r : Fin m → Fin (k + J.sum + 1),
      if h : xiDeg m e (fun j => (r j).1) = k + J.sum then
        P (xiPowProd m e (fun j => (r j).1)) (Specs.SteenrodAlgebra.sq k * sqMonomial J) •
          cohomologyCast (by rw [monomDeg_add, h]) (monomClass RP m (fun j => e j + (r j).1))
      else 0
    rw [hRHS_expand]
    -- On both sides, `P` vanishes unless `xiDeg m e r₂ = J.sum` and `xiDeg m (e + r₂) r₁ = k`
    have hxi_split : ∀ (r₂ r₁ : Fin m → ℕ),
        xiDeg m e (fun j => r₂ j + r₁ j) =
          xiDeg m e r₂ + xiDeg m (fun j => e j + r₂ j) r₁ := by
      intro r₂ r₁
      have h1 := monomDeg_add m e (fun j => r₂ j + r₁ j)
      have h2 := monomDeg_add m (fun j => e j + r₂ j) r₁
      have h3 := monomDeg_add m e r₂
      have heq : (fun j => e j + (r₂ j + r₁ j)) = (fun j => e j + r₂ j + r₁ j) := by ext j; omega
      rw [heq] at h1; omega
    -- Convert both sides to sums over filtered pairs and match by bijection
    have hLHS_flat :
        (∑ r₂ : Fin m → Fin (J.sum + 1),
          if h₂ : xiDeg m e (fun j => (r₂ j).1) = J.sum then
            ∑ r₁ : Fin m → Fin (k + 1),
              if h₁ : xiDeg m (fun j => e j + (r₂ j).1) (fun j => (r₁ j).1) = k then
                (P (xiPowProd m (fun j => e j + (r₂ j).1) (fun j => (r₁ j).1)) (sq k) *
                  P (xiPowProd m e (fun j => (r₂ j).1)) (sqMonomial J)) •
                  cohomologyCast (by
                    have h1 := monomDeg_add m e (fun j => (r₂ j).1 + (r₁ j).1)
                    rw [h1, hxi_split, h₂, h₁]; omega :
                    monomDeg m (fun j => e j + ((r₂ j).1 + (r₁ j).1)) = monomDeg m e + (k + J.sum))
                    (monomClass RP m (fun j => e j + ((r₂ j).1 + (r₁ j).1)))
              else 0
          else 0) =
        ∑ p ∈ Finset.univ.filter (fun p : (Fin m → Fin (J.sum + 1)) × (Fin m → Fin (k + 1)) =>
            xiDeg m e (fun j => (p.1 j).1) = J.sum ∧
            xiDeg m (fun j => e j + (p.1 j).1) (fun j => (p.2 j).1) = k),
          if hp : xiDeg m e (fun j => (p.1 j).1) = J.sum ∧
              xiDeg m (fun j => e j + (p.1 j).1) (fun j => (p.2 j).1) = k then
            (P (xiPowProd m (fun j => e j + (p.1 j).1) (fun j => (p.2 j).1)) (sq k) *
              P (xiPowProd m e (fun j => (p.1 j).1)) (sqMonomial J)) •
              cohomologyCast (by
                have h1 := monomDeg_add m e (fun j => (p.1 j).1 + (p.2 j).1)
                rw [h1, hxi_split, hp.1, hp.2]; omega :
                monomDeg m (fun j => e j + ((p.1 j).1 + (p.2 j).1)) = monomDeg m e + (k + J.sum))
                (monomClass RP m (fun j => e j + ((p.1 j).1 + (p.2 j).1)))
          else 0 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      by_cases h₂ : xiDeg m e (fun j => (r₂ j).1) = J.sum
      · rw [dif_pos h₂]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        by_cases h₁ : xiDeg m (fun j => e j + (r₂ j).1) (fun j => (r₁ j).1) = k
        · rw [dif_pos h₁, if_pos ⟨h₂, h₁⟩, dif_pos ⟨h₂, h₁⟩]
        · rw [dif_neg h₁, if_neg (fun hc => h₁ hc.2)]
      · rw [dif_neg h₂]; symm; apply Finset.sum_eq_zero; intro r₁ _
        rw [if_neg (fun hc => h₂ hc.1)]
    rw [hLHS_flat]
    -- Flatten RHS into a sigma sum filtered by `xiDeg m e r₂ = J.sum ∧ xiDeg m (e + r₂) (r - r₂) = k`
    let S_rhs : Finset (Σ r : Fin m → Fin (k + J.sum + 1), Fin m → ℕ) :=
      (Finset.univ.sigma (fun r : Fin m → Fin (k + J.sum + 1) =>
        Fintype.piFinset (fun j : Fin m => Finset.range ((r j).1 + 1)))).filter
        (fun s => xiDeg m e s.2 = J.sum ∧
          xiDeg m (fun j => e j + s.2 j) (fun j => (s.1 j).1 - s.2 j) = k)
    have hRHS_flat :
        (∑ r : Fin m → Fin (k + J.sum + 1),
          if h : xiDeg m e (fun j => (r j).1) = k + J.sum then
            ∑ r₂ ∈ Fintype.piFinset (fun j : Fin m => Finset.range ((r j).1 + 1)),
              (P (xiPowProd m (fun j => e j + r₂ j) (fun j => (r j).1 - r₂ j)) (sq k) *
                P (xiPowProd m e r₂) (sqMonomial J)) •
                cohomologyCast (by rw [monomDeg_add, h]) (monomClass RP m (fun j => e j + (r j).1))
          else 0) =
        ∑ s ∈ S_rhs,
          if hs : xiDeg m e (fun j => (s.1 j).1) = k + J.sum then
            (P (xiPowProd m (fun j => e j + s.2 j) (fun j => (s.1 j).1 - s.2 j)) (sq k) *
              P (xiPowProd m e s.2) (sqMonomial J)) •
              cohomologyCast (by rw [monomDeg_add, hs]) (monomClass RP m (fun j => e j + (s.1 j).1))
          else 0 := by
      simp only [S_rhs, Finset.sum_filter, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : xiDeg m e (fun j => (r j).1) = k + J.sum
      · rw [dif_pos h]
        refine Finset.sum_congr rfl fun r₂ _ => ?_
        rw [dif_pos h]
        by_cases hcond : xiDeg m e r₂ = J.sum ∧
            xiDeg m (fun j => e j + r₂ j) (fun j => (r j).1 - r₂ j) = k
        · rw [if_pos hcond]
        · rw [if_neg hcond]
          by_cases h2 : xiDeg m e r₂ = J.sum
          · have h1 : xiDeg m (fun j => e j + r₂ j) (fun j => (r j).1 - r₂ j) ≠ k :=
              fun hc => hcond ⟨h2, hc⟩
            have hP0 := hP.graded _ k h1 _ (xiPowProd_mem_milnorDegreePiece _ _ _) _ (sq_mem_degreePiece k)
            rw [hP0, zero_mul, zero_smul]
          · have hP0 := hP.graded _ J.sum h2 _ (xiPowProd_mem_milnorDegreePiece _ _ _) _ (sqMonomial_mem_degreePiece J)
            rw [hP0, mul_zero, zero_smul]
      · rw [dif_neg h]; symm; apply Finset.sum_eq_zero; intro r₂ _
        rw [dif_neg h, ite_self]
    rw [hRHS_flat]
    -- Bijection between LHS filtered pairs `(r₂, r₁)` and RHS `S_rhs` `⟨r, r₂⟩`
    refine Finset.sum_bij
      (fun p hp =>
        let hcond := (Finset.mem_filter.mp hp).2
        ⟨fun j => ⟨(p.1 j).1 + (p.2 j).1, by
            have h1 := le_xiDeg_of_mem m e (fun l => (p.1 l).1 + (p.2 l).1) j
            rw [hxi_split, hcond.1, hcond.2] at h1; omega⟩,
          fun j => (p.1 j).1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      have hcond := (Finset.mem_filter.mp hp).2
      simp only [S_rhs, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
        Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun j => by omega, hcond.1, ?_⟩
      convert hcond.2 using 2; ext j; omega
    · intro p₁ _ p₂ _ heq
      have h2 : (fun j => (p₁.1 j).1) = (fun j => (p₂.1 j).1) := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have h1 : (fun j => (p₁.1 j).1 + (p₁.2 j).1) = (fun j => (p₂.1 j).1 + (p₂.2 j).1) := by
        have hfst := (Sigma.mk.inj_iff.mp heq).1
        ext j; exact congrArg Fin.val (congrFun hfst j)
      apply Prod.ext
      · ext j; exact congrFun h2 j
      · ext j
        have ha := congrFun h2 j
        have hb := congrFun h1 j
        omega
    · intro s hs
      simp only [S_rhs, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
        Fintype.mem_piFinset, Finset.mem_range] at hs
      rcases hs with ⟨hle, h2, h1⟩
      let r₂ : Fin m → Fin (J.sum + 1) := fun j => ⟨s.2 j, by
        have := le_xiDeg_of_mem m e s.2 j; omega⟩
      let r₁ : Fin m → Fin (k + 1) := fun j => ⟨(s.1 j).1 - s.2 j, by
        have := le_xiDeg_of_mem m (fun l => e l + s.2 l) (fun l => (s.1 l).1 - s.2 l) j; omega⟩
      refine ⟨(r₂, r₁), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h2, h1⟩
      · refine Sigma.ext ?_ (heq_of_eq rfl)
        ext j; change s.2 j + ((s.1 j).1 - s.2 j) = (s.1 j).1
        have := hle j; omega
    · intro p hp
      have hcond := (Finset.mem_filter.mp hp).2
      have htot : xiDeg m e (fun j => (p.1 j).1 + (p.2 j).1) = k + J.sum := by
        rw [hxi_split, hcond.1, hcond.2]; omega
      rw [dif_pos hcond, dif_pos htot]
      have hsub : (fun j => (p.1 j).1 + (p.2 j).1 - (p.1 j).1) = (fun j => (p.2 j).1) := by
        ext j; omega
      simp only [hsub]

/-- Main theorem of `RPAction`: the Steenrod action of any homogeneous `a ∈ A_d` on the
monomial class `∏_j x_j^{2^{e_j}} ∈ H^*( (ℝP^∞)^m ; ℤ₂)` is given by the Milnor pairing `P`. -/
theorem act_monomClass
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {RP : RealProjectiveSpaceData} (hRP : RealProjectiveSpaceAxioms S RP)
    (d : ℕ) (a : steenrodDegreePiece d) (m : ℕ) (e : Fin m → ℕ) :
    α.act d a (monomDeg m e) (monomClass RP m e) =
      ∑ r : Fin m → Fin (d + 1),
        if h : xiDeg m e (fun j => (r j).1) = d then
          P (xiPowProd m e (fun j => (r j).1)) a.1 •
            cohomologyCast (by rw [monomDeg_add, h]) (monomClass RP m (fun j => e j + (r j).1))
        else 0 := by
  rcases a with ⟨x, hx⟩
  refine Submodule.span_induction (p := fun x hx =>
      α.act d ⟨x, hx⟩ (monomDeg m e) (monomClass RP m e) =
        ∑ r : Fin m → Fin (d + 1),
          if h : xiDeg m e (fun j => (r j).1) = d then
            P (xiPowProd m e (fun j => (r j).1)) x •
              cohomologyCast (by rw [monomDeg_add, h]) (monomClass RP m (fun j => e j + (r j).1))
          else 0) ?_ ?_ ?_ ?_ hx
  · rintro x ⟨I, rfl, rfl⟩
    exact act_sqMonomial_monomClass P hP hS hα hRP m I e
  · have h0 : α.act d 0 (monomDeg m e) (monomClass RP m e) = 0 := by
      have hadd := hα.act_add d 0 0 (monomDeg m e) (monomClass RP m e)
      rw [add_zero] at hadd
      exact (add_left_eq_self).mp hadd.symm
    change α.act d 0 _ _ = _
    rw [h0]
    symm; apply Finset.sum_eq_zero; intro r _
    split_ifs <;> simp
  · intro x y hx hy ihx ihy
    have hadd := hα.act_add d ⟨x, hx⟩ ⟨y, hy⟩ (monomDeg m e) (monomClass RP m e)
    change α.act d (⟨x, hx⟩ + ⟨y, hy⟩) _ _ = _
    rw [hadd, ihx, ihy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs
    · rw [map_add, add_smul]
    · simp
  · intro c x hx ihx
    have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    rcases hc with rfl | rfl
    · have h0 : (⟨(0 : ZMod 2) • x, Submodule.smul_mem _ _ hx⟩ : steenrodDegreePiece d) = 0 := by
        apply Subtype.ext; simp
      rw [h0]
      have hact0 : α.act d 0 (monomDeg m e) (monomClass RP m e) = 0 := by
        have hadd := hα.act_add d 0 0 (monomDeg m e) (monomClass RP m e)
        rw [add_zero] at hadd
        exact (add_left_eq_self).mp hadd.symm
      rw [hact0]
      symm; apply Finset.sum_eq_zero; intro r _
      split_ifs <;> simp
    · simp only [one_smul]
      exact ihx

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.RPAction
