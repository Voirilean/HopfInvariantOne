import HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSplit
import HopfInvariantOne.Specs.SteenrodMilnorFacts
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum

/-!
# Milnor dual pairing evaluation for `M10M_SQFAM_COSET_SQUARING_CONG_ALG_EVAL`

For any `k ≥ 3`, `M : AdemRightMulMatrix k`, standard cycles `d₁ : StdCycle S α k` and
`d₂ : StdCycle S α (k + 1)`, and raw decomposition `raw : SquaringAlgDataRaw S α k hk M d₁ d₂`,
proves that the leading coefficient `raw.a0k ∈ A_{3·2^k}` satisfies
`P (η_k) raw.a0k = 1`, where `η_k = ξ₁^{3·2^k} + ξ₂^{2^k} ∈ A*_{3·2^k}`.

The key identity pairs `raw.hdecomp 0` with `q_k = ξ₁^{2^k} ξ₂^{2^k} ∈ A*_{2^{k+2}}` and
`raw.hdecomp (k + 1)` with `ξ₁^{2^{k+1}} ∈ A*_{2^{k+1}}`, then adds the two equations mod 2.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Eval.MilnorPairing

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSplit
open HopfInvariantOne.Specs.SteenrodMilnorFacts

/-- The Milnor dual functional `η_k = ξ₁^{3·2^k} + ξ₂^{2^k} ∈ A*_{3·2^k}` representing the
action on `y^{3·2^{k-1}} ∈ H^{3·2^k}(ℂP^∞; ℤ₂)`. -/
noncomputable def eta (k : ℕ) : MilnorDual :=
  (xi 1 : MilnorDual) ^ (3 * 2 ^ k) + (xi 2 : MilnorDual) ^ (2 ^ k)

/-- The test element `q_k = ξ₁^{2^k} ξ₂^{2^k} ∈ A*_{2^{k+2}}`. -/
noncomputable def qTest (k : ℕ) : MilnorDual :=
  (xi 1 : MilnorDual) ^ (2 ^ k) * (xi 2 : MilnorDual) ^ (2 ^ k)

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  calc x + x = 2 * x := (two_mul x).symm
    _ = 0 := by rw [h2, zero_mul]

private lemma zmod2_tensor_add_self (x : TensorProduct (ZMod 2) MilnorDual MilnorDual) :
    x + x = 0 := by
  have h : x + x = (2 : ZMod 2) • x := by rw [two_smul]
  rw [h, (by decide : (2 : ZMod 2) = 0), zero_smul]

lemma xi1_pow_eq (n : ℕ) :
    (xi 1 : MilnorDual) ^ n = MvPolynomial.monomial (Finsupp.single (1 : ℕ+) n) 1 := by
  rw [show (xi 1 : MilnorDual) = MvPolynomial.X (1 : ℕ+) from xi_pos Nat.one_pos]
  rw [MvPolynomial.X_pow_eq_monomial]

lemma xi2_pow_eq (n : ℕ) :
    (xi 2 : MilnorDual) ^ n = MvPolynomial.monomial (Finsupp.single (2 : ℕ+) n) 1 := by
  rw [show (xi 2 : MilnorDual) = MvPolynomial.X (2 : ℕ+) from xi_pos (by omega)]
  rw [MvPolynomial.X_pow_eq_monomial]

lemma one_mem_milnorDegreePiece : (1 : MilnorDual) ∈ milnorDegreePiece 0 :=
  MvPolynomial.isWeightedHomogeneous_one (ZMod 2) milnorVarDeg

lemma xi1_pow_mem_milnorDegreePiece (n : ℕ) :
    (xi 1 : MilnorDual) ^ n ∈ milnorDegreePiece n := by
  have hX : (xi 1 : MilnorDual) ∈ milnorDegreePiece 1 := by
    rw [xi_pos Nat.one_pos]
    exact MvPolynomial.isWeightedHomogeneous_X (ZMod 2) milnorVarDeg (1 : ℕ+)
  simpa [mul_one] using MvPolynomial.IsWeightedHomogeneous.pow hX n

lemma xi2_pow_mem_milnorDegreePiece (n : ℕ) :
    (xi 2 : MilnorDual) ^ n ∈ milnorDegreePiece (3 * n) := by
  have hX : (xi 2 : MilnorDual) ∈ milnorDegreePiece 3 := by
    rw [xi_pos (by omega)]
    exact MvPolynomial.isWeightedHomogeneous_X (ZMod 2) milnorVarDeg (2 : ℕ+)
  have hpow := MvPolynomial.IsWeightedHomogeneous.pow hX n
  simpa [mul_comm] using hpow

lemma eta_mem_milnorDegreePiece (k : ℕ) :
    eta k ∈ milnorDegreePiece (3 * 2 ^ k) :=
  Submodule.add_mem _ (xi1_pow_mem_milnorDegreePiece (3 * 2 ^ k))
    (xi2_pow_mem_milnorDegreePiece (2 ^ k))

lemma qTest_mem_milnorDegreePiece (k : ℕ) :
    qTest k ∈ milnorDegreePiece (2 ^ (k + 2)) := by
  have h := MvPolynomial.IsWeightedHomogeneous.mul
    (xi1_pow_mem_milnorDegreePiece (2 ^ k)) (xi2_pow_mem_milnorDegreePiece (2 ^ k))
  have hdeg : 2 ^ k + 3 * 2 ^ k = 2 ^ (k + 2) := by
    rw [Nat.pow_succ, Nat.pow_succ]; ring
  rwa [hdeg] at h

lemma milnorComul_xi1 :
    milnorComul (xi 1 : MilnorDual) =
      (xi 1 : MilnorDual) ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xi 1 : MilnorDual) := by
  rw [xi_pos Nat.one_pos, milnorComul, MvPolynomial.aeval_X]
  simp [Finset.sum_range_succ, xi_pos]

lemma milnorComul_xi2 :
    milnorComul (xi 2 : MilnorDual) =
      (xi 2 : MilnorDual) ⊗ₜ[ZMod 2] 1 +
      ((xi 1 : MilnorDual) ^ 2) ⊗ₜ[ZMod 2] (xi 1 : MilnorDual) +
      1 ⊗ₜ[ZMod 2] (xi 2 : MilnorDual) := by
  rw [xi_pos (by omega : 0 < 2), milnorComul, MvPolynomial.aeval_X]
  simp [Finset.sum_range_succ, xi_pos]

private lemma tensor_add_sq (u v : TensorProduct (ZMod 2) MilnorDual MilnorDual) :
    (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
  calc (u + v) ^ 2 = u * u + (u * v + u * v) + v * v := by ring
    _ = u ^ 2 + v ^ 2 := by rw [zmod2_tensor_add_self, add_zero, pow_two, pow_two]

lemma milnorComul_xi1_two_pow (s : ℕ) :
    milnorComul ((xi 1 : MilnorDual) ^ (2 ^ s)) =
      ((xi 1 : MilnorDual) ^ (2 ^ s)) ⊗ₜ[ZMod 2] 1 +
      1 ⊗ₜ[ZMod 2] ((xi 1 : MilnorDual) ^ (2 ^ s)) := by
  induction s with
  | zero => simpa using milnorComul_xi1
  | succ s ih =>
    rw [pow_succ, pow_mul, map_pow, ih, tensor_add_sq,
      Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow]
    simp only [one_pow, ← pow_mul]

lemma milnorComul_xi2_two_pow (s : ℕ) :
    milnorComul ((xi 2 : MilnorDual) ^ (2 ^ s)) =
      ((xi 2 : MilnorDual) ^ (2 ^ s)) ⊗ₜ[ZMod 2] 1 +
      ((xi 1 : MilnorDual) ^ (2 ^ (s + 1))) ⊗ₜ[ZMod 2] ((xi 1 : MilnorDual) ^ (2 ^ s)) +
      1 ⊗ₜ[ZMod 2] ((xi 2 : MilnorDual) ^ (2 ^ s)) := by
  induction s with
  | zero => simpa using milnorComul_xi2
  | succ s ih =>
    rw [pow_succ, pow_mul, map_pow, ih, tensor_add_sq, tensor_add_sq,
      Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_pow]
    simp only [one_pow, ← pow_mul]
    have hpow : 2 ^ s * 2 * 2 = 2 ^ (s + 2) := by rw [← pow_succ, ← pow_succ]
    have hpow1 : 2 ^ (s + 1) * 2 = 2 ^ (s + 2) := by rw [← pow_succ]
    rw [hpow1]

lemma milnorComul_eta (k : ℕ) :
    milnorComul (eta k) =
      eta k ⊗ₜ[ZMod 2] 1 +
      ((xi 1 : MilnorDual) ^ (2 ^ k)) ⊗ₜ[ZMod 2] ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) +
      1 ⊗ₜ[ZMod 2] eta k := by
  have h3 : 3 * 2 ^ k = 2 ^ (k + 1) + 2 ^ k := by rw [pow_succ]; ring
  unfold eta
  rw [map_add, h3, pow_add, map_mul, milnorComul_xi1_two_pow (k + 1),
    milnorComul_xi1_two_pow k, milnorComul_xi2_two_pow k]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    ← pow_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
  have hcancel :
      (((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) ⊗ₜ[ZMod 2] ((xi 1 : MilnorDual) ^ (2 ^ k))) +
      (((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) ⊗ₜ[ZMod 2] ((xi 1 : MilnorDual) ^ (2 ^ k))) = 0 :=
    zmod2_tensor_add_self _
  have hcomm : 2 ^ k + 2 ^ (k + 1) = 2 ^ (k + 1) + 2 ^ k := add_comm _ _
  calc _ = ((xi 1 : MilnorDual) ^ (2 ^ (k + 1) + 2 ^ k)) ⊗ₜ[ZMod 2] 1 +
           ((xi 2 : MilnorDual) ^ (2 ^ k)) ⊗ₜ[ZMod 2] 1 +
           (((xi 1 : MilnorDual) ^ (2 ^ k)) ⊗ₜ[ZMod 2] ((xi 1 : MilnorDual) ^ (2 ^ (k + 1)))) +
           (1 ⊗ₜ[ZMod 2] ((xi 1 : MilnorDual) ^ (2 ^ (k + 1) + 2 ^ k)) +
            1 ⊗ₜ[ZMod 2] ((xi 2 : MilnorDual) ^ (2 ^ k))) +
           ((((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) ⊗ₜ[ZMod 2] ((xi 1 : MilnorDual) ^ (2 ^ k))) +
            (((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) ⊗ₜ[ZMod 2] ((xi 1 : MilnorDual) ^ (2 ^ k)))) := by
        abel
    _ = _ := by rw [hcancel, add_zero]

lemma milnorComul_qTest (k : ℕ) :
    milnorComul (qTest k) =
      qTest k ⊗ₜ[ZMod 2] 1 +
      eta k ⊗ₜ[ZMod 2] ((xi 1 : MilnorDual) ^ (2 ^ k)) +
      ((xi 1 : MilnorDual) ^ (2 ^ k)) ⊗ₜ[ZMod 2] ((xi 2 : MilnorDual) ^ (2 ^ k)) +
      ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) ⊗ₜ[ZMod 2] ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) +
      1 ⊗ₜ[ZMod 2] qTest k := by
  have h3 : 2 ^ k + 2 ^ (k + 1) = 3 * 2 ^ k := by rw [pow_succ]; ring
  have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
  unfold qTest eta
  rw [map_mul, milnorComul_xi1_two_pow k, milnorComul_xi2_two_pow k]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    ← pow_add, TensorProduct.add_tmul, h3, h2]
  abel

lemma milnorComul_xi1_pow (N : ℕ) :
    milnorComul ((xi 1 : MilnorDual) ^ N) =
      ∑ j ∈ Finset.range (N + 1),
        (((xi 1 : MilnorDual) ^ j) ⊗ₜ[ZMod 2] ((xi 1 : MilnorDual) ^ (N - j))) *
          (Nat.choose N j : TensorProduct (ZMod 2) MilnorDual MilnorDual) := by
  rw [map_pow, milnorComul_xi1, add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_mul_tmul]
  simp only [one_pow, mul_one, one_mul]

private lemma evalTensorPairing_tmul
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (a b : SteenrodAlgebra) (p q : MilnorDual) :
    evalTensorPairing P a b (p ⊗ₜ[ZMod 2] q) = P p a * P q b := rfl

private lemma evalTensorPairing_mul_natCast
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (a b : SteenrodAlgebra)
    (x : TensorProduct (ZMod 2) MilnorDual MilnorDual) (c : ℕ) :
    evalTensorPairing P a b
        (x * (c : TensorProduct (ZMod 2) MilnorDual MilnorDual)) =
      (c : ZMod 2) • evalTensorPairing P a b x := by
  have hcast : (c : TensorProduct (ZMod 2) MilnorDual MilnorDual) =
      algebraMap (ZMod 2) _ (c : ZMod 2) := by rw [map_natCast]
  rw [hcast, mul_comm, ← Algebra.smul_def, map_smul]

lemma P_xi1_pow_sq (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (r m : ℕ) :
    P ((xi 1 : MilnorDual) ^ r) (sq m) = if r = m then 1 else 0 := by
  rw [xi1_pow_eq r, hP.monomial_sq]
  by_cases h : r = m
  · subst h; simp
  · simp only [h, if_false]
    refine if_neg fun hh => h ?_
    have := congrArg (fun f : ℕ+ →₀ ℕ => f 1) hh
    simpa using this

lemma P_xi2_pow_sq (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) {r : ℕ} (hr : 0 < r) (m : ℕ) :
    P ((xi 2 : MilnorDual) ^ r) (sq m) = 0 := by
  rw [xi2_pow_eq r, hP.monomial_sq]
  refine if_neg fun hh => ?_
  have := congrArg (fun f : ℕ+ →₀ ℕ => f 2) hh
  simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : ℕ+) ≠ 2)] at this
  omega

lemma P_eta_sq (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (k : ℕ) :
    P (eta k) (sq (3 * 2 ^ k)) = 1 := by
  unfold eta
  rw [map_add, LinearMap.add_apply, P_xi1_pow_sq P hP,
    P_xi2_pow_sq P hP (Nat.two_pow_pos k)]
  simp

lemma P_xi1_pow_mul_sq (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (N m : ℕ) (hm : m ≤ N) (a : SteenrodAlgebra) :
    P ((xi 1 : MilnorDual) ^ N) (a * Specs.SteenrodAlgebra.sq m) =
      (Nat.choose N (N - m) : ZMod 2) • P ((xi 1 : MilnorDual) ^ (N - m)) a := by
  rw [hP.coprod, milnorComul_xi1_pow N, map_sum]
  have hterm : ∀ j ∈ Finset.range (N + 1),
      evalTensorPairing P a (Specs.SteenrodAlgebra.sq m)
          ((((xi 1 : MilnorDual) ^ j) ⊗ₜ[ZMod 2] ((xi 1 : MilnorDual) ^ (N - j))) *
            (Nat.choose N j : TensorProduct (ZMod 2) MilnorDual MilnorDual)) =
        (Nat.choose N j : ZMod 2) •
          (P ((xi 1 : MilnorDual) ^ j) a * (if N - j = m then 1 else 0)) := by
    intro j _
    rw [evalTensorPairing_mul_natCast, evalTensorPairing_tmul, P_xi1_pow_sq P hP]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single (N - m)]
  · have hsub : N - (N - m) = m := by omega
    rw [hsub, if_pos rfl, mul_one]
  · intro j hj hjne
    have hjlt : j < N + 1 := Finset.mem_range.mp hj
    have hjm : N - j ≠ m := by omega
    rw [if_neg hjm, mul_zero, smul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma poly_add_self (p : Polynomial (ZMod 2)) : p + p = 0 := by
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
  exact zmod2_add_self _

private lemma X_add_one_pow_two_pow (i : ℕ) :
    (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ i) = Polynomial.X ^ (2 ^ i) + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, pow_two]
    let q : Polynomial (ZMod 2) := Polynomial.X ^ (2 ^ i)
    have h1 : (q + 1) * (q + 1) = q * q + (q + q) + 1 := by ring
    change (q + 1) * (q + 1) = Polynomial.X ^ (2 ^ i * 2) + 1
    rw [h1, poly_add_self q, add_zero]
    dsimp only [q]
    rw [← pow_add, mul_two]

private lemma choose_two_pow_add_one_zmod2 (m d : ℕ) (hm : 1 ≤ m) :
    (Nat.choose (2 ^ m + 1) d : ZMod 2) =
      if d = 0 ∨ d = 1 ∨ d = 2 ^ m ∨ d = 2 ^ m + 1 then 1 else 0 := by
  have hpoly : (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ m + 1) =
      Polynomial.X ^ (2 ^ m + 1) + Polynomial.X ^ (2 ^ m) + Polynomial.X + 1 := by
    rw [pow_add, X_add_one_pow_two_pow, pow_one, add_mul, mul_add, mul_one, one_mul,
      show Polynomial.X ^ (2 ^ m) * Polynomial.X = Polynomial.X ^ (2 ^ m + 1) from by
        rw [← pow_succ]]
    ring
  have hcoeff := congrArg (fun p : Polynomial (ZMod 2) => p.coeff d) hpoly
  dsimp only at hcoeff
  rw [Polynomial.coeff_X_add_one_pow] at hcoeff
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_one] at hcoeff
  rw [hcoeff]
  by_cases h0 : d = 0
  · subst h0; simp [show (2 ^ m + 1 : ℕ) ≠ 0 by omega, show (0 : ℕ) ≠ 2 ^ m by omega]
  · by_cases h1 : d = 1
    · subst h1; simp [show (2 ^ m + 1 : ℕ) ≠ 1 by omega, show (1 : ℕ) ≠ 2 ^ m by omega]
    · by_cases h2 : d = 2 ^ m
      · subst h2
        simp [show 2 ^ m + 1 ≠ 2 ^ m by omega, show (1 : ℕ) ≠ 2 ^ m by omega,
          show 2 ^ m ≠ 0 by omega]
      · by_cases h3 : d = 2 ^ m + 1
        · subst h3
          simp [show 2 ^ m ≠ 2 ^ m + 1 by omega, show (1 : ℕ) ≠ 2 ^ m + 1 by omega,
            show 2 ^ m + 1 ≠ 0 by omega]
        · have hne1 : 1 ≠ d := fun h => h1 h.symm
          have hne2 : 2 ^ m ≠ d := fun h => h2 h.symm
          have hne3 : 2 ^ m + 1 ≠ d := fun h => h3 h.symm
          simp [h0, h1, h2, h3, hne1, hne2, hne3]

private lemma d1Free_stdCycle_eq {S : SteenrodSquareOperations} {α : SteenrodAction S} {m : ℕ}
    (d : StdCycle S α m) :
    ∑ r ∈ Finset.range (m + 1), d.z r * Specs.SteenrodAlgebra.sq (2 ^ r) = 0 := by
  classical
  have hd1 := d.hz.1
  unfold d1Free at hd1
  simp only [Finsupp.lsum_apply, LinearMap.coe_mk, AddHom.coe_mk] at hd1
  rw [Finsupp.sum] at hd1
  have hsub : d.z.support ⊆ Finset.range (m + 1) := by
    intro r hr; rw [Finset.mem_range]; by_contra hge
    exact Finsupp.mem_support_iff.mp hr (d.hcut r (by rw [d.hJk]; omega))
  rw [← Finset.sum_subset hsub]
  · exact hd1
  · intro r _ hr; rw [Finsupp.not_mem_support_iff.mp hr, zero_mul]

/-- For any `StdCycle S α m` with `m ≥ 2`, `P(ξ₁^{2^m}, d.z 0) = 1`. -/
lemma P_xi1_stdCycle_zero (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {m : ℕ} (hm : 2 ≤ m) (d : StdCycle S α m) :
    P ((xi 1 : MilnorDual) ^ (2 ^ m)) (d.z 0) = 1 := by
  have hterm : ∀ r ∈ Finset.range (m + 1),
      P ((xi 1 : MilnorDual) ^ (2 ^ m + 1)) (d.z r * Specs.SteenrodAlgebra.sq (2 ^ r)) =
        (Nat.choose (2 ^ m + 1) (2 ^ m + 1 - 2 ^ r) : ZMod 2) •
          P ((xi 1 : MilnorDual) ^ (2 ^ m + 1 - 2 ^ r)) (d.z r) := fun r hr =>
    P_xi1_pow_mul_sq P hP (2 ^ m + 1) (2 ^ r)
      (by
        have hle : 2 ^ r ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by
          have := Finset.mem_range.mp hr; omega)
        omega) (d.z r)
  have hmid : ∑ r ∈ Finset.range (m - 1),
      (Nat.choose (2 ^ m + 1) (2 ^ m + 1 - 2 ^ (r + 1)) : ZMod 2) •
        P ((xi 1 : MilnorDual) ^ (2 ^ m + 1 - 2 ^ (r + 1))) (d.z (r + 1)) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrlt : r + 1 < m := by have := Finset.mem_range.mp hr; omega
    have h2ge : 2 ≤ 2 ^ (r + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2lt : 2 ^ (r + 1) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) hrlt
    rw [choose_two_pow_add_one_zmod2 m _ (by omega), if_neg (by omega), zero_smul]
  have hm_eq : m = (m - 1) + 1 := by omega
  have hsum_m : ∑ r ∈ Finset.range m,
      (Nat.choose (2 ^ m + 1) (2 ^ m + 1 - 2 ^ r) : ZMod 2) •
        P ((xi 1 : MilnorDual) ^ (2 ^ m + 1 - 2 ^ r)) (d.z r) =
      P ((xi 1 : MilnorDual) ^ (2 ^ m)) (d.z 0) := by
    rw [show Finset.range m = Finset.range ((m - 1) + 1) from congrArg Finset.range hm_eq,
      Finset.sum_range_succ', hmid, zero_add]
    have h0 : 2 ^ m + 1 - 2 ^ 0 = 2 ^ m := by simp
    rw [h0, choose_two_pow_add_one_zmod2 m (2 ^ m) (by omega), if_pos (by omega), one_smul]
  have hsum2 := congrArg (P ((xi 1 : MilnorDual) ^ (2 ^ m + 1))) (d1Free_stdCycle_eq d)
  rw [map_zero, map_sum, Finset.sum_congr rfl hterm, Finset.sum_range_succ, hsum_m] at hsum2
  have htop_sub : 2 ^ m + 1 - 2 ^ m = 1 := by omega
  rw [htop_sub, choose_two_pow_add_one_zmod2 m 1 (by omega), if_pos (by omega), one_smul,
    d.hstd, P_xi1_pow_sq P hP 1 1, if_pos rfl] at hsum2
  have h := congrArg (· + (1 : ZMod 2)) hsum2
  simpa [add_assoc, zmod2_add_self] using h

/-- Pairing a `C_0''` sum of degree `2^{k+1} + 1` with `ξ₁^{2^{k+1}+1}` extracts only the
`i = 0` and `i = k + 1` coordinates. -/
private lemma P_xi1_C0''_sum (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) {k : ℕ} (hk : 3 ≤ k)
    (f : Fin (2 * (k + 1)) → SteenrodAlgebra)
    (hf0 : ∀ i : Fin (2 * (k + 1)), 2 ^ (k + 1) + 1 < degC0'' k i → f i = 0) :
    P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1) + 1))
        (∑ i : Fin (2 * (k + 1)), f i * Specs.SteenrodAlgebra.sq (degC0'' k i)) =
      P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) (f ⟨0, by omega⟩) +
      P 1 (f ⟨k + 1, by omega⟩) := by
  rw [map_sum]
  let i0 : Fin (2 * (k + 1)) := ⟨0, by omega⟩
  let ik : Fin (2 * (k + 1)) := ⟨k + 1, by omega⟩
  have hne : i0 ≠ ik := by intro h; have := congrArg Fin.val h; dsimp [i0, ik] at this; omega
  have hzero : ∀ i : Fin (2 * (k + 1)), i ≠ i0 → i ≠ ik →
      P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1) + 1)) (f i * Specs.SteenrodAlgebra.sq (degC0'' k i)) = 0 := by
    intro i hi0 hik
    by_cases hlt : i.1 < k + 1
    · have hi1 : 1 ≤ i.1 := by
        by_contra h0; exact hi0 (Fin.ext (by dsimp [i0]; omega))
      have hd : degC0'' k i = 2 ^ i.1 := by simp [degC0'' , hlt]
      have h2ge : 2 ≤ 2 ^ i.1 := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ i.1 := Nat.pow_le_pow_right (by norm_num) hi1
      have h2lt : 2 ^ i.1 < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) hlt
      rw [hd, P_xi1_pow_mul_sq P hP _ _ (by omega),
        choose_two_pow_add_one_zmod2 (k + 1) _ (by omega), if_neg (by omega), zero_smul]
    · have hgt : k + 1 < i.1 := by
        have hne' : i.1 ≠ k + 1 := fun h => hik (Fin.ext h)
        omega
      have hd : degC0'' k i = 2 ^ (k + 1) + 2 ^ (i.1 - (k + 1)) := by
        simp [degC0'', hlt]
      have h2ge : 2 ≤ 2 ^ (i.1 - (k + 1)) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (i.1 - (k + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [hf0 i (by rw [hd]; omega), zero_mul, map_zero]
  rw [Finset.sum_eq_add i0 ik hne (fun i _ hne' => hzero i hne'.1 hne'.2)
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
  have hd0 : degC0'' k i0 = 1 := by simp [degC0'', i0]
  have hdk : degC0'' k ik = 2 ^ (k + 1) + 1 := by simp [degC0'', ik]
  rw [hd0, hdk, P_xi1_pow_mul_sq P hP _ 1 (by omega),
    P_xi1_pow_mul_sq P hP _ (2 ^ (k + 1) + 1) (le_refl _)]
  have hsub0 : 2 ^ (k + 1) + 1 - 1 = 2 ^ (k + 1) := by omega
  have hsubk : 2 ^ (k + 1) + 1 - (2 ^ (k + 1) + 1) = 0 := by omega
  rw [hsub0, hsubk, choose_two_pow_add_one_zmod2 (k + 1) (2 ^ (k + 1)) (by omega),
    choose_two_pow_add_one_zmod2 (k + 1) 0 (by omega), if_pos (by omega), if_pos (by omega),
    one_smul, one_smul, pow_zero]

private lemma P_xi1_adem_row0 (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) {k : ℕ} (hk : 3 ≤ k) (M : AdemRightMulMatrix k) :
    P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) (M.entry ⟨0, by omega⟩ ⟨0, by omega⟩) +
      P 1 (M.entry ⟨0, by omega⟩ ⟨k + 1, by omega⟩) = 1 := by
  have h := congrArg (P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1) + 1))) (M.hadem ⟨0, by omega⟩)
  have hlhs : P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1) + 1))
      (Specs.SteenrodAlgebra.sq (2 ^ 0) * Specs.SteenrodAlgebra.sq (2 ^ (k + 1))) = 1 := by
    rw [P_xi1_pow_mul_sq P hP _ (2 ^ (k + 1)) (by omega)]
    have hsub : 2 ^ (k + 1) + 1 - 2 ^ (k + 1) = 1 := by omega
    rw [hsub, choose_two_pow_add_one_zmod2 (k + 1) 1 (by omega), if_pos (by omega),
      one_smul, pow_zero, P_xi1_pow_sq P hP 1 1, if_pos rfl]
  rw [hlhs, P_xi1_C0''_sum P hP hk _ (fun i hi => (M.hdeg ⟨0, by omega⟩ i).1 (by
    simpa [pow_zero, add_comm] using hi))] at h
  exact h.symm

private lemma P_qTest_mul (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (k : ℕ) (a b : SteenrodAlgebra) :
    P (qTest k) (a * b) =
      P (qTest k) a * P 1 b +
      P (eta k) a * P ((xi 1 : MilnorDual) ^ (2 ^ k)) b +
      P ((xi 1 : MilnorDual) ^ (2 ^ k)) a * P ((xi 2 : MilnorDual) ^ (2 ^ k)) b +
      P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) a * P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) b +
      P 1 a * P (qTest k) b := by
  rw [hP.coprod, milnorComul_qTest k]
  simp only [map_add, evalTensorPairing_tmul]

private lemma P_xi1_two_pow_mul (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (s : ℕ) (a b : SteenrodAlgebra) :
    P ((xi 1 : MilnorDual) ^ (2 ^ s)) (a * b) =
      P ((xi 1 : MilnorDual) ^ (2 ^ s)) a * P 1 b +
      P 1 a * P ((xi 1 : MilnorDual) ^ (2 ^ s)) b := by
  rw [hP.coprod, milnorComul_xi1_two_pow s]
  simp only [map_add, evalTensorPairing_tmul]

private lemma P_xi2_two_pow_mul (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (s : ℕ) (a b : SteenrodAlgebra) :
    P ((xi 2 : MilnorDual) ^ (2 ^ s)) (a * b) =
      P ((xi 2 : MilnorDual) ^ (2 ^ s)) a * P 1 b +
      P ((xi 1 : MilnorDual) ^ (2 ^ (s + 1))) a * P ((xi 1 : MilnorDual) ^ (2 ^ s)) b +
      P 1 a * P ((xi 2 : MilnorDual) ^ (2 ^ s)) b := by
  rw [hP.coprod, milnorComul_xi2_two_pow s]
  simp only [map_add, evalTensorPairing_tmul]

/-- Main algebraic evaluation theorem: for any `raw : SquaringAlgDataRaw`,
`P (η_k) raw.a0k = 1`. -/
theorem P_eta_a0k_eq_one (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {k : ℕ} (hk : 3 ≤ k) (M : AdemRightMulMatrix k)
    (d₁ : StdCycle S α k) (d₂ : StdCycle S α (k + 1))
    (raw : SquaringAlgDataRaw S α k hk M d₁ d₂) :
    P (eta k) raw.a0k = 1 := by
  let i0 : Fin (2 * (k + 1)) := ⟨0, by omega⟩
  let ik : Fin (2 * (k + 1)) := ⟨k + 1, by omega⟩
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have h2k2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_succ, pow_succ]; ring
  -- 1. Evaluate `P (qTest k)` on `raw.hdecomp i0`
  have h0 := congrArg (P (qTest k)) (raw.hdecomp i0)
  rw [map_add, map_add, map_sum] at h0
  -- 1a. LHS of h0: `P (qTest k) (rhoKSucc k M d₂.z i0)`
  have hlhs0 : P (qTest k) (rhoKSucc k M d₂.z i0) =
      P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) (d₂.z 0) *
        P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) (M.entry ⟨0, by omega⟩ i0) := by
    unfold rhoKSucc
    rw [map_sum, Finset.sum_eq_single ⟨0, by omega⟩]
    · dsimp only
      rw [P_qTest_mul P hP k]
      have hd20 : d₂.z 0 ∈ steenrodDegreePiece (2 ^ (k + 1)) := by
        have h := (d₂.hN 0).2; rw [d₂.hNk, pow_zero] at h; simpa using h
      rw [hP.graded (2 ^ (k + 2)) (2 ^ (k + 1)) (by omega) _ (qTest_mem_milnorDegreePiece k) _ hd20,
        hP.graded (3 * 2 ^ k) (2 ^ (k + 1)) (by omega) _ (eta_mem_milnorDegreePiece k) _ hd20,
        hP.graded (2 ^ k) (2 ^ (k + 1)) (by omega) _ (xi1_pow_mem_milnorDegreePiece _) _ hd20,
        hP.graded 0 (2 ^ (k + 1)) (by omega) _ one_mem_milnorDegreePiece _ hd20]
      simp
    · intro r _ hrne
      have hr1 : 1 ≤ r.1 := by
        by_contra h0'; exact hrne (Fin.ext (by dsimp only; omega))
      have hd2r : d₂.z r.1 ∈ steenrodDegreePiece (2 ^ (k + 1) + 1 - 2 ^ r.1) := by
        have h := (d₂.hN r.1).2; rwa [d₂.hNk] at h
      have h2r_ge : 2 ≤ 2 ^ r.1 := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ r.1 := Nat.pow_le_pow_right (by norm_num) hr1
      have h2r_le : 2 ^ r.1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2r_ne : 2 ^ r.1 ≠ 2 ^ k + 1 := by
        have hne_odd : 2 ^ r.1 % 2 = 0 := by
          obtain ⟨r', hr'⟩ : ∃ r', r.1 = r' + 1 := ⟨r.1 - 1, by omega⟩
          rw [hr', pow_succ]; omega
        have hodd : (2 ^ k + 1) % 2 = 1 := by
          have : 2 ^ k = 2 * 2 ^ (k - 1) := by
            rw [← pow_succ', show k - 1 + 1 = k by omega]
          omega
        omega
      rw [P_qTest_mul P hP k,
        hP.graded (2 ^ (k + 2)) _ (by omega) _ (qTest_mem_milnorDegreePiece k) _ hd2r,
        hP.graded (3 * 2 ^ k) _ (by omega) _ (eta_mem_milnorDegreePiece k) _ hd2r,
        hP.graded (2 ^ k) _ (by omega) _ (xi1_pow_mem_milnorDegreePiece _) _ hd2r,
        hP.graded (2 ^ (k + 1)) _ (by omega) _ (xi1_pow_mem_milnorDegreePiece _) _ hd2r,
        hP.graded 0 _ (by omega) _ one_mem_milnorDegreePiece _ hd2r]
      simp
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  -- 1b. Term 1 of RHS of h0: `P (qTest k) (raw.a0k * iotaK k d₁.z i0) = P (eta k) raw.a0k`
  have hrhs0_1 : P (qTest k) (raw.a0k * iotaK k d₁.z i0) = P (eta k) raw.a0k := by
    have hiota : iotaK k d₁.z i0 = d₁.z 0 := by simp [iotaK, i0]
    rw [hiota, P_qTest_mul P hP k]
    have hd10 : d₁.z 0 ∈ steenrodDegreePiece (2 ^ k) := by
      have h := (d₁.hN 0).2; rw [d₁.hNk, pow_zero] at h; simpa using h
    rw [hP.graded (2 ^ (k + 2)) (3 * 2 ^ k) (by omega) _ (qTest_mem_milnorDegreePiece k) _ raw.ha0k,
      hP.graded (2 ^ k) (3 * 2 ^ k) (by omega) _ (xi1_pow_mem_milnorDegreePiece _) _ raw.ha0k,
      hP.graded (2 ^ (k + 1)) (3 * 2 ^ k) (by omega) _ (xi1_pow_mem_milnorDegreePiece _) _ raw.ha0k,
      hP.graded 0 (3 * 2 ^ k) (by omega) _ one_mem_milnorDegreePiece _ raw.ha0k,
      P_xi1_stdCycle_zero P hP (by omega) d₁]
    simp
  -- 1c. Term 2 of RHS of h0: `P (qTest k) (raw.a0k' * rhoK k M d₁.z i0) = 0`
  have hrhs0_2 : P (qTest k) (raw.a0k' * rhoK k M d₁.z i0) = 0 := by
    rw [P_qTest_mul P hP k,
      hP.graded (2 ^ (k + 2)) (2 ^ k) (by omega) _ (qTest_mem_milnorDegreePiece k) _ raw.ha0k',
      hP.graded (3 * 2 ^ k) (2 ^ k) (by omega) _ (eta_mem_milnorDegreePiece k) _ raw.ha0k',
      hP.graded (2 ^ (k + 1)) (2 ^ k) (by omega) _ (xi1_pow_mem_milnorDegreePiece _) _ raw.ha0k',
      hP.graded 0 (2 ^ k) (by omega) _ one_mem_milnorDegreePiece _ raw.ha0k']
    simp only [zero_mul, zero_add, add_zero]
    have hxi2 : P ((xi 2 : MilnorDual) ^ (2 ^ k)) (rhoK k M d₁.z i0) = 0 := by
      unfold rhoK
      rw [map_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hd1r : d₁.z r.1 ∈ steenrodDegreePiece (2 ^ k + 1 - 2 ^ r.1) := by
        have h := (d₁.hN r.1).2; rwa [d₁.hNk] at h
      have h2r_le : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2r_pos : 0 < 2 ^ r.1 := Nat.two_pow_pos r.1
      rw [P_xi2_two_pow_mul P hP k,
        hP.graded (3 * 2 ^ k) _ (by omega) _ (xi2_pow_mem_milnorDegreePiece _) _ hd1r,
        hP.graded (2 ^ (k + 1)) _ (by omega) _ (xi1_pow_mem_milnorDegreePiece _) _ hd1r,
        hP.graded 0 _ (by omega) _ one_mem_milnorDegreePiece _ hd1r]
      simp
    rw [hxi2, mul_zero]
  -- 2. Evaluate `P (ξ₁^{2^{k+1}})` on `raw.hdecomp ik`
  have hk_eq := congrArg (P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1)))) (raw.hdecomp ik)
  rw [map_add, map_add, map_sum] at hk_eq
  -- 2a. LHS of hk_eq: `P (ξ₁^{2^{k+1}}) (rhoKSucc k M d₂.z ik)`
  have hlhsk : P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) (rhoKSucc k M d₂.z ik) =
      P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) (d₂.z 0) * P 1 (M.entry ⟨0, by omega⟩ ik) := by
    unfold rhoKSucc
    rw [map_sum, Finset.sum_eq_single ⟨0, by omega⟩]
    · dsimp only
      rw [P_xi1_two_pow_mul P hP (k + 1)]
      have hd20 : d₂.z 0 ∈ steenrodDegreePiece (2 ^ (k + 1)) := by
        have h := (d₂.hN 0).2; rw [d₂.hNk, pow_zero] at h; simpa using h
      rw [hP.graded 0 (2 ^ (k + 1)) (by omega) _ one_mem_milnorDegreePiece _ hd20]
      simp
    · intro r _ hrne
      have hr1 : 1 ≤ r.1 := by by_contra h0'; exact hrne (Fin.ext (by dsimp only; omega))
      have hd2r : d₂.z r.1 ∈ steenrodDegreePiece (2 ^ (k + 1) + 1 - 2 ^ r.1) := by
        have h := (d₂.hN r.1).2; rwa [d₂.hNk] at h
      have h2r_ge : 2 ≤ 2 ^ r.1 := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ r.1 := Nat.pow_le_pow_right (by norm_num) hr1
      have h2r_le : 2 ^ r.1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [P_xi1_two_pow_mul P hP (k + 1),
        hP.graded (2 ^ (k + 1)) _ (by omega) _ (xi1_pow_mem_milnorDegreePiece _) _ hd2r,
        hP.graded 0 _ (by omega) _ one_mem_milnorDegreePiece _ hd2r]
      simp
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  -- 2b. First two terms of RHS of hk_eq vanish
  have hrhsk_1 : P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) (raw.a0k * iotaK k d₁.z ik) = 0 := by
    simp [iotaK, ik]
  have hrhsk_2 : P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) (raw.a0k' * rhoK k M d₁.z ik) = 0 := by
    rw [P_xi1_two_pow_mul P hP (k + 1),
      hP.graded (2 ^ (k + 1)) (2 ^ k) (by omega) _ (xi1_pow_mem_milnorDegreePiece _) _ raw.ha0k',
      hP.graded 0 (2 ^ k) (by omega) _ one_mem_milnorDegreePiece _ raw.ha0k']
    simp
  -- 3. Auxiliary sum terms match pairwise between h0 and hk_eq
  have haux_eq : ∀ j : Fin raw.numAux,
      P (qTest k) (raw.b j * raw.w j i0) =
        P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) (raw.b j * raw.w j ik) := by
    intro j
    have hbj := raw.hb j
    have hNj_le : raw.N j ≤ 2 ^ (k + 2) := by
      rcases raw.hN_range j with ⟨_, _, hle⟩ | hEq | ⟨r, _, hrk, h1 | h2⟩
      · exact hle
      · omega
      · have : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hrk
        omega
      · have : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hrk
        omega
    by_cases hN : raw.N j = 2 ^ (k + 1) + 1
    · have hbj_deg : raw.b j ∈ steenrodDegreePiece (2 ^ (k + 1)) := by
        have hsub : 2 ^ (k + 2) + 1 - raw.N j = 2 ^ (k + 1) := by omega
        rwa [hsub] at hbj
      rw [P_qTest_mul P hP k, P_xi1_two_pow_mul P hP (k + 1),
        hP.graded (2 ^ (k + 2)) (2 ^ (k + 1)) (by omega) _ (qTest_mem_milnorDegreePiece k) _ hbj_deg,
        hP.graded (3 * 2 ^ k) (2 ^ (k + 1)) (by omega) _ (eta_mem_milnorDegreePiece k) _ hbj_deg,
        hP.graded (2 ^ k) (2 ^ (k + 1)) (by omega) _ (xi1_pow_mem_milnorDegreePiece _) _ hbj_deg,
        hP.graded 0 (2 ^ (k + 1)) (by omega) _ one_mem_milnorDegreePiece _ hbj_deg]
      simp only [zero_mul, zero_add, add_zero]
      have hw_cyc := congrArg (P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1) + 1))) (raw.hw_cyc j)
      rw [map_zero, P_xi1_C0''_sum P hP hk (raw.w j)
        (fun i hi => (raw.hw_deg j i).1 (by omega))] at hw_cyc
      have hw_eq : P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) (raw.w j i0) = P 1 (raw.w j ik) := by
        have h := congrArg (· + P 1 (raw.w j ik)) hw_cyc
        simpa [i0, ik, add_assoc, zmod2_add_self] using h
      rw [hw_eq]
    · -- When `N j ≠ 2^{k+1} + 1`, `deg (b j) = 2^{k+2} + 1 - N j` misses all bidegrees
      have hne_0 : 2 ^ (k + 2) + 1 - raw.N j ≠ 0 := by omega
      have hne_2k1 : 2 ^ (k + 2) + 1 - raw.N j ≠ 2 ^ (k + 1) := by omega
      have hne_2k2 : 2 ^ (k + 2) + 1 - raw.N j ≠ 2 ^ (k + 2) := by
        rcases raw.hN_range j with ⟨_, hge, _⟩ | hEq | ⟨r, hr2, _, h1 | h2⟩
        · omega
        · exact absurd hEq hN
        · have : 4 ≤ 2 ^ r := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr2
          omega
        · have := Nat.two_pow_pos r; omega
      have h2k_even : 2 ^ k = 2 * 2 ^ (k - 1) := by
        rw [mul_comm, ← Nat.pow_succ]; congr 1; omega
      have hne_3k : 2 ^ (k + 2) + 1 - raw.N j ≠ 3 * 2 ^ k := by
        rcases raw.hN_range j with ⟨heven, _, _⟩ | hEq | ⟨r, _, hrk, h1 | h2⟩
        · rcases heven with ⟨t, ht⟩; omega
        · exact absurd hEq hN
        · have : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hrk
          omega
        · have := Nat.two_pow_pos r
          omega
      have hne_k : 2 ^ (k + 2) + 1 - raw.N j ≠ 2 ^ k := by
        rcases raw.hN_range j with ⟨heven, _, _⟩ | hEq | ⟨r, _, hrk, h1 | h2⟩
        · rcases heven with ⟨t, ht⟩; omega
        · exact absurd hEq hN
        · have : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hrk
          omega
        · have : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hrk
          omega
      rw [P_qTest_mul P hP k, P_xi1_two_pow_mul P hP (k + 1),
        hP.graded (2 ^ (k + 2)) _ hne_2k2.symm _ (qTest_mem_milnorDegreePiece k) _ hbj,
        hP.graded (3 * 2 ^ k) _ hne_3k.symm _ (eta_mem_milnorDegreePiece k) _ hbj,
        hP.graded (2 ^ k) _ hne_k.symm _ (xi1_pow_mem_milnorDegreePiece _) _ hbj,
        hP.graded (2 ^ (k + 1)) _ hne_2k1.symm _ (xi1_pow_mem_milnorDegreePiece _) _ hbj,
        hP.graded 0 _ hne_0.symm _ one_mem_milnorDegreePiece _ hbj]
      simp
  -- 4. Combine `h0` and `hk_eq`
  rw [hlhs0, hrhs0_1, hrhs0_2, add_zero] at h0
  rw [hlhsk, hrhsk_1, hrhsk_2, zero_add, zero_add] at hk_eq
  have hsum_eq : ∑ j : Fin raw.numAux, P (qTest k) (raw.b j * raw.w j i0) =
      ∑ j : Fin raw.numAux, P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) (raw.b j * raw.w j ik) :=
    Finset.sum_congr rfl fun j _ => haux_eq j
  rw [hsum_eq, ← hk_eq] at h0
  have hadd := congrArg (· + P ((xi 1 : MilnorDual) ^ (2 ^ (k + 1))) (d₂.z 0) *
      P 1 (M.entry ⟨0, by omega⟩ ik)) h0
  dsimp only at hadd
  rw [add_assoc, zmod2_add_self, add_zero, ← mul_add,
    P_xi1_stdCycle_zero P hP (by omega) d₂, one_mul, P_xi1_adem_row0 P hP hk M] at hadd
  exact hadd.symm

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Eval.MilnorPairing
