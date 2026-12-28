import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SteenrodMilnorFacts
import HopfInvariantOne.Specs.MilnorPairingMatrix
import HopfInvariantOne.Specs.MilnorSeqFacts

/-!
# Diagonal Milnor pairings `P(ξ^R, Sq^{I(R)}) = 1` (`M1D2B`)

Proves the diagonal part of Milnor 1958, Lemma 8 at `p = 2` (pp. 160–161 and
Appendix 1, p. 171): for every exponent function `r : ℕ+ →₀ ℕ`,
`P (milnorMonomial r) (sqMonomial (milnorAdmissibleSeq r)) = 1`.
-/

namespace HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.TriangularDiag

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.MilnorPairingMatrix
open HopfInvariantOne.Specs.MilnorSeqFacts

/-! ### `ξ₁^d`-slice of the Milnor coproduct -/

/-- Extract the coefficient of `ξ₁^d` in the first tensor factor of `A* ⊗ A*`. -/
private noncomputable def sliceTensor (d : ℕ) :
    TensorProduct (ZMod 2) MilnorDual MilnorDual →ₗ[ZMod 2] MilnorDual :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2)
      (fun p₁ p₂ => (MvPolynomial.coeff (Finsupp.single (1 : ℕ+) d) p₁) • p₂)
      (fun _ _ _ => by simp [add_smul])
      (fun _ _ _ => by simp [smul_smul])
      (fun _ _ _ => by simp [smul_add])
      (fun _ _ _ => smul_comm _ _ _))

@[simp]
private lemma sliceTensor_tmul (d : ℕ) (p₁ p₂ : MilnorDual) :
    sliceTensor d (p₁ ⊗ₜ[ZMod 2] p₂) =
      (MvPolynomial.coeff (Finsupp.single (1 : ℕ+) d) p₁) • p₂ := by
  simp [sliceTensor]

/-- The `ξ₁^d`-slice of `milnorComul p`: `(coeff (single 1 d) ⊗ id)(φ*(p))`. -/
private noncomputable def slice (d : ℕ) : MilnorDual →ₗ[ZMod 2] MilnorDual :=
  (sliceTensor d).comp milnorComul.toLinearMap

/-- Pairing against `Sq^d` extracts the coefficient of `ξ₁^d`. -/
private lemma pairing_sq_eq_coeff
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (p : MilnorDual) (d : ℕ) :
    P p (HopfInvariantOne.Specs.SteenrodAlgebra.sq d) = MvPolynomial.coeff (Finsupp.single (1 : ℕ+) d) p := by
  induction p using MvPolynomial.induction_on' with
  | h1 m c =>
    have hsmul : MvPolynomial.monomial m c = c • MvPolynomial.monomial m (1 : ZMod 2) := by
      ext n
      simp [MvPolynomial.coeff_monomial]
    rw [hsmul, map_smul, LinearMap.smul_apply, smul_eq_mul, hP.monomial_sq]
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
  | h2 p q hp hq =>
    simp [map_add, hp, hq]

/-- Compatibility of `slice d` with `evalTensorPairing P (sq d) b`. -/
private lemma pairing_sliceTensor
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (d : ℕ) (b : SteenrodAlgebra)
    (x : TensorProduct (ZMod 2) MilnorDual MilnorDual) :
    P (sliceTensor d x) b = evalTensorPairing P (HopfInvariantOne.Specs.SteenrodAlgebra.sq d) b x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p₁ p₂ =>
    simp [evalTensorPairing, pairing_sq_eq_coeff P hP, smul_eq_mul]
  | add x y hx hy =>
    simp [map_add, hx, hy]

/-- Peeling a left factor `Sq^d` off `P p (Sq^d * b)` reduces to `P (slice d p) b`. -/
private lemma pairing_sq_mul
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (p : MilnorDual) (d : ℕ) (b : SteenrodAlgebra) :
    P p (HopfInvariantOne.Specs.SteenrodAlgebra.sq d * b) = P (slice d p) b := by
  rw [hP.coprod, ← pairing_sliceTensor P hP d b (milnorComul p)]
  rfl

/-- Convolution formula for `coeff (single 1 d) (p₁ * q₁)`. -/
private lemma coeff_single_one_mul (p₁ q₁ : MilnorDual) (d : ℕ) :
    MvPolynomial.coeff (Finsupp.single (1 : ℕ+) d) (p₁ * q₁) =
      ∑ a ∈ Finset.range (d + 1),
        MvPolynomial.coeff (Finsupp.single (1 : ℕ+) a) p₁ *
          MvPolynomial.coeff (Finsupp.single (1 : ℕ+) (d - a)) q₁ := by
  rw [MvPolynomial.coeff_mul]
  symm
  refine Finset.sum_nbij
    (fun a => (Finsupp.single (1 : ℕ+) a, Finsupp.single (1 : ℕ+) (d - a)))
    ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_range] at ha
    rw [Finset.mem_antidiagonal, ← Finsupp.single_add]
    congr 1
    omega
  · intro a₁ _ a₂ _ heq
    have h1 := congrArg (fun x => x.1 (1 : ℕ+)) heq
    simpa using h1
  · rintro ⟨u, v⟩ huv
    rw [Finset.mem_coe, Finset.mem_antidiagonal] at huv
    have hu_eq : u = Finsupp.single (1 : ℕ+) (u 1) := by
      ext i
      by_cases hi : i = 1
      · subst hi; simp
      · have hsum : (u + v) i = 0 := by rw [huv]; simp [Finsupp.single_apply, Ne.symm hi]
        simp only [Finsupp.add_apply, Nat.add_eq_zero_iff] at hsum
        simp [Finsupp.single_apply, Ne.symm hi, hsum.1]
    have hv_eq : v = Finsupp.single (1 : ℕ+) (v 1) := by
      ext i
      by_cases hi : i = 1
      · subst hi; simp
      · have hsum : (u + v) i = 0 := by rw [huv]; simp [Finsupp.single_apply, Ne.symm hi]
        simp only [Finsupp.add_apply, Nat.add_eq_zero_iff] at hsum
        simp [Finsupp.single_apply, Ne.symm hi, hsum.2]
    have hsum1 : u 1 + v 1 = d := by
      have h := congrArg (fun f => f (1 : ℕ+)) huv
      simpa using h
    refine ⟨u 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
    apply Prod.ext
    · exact hu_eq.symm
    · dsimp only
      rw [hv_eq]
      congr 1
      exact (Nat.eq_sub_of_add_eq' hsum1).symm
  · intro a _
    rfl

/-- Convolution formula for `sliceTensor d (x * y)`. -/
private lemma sliceTensor_mul (d : ℕ)
    (x y : TensorProduct (ZMod 2) MilnorDual MilnorDual) :
    sliceTensor d (x * y) =
      ∑ a ∈ Finset.range (d + 1), sliceTensor a x * sliceTensor (d - a) y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    simp [add_mul, map_add, hx₁, hx₂, Finset.sum_add_distrib]
  | tmul p₁ p₂ =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ =>
      simp [mul_add, map_add, hy₁, hy₂, Finset.sum_add_distrib]
    | tmul q₁ q₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      simp only [sliceTensor_tmul, coeff_single_one_mul, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro a _
      rw [smul_mul_smul_comm]

/-- Convolution formula for `slice d (p * q)`. -/
private lemma slice_mul (d : ℕ) (p q : MilnorDual) :
    slice d (p * q) = ∑ a ∈ Finset.range (d + 1), slice a p * slice (d - a) q := by
  change sliceTensor d (milnorComul (p * q)) = _
  rw [map_mul, sliceTensor_mul]
  rfl

/-- Helper: `coeff (single 1 d) (xi j ^ m)` for all `j, m, d`. -/
private lemma coeff_single_one_xi_pow (j m d : ℕ) (hm : 0 < m) :
    MvPolynomial.coeff (Finsupp.single (1 : ℕ+) d) ((xi j) ^ m) =
      if j = 0 then (if d = 0 then 1 else 0)
      else if j = 1 then (if d = m then 1 else 0)
      else 0 := by
  by_cases hj0 : j = 0
  · subst hj0
    simp only [xi_zero, one_pow, ↓reduceIte]
    have h1 : (1 : MilnorDual) = MvPolynomial.monomial 0 1 := rfl
    rw [h1, MvPolynomial.coeff_monomial]
    by_cases hd : d = 0
    · subst hd; simp
    · have hne : (0 : ℕ+ →₀ ℕ) ≠ Finsupp.single (1 : ℕ+) d := by
        intro heq
        have h := congrArg (fun f => f (1 : ℕ+)) heq
        simp at h
        exact hd h.symm
      simp [hd, hne]
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [hj0, ↓reduceIte]
      rw [xi_pos Nat.one_pos]
      have h1eq : (⟨1, Nat.one_pos⟩ : ℕ+) = (1 : ℕ+) := rfl
      rw [h1eq]
      have hpow : (MvPolynomial.X (1 : ℕ+) : MilnorDual) ^ m =
          MvPolynomial.monomial (Finsupp.single (1 : ℕ+) m) 1 := by
        rw [MvPolynomial.X_pow_eq_monomial]
      rw [hpow, MvPolynomial.coeff_monomial]
      by_cases hdm : d = m
      · subst hdm; simp
      · have hne : Finsupp.single (1 : ℕ+) m ≠ Finsupp.single (1 : ℕ+) d := by
          intro heq
          have h := congrArg (fun f => f (1 : ℕ+)) heq
          simp at h
          exact hdm h.symm
        simp [hdm, hne]
    · simp only [hj0, hj1, ↓reduceIte]
      have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      rw [xi_pos hjpos]
      have hpow : (MvPolynomial.X (⟨j, hjpos⟩ : ℕ+) : MilnorDual) ^ m =
          MvPolynomial.monomial (Finsupp.single ⟨j, hjpos⟩ m) 1 := by
        rw [MvPolynomial.X_pow_eq_monomial]
      rw [hpow, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single (⟨j, hjpos⟩ : ℕ+) m ≠ Finsupp.single (1 : ℕ+) d := by
        intro heq
        have h := congrArg (fun f => f ⟨j, hjpos⟩) heq
        have hne1 : (⟨j, hjpos⟩ : ℕ+) ≠ 1 := by
          intro h1
          exact hj1 (congrArg PNat.val h1)
        simp [Finsupp.single_apply, Ne.symm hne1] at h
        omega
      simp [hne]

/-- `slice d (X i) = 0` for `d > 2^(i - 1)`. -/
private lemma slice_X_of_gt (i : ℕ+) (d : ℕ) (hd : 2 ^ ((i : ℕ) - 1) < d) :
    slice d (MvPolynomial.X i) = 0 := by
  change sliceTensor d (milnorComul (MvPolynomial.X i)) = 0
  simp only [milnorComul, MvPolynomial.aeval_X, map_sum, sliceTensor_tmul]
  apply Finset.sum_eq_zero
  intro a ha
  rw [Finset.mem_range] at ha
  rw [coeff_single_one_xi_pow ((i : ℕ) - a) (2 ^ a) d (Nat.two_pow_pos a)]
  have hd0 : d ≠ 0 := by
    have : 0 < 2 ^ ((i : ℕ) - 1) := Nat.two_pow_pos _
    omega
  by_cases h0 : (i : ℕ) - a = 0
  · simp [h0, hd0]
  · by_cases h1 : (i : ℕ) - a = 1
    · have ha_eq : a = (i : ℕ) - 1 := by omega
      subst ha_eq
      have hne : d ≠ 2 ^ ((i : ℕ) - 1) := Nat.ne_of_gt hd
      simp [h0, h1, hne]
    · simp [h0, h1]

/-- `slice (2^(i - 1)) (X i) = xi (i - 1)`. -/
private lemma slice_X_top (i : ℕ+) :
    slice (2 ^ ((i : ℕ) - 1)) (MvPolynomial.X i) = xi ((i : ℕ) - 1) := by
  change sliceTensor (2 ^ ((i : ℕ) - 1)) (milnorComul (MvPolynomial.X i)) = xi ((i : ℕ) - 1)
  simp only [milnorComul, MvPolynomial.aeval_X, map_sum, sliceTensor_tmul]
  have hmem : (i : ℕ) - 1 ∈ Finset.range ((i : ℕ) + 1) := by
    rw [Finset.mem_range]; omega
  rw [Finset.sum_eq_single_of_mem ((i : ℕ) - 1) hmem]
  · have hsub : (i : ℕ) - ((i : ℕ) - 1) = 1 := by
      have hi : 1 ≤ (i : ℕ) := i.pos
      omega
    rw [coeff_single_one_xi_pow _ (2 ^ ((i : ℕ) - 1)) (2 ^ ((i : ℕ) - 1)) (Nat.two_pow_pos _)]
    simp [hsub]
  · intro a ha hne
    rw [Finset.mem_range] at ha
    rw [coeff_single_one_xi_pow ((i : ℕ) - a) (2 ^ a) (2 ^ ((i : ℕ) - 1)) (Nat.two_pow_pos a)]
    have hpos : 2 ^ ((i : ℕ) - 1) ≠ 0 := (Nat.two_pow_pos _).ne'
    by_cases h0 : (i : ℕ) - a = 0
    · simp [h0, hpos]
    · have h1 : (i : ℕ) - a ≠ 1 := by
        intro h1'
        apply hne
        omega
      simp [h0, h1]

/-! ### Shifted exponent function `r'(j) = r(j + 1)` -/

/-- Shift an exponent function down by 1 index: `(shiftExp r) j = r (j + 1)`. -/
private noncomputable def shiftExp (r : ℕ+ →₀ ℕ) : ℕ+ →₀ ℕ :=
  r.comapDomain (fun j : ℕ+ => ⟨(j : ℕ) + 1, Nat.succ_pos _⟩) (by
    intro a b _ _ h
    exact PNat.eq (Nat.succ.inj (congrArg PNat.val h)))

@[simp]
private lemma shiftExp_apply (r : ℕ+ →₀ ℕ) (j : ℕ+) :
    shiftExp r j = r ⟨(j : ℕ) + 1, Nat.succ_pos _⟩ :=
  Finsupp.comapDomain_apply _ _ _ _

private lemma shiftExp_zero : shiftExp 0 = 0 := by
  ext j; simp

private lemma shiftExp_add (r₁ r₂ : ℕ+ →₀ ℕ) :
    shiftExp (r₁ + r₂) = shiftExp r₁ + shiftExp r₂ := by
  ext j; simp

private lemma milnorMonomial_shiftExp_single (i : ℕ+) :
    milnorMonomial (shiftExp (Finsupp.single i 1)) = xi ((i : ℕ) - 1) := by
  by_cases hi1 : (i : ℕ) = 1
  · have hzero : shiftExp (Finsupp.single i 1) = 0 := by
      ext j
      rw [shiftExp_apply, Finsupp.zero_apply, Finsupp.single_apply]
      have hne : i ≠ ⟨(j : ℕ) + 1, Nat.succ_pos _⟩ := by
        intro h
        have hval := congrArg PNat.val h
        dsimp at hval
        have hj : 1 ≤ (j : ℕ) := j.pos
        omega
      simp [hne]
    rw [hzero, hi1]
    rfl
  · have hpos : 0 < (i : ℕ) - 1 := by
      have hi : 1 ≤ (i : ℕ) := i.pos
      omega
    have heq : shiftExp (Finsupp.single i 1) = Finsupp.single ⟨(i : ℕ) - 1, hpos⟩ 1 := by
      ext j
      rw [shiftExp_apply, Finsupp.single_apply, Finsupp.single_apply]
      by_cases hj : i = ⟨(j : ℕ) + 1, Nat.succ_pos _⟩
      · have hj' : (⟨(i : ℕ) - 1, hpos⟩ : ℕ+) = j := by
          apply PNat.eq
          have hval : (i : ℕ) = (j : ℕ) + 1 := congrArg PNat.val hj
          show (i : ℕ) - 1 = (j : ℕ)
          omega
        rw [if_pos hj, if_pos hj']
      · have hj' : (⟨(i : ℕ) - 1, hpos⟩ : ℕ+) ≠ j := by
          intro h
          apply hj
          apply PNat.eq
          have hval : (i : ℕ) - 1 = (j : ℕ) := congrArg PNat.val h
          have hi : 1 ≤ (i : ℕ) := i.pos
          show (i : ℕ) = (j : ℕ) + 1
          omega
        rw [if_neg hj, if_neg hj']
    rw [heq, xi_pos hpos]
    unfold milnorMonomial
    rw [← MvPolynomial.X_pow_eq_monomial, pow_one]

/-- First admissible entry `I_1(r) = ∑ i, r i * 2^(i - 1)`. -/
private lemma entry_one_eq (r : ℕ+ →₀ ℕ) :
    milnorAdmissibleEntry r 1 = r.sum fun i e => e * 2 ^ ((i : ℕ) - 1) := by
  unfold milnorAdmissibleEntry Finsupp.sum
  apply Finset.sum_congr rfl
  intro i _
  have hi : 1 ≤ (i : ℕ) := i.pos
  simp [hi]

private lemma entry_one_add (r₁ r₂ : ℕ+ →₀ ℕ) :
    milnorAdmissibleEntry (r₁ + r₂) 1 =
      milnorAdmissibleEntry r₁ 1 + milnorAdmissibleEntry r₂ 1 := by
  rw [entry_one_eq, entry_one_eq, entry_one_eq]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

private lemma entry_one_single (i : ℕ+) :
    milnorAdmissibleEntry (Finsupp.single i 1) 1 = 2 ^ ((i : ℕ) - 1) := by
  rw [entry_one_eq, Finsupp.sum_single_index (by simp)]
  simp

/-- Key slice theorem for monomials `ξ^r`: vanishes above `I_1(r)` and equals `ξ^{shiftExp r}`
at `I_1(r)`. -/
private lemma slice_milnorMonomial (r : ℕ+ →₀ ℕ) :
    (∀ d : ℕ, milnorAdmissibleEntry r 1 < d → slice d (milnorMonomial r) = 0) ∧
    slice (milnorAdmissibleEntry r 1) (milnorMonomial r) = milnorMonomial (shiftExp r) := by
  induction r using Finsupp.induction_linear with
  | h0 =>
    constructor
    · intro d hd
      have h0 : milnorAdmissibleEntry (0 : ℕ+ →₀ ℕ) 1 = 0 := by
        simp [milnorAdmissibleEntry]
      rw [h0] at hd
      change sliceTensor d (milnorComul 1) = 0
      rw [map_one]
      change sliceTensor d (1 ⊗ₜ[ZMod 2] 1) = 0
      rw [sliceTensor_tmul]
      have h1 : (1 : MilnorDual) = MvPolynomial.monomial 0 1 := rfl
      rw [h1, MvPolynomial.coeff_monomial]
      have hne : (0 : ℕ+ →₀ ℕ) ≠ Finsupp.single (1 : ℕ+) d := by
        intro heq
        have h := congrArg (fun f => f (1 : ℕ+)) heq
        simp at h
        omega
      simp [hne]
    · have h0 : milnorAdmissibleEntry (0 : ℕ+ →₀ ℕ) 1 = 0 := by
        simp [milnorAdmissibleEntry]
      rw [h0, shiftExp_zero]
      change sliceTensor 0 (milnorComul 1) = milnorMonomial 0
      rw [map_one]
      change sliceTensor 0 (1 ⊗ₜ[ZMod 2] 1) = 1
      rw [sliceTensor_tmul]
      have h1 : (1 : MilnorDual) = MvPolynomial.monomial 0 1 := rfl
      rw [h1, MvPolynomial.coeff_monomial]
      simp
  | hsingle i e =>
    -- Induct on e : ℕ
    induction e with
    | zero =>
      simp only [Finsupp.single_zero]
      constructor
      · intro d hd
        have h0 : milnorAdmissibleEntry (0 : ℕ+ →₀ ℕ) 1 = 0 := by
          simp [milnorAdmissibleEntry]
        rw [h0] at hd
        change sliceTensor d (milnorComul 1) = 0
        rw [map_one]
        change sliceTensor d (1 ⊗ₜ[ZMod 2] 1) = 0
        rw [sliceTensor_tmul]
        have h1 : (1 : MilnorDual) = MvPolynomial.monomial 0 1 := rfl
        rw [h1, MvPolynomial.coeff_monomial]
        have hne : (0 : ℕ+ →₀ ℕ) ≠ Finsupp.single (1 : ℕ+) d := by
          intro heq
          have h := congrArg (fun f => f (1 : ℕ+)) heq
          simp at h
          omega
        simp [hne]
      · have h0 : milnorAdmissibleEntry (0 : ℕ+ →₀ ℕ) 1 = 0 := by
          simp [milnorAdmissibleEntry]
        rw [h0, shiftExp_zero]
        change sliceTensor 0 (milnorComul 1) = milnorMonomial 0
        rw [map_one]
        change sliceTensor 0 (1 ⊗ₜ[ZMod 2] 1) = 1
        rw [sliceTensor_tmul]
        have h1 : (1 : MilnorDual) = MvPolynomial.monomial 0 1 := rfl
        rw [h1, MvPolynomial.coeff_monomial]
        simp
    | succ e ih =>
      have hsplit : Finsupp.single i (e + 1) = Finsupp.single i 1 + Finsupp.single i e := by
        rw [← Finsupp.single_add]; congr 1; omega
      have hmon : milnorMonomial (Finsupp.single i (e + 1)) =
          MvPolynomial.X i * milnorMonomial (Finsupp.single i e) := by
        rw [hsplit]
        unfold milnorMonomial
        rw [← one_mul (1 : ZMod 2), ← MvPolynomial.monomial_mul]
        rfl
      have hent : milnorAdmissibleEntry (Finsupp.single i (e + 1)) 1 =
          2 ^ ((i : ℕ) - 1) + milnorAdmissibleEntry (Finsupp.single i e) 1 := by
        rw [hsplit, entry_one_add, entry_one_single]
      constructor
      · intro d hd
        rw [hmon, slice_mul]
        apply Finset.sum_eq_zero
        intro a ha
        rw [Finset.mem_range] at ha
        by_cases hgt : 2 ^ ((i : ℕ) - 1) < a
        · rw [slice_X_of_gt i a hgt, zero_mul]
        · have hgt2 : milnorAdmissibleEntry (Finsupp.single i e) 1 < d - a := by omega
          rw [ih.1 (d - a) hgt2, mul_zero]
      · rw [hmon, hent, slice_mul]
        have hmem : 2 ^ ((i : ℕ) - 1) ∈ Finset.range
            (2 ^ ((i : ℕ) - 1) + milnorAdmissibleEntry (Finsupp.single i e) 1 + 1) := by
          rw [Finset.mem_range]; omega
        rw [Finset.sum_eq_single_of_mem (2 ^ ((i : ℕ) - 1)) hmem]
        · have hsub : 2 ^ ((i : ℕ) - 1) + milnorAdmissibleEntry (Finsupp.single i e) 1 -
              2 ^ ((i : ℕ) - 1) = milnorAdmissibleEntry (Finsupp.single i e) 1 := by omega
          rw [hsub, slice_X_top, ih.2, ← milnorMonomial_shiftExp_single i, hsplit, shiftExp_add]
          unfold milnorMonomial
          rw [MvPolynomial.monomial_mul, one_mul]
        · intro a ha hne
          rw [Finset.mem_range] at ha
          by_cases hgt : 2 ^ ((i : ℕ) - 1) < a
          · rw [slice_X_of_gt i a hgt, zero_mul]
          · have hgt2 : milnorAdmissibleEntry (Finsupp.single i e) 1 <
                2 ^ ((i : ℕ) - 1) + milnorAdmissibleEntry (Finsupp.single i e) 1 - a := by omega
            rw [ih.1 _ hgt2, mul_zero]
  | hadd r₁ r₂ hr₁ hr₂ =>
    have hmon : milnorMonomial (r₁ + r₂) = milnorMonomial r₁ * milnorMonomial r₂ := by
      unfold milnorMonomial
      rw [MvPolynomial.monomial_mul, one_mul]
    have hent : milnorAdmissibleEntry (r₁ + r₂) 1 =
        milnorAdmissibleEntry r₁ 1 + milnorAdmissibleEntry r₂ 1 := entry_one_add r₁ r₂
    constructor
    · intro d hd
      rw [hmon, slice_mul]
      apply Finset.sum_eq_zero
      intro a ha
      rw [Finset.mem_range] at ha
      by_cases hgt : milnorAdmissibleEntry r₁ 1 < a
      · rw [hr₁.1 a hgt, zero_mul]
      · have hgt2 : milnorAdmissibleEntry r₂ 1 < d - a := by omega
        rw [hr₂.1 (d - a) hgt2, mul_zero]
    · rw [hmon, hent, slice_mul]
      have hmem : milnorAdmissibleEntry r₁ 1 ∈ Finset.range
          (milnorAdmissibleEntry r₁ 1 + milnorAdmissibleEntry r₂ 1 + 1) := by
        rw [Finset.mem_range]; omega
      rw [Finset.sum_eq_single_of_mem (milnorAdmissibleEntry r₁ 1) hmem]
      · have hsub : milnorAdmissibleEntry r₁ 1 + milnorAdmissibleEntry r₂ 1 -
            milnorAdmissibleEntry r₁ 1 = milnorAdmissibleEntry r₂ 1 := by omega
        rw [hsub, hr₁.2, hr₂.2, shiftExp_add]
        unfold milnorMonomial
        rw [MvPolynomial.monomial_mul, one_mul]
      · intro a ha hne
        rw [Finset.mem_range] at ha
        by_cases hgt : milnorAdmissibleEntry r₁ 1 < a
        · rw [hr₁.1 a hgt, zero_mul]
        · have hgt2 : milnorAdmissibleEntry r₂ 1 <
              milnorAdmissibleEntry r₁ 1 + milnorAdmissibleEntry r₂ 1 - a := by omega
          rw [hr₂.1 _ hgt2, mul_zero]

/-! ### Relating `milnorAdmissibleSeq r` to `milnorAdmissibleSeq (shiftExp r)` -/

private lemma milnorMaxIndex_shiftExp (r : ℕ+ →₀ ℕ) (m : ℕ)
    (hm : milnorMaxIndex r = m + 1) :
    milnorMaxIndex (shiftExp r) = m := by
  unfold milnorMaxIndex at hm ⊢
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    rw [Finsupp.mem_support_iff, shiftExp_apply] at hj
    have hj' : (⟨(j : ℕ) + 1, Nat.succ_pos _⟩ : ℕ+) ∈ r.support :=
      Finsupp.mem_support_iff.mpr hj
    have hle : ((⟨(j : ℕ) + 1, Nat.succ_pos _⟩ : ℕ+) : ℕ) ≤ r.support.sup (fun i : ℕ+ => (i : ℕ)) :=
      Finset.le_sup (f := fun i : ℕ+ => (i : ℕ)) hj'
    dsimp at hle
    omega
  · by_cases hm0 : m = 0
    · subst hm0; exact Nat.zero_le _
    · have hne : r.support.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        simp [h] at hm
      obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup r.support hne (fun i : ℕ+ => (i : ℕ))
      have hi_val : (i : ℕ) = m + 1 := by rw [← heq, hm]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hj_mem : (⟨m, hm_pos⟩ : ℕ+) ∈ (shiftExp r).support := by
        rw [Finsupp.mem_support_iff]
        change r ⟨m + 1, Nat.succ_pos m⟩ ≠ 0
        have hsub : (⟨m + 1, Nat.succ_pos m⟩ : ℕ+) = i := by
          apply PNat.eq; exact hi_val.symm
        rw [hsub]
        exact Finsupp.mem_support_iff.mp hi
      have hle := Finset.le_sup (f := fun j : ℕ+ => (j : ℕ)) hj_mem
      simpa using hle

private lemma milnorAdmissibleEntry_succ (r : ℕ+ →₀ ℕ) (k : ℕ) :
    milnorAdmissibleEntry r (k + 2) = milnorAdmissibleEntry (shiftExp r) (k + 1) := by
  unfold milnorAdmissibleEntry Finsupp.sum
  have hsub :
      ∑ i ∈ r.support, (if k + 2 ≤ (i : ℕ) then r i * 2 ^ ((i : ℕ) - (k + 2)) else 0) =
      ∑ i ∈ r.support.filter (fun i : ℕ+ => 2 ≤ (i : ℕ)),
        (if k + 2 ≤ (i : ℕ) then r i * 2 ^ ((i : ℕ) - (k + 2)) else 0) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    simp only [Finset.mem_filter, not_and] at hni
    have hlt : ¬ k + 2 ≤ (i : ℕ) := by
      have h2 : ¬ 2 ≤ (i : ℕ) := hni hi
      omega
    exact if_neg hlt
  rw [hsub]
  symm
  refine Finset.sum_nbij
    (fun j : ℕ+ => (⟨(j : ℕ) + 1, Nat.succ_pos _⟩ : ℕ+))
    ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter, Finsupp.mem_support_iff]
    rw [Finsupp.mem_support_iff, shiftExp_apply] at hj
    refine ⟨hj, ?_⟩
    have hjpos : 1 ≤ (j : ℕ) := j.pos
    show 2 ≤ (j : ℕ) + 1
    omega
  · intro a _ b _ h
    exact PNat.eq (Nat.succ.inj (congrArg PNat.val h))
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter, Finsupp.mem_support_iff] at hi
    have hpos : 0 < (i : ℕ) - 1 := by omega
    refine ⟨⟨(i : ℕ) - 1, hpos⟩, ?_, ?_⟩
    · rw [Finset.mem_coe, Finsupp.mem_support_iff, shiftExp_apply]
      simp only [PNat.mk_coe]
      have heq : (⟨(i : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = i := by
        apply PNat.eq; show (i : ℕ) - 1 + 1 = (i : ℕ); omega
      rw [heq]
      exact hi.1
    · apply PNat.eq; show (i : ℕ) - 1 + 1 = (i : ℕ); omega
  · intro j _
    rw [shiftExp_apply]
    simp only [PNat.mk_coe]
    have hiff : k + 1 ≤ (j : ℕ) ↔ k + 2 ≤ (j : ℕ) + 1 := by omega
    by_cases hk : k + 1 ≤ (j : ℕ)
    · have hk2 : k + 2 ≤ (j : ℕ) + 1 := hiff.mp hk
      have hsub2 : (j : ℕ) + 1 - (k + 2) = (j : ℕ) - (k + 1) := by omega
      simp only [hk, hk2, hsub2, ↓reduceIte]
    · have hk2 : ¬ k + 2 ≤ (j : ℕ) + 1 := fun h => hk (hiff.mpr h)
      simp only [hk, hk2, ↓reduceIte]

private lemma milnorAdmissibleSeq_cons (r : ℕ+ →₀ ℕ) (m : ℕ)
    (hm : milnorMaxIndex r = m + 1) :
    milnorAdmissibleSeq r =
      milnorAdmissibleEntry r 1 :: milnorAdmissibleSeq (shiftExp r) := by
  unfold milnorAdmissibleSeq
  rw [hm, milnorMaxIndex_shiftExp r m hm, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  exact milnorAdmissibleEntry_succ r k

/-! ### Main theorem -/

/-- Card `M1D2B` (Milnor 1958, Lemma 8 at `p = 2`): diagonal pairings
`P(ξ^R, Sq^{I(R)}) = 1`. -/
theorem milnor_pairing_diag
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    (_hFin : MilnorDegreeFinite)
    (_hCorr : MilnorAdmissibleCorrespondence)
    (hSeq : MilnorAdmissibleSeqFacts) :
    ∀ r : ℕ+ →₀ ℕ,
      P (milnorMonomial r) (sqMonomial (milnorAdmissibleSeq r)) = 1 := by
  suffices h : ∀ m : ℕ, ∀ r : ℕ+ →₀ ℕ, milnorMaxIndex r = m →
      P (milnorMonomial r) (sqMonomial (milnorAdmissibleSeq r)) = 1 by
    intro r
    exact h (milnorMaxIndex r) r rfl
  intro m
  induction m with
  | zero =>
    intro r hr0
    have hr : r = 0 := by
      ext i
      by_contra hne
      have hi : i ∈ r.support := Finsupp.mem_support_iff.mpr hne
      have hle : (i : ℕ) ≤ milnorMaxIndex r :=
        Finset.le_sup (f := fun j : ℕ+ => (j : ℕ)) hi
      have hpos : 0 < (i : ℕ) := i.pos
      omega
    subst hr
    rw [hSeq.seq_zero]
    have h1 : sqMonomial [] = HopfInvariantOne.Specs.SteenrodAlgebra.sq 0 := by simp [sqMonomial, sq_zero]
    rw [h1]
    unfold milnorMonomial
    rw [hP.monomial_sq]
    simp
  | succ m ih =>
    intro r hm
    rw [milnorAdmissibleSeq_cons r m hm]
    have hmul : sqMonomial (milnorAdmissibleEntry r 1 :: milnorAdmissibleSeq (shiftExp r)) =
        HopfInvariantOne.Specs.SteenrodAlgebra.sq (milnorAdmissibleEntry r 1) * sqMonomial (milnorAdmissibleSeq (shiftExp r)) := by
      simp [sqMonomial]
    rw [hmul, pairing_sq_mul P hP, (slice_milnorMonomial r).2]
    exact ih (shiftExp r) (milnorMaxIndex_shiftExp r m hm)

end HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.TriangularDiag
