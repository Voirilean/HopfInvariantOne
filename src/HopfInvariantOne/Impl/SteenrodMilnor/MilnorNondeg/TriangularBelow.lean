import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SteenrodMilnorFacts
import HopfInvariantOne.Specs.MilnorPairingMatrix
import HopfInvariantOne.Specs.MilnorSeqFacts

/-!
# Below-diagonal vanishing of the Milnor pairing (`M1D2C`)

Proves the off-diagonal half of Milnor 1958, Lemma 8 at `p = 2` (pp. 160–161 and
Appendix 1, p. 171): if `milnorExponentDeg r = milnorExponentDeg s` and
`lexLtFromRight (milnorAdmissibleSeq s) (milnorAdmissibleSeq r)`, then
`P (milnorMonomial r) (sqMonomial (milnorAdmissibleSeq s)) = 0`.
-/

namespace HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.TriangularBelow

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
    P p (HopfInvariantOne.Specs.SteenrodAlgebra.sq d) =
      MvPolynomial.coeff (Finsupp.single (1 : ℕ+) d) p := by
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
    P (sliceTensor d x) b =
      evalTensorPairing P (HopfInvariantOne.Specs.SteenrodAlgebra.sq d) b x := by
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

/-- `slice 0 (X i) = X i`. -/
private lemma slice_X_zero (i : ℕ+) :
    slice 0 (MvPolynomial.X i) = MvPolynomial.X i := by
  change sliceTensor 0 (milnorComul (MvPolynomial.X i)) = MvPolynomial.X i
  simp only [milnorComul, MvPolynomial.aeval_X, map_sum, sliceTensor_tmul]
  have hmem : (i : ℕ) ∈ Finset.range ((i : ℕ) + 1) := by
    rw [Finset.mem_range]; omega
  rw [Finset.sum_eq_single_of_mem (i : ℕ) hmem]
  · rw [Nat.sub_self, coeff_single_one_xi_pow 0 (2 ^ (i : ℕ)) 0 (Nat.two_pow_pos _)]
    simp [xi_pos i.pos]
    rfl
  · intro a ha hne
    rw [Finset.mem_range] at ha
    rw [coeff_single_one_xi_pow ((i : ℕ) - a) (2 ^ a) 0 (Nat.two_pow_pos a)]
    have h0 : (i : ℕ) - a ≠ 0 := by omega
    have hpow : (0 : ℕ) ≠ 2 ^ a := (Nat.two_pow_pos a).ne
    by_cases h1 : (i : ℕ) - a = 1
    · simp [h0, h1, hpow]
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

/-- `slice d (X i) = 0` for `d ≠ 0` and `d ≠ 2^(i - 1)`. -/
private lemma slice_X_of_ne (i : ℕ+) (d : ℕ) (hd0 : d ≠ 0) (hdtop : d ≠ 2 ^ ((i : ℕ) - 1)) :
    slice d (MvPolynomial.X i) = 0 := by
  change sliceTensor d (milnorComul (MvPolynomial.X i)) = 0
  simp only [milnorComul, MvPolynomial.aeval_X, map_sum, sliceTensor_tmul]
  apply Finset.sum_eq_zero
  intro a ha
  rw [Finset.mem_range] at ha
  rw [coeff_single_one_xi_pow ((i : ℕ) - a) (2 ^ a) d (Nat.two_pow_pos a)]
  by_cases h0 : (i : ℕ) - a = 0
  · simp [h0, hd0]
  · by_cases h1 : (i : ℕ) - a = 1
    · have ha_eq : a = (i : ℕ) - 1 := by omega
      subst ha_eq
      simp [h0, h1, hdtop]
    · simp [h0, h1]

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

private lemma milnorExponentDeg_add (r₁ r₂ : ℕ+ →₀ ℕ) :
    milnorExponentDeg (r₁ + r₂) = milnorExponentDeg r₁ + milnorExponentDeg r₂ := by
  unfold milnorExponentDeg
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

private lemma milnorExponentDeg_single (i : ℕ+) :
    milnorExponentDeg (Finsupp.single i 1) = 2 ^ (i : ℕ) - 1 := by
  unfold milnorExponentDeg
  rw [Finsupp.sum_single_index (by simp)]
  simp [milnorVarDeg]

private lemma milnorExponentDeg_shiftExp_single (i : ℕ+) :
    milnorExponentDeg (shiftExp (Finsupp.single i 1)) + 2 ^ ((i : ℕ) - 1) =
      milnorExponentDeg (Finsupp.single i 1) := by
  rw [milnorExponentDeg_single]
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
    simp [milnorExponentDeg]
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
    rw [heq, milnorExponentDeg_single]
    simp only [PNat.mk_coe]
    have hpow : 2 ^ (i : ℕ) = 2 ^ ((i : ℕ) - 1) + 2 ^ ((i : ℕ) - 1) := by
      have hi : (i : ℕ) = ((i : ℕ) - 1) + 1 := by omega
      conv_lhs => rw [hi, pow_succ]
      omega
    have hge1 : 1 ≤ 2 ^ ((i : ℕ) - 1) := Nat.one_le_two_pow
    omega

private lemma milnorAdmissibleEntry_add (r₁ r₂ : ℕ+ →₀ ℕ) (k : ℕ) :
    milnorAdmissibleEntry (r₁ + r₂) k =
      milnorAdmissibleEntry r₁ k + milnorAdmissibleEntry r₂ k := by
  unfold milnorAdmissibleEntry
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> ring)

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

/-! ### Support bound for `slice d (milnorMonomial r)` -/

/-- Predicate on exponent functions `t` that can appear in `slice d (ξ^r)`:
exact degree drop by `d`, and every admissible entry dominates `I_{k+2}(r)`. -/
private def SliceTarget (r : ℕ+ →₀ ℕ) (d : ℕ) (t : ℕ+ →₀ ℕ) : Prop :=
  milnorExponentDeg t + d = milnorExponentDeg r ∧
    ∀ k : ℕ, milnorAdmissibleEntry r (k + 2) ≤ milnorAdmissibleEntry t (k + 1)

private lemma mul_mem_span_sliceTarget
    {r₁ r₂ : ℕ+ →₀ ℕ} {a b : ℕ} {p₁ p₂ : MilnorDual}
    (hp₁ : p₁ ∈ Submodule.span (ZMod 2) { q : MilnorDual | ∃ t, SliceTarget r₁ a t ∧ q = milnorMonomial t })
    (hp₂ : p₂ ∈ Submodule.span (ZMod 2) { q : MilnorDual | ∃ t, SliceTarget r₂ b t ∧ q = milnorMonomial t }) :
    p₁ * p₂ ∈ Submodule.span (ZMod 2)
      { q : MilnorDual | ∃ t, SliceTarget (r₁ + r₂) (a + b) t ∧ q = milnorMonomial t } := by
  induction hp₁ using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    rcases hx with ⟨t₁, ht₁, rfl⟩
    induction hp₂ using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
    | mem y hy =>
      rcases hy with ⟨t₂, ht₂, rfl⟩
      apply Submodule.subset_span
      refine ⟨t₁ + t₂, ?_, ?_⟩
      · constructor
        · rw [milnorExponentDeg_add, milnorExponentDeg_add]
          have h1 := ht₁.1
          have h2 := ht₂.1
          omega
        · intro k
          rw [milnorAdmissibleEntry_add, milnorAdmissibleEntry_add]
          exact Nat.add_le_add (ht₁.2 k) (ht₂.2 k)
      · unfold milnorMonomial
        rw [MvPolynomial.monomial_mul, one_mul]

/-- Every monomial appearing in `slice d (ξ^r)` has degree `deg r - d` and satisfies
`I_{k+1}(t) ≥ I_{k+2}(r)` for all `k`. -/
private lemma slice_mem_span (r : ℕ+ →₀ ℕ) :
    ∀ d : ℕ, slice d (milnorMonomial r) ∈ Submodule.span (ZMod 2)
      { q : MilnorDual | ∃ t, SliceTarget r d t ∧ q = milnorMonomial t } := by
  induction r using Finsupp.induction_linear with
  | h0 =>
    intro d
    by_cases hd : d = 0
    · subst hd
      have hslice : slice 0 (milnorMonomial 0) = milnorMonomial 0 := by
        change sliceTensor 0 (milnorComul 1) = milnorMonomial 0
        rw [map_one]
        change sliceTensor 0 (1 ⊗ₜ[ZMod 2] 1) = 1
        rw [sliceTensor_tmul]
        have h1 : (1 : MilnorDual) = MvPolynomial.monomial 0 1 := rfl
        rw [h1, MvPolynomial.coeff_monomial]
        simp
      rw [hslice]
      apply Submodule.subset_span
      refine ⟨0, ⟨by simp [milnorExponentDeg], fun k => by simp [milnorAdmissibleEntry]⟩, rfl⟩
    · have hslice : slice d (milnorMonomial 0) = 0 := by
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
          exact hd h.symm
        simp [hne]
      rw [hslice]
      exact Submodule.zero_mem _
  | hsingle i e =>
    induction e with
    | zero =>
      intro d
      simp only [Finsupp.single_zero]
      by_cases hd : d = 0
      · subst hd
        have hslice : slice 0 (milnorMonomial 0) = milnorMonomial 0 := by
          change sliceTensor 0 (milnorComul 1) = milnorMonomial 0
          rw [map_one]
          change sliceTensor 0 (1 ⊗ₜ[ZMod 2] 1) = 1
          rw [sliceTensor_tmul]
          have h1 : (1 : MilnorDual) = MvPolynomial.monomial 0 1 := rfl
          rw [h1, MvPolynomial.coeff_monomial]
          simp
        rw [hslice]
        apply Submodule.subset_span
        refine ⟨0, ⟨by simp [milnorExponentDeg], fun k => by simp [milnorAdmissibleEntry]⟩, rfl⟩
      · have hslice : slice d (milnorMonomial 0) = 0 := by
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
            exact hd h.symm
          simp [hne]
        rw [hslice]
        exact Submodule.zero_mem _
    | succ e ih =>
      intro d
      have hsplit : Finsupp.single i (e + 1) = Finsupp.single i 1 + Finsupp.single i e := by
        rw [← Finsupp.single_add]; congr 1; omega
      have hmon : milnorMonomial (Finsupp.single i (e + 1)) =
          MvPolynomial.X i * milnorMonomial (Finsupp.single i e) := by
        rw [hsplit]
        unfold milnorMonomial
        rw [← one_mul (1 : ZMod 2), ← MvPolynomial.monomial_mul]
        rfl
      rw [hmon, slice_mul]
      apply Submodule.sum_mem
      intro a ha
      rw [Finset.mem_range] at ha
      have hda : a + (d - a) = d := by omega
      rw [hsplit]
      have hX : slice a (MvPolynomial.X i) ∈ Submodule.span (ZMod 2)
          { q : MilnorDual | ∃ t, SliceTarget (Finsupp.single i 1) a t ∧ q = milnorMonomial t } := by
        by_cases ha0 : a = 0
        · subst ha0
          rw [slice_X_zero]
          apply Submodule.subset_span
          refine ⟨Finsupp.single i 1, ?_, ?_⟩
          · constructor
            · omega
            · intro k
              unfold milnorAdmissibleEntry
              rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
              by_cases hk2 : k + 2 ≤ (i : ℕ)
              · have hk1 : k + 1 ≤ (i : ℕ) := by omega
                simp only [hk2, hk1, ↓reduceIte, one_mul]
                exact Nat.pow_le_pow_right (by omega) (by omega)
              · simp [hk2]
          · unfold milnorMonomial
            rfl
        · by_cases hatop : a = 2 ^ ((i : ℕ) - 1)
          · subst hatop
            rw [slice_X_top]
            apply Submodule.subset_span
            refine ⟨shiftExp (Finsupp.single i 1), ?_, (milnorMonomial_shiftExp_single i).symm⟩
            constructor
            · exact milnorExponentDeg_shiftExp_single i
            · intro k
              rw [milnorAdmissibleEntry_succ]
          · rw [slice_X_of_ne i a ha0 hatop]
            exact Submodule.zero_mem _
      have hprod := mul_mem_span_sliceTarget hX (ih (d - a))
      rwa [hda] at hprod
  | hadd r₁ r₂ hr₁ hr₂ =>
    intro d
    have hmon : milnorMonomial (r₁ + r₂) = milnorMonomial r₁ * milnorMonomial r₂ := by
      unfold milnorMonomial
      rw [MvPolynomial.monomial_mul, one_mul]
    rw [hmon, slice_mul]
    apply Submodule.sum_mem
    intro a ha
    rw [Finset.mem_range] at ha
    have hda : a + (d - a) = d := by omega
    have hprod := mul_mem_span_sliceTarget (hr₁ a) (hr₂ (d - a))
    rwa [hda] at hprod

/-! ### Entrywise characterization and monotonicity of `lexLtFromRight` -/

private lemma milnorAdmissibleEntry_eq_zero_of_gt (r : ℕ+ →₀ ℕ) (j : ℕ)
    (hj : milnorMaxIndex r ≤ j) :
    milnorAdmissibleEntry r (j + 1) = 0 := by
  unfold milnorAdmissibleEntry Finsupp.sum
  apply Finset.sum_eq_zero
  intro i hi
  have hle : (i : ℕ) ≤ milnorMaxIndex r :=
    Finset.le_sup (f := fun x : ℕ+ => (x : ℕ)) hi
  have hlt : ¬ j + 1 ≤ (i : ℕ) := by omega
  exact if_neg hlt

private lemma padRightZeros_milnorAdmissibleSeq_getElem (r : ℕ+ →₀ ℕ) (len j : ℕ)
    (hlen : milnorMaxIndex r ≤ len) (hj : j < len) :
    (padRightZeros (milnorAdmissibleSeq r) len)[j]! = milnorAdmissibleEntry r (j + 1) := by
  have hlen_seq : (milnorAdmissibleSeq r).length = milnorMaxIndex r := by
    simp [milnorAdmissibleSeq]
  unfold padRightZeros
  by_cases hjm : j < milnorMaxIndex r
  · have hlt : j < (milnorAdmissibleSeq r).length := by omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hlt,
      List.getElem?_eq_getElem hlt]
    simp [milnorAdmissibleSeq]
  · have hge : (milnorAdmissibleSeq r).length ≤ j := by omega
    have hlt_rep : j - (milnorAdmissibleSeq r).length < len - (milnorAdmissibleSeq r).length := by
      omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right hge,
      List.getElem?_replicate]
    simp only [hlt_rep, ↓reduceIte, Option.getD_some]
    exact (milnorAdmissibleEntry_eq_zero_of_gt r j (by omega)).symm

private lemma lexLtFromRight_iff_entry (s r : ℕ+ →₀ ℕ) :
    lexLtFromRight (milnorAdmissibleSeq s) (milnorAdmissibleSeq r) ↔
      ∃ k : ℕ,
        (∀ t : ℕ, k < t → milnorAdmissibleEntry s (t + 1) = milnorAdmissibleEntry r (t + 1)) ∧
        milnorAdmissibleEntry s (k + 1) < milnorAdmissibleEntry r (k + 1) := by
  have hls : (milnorAdmissibleSeq s).length = milnorMaxIndex s := by simp [milnorAdmissibleSeq]
  have hlr : (milnorAdmissibleSeq r).length = milnorMaxIndex r := by simp [milnorAdmissibleSeq]
  unfold lexLtFromRight
  constructor
  · rintro ⟨k, hk, heq, hlt⟩
    refine ⟨k, ?_, ?_⟩
    · intro t hkt
      by_cases ht : t < max (milnorAdmissibleSeq s).length (milnorAdmissibleSeq r).length
      · have hs := padRightZeros_milnorAdmissibleSeq_getElem s
          (max (milnorAdmissibleSeq s).length (milnorAdmissibleSeq r).length) t
          (by omega) ht
        have hr := padRightZeros_milnorAdmissibleSeq_getElem r
          (max (milnorAdmissibleSeq s).length (milnorAdmissibleSeq r).length) t
          (by omega) ht
        rw [← hs, ← hr]
        exact heq t hkt ht
      · rw [milnorAdmissibleEntry_eq_zero_of_gt s t (by omega),
            milnorAdmissibleEntry_eq_zero_of_gt r t (by omega)]
    · have hs := padRightZeros_milnorAdmissibleSeq_getElem s
        (max (milnorAdmissibleSeq s).length (milnorAdmissibleSeq r).length) k
        (by omega) hk
      have hr := padRightZeros_milnorAdmissibleSeq_getElem r
        (max (milnorAdmissibleSeq s).length (milnorAdmissibleSeq r).length) k
        (by omega) hk
      rw [← hs, ← hr]
      exact hlt
  · rintro ⟨k, heq, hlt⟩
    have hk_r : k < milnorMaxIndex r := by
      by_contra hge
      have hz := milnorAdmissibleEntry_eq_zero_of_gt r k (by omega)
      omega
    have hk : k < max (milnorAdmissibleSeq s).length (milnorAdmissibleSeq r).length := by omega
    refine ⟨k, hk, ?_, ?_⟩
    · intro t hkt ht
      rw [padRightZeros_milnorAdmissibleSeq_getElem s _ t (by omega) ht,
          padRightZeros_milnorAdmissibleSeq_getElem r _ t (by omega) ht]
      exact heq t hkt
    · rw [padRightZeros_milnorAdmissibleSeq_getElem s _ k (by omega) hk,
          padRightZeros_milnorAdmissibleSeq_getElem r _ k (by omega) hk]
      exact hlt

private lemma list_sum_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

private lemma sum_milnorAdmissibleSeq_eq_range (r : ℕ+ →₀ ℕ) (N : ℕ)
    (hN : milnorMaxIndex r ≤ N) :
    (milnorAdmissibleSeq r).sum = ∑ j ∈ Finset.range N, milnorAdmissibleEntry r (j + 1) := by
  unfold milnorAdmissibleSeq
  rw [list_sum_map_range]
  apply Finset.sum_subset (Finset.range_mono hN)
  intro j _ hnj
  rw [Finset.mem_range] at hnj
  exact milnorAdmissibleEntry_eq_zero_of_gt r j (by omega)

/-- Under equal total degrees, `I(s) < I(r)` cannot occur at index `0`, hence
descends to `I(shiftExp s) < I(shiftExp r)`. -/
private lemma lexLtFromRight_shiftExp (s r : ℕ+ →₀ ℕ)
    (hsum : (milnorAdmissibleSeq s).sum = (milnorAdmissibleSeq r).sum)
    (hlex : lexLtFromRight (milnorAdmissibleSeq s) (milnorAdmissibleSeq r)) :
    lexLtFromRight (milnorAdmissibleSeq (shiftExp s)) (milnorAdmissibleSeq (shiftExp r)) := by
  rw [lexLtFromRight_iff_entry] at hlex ⊢
  rcases hlex with ⟨k, heq, hlt⟩
  cases k with
  | zero =>
    exfalso
    let N := max (milnorMaxIndex s) (milnorMaxIndex r) + 1
    have hss := sum_milnorAdmissibleSeq_eq_range s N (by omega)
    have hsr := sum_milnorAdmissibleSeq_eq_range r N (by omega)
    rw [hss, hsr] at hsum
    have hlt_sum :
        ∑ j ∈ Finset.range N, milnorAdmissibleEntry s (j + 1) <
        ∑ j ∈ Finset.range N, milnorAdmissibleEntry r (j + 1) := by
      apply Finset.sum_lt_sum
      · intro j _
        cases j with
        | zero => exact Nat.le_of_lt hlt
        | succ j => exact le_of_eq (heq (j + 1) (Nat.succ_pos j))
      · exact ⟨0, Finset.mem_range.mpr (by omega), hlt⟩
    omega
  | succ k' =>
    refine ⟨k', ?_, ?_⟩
    · intro t ht
      rw [← milnorAdmissibleEntry_succ, ← milnorAdmissibleEntry_succ]
      exact heq (t + 1) (by omega)
    · rw [← milnorAdmissibleEntry_succ, ← milnorAdmissibleEntry_succ]
      exact hlt

/-- Monotonicity of `lexLtFromRight` under entrywise `≤` on the right argument. -/
private lemma lexLtFromRight_of_pointwise_le (a b c : ℕ+ →₀ ℕ)
    (hab : lexLtFromRight (milnorAdmissibleSeq a) (milnorAdmissibleSeq b))
    (hbc : ∀ j : ℕ, milnorAdmissibleEntry b (j + 1) ≤ milnorAdmissibleEntry c (j + 1)) :
    lexLtFromRight (milnorAdmissibleSeq a) (milnorAdmissibleSeq c) := by
  rw [lexLtFromRight_iff_entry] at hab ⊢
  rcases hab with ⟨k, heq_ab, hlt_ab⟩
  let N := max (milnorMaxIndex b) (milnorMaxIndex c)
  let D := (Finset.range N).filter
    (fun j => milnorAdmissibleEntry b (j + 1) < milnorAdmissibleEntry c (j + 1))
  by_cases hD : D.Nonempty
  · let u := D.max' hD
    have hu_mem : u ∈ D := Finset.max'_mem D hD
    have hu_lt : milnorAdmissibleEntry b (u + 1) < milnorAdmissibleEntry c (u + 1) :=
      (Finset.mem_filter.mp hu_mem).2
    have hbc_eq_gt : ∀ t : ℕ, u < t →
        milnorAdmissibleEntry b (t + 1) = milnorAdmissibleEntry c (t + 1) := by
      intro t htu
      by_cases htN : t < N
      · have hnot : t ∉ D := by
          intro htD
          have hle := Finset.le_max' D t htD
          omega
        simp only [D, Finset.mem_filter, Finset.mem_range, not_and] at hnot
        have hnotlt : ¬ milnorAdmissibleEntry b (t + 1) < milnorAdmissibleEntry c (t + 1) :=
          hnot htN
        have hle := hbc t
        omega
      · rw [milnorAdmissibleEntry_eq_zero_of_gt b t (by omega),
            milnorAdmissibleEntry_eq_zero_of_gt c t (by omega)]
    by_cases huk : k < u
    · refine ⟨u, ?_, ?_⟩
      · intro t htu
        rw [heq_ab t (by omega), hbc_eq_gt t htu]
      · rw [heq_ab u huk]
        exact hu_lt
    · refine ⟨k, ?_, ?_⟩
      · intro t htk
        rw [heq_ab t htk, hbc_eq_gt t (by omega)]
      · exact lt_of_lt_of_le hlt_ab (hbc k)
  · rw [Finset.not_nonempty_iff_eq_empty] at hD
    have hbc_eq : ∀ t : ℕ,
        milnorAdmissibleEntry b (t + 1) = milnorAdmissibleEntry c (t + 1) := by
      intro t
      by_cases htN : t < N
      · have hnot : t ∉ D := by rw [hD]; simp
        simp only [D, Finset.mem_filter, Finset.mem_range, not_and] at hnot
        have hnotlt := hnot htN
        have hle := hbc t
        omega
      · rw [milnorAdmissibleEntry_eq_zero_of_gt b t (by omega),
            milnorAdmissibleEntry_eq_zero_of_gt c t (by omega)]
    refine ⟨k, ?_, ?_⟩
    · intro t htk
      rw [heq_ab t htk, hbc_eq t]
    · rw [← hbc_eq k]
      exact hlt_ab

/-! ### Main theorem -/

/-- Card `M1D2C` (Milnor 1958, Lemma 8 at `p = 2`): pairings vanish strictly
below the diagonal in the right-lex order. -/
theorem milnor_pairing_below
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    (_hFin : MilnorDegreeFinite)
    (hCorr : MilnorAdmissibleCorrespondence)
    (hSeq : MilnorAdmissibleSeqFacts) :
    ∀ r s : ℕ+ →₀ ℕ,
      milnorExponentDeg r = milnorExponentDeg s →
      lexLtFromRight (milnorAdmissibleSeq s) (milnorAdmissibleSeq r) →
      P (milnorMonomial r) (sqMonomial (milnorAdmissibleSeq s)) = 0 := by
  suffices h : ∀ m : ℕ, ∀ r s : ℕ+ →₀ ℕ,
      milnorMaxIndex s = m →
      milnorExponentDeg r = milnorExponentDeg s →
      lexLtFromRight (milnorAdmissibleSeq s) (milnorAdmissibleSeq r) →
      P (milnorMonomial r) (sqMonomial (milnorAdmissibleSeq s)) = 0 by
    intro r s hdeg hlex
    exact h (milnorMaxIndex s) r s rfl hdeg hlex
  intro m
  induction m with
  | zero =>
    intro r s hs0 hdeg hlex
    have hs : s = 0 := by
      ext i
      by_contra hne
      have hi : i ∈ s.support := Finsupp.mem_support_iff.mpr hne
      have hle : (i : ℕ) ≤ milnorMaxIndex s :=
        Finset.le_sup (f := fun j : ℕ+ => (j : ℕ)) hi
      have hpos : 0 < (i : ℕ) := i.pos
      omega
    subst hs
    have hr : r = 0 := by
      have hdeg0 : milnorExponentDeg r = 0 := by
        rw [hdeg]
        simp [milnorExponentDeg]
      ext i
      by_contra hne
      have hi : i ∈ r.support := Finsupp.mem_support_iff.mpr hne
      have hterm : r i * milnorVarDeg i ≤ milnorExponentDeg r := by
        unfold milnorExponentDeg Finsupp.sum
        exact Finset.single_le_sum (f := fun a => r a * milnorVarDeg a) (fun _ _ => Nat.zero_le _) hi
      have hpos1 : 0 < r i := Nat.pos_of_ne_zero hne
      have hpos2 : 0 < milnorVarDeg i := by
        unfold milnorVarDeg
        have hi1 : 1 ≤ (i : ℕ) := i.pos
        have h2 : 2 ≤ 2 ^ (i : ℕ) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (i : ℕ) := Nat.pow_le_pow_right (by omega) hi1
        omega
      have hmul : 0 < r i * milnorVarDeg i := Nat.mul_pos hpos1 hpos2
      omega
    subst hr
    exact False.elim (hSeq.not_lex_self _ hlex)
  | succ m ih =>
    intro r s hsm hdeg hlex
    rw [milnorAdmissibleSeq_cons s m hsm]
    have hmul : sqMonomial (milnorAdmissibleEntry s 1 :: milnorAdmissibleSeq (shiftExp s)) =
        HopfInvariantOne.Specs.SteenrodAlgebra.sq (milnorAdmissibleEntry s 1) *
          sqMonomial (milnorAdmissibleSeq (shiftExp s)) := by
      simp [sqMonomial]
    rw [hmul, pairing_sq_mul P hP]
    have hspan := slice_mem_span r (milnorAdmissibleEntry s 1)
    have hsum_eq : (milnorAdmissibleSeq s).sum = (milnorAdmissibleSeq r).sum := by
      rw [hCorr.sum_deg s, hCorr.sum_deg r, hdeg]
    have hlex_shift :
        lexLtFromRight (milnorAdmissibleSeq (shiftExp s))
          (milnorAdmissibleSeq (shiftExp r)) :=
      lexLtFromRight_shiftExp s r hsum_eq hlex
    have hdeg_s_split :
        milnorExponentDeg s =
          milnorAdmissibleEntry s 1 + milnorExponentDeg (shiftExp s) := by
      rw [← hCorr.sum_deg s, milnorAdmissibleSeq_cons s m hsm, List.sum_cons, hCorr.sum_deg]
    refine Submodule.span_induction
      (p := fun x _ => P x (sqMonomial (milnorAdmissibleSeq (shiftExp s))) = 0)
      ?_ ?_ ?_ ?_ hspan
    · intro x hx
      rcases hx with ⟨t, ht, rfl⟩
      have hdeg_t : milnorExponentDeg t = milnorExponentDeg (shiftExp s) := by
        have h1 := ht.1
        omega
      have hlex_t :
          lexLtFromRight (milnorAdmissibleSeq (shiftExp s)) (milnorAdmissibleSeq t) := by
        apply lexLtFromRight_of_pointwise_le (shiftExp s) (shiftExp r) t hlex_shift
        intro j
        rw [← milnorAdmissibleEntry_succ r j]
        exact ht.2 j
      exact ih t (shiftExp s) (milnorMaxIndex_shiftExp s m hsm) hdeg_t hlex_t
    · simp
    · intro x y _ _ hx hy
      simp [map_add, hx, hy]
    · intro c x _ hx
      simp [map_smul, hx]

end HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.TriangularBelow
