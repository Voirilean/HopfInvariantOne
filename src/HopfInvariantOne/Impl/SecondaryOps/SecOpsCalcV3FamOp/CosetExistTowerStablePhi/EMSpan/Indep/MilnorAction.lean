import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import HopfInvariantOne.Specs.SecondaryOpsV2
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.MilnorSq

/-!
# Steenrod Algebra Action on Iterated Cross-Product Monomials via Milnor Pairing

Proves that for any homogeneous `a ∈ A_d`, any space `X`, and any `u ∈ H¹(X; ℤ₂)`,
`α.act d a (∑ 2^{i_t}) (∏_t u^{2^{i_t}}) = ∑_r P(∏_t ξ_{r_t}^{2^{i_t}}, a) • (∏_t u^{2^{i_t + r_t}})`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.MilnorAction

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.IterProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.SqCupPow
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.MilnorSq

/-! ### Frobenius in `ZMod 2`-algebras and `milnorComul` on `milnorMonom` -/

private lemma add_pow_two_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : (2 : R) = 0 := by
    have h := congrArg (algebraMap (ZMod 2) R) (by decide : (2 : ZMod 2) = 0)
    simpa only [map_ofNat, map_zero] using h
  calc (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
    _ = a ^ 2 + 0 * (a * b) + b ^ 2 := by rw [h2]
    _ = a ^ 2 + b ^ 2 := by simp

private lemma sum_pow_two_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert ha ih =>
    rw [Finset.sum_insert ha, add_pow_two_zmod2, ih, Finset.sum_insert ha]

private lemma sum_pow_two_pow_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    {ι : Type*} (s : Finset ι) (f : ι → R) (n : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ n) = ∑ i ∈ s, (f i) ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ih, sum_pow_two_zmod2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul]

private lemma prod_tmul {ι : Type*} (s : Finset ι) (f g : ι → MilnorDual) :
    (∏ i ∈ s, f i ⊗ₜ[ZMod 2] g i) = (∏ i ∈ s, f i) ⊗ₜ[ZMod 2] (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Algebra.TensorProduct.one_def]
  | insert ha ih =>
    rw [Finset.prod_insert ha, ih, Algebra.TensorProduct.tmul_mul_tmul,
      Finset.prod_insert ha, Finset.prod_insert ha]

lemma milnorComul_xi_pow_two (r s : ℕ) :
    milnorComul ((xi r) ^ (2 ^ s)) =
      ∑ b ∈ Finset.range (r + 1),
        ((xi (r - b)) ^ (2 ^ (b + s))) ⊗ₜ[ZMod 2] ((xi b) ^ (2 ^ s)) := by
  by_cases hr : r = 0
  · subst hr
    simp [xi_zero, Algebra.TensorProduct.one_def]
  · have hpos : 0 < r := Nat.pos_of_ne_zero hr
    rw [xi_pos hpos, map_pow]
    simp only [milnorComul, MvPolynomial.aeval_X]
    rw [sum_pow_two_pow_zmod2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Algebra.TensorProduct.tmul_pow, ← pow_mul, ← pow_add]
    rfl

lemma milnorComul_milnorMonom (m : ℕ) (i r : Fin m → ℕ) :
    milnorComul (milnorMonom m i r) =
      ∑ r' ∈ Fintype.piFinset (fun t => Finset.range (r t + 1)),
        milnorMonom m (fun t => i t + r' t) (fun t => r t - r' t) ⊗ₜ[ZMod 2]
          milnorMonom m i r' := by
  unfold milnorMonom
  rw [map_prod]
  have hfac : ∀ t : Fin m,
      milnorComul ((xi (r t)) ^ (2 ^ (i t))) =
        ∑ b ∈ Finset.range (r t + 1),
          ((xi (r t - b)) ^ (2 ^ (i t + b))) ⊗ₜ[ZMod 2] ((xi b) ^ (2 ^ (i t))) := by
    intro t
    rw [milnorComul_xi_pow_two (r t) (i t)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Nat.add_comm b (i t)]
  simp_rw [hfac]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  exact prod_tmul Finset.univ _ _

/-! ### Weighted homogeneity of `milnorMonom` -/

private lemma xi_mem_milnorDegreePiece (k : ℕ) :
    xi k ∈ milnorDegreePiece (2 ^ k - 1) := by
  change MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi k) (2 ^ k - 1)
  by_cases hk : k = 0
  · subst hk; simpa [xi_zero] using (MvPolynomial.isWeightedHomogeneous_one (ZMod 2) milnorVarDeg)
  · have hpos : 0 < k := Nat.pos_of_ne_zero hk
    rw [xi_pos hpos]
    exact MvPolynomial.isWeightedHomogeneous_X (ZMod 2) milnorVarDeg ⟨k, hpos⟩

lemma milnorMonom_mem_degreePiece (m : ℕ) (i r : Fin m → ℕ) :
    milnorMonom m i r ∈ milnorDegreePiece (∑ t : Fin m, 2 ^ (i t) * (2 ^ (r t) - 1)) := by
  change MvPolynomial.IsWeightedHomogeneous milnorVarDeg
    (∏ t : Fin m, (xi (r t)) ^ (2 ^ (i t))) (∑ t : Fin m, 2 ^ (i t) * (2 ^ (r t) - 1))
  have hgen : ∀ s : Finset (Fin m),
      MvPolynomial.IsWeightedHomogeneous milnorVarDeg
        (∏ t ∈ s, (xi (r t)) ^ (2 ^ (i t))) (∑ t ∈ s, 2 ^ (i t) * (2 ^ (r t) - 1)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (MvPolynomial.isWeightedHomogeneous_one (ZMod 2) milnorVarDeg)
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have h1 : MvPolynomial.IsWeightedHomogeneous milnorVarDeg
          ((xi (r a)) ^ (2 ^ (i a))) (2 ^ (i a) * (2 ^ (r a) - 1)) :=
        (xi_mem_milnorDegreePiece (r a)).pow (2 ^ (i a))
      exact h1.mul ih
  exact hgen Finset.univ

/-! ### Linearity helpers for `SteenrodAction` -/

private lemma act_zero_left {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) {X : Type} [TopologicalSpace X]
    (n : ℕ) (x : SingCohomology X n) :
    α.act d 0 n x = 0 := by
  have h := hα.act_add d 0 0 n x
  rw [add_zero] at h
  exact add_left_eq_self.mp h.symm

private lemma act_smul_left {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) (c : ZMod 2) (a : ↥(steenrodDegreePiece d))
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    α.act d (c • a) n x = c • α.act d a n x := by
  fin_cases c
  · simp [act_zero_left hα]
  · simp

private lemma cast_iterMonom_eq {X : Type} [TopologicalSpace X] (u : SingCohomology X 1)
    (m : ℕ) {f g : Fin m → ℕ} (hfg : f = g) {d : ℕ}
    (hf : (∑ t, f t) = d) (hg : (∑ t, g t) = d) :
    cohomologyCast hf (iterMonom u m f) = cohomologyCast hg (iterMonom u m g) := by
  subst hfg; rfl

private lemma act_cohomologyCast {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (_hα : SteenrodActionProps S α) (d : ℕ) (a : ↥(steenrodDegreePiece d))
    {X : Type} [TopologicalSpace X] {n₁ n₂ : ℕ} (h : n₁ = n₂) (x : SingCohomology X n₁) :
    α.act d a n₂ (cohomologyCast h x) =
      cohomologyCast (by omega : n₁ + d = n₂ + d) (α.act d a n₁ x) := by
  subst h; rfl

private lemma milnorWeight_split {m : ℕ} (i r r' : Fin m → ℕ) (hle : ∀ t, r' t ≤ r t) :
    (∑ t : Fin m, 2 ^ (i t) * (2 ^ (r' t) - 1)) +
      (∑ t : Fin m, 2 ^ (i t + r' t) * (2 ^ (r t - r' t) - 1)) =
    ∑ t : Fin m, 2 ^ (i t) * (2 ^ (r t) - 1) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 : 1 ≤ 2 ^ (r' t) := Nat.two_pow_pos _
  have h2 : 1 ≤ 2 ^ (r t - r' t) := Nat.two_pow_pos _
  have hadd : r' t + (r t - r' t) = r t := Nat.add_sub_of_le (hle t)
  have hpow : 2 ^ (i t) * 2 ^ (r' t) * 2 ^ (r t - r' t) = 2 ^ (i t) * 2 ^ (r t) := by
    rw [mul_assoc, ← pow_add, hadd]
  zify [h1, h2, Nat.two_pow_pos (r t)]
  have hpowZ : (2 : ℤ) ^ (i t) * (2 : ℤ) ^ (r' t) * (2 : ℤ) ^ (r t - r' t) =
      (2 : ℤ) ^ (i t) * (2 : ℤ) ^ (r t) := by exact_mod_cast hpow
  rw [pow_add]
  linarith

/-! ### Main action formula on `iterMonom` -/

private lemma act_sqMonomial_iterMonom_pow_two
    (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (α : SteenrodAction S) (hα : SteenrodActionProps S α)
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    {X : Type} [TopologicalSpace X] (u : SingCohomology X 1)
    (m : ℕ) :
    ∀ (I : List ℕ) (i : Fin m → ℕ),
      α.act I.sum ⟨sqMonomial I, sqMonomial_mem_degreePiece I⟩
        (∑ t, 2 ^ (i t)) (iterMonom u m (fun t => 2 ^ (i t))) =
      ∑ r ∈ (milnorExpSet m i I.sum).attach,
        P (milnorMonom m i r.1) (sqMonomial I) •
          cohomologyCast (milnorExpSet_sum_eq r.2)
            (iterMonom u m (fun t => 2 ^ (i t + r.1 t)))
  | [], i => by
    have h1 : (⟨sqMonomial [], sqMonomial_mem_degreePiece []⟩ : ↥(steenrodDegreePiece 0)) =
        ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq 0, sq_mem_degreePiece 0⟩ := by
      apply Subtype.ext; simp [sqMonomial, sq_zero]
    simp only [List.sum_nil]
    rw [h1, hα.act_sq 0]
    simpa [sqMonomial, sq_zero] using sq_iterMonom_pow_two S hS P hP u m i 0
  | k :: I', i => by
    have hsum : (k :: I').sum = k + I'.sum := rfl
    have hmul : sqMonomial (k :: I') = HopfInvariantOne.Specs.SteenrodAlgebra.sq k * sqMonomial I' := rfl
    have hact := hα.act_mul k I'.sum ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩
      ⟨sqMonomial I', sqMonomial_mem_degreePiece I'⟩
      (∑ t, 2 ^ (i t)) (iterMonom u m (fun t => 2 ^ (i t)))
      (by rw [← hmul, ← hsum]; exact sqMonomial_mem_degreePiece (k :: I'))
    have hLHS : α.act (k + I'.sum) ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq k * sqMonomial I', by
        rw [← hmul, ← hsum]; exact sqMonomial_mem_degreePiece (k :: I')⟩
        (∑ t, 2 ^ (i t)) (iterMonom u m (fun t => 2 ^ (i t))) =
      cohomologyCast (by omega : ((∑ t, 2 ^ (i t)) + I'.sum) + k = (∑ t, 2 ^ (i t)) + (k + I'.sum))
        (α.act k ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq k, sq_mem_degreePiece k⟩ ((∑ t, 2 ^ (i t)) + I'.sum)
          (α.act I'.sum ⟨sqMonomial I', sqMonomial_mem_degreePiece I'⟩
            (∑ t, 2 ^ (i t)) (iterMonom u m (fun t => 2 ^ (i t))))) := by
      rw [← hact, cohomologyCast_trans']; rfl
    change α.act (k + I'.sum) ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq k * sqMonomial I', _⟩ _ _ = _
    rw [hLHS, act_sqMonomial_iterMonom_pow_two S hS α hα P hP u m I' i]
    rw [map_sum, cohomologyCast_sum]
    have hinner : ∀ r' ∈ (milnorExpSet m i I'.sum).attach,
        cohomologyCast (by omega : ((∑ t, 2 ^ (i t)) + I'.sum) + k = (∑ t, 2 ^ (i t)) + (k + I'.sum))
          (α.act k ⟨sq k, sq_mem_degreePiece k⟩ ((∑ t, 2 ^ (i t)) + I'.sum)
            (P (milnorMonom m i r'.1) (sqMonomial I') •
              cohomologyCast (milnorExpSet_sum_eq r'.2)
                (iterMonom u m (fun t => 2 ^ (i t + r'.1 t))))) =
        ∑ r'' ∈ (milnorExpSet m (fun t => i t + r'.1 t) k).attach,
          (P (milnorMonom m (fun t => i t + r'.1 t) r''.1) (sq k) *
            P (milnorMonom m i r'.1) (sqMonomial I')) •
            cohomologyCast (by
                have h1 := milnorExpSet_sum_eq r'.2
                have h2 := milnorExpSet_sum_eq r''.2
                have h3 : (∑ t : Fin m, 2 ^ (i t + (r'.1 t + r''.1 t))) =
                    ∑ t : Fin m, 2 ^ (i t + r'.1 t + r''.1 t) := by
                  refine Finset.sum_congr rfl fun t _ => by rw [Nat.add_assoc]
                omega)
              (iterMonom u m (fun t => 2 ^ (i t + (r'.1 t + r''.1 t)))) := by
      intro r' _
      rw [map_smul, act_cohomologyCast hα, hα.act_sq k,
        sq_iterMonom_pow_two S hS P hP u m (fun t => i t + r'.1 t) k,
        cohomologyCast_smul, cohomologyCast_trans', cohomologyCast_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r'' _ => ?_
      rw [cohomologyCast_smul, smul_smul, mul_comm, cohomologyCast_trans']
      congr 1
      exact cast_iterMonom_eq u m (by ext t; rw [Nat.add_assoc]) _ _
    rw [Finset.sum_congr rfl hinner, Finset.sum_sigma']
    symm
    have hRHS : ∀ r ∈ (milnorExpSet m i (k + I'.sum)).attach,
        P (milnorMonom m i r.1) (HopfInvariantOne.Specs.SteenrodAlgebra.sq k * sqMonomial I') •
          cohomologyCast (milnorExpSet_sum_eq r.2)
            (iterMonom u m (fun t => 2 ^ (i t + r.1 t))) =
        ∑ r' ∈ (Fintype.piFinset (fun t => Finset.range (r.1 t + 1))).filter
            (fun r' => r' ∈ milnorExpSet m i I'.sum),
          (P (milnorMonom m (fun t => i t + r' t) (fun t => r.1 t - r' t)) (HopfInvariantOne.Specs.SteenrodAlgebra.sq k) *
            P (milnorMonom m i r') (sqMonomial I')) •
            cohomologyCast (milnorExpSet_sum_eq r.2)
              (iterMonom u m (fun t => 2 ^ (i t + r.1 t))) := by
      intro r _
      have hPeq :
          P (milnorMonom m i r.1) (HopfInvariantOne.Specs.SteenrodAlgebra.sq k * sqMonomial I') =
          ∑ r' ∈ (Fintype.piFinset (fun t => Finset.range (r.1 t + 1))).filter
              (fun r' => r' ∈ milnorExpSet m i I'.sum),
            P (milnorMonom m (fun t => i t + r' t) (fun t => r.1 t - r' t))
              (HopfInvariantOne.Specs.SteenrodAlgebra.sq k) *
            P (milnorMonom m i r') (sqMonomial I') := by
        rw [hP.coprod, milnorComul_milnorMonom, map_sum]
        rw [← Finset.sum_subset (Finset.filter_subset (fun r' => r' ∈ milnorExpSet m i I'.sum)
          (Fintype.piFinset (fun t => Finset.range (r.1 t + 1))))]
        · refine Finset.sum_congr rfl fun r' _ => ?_
          simp [evalTensorPairing]
        · intro r' hr' hnot
          have hne : (∑ t : Fin m, 2 ^ (i t) * (2 ^ (r' t) - 1)) ≠ I'.sum := by
            intro heq
            exact hnot (Finset.mem_filter.mpr ⟨hr', mem_milnorExpSet.mpr heq⟩)
          have h0 : P (milnorMonom m i r') (sqMonomial I') = 0 :=
            hP.graded _ _ hne _ (milnorMonom_mem_degreePiece m i r') _
              (sqMonomial_mem_degreePiece I')
          simp [evalTensorPairing, h0]
      rw [hPeq, Finset.sum_smul]
    change ∑ r ∈ (milnorExpSet m i (k + I'.sum)).attach,
        P (milnorMonom m i r.1) (HopfInvariantOne.Specs.SteenrodAlgebra.sq k * sqMonomial I') •
          cohomologyCast (milnorExpSet_sum_eq r.2)
            (iterMonom u m (fun t => 2 ^ (i t + r.1 t))) = _
    rw [Finset.sum_congr rfl hRHS, Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p hp =>
        let r' := p.2
        have hr' : r' ∈ milnorExpSet m i I'.sum :=
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
        have hle : ∀ t, r' t ≤ p.1.1 t := fun t =>
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp
            (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1 t))
        have hr'' : (fun t => p.1.1 t - r' t) ∈ milnorExpSet m (fun t => i t + r' t) k := by
          rw [mem_milnorExpSet]
          have hsp := milnorWeight_split i p.1.1 r' hle
          have htot := mem_milnorExpSet.mp p.1.2
          have h1 := mem_milnorExpSet.mp hr'
          omega
        ⟨⟨r', hr'⟩, ⟨fun t => p.1.1 t - r' t, hr''⟩⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; simp
    · intro p₁ hp₁ p₂ hp₂ hEq
      have hr'eq : p₁.2 = p₂.2 := congrArg (fun q => q.1.1) hEq
      have hr''eq : (fun t => p₁.1.1 t - p₁.2 t) = (fun t => p₂.1.1 t - p₂.2 t) :=
        congrArg (fun q => q.2.1) hEq
      have hle₁ : ∀ t, p₁.2 t ≤ p₁.1.1 t := fun t =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).1 t))
      have hle₂ : ∀ t, p₂.2 t ≤ p₂.1.1 t := fun t =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).1 t))
      have hr_eq : p₁.1 = p₂.1 := by
        apply Subtype.ext; ext t
        have hsub := congrFun hr''eq t
        have h2 := congrFun hr'eq t
        have := hle₁ t; have := hle₂ t; omega
      exact Sigma.ext hr_eq (heq_of_eq hr'eq)
    · intro q _
      let r : Fin m → ℕ := fun t => q.1.1 t + q.2.1 t
      have hr : r ∈ milnorExpSet m i (k + I'.sum) := by
        rw [mem_milnorExpSet]
        have hle : ∀ t, q.1.1 t ≤ r t := fun t => Nat.le_add_right _ _
        have hsp := milnorWeight_split i r q.1.1 hle
        have hsub : ∀ t, r t - q.1.1 t = q.2.1 t := fun t => by simp [r]
        simp only [hsub] at hsp
        have h1 := mem_milnorExpSet.mp q.1.2
        have h2 := mem_milnorExpSet.mp q.2.2
        omega
      refine ⟨⟨⟨r, hr⟩, q.1.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_attach, true_and, Finset.mem_filter,
          Fintype.mem_piFinset, Finset.mem_range]
        exact ⟨fun t => by dsimp [r]; omega, q.1.2⟩
      · dsimp only
        refine Sigma.ext rfl ?_
        apply heq_of_eq; apply Subtype.ext; ext t; simp [r]
    · intro p hp
      have hle : ∀ t, p.2 t ≤ p.1.1 t := fun t =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1 t))
      congr 1
      exact cast_iterMonom_eq u m (by ext t; rw [Nat.add_sub_of_le (hle t)]) _ _

theorem act_iterMonom_pow_two
    (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (α : SteenrodAction S) (hα : SteenrodActionProps S α)
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    {X : Type} [TopologicalSpace X] (u : SingCohomology X 1)
    (m d : ℕ) (a : ↥(steenrodDegreePiece d)) (i : Fin m → ℕ) :
    α.act d a (∑ t, 2 ^ (i t)) (iterMonom u m (fun t => 2 ^ (i t))) =
    ∑ r ∈ (milnorExpSet m i d).attach,
      P (milnorMonom m i r.1) a.1 •
        cohomologyCast (milnorExpSet_sum_eq r.2)
          (iterMonom u m (fun t => 2 ^ (i t + r.1 t))) := by
  rcases a with ⟨x, hx⟩
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨I, rfl, rfl⟩
    exact act_sqMonomial_iterMonom_pow_two S hS α hα P hP u m I i
  | zero =>
    change α.act d 0 _ _ = _
    rw [act_zero_left hα]
    symm; apply Finset.sum_eq_zero; intro r _; simp
  | add x y hx hy ihx ihy =>
    change α.act d (⟨x, hx⟩ + ⟨y, hy⟩) _ _ = _
    rw [hα.act_add, ihx, ihy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_add, add_smul]
  | smul c x hx ihx =>
    change α.act d (c • ⟨x, hx⟩) _ _ = _
    rw [act_smul_left hα, ihx, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, smul_eq_mul, smul_smul]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.MilnorAction
