import Mathlib.RingTheory.MvPolynomial.Basic
import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SteenrodMilnorFacts
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.SqCupPow

/-!
# Steenrod Square Action on Iterated Cross-Product Monomials

Proves that for any `k : ℕ`, any space `X`, and any `u ∈ H¹(X; ℤ₂)`,
`Sq^k (∏_t u^{2^{i_t}}) = ∑_r P(∏_t ξ_{r_t}^{2^{i_t}}, Sq^k) • (∏_t u^{2^{i_t + r_t}})`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.MilnorSq

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.IterProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.SqCupPow

/-- Finite set of exponent tuples `r : Fin m → ℕ` with Milnor weight `∑ 2^{i t} (2^{r t} - 1) = d`. -/
def milnorExpSet (m : ℕ) (i : Fin m → ℕ) (d : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset (fun _ : Fin m => Finset.range (d + 1))).filter
    (fun r => ∑ t : Fin m, 2 ^ (i t) * (2 ^ (r t) - 1) = d)

lemma mem_milnorExpSet {m : ℕ} {i : Fin m → ℕ} {d : ℕ} {r : Fin m → ℕ} :
    r ∈ milnorExpSet m i d ↔ ∑ t : Fin m, 2 ^ (i t) * (2 ^ (r t) - 1) = d := by
  simp only [milnorExpSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum t
  have hle : 2 ^ (i t) * (2 ^ (r t) - 1) ≤ d := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun t => 2 ^ (i t) * (2 ^ (r t) - 1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  have hpow : r t ≤ 2 ^ (r t) - 1 := by
    induction (r t) with
    | zero => simp
    | succ k ih =>
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have := Nat.two_pow_pos k; omega
  have h2 : 2 ^ (r t) - 1 ≤ 2 ^ (i t) * (2 ^ (r t) - 1) :=
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (i t))
  omega

lemma milnorExpSet_sum_eq {m : ℕ} {i : Fin m → ℕ} {d : ℕ} {r : Fin m → ℕ}
    (hr : r ∈ milnorExpSet m i d) :
    (∑ t : Fin m, 2 ^ (i t + r t)) = (∑ t : Fin m, 2 ^ (i t)) + d := by
  rw [← (mem_milnorExpSet.mp hr), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [pow_add, Nat.mul_sub_left_distrib, mul_one,
    Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos (r t)))]

/-- The Milnor dual monomial `∏_t ξ_{r t}^{2^{i t}}`. -/
noncomputable def milnorMonom (m : ℕ) (i r : Fin m → ℕ) : MilnorDual :=
  ∏ t : Fin m, (xi (r t)) ^ (2 ^ (i t))

lemma P_one_sq (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (k : ℕ) :
    P 1 (sq k) = if k = 0 then 1 else 0 := by
  have h1 : (1 : MilnorDual) = MvPolynomial.monomial 0 1 := by simp [MvPolynomial.monomial_zero']
  rw [h1, hP.monomial_sq 0 k]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · simp only [hk0, ↓reduceIte]; rw [if_neg]; intro heq
    have := congrArg (fun f : ℕ+ →₀ ℕ => f 1) heq; simp at this; exact hk0 this.symm

lemma P_xi_pow_two_sq (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (r j k : ℕ) :
    P ((xi r) ^ (2 ^ j)) (sq k) =
      if r = 0 ∧ k = 0 then 1 else if r = 1 ∧ k = 2 ^ j then 1 else 0 := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [xi_zero, one_pow, true_and, show ¬ ((0 : ℕ) = 1) by omega, false_and, ↓reduceIte]
    exact P_one_sq P hP k
  · have hpos : 0 < r := Nat.pos_of_ne_zero hr0
    rw [xi_pos hpos, MvPolynomial.X_pow_eq_monomial, hP.monomial_sq]
    simp only [hr0, false_and, ↓reduceIte]
    by_cases hr1 : r = 1
    · subst hr1; simp only [true_and]
      have h1 : (⟨1, hpos⟩ : ℕ+) = (1 : ℕ+) := rfl
      rw [h1]
      by_cases hkj : k = 2 ^ j
      · subst hkj; simp
      · simp only [hkj, ↓reduceIte]; rw [if_neg]; intro heq
        have := congrArg (fun f : ℕ+ →₀ ℕ => f 1) heq; simp at this; exact hkj this.symm
    · simp only [hr1, false_and, ↓reduceIte]; rw [if_neg]; intro heq
      have := congrArg (fun f : ℕ+ →₀ ℕ => f ⟨r, hpos⟩) heq
      have hne : (⟨r, hpos⟩ : ℕ+) ≠ (1 : ℕ+) := fun h => hr1 (congrArg PNat.val h)
      simp [Finsupp.single_apply, hne.symm] at this

private lemma P_milnorMonom_succ_sq
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (m : ℕ) (i r : Fin (m + 1) → ℕ) (k : ℕ) :
    P (milnorMonom (m + 1) i r) (sq k) =
      if r 0 = 0 then P (milnorMonom m (fun t => i t.succ) (fun t => r t.succ)) (sq k)
      else if r 0 = 1 ∧ 2 ^ (i 0) ≤ k then
        P (milnorMonom m (fun t => i t.succ) (fun t => r t.succ)) (sq (k - 2 ^ (i 0)))
      else 0 := by
  have hprod : milnorMonom (m + 1) i r =
      (xi (r 0)) ^ (2 ^ (i 0)) * milnorMonom m (fun t => i t.succ) (fun t => r t.succ) := by
    simp [milnorMonom, Fin.prod_univ_succ]
  rw [hprod, hP.sq_prod]
  by_cases hr0 : r 0 = 0
  · simp only [hr0, ↓reduceIte]
    rw [Finset.sum_eq_single 0]
    · simp [P_one_sq P hP]
    · intro a _ ha0; simp [P_one_sq P hP, ha0]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) hnot
  · by_cases hr1 : r 0 = 1
    · simp only [hr0, hr1, true_and, ↓reduceIte]
      by_cases hk : 2 ^ (i 0) ≤ k
      · simp only [hk, ↓reduceDIte, ↓reduceIte]
        rw [Finset.sum_eq_single (2 ^ (i 0))]
        · simp [P_xi_pow_two_sq P hP]
        · intro a _ hne; simp [P_xi_pow_two_sq P hP, hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun a ha => ?_
        have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hne : a ≠ 2 ^ (i 0) := by omega
        simp [P_xi_pow_two_sq P hP, hne]
    · simp only [hr0, hr1, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [P_xi_pow_two_sq P hP, hr0, hr1]

private lemma smul_cast_iterMonom_succ {X : Type} [TopologicalSpace X] (u : SingCohomology X 1)
    (m : ℕ) (f : Fin (m + 1) → ℕ) (k0 : ℕ) (hk0 : k0 = f 0)
    {d : ℕ} (h1 : (∑ t, f t) = d) (h2 : k0 + ∑ t : Fin m, f t.succ = d)
    {c1 c2 : ZMod 2} (hc : c1 = c2) :
    c1 • cohomologyCast h1 (iterMonom u (m + 1) f) =
    c2 • cohomologyCast h2 (crossProd k0 (∑ t : Fin m, f t.succ)
      (cupPowOdd u k0) (iterMonom u m (fun t => f t.succ))) := by
  subst hk0; subst hc
  simp only [iterMonom, cohomologyCast_trans']
  rfl

private lemma sq_iterMonom_succ_lhs
    (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    {X : Type} [TopologicalSpace X] (u : SingCohomology X 1)
    (m : ℕ)
    (ih : ∀ (i' : Fin m → ℕ) (k' : ℕ),
      S.sq k' (∑ t, 2 ^ (i' t)) (iterMonom u m (fun t => 2 ^ (i' t))) =
      ∑ r ∈ (milnorExpSet m i' k').attach,
        P (milnorMonom m i' r.1) (sq k') •
          cohomologyCast (milnorExpSet_sum_eq r.2) (iterMonom u m (fun t => 2 ^ (i' t + r.1 t))))
    (i : Fin (m + 1) → ℕ) (k : ℕ) :
    S.sq k (∑ t, 2 ^ (i t)) (iterMonom u (m + 1) (fun t => 2 ^ (i t))) =
      (∑ rt ∈ (milnorExpSet m (fun t => i t.succ) k).attach,
        P (milnorMonom m (fun t => i t.succ) rt.1) (sq k) •
          cohomologyCast (by have hrt := milnorExpSet_sum_eq rt.2; have hsum := Fin.sum_univ_succ (fun t : Fin (m + 1) => 2 ^ (i t)); omega)
            (crossProd (2 ^ (i 0)) (∑ t : Fin m, 2 ^ (i t.succ + rt.1 t))
              (cupPowOdd u (2 ^ (i 0))) (iterMonom u m (fun t => 2 ^ (i t.succ + rt.1 t))))) +
      (if hk : 2 ^ (i 0) ≤ k then
        ∑ rt ∈ (milnorExpSet m (fun t => i t.succ) (k - 2 ^ (i 0))).attach,
          P (milnorMonom m (fun t => i t.succ) rt.1) (sq (k - 2 ^ (i 0))) •
            cohomologyCast (by
                have hrt := milnorExpSet_sum_eq rt.2
                have hsum := Fin.sum_univ_succ (fun t : Fin (m + 1) => 2 ^ (i t))
                have : 2 ^ (i 0 + 1) = 2 * 2 ^ (i 0) := by rw [pow_succ, mul_comm]
                omega)
              (crossProd (2 ^ (i 0 + 1)) (∑ t : Fin m, 2 ^ (i t.succ + rt.1 t))
                (cupPowOdd u (2 ^ (i 0 + 1))) (iterMonom u m (fun t => 2 ^ (i t.succ + rt.1 t))))
      else 0) := by
  have hpos : 0 < 2 ^ (i 0) := Nat.two_pow_pos (i 0)
  have hsum_i : (∑ t : Fin (m + 1), 2 ^ (i t)) = 2 ^ (i 0) + ∑ t : Fin m, 2 ^ (i t.succ) :=
    Fin.sum_univ_succ _
  simp only [iterMonom]
  rw [sq_cohomologyCast]
  have hsqX := sq_crossProd S hS k (2 ^ (i 0)) (∑ t : Fin m, 2 ^ (i t.succ))
    (cupPowOdd u (2 ^ (i 0))) (iterMonom u m (fun t => 2 ^ (i t.succ)))
  change cohomologyCast (by omega : (2 ^ (i 0) + ∑ t : Fin m, 2 ^ (i t.succ)) + k = (∑ t, 2 ^ (i t)) + k)
    (S.sq k (2 ^ (i 0) + ∑ t : Fin m, 2 ^ (i t.succ))
      (crossProd (2 ^ (i 0)) (∑ t : Fin m, 2 ^ (i t.succ))
        (cupPowOdd u (2 ^ (i 0))) (iterMonom u m (fun t => 2 ^ (i t.succ))))) = _
  rw [hsqX, cohomologyCast_sum]
  let term : ℕ → SingCohomology (X × IterProd m X) ((∑ t, 2 ^ (i t)) + k) := fun a =>
    cohomologyCast (by omega : (2 ^ (i 0) + ∑ t : Fin m, 2 ^ (i t.succ)) + k = (∑ t, 2 ^ (i t)) + k)
      (if ha : a ≤ k then
        cohomologyCast (by omega)
          (crossProd (2 ^ (i 0) + a) ((∑ t : Fin m, 2 ^ (i t.succ)) + (k - a))
            (S.sq a (2 ^ (i 0)) (cupPowOdd u (2 ^ (i 0))))
            (S.sq (k - a) (∑ t : Fin m, 2 ^ (i t.succ)) (iterMonom u m (fun t => 2 ^ (i t.succ)))))
      else 0)
  change (∑ a ∈ Finset.range (k + 1), term a) = _
  have hzero : ∀ a ∈ Finset.range (k + 1), a ≠ 0 → a ≠ 2 ^ (i 0) → term a = 0 := by
    intro a ha ha0 ha1
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    simp only [term, hak, ↓reduceDIte]
    rw [sq_cupPowOdd_pow_two S hS u (i 0) a]
    simp only [ha0, ha1, ↓reduceDIte]
    change cohomologyCast _ (cohomologyCast _ (cupProduct _ _ (cohomologyMap _ _ 0) _)) = 0
    simp [cohomologyCast_zero]
  have h0term : term 0 =
      ∑ rt ∈ (milnorExpSet m (fun t => i t.succ) k).attach,
        P (milnorMonom m (fun t => i t.succ) rt.1) (sq k) •
          cohomologyCast (by have hrt := milnorExpSet_sum_eq rt.2; omega)
            (crossProd (2 ^ (i 0)) (∑ t : Fin m, 2 ^ (i t.succ + rt.1 t))
              (cupPowOdd u (2 ^ (i 0))) (iterMonom u m (fun t => 2 ^ (i t.succ + rt.1 t)))) := by
    simp only [term, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
    rw [sq_cupPowOdd_pow_two S hS u (i 0) 0, ih (fun t => i t.succ) k]
    simp only [↓reduceDIte, cohomologyCast_trans']
    change cohomologyCast _ (cupProduct _ _ _ (cohomologyMap _ _ (∑ rt ∈ _, _))) = _
    simp only [map_sum, cohomologyCast_sum]
    refine Finset.sum_congr rfl fun rt _ => ?_
    simp only [map_smul, cohomologyCast_smul]
    apply congrArg (HSMul.hSMul _)
    change cohomologyCast _ (crossProd _ _ (cohomologyCast _ _) (cohomologyCast _ _)) = _
    rw [crossProd_cast_left, crossProd_cast_right, cohomologyCast_trans', cohomologyCast_trans']
  by_cases hk : 2 ^ (i 0) ≤ k
  · simp only [hk, ↓reduceDIte]
    have h1term : term (2 ^ (i 0)) =
        ∑ rt ∈ (milnorExpSet m (fun t => i t.succ) (k - 2 ^ (i 0))).attach,
          P (milnorMonom m (fun t => i t.succ) rt.1) (sq (k - 2 ^ (i 0))) •
            cohomologyCast (by
                have hrt := milnorExpSet_sum_eq rt.2
                have hpow : 2 ^ (i 0 + 1) = 2 * 2 ^ (i 0) := by ring
                omega)
              (crossProd (2 ^ (i 0 + 1)) (∑ t : Fin m, 2 ^ (i t.succ + rt.1 t))
                (cupPowOdd u (2 ^ (i 0 + 1))) (iterMonom u m (fun t => 2 ^ (i t.succ + rt.1 t)))) := by
      simp only [term, hk, ↓reduceDIte]
      rw [sq_cupPowOdd_pow_two S hS u (i 0) (2 ^ (i 0)), ih (fun t => i t.succ) (k - 2 ^ (i 0))]
      simp only [show ¬ (2 ^ (i 0) = 0) by omega, ↓reduceDIte, cohomologyCast_trans']
      change cohomologyCast _ (cupProduct _ _ _ (cohomologyMap _ _ (∑ rt ∈ _, _))) = _
      simp only [map_sum, cohomologyCast_sum]
      refine Finset.sum_congr rfl fun rt _ => ?_
      simp only [map_smul, cohomologyCast_smul]
      apply congrArg (HSMul.hSMul _)
      change cohomologyCast _ (crossProd _ _ (cohomologyCast _ _) (cohomologyCast _ _)) = _
      rw [crossProd_cast_left, crossProd_cast_right, cohomologyCast_trans', cohomologyCast_trans']
    have hsub : ∑ a ∈ ({0, 2 ^ (i 0)} : Finset ℕ), term a = ∑ a ∈ Finset.range (k + 1), term a :=
      Finset.sum_subset (by
        intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> exact Finset.mem_range.mpr (by omega))
        (by
          intro a ha hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact hzero a ha hnot.1 hnot.2)
    rw [← hsub, Finset.sum_pair (by omega : (0 : ℕ) ≠ 2 ^ (i 0)), h0term, h1term]
  · simp only [hk, ↓reduceDIte, add_zero]
    have hsingle : ∑ a ∈ Finset.range (k + 1), term a = term 0 :=
      Finset.sum_eq_single 0
        (by
          intro a ha ha0
          have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          exact hzero a ha ha0 (by omega))
        (by intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) hnot)
    rw [hsingle, h0term]

private lemma sq_iterMonom_succ_rhs_zero
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    {X : Type} [TopologicalSpace X] (u : SingCohomology X 1)
    (m : ℕ) (i : Fin (m + 1) → ℕ) (k : ℕ) :
    (∑ r ∈ (milnorExpSet (m + 1) i k).attach.filter (fun r => r.1 0 = 0),
      P (milnorMonom (m + 1) i r.1) (sq k) •
        cohomologyCast (milnorExpSet_sum_eq r.2) (iterMonom u (m + 1) (fun t => 2 ^ (i t + r.1 t)))) =
      (∑ rt ∈ (milnorExpSet m (fun t => i t.succ) k).attach,
        P (milnorMonom m (fun t => i t.succ) rt.1) (sq k) •
          cohomologyCast (by have hrt := milnorExpSet_sum_eq rt.2; have hsum := Fin.sum_univ_succ (fun t : Fin (m + 1) => 2 ^ (i t)); omega)
            (crossProd (2 ^ (i 0)) (∑ t : Fin m, 2 ^ (i t.succ + rt.1 t))
              (cupPowOdd u (2 ^ (i 0))) (iterMonom u m (fun t => 2 ^ (i t.succ + rt.1 t))))) := by
  refine Finset.sum_bij (fun r _ => ⟨fun t => r.1 t.succ, by
      rw [mem_milnorExpSet]; have hr := mem_milnorExpSet.mp r.2
      rw [Fin.sum_univ_succ] at hr; simp_all⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_attach _ _
  · intro r1 hr1 r2 hr2 hEq
    have h10 : r1.1 0 = 0 := (Finset.mem_filter.mp hr1).2
    have h20 : r2.1 0 = 0 := (Finset.mem_filter.mp hr2).2
    apply Subtype.ext; ext t; refine Fin.cases ?_ ?_ t
    · exact h10.trans h20.symm
    · intro j; exact congrFun (congrArg Subtype.val hEq) j
  · intro rt _
    let r : Fin (m + 1) → ℕ := Fin.cons 0 rt.1
    have hr : r ∈ milnorExpSet (m + 1) i k := by
      rw [mem_milnorExpSet, Fin.sum_univ_succ]
      simpa [r] using mem_milnorExpSet.mp rt.2
    refine ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, ?_⟩
    apply Subtype.ext; ext j; simp [r]
  · intro r hr
    have hr0 : r.1 0 = 0 := (Finset.mem_filter.mp hr).2
    have hPval : P (milnorMonom (m + 1) i r.1) (sq k) =
        P (milnorMonom m (fun t => i t.succ) (fun t => r.1 t.succ)) (sq k) := by
      rw [P_milnorMonom_succ_sq P hP m i r.1 k, if_pos hr0]
    exact smul_cast_iterMonom_succ u m (fun t => 2 ^ (i t + r.1 t)) (2 ^ (i 0))
      (by dsimp; rw [hr0]; rfl) _ _ hPval

private lemma sq_iterMonom_succ_rhs_pos_filter
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    {X : Type} [TopologicalSpace X] (u : SingCohomology X 1)
    (m : ℕ) (i : Fin (m + 1) → ℕ) (k : ℕ) :
    (∑ r ∈ ((milnorExpSet (m + 1) i k).attach.filter (fun r => ¬ r.1 0 = 0)).filter (fun r => r.1 0 = 1),
      P (milnorMonom (m + 1) i r.1) (sq k) •
        cohomologyCast (milnorExpSet_sum_eq r.2) (iterMonom u (m + 1) (fun t => 2 ^ (i t + r.1 t)))) =
    (∑ r ∈ (milnorExpSet (m + 1) i k).attach.filter (fun r => ¬ r.1 0 = 0),
      P (milnorMonom (m + 1) i r.1) (sq k) •
        cohomologyCast (milnorExpSet_sum_eq r.2) (iterMonom u (m + 1) (fun t => 2 ^ (i t + r.1 t)))) := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot => ?_
  have hr0 : ¬ r.1 0 = 0 := (Finset.mem_filter.mp hr).2
  have hr1 : ¬ r.1 0 = 1 := fun h => hnot (Finset.mem_filter.mpr ⟨hr, h⟩)
  have hPval : P (milnorMonom (m + 1) i r.1) (sq k) = 0 := by
    rw [P_milnorMonom_succ_sq P hP m i r.1 k, if_neg hr0, if_neg (fun h => hr1 h.1)]
  rw [hPval, zero_smul]

private lemma sq_iterMonom_succ_rhs_pos_le
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    {X : Type} [TopologicalSpace X] (u : SingCohomology X 1)
    (m : ℕ) (i : Fin (m + 1) → ℕ) (k : ℕ) (hk : 2 ^ (i 0) ≤ k) :
    (∑ r ∈ (milnorExpSet (m + 1) i k).attach.filter (fun r => ¬ r.1 0 = 0),
      P (milnorMonom (m + 1) i r.1) (sq k) •
        cohomologyCast (milnorExpSet_sum_eq r.2) (iterMonom u (m + 1) (fun t => 2 ^ (i t + r.1 t)))) =
      ∑ rt ∈ (milnorExpSet m (fun t => i t.succ) (k - 2 ^ (i 0))).attach,
        P (milnorMonom m (fun t => i t.succ) rt.1) (sq (k - 2 ^ (i 0))) •
          cohomologyCast (by
              have hrt := milnorExpSet_sum_eq rt.2
              have hsum := Fin.sum_univ_succ (fun t : Fin (m + 1) => 2 ^ (i t))
              have : 2 ^ (i 0 + 1) = 2 * 2 ^ (i 0) := by rw [pow_succ, mul_comm]
              omega)
            (crossProd (2 ^ (i 0 + 1)) (∑ t : Fin m, 2 ^ (i t.succ + rt.1 t))
              (cupPowOdd u (2 ^ (i 0 + 1))) (iterMonom u m (fun t => 2 ^ (i t.succ + rt.1 t)))) := by
  rw [← sq_iterMonom_succ_rhs_pos_filter P hP u m i k]
  refine Finset.sum_bij (fun r hr => ⟨fun t => r.1 t.succ, by
      rw [mem_milnorExpSet]
      have h1 : r.1 0 = 1 := (Finset.mem_filter.mp hr).2
      have hr' := mem_milnorExpSet.mp r.2
      rw [Fin.sum_univ_succ, h1] at hr'
      simp only [pow_one, Nat.add_sub_cancel, mul_one] at hr'
      omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_attach _ _
  · intro r1 hr1 r2 hr2 hEq
    have h10 : r1.1 0 = 1 := (Finset.mem_filter.mp hr1).2
    have h20 : r2.1 0 = 1 := (Finset.mem_filter.mp hr2).2
    apply Subtype.ext; ext t; refine Fin.cases ?_ ?_ t
    · exact h10.trans h20.symm
    · intro j; exact congrFun (congrArg Subtype.val hEq) j
  · intro rt _
    let r : Fin (m + 1) → ℕ := Fin.cons 1 rt.1
    have hr : r ∈ milnorExpSet (m + 1) i k := by
      rw [mem_milnorExpSet, Fin.sum_univ_succ]
      have hrt := mem_milnorExpSet.mp rt.2
      simp only [r, Fin.cons_zero, Fin.cons_succ, pow_one, Nat.add_sub_cancel, mul_one]
      omega
    refine ⟨⟨r, hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, by simp [r]⟩, rfl⟩, ?_⟩
    apply Subtype.ext; ext j; simp [r]
  · intro r hr
    have hr1 : r.1 0 = 1 := (Finset.mem_filter.mp hr).2
    have hr0 : ¬ r.1 0 = 0 := by omega
    have hPval : P (milnorMonom (m + 1) i r.1) (sq k) =
        P (milnorMonom m (fun t => i t.succ) (fun t => r.1 t.succ)) (sq (k - 2 ^ (i 0))) := by
      rw [P_milnorMonom_succ_sq P hP m i r.1 k, if_neg hr0, if_pos ⟨hr1, hk⟩]
    have hrt_eq : 2 ^ (i 0 + 1) + ∑ t : Fin m, 2 ^ (i t.succ + r.1 t.succ) =
        (∑ t : Fin (m + 1), 2 ^ (i t)) + k := by
      have h1 := milnorExpSet_sum_eq r.2
      rw [Fin.sum_univ_succ, hr1] at h1
      exact h1
    exact smul_cast_iterMonom_succ u m (fun t => 2 ^ (i t + r.1 t)) (2 ^ (i 0 + 1))
      (by dsimp; rw [hr1]) (milnorExpSet_sum_eq r.2) hrt_eq hPval

private lemma sq_iterMonom_succ_rhs_pos
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    {X : Type} [TopologicalSpace X] (u : SingCohomology X 1)
    (m : ℕ) (i : Fin (m + 1) → ℕ) (k : ℕ) :
    (∑ r ∈ (milnorExpSet (m + 1) i k).attach.filter (fun r => ¬ r.1 0 = 0),
      P (milnorMonom (m + 1) i r.1) (sq k) •
        cohomologyCast (milnorExpSet_sum_eq r.2) (iterMonom u (m + 1) (fun t => 2 ^ (i t + r.1 t)))) =
      (if hk : 2 ^ (i 0) ≤ k then
        ∑ rt ∈ (milnorExpSet m (fun t => i t.succ) (k - 2 ^ (i 0))).attach,
          P (milnorMonom m (fun t => i t.succ) rt.1) (sq (k - 2 ^ (i 0))) •
            cohomologyCast (by
                have hrt := milnorExpSet_sum_eq rt.2
                have hsum := Fin.sum_univ_succ (fun t : Fin (m + 1) => 2 ^ (i t))
                have : 2 ^ (i 0 + 1) = 2 * 2 ^ (i 0) := by rw [pow_succ, mul_comm]
                omega)
              (crossProd (2 ^ (i 0 + 1)) (∑ t : Fin m, 2 ^ (i t.succ + rt.1 t))
                (cupPowOdd u (2 ^ (i 0 + 1))) (iterMonom u m (fun t => 2 ^ (i t.succ + rt.1 t))))
      else 0) := by
  by_cases hk : 2 ^ (i 0) ≤ k
  · simp only [hk, ↓reduceDIte]
    exact sq_iterMonom_succ_rhs_pos_le P hP u m i k hk
  · simp only [hk, ↓reduceDIte]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr0 : ¬ r.1 0 = 0 := (Finset.mem_filter.mp hr).2
    have hPval : P (milnorMonom (m + 1) i r.1) (sq k) = 0 := by
      rw [P_milnorMonom_succ_sq P hP m i r.1 k, if_neg hr0, if_neg (fun h => hk h.2)]
    rw [hPval, zero_smul]

private lemma sq_iterMonom_succ_rhs
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    {X : Type} [TopologicalSpace X] (u : SingCohomology X 1)
    (m : ℕ) (i : Fin (m + 1) → ℕ) (k : ℕ) :
    (∑ r ∈ (milnorExpSet (m + 1) i k).attach,
      P (milnorMonom (m + 1) i r.1) (sq k) •
        cohomologyCast (milnorExpSet_sum_eq r.2) (iterMonom u (m + 1) (fun t => 2 ^ (i t + r.1 t)))) =
      (∑ rt ∈ (milnorExpSet m (fun t => i t.succ) k).attach,
        P (milnorMonom m (fun t => i t.succ) rt.1) (sq k) •
          cohomologyCast (by have hrt := milnorExpSet_sum_eq rt.2; have hsum := Fin.sum_univ_succ (fun t : Fin (m + 1) => 2 ^ (i t)); omega)
            (crossProd (2 ^ (i 0)) (∑ t : Fin m, 2 ^ (i t.succ + rt.1 t))
              (cupPowOdd u (2 ^ (i 0))) (iterMonom u m (fun t => 2 ^ (i t.succ + rt.1 t))))) +
      (if hk : 2 ^ (i 0) ≤ k then
        ∑ rt ∈ (milnorExpSet m (fun t => i t.succ) (k - 2 ^ (i 0))).attach,
          P (milnorMonom m (fun t => i t.succ) rt.1) (sq (k - 2 ^ (i 0))) •
            cohomologyCast (by
                have hrt := milnorExpSet_sum_eq rt.2
                have hsum := Fin.sum_univ_succ (fun t : Fin (m + 1) => 2 ^ (i t))
                have : 2 ^ (i 0 + 1) = 2 * 2 ^ (i 0) := by rw [pow_succ, mul_comm]
                omega)
              (crossProd (2 ^ (i 0 + 1)) (∑ t : Fin m, 2 ^ (i t.succ + rt.1 t))
                (cupPowOdd u (2 ^ (i 0 + 1))) (iterMonom u m (fun t => 2 ^ (i t.succ + rt.1 t))))
      else 0) := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := (milnorExpSet (m + 1) i k).attach)
    (p := fun r => r.1 0 = 0),
    sq_iterMonom_succ_rhs_zero P hP u m i k,
    sq_iterMonom_succ_rhs_pos P hP u m i k]

/-- Action of a single `Sq^k` on `iterMonom u m (fun t => 2 ^ (i t))`. -/
theorem sq_iterMonom_pow_two
    (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    {X : Type} [TopologicalSpace X] (u : SingCohomology X 1) :
    ∀ (m : ℕ) (i : Fin m → ℕ) (k : ℕ),
      S.sq k (∑ t, 2 ^ (i t)) (iterMonom u m (fun t => 2 ^ (i t))) =
      ∑ r ∈ (milnorExpSet m i k).attach,
        P (milnorMonom m i r.1) (sq k) •
          cohomologyCast (milnorExpSet_sum_eq r.2) (iterMonom u m (fun t => 2 ^ (i t + r.1 t))) := by
  intro m
  induction m with
  | zero =>
    intro i k
    change S.sq k 0 (cohomologyOne PUnit) = _
    by_cases hk0 : k = 0
    · subst hk0; rw [hS.sq_zero]
      have hmem : (Fin.elim0 : Fin 0 → ℕ) ∈ milnorExpSet 0 i 0 := by simp [mem_milnorExpSet]
      rw [Finset.sum_eq_single (⟨Fin.elim0, hmem⟩ : { r // r ∈ milnorExpSet 0 i 0 })]
      · have h1 : milnorMonom 0 i Fin.elim0 = 1 := by simp [milnorMonom]
        rw [h1, P_one_sq P hP 0]; simp [iterMonom, cohomologyCast]; rfl
      · intro r _ hne; exact absurd (Subtype.ext (Subsingleton.elim r.1 Fin.elim0)) hne
      · intro hnot; exact absurd (Finset.mem_attach _ ⟨Fin.elim0, hmem⟩) hnot
    · rw [hS.sq_instability k (cohomologyOne PUnit) (Nat.pos_of_ne_zero hk0)]
      symm; apply Finset.sum_eq_zero; intro r _
      have := mem_milnorExpSet.mp r.2; simp at this; exact absurd this.symm hk0
  | succ m ih =>
    intro i k
    exact (sq_iterMonom_succ_lhs S hS P u m ih i k).trans
      (sq_iterMonom_succ_rhs P hP u m i k).symm

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.MilnorSq
