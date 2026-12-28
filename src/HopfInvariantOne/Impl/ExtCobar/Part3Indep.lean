import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.TripleIndex
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Graded Linear Independence Transfer for Surviving Triple Products (`M2E4`)

Proves that `tripleClass : TripleIdx → H^3(A)` is linearly independent over `ℤ₂`
given:
1. Every `tripleClass t` is nonzero;
2. Distinct triples of equal weight `2^i + 2^j + 2^k` have distinct classes;
3. At most two admissible triples share any weight.

## Proof Outline
We define the internal-degree projection `milnorComp d : MilnorDual →ₗ[ZMod 2] MilnorDual`
by filtering monomials of weighted degree `monDeg e = ∑ i, e i * (2^i - 1) = d`.
Because `milnorComul` preserves internal degree, `milnorComp` restricts to `milnorAugIdeal`
and extends to `projTerm s d : CobarTerm s →ₗ[ZMod 2] CobarTerm s` commuting with
`cobarDiff s`. Quotienting yields `projCohom3 d : CobarCohomology 3 →ₗ[ZMod 2] CobarCohomology 3`
with `projCohom3 d (tripleClass t) = if tripleWeight t = d then tripleClass t else 0`.
Applying `projCohom3 (tripleWeight t₀)` to any finite `ℤ₂`-linear relation isolates a
weight fiber of size at most `2`, which is immediately ruled out by (1) and (2).
-/

namespace HopfInvariantOne.Impl.ExtCobar.Part3Indep

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.TripleIndex

/-! ### Internal-degree projections on `MilnorDual` and `milnorAugIdeal` -/

private def monDeg (e : ℕ+ →₀ ℕ) : ℕ :=
  e.sum (fun i k => k * milnorVarDeg i)

private lemma monDeg_zero : monDeg 0 = 0 := by
  simp [monDeg]

private lemma monDeg_single (i : ℕ+) (k : ℕ) : monDeg (Finsupp.single i k) = k * milnorVarDeg i := by
  simp [monDeg]

private lemma monDeg_add (e₁ e₂ : ℕ+ →₀ ℕ) : monDeg (e₁ + e₂) = monDeg e₁ + monDeg e₂ := by
  unfold monDeg
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; ring

private noncomputable def milnorComp (d : ℕ) : MilnorDual →ₗ[ZMod 2] MilnorDual where
  toFun p := Finsupp.filter (fun e => monDeg e = d) p
  map_add' p q := by
    ext e
    change (Finsupp.filter (fun e => monDeg e = d) (p + q)) e =
      (Finsupp.filter (fun e => monDeg e = d) p) e + (Finsupp.filter (fun e => monDeg e = d) q) e
    simp only [Finsupp.filter_apply, Finsupp.add_apply]
    split_ifs
    · rfl
    · simp
  map_smul' r p := by
    ext e
    change (Finsupp.filter (fun e => monDeg e = d) (r • p)) e =
      r * (Finsupp.filter (fun e => monDeg e = d) p) e
    simp only [Finsupp.filter_apply, Finsupp.smul_apply, smul_eq_mul]
    split_ifs
    · rfl
    · simp

private lemma coeff_milnorComp (d : ℕ) (p : MilnorDual) (e : ℕ+ →₀ ℕ) :
    MvPolynomial.coeff e (milnorComp d p) = if monDeg e = d then MvPolynomial.coeff e p else 0 := by
  change (Finsupp.filter (fun e => monDeg e = d) p) e = _
  rw [Finsupp.filter_apply]
  rfl

private def IsHomog (d : ℕ) (p : MilnorDual) : Prop :=
  ∀ e : ℕ+ →₀ ℕ, MvPolynomial.coeff e p ≠ 0 → monDeg e = d

private lemma milnorComp_of_isHomog {dp : ℕ} {p : MilnorDual} (hp : IsHomog dp p) (d : ℕ) :
    milnorComp d p = if d = dp then p else 0 := by
  ext e
  rw [coeff_milnorComp]
  by_cases h : d = dp
  · subst h
    rw [if_pos rfl]
    by_cases he : monDeg e = d
    · rw [if_pos he]
    · rw [if_neg he]
      by_contra hne
      exact he (hp e (Ne.symm hne))
  · rw [if_neg h, MvPolynomial.coeff_zero]
    by_cases he : monDeg e = d
    · rw [if_pos he]
      by_contra hne
      exact h (he.symm.trans (hp e hne))
    · rw [if_neg he]

private lemma isHomog_C (c : ZMod 2) : IsHomog 0 (MvPolynomial.C c) := by
  intro e he
  rw [MvPolynomial.coeff_C] at he
  split_ifs at he with h
  · subst h; exact monDeg_zero
  · exact absurd rfl he

private lemma isHomog_one : IsHomog 0 (1 : MilnorDual) := by
  simpa using isHomog_C 1

private lemma isHomog_X (k : ℕ+) : IsHomog (milnorVarDeg k) (MvPolynomial.X k) := by
  intro e he
  rw [MvPolynomial.coeff_X'] at he
  split_ifs at he with h
  · subst h; simpa using monDeg_single k 1
  · exact absurd rfl he

private lemma isHomog_mul {dp dq : ℕ} {p q : MilnorDual}
    (hp : IsHomog dp p) (hq : IsHomog dq q) : IsHomog (dp + dq) (p * q) := by
  intro e he
  rw [MvPolynomial.coeff_mul] at he
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [Finset.mem_antidiagonal] at hab
  have ha : MvPolynomial.coeff a p ≠ 0 := left_ne_zero_of_mul hne
  have hb : MvPolynomial.coeff b q ≠ 0 := right_ne_zero_of_mul hne
  rw [← hab, monDeg_add, hp a ha, hq b hb]

private lemma isHomog_pow {dp : ℕ} {p : MilnorDual} (hp : IsHomog dp p) (n : ℕ) :
    IsHomog (n * dp) (p ^ n) := by
  induction n with
  | zero => simpa using isHomog_one
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact isHomog_mul ih hp

private lemma isHomog_xi (r : ℕ) : IsHomog (2 ^ r - 1) (xi r) := by
  by_cases hr : r = 0
  · subst hr; simpa [xi_zero] using isHomog_one
  · rw [xi_pos (Nat.pos_of_ne_zero hr)]
    exact isHomog_X ⟨r, Nat.pos_of_ne_zero hr⟩

private lemma milnorComp_mul_of_isHomog {dq : ℕ} {q : MilnorDual} (hq : IsHomog dq q)
    (p : MilnorDual) (d : ℕ) :
    milnorComp d (p * q) = if dq ≤ d then milnorComp (d - dq) p * q else 0 := by
  ext e
  rw [coeff_milnorComp]
  split_ifs with h1 h2
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    by_cases hqx : MvPolynomial.coeff x.2 q = 0
    · simp [hqx]
    · have hdx2 : monDeg x.2 = dq := hq x.2 hqx
      have hdx1 : monDeg x.1 = d - dq := by
        have := monDeg_add x.1 x.2
        rw [hx, h1, hdx2] at this
        omega
      rw [coeff_milnorComp, if_pos hdx1]
  · simp only [MvPolynomial.coeff_zero]
    rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    by_cases hqx : MvPolynomial.coeff x.2 q = 0
    · simp [hqx]
    · have hdx2 : monDeg x.2 = dq := hq x.2 hqx
      have := monDeg_add x.1 x.2
      rw [hx, h1, hdx2] at this
      omega
  · rw [MvPolynomial.coeff_mul]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    by_cases hqx : MvPolynomial.coeff x.2 q = 0
    · simp [hqx]
    · have hdx2 : monDeg x.2 = dq := hq x.2 hqx
      rw [coeff_milnorComp]
      split_ifs with hdx1
      · exfalso
        have := monDeg_add x.1 x.2
        rw [hx, hdx1, hdx2] at this
        omega
      · simp
  · simp

private lemma milnorCounit_eq_coeff_zero (p : MilnorDual) :
    milnorCounit p = MvPolynomial.coeff 0 p := by
  induction p using MvPolynomial.induction_on' with
  | h1 e c =>
    change MvPolynomial.aeval (fun _ : ℕ+ => (0 : ZMod 2)) (MvPolynomial.monomial e c) =
      MvPolynomial.coeff 0 (MvPolynomial.monomial e c)
    rw [MvPolynomial.aeval_monomial, MvPolynomial.coeff_monomial]
    by_cases he : e = 0
    · subst he; simp
    · rw [if_neg he]
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr he
      have hne : e i ≠ 0 := Finsupp.mem_support_iff.mp hi
      have hprod : e.prod (fun (_ : ℕ+) k => (0 : ZMod 2) ^ k) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero hi (zero_pow hne)
      rw [hprod, mul_zero]
  | h2 p q ihp ihq =>
    rw [map_add, MvPolynomial.coeff_add, ihp, ihq]

private lemma milnorCounit_milnorComp (d : ℕ) (p : MilnorDual) :
    milnorCounit (milnorComp d p) = if d = 0 then milnorCounit p else 0 := by
  rw [milnorCounit_eq_coeff_zero, coeff_milnorComp, monDeg_zero, milnorCounit_eq_coeff_zero]
  by_cases hd : d = 0
  · subst hd; simp
  · rw [if_neg (Ne.symm hd), if_neg hd]

private lemma milnorComp_mem_augIdeal (d : ℕ) (x : milnorAugIdeal) :
    milnorComp d x.1 ∈ milnorAugIdeal := by
  change milnorCounit (milnorComp d x.1) = 0
  rw [milnorCounit_milnorComp]
  have hx : milnorCounit x.1 = 0 := x.2
  simp [hx]

private noncomputable def projAug (d : ℕ) : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal where
  toFun x := ⟨milnorComp d x.1, milnorComp_mem_augIdeal d x⟩
  map_add' x y := Subtype.ext (LinearMap.map_add (milnorComp d) x.1 y.1)
  map_smul' r x := Subtype.ext (LinearMap.map_smul (milnorComp d) r x.1)

private lemma projAug_comp_augProj (d : ℕ) (p : MilnorDual) :
    projAug d (augProj p) = augProj (milnorComp d p) := by
  apply Subtype.ext
  change milnorComp d (p - algebraMap (ZMod 2) MilnorDual (milnorCounit p)) =
    milnorComp d p - algebraMap (ZMod 2) MilnorDual (milnorCounit (milnorComp d p))
  rw [LinearMap.map_sub, milnorCounit_milnorComp]
  have hC : milnorComp d (algebraMap (ZMod 2) MilnorDual (milnorCounit p)) =
      if d = 0 then algebraMap (ZMod 2) MilnorDual (milnorCounit p) else 0 := by
    simpa [MvPolynomial.algebraMap_eq] using milnorComp_of_isHomog (isHomog_C (milnorCounit p)) d
  rw [hC]
  split_ifs <;> simp

/-! ### Compatibility of `milnorComul` and `milnorBarComul` with internal degree -/

private noncomputable def projTensorMilnor (d : ℕ) :
    TensorProduct (ZMod 2) MilnorDual MilnorDual →ₗ[ZMod 2]
      TensorProduct (ZMod 2) MilnorDual MilnorDual :=
  ∑ a ∈ Finset.range (d + 1), TensorProduct.map (milnorComp a) (milnorComp (d - a))

private lemma projTensorMilnor_mul_homog {du dv : ℕ} {u v : MilnorDual}
    (hu : IsHomog du u) (hv : IsHomog dv v)
    (t : TensorProduct (ZMod 2) MilnorDual MilnorDual) (d : ℕ) :
    projTensorMilnor d (t * (u ⊗ₜ[ZMod 2] v)) =
      if du + dv ≤ d then
        projTensorMilnor (d - (du + dv)) t * (u ⊗ₜ[ZMod 2] v)
      else 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t₁ t₂ ih₁ ih₂ =>
    rw [add_mul, map_add, ih₁, ih₂]
    split_ifs <;> simp [add_mul]
  | tmul x y =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, projTensorMilnor, LinearMap.sum_apply,
      TensorProduct.map_tmul]
    by_cases hle : du + dv ≤ d
    · rw [if_pos hle, Finset.sum_mul]
      have hL :
          (∑ a ∈ Finset.range (d + 1),
            milnorComp a (x * u) ⊗ₜ[ZMod 2] milnorComp (d - a) (y * v)) =
          ∑ a ∈ (Finset.range (d + 1)).filter (fun a => du ≤ a ∧ a ≤ d - dv),
            (milnorComp (a - du) x * u) ⊗ₜ[ZMod 2] (milnorComp (d - a - dv) y * v) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mem_range] at ha
        rw [milnorComp_mul_of_isHomog hu, milnorComp_mul_of_isHomog hv]
        by_cases h1 : du ≤ a
        · by_cases h2 : dv ≤ d - a
          · have hcond : du ≤ a ∧ a ≤ d - dv := ⟨h1, by omega⟩
            rw [if_pos h1, if_pos h2, if_pos hcond]
          · have hcond : ¬ (du ≤ a ∧ a ≤ d - dv) := by omega
            rw [if_pos h1, if_neg h2, if_neg hcond, TensorProduct.tmul_zero]
        · have hcond : ¬ (du ≤ a ∧ a ≤ d - dv) := by omega
          rw [if_neg h1, if_neg hcond, TensorProduct.zero_tmul]
      rw [hL]
      symm
      refine Finset.sum_bij (fun a' _ => a' + du) ?_ ?_ ?_ ?_
      · intro a' ha'
        rw [Finset.mem_range] at ha'
        rw [Finset.mem_filter, Finset.mem_range]
        dsimp only
        omega
      · intro a₁ _ a₂ _ h
        dsimp only at h
        omega
      · intro a ha
        rw [Finset.mem_filter, Finset.mem_range] at ha
        refine ⟨a - du, Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only; omega
      · intro a' ha'
        rw [Finset.mem_range] at ha'
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        dsimp only
        have h1 : a' + du - du = a' := by omega
        have h2 : d - (a' + du) - dv = d - (du + dv) - a' := by omega
        rw [h1, h2]
    · rw [if_neg hle]
      apply Finset.sum_eq_zero
      intro a ha
      rw [Finset.mem_range] at ha
      rw [milnorComp_mul_of_isHomog hu, milnorComp_mul_of_isHomog hv]
      by_cases h1 : du ≤ a
      · have h2 : ¬ dv ≤ d - a := by omega
        rw [if_neg h2, TensorProduct.tmul_zero]
      · rw [if_neg h1, TensorProduct.zero_tmul]

private lemma milnorComul_term_deg {k : ℕ+} {i : ℕ} (hi : i < (k : ℕ) + 1) :
    2 ^ i * (2 ^ ((k : ℕ) - i) - 1) + (2 ^ i - 1) = milnorVarDeg k := by
  have hik : i ≤ (k : ℕ) := by omega
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have h2 : 2 ^ i ≤ 2 ^ (k : ℕ) := Nat.pow_le_pow_right (by decide) hik
  have hsum : i + ((k : ℕ) - i) = (k : ℕ) := by omega
  have h3 : 2 ^ i * (2 ^ ((k : ℕ) - i) - 1) = 2 ^ (k : ℕ) - 2 ^ i := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, hsum]
  rw [h3]
  unfold milnorVarDeg
  omega

private lemma projTensorMilnor_milnorComul (p : MilnorDual) :
    ∀ d : ℕ, projTensorMilnor d (milnorComul p) = milnorComul (milnorComp d p) := by
  induction p using MvPolynomial.induction_on with
  | h_C c =>
    intro d
    have hcomp : milnorComp d (MvPolynomial.C c) = if d = 0 then MvPolynomial.C c else 0 :=
      milnorComp_of_isHomog (isHomog_C c) d
    rw [hcomp]
    have hcomulC : milnorComul (MvPolynomial.C c) = MvPolynomial.C c ⊗ₜ[ZMod 2] (1 : MilnorDual) := by
      simp [milnorComul, Algebra.TensorProduct.algebraMap_apply, MvPolynomial.algebraMap_eq]
    rw [hcomulC]
    by_cases hd : d = 0
    · subst hd
      simp only [projTensorMilnor, LinearMap.sum_apply, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add, TensorProduct.map_tmul,
        Nat.sub_zero, ↓reduceIte]
      rw [milnorComp_of_isHomog (isHomog_C c) 0, milnorComp_of_isHomog isHomog_one 0]
      simp [hcomulC]
    · rw [if_neg hd, map_zero]
      simp only [projTensorMilnor, LinearMap.sum_apply, TensorProduct.map_tmul]
      apply Finset.sum_eq_zero
      intro a ha
      rw [Finset.mem_range] at ha
      rw [milnorComp_of_isHomog (isHomog_C c) a, milnorComp_of_isHomog isHomog_one (d - a)]
      by_cases ha0 : a = 0
      · subst ha0
        have hda : d - 0 ≠ 0 := by omega
        rw [if_pos rfl, if_neg hda, TensorProduct.tmul_zero]
      · rw [if_neg ha0, TensorProduct.zero_tmul]
  | h_add p q ihp ihq =>
    intro d
    rw [map_add, LinearMap.map_add, ihp d, ihq d, LinearMap.map_add, map_add]
  | h_X p k ih =>
    intro d
    rw [map_mul, milnorComp_mul_of_isHomog (isHomog_X k)]
    have hxk : milnorComul (MvPolynomial.X k) =
        ∑ i ∈ Finset.range ((k : ℕ) + 1),
          ((xi ((k : ℕ) - i)) ^ (2 ^ i)) ⊗ₜ[ZMod 2] (xi i) := by
      simp [milnorComul]
    rw [hxk, Finset.mul_sum, map_sum]
    by_cases hle : milnorVarDeg k ≤ d
    · rw [if_pos hle, map_mul, hxk, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hu : IsHomog (2 ^ i * (2 ^ ((k : ℕ) - i) - 1)) ((xi ((k : ℕ) - i)) ^ (2 ^ i)) :=
        isHomog_pow (isHomog_xi ((k : ℕ) - i)) (2 ^ i)
      have hv : IsHomog (2 ^ i - 1) (xi i) := isHomog_xi i
      rw [projTensorMilnor_mul_homog hu hv, milnorComul_term_deg hi, if_pos hle, ih]
    · rw [if_neg hle, map_zero]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      have hu : IsHomog (2 ^ i * (2 ^ ((k : ℕ) - i) - 1)) ((xi ((k : ℕ) - i)) ^ (2 ^ i)) :=
        isHomog_pow (isHomog_xi ((k : ℕ) - i)) (2 ^ i)
      have hv : IsHomog (2 ^ i - 1) (xi i) := isHomog_xi i
      rw [projTensorMilnor_mul_homog hu hv, milnorComul_term_deg hi, if_neg hle]

private lemma projAug_milnorBarComul (d : ℕ) (x : milnorAugIdeal) :
    (∑ a ∈ Finset.range (d + 1),
      TensorProduct.map (projAug a) (projAug (d - a)) (milnorBarComul x)) =
      milnorBarComul (projAug d x) := by
  have h1 := congrArg (TensorProduct.map augProj augProj) (projTensorMilnor_milnorComul x.1 d)
  change (∑ a ∈ Finset.range (d + 1),
      TensorProduct.map (projAug a) (projAug (d - a))
        ((TensorProduct.map augProj augProj) (milnorComul x.1))) =
    (TensorProduct.map augProj augProj) (milnorComul (milnorComp d x.1))
  rw [← h1]
  simp only [projTensorMilnor, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  generalize milnorComul x.1 = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | tmul u v =>
    simp only [TensorProduct.map_tmul, projAug_comp_augProj]

/-! ### Degree projections on `CobarTerm s` and `CobarCohomology 3` -/

private noncomputable def projTerm : ∀ (s d : ℕ), CobarTerm s →ₗ[ZMod 2] CobarTerm s
  | 0, d => if d = 0 then LinearMap.id else 0
  | s + 1, d =>
      ∑ a ∈ Finset.range (d + 1),
        TensorProduct.map (projTerm s a) (projAug (d - a))

private lemma projTerm_zero_apply (d : ℕ) (c : ZMod 2) :
    projTerm 0 d c = if d = 0 then c else 0 := by
  unfold projTerm
  split_ifs <;> rfl

private lemma projTerm_succ_tmul (s d : ℕ) (x : CobarTerm s) (a : milnorAugIdeal) :
    projTerm (s + 1) d (x ⊗ₜ[ZMod 2] a) =
      ∑ p ∈ Finset.range (d + 1), projTerm s p x ⊗ₜ[ZMod 2] projAug (d - p) a := by
  change (∑ p ∈ Finset.range (d + 1), TensorProduct.map (projTerm s p) (projAug (d - p)))
      (x ⊗ₜ[ZMod 2] a) = _
  simp only [LinearMap.sum_apply, TensorProduct.map_tmul]

private lemma projTerm_comm_cobarDiff :
    ∀ (s d : ℕ) (x : CobarTerm s),
      projTerm (s + 1) d (cobarDiff s x) = cobarDiff s (projTerm s d x)
  | 0, _, _ => by
    simp [cobarDiff]
  | s + 1, d, x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | tmul y a =>
      let assocS :=
        (TensorProduct.assoc (ZMod 2) (CobarTerm s) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
      have hLHS :
          projTerm (s + 2) d (cobarDiff (s + 1) (y ⊗ₜ[ZMod 2] a)) =
          projTerm (s + 2) d ((cobarDiff s y) ⊗ₜ[ZMod 2] a : CobarTerm (s + 2)) +
          projTerm (s + 2) d (assocS (y ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm (s + 2)) := by
        change projTerm (s + 2) d
          (((cobarDiff s y) ⊗ₜ[ZMod 2] a : CobarTerm (s + 2)) +
            (assocS (y ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm (s + 2))) = _
        rw [map_add]
      have hRHS :
          cobarDiff (s + 1) (projTerm (s + 1) d (y ⊗ₜ[ZMod 2] a)) =
          (∑ p ∈ Finset.range (d + 1),
            ((cobarDiff s (projTerm s p y)) ⊗ₜ[ZMod 2] (projAug (d - p) a) : CobarTerm (s + 2))) +
          (∑ p ∈ Finset.range (d + 1),
            (assocS ((projTerm s p y) ⊗ₜ[ZMod 2] milnorBarComul (projAug (d - p) a)) : CobarTerm (s + 2))) := by
        rw [projTerm_succ_tmul, map_sum, ← Finset.sum_add_distrib]
        rfl
      have hPart1 :
          projTerm (s + 2) d ((cobarDiff s y) ⊗ₜ[ZMod 2] a : CobarTerm (s + 2)) =
          ∑ p ∈ Finset.range (d + 1),
            ((cobarDiff s (projTerm s p y)) ⊗ₜ[ZMod 2] (projAug (d - p) a) : CobarTerm (s + 2)) := by
        rw [projTerm_succ_tmul]
        apply Finset.sum_congr rfl
        intro p _
        rw [projTerm_comm_cobarDiff s p y]
      have hPart2 :
          projTerm (s + 2) d (assocS (y ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm (s + 2)) =
          ∑ p ∈ Finset.range (d + 1),
            (assocS ((projTerm s p y) ⊗ₜ[ZMod 2] milnorBarComul (projAug (d - p) a)) : CobarTerm (s + 2)) := by
        have haux : ∀ (w : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal),
            projTerm (s + 2) d (assocS (y ⊗ₜ[ZMod 2] w) : CobarTerm (s + 2)) =
            ∑ p ∈ Finset.range (d + 1),
              assocS ((projTerm s p y) ⊗ₜ[ZMod 2]
                (∑ b ∈ Finset.range (d - p + 1),
                  TensorProduct.map (projAug b) (projAug (d - p - b)) w)) := by
          intro w
          induction w using TensorProduct.induction_on with
          | zero => simp
          | add w₁ w₂ ih₁ ih₂ =>
            simp only [TensorProduct.tmul_add, map_add, Finset.sum_add_distrib, ih₁, ih₂]
          | tmul u v =>
            have hL1 :
                projTerm (s + 2) d (assocS (y ⊗ₜ[ZMod 2] (u ⊗ₜ[ZMod 2] v)) : CobarTerm (s + 2)) =
                ∑ q ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (q + 1),
                  ((projTerm s p y ⊗ₜ[ZMod 2] projAug (q - p) u) ⊗ₜ[ZMod 2] projAug (d - q) v :
                    CobarTerm (s + 2)) := by
              change projTerm (s + 2) d (((y ⊗ₜ[ZMod 2] u) ⊗ₜ[ZMod 2] v) : CobarTerm (s + 2)) = _
              rw [projTerm_succ_tmul]
              apply Finset.sum_congr rfl
              intro q _
              rw [projTerm_succ_tmul, TensorProduct.sum_tmul]
            have hR1 :
                (∑ p ∈ Finset.range (d + 1),
                  assocS ((projTerm s p y) ⊗ₜ[ZMod 2]
                    (∑ b ∈ Finset.range (d - p + 1),
                      TensorProduct.map (projAug b) (projAug (d - p - b)) (u ⊗ₜ[ZMod 2] v)))) =
                ∑ p ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d - p + 1),
                  ((projTerm s p y ⊗ₜ[ZMod 2] projAug b u) ⊗ₜ[ZMod 2] projAug (d - p - b) v :
                    CobarTerm (s + 2)) := by
              apply Finset.sum_congr rfl
              intro p _
              simp only [TensorProduct.map_tmul, TensorProduct.tmul_sum, map_sum, assocS,
                LinearEquiv.coe_toLinearMap, TensorProduct.assoc_symm_tmul]
            rw [hL1, hR1, Finset.sum_sigma', Finset.sum_sigma']
            refine Finset.sum_bij (fun q _ => ⟨q.2, q.1 - q.2⟩) ?_ ?_ ?_ ?_
            · intro q hq
              simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
              omega
            · intro q₁ hq₁ q₂ hq₂ heq
              simp only [Finset.mem_sigma, Finset.mem_range] at hq₁ hq₂
              simp only [Sigma.mk.inj_iff] at heq
              rcases heq with ⟨h1, h2⟩
              have h2' : q₁.1 - q₁.2 = q₂.1 - q₂.2 := eq_of_heq h2
              have hq1 : q₁.1 = q₂.1 := by omega
              exact Sigma.ext hq1 (heq_of_eq h1)
            · intro q hq
              simp only [Finset.mem_sigma, Finset.mem_range] at hq
              refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
              · simp only [Finset.mem_sigma, Finset.mem_range]; omega
              · refine Sigma.ext rfl (heq_of_eq ?_)
                dsimp only; omega
            · intro q hq
              simp only [Finset.mem_sigma, Finset.mem_range] at hq
              have hsub : d - q.2 - (q.1 - q.2) = d - q.1 := by omega
              rw [hsub]
        rw [haux (milnorBarComul a)]
        apply Finset.sum_congr rfl
        intro p _
        rw [projAug_milnorBarComul]
      rw [hLHS, hRHS, hPart1, hPart2]

private noncomputable def projKer3 (d : ℕ) :
    LinearMap.ker (cobarDiff 3) →ₗ[ZMod 2] LinearMap.ker (cobarDiff 3) where
  toFun z := ⟨projTerm 3 d z.1, by
    change cobarDiff 3 (projTerm 3 d z.1) = 0
    rw [← projTerm_comm_cobarDiff, z.2, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private noncomputable def projCohom3 (d : ℕ) :
    CobarCohomology 3 →ₗ[ZMod 2] CobarCohomology 3 :=
  Submodule.mapQ (LinearMap.range (cobarDiffToKer 2)) (LinearMap.range (cobarDiffToKer 2))
    (projKer3 d) (by
      rintro _ ⟨x, rfl⟩
      refine ⟨projTerm 2 d x, Subtype.ext ?_⟩
      exact (projTerm_comm_cobarDiff 2 d x).symm)

/-! ### Action of `projCohom3` on `tripleClass` -/

private lemma projAug_xiOnePowTwo (m d : ℕ) :
    projAug d (xiOnePowTwo m) = if d = 2 ^ m then xiOnePowTwo m else 0 := by
  apply Subtype.ext
  have hhom : IsHomog (2 ^ m) (xi 1 ^ (2 ^ m)) := by
    have h1 : IsHomog (2 ^ 1 - 1) (xi 1) := isHomog_xi 1
    simpa using isHomog_pow h1 (2 ^ m)
  change milnorComp d (xi 1 ^ (2 ^ m)) = _
  rw [milnorComp_of_isHomog hhom d]
  split_ifs <;> rfl

private lemma projTerm_triple_rep (i j k d : ℕ) :
    projTerm 3 d
      ((((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo k) ⊗ₜ[ZMod 2] xiOnePowTwo j) ⊗ₜ[ZMod 2]
        xiOnePowTwo i : CobarTerm 3) =
    if d = 2 ^ i + 2 ^ j + 2 ^ k then
      ((((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo k) ⊗ₜ[ZMod 2] xiOnePowTwo j) ⊗ₜ[ZMod 2]
        xiOnePowTwo i : CobarTerm 3)
    else 0 := by
  have h1 : ∀ d₁ : ℕ,
      projTerm 1 d₁ ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo k : CobarTerm 1) =
        if d₁ = 2 ^ k then ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo k : CobarTerm 1) else 0 := by
    intro d₁
    rw [projTerm_succ_tmul, Finset.sum_eq_single 0]
    · rw [projTerm_zero_apply, if_pos rfl, Nat.sub_zero, projAug_xiOnePowTwo]
      split_ifs <;> simp
    · intro a _ ha0
      rw [projTerm_zero_apply, if_neg ha0, TensorProduct.zero_tmul]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos d₁))
  have h2 : ∀ d₂ : ℕ,
      projTerm 2 d₂
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo k) ⊗ₜ[ZMod 2] xiOnePowTwo j : CobarTerm 2) =
        if d₂ = 2 ^ j + 2 ^ k then
          (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo k) ⊗ₜ[ZMod 2] xiOnePowTwo j : CobarTerm 2)
        else 0 := by
    intro d₂
    rw [projTerm_succ_tmul]
    by_cases hle : 2 ^ k ≤ d₂
    · rw [Finset.sum_eq_single (2 ^ k)]
      · rw [h1, if_pos rfl, projAug_xiOnePowTwo]
        by_cases heq : d₂ = 2 ^ j + 2 ^ k
        · rw [if_pos (by omega : d₂ - 2 ^ k = 2 ^ j), if_pos heq]
        · rw [if_neg (by omega : d₂ - 2 ^ k ≠ 2 ^ j), if_neg heq, TensorProduct.tmul_zero]
      · intro a _ ha
        rw [h1, if_neg ha, TensorProduct.zero_tmul]
      · intro hnot
        exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    · have hposj : 0 < 2 ^ j := Nat.two_pow_pos j
      have hne : d₂ ≠ 2 ^ j + 2 ^ k := by omega
      rw [if_neg hne]
      apply Finset.sum_eq_zero
      intro a ha
      rw [Finset.mem_range] at ha
      rw [h1, if_neg (by omega : a ≠ 2 ^ k), TensorProduct.zero_tmul]
  rw [projTerm_succ_tmul]
  by_cases hle : 2 ^ j + 2 ^ k ≤ d
  · rw [Finset.sum_eq_single (2 ^ j + 2 ^ k)]
    · rw [h2, if_pos rfl, projAug_xiOnePowTwo]
      by_cases heq : d = 2 ^ i + 2 ^ j + 2 ^ k
      · rw [if_pos (by omega : d - (2 ^ j + 2 ^ k) = 2 ^ i), if_pos heq]
      · rw [if_neg (by omega : d - (2 ^ j + 2 ^ k) ≠ 2 ^ i), if_neg heq, TensorProduct.tmul_zero]
    · intro a _ ha
      rw [h2, if_neg ha, TensorProduct.zero_tmul]
    · intro hnot
      exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  · have hposi : 0 < 2 ^ i := Nat.two_pow_pos i
    have hne : d ≠ 2 ^ i + 2 ^ j + 2 ^ k := by omega
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    intro a ha
    rw [Finset.mem_range] at ha
    rw [h2, if_neg (by omega : a ≠ 2 ^ j + 2 ^ k), TensorProduct.zero_tmul]

private lemma projCohom3_tripleClass (d : ℕ) (t : TripleIdx) :
    projCohom3 d (tripleClass t) = if tripleWeight t = d then tripleClass t else 0 := by
  have hrep : ∃ z : LinearMap.ker (cobarDiff 3),
      tripleClass t = Submodule.Quotient.mk z ∧
      z.1 = ((((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.2.2) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.2.1) ⊗ₜ[ZMod 2]
        xiOnePowTwo t.1.1 : CobarTerm 3) := by
    refine ⟨_, rfl, ?_⟩
    change cobarMul 1 2 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.2.2)
      (cobarMul 1 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.2.1)
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.1)) = _
    dsimp only [cobarMul]
    erw [TensorProduct.map_tmul, TensorProduct.map_tmul]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, one_smul]
  rcases hrep with ⟨z, hz_eq, hz_val⟩
  rw [hz_eq]
  change Submodule.Quotient.mk (projKer3 d z) = _
  have hval : (projKer3 d z).1 =
      if d = tripleWeight t then z.1 else 0 := by
    change projTerm 3 d z.1 = _
    rw [hz_val, projTerm_triple_rep]
    rfl
  by_cases hwd : tripleWeight t = d
  · rw [if_pos hwd]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    rw [hval, if_pos hwd.symm]
  · rw [if_neg hwd]
    have h0 : projKer3 d z = 0 := by
      apply Subtype.ext
      rw [hval, if_neg (Ne.symm hwd)]
      rfl
    rw [h0]
    rfl

/-! ### Main Graded Linear Independence Transfer Theorem -/

private lemma add_eq_zero_imp_eq {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] {x y : M}
    (h : x + y = 0) : x = y := by
  have hyy : y + y = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    have : (2 : ZMod 2) • y = 0 := by rw [h2, zero_smul]
    rwa [two_smul] at this
  calc x = x + (y + y) := by rw [hyy, add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

/-- Graded linear independence transfer for `tripleClass : TripleIdx → H^3(A)`. -/
theorem theorem_indep :
    (∀ t : TripleIdx, tripleClass t ≠ 0) →
    (∀ s t : TripleIdx, s ≠ t → tripleWeight s = tripleWeight t →
      tripleClass s ≠ tripleClass t) →
    (∀ s t u : TripleIdx, tripleWeight s = tripleWeight t →
      tripleWeight s = tripleWeight u → s = t ∨ s = u ∨ t = u) →
    LinearIndependent (ZMod 2) tripleClass := by
  intro hne0 hsep hmult
  rw [linearIndependent_iff']
  intro S c hsum t₀ ht₀
  by_contra hc₀
  let W := S.filter (fun t => c t ≠ 0 ∧ tripleWeight t = tripleWeight t₀)
  have ht₀W : t₀ ∈ W := Finset.mem_filter.mpr ⟨ht₀, hc₀, rfl⟩
  have hproj : ∑ t ∈ W, tripleClass t = 0 := by
    have h0 := congrArg (projCohom3 (tripleWeight t₀)) hsum
    rw [map_zero, map_sum] at h0
    have h1 : (∑ t ∈ S, projCohom3 (tripleWeight t₀) (c t • tripleClass t)) =
        ∑ t ∈ W, tripleClass t := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      rw [LinearMap.map_smul, projCohom3_tripleClass]
      by_cases hct : c t = 0
      · simp [hct]
      · have hct1 : c t = 1 := by
          have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
          exact (hz (c t)).resolve_left hct
        by_cases hwt : tripleWeight t = tripleWeight t₀
        · simp [hct, hct1, hwt]
        · simp [hct, hwt]
    rwa [h1] at h0
  by_cases hother : ∃ t₁ ∈ W, t₁ ≠ t₀
  · rcases hother with ⟨t₁, ht₁W, hne10⟩
    have hW_eq : W = {t₀, t₁} := by
      ext t
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro htW
        have hwt₁ : tripleWeight t₁ = tripleWeight t₀ := (Finset.mem_filter.mp ht₁W).2.2
        have hwt : tripleWeight t = tripleWeight t₀ := (Finset.mem_filter.mp htW).2.2
        rcases hmult t₀ t₁ t hwt₁.symm hwt.symm with h | h | h
        · exact absurd h.symm hne10
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rintro (rfl | rfl)
        · exact ht₀W
        · exact ht₁W
    rw [hW_eq, Finset.sum_pair hne10.symm] at hproj
    have heq : tripleClass t₀ = tripleClass t₁ := add_eq_zero_imp_eq hproj
    have hwt₁ : tripleWeight t₀ = tripleWeight t₁ := ((Finset.mem_filter.mp ht₁W).2.2).symm
    exact hsep t₀ t₁ hne10.symm hwt₁ heq
  · push_neg at hother
    have hW_eq : W = {t₀} := by
      ext t
      simp only [Finset.mem_singleton]
      exact ⟨fun ht => hother t ht, fun h => h ▸ ht₀W⟩
    rw [hW_eq, Finset.sum_singleton] at hproj
    exact hne0 t₀ hproj

end HopfInvariantOne.Impl.ExtCobar.Part3Indep
