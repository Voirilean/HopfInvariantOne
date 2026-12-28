import HopfInvariantOne.Specs.ProjectiveSpacesSplit
import HopfInvariantOne.Impl.Cohomology.Main

/-!
# Steenrod Square Formulas on `ℂP^∞` and `ℝP^∞`

Purely algebraic derivation of
- `Sq^{2k}(y^t) = C(t, k) · y^{t+k}` and `Sq^{2k+1}(y^t) = 0` on `H*(ℂP^∞; ℤ₂) = ℤ₂[y]`,
- `Sq^k(x^t) = C(t, k) · x^{t+k}` on `H*(ℝP^∞; ℤ₂) = ℤ₂[x]`,
following J. F. Adams (1960), §4.5 (p. 97), from `SteenrodSquaresAxioms` and the
cohomology-ring axioms (`ComplexProjectiveRingAxioms`, `RealProjectiveRingAxioms`).
-/

namespace HopfInvariantOne.Impl.ProjectiveSpaces.SteenrodFormulas.Main

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.ProjectiveSpacesSplit
open HopfInvariantOne.Impl.Cohomology.Main

/-! ### `cohomologyCast` transport lemmas -/

private lemma cohomologyCast_rfl {X : Type} [TopologicalSpace X] {n : ℕ}
    (x : SingCohomology X n) : cohomologyCast rfl x = x := rfl

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (x : SingCohomology X a) :
    cohomologyCast h₂ (cohomologyCast h₁ x) = cohomologyCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

private lemma sq_cohomologyCast (S : SteenrodSquareOperations) {X : Type} [TopologicalSpace X]
    (k : ℕ) {m n : ℕ} (h : m = n) (x : SingCohomology X m) :
    S.sq k n (cohomologyCast h x) =
      cohomologyCast (congrArg (· + k) h) (S.sq k m x) := by
  subst h; rfl

private lemma cupProduct_cohomologyCast_left {X : Type} [TopologicalSpace X]
    {p p' q : ℕ} (h : p = p') (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p' q (cohomologyCast h x) y =
      cohomologyCast (congrArg (· + q) h) (cupProduct p q x y) := by
  subst h; rfl

private lemma cupProduct_cohomologyCast_right {X : Type} [TopologicalSpace X]
    {p q q' : ℕ} (h : q = q') (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p q' x (cohomologyCast h y) =
      cohomologyCast (congrArg (p + ·) h) (cupProduct p q x y) := by
  subst h; rfl

private lemma sq_cast_param (S : SteenrodSquareOperations) {X : Type} [TopologicalSpace X]
    {p q m a b : ℕ} (hab : a = b) (hp : p + (q + a) = m) (hq : p + (q + b) = m)
    (u : SingCohomology X p) (v : SingCohomology X q) :
    cohomologyCast hp (cupProduct p (q + a) u (S.sq a q v)) =
      cohomologyCast hq (cupProduct p (q + b) u (S.sq b q v)) := by
  subst hab; rfl

private lemma cupProduct_zero_left' {X : Type} [TopologicalSpace X] (p q : ℕ)
    (y : SingCohomology X q) :
    cupProduct p q (0 : SingCohomology X p) y = 0 := by
  have h : cupProduct p q (0 : SingCohomology X p) = 0 := (cupProduct p q).map_zero
  rw [h]; rfl

private lemma cupProduct_smul_right {X : Type} [TopologicalSpace X] (p q : ℕ)
    (r : ZMod 2) (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p q x (r • y) = r • cupProduct p q x y :=
  (cupProduct p q x).map_smul r y

private lemma cupPowOdd_cast {X : Type} [TopologicalSpace X]
    (x : SingCohomology X 1) {a b : ℕ} (h : a = b) :
    cohomologyCast h (cupPowOdd x a) = cupPowOdd x b := by
  subst h; rfl

private lemma cupPowEven_cast {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) {a b : ℕ} (h : a = b) :
    cohomologyCast (congrArg (2 * ·) h) (cupPowEven y a) = cupPowEven y b := by
  subst h; rfl

/-! ### `ℝP^∞`: `Sq^k(x^t) = C(t, k) · x^{t+k}` -/

private lemma cupPowOdd_sq_one_step {X : Type} [TopologicalSpace X]
    (x : SingCohomology X 1) {m n : ℕ} (h : m + 1 = n) :
    cohomologyCast (by omega : 1 + m = n) (cupProduct 1 m x (cupPowOdd x m)) =
      cupPowOdd x n := by
  calc
    cohomologyCast (by omega : 1 + m = n) (cupProduct 1 m x (cupPowOdd x m))
      = cohomologyCast h (cohomologyCast (by omega : 1 + m = m + 1) (cupProduct 1 m x (cupPowOdd x m))) := by
          rw [cohomologyCast_trans]
    _ = cupPowOdd x n := cupPowOdd_cast x h

private lemma cupPowOdd_sq_two_step {X : Type} [TopologicalSpace X]
    (x : SingCohomology X 1) {m n : ℕ} (h : m + 2 = n) :
    cohomologyCast (by omega : (1 + 1) + m = n)
      (cupProduct (1 + 1) m (cupProduct 1 1 x x) (cupPowOdd x m)) =
      cupPowOdd x n := by
  rw [cupProduct_assoc X 1 1 m x x (cupPowOdd x m), cohomologyCast_trans]
  have h1 : cupProduct 1 m x (cupPowOdd x m) =
      cohomologyCast (by omega : m + 1 = 1 + m) (cupPowOdd x (m + 1)) := by
    change cupProduct 1 m x (cupPowOdd x m) =
      cohomologyCast (by omega : m + 1 = 1 + m)
        (cohomologyCast (by omega : 1 + m = m + 1) (cupProduct 1 m x (cupPowOdd x m)))
    rw [cohomologyCast_trans, cohomologyCast_rfl]
  rw [h1, cupProduct_cohomologyCast_right, cohomologyCast_trans]
  exact cupPowOdd_sq_one_step x h

private lemma rp_sq_formula (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (x : SingCohomology X 1) :
    ∀ t k : ℕ,
      S.sq k t (cupPowOdd x t) =
        ((Nat.choose t k : ℕ) : ZMod 2) • cupPowOdd x (t + k) := by
  intro t
  induction t with
  | zero =>
    intro k
    cases k with
    | zero =>
      simp only [Nat.choose_self, Nat.cast_one, one_smul, Nat.add_zero]
      rw [hS.sq_zero 0 (cupPowOdd x 0), cohomologyCast_rfl]
    | succ k' =>
      simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_smul]
      exact hS.sq_instability (k' + 1) (cupPowOdd x 0) (by omega)
  | succ t ih =>
    intro k
    cases k with
    | zero =>
      simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.add_zero]
      rw [hS.sq_zero (t + 1) (cupPowOdd x (t + 1)), cohomologyCast_rfl]
    | succ k' =>
      change S.sq (k' + 1) (t + 1)
        (cohomologyCast (by omega : 1 + t = t + 1) (cupProduct 1 t x (cupPowOdd x t))) = _
      rw [sq_cohomologyCast S (k' + 1) (by omega : 1 + t = t + 1)]
      rw [hS.sq_cartan (k' + 1) 1 t x (cupPowOdd x t)]
      rw [map_sum]
      have hsum :
          (∑ i ∈ Finset.range (k' + 1 + 1),
            cohomologyCast (by omega : (1 + t) + (k' + 1) = (t + 1) + (k' + 1))
              (if hi : i ≤ k' + 1 then
                cohomologyCast (by omega : (1 + i) + (t + (k' + 1 - i)) = (1 + t) + (k' + 1))
                  (cupProduct (1 + i) (t + (k' + 1 - i)) (S.sq i 1 x)
                    (S.sq (k' + 1 - i) t (cupPowOdd x t)))
              else 0)) =
          (cohomologyCast (by omega : (1 + 0) + (t + (k' + 1)) = (t + 1) + (k' + 1))
            (cupProduct (1 + 0) (t + (k' + 1)) (S.sq 0 1 x)
              (S.sq (k' + 1) t (cupPowOdd x t)))) +
          (cohomologyCast (by omega : (1 + 1) + (t + k') = (t + 1) + (k' + 1))
            (cupProduct (1 + 1) (t + k') (S.sq 1 1 x)
              (S.sq k' t (cupPowOdd x t)))) := by
        rw [Finset.sum_range_succ']
        rw [Finset.sum_range_succ']
        have htail :
            (∑ j ∈ Finset.range k',
              cohomologyCast (by omega : (1 + t) + (k' + 1) = (t + 1) + (k' + 1))
                (if hi : j + 1 + 1 ≤ k' + 1 then
                  cohomologyCast
                    (by omega : (1 + (j + 1 + 1)) + (t + (k' + 1 - (j + 1 + 1))) =
                      (1 + t) + (k' + 1))
                    (cupProduct (1 + (j + 1 + 1)) (t + (k' + 1 - (j + 1 + 1)))
                      (S.sq (j + 1 + 1) 1 x)
                      (S.sq (k' + 1 - (j + 1 + 1)) t (cupPowOdd x t)))
                else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          split_ifs with hj
          · rw [hS.sq_instability (j + 1 + 1) x (by omega), cupProduct_zero_left',
              map_zero, map_zero]
          · exact map_zero _
        rw [htail, zero_add]
        have h0le : (0 : ℕ) ≤ k' + 1 := Nat.zero_le _
        have h1le : (1 : ℕ) ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le _)
        simp only [h0le, h1le, dite_true, Nat.sub_zero, Nat.add_sub_cancel]
        rw [cohomologyCast_trans, cohomologyCast_trans]
        exact add_comm _ _
      rw [hsum]
      have hterm0 :
          cohomologyCast (by omega : (1 + 0) + (t + (k' + 1)) = (t + 1) + (k' + 1))
            (cupProduct (1 + 0) (t + (k' + 1)) (S.sq 0 1 x)
              (S.sq (k' + 1) t (cupPowOdd x t))) =
          ((Nat.choose t (k' + 1) : ℕ) : ZMod 2) • cupPowOdd x (t + 1 + (k' + 1)) := by
        rw [hS.sq_zero 1 x, ih (k' + 1), cupProduct_smul_right, map_smul,
          cupProduct_cohomologyCast_left, cohomologyCast_trans]
        congr 1
        exact cupPowOdd_sq_one_step x (by omega)
      have hterm1 :
          cohomologyCast (by omega : (1 + 1) + (t + k') = (t + 1) + (k' + 1))
            (cupProduct (1 + 1) (t + k') (S.sq 1 1 x)
              (S.sq k' t (cupPowOdd x t))) =
          ((Nat.choose t k' : ℕ) : ZMod 2) • cupPowOdd x (t + 1 + (k' + 1)) := by
        rw [hS.sq_degree_eq_cup 1 x, ih k', cupProduct_smul_right, map_smul]
        congr 1
        exact cupPowOdd_sq_two_step x (by omega)
      rw [hterm0, hterm1, ← add_smul, ← Nat.cast_add, add_comm (Nat.choose t (k' + 1)),
        ← Nat.choose_succ_succ t k']

/-! ### `ℂP^∞`: `Sq^{2k}(y^t) = C(t, k) · y^{t+k}` and `Sq^{2k+1}(y^t) = 0` -/

private lemma cupPowEven_sq_one_step {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) {m n : ℕ} (h : m + 1 = n) :
    cohomologyCast (by omega : 2 + 2 * m = 2 * n) (cupProduct 2 (2 * m) y (cupPowEven y m)) =
      cupPowEven y n := by
  calc
    cohomologyCast (by omega : 2 + 2 * m = 2 * n) (cupProduct 2 (2 * m) y (cupPowEven y m))
      = cohomologyCast (congrArg (2 * ·) h)
          (cohomologyCast (by omega : 2 + 2 * m = 2 * (m + 1)) (cupProduct 2 (2 * m) y (cupPowEven y m))) := by
          rw [cohomologyCast_trans]
    _ = cupPowEven y n := cupPowEven_cast y h

private lemma cupPowEven_sq_two_step {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) {m n : ℕ} (h : m + 2 = n) :
    cohomologyCast (by omega : (2 + 2) + 2 * m = 2 * n)
      (cupProduct (2 + 2) (2 * m) (cupProduct 2 2 y y) (cupPowEven y m)) =
      cupPowEven y n := by
  rw [cupProduct_assoc X 2 2 (2 * m) y y (cupPowEven y m), cohomologyCast_trans]
  have h1 : cupProduct 2 (2 * m) y (cupPowEven y m) =
      cohomologyCast (by omega : 2 * (m + 1) = 2 + 2 * m) (cupPowEven y (m + 1)) := by
    change cupProduct 2 (2 * m) y (cupPowEven y m) =
      cohomologyCast (by omega : 2 * (m + 1) = 2 + 2 * m)
        (cohomologyCast (by omega : 2 + 2 * m = 2 * (m + 1)) (cupProduct 2 (2 * m) y (cupPowEven y m)))
    rw [cohomologyCast_trans, cohomologyCast_rfl]
  rw [h1, cupProduct_cohomologyCast_right, cohomologyCast_trans]
  exact cupPowEven_sq_one_step y h

private lemma cp_sq_odd_formula (S : SteenrodSquareOperations)
    (CP : ComplexProjectiveSpaceData) (hCP : ComplexProjectiveRingAxioms CP)
    (t k : ℕ) :
    S.sq (2 * k + 1) (2 * t) (cupPowEven CP.y t) = 0 := by
  have hsub : Subsingleton (SingCohomology CP.space (2 * t + (2 * k + 1))) := by
    have heq : 2 * t + (2 * k + 1) = 2 * (t + k) + 1 := by omega
    rw [heq]
    exact hCP.odd_subsingleton (t + k)
  exact Subsingleton.elim _ 0

private lemma cp_sq_even_step_sum (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (CP : ComplexProjectiveSpaceData) (hCP : ComplexProjectiveRingAxioms CP) (t k' : ℕ) :
    (∑ i ∈ Finset.range (2 * (k' + 1) + 1),
      cohomologyCast (by omega : (2 + 2 * t) + 2 * (k' + 1) = 2 * (t + 1) + 2 * (k' + 1))
        (if hi : i ≤ 2 * (k' + 1) then
          cohomologyCast
            (by omega : (2 + i) + (2 * t + (2 * (k' + 1) - i)) =
              (2 + 2 * t) + 2 * (k' + 1))
            (cupProduct (2 + i) (2 * t + (2 * (k' + 1) - i))
              (S.sq i 2 CP.y) (S.sq (2 * (k' + 1) - i) (2 * t) (cupPowEven CP.y t)))
        else 0)) =
    (cohomologyCast (by omega : (2 + 0) + (2 * t + 2 * (k' + 1)) = 2 * (t + 1) + 2 * (k' + 1))
      (cupProduct (2 + 0) (2 * t + 2 * (k' + 1)) (S.sq 0 2 CP.y)
        (S.sq (2 * (k' + 1)) (2 * t) (cupPowEven CP.y t)))) +
    (cohomologyCast (by omega : (2 + 2) + (2 * t + 2 * k') = 2 * (t + 1) + 2 * (k' + 1))
      (cupProduct (2 + 2) (2 * t + 2 * k') (S.sq 2 2 CP.y)
        (S.sq (2 * k') (2 * t) (cupPowEven CP.y t)))) := by
  have hsq1 : S.sq 1 2 CP.y = 0 := by
    have hsub : Subsingleton (SingCohomology CP.space (2 + 1)) := hCP.odd_subsingleton 1
    exact Subsingleton.elim _ 0
  have hrange : 2 * (k' + 1) + 1 = (2 * k') + 1 + 1 + 1 := by omega
  rw [hrange]
  rw [Finset.sum_range_succ']
  rw [Finset.sum_range_succ']
  rw [Finset.sum_range_succ']
  have htail :
      (∑ j ∈ Finset.range (2 * k'),
        cohomologyCast (by omega : (2 + 2 * t) + 2 * (k' + 1) = 2 * (t + 1) + 2 * (k' + 1))
          (if hi : j + 1 + 1 + 1 ≤ 2 * (k' + 1) then
            cohomologyCast
              (by omega : (2 + (j + 1 + 1 + 1)) +
                (2 * t + (2 * (k' + 1) - (j + 1 + 1 + 1))) =
                (2 + 2 * t) + 2 * (k' + 1))
              (cupProduct (2 + (j + 1 + 1 + 1))
                (2 * t + (2 * (k' + 1) - (j + 1 + 1 + 1)))
                (S.sq (j + 1 + 1 + 1) 2 CP.y)
                (S.sq (2 * (k' + 1) - (j + 1 + 1 + 1)) (2 * t) (cupPowEven CP.y t)))
          else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with hj
    · rw [hS.sq_instability (j + 1 + 1 + 1) CP.y (by omega), cupProduct_zero_left',
        map_zero, map_zero]
    · exact map_zero _
  rw [htail, zero_add]
  have h0le : (0 : ℕ) ≤ 2 * (k' + 1) := Nat.zero_le _
  have h1le : (1 : ℕ) ≤ 2 * (k' + 1) := by omega
  have h2le : (2 : ℕ) ≤ 2 * (k' + 1) := by omega
  simp only [h0le, h1le, h2le, dite_true, Nat.sub_zero]
  rw [hsq1, cupProduct_zero_left', map_zero, map_zero, add_zero]
  rw [cohomologyCast_trans, cohomologyCast_trans]
  have h2term :=
    sq_cast_param S (by omega : 2 * (k' + 1) - 2 = 2 * k')
      (by omega : (2 + 2) + (2 * t + (2 * (k' + 1) - 2)) = 2 * (t + 1) + 2 * (k' + 1))
      (by omega : (2 + 2) + (2 * t + 2 * k') = 2 * (t + 1) + 2 * (k' + 1))
      (S.sq 2 2 CP.y) (cupPowEven CP.y t)
  rw [h2term]
  exact add_comm _ _

private lemma cp_sq_even_term0 (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (CP : ComplexProjectiveSpaceData) (t k' : ℕ)
    (hih : S.sq (2 * (k' + 1)) (2 * t) (cupPowEven CP.y t) =
      cohomologyCast (by omega : 2 * (t + (k' + 1)) = 2 * t + 2 * (k' + 1))
        (((Nat.choose t (k' + 1) : ℕ) : ZMod 2) • cupPowEven CP.y (t + (k' + 1)))) :
    cohomologyCast (by omega : (2 + 0) + (2 * t + 2 * (k' + 1)) = 2 * (t + 1) + 2 * (k' + 1))
      (cupProduct (2 + 0) (2 * t + 2 * (k' + 1)) (S.sq 0 2 CP.y)
        (S.sq (2 * (k' + 1)) (2 * t) (cupPowEven CP.y t))) =
    cohomologyCast (by omega : 2 * (t + 1 + (k' + 1)) = 2 * (t + 1) + 2 * (k' + 1))
      (((Nat.choose t (k' + 1) : ℕ) : ZMod 2) • cupPowEven CP.y (t + 1 + (k' + 1))) := by
  rw [hS.sq_zero 2 CP.y, cohomologyCast_rfl, hih]
  simp only [map_smul, cupProduct_smul_right]
  congr 1
  rw [cupProduct_cohomologyCast_right, cohomologyCast_trans]
  calc
    cohomologyCast (by omega : 2 + 2 * (t + (k' + 1)) = 2 * (t + 1) + 2 * (k' + 1))
        (cupProduct 2 (2 * (t + (k' + 1))) CP.y (cupPowEven CP.y (t + (k' + 1))))
      = cohomologyCast (by omega : 2 * (t + 1 + (k' + 1)) = 2 * (t + 1) + 2 * (k' + 1))
          (cohomologyCast (by omega : 2 + 2 * (t + (k' + 1)) = 2 * (t + 1 + (k' + 1)))
            (cupProduct 2 (2 * (t + (k' + 1))) CP.y (cupPowEven CP.y (t + (k' + 1))))) := by
          rw [cohomologyCast_trans]
    _ = cohomologyCast (by omega : 2 * (t + 1 + (k' + 1)) = 2 * (t + 1) + 2 * (k' + 1))
          (cupPowEven CP.y (t + 1 + (k' + 1))) := by
          rw [cupPowEven_sq_one_step CP.y (by omega)]

private lemma cp_sq_even_term2 (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (CP : ComplexProjectiveSpaceData) (t k' : ℕ)
    (hih : S.sq (2 * k') (2 * t) (cupPowEven CP.y t) =
      cohomologyCast (by omega : 2 * (t + k') = 2 * t + 2 * k')
        (((Nat.choose t k' : ℕ) : ZMod 2) • cupPowEven CP.y (t + k'))) :
    cohomologyCast (by omega : (2 + 2) + (2 * t + 2 * k') = 2 * (t + 1) + 2 * (k' + 1))
      (cupProduct (2 + 2) (2 * t + 2 * k') (S.sq 2 2 CP.y)
        (S.sq (2 * k') (2 * t) (cupPowEven CP.y t))) =
    cohomologyCast (by omega : 2 * (t + 1 + (k' + 1)) = 2 * (t + 1) + 2 * (k' + 1))
      (((Nat.choose t k' : ℕ) : ZMod 2) • cupPowEven CP.y (t + 1 + (k' + 1))) := by
  rw [hS.sq_degree_eq_cup 2 CP.y, hih]
  simp only [map_smul, cupProduct_smul_right]
  congr 1
  rw [cupProduct_cohomologyCast_right, cohomologyCast_trans]
  calc
    cohomologyCast (by omega : (2 + 2) + 2 * (t + k') = 2 * (t + 1) + 2 * (k' + 1))
        (cupProduct (2 + 2) (2 * (t + k')) (cupProduct 2 2 CP.y CP.y) (cupPowEven CP.y (t + k')))
      = cohomologyCast (by omega : 2 * (t + 1 + (k' + 1)) = 2 * (t + 1) + 2 * (k' + 1))
          (cohomologyCast (by omega : (2 + 2) + 2 * (t + k') = 2 * (t + 1 + (k' + 1)))
            (cupProduct (2 + 2) (2 * (t + k')) (cupProduct 2 2 CP.y CP.y) (cupPowEven CP.y (t + k')))) := by
          rw [cohomologyCast_trans]
    _ = cohomologyCast (by omega : 2 * (t + 1 + (k' + 1)) = 2 * (t + 1) + 2 * (k' + 1))
          (cupPowEven CP.y (t + 1 + (k' + 1))) := by
          rw [cupPowEven_sq_two_step CP.y (by omega)]

private lemma cp_sq_even_formula (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (CP : ComplexProjectiveSpaceData) (hCP : ComplexProjectiveRingAxioms CP) :
    ∀ t k : ℕ,
      S.sq (2 * k) (2 * t) (cupPowEven CP.y t) =
        cohomologyCast (by omega : 2 * (t + k) = 2 * t + 2 * k)
          (((Nat.choose t k : ℕ) : ZMod 2) • cupPowEven CP.y (t + k)) := by
  intro t
  induction t with
  | zero =>
    intro k
    cases k with
    | zero =>
      simp only [Nat.choose_self, Nat.cast_one, one_smul]
      rw [hS.sq_zero 0 (cupPowEven CP.y 0)]
    | succ k' =>
      simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_smul, map_zero]
      exact hS.sq_instability (2 * (k' + 1)) (cupPowEven CP.y 0) (by omega)
  | succ t ih =>
    intro k
    cases k with
    | zero =>
      simp only [Nat.choose_zero_right, Nat.cast_one, one_smul]
      rw [hS.sq_zero (2 * (t + 1)) (cupPowEven CP.y (t + 1))]
      rfl
    | succ k' =>
      change S.sq (2 * (k' + 1)) (2 * (t + 1))
        (cohomologyCast (by omega : 2 + 2 * t = 2 * (t + 1))
          (cupProduct 2 (2 * t) CP.y (cupPowEven CP.y t))) = _
      rw [sq_cohomologyCast S (2 * (k' + 1)) (by omega : 2 + 2 * t = 2 * (t + 1))]
      rw [hS.sq_cartan (2 * (k' + 1)) 2 (2 * t) CP.y (cupPowEven CP.y t)]
      rw [map_sum, cp_sq_even_step_sum S hS CP hCP t k',
        cp_sq_even_term0 S hS CP t k' (ih (k' + 1)),
        cp_sq_even_term2 S hS CP t k' (ih k'),
        ← map_add, ← add_smul]
      congr 2
      rw [← Nat.cast_add, add_comm (Nat.choose t (k' + 1)), ← Nat.choose_succ_succ t k']

/-- Main theorem for `M6A`: derives the Steenrod square formulas on `ℂP^∞` and `ℝP^∞`
from `SteenrodSquaresAxioms` and the cohomology-ring axioms. -/
theorem steenrodFormulas : SteenrodFormulasStatement := by
  intro S hS
  refine ⟨?_, ?_⟩
  · intro CP hCP
    exact
      { even_finrank := hCP.even_finrank
        odd_subsingleton := hCP.odd_subsingleton
        pow_ne_zero := hCP.pow_ne_zero
        sq_even := cp_sq_even_formula S hS CP hCP
        sq_odd := cp_sq_odd_formula S CP hCP }
  · intro RP hRP
    exact
      { finrank := hRP.finrank
        pow_ne_zero := hRP.pow_ne_zero
        sq := rp_sq_formula S hS RP.x }

end HopfInvariantOne.Impl.ProjectiveSpaces.SteenrodFormulas.Main
