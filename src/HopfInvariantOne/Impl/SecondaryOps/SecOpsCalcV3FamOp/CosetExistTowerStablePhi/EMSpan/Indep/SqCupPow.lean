import HopfInvariantOne.Specs.SteenrodSquares
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.IterProd

/-!
# Steenrod Squares on Two-Power Cup Powers and Cross Products

Provides `cohomologyCast` / `cupPowOdd` / `crossProd` helper lemmas, the cross-product Cartan
formula `sq_crossProd`, and `sq_cupPowOdd_pow_two`:
`Sq^k(u^{2^j}) = u^{2^j}` if `k = 0`, `u^{2^{j+1}}` if `k = 2^j`, and `0` otherwise.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.SqCupPow

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.Cohomology.Main

lemma cohomologyCast_self {Z : Type} [TopologicalSpace Z] {n : ℕ} (h : n = n)
    (x : SingCohomology Z n) : cohomologyCast h x = x := by
  rw [Subsingleton.elim h rfl]; rfl

lemma cohomologyCast_trans' {Z : Type} [TopologicalSpace Z] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology Z a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

lemma cohomologyCast_add {Z : Type} [TopologicalSpace Z] {a b : ℕ} (h : a = b)
    (x y : SingCohomology Z a) :
    cohomologyCast h (x + y) = cohomologyCast h x + cohomologyCast h y := by
  subst h; rfl

lemma cohomologyCast_smul {Z : Type} [TopologicalSpace Z] {a b : ℕ} (h : a = b)
    (r : ZMod 2) (x : SingCohomology Z a) :
    cohomologyCast h (r • x) = r • cohomologyCast h x := by
  subst h; rfl

lemma cohomologyCast_zero {Z : Type} [TopologicalSpace Z] {a b : ℕ} (h : a = b) :
    cohomologyCast h (0 : SingCohomology Z a) = 0 := by
  subst h; rfl

lemma cohomologyCast_sum {Z : Type} [TopologicalSpace Z] {ι : Type} (s : Finset ι)
    {a b : ℕ} (h : a = b) (f : ι → SingCohomology Z a) :
    cohomologyCast h (∑ i ∈ s, f i) = ∑ i ∈ s, cohomologyCast h (f i) := by
  subst h; rfl

lemma sq_cohomologyCast (S : SteenrodSquareOperations) {Z : Type} [TopologicalSpace Z]
    {a b : ℕ} (h : a = b) (k : ℕ) (x : SingCohomology Z a) :
    S.sq k b (cohomologyCast h x) = cohomologyCast (by omega : a + k = b + k) (S.sq k a x) := by
  subst h; rfl

lemma cupProduct_cast_left {Z : Type} [TopologicalSpace Z] {a a' b : ℕ} (h : a = a')
    (x : SingCohomology Z a) (y : SingCohomology Z b) :
    cupProduct a' b (cohomologyCast h x) y =
      cohomologyCast (by omega : a + b = a' + b) (cupProduct a b x y) := by
  subst h; rfl

lemma cupProduct_cast_right {Z : Type} [TopologicalSpace Z] {a b b' : ℕ} (h : b = b')
    (x : SingCohomology Z a) (y : SingCohomology Z b) :
    cupProduct a b' x (cohomologyCast h y) =
      cohomologyCast (by omega : a + b = a + b') (cupProduct a b x y) := by
  subst h; rfl

lemma crossProd_cast_left {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a a' b : ℕ} (h : a = a') (x : SingCohomology X a) (y : SingCohomology Y b) :
    crossProd a' b (cohomologyCast h x) y =
      cohomologyCast (by omega : a + b = a' + b) (crossProd a b x y) := by
  subst h; rfl

lemma crossProd_cast_right {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a b b' : ℕ} (h : b = b') (x : SingCohomology X a) (y : SingCohomology Y b) :
    crossProd a b' x (cohomologyCast h y) =
      cohomologyCast (by omega : a + b = a + b') (crossProd a b x y) := by
  subst h; rfl

lemma add_self_eq_zero_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul _ _ _).symm
    _ = (0 : ZMod 2) • x := by rw [h]
    _ = 0 := zero_smul _ _

lemma cupPowOdd_cast {X : Type} [TopologicalSpace X] (u : SingCohomology X 1)
    {a b : ℕ} (h : a = b) :
    cohomologyCast h (cupPowOdd u a) = cupPowOdd u b := by
  subst h; rfl

lemma cupPowOdd_one {X : Type} [TopologicalSpace X] (u : SingCohomology X 1) :
    cupPowOdd u 1 = u := by
  simp only [cupPowOdd]
  rw [cupProduct_cast_right, cohomologyCast_trans', (cupProduct_one X 1 u).2, cohomologyCast_self]

lemma cupPowOdd_add {X : Type} [TopologicalSpace X] (u : SingCohomology X 1) :
    ∀ a b : ℕ, cupProduct a b (cupPowOdd u a) (cupPowOdd u b) = cupPowOdd u (a + b)
  | 0, b => by
      simp only [cupPowOdd]
      rw [cupProduct_cast_left, (cupProduct_one X b _).1, cohomologyCast_trans',
        cupPowOdd_cast u (Nat.zero_add b).symm]
  | a + 1, b => by
      simp only [cupPowOdd]
      rw [cupProduct_cast_left, cupProduct_assoc, cupPowOdd_add u a b, cohomologyCast_trans']
      have hstep : (a + 1) + b = (a + b) + 1 := by omega
      rw [← cupPowOdd_cast u hstep.symm]
      simp only [cupPowOdd, cohomologyCast_trans']

lemma sq_crossProd (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (k p q : ℕ) (x : SingCohomology X p) (y : SingCohomology Y q) :
    S.sq k (p + q) (crossProd p q x y) =
      ∑ a ∈ Finset.range (k + 1),
        if ha : a ≤ k then
          cohomologyCast (by omega : (p + a) + (q + (k - a)) = (p + q) + k)
            (crossProd (p + a) (q + (k - a)) (S.sq a p x) (S.sq (k - a) q y))
        else 0 := by
  change S.sq k (p + q)
    (cupProduct p q (cohomologyMap ContinuousMap.fst p x) (cohomologyMap ContinuousMap.snd q y)) = _
  rw [hS.sq_cartan]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  simp only [hak, ↓reduceDIte]
  rw [hS.natural a ContinuousMap.fst p x, hS.natural (k - a) ContinuousMap.snd q y]
  rfl

/-- Action of `Sq^k` on `u^{2^j}` for `u ∈ H¹(X; ℤ₂)`. -/
theorem sq_cupPowOdd_pow_two (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (u : SingCohomology X 1) :
    ∀ (j k : ℕ),
      S.sq k (2 ^ j) (cupPowOdd u (2 ^ j)) =
        if h0 : k = 0 then cohomologyCast (by omega : 2 ^ j = 2 ^ j + k) (cupPowOdd u (2 ^ j))
        else if h1 : k = 2 ^ j then
          cohomologyCast (by omega : 2 ^ (j + 1) = 2 ^ j + k) (cupPowOdd u (2 ^ (j + 1)))
        else 0
  | 0, k => by
      change S.sq k 1 (cupPowOdd u 1) =
        if h0 : k = 0 then cohomologyCast (by omega : 1 = 1 + k) (cupPowOdd u 1)
        else if h1 : k = 1 then cohomologyCast (by omega : 2 = 1 + k) (cupPowOdd u 2)
        else 0
      rw [cupPowOdd_one]
      by_cases h0 : k = 0
      · subst h0; simp only [↓reduceDIte, hS.sq_zero]
      · by_cases h1 : k = 1
        · subst h1
          simp only [show ¬ (1 : ℕ) = 0 by omega, ↓reduceDIte, hS.sq_degree_eq_cup]
          have h2 : cupProduct 1 1 u u = cupPowOdd u 2 := by
            have := cupPowOdd_add u 1 1; simpa [cupPowOdd_one] using this
          rw [h2]; rfl
        · simp only [h0, h1, ↓reduceDIte]
          exact hS.sq_instability k u (by omega)
  | j + 1, k => by
      have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
      have h2p : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      have h4p : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
      have hpow : cupPowOdd u (2 ^ (j + 1)) =
          cohomologyCast (by omega : 2 ^ j + 2 ^ j = 2 ^ (j + 1))
            (cupProduct (2 ^ j) (2 ^ j) (cupPowOdd u (2 ^ j)) (cupPowOdd u (2 ^ j))) := by
        rw [cupPowOdd_add, cupPowOdd_cast u (by omega)]
      conv_lhs => rw [hpow]
      rw [sq_cohomologyCast, hS.sq_cartan, cohomologyCast_sum]
      have hterm : ∀ a ∈ Finset.range (k + 1),
          cohomologyCast (by omega : (2 ^ j + 2 ^ j) + k = 2 ^ (j + 1) + k)
            (if ha : a ≤ k then
              cohomologyCast (by omega : (2 ^ j + a) + (2 ^ j + (k - a)) = (2 ^ j + 2 ^ j) + k)
                (cupProduct (2 ^ j + a) (2 ^ j + (k - a))
                  (S.sq a (2 ^ j) (cupPowOdd u (2 ^ j)))
                  (S.sq (k - a) (2 ^ j) (cupPowOdd u (2 ^ j))))
            else 0) =
          if h0 : a = 0 ∧ k = 0 then
            cohomologyCast (by omega : 2 ^ (j + 1) = 2 ^ (j + 1) + k) (cupPowOdd u (2 ^ (j + 1)))
          else if h1 : (a = 0 ∨ a = 2 ^ j) ∧ k = 2 ^ j then
            cohomologyCast (by omega : 2 ^ j + 2 ^ (j + 1) = 2 ^ (j + 1) + k)
              (cupPowOdd u (2 ^ j + 2 ^ (j + 1)))
          else if h2 : a = 2 ^ j ∧ k = 2 ^ (j + 1) then
            cohomologyCast (by omega : 2 ^ (j + 2) = 2 ^ (j + 1) + k) (cupPowOdd u (2 ^ (j + 2)))
          else 0 := by
        intro a ha
        have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        simp only [hak, ↓reduceDIte, cohomologyCast_trans']
        rw [sq_cupPowOdd_pow_two S hS u j a, sq_cupPowOdd_pow_two S hS u j (k - a)]
        by_cases ha0 : a = 0
        · subst ha0; simp only [↓reduceDIte, Nat.sub_zero]
          by_cases hk0 : k = 0
          · subst hk0
            simp only [and_self, ↓reduceDIte, cupProduct_cast_left, cupProduct_cast_right,
              cohomologyCast_trans', cupPowOdd_add]
            rw [← cupPowOdd_cast u (by omega : 2 ^ j + 2 ^ j = 2 ^ (j + 1)), cohomologyCast_trans']
          · by_cases hk1 : k = 2 ^ j
            · subst hk1
              simp only [show ¬ (2 ^ j = 0) by omega, ↓reduceDIte, true_or, and_self,
                and_false, cupProduct_cast_left, cupProduct_cast_right, cohomologyCast_trans',
                cupPowOdd_add]
            · simp only [hk0, hk1, ↓reduceDIte, map_zero, cohomologyCast_zero, and_false,
                show ¬ (0 = 2 ^ j) by omega, false_and]
        · by_cases ha1 : a = 2 ^ j
          · subst ha1; simp only [ha0, ↓reduceDIte]
            by_cases hka0 : k - 2 ^ j = 0
            · have hk1 : k = 2 ^ j := by omega
              subst hk1
              simp only [hka0, ↓reduceDIte, show ¬ (2 ^ j = 0) by omega, false_and,
                or_true, and_self, cupProduct_cast_left, cupProduct_cast_right,
                cohomologyCast_trans', cupPowOdd_add]
              rw [← cupPowOdd_cast u (by omega : 2 ^ j + 2 ^ (j + 1) = 2 ^ (j + 1) + 2 ^ j),
                cohomologyCast_trans']
            · by_cases hka1 : k - 2 ^ j = 2 ^ j
              · have hk2 : k = 2 ^ (j + 1) := by omega
                subst hk2
                simp only [hka0, hka1, ↓reduceDIte, show ¬ (2 ^ j = 0) by omega, false_and,
                  show ¬ (2 ^ (j + 1) = 2 ^ j) by omega, and_false, and_self,
                  cupProduct_cast_left, cupProduct_cast_right, cohomologyCast_trans', cupPowOdd_add]
                rw [← cupPowOdd_cast u (by omega : 2 ^ (j + 2) = 2 ^ (j + 1) + 2 ^ (j + 1)),
                  cohomologyCast_trans']
              · simp only [hka0, hka1, ↓reduceDIte, map_zero, cohomologyCast_zero,
                  show ¬ (2 ^ j = 0) by omega, false_and, show ¬ (k = 2 ^ j) by omega,
                  show ¬ (k = 2 ^ (j + 1)) by omega, and_false]
          · simp only [ha0, ha1, ↓reduceDIte, map_zero, LinearMap.zero_apply, cohomologyCast_zero,
              false_and, or_self]
      rw [Finset.sum_congr rfl hterm]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceDIte, and_true, show ¬ (0 = 2 ^ j) by omega, and_false,
          show ¬ (0 = 2 ^ (j + 1)) by omega]
        simp
      · by_cases hk1 : k = 2 ^ j
        · subst hk1
          simp only [show ¬ (2 ^ j = 0) by omega, show ¬ (2 ^ j = 2 ^ (j + 1)) by omega,
            ↓reduceDIte, and_false, and_true]
          rw [← Finset.sum_subset (s₁ := {0, 2 ^ j}) (by
            intro a ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            exact Finset.mem_range.mpr (by rcases ha with rfl | rfl <;> omega))]
          · rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ 2 ^ j)]
            simp only [true_or, or_true, ↓reduceDIte]
            exact add_self_eq_zero_zmod2 _
          · intro a _ hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            simp [hnot.1, hnot.2]
        · by_cases hk2 : k = 2 ^ (j + 1)
          · subst hk2
            simp only [show ¬ (2 ^ (j + 1) = 0) by omega, ↓reduceDIte, and_false,
              show ¬ (2 ^ (j + 1) = 2 ^ j) by omega, and_true]
            rw [Finset.sum_eq_single (2 ^ j)]
            · simp
            · intro a _ hne; simp [hne]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · simp only [hk0, hk1, hk2, ↓reduceDIte, and_false, Finset.sum_const_zero]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.SqCupPow
