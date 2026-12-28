import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Basic
import HopfInvariantOne.Specs.SteenrodSquares
import HopfInvariantOne.Impl.Cohomology.Main

/-!
# Adem's Vanishing Theorem for `n ≠ 2^r` on Two-Cell Complexes (`M4E`)

Proves J. F. Adams, *On the non-existence of elements of Hopf invariant one*,
Ann. of Math. 72 (1960), §1.2 (pp. 21–22): for any family `S` of Steenrod squares
satisfying `SteenrodSquaresAxioms S`, any `n ≥ 1` that is not a power of `2`, any
`m ≥ 1`, any `f : C(Sphere (m + n - 1), Sphere m)`, and any
`u : SingCohomology (MappingCone f) m`, we have `S.sq n m u = 0`.
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.AdemNotPowTwo

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Impl.Cohomology.Main

private lemma zmod2_add_self (x : Polynomial (ZMod 2)) : x + x = 0 := by
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h _

private lemma X_add_one_pow_two_pow (i : ℕ) :
    (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ i) = Polynomial.X ^ (2 ^ i) + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, pow_two]
    let q : Polynomial (ZMod 2) := Polynomial.X ^ (2 ^ i)
    have h1 : (q + 1) * (q + 1) = q * q + (q + q) + 1 := by ring
    change (q + 1) * (q + 1) = Polynomial.X ^ (2 ^ i * 2) + 1
    rw [h1, zmod2_add_self q, add_zero]
    dsimp only [q]
    rw [← pow_add, mul_two]

private lemma choose_two_pow_cast_zmod2 {i k : ℕ} (hk0 : 0 < k) (hki : k < 2 ^ i) :
    (Nat.choose (2 ^ i) k : ZMod 2) = 0 := by
  have hcoeff := congrArg (fun p : Polynomial (ZMod 2) => p.coeff k) (X_add_one_pow_two_pow i)
  dsimp only at hcoeff
  rw [Polynomial.coeff_X_add_one_pow] at hcoeff
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one] at hcoeff
  have h1 : k ≠ 2 ^ i := Nat.ne_of_lt hki
  have h2 : k ≠ 0 := Nat.ne_of_gt hk0
  simp [h1, h2, h2.symm] at hcoeff
  exact hcoeff

private lemma choose_two_pow_sub_one_cast_zmod2 {i a : ℕ} (ha : a < 2 ^ i) :
    (Nat.choose (2 ^ i - 1) a : ZMod 2) = 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have ha_lt : a < 2 ^ i := Nat.lt_of_succ_lt ha
    have hprev : (Nat.choose (2 ^ i - 1) a : ZMod 2) = 1 := ih ha_lt
    have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hpascal : Nat.choose (2 ^ i) (a + 1) =
        Nat.choose (2 ^ i - 1) a + Nat.choose (2 ^ i - 1) (a + 1) := by
      have h : Nat.choose (2 ^ i - 1 + 1) (a + 1) =
          Nat.choose (2 ^ i - 1) a + Nat.choose (2 ^ i - 1) (a + 1) :=
        Nat.choose_succ_succ (2 ^ i - 1) a
      rwa [Nat.sub_add_cancel hpos] at h
    have hzero : (Nat.choose (2 ^ i) (a + 1) : ZMod 2) = 0 :=
      choose_two_pow_cast_zmod2 (Nat.succ_pos a) ha
    rw [hpascal, Nat.cast_add, hprev] at hzero
    have h1 : (Nat.choose (2 ^ i - 1) (a + 1) : ZMod 2) = -1 := eq_neg_of_add_eq_zero_right hzero
    simpa using h1

private lemma cohomologyCast_rfl {X : Type} [TopologicalSpace X] {n : ℕ}
    (x : SingCohomology X n) : cohomologyCast rfl x = x := rfl

private lemma sq_cast_deg (S : SteenrodSquareOperations) {X : Type} [TopologicalSpace X]
    {k k' m : ℕ} (h : k = k') (u : SingCohomology X m) :
    cohomologyCast (congrArg (m + ·) h) (S.sq k m u) = S.sq k' m u := by
  subst h; rfl

/-- Adem's vanishing theorem for `n ≠ 2^r` on two-cell complexes (Adams 1960, §1.2, pp. 21–22). -/
theorem adem_notPowTwo
    (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S) :
    AdemNotPowTwo S := by
  intro n hn hpow m hm f u
  have hn2 : 2 ≤ n := by
    have hne1 : n ≠ 1 := by simpa using hpow 0
    have hne2 : n ≠ 2 := by simpa using hpow 1
    omega
  let i := Nat.log 2 n
  have hle : 2 ^ i ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt_succ : n < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hlt : 2 ^ i < n := lt_of_le_of_ne hle (Ne.symm (hpow i))
  let b := 2 ^ i
  let a := n - 2 ^ i
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := Nat.two_pow_pos i
  have hab_eq : a + b = n := by omega
  have ha_lt_b : a < b := by
    have h2 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
    omega
  have ha_lt_2b : a < 2 * b := by omega
  have hsub_inter : ∀ d : ℕ, 0 < d → d < n →
      Subsingleton (SingCohomology (MappingCone f) (m + d)) := by
    intro d hd0 hdn
    exact (two_cell_mappingCone_cohomology m n hm hn2 f (m + d)).2
      (by omega) (by omega) (by omega)
  have hadem := hS.sq_adem ha_pos ha_lt_2b m u
  have hlhs : S.sq a (m + b) (S.sq b m u) = 0 := by
    have hsub : Subsingleton (SingCohomology (MappingCone f) (m + b)) :=
      hsub_inter b hb_pos (by omega)
    have hbu : S.sq b m u = 0 := Subsingleton.elim _ 0
    rw [hbu, map_zero]
  rw [hlhs, Finset.sum_range_succ'] at hadem
  have htail :
      (∑ k ∈ Finset.range (a / 2),
        if hc : k + 1 ≤ a / 2 then
          ((Nat.choose (b - (k + 1) - 1) (a - 2 * (k + 1)) : ℕ) : ZMod 2) •
            cohomologyCast (by omega : (m + (k + 1)) + (a + b - (k + 1)) = (m + b) + a)
              (S.sq (a + b - (k + 1)) (m + (k + 1)) (S.sq (k + 1) m u))
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    split_ifs with hc
    · have hsub : Subsingleton (SingCohomology (MappingCone f) (m + (k + 1))) :=
        hsub_inter (k + 1) (Nat.succ_pos k) (by omega)
      have hku : S.sq (k + 1) m u = 0 := Subsingleton.elim _ 0
      rw [hku, map_zero, map_zero, smul_zero]
    · rfl
  rw [htail, zero_add] at hadem
  have h0le : (0 : ℕ) ≤ a / 2 := Nat.zero_le _
  simp only [h0le, dite_true, Nat.sub_zero, Nat.mul_zero] at hadem
  have hcoeff : (Nat.choose (b - 1) a : ZMod 2) = 1 :=
    choose_two_pow_sub_one_cast_zmod2 ha_lt_b
  have hsq0 : S.sq 0 m u = u := by
    rw [hS.sq_zero m u]
    rfl
  rw [hcoeff, one_smul, hsq0] at hadem
  have hzero : S.sq (a + b) m u = 0 := by
    apply (cohomologyCast (by omega : (m + 0) + (a + b) = (m + b) + a)).injective
    rw [map_zero]
    exact hadem.symm
  rw [← sq_cast_deg S hab_eq u, hzero, map_zero]

end HopfInvariantOne.Impl.SteenrodSquares.AdemNotPowTwo
