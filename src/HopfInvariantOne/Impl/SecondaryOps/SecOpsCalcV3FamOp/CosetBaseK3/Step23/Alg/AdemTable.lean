import HopfInvariantOne.Specs.SteenrodAlgebra
import Mathlib.Tactic.Module

/-!
# Adem relation table for `Step23AlgDecomp`

Characteristic-2 helpers, degree-piece multiplication, and all concrete Adem relations
`Sq a * Sq b = ...` used in the kernel classification and 8-cycle decomposition of
`Step23AlgDecomp` (`M10M_SQFAM_COSET_BASE_K3_STEP23_ALG`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.AdemTable

open HopfInvariantOne.Specs.SteenrodAlgebra

/-- Unambiguous abbreviation for the Steenrod square generator `Sq k ∈ A`. -/
abbrev Sq (k : ℕ) : SteenrodAlgebra := Specs.SteenrodAlgebra.sq k

lemma steenrod_add_self (x : SteenrodAlgebra) : x + x = 0 := by
  have h : x + x = ((1 : ZMod 2) + (1 : ZMod 2)) • x := by
    rw [add_smul, one_smul]
  rw [h, show (1 : ZMod 2) + 1 = 0 from rfl, zero_smul]

lemma steenrod_eq_of_add_eq_zero {x y : SteenrodAlgebra} (h : x + y = 0) : x = y := by
  have h1 := congrArg (· + y) h
  simpa [add_assoc, steenrod_add_self] using h1

lemma mul_mem_degreePiece {d₁ d₂ : ℕ} {x y : SteenrodAlgebra}
    (hx : x ∈ steenrodDegreePiece d₁) (hy : y ∈ steenrodDegreePiece d₂) :
    x * y ∈ steenrodDegreePiece (d₁ + d₂) := by
  refine Submodule.span_induction
    (p := fun a _ => a * y ∈ steenrodDegreePiece (d₁ + d₂)) ?_ ?_ ?_ ?_ hx
  · rintro a ⟨I, rfl, rfl⟩
    refine Submodule.span_induction
      (p := fun b _ => sqMonomial I * b ∈ steenrodDegreePiece (I.sum + d₂)) ?_ ?_ ?_ ?_ hy
    · rintro b ⟨J, rfl, rfl⟩
      have h : sqMonomial I * sqMonomial J = sqMonomial (I ++ J) := by
        simp [sqMonomial, List.map_append, List.prod_append]
      rw [h]
      exact Submodule.subset_span ⟨I ++ J, List.sum_append, rfl⟩
    · simp
    · intro b₁ b₂ _ _ ih₁ ih₂; rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    · intro c b _ ih; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  · simp
  · intro a₁ a₂ _ _ ih₁ ih₂; rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  · intro c a _ ih; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

lemma zmod2_smul_eq (n : ℕ) (x : SteenrodAlgebra) :
    (n : ZMod 2) • x = if n % 2 = 0 then 0 else x := by
  have h : (n : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) := (ZMod.natCast_mod n 2).symm
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm]

lemma sq_one_mul_even (k : ℕ) (hk : 0 < k) : Sq 1 * Sq (2 * k) = Sq (2 * k + 1) := by
  have h := sq_adem (a := 1) (b := 2 * k) (by omega) (by omega)
  change Sq 1 * Sq (2 * k) = _ at h
  have hr : 1 / 2 + 1 = 1 := rfl
  rw [hr, Finset.sum_range_one] at h
  simp only [Nat.sub_zero, Nat.mul_zero, Nat.choose_one_right, sq_zero, mul_one,
    zmod2_smul_eq] at h
  have hodd : ¬ (2 * k - 1) % 2 = 0 := by omega
  rw [if_neg hodd, add_comm 1 (2 * k)] at h
  exact h

lemma sq_one_mul_odd (k : ℕ) : Sq 1 * Sq (2 * k + 1) = 0 := by
  have h := sq_adem (a := 1) (b := 2 * k + 1) (by omega) (by omega)
  change Sq 1 * Sq (2 * k + 1) = _ at h
  have hr : 1 / 2 + 1 = 1 := rfl
  rw [hr, Finset.sum_range_one] at h
  simp only [Nat.sub_zero, Nat.mul_zero, Nat.add_sub_cancel, Nat.choose_one_right,
    sq_zero, mul_one, zmod2_smul_eq] at h
  have heven : (2 * k) % 2 = 0 := by omega
  rw [if_pos heven] at h
  exact h

local macro "adem_tac" : tactic =>
  `(tactic| (
    dsimp only [Sq]
    rw [sq_adem (by omega) (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
      sq_zero, mul_one, zmod2_smul_eq]
    norm_num [Nat.choose]
    try module))

lemma adem_2_2 : Sq 2 * Sq 2 = Sq 3 * Sq 1 := by adem_tac
lemma adem_2_3 : Sq 2 * Sq 3 = Sq 5 + Sq 4 * Sq 1 := by adem_tac
lemma adem_2_4 : Sq 2 * Sq 4 = Sq 6 + Sq 5 * Sq 1 := by adem_tac
lemma adem_2_5 : Sq 2 * Sq 5 = Sq 6 * Sq 1 := by adem_tac
lemma adem_2_7 : Sq 2 * Sq 7 = Sq 9 + Sq 8 * Sq 1 := by adem_tac
lemma adem_2_8 : Sq 2 * Sq 8 = Sq 10 + Sq 9 * Sq 1 := by adem_tac
lemma adem_2_9 : Sq 2 * Sq 9 = Sq 10 * Sq 1 := by adem_tac
lemma adem_2_10 : Sq 2 * Sq 10 = Sq 11 * Sq 1 := by adem_tac
lemma adem_3_2 : Sq 3 * Sq 2 = 0 := by adem_tac
lemma adem_3_4 : Sq 3 * Sq 4 = Sq 7 := by adem_tac
lemma adem_3_6 : Sq 3 * Sq 6 = 0 := by adem_tac
lemma adem_3_7 : Sq 3 * Sq 7 = Sq 9 * Sq 1 := by adem_tac
lemma adem_3_9 : Sq 3 * Sq 9 = Sq 11 * Sq 1 := by adem_tac
lemma adem_4_3 : Sq 4 * Sq 3 = Sq 5 * Sq 2 := by adem_tac
lemma adem_4_4 : Sq 4 * Sq 4 = Sq 7 * Sq 1 + Sq 6 * Sq 2 := by adem_tac
lemma adem_4_5 : Sq 4 * Sq 5 = Sq 9 + Sq 8 * Sq 1 + Sq 7 * Sq 2 := by adem_tac
lemma adem_4_6 : Sq 4 * Sq 6 = Sq 10 + Sq 8 * Sq 2 := by adem_tac
lemma adem_4_10 : Sq 4 * Sq 10 = Sq 12 * Sq 2 := by adem_tac
lemma adem_4_11 : Sq 4 * Sq 11 = Sq 13 * Sq 2 := by adem_tac
lemma adem_4_12 : Sq 4 * Sq 12 = Sq 15 * Sq 1 + Sq 14 * Sq 2 := by adem_tac
lemma adem_5_3 : Sq 5 * Sq 3 = 0 := by adem_tac
lemma adem_5_4 : Sq 5 * Sq 4 = Sq 7 * Sq 2 := by adem_tac
lemma adem_5_10 : Sq 5 * Sq 10 = Sq 13 * Sq 2 := by adem_tac
lemma adem_5_11 : Sq 5 * Sq 11 = 0 := by adem_tac
lemma adem_6_6 : Sq 6 * Sq 6 = Sq 11 * Sq 1 + Sq 10 * Sq 2 + Sq 9 * Sq 3 := by adem_tac
lemma adem_6_7 : Sq 6 * Sq 7 = Sq 13 + Sq 12 * Sq 1 + Sq 10 * Sq 3 := by adem_tac
lemma adem_6_8 : Sq 6 * Sq 8 = Sq 14 + Sq 13 * Sq 1 + Sq 11 * Sq 3 := by adem_tac
lemma adem_6_9 : Sq 6 * Sq 9 = Sq 14 * Sq 1 + Sq 13 * Sq 2 + Sq 12 * Sq 3 := by adem_tac
lemma adem_6_10 : Sq 6 * Sq 10 = Sq 14 * Sq 2 + Sq 13 * Sq 3 := by adem_tac
lemma adem_7_4 : Sq 7 * Sq 4 = 0 := by adem_tac
lemma adem_7_7 : Sq 7 * Sq 7 = Sq 13 * Sq 1 + Sq 11 * Sq 3 := by adem_tac
lemma adem_7_8 : Sq 7 * Sq 8 = Sq 15 := by adem_tac
lemma adem_7_9 : Sq 7 * Sq 9 = Sq 15 * Sq 1 + Sq 13 * Sq 3 := by adem_tac
lemma adem_8_5 : Sq 8 * Sq 5 = Sq 9 * Sq 4 := by adem_tac
lemma adem_8_7 : Sq 8 * Sq 7 = Sq 13 * Sq 2 + Sq 12 * Sq 3 + Sq 11 * Sq 4 := by adem_tac
lemma adem_8_8 : Sq 8 * Sq 8 = Sq 15 * Sq 1 + Sq 14 * Sq 2 + Sq 12 * Sq 4 := by adem_tac

lemma adem_1_1 : Sq 1 * Sq 1 = 0 := sq_one_mul_odd 0
lemma adem_1_2 : Sq 1 * Sq 2 = Sq 3 := sq_one_mul_even 1 (by omega)
lemma adem_1_3 : Sq 1 * Sq 3 = 0 := sq_one_mul_odd 1
lemma adem_1_4 : Sq 1 * Sq 4 = Sq 5 := sq_one_mul_even 2 (by omega)
lemma adem_1_6 : Sq 1 * Sq 6 = Sq 7 := sq_one_mul_even 3 (by omega)
lemma adem_1_7 : Sq 1 * Sq 7 = 0 := sq_one_mul_odd 3
lemma adem_1_8 : Sq 1 * Sq 8 = Sq 9 := sq_one_mul_even 4 (by omega)
lemma adem_1_9 : Sq 1 * Sq 9 = 0 := sq_one_mul_odd 4
lemma adem_1_10 : Sq 1 * Sq 10 = Sq 11 := sq_one_mul_even 5 (by omega)
lemma adem_1_11 : Sq 1 * Sq 11 = 0 := sq_one_mul_odd 5
lemma adem_1_12 : Sq 1 * Sq 12 = Sq 13 := sq_one_mul_even 6 (by omega)
lemma adem_1_13 : Sq 1 * Sq 13 = 0 := sq_one_mul_odd 6
lemma adem_1_14 : Sq 1 * Sq 14 = Sq 15 := sq_one_mul_even 7 (by omega)
lemma adem_1_15 : Sq 1 * Sq 15 = 0 := sq_one_mul_odd 7

lemma sq_mul_assoc_eq {a b : ℕ} {r : SteenrodAlgebra} (h : Sq a * Sq b = r)
    (x : SteenrodAlgebra) : Sq a * (Sq b * x) = r * x := by
  rw [← mul_assoc, h]

macro "steenrod_norm" : tactic =>
  `(tactic| (
    simp only [
      mul_add, add_mul, mul_assoc, zero_mul, mul_zero, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, smul_add,
      adem_1_1, adem_1_2, adem_1_3, adem_1_4, adem_1_6, adem_1_7, adem_1_8, adem_1_9,
      adem_1_10, adem_1_11, adem_1_12, adem_1_13, adem_1_14, adem_1_15,
      adem_2_2, adem_2_3, adem_2_4, adem_2_5, adem_2_7, adem_2_8, adem_2_9, adem_2_10,
      adem_3_2, adem_3_4, adem_3_6, adem_3_7, adem_3_9,
      adem_4_3, adem_4_4, adem_4_5, adem_4_6, adem_4_10, adem_4_11, adem_4_12,
      adem_5_3, adem_5_4, adem_5_10, adem_5_11,
      adem_6_6, adem_6_7, adem_6_8, adem_6_9, adem_6_10,
      adem_7_4, adem_7_7, adem_7_8, adem_7_9,
      adem_8_5, adem_8_7, adem_8_8,
      sq_mul_assoc_eq adem_1_1, sq_mul_assoc_eq adem_1_2, sq_mul_assoc_eq adem_1_3,
      sq_mul_assoc_eq adem_1_4, sq_mul_assoc_eq adem_1_6, sq_mul_assoc_eq adem_1_7,
      sq_mul_assoc_eq adem_1_8, sq_mul_assoc_eq adem_1_9, sq_mul_assoc_eq adem_1_10,
      sq_mul_assoc_eq adem_1_11, sq_mul_assoc_eq adem_1_12, sq_mul_assoc_eq adem_1_13,
      sq_mul_assoc_eq adem_1_14, sq_mul_assoc_eq adem_1_15,
      sq_mul_assoc_eq adem_2_2, sq_mul_assoc_eq adem_2_3, sq_mul_assoc_eq adem_2_4,
      sq_mul_assoc_eq adem_2_5, sq_mul_assoc_eq adem_2_7, sq_mul_assoc_eq adem_2_8,
      sq_mul_assoc_eq adem_2_9, sq_mul_assoc_eq adem_2_10,
      sq_mul_assoc_eq adem_3_2, sq_mul_assoc_eq adem_3_4, sq_mul_assoc_eq adem_3_6,
      sq_mul_assoc_eq adem_3_7, sq_mul_assoc_eq adem_3_9,
      sq_mul_assoc_eq adem_4_3, sq_mul_assoc_eq adem_4_4, sq_mul_assoc_eq adem_4_5,
      sq_mul_assoc_eq adem_4_6, sq_mul_assoc_eq adem_4_10, sq_mul_assoc_eq adem_4_11,
      sq_mul_assoc_eq adem_4_12,
      sq_mul_assoc_eq adem_5_3, sq_mul_assoc_eq adem_5_4, sq_mul_assoc_eq adem_5_10,
      sq_mul_assoc_eq adem_5_11,
      sq_mul_assoc_eq adem_6_6, sq_mul_assoc_eq adem_6_7, sq_mul_assoc_eq adem_6_8,
      sq_mul_assoc_eq adem_6_9, sq_mul_assoc_eq adem_6_10,
      sq_mul_assoc_eq adem_7_4, sq_mul_assoc_eq adem_7_7, sq_mul_assoc_eq adem_7_8,
      sq_mul_assoc_eq adem_7_9,
      sq_mul_assoc_eq adem_8_5, sq_mul_assoc_eq adem_8_7, sq_mul_assoc_eq adem_8_8]
    try module))

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.AdemTable
