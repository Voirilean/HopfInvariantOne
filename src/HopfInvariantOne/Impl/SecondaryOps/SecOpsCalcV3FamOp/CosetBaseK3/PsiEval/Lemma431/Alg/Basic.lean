import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431Split
import HopfInvariantOne.Impl.SteenrodMilnor.Main

/-!
# Algebraic decomposition for Adams §4.3 Lemma 4.3.1 (`M10M_SQFAM_COSET_BASE_K3_PSI_L431_ALG`)

Proves `Lemma431AlgDecomp`: for any minimal cycle `z ∈ C₁` of internal degree `5` supported in
`r ≤ 2` with `z 2 = Sq^1`, we have `z 0 = Sq^4 + c₀ • (Sq^3 Sq^1)` for some `c₀ ∈ ℤ₂`, and there
exist `b₀ ∈ A_9`, `b₁ ∈ A_7`, `b₂ ∈ A_1` such that
`rho42 z i = Sq^6 * psiZ i + b₀ * psiCycle0 i + b₁ * psiCycle1 i + b₂ * psiCycle2 i`
for all `i : Fin 3`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Alg.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431Split

private abbrev Sq := HopfInvariantOne.Specs.SteenrodAlgebra.sq

/-! ### Explicit Adem relations -/

private lemma sq_one_mul_sq_one : Sq 1 * Sq 1 = 0 := by
  have h := sq_adem (a := 1) (b := 1) (by decide) (by decide)
  simp [Sq, Finset.sum_range_succ] at h ⊢
  exact h

private lemma sq_one_mul_sq_two : Sq 1 * Sq 2 = Sq 3 := by
  have h := sq_adem (a := 1) (b := 2) (by decide) (by decide)
  simp [Sq, Finset.sum_range_succ, sq_zero] at h ⊢
  exact h

private lemma zmod2_2 : (2 : ZMod 2) = 0 := by decide
private lemma zmod2_3 : (3 : ZMod 2) = 1 := by decide
private lemma zmod2_4 : (4 : ZMod 2) = 0 := by decide
private lemma zmod2_5 : (5 : ZMod 2) = 1 := by decide
private lemma zmod2_6 : (6 : ZMod 2) = 0 := by decide

private lemma sq_one_mul_sq_four : Sq 1 * Sq 4 = Sq 5 := by
  have h := sq_adem (a := 1) (b := 4) (by decide) (by decide)
  simp [Sq, Finset.sum_range_succ, sq_zero, zmod2_3] at h ⊢
  exact h

private lemma sq_one_mul_sq_five : Sq 1 * Sq 5 = 0 := by
  have h := sq_adem (a := 1) (b := 5) (by decide) (by decide)
  simp [Sq, Finset.sum_range_succ, sq_zero, zmod2_4] at h ⊢
  exact h

private lemma sq_one_mul_sq_six : Sq 1 * Sq 6 = Sq 7 := by
  have h := sq_adem (a := 1) (b := 6) (by decide) (by decide)
  simp [Sq, Finset.sum_range_succ, sq_zero, zmod2_5] at h ⊢
  exact h

private lemma sq_one_mul_sq_seven : Sq 1 * Sq 7 = 0 := by
  have h := sq_adem (a := 1) (b := 7) (by decide) (by decide)
  simp [Sq, Finset.sum_range_succ, sq_zero, zmod2_6] at h ⊢
  exact h

private lemma sq_two_mul_sq_three : Sq 2 * Sq 3 = Sq 5 + Sq 4 * Sq 1 := by
  have h := sq_adem (a := 2) (b := 3) (by decide) (by decide)
  simp [Sq, Finset.sum_range_succ, sq_zero] at h ⊢
  exact h

private lemma sq_two_mul_sq_five : Sq 2 * Sq 5 = Sq 6 * Sq 1 := by
  have h := sq_adem (a := 2) (b := 5) (by decide) (by decide)
  have hc0 : (Nat.choose 4 2 : ZMod 2) = 0 := by decide
  have hc1 : (Nat.choose 3 0 : ZMod 2) = 1 := by decide
  simp [Sq, Finset.sum_range_succ, sq_zero, hc0, hc1] at h ⊢
  exact h

private lemma sq_three_mul_sq_two : Sq 3 * Sq 2 = 0 := by
  have h := sq_adem (a := 3) (b := 2) (by decide) (by decide)
  have hc0 : Nat.choose 1 3 = 0 := by decide
  simp [Sq, Finset.sum_range_succ, sq_zero, hc0] at h ⊢
  exact h

private lemma sq_three_mul_sq_four : Sq 3 * Sq 4 = Sq 7 := by
  have h := sq_adem (a := 3) (b := 4) (by decide) (by decide)
  simp [Sq, Finset.sum_range_succ, sq_zero, zmod2_2] at h ⊢
  exact h

private lemma sq_three_mul_sq_five : Sq 3 * Sq 5 = Sq 7 * Sq 1 := by
  have h := sq_adem (a := 3) (b := 5) (by decide) (by decide)
  simp [Sq, Finset.sum_range_succ, sq_zero, zmod2_3, zmod2_4] at h ⊢
  exact h

private lemma sq_three_mul_sq_seven : Sq 3 * Sq 7 = Sq 9 * Sq 1 := by
  have h := sq_adem (a := 3) (b := 7) (by decide) (by decide)
  have hc0 : (Nat.choose 6 3 : ZMod 2) = 0 := by decide
  simp [Sq, Finset.sum_range_succ, sq_zero, hc0, zmod2_5] at h ⊢
  exact h

private lemma sq_four_mul_sq_four : Sq 4 * Sq 4 = Sq 7 * Sq 1 + Sq 6 * Sq 2 := by
  have h := sq_adem (a := 4) (b := 4) (by decide) (by decide)
  have hc0 : (Nat.choose 3 4 : ZMod 2) = 0 := by decide
  have hc1 : (Nat.choose 2 2 : ZMod 2) = 1 := by decide
  have hc2 : (Nat.choose 1 0 : ZMod 2) = 1 := by decide
  simp [Sq, Finset.sum_range_succ, sq_zero, hc0, hc1, hc2] at h ⊢
  exact h

private lemma sq_six_mul_sq_four : Sq 6 * Sq 4 = Sq 7 * Sq 3 := by
  have h := sq_adem (a := 6) (b := 4) (by decide) (by decide)
  have hc0 : (Nat.choose 3 6 : ZMod 2) = 0 := by decide
  have hc1 : (Nat.choose 2 4 : ZMod 2) = 0 := by decide
  have hc2 : (Nat.choose 1 2 : ZMod 2) = 0 := by decide
  have hc3 : (Nat.choose 0 0 : ZMod 2) = 1 := by decide
  simp [Sq, Finset.sum_range_succ, sq_zero, hc0, hc1, hc2, hc3] at h ⊢
  exact h

/-! ### Classification of `A_3` and `A_4` -/

private lemma admissible_head_pos : ∀ {I : List ℕ} {a : ℕ}, IsAdmissible (a :: I) → 0 < a := by
  intro I
  induction I with
  | nil =>
    intro a h
    exact h
  | cons b t ih =>
    intro a h
    have hb : 0 < b := ih h.2
    have hab : a ≥ 2 * b := h.1
    omega

private lemma admissible_deg3 {I : List ℕ} (hadm : IsAdmissible I) (hsum : I.sum = 3) :
    I = [3] ∨ I = [2, 1] := by
  match I with
  | [] => simp at hsum
  | [a] =>
    simp at hsum
    left; subst hsum; rfl
  | [a, b] =>
    have hb : 0 < b := hadm.2
    have hab : a ≥ 2 * b := hadm.1
    simp at hsum
    have : a = 2 ∧ b = 1 := by omega
    right; rw [this.1, this.2]
  | a :: b :: c :: rest =>
    have hc : 0 < c := admissible_head_pos hadm.2.2
    have hbc : b ≥ 2 * c := hadm.2.1
    have hab : a ≥ 2 * b := hadm.1
    simp at hsum
    omega

private lemma admissible_deg4 {I : List ℕ} (hadm : IsAdmissible I) (hsum : I.sum = 4) :
    I = [4] ∨ I = [3, 1] := by
  match I with
  | [] => simp at hsum
  | [a] =>
    simp at hsum
    left; subst hsum; rfl
  | [a, b] =>
    have hb : 0 < b := hadm.2
    have hab : a ≥ 2 * b := hadm.1
    simp at hsum
    have : a = 3 ∧ b = 1 := by omega
    right; rw [this.1, this.2]
  | a :: b :: c :: rest =>
    have hc : 0 < c := admissible_head_pos hadm.2.2
    have hbc : b ≥ 2 * c := hadm.2.1
    have hab : a ≥ 2 * b := hadm.1
    simp at hsum
    omega

private lemma mem_span_two_of_admissible {n : ℕ} {u v x : SteenrodAlgebra}
    (hx : x ∈ steenrodDegreePiece n)
    (hclass : ∀ I : AdmissibleSeq n, sqMonomial I.1 = u ∨ sqMonomial I.1 = v) :
    ∃ a b : ZMod 2, x = a • u + b • v := by
  have hspan := HopfInvariantOne.Impl.SteenrodMilnor.Main.steenrod_admissible_span n
  have hmem_top : (⟨x, hx⟩ : steenrodDegreePiece n) ∈
      Submodule.span (ZMod 2)
        (Set.range (fun I : AdmissibleSeq n =>
          (⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩ : steenrodDegreePiece n))) := by
    rw [hspan]; trivial
  have hmem_map : x ∈ Submodule.span (ZMod 2) ({u, v} : Set SteenrodAlgebra) := by
    have h1 : x ∈ Submodule.map (steenrodDegreePiece n).subtype
        (Submodule.span (ZMod 2)
          (Set.range (fun I : AdmissibleSeq n =>
            (⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩ :
              steenrodDegreePiece n)))) :=
      Submodule.mem_map_of_mem hmem_top
    rw [Submodule.map_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro y ⟨_, ⟨I, rfl⟩, rfl⟩
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hclass I
  rw [Submodule.mem_span_pair] at hmem_map
  rcases hmem_map with ⟨a, b, hab⟩
  exact ⟨a, b, hab.symm⟩

private lemma deg3_decomp {x : SteenrodAlgebra} (hx : x ∈ steenrodDegreePiece 3) :
    ∃ c₁ a₁ : ZMod 2, x = c₁ • Sq 3 + a₁ • (Sq 2 * Sq 1) := by
  refine mem_span_two_of_admissible hx (fun I => ?_)
  rcases admissible_deg3 I.2.1 I.2.2 with h | h
  · left; simp [h, sqMonomial, Sq]
  · right; simp [h, sqMonomial, Sq]

private lemma deg4_decomp {x : SteenrodAlgebra} (hx : x ∈ steenrodDegreePiece 4) :
    ∃ a₀ c₀ : ZMod 2, x = a₀ • Sq 4 + c₀ • (Sq 3 * Sq 1) := by
  refine mem_span_two_of_admissible hx (fun I => ?_)
  rcases admissible_deg4 I.2.1 I.2.2 with h | h
  · left; simp [h, sqMonomial, Sq]
  · right; simp [h, sqMonomial, Sq]

/-! ### Cycle equation and main theorem -/

private lemma d1Free_eq_three_terms (z : ℕ →₀ SteenrodAlgebra) (hsupp : ∀ r : ℕ, 2 < r → z r = 0) :
    d1Free z = z 0 * Sq 1 + z 1 * Sq 2 + z 2 * Sq 4 := by
  have hsub : z.support ⊆ ({0, 1, 2} : Finset ℕ) := by
    intro r hr
    rw [Finsupp.mem_support_iff] at hr
    by_contra hnot
    have hgt : 2 < r := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      omega
    exact hr (hsupp r hgt)
  change Finsupp.sum z (fun r a => a * Sq (2 ^ r)) = _
  rw [Finsupp.sum_of_support_subset z hsub (fun r a => a * Sq (2 ^ r)) (by intro r _; simp)]
  simp [Finset.sum_insert, Finset.sum_singleton, add_assoc]

private lemma linindep_deg5_two {u v : ZMod 2}
    (h : u • Sq 5 + v • (Sq 4 * Sq 1) = 0) : u = 0 ∧ v = 0 := by
  let I5 : AdmissibleSeq 5 := ⟨[5], by simp [IsAdmissible], by simp⟩
  let I41 : AdmissibleSeq 5 := ⟨[4, 1], by simp [IsAdmissible], by simp⟩
  have hne : I5 ≠ I41 := by
    intro heq
    have hval := congrArg Subtype.val heq
    simp [I5, I41] at hval
  have hli := HopfInvariantOne.Impl.SteenrodMilnor.Main.steenrod_admissible_linearIndependent 5
  rw [linearIndependent_iff'] at hli
  let s : Finset (AdmissibleSeq 5) := {I5, I41}
  let g : AdmissibleSeq 5 → ZMod 2 := fun I => if I = I5 then u else v
  have hsum : ∑ I ∈ s, g I •
      (⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩ : steenrodDegreePiece 5) = 0 := by
    apply Subtype.ext
    simp only [s, Finset.sum_pair hne, g, ite_true, ite_false, if_neg hne.symm,
      Submodule.coe_add, SetLike.val_smul, ZeroMemClass.coe_zero]
    simpa [I5, I41, sqMonomial, Sq] using h
  have hall := hli s g hsum
  have hu : g I5 = 0 := hall I5 (by simp [s])
  have hv : g I41 = 0 := hall I41 (by simp [s])
  simp only [g, ite_true, if_neg hne.symm] at hu hv
  exact ⟨hu, hv⟩

/-- Proof of `Lemma431AlgDecomp` (Adams §4.3 Lemma 4.3.1 algebraic decomposition). -/
theorem lemma431AlgDecomp : Lemma431AlgDecomp := by
  intro z hdeg hsupp hcyc hz2
  have hz0_deg : z 0 ∈ steenrodDegreePiece 4 := by
    simpa using (hdeg 0).2
  have hz1_deg : z 1 ∈ steenrodDegreePiece 3 := by
    simpa using (hdeg 1).2
  rcases deg4_decomp hz0_deg with ⟨a₀, c₀, hz0⟩
  rcases deg3_decomp hz1_deg with ⟨c₁, a₁, hz1⟩
  have hd1 : d1Free z = 0 := hcyc.1
  rw [d1Free_eq_three_terms z hsupp, hz0, hz1, hz2] at hd1
  have hcomb : (a₁ + 1) • Sq 5 + (a₀ + a₁) • (Sq 4 * Sq 1) = 0 := by
    have hcalc :
        (a₀ • Sq 4 + c₀ • (Sq 3 * Sq 1)) * Sq 1 +
          (c₁ • Sq 3 + a₁ • (Sq 2 * Sq 1)) * Sq 2 + Sq 1 * Sq 4 =
        (a₁ + 1) • Sq 5 + (a₀ + a₁) • (Sq 4 * Sq 1) := by
      simp only [add_mul, smul_mul_assoc, mul_assoc, sq_one_mul_sq_one, mul_zero, smul_zero,
        add_zero, sq_three_mul_sq_two, zero_add, sq_one_mul_sq_two, sq_two_mul_sq_three,
        smul_add, sq_one_mul_sq_four, add_smul, one_smul]
      abel
    rw [← hcalc]
    exact hd1
  rcases linindep_deg5_two hcomb with ⟨ha1_eq, ha0_eq⟩
  have ha1 : a₁ = 1 := by
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a₁ with rfl | rfl
    · exact absurd ha1_eq (by decide)
    · rfl
  have ha0 : a₀ = 1 := by
    subst ha1
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a₀ with rfl | rfl
    · exact absurd ha0_eq (by decide)
    · rfl
  subst ha0
  subst ha1
  simp only [one_smul] at hz0 hz1
  refine ⟨c₀, hz0, c₁ • Sq 9, (1 + c₀ + c₁) • Sq 7, c₁ • Sq 1,
    Submodule.smul_mem _ _ (sq_mem_degreePiece 9),
    Submodule.smul_mem _ _ (sq_mem_degreePiece 7),
    Submodule.smul_mem _ _ (sq_mem_degreePiece 1), ?_⟩
  intro i
  fin_cases i
  · -- i = 0
    simp only [rho42, psiZ, psiCycle0, psiCycle1, psiCycle2, Fin.zero_eta, Fin.val_zero,
      mul_zero, add_zero]
    rw [hz1, hz2]
    change (c₁ • Sq 3 + Sq 2 * Sq 1) * Sq 7 + Sq 1 * (Sq 6 * Sq 3) =
      Sq 6 * Sq 4 + (c₁ • Sq 9) * Sq 1
    simp only [add_mul, smul_mul_assoc, mul_assoc, sq_one_mul_sq_seven, mul_zero, add_zero,
      sq_three_mul_sq_seven, sq_six_mul_sq_four]
    rw [← mul_assoc (Sq 1) (Sq 6) (Sq 3), sq_one_mul_sq_six, add_comm]
  · -- i = 1
    simp only [rho42, psiZ, psiCycle0, psiCycle1, psiCycle2, Fin.mk_one, Fin.val_one,
      mul_zero, add_zero]
    rw [hz0, hz1, hz2]
    change (Sq 4 + c₀ • (Sq 3 * Sq 1)) * Sq 4 + (c₁ • Sq 3 + Sq 2 * Sq 1) * Sq 5 + Sq 1 * Sq 7 =
      Sq 6 * Sq 2 + ((1 + c₀ + c₁) • Sq 7) * Sq 1 + (c₁ • Sq 1) * Sq 7
    simp only [add_mul, smul_mul_assoc, mul_assoc, sq_one_mul_sq_four, sq_three_mul_sq_five,
      sq_one_mul_sq_five, sq_one_mul_sq_seven, mul_zero, smul_zero, add_zero,
      sq_four_mul_sq_four, add_smul, one_smul]
    abel
  · -- i = 2
    simp only [rho42, psiZ, psiCycle0, psiCycle1, psiCycle2, Fin.reduceFinMk, Fin.val_two,
      mul_zero, add_zero]
    rw [hz1]
    change (c₁ • Sq 3 + Sq 2 * Sq 1) * Sq 4 = Sq 6 * Sq 1 + (c₁ • Sq 1) * Sq 6
    simp only [add_mul, smul_mul_assoc, mul_assoc, sq_three_mul_sq_four, sq_one_mul_sq_four,
      sq_two_mul_sq_five, sq_one_mul_sq_six]
    rw [add_comm]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Alg.Basic
