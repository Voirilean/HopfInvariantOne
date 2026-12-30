import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSerreEMSpanSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.ActInj.SqEval
import HopfInvariantOne.Impl.SteenrodMilnor.AdmissibleSpan
import HopfInvariantOne.Impl.ProjectiveSpaces.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic

/-!
# Faithfulness of the `A_{10}`-action on `ι_{14} ∈ H^{14}(K(ℤ₂, 14); ℤ₂)`

Proves `Lemma431EMActionInj` by classifying the 6 Serre–Cartan admissible monomials of degree 10,
evaluating their left Steenrod action on `x₁ × x₂^6 × x₃^7 ∈ H^{14}((ℝP^∞)^3; ℤ₂)`, and verifying
strictly triangular linear independence at six trivariate monomial coordinates.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.ActInj.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSerreEMSpanSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.ActInj

/-! ### Classification of admissible sequences of degree 10 -/

private lemma admissible_pos : ∀ {L : List ℕ}, IsAdmissible L → ∀ x ∈ L, 1 ≤ x
  | [], _, _, h => by cases h
  | [a], hadm, x, hx => by simp at hx; subst hx; exact hadm
  | a :: b :: rest, hadm, x, hx => by
    have hb := admissible_pos hadm.2 b (by simp)
    rcases List.mem_cons.mp hx with rfl | hx'
    · have := hadm.1; omega
    · exact admissible_pos hadm.2 x hx'

private lemma admissible_deg10 :
    ∀ (I : List ℕ), IsAdmissible I → I.sum = 10 →
      I = [10] ∨ I = [9, 1] ∨ I = [8, 2] ∨ I = [7, 3] ∨ I = [7, 2, 1] ∨ I = [6, 3, 1]
  | [], _, h => by simp at h
  | [a], _, h => by simp at h; left; subst h; rfl
  | [a, b], hadm, h => by
    simp only [IsAdmissible, List.sum_cons, List.sum_nil, add_zero] at hadm h
    have hb : b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases hb with rfl | rfl | rfl
    · have ha : a = 9 := by omega
      subst ha; exact Or.inr (Or.inl rfl)
    · have ha : a = 8 := by omega
      subst ha; exact Or.inr (Or.inr (Or.inl rfl))
    · have ha : a = 7 := by omega
      subst ha; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | [a, b, c], hadm, h => by
    simp only [IsAdmissible, List.sum_cons, List.sum_nil, add_zero] at hadm h
    have hc : c = 1 := by omega
    subst hc
    have hb : b = 2 ∨ b = 3 := by omega
    rcases hb with rfl | rfl
    · have ha : a = 7 := by omega
      subst ha; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · have ha : a = 6 := by omega
      subst ha; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | a :: b :: c :: d :: rest, hadm, h => by
    have hd : 1 ≤ d := admissible_pos hadm.2.2.2 d (by simp)
    have h1 : a ≥ 2 * b := hadm.1
    have h2 : b ≥ 2 * c := hadm.2.1
    have h3 : c ≥ 2 * d := hadm.2.2.1
    simp only [List.sum_cons] at h
    omega

/-- The 6 Serre–Cartan admissible sequences of degree 10. -/
private def admList10 : Fin 6 → List ℕ
  | 0 => [10]
  | 1 => [9, 1]
  | 2 => [8, 2]
  | 3 => [7, 3]
  | 4 => [7, 2, 1]
  | 5 => [6, 3, 1]

private lemma admList10_sum (i : Fin 6) : (admList10 i).sum = 10 := by
  fin_cases i <;> decide

private def admBasis10 (i : Fin 6) : ↥(steenrodDegreePiece 10) :=
  ⟨sqMonomial (admList10 i), by rw [← admList10_sum i]; exact sqMonomial_mem_degreePiece _⟩

private lemma exists_coeff_deg10 (c : ↥(steenrodDegreePiece 10)) :
    ∃ a : Fin 6 → ZMod 2, c = ∑ i : Fin 6, a i • admBasis10 i := by
  have hmem : c ∈ (⊤ : Submodule (ZMod 2) ↥(steenrodDegreePiece 10)) := trivial
  rw [← HopfInvariantOne.Impl.SteenrodMilnor.AdmissibleSpan.steenrod_admissible_span 10] at hmem
  have hsub :
      Set.range (fun I : AdmissibleSeq 10 =>
        (⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩ : steenrodDegreePiece 10)) ⊆
        Set.range admBasis10 := by
    rintro _ ⟨I, rfl⟩
    rcases admissible_deg10 I.1 I.2.1 I.2.2 with h | h | h | h | h | h
    · exact ⟨0, Subtype.ext (by simp [admBasis10, admList10, h])⟩
    · exact ⟨1, Subtype.ext (by simp [admBasis10, admList10, h])⟩
    · exact ⟨2, Subtype.ext (by simp [admBasis10, admList10, h])⟩
    · exact ⟨3, Subtype.ext (by simp [admBasis10, admList10, h])⟩
    · exact ⟨4, Subtype.ext (by simp [admBasis10, admList10, h])⟩
    · exact ⟨5, Subtype.ext (by simp [admBasis10, admList10, h])⟩
  have hmem' := Submodule.span_mono hsub hmem
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem'
  refine ⟨f, ?_⟩
  rw [← hf, Finsupp.sum_fintype]
  intro i; simp

/-! ### Linearity of `α.act` and pullback from `K(ℤ₂, 14)` -/

private lemma act_zero_left {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) {X : Type} [TopologicalSpace X]
    (n : ℕ) (x : SingCohomology X n) :
    α.act d 0 n x = 0 := by
  have h := hα.act_add d 0 0 n x
  rw [add_zero] at h
  exact (add_left_eq_self.mp h.symm)

private lemma act_smul_left {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) (r : ZMod 2) (a : ↥(steenrodDegreePiece d))
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    α.act d (r • a) n x = r • α.act d a n x := by
  fin_cases r
  · simp [act_zero_left hα]
  · simp

private lemma act_sum_left {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {ι : Type*} (s : Finset ι) (d : ℕ)
    (f : ι → ↥(steenrodDegreePiece d)) {X : Type} [TopologicalSpace X]
    (n : ℕ) (x : SingCohomology X n) :
    α.act d (∑ i ∈ s, f i) n x = ∑ i ∈ s, α.act d (f i) n x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act_zero_left hα]
  | insert ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hα.act_add, ih]

private lemma eval3_sum (RP : RealProjectiveSpaceData) (n : ℕ)
    {ι : Type*} (s : Finset ι) (P : ι → ℕ → ℕ → ZMod 2) :
    (∑ i ∈ s, eval3 RP n (P i)) = eval3 RP n (fun a b => ∑ i ∈ s, P i a b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval3_zero]
  | insert ha ih =>
    simp only [Finset.sum_insert ha]
    rw [ih, ← eval3_add]

private lemma act_eq_zero_of_act_fund {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (ι : EMFundClasses)
    (c : ↥(steenrodDegreePiece 10)) (hc : α.act 10 c 14 (ι.ι 14) = 0)
    {X : Type} [TopologicalSpace X] (u : SingCohomology X 14) :
    α.act 10 c 14 u = 0 := by
  obtain ⟨φ, hφ⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm.2
      14 (by omega) u
  have hpull : cohomologyMap (geomRealMap φ) 14 (ι.ι 14) =
      cohomologyMap (geomRealCounit X) 14 u := by
    apply (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
      (singSimpSet X) 14).1
    rw [geomRealUnitCohom_counit, geomRealUnitCohom_natural, ι.hι 14, hφ]
  have h0 : cohomologyMap (geomRealCounit X) (14 + 10) (α.act 10 c 14 u) = 0 := by
    rw [← hα.act_natural, ← hpull, hα.act_natural, hc, map_zero]
  have hinj : Function.Injective (cohomologyMap (geomRealCounit X) 24) := by
    intro a b hab
    have ha := geomRealUnitCohom_counit X 24 a
    have hb := geomRealUnitCohom_counit X 24 b
    rw [← ha, ← hb, hab]
  exact hinj (by rw [h0, map_zero])

/-! ### Evaluation on `x₁ × x₂^6 × x₃^7 ∈ H^{14}((ℝP^∞)^3; ℤ₂)` -/

private def coeff10 (i : Fin 6) (a b : ℕ) : ZMod 2 :=
  (((sq3Seq (admList10 i) 14 [(1, 6)]).count (a, b) : ℕ) : ZMod 2)

private lemma act_admBasis10 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {RP : RealProjectiveSpaceData} (hRP : RealProjectiveSpaceAxioms S RP)
    (i : Fin 6) :
    α.act 10 (admBasis10 i) 14 (eval3List RP 14 [(1, 6)]) = eval3 RP 24 (coeff10 i) := by
  have hvalid : ValidList 14 [(1, 6)] := by
    intro p hp; simp at hp; subst hp; omega
  have h := act_sqMonomial_eval3List hS hα hRP (admList10 i) hvalid
  unfold coeff10
  rw [← eval3List_eq_eval3]
  fin_cases i <;> exact h

private lemma row_1_10 :
    (coeff10 0 1 10, coeff10 1 1 10, coeff10 2 1 10,
     coeff10 3 1 10, coeff10 4 1 10, coeff10 5 1 10) = (1, 0, 0, 0, 0, 0) := by decide

private lemma row_1_6 :
    (coeff10 0 1 6, coeff10 1 1 6, coeff10 2 1 6,
     coeff10 3 1 6, coeff10 4 1 6, coeff10 5 1 6) = (0, 0, 1, 0, 0, 0) := by decide

private lemma row_8_6 :
    (coeff10 0 8 6, coeff10 1 8 6, coeff10 2 8 6,
     coeff10 3 8 6, coeff10 4 8 6, coeff10 5 8 6) = (0, 0, 0, 0, 1, 0) := by decide

private lemma row_8_8 :
    (coeff10 0 8 8, coeff10 1 8 8, coeff10 2 8 8,
     coeff10 3 8 8, coeff10 4 8 8, coeff10 5 8 8) = (0, 0, 0, 0, 1, 1) := by decide

private lemma row_4_6 :
    (coeff10 0 4 6, coeff10 1 4 6, coeff10 2 4 6,
     coeff10 3 4 6, coeff10 4 4 6, coeff10 5 4 6) = (0, 1, 0, 0, 1, 0) := by decide

private lemma row_4_10 :
    (coeff10 0 4 10, coeff10 1 4 10, coeff10 2 4 10,
     coeff10 3 4 10, coeff10 4 4 10, coeff10 5 4 10) = (0, 1, 0, 1, 0, 1) := by decide

/-- Main theorem (`M10M_SQFAM_COSET_BASE_K3_PSI_L431_STABLE_SERRE_EMSPAN_ACTINJ`):
the left action of `A_{10}` on `ι_{14} ∈ H^{14}(K(ℤ₂, 14); ℤ₂)` is injective. -/
theorem lemma431EMActionInj : Lemma431EMActionInj := by
  intro S α hS hα ι c hc
  obtain ⟨a, rfl⟩ := exists_coeff_deg10 c
  obtain ⟨RP, hRP⟩ :=
    (HopfInvariantOne.Impl.ProjectiveSpaces.Main.projectiveSpacesStatement S hS).2
  have hact0 : α.act 10 (∑ i : Fin 6, a i • admBasis10 i) 14 (eval3List RP 14 [(1, 6)]) = 0 :=
    act_eq_zero_of_act_fund hα ι _ hc (eval3List RP 14 [(1, 6)])
  rw [act_sum_left hα] at hact0
  have heval : eval3 RP 24 (fun p q => ∑ i : Fin 6, a i * coeff10 i p q) = 0 := by
    rw [← eval3_sum]
    have hcongr :
        (∑ i : Fin 6, eval3 RP 24 (fun p q => a i * coeff10 i p q)) =
          ∑ i : Fin 6, α.act 10 (a i • admBasis10 i) 14 (eval3List RP 14 [(1, 6)]) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval3_smul, act_smul_left hα, act_admBasis10 hS hα hRP i]
    rw [hcongr, hact0]
  have hcoeff := eval3_eq_zero hRP 24 _ heval
  have hrow : ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → p + q < 24 →
      a 0 * coeff10 0 p q + a 1 * coeff10 1 p q + a 2 * coeff10 2 p q +
        a 3 * coeff10 3 p q + a 4 * coeff10 4 p q + a 5 * coeff10 5 p q = 0 := by
    intro p q hp hq hpq
    simpa [Fin.sum_univ_six] using hcoeff p q hp hq hpq
  have ha0 : a 0 = 0 := by
    have h := hrow 1 10 (by omega) (by omega) (by omega)
    have hr := row_1_10
    simp only [Prod.mk.injEq] at hr
    rcases hr with ⟨h0, h1, h2, h3, h4, h5⟩
    simpa [h0, h1, h2, h3, h4, h5] using h
  have ha2 : a 2 = 0 := by
    have h := hrow 1 6 (by omega) (by omega) (by omega)
    have hr := row_1_6
    simp only [Prod.mk.injEq] at hr
    rcases hr with ⟨h0, h1, h2, h3, h4, h5⟩
    simpa [h0, h1, h2, h3, h4, h5] using h
  have ha4 : a 4 = 0 := by
    have h := hrow 8 6 (by omega) (by omega) (by omega)
    have hr := row_8_6
    simp only [Prod.mk.injEq] at hr
    rcases hr with ⟨h0, h1, h2, h3, h4, h5⟩
    simpa [h0, h1, h2, h3, h4, h5] using h
  have ha5 : a 5 = 0 := by
    have h := hrow 8 8 (by omega) (by omega) (by omega)
    have hr := row_8_8
    simp only [Prod.mk.injEq] at hr
    rcases hr with ⟨h0, h1, h2, h3, h4, h5⟩
    simpa [h0, h1, h2, h3, h4, h5, ha4] using h
  have ha1 : a 1 = 0 := by
    have h := hrow 4 6 (by omega) (by omega) (by omega)
    have hr := row_4_6
    simp only [Prod.mk.injEq] at hr
    rcases hr with ⟨h0, h1, h2, h3, h4, h5⟩
    simpa [h0, h1, h2, h3, h4, h5, ha4] using h
  have ha3 : a 3 = 0 := by
    have h := hrow 4 10 (by omega) (by omega) (by omega)
    have hr := row_4_10
    simp only [Prod.mk.injEq] at hr
    rcases hr with ⟨h0, h1, h2, h3, h4, h5⟩
    simpa [h0, h1, h2, h3, h4, h5, ha1, ha5] using h
  apply Finset.sum_eq_zero
  intro i _
  fin_cases i <;> simp [ha0, ha1, ha2, ha3, ha4, ha5]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.ActInj.Basic
