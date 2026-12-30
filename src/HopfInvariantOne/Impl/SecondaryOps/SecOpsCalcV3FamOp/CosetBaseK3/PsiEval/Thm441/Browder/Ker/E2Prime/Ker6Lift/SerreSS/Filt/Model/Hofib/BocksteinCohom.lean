import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltModelSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.EM2RP2

/-!
# Cohomology Action of `emBocksteinSimp23`

Proves that the explicit simplicial Bockstein map `emBocksteinSimp23 : emSimpSet 2 → emSimpSet 3`
preserves the basepoint and satisfies
`cohomologyMap (geomRealMap emBocksteinSimp23) 3 (ι.ι 3) = S.sq 1 2 (ι.ι 2)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Hofib.BocksteinCohom

open CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltModelSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.EM2RP2

noncomputable section

lemma geomRealMap_emBocksteinSimp23_basepoint :
    geomRealMap emBocksteinSimp23 (emBasepoint 2) = emBasepoint 3 := by
  change Quot.mk (GeomRealRel (emSimpSet 3))
      ⟨⟨0, emBocksteinSimp23.toFun 0 (zeroEMSimplex 2 0)⟩, stdSimplexZeroPt⟩ =
    Quot.mk (GeomRealRel (emSimpSet 3)) ⟨⟨0, zeroEMSimplex 3 0⟩, stdSimplexZeroPt⟩
  rw [emBocksteinSimp23_zero 0]

private def testCycleVal (a b c : Fin 4) : ZMod 2 :=
  if a = 0 ∧ b = 1 ∧ c = 2 then 1
  else if a = 0 ∧ b = 2 ∧ c = 3 then 1
  else 0

private lemma testCycleVal_cocycle (a b c d : Fin 4)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    testCycleVal b c d + testCycleVal a c d + testCycleVal a b d + testCycleVal a b c = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp_all [testCycleVal] <;> decide

private def testCycle3 : EMCocycle 2 3 where
  val α := testCycleVal (α.toOrderHom 0) (α.toOrderHom 1) (α.toOrderHom 2)
  property := by
    refine ⟨?_, ?_⟩
    · intro α hα
      dsimp only [testCycleVal]
      split_ifs with h1 h2
      · exfalso; apply hα; intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      · exfalso; apply hα; intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      · rfl
    · intro γ
      rw [Fin.sum_univ_four]
      have h01 : γ.toOrderHom 0 ≤ γ.toOrderHom 1 := γ.toOrderHom.monotone (by decide)
      have h12 : γ.toOrderHom 1 ≤ γ.toOrderHom 2 := γ.toOrderHom.monotone (by decide)
      have h23 : γ.toOrderHom 2 ≤ γ.toOrderHom 3 := γ.toOrderHom.monotone (by decide)
      exact testCycleVal_cocycle _ _ _ _ h01 h12 h23

private lemma testCycle3_bock_id :
    (emBocksteinSimp23.toFun 3 testCycle3).1 (𝟙 (SimplexCategory.mk 3)) = 1 := by
  change (bockInt testCycle3 (𝟙 (SimplexCategory.mk 3)) : ZMod 2) = 1
  unfold bockInt bockIntNum
  rw [Fin.sum_univ_four]
  have h0 : testCycle3.1 (SimplexCategory.δ (0 : Fin 4) ≫ 𝟙 (SimplexCategory.mk 3)) = 0 := by
    decide
  have h1 : testCycle3.1 (SimplexCategory.δ (1 : Fin 4) ≫ 𝟙 (SimplexCategory.mk 3)) = 1 := by
    decide
  have h2 : testCycle3.1 (SimplexCategory.δ (2 : Fin 4) ≫ 𝟙 (SimplexCategory.mk 3)) = 0 := by
    decide
  have h3 : testCycle3.1 (SimplexCategory.δ (3 : Fin 4) ≫ 𝟙 (SimplexCategory.mk 3)) = 1 := by
    decide
  rw [h0, h1, h2, h3]
  decide

private lemma testCycle3_face0_eq_face2 :
    (emSimpSet 2).map (SimplexCategory.δ (0 : Fin 4)) testCycle3 =
      (emSimpSet 2).map (SimplexCategory.δ (2 : Fin 4)) testCycle3 := by
  apply Subtype.ext; funext α
  change testCycle3.1 (α ≫ SimplexCategory.δ (0 : Fin 4)) =
    testCycle3.1 (α ≫ SimplexCategory.δ (2 : Fin 4))
  by_cases hinj : Function.Injective α.toOrderHom
  · have hα : α = 𝟙 (SimplexCategory.mk 2) := by
      apply SimplexCategory.Hom.ext; ext i
      have h01 : α.toOrderHom 0 < α.toOrderHom 1 :=
        lt_of_le_of_ne (α.toOrderHom.monotone (by decide : (0 : Fin 3) ≤ 1))
          (fun h => absurd (hinj h) (by decide))
      have h12 : α.toOrderHom 1 < α.toOrderHom 2 :=
        lt_of_le_of_ne (α.toOrderHom.monotone (by decide : (1 : Fin 3) ≤ 2))
          (fun h => absurd (hinj h) (by decide))
      have h0 := (α.toOrderHom 0).2
      have h1 := (α.toOrderHom 1).2
      have h2 := (α.toOrderHom 2).2
      fin_cases i <;> dsimp at h01 h12 h0 h1 h2 ⊢ <;> omega
    rw [hα]
    decide
  · have hnot0 : ¬ Function.Injective (α ≫ SimplexCategory.δ (0 : Fin 4)).toOrderHom :=
      fun h => hinj fun i j hij => h (congrArg (SimplexCategory.δ (0 : Fin 4)).toOrderHom hij)
    have hnot2 : ¬ Function.Injective (α ≫ SimplexCategory.δ (2 : Fin 4)).toOrderHom :=
      fun h => hinj fun i j hij => h (congrArg (SimplexCategory.δ (2 : Fin 4)).toOrderHom hij)
    rw [testCycle3.2.1 _ hnot0, testCycle3.2.1 _ hnot2]

private lemma testCycle3_face1_eq_face3 :
    (emSimpSet 2).map (SimplexCategory.δ (1 : Fin 4)) testCycle3 =
      (emSimpSet 2).map (SimplexCategory.δ (3 : Fin 4)) testCycle3 := by
  apply Subtype.ext; funext α
  change testCycle3.1 (α ≫ SimplexCategory.δ (1 : Fin 4)) =
    testCycle3.1 (α ≫ SimplexCategory.δ (3 : Fin 4))
  by_cases hinj : Function.Injective α.toOrderHom
  · have hα : α = 𝟙 (SimplexCategory.mk 2) := by
      apply SimplexCategory.Hom.ext; ext i
      have h01 : α.toOrderHom 0 < α.toOrderHom 1 :=
        lt_of_le_of_ne (α.toOrderHom.monotone (by decide : (0 : Fin 3) ≤ 1))
          (fun h => absurd (hinj h) (by decide))
      have h12 : α.toOrderHom 1 < α.toOrderHom 2 :=
        lt_of_le_of_ne (α.toOrderHom.monotone (by decide : (1 : Fin 3) ≤ 2))
          (fun h => absurd (hinj h) (by decide))
      have h0 := (α.toOrderHom 0).2
      have h1 := (α.toOrderHom 1).2
      have h2 := (α.toOrderHom 2).2
      fin_cases i <;> dsimp at h01 h12 h0 h1 h2 ⊢ <;> omega
    rw [hα]
    decide
  · have hnot1 : ¬ Function.Injective (α ≫ SimplexCategory.δ (1 : Fin 4)).toOrderHom :=
      fun h => hinj fun i j hij => h (congrArg (SimplexCategory.δ (1 : Fin 4)).toOrderHom hij)
    have hnot3 : ¬ Function.Injective (α ≫ SimplexCategory.δ (3 : Fin 4)).toOrderHom :=
      fun h => hinj fun i j hij => h (congrArg (SimplexCategory.δ (3 : Fin 4)).toOrderHom hij)
    rw [testCycle3.2.1 _ hnot1, testCycle3.2.1 _ hnot3]

theorem cohomologyMap_emBocksteinSimp23_ne_zero (ι : EMFundClasses) :
    cohomologyMap (geomRealMap emBocksteinSimp23) 3 (ι.ι 3) ≠ 0 := by
  intro h0
  have hsimp : simpCohomologyMap emBocksteinSimp23 3 (emFundSimpClass 3) = 0 := by
    rw [← ι.hι 3, ← geomRealUnitCohom_natural, h0, map_zero]
  have hmem :
      (⟨simpCochainPullback emBocksteinSimp23 3 (emFundSimpCocycle 3).1, by
        change simpCoboundary (emSimpSet 2) 3 _ = 0
        rw [simpCoboundary_pullback, (emFundSimpCocycle 3).2, map_zero]⟩ :
        LinearMap.ker (simpCoboundary (emSimpSet 2) 3)) ∈
      LinearMap.range (simpCoboundaryToKer (emSimpSet 2) 2) :=
    (Submodule.Quotient.mk_eq_zero _).mp hsimp
  obtain ⟨β, hβ⟩ := hmem
  have heval := congrArg (fun z => z.1 testCycle3) hβ
  change (∑ i : Fin 4, β ((emSimpSet 2).map (SimplexCategory.δ i) testCycle3)) =
    (emBocksteinSimp23.toFun 3 testCycle3).1 (𝟙 (SimplexCategory.mk 3)) at heval
  rw [Fin.sum_univ_four, testCycle3_face0_eq_face2, testCycle3_face1_eq_face3,
    testCycle3_bock_id] at heval
  have hzero :
      β ((emSimpSet 2).map (SimplexCategory.δ (2 : Fin 4)) testCycle3) +
      β ((emSimpSet 2).map (SimplexCategory.δ (3 : Fin 4)) testCycle3) +
      β ((emSimpSet 2).map (SimplexCategory.δ (2 : Fin 4)) testCycle3) +
      β ((emSimpSet 2).map (SimplexCategory.δ (3 : Fin 4)) testCycle3) = 0 := by
    have h : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
    calc β ((emSimpSet 2).map (SimplexCategory.δ (2 : Fin 4)) testCycle3) +
         β ((emSimpSet 2).map (SimplexCategory.δ (3 : Fin 4)) testCycle3) +
         β ((emSimpSet 2).map (SimplexCategory.δ (2 : Fin 4)) testCycle3) +
         β ((emSimpSet 2).map (SimplexCategory.δ (3 : Fin 4)) testCycle3)
        = (β ((emSimpSet 2).map (SimplexCategory.δ (2 : Fin 4)) testCycle3) +
           β ((emSimpSet 2).map (SimplexCategory.δ (2 : Fin 4)) testCycle3)) +
          (β ((emSimpSet 2).map (SimplexCategory.δ (3 : Fin 4)) testCycle3) +
           β ((emSimpSet 2).map (SimplexCategory.δ (3 : Fin 4)) testCycle3)) := by abel
      _ = 0 := by simp [h]
  rw [hzero] at heval
  exact zero_ne_one heval

theorem cohomologyMap_emBocksteinSimp23_fund
    (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S) (ι : EMFundClasses) :
    cohomologyMap (geomRealMap emBocksteinSimp23) 3 (ι.ι 3) = S.sq 1 2 (ι.ι 2) := by
  obtain ⟨a, ha⟩ := emSpace2_H3_span S hS ι (cohomologyMap (geomRealMap emBocksteinSimp23) 3 (ι.ι 3))
  fin_cases a
  · exfalso
    exact cohomologyMap_emBocksteinSimp23_ne_zero ι (by simpa using ha)
  · simpa using ha

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Hofib.BocksteinCohom
