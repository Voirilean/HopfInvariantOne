import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.AdemAux

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.BuildF12

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableMapsSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.AdemTable
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.HofibSquare
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.HofibMap
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.AdemAux

noncomputable section

abbrev K6 : Type := ∀ i : Fin 6, emSpace (24 + deg6 i)

lemma build_f1
    (hHomotopy : EMSpaceHomotopicOfCohomEq)
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (k'' : SixStageBase S ι 24)
    (d₂ : StdCycle S α 2) (u₂ : UniversalCosetOpK2 S α σ ι d₂) :
    ∃ f₁ : C(HomotopyFiber k''.kMap (k''.kMap (emBasepoint 24)),
             HomotopyFiber (u₂.univ 24 (by omega)).kMap
               ((u₂.univ 24 (by omega)).kMap (emBasepoint 24))),
      cohomologyMap ((homotopyFiberProj (u₂.univ 24 (by omega)).kMap
          ((u₂.univ 24 (by omega)).kMap (emBasepoint 24))).comp f₁) 24 (ι.ι 24) =
        cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint 24))) 24 (ι.ι 24) ∧
      cohomologyCast (by have h := d₂.hNk; omega : 24 + (d₂.N - 1) = 24 + (5 - 1))
        (cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint 24)) (24 + (d₂.N - 1))
          (cohomologyMap f₁ (24 + (d₂.N - 1)) (u₂.univ 24 (by omega)).φ)) =
      ∑ i : Fin 6,
        sixCoefAct S α 24 5 (by omega) (iota2 d₂.z) (iota2_deg d₂) i
          (sixLoopClass S σ ι 24 (by omega) (k''.kMap (emBasepoint 24)) i) := by
  have hJ2 : d₂.J = 2 := d₂.hJk
  have hN2 : d₂.N = 5 := by rw [d₂.hNk]; norm_num
  let h₁_coord : (r : Fin (d₂.J + 1)) → C(K6, emSpace (24 + 2 ^ r.1)) := fun r =>
    if hr0 : r.1 = 0 then
      (emSpaceCast (by rw [hr0]; rfl : 24 + deg6 0 = 24 + 2 ^ r.1)).comp (emSixProdProj 24 0)
    else if hr1 : r.1 = 1 then
      (emSpaceCast (by rw [hr1]; rfl : 24 + deg6 1 = 24 + 2 ^ r.1)).comp (emSixProdProj 24 1)
    else
      (emSpaceCast (by
        have := r.2
        have h2 : r.1 = 2 := by omega
        rw [h2]; rfl : 24 + deg6 2 = 24 + 2 ^ r.1)).comp (emSixProdProj 24 2)
  let h₁ : C(K6, ∀ r : Fin (d₂.J + 1), emSpace (24 + 2 ^ r.1)) :=
    ⟨fun x r => h₁_coord r x, continuous_pi fun r => (h₁_coord r).continuous⟩
  have hH₁_coord : ∀ r : Fin (d₂.J + 1),
      ContinuousMap.Homotopic
        ((ContinuousMap.eval r).comp (h₁.comp k''.kMap))
        ((ContinuousMap.eval r).comp ((u₂.univ 24 (by omega)).kMap.comp (ContinuousMap.id _))) := by
    rintro ⟨rv, hrv⟩
    apply hHomotopy ι 24 (24 + 2 ^ rv) (by omega) (Nat.le_trans (by decide : 1 ≤ 24) (Nat.le_add_right 24 _))
    have hR : cohomologyMap ((ContinuousMap.eval ⟨rv, hrv⟩).comp
        ((u₂.univ 24 (by omega)).kMap.comp (ContinuousMap.id _))) (24 + 2 ^ rv) (ι.ι (24 + 2 ^ rv)) =
        S.sq (2 ^ rv) 24 (ι.ι 24) :=
      (u₂.univ 24 (by omega)).hkMap ⟨rv, hrv⟩
    rw [hR]
    change cohomologyMap ((h₁_coord ⟨rv, hrv⟩).comp k''.kMap) (24 + 2 ^ rv) (ι.ι (24 + 2 ^ rv)) = _
    dsimp only [h₁_coord]
    split_ifs with hr0 hr1
    · rw [ContinuousMap.comp_assoc, emSpaceCast_cohom_comp, k''.hkMap 0]
      subst hr0; rfl
    · rw [ContinuousMap.comp_assoc, emSpaceCast_cohom_comp, k''.hkMap 1]
      subst hr1; rfl
    · have hr2 : rv = 2 := by omega
      rw [ContinuousMap.comp_assoc, emSpaceCast_cohom_comp, k''.hkMap 2]
      subst hr2; rfl
  let H₁ := piHomotopy hH₁_coord
  let f₁ := hofibMapOfSquare k''.kMap (u₂.univ 24 (by omega)).kMap
    (emBasepoint 24) (emBasepoint 24) (ContinuousMap.id _) h₁ H₁ (Path.refl (emBasepoint 24))
  refine ⟨f₁, ?_, ?_⟩
  · rw [hofibMapOfSquare_proj]; rfl
  · obtain ⟨Hincl⟩ := hofibMapOfSquare_incl_homotopic k''.kMap (u₂.univ 24 (by omega)).kMap
      (emBasepoint 24) (emBasepoint 24) (ContinuousMap.id _) h₁ H₁ (Path.refl (emBasepoint 24))
    let ψ₁ := (loopConj (baseBridge k''.kMap (u₂.univ 24 (by omega)).kMap
        (emBasepoint 24) (emBasepoint 24) (ContinuousMap.id _) h₁ H₁ (Path.refl (emBasepoint 24)))
      (baseBridge_zero _ _ _ _ _ _ _ _) (baseBridge_one _ _ _ _ _ _ _ _)).comp
        (loopMapOf h₁ (k''.kMap (emBasepoint 24)))
    have hpull : cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint 24)) (24 + (d₂.N - 1))
        (cohomologyMap f₁ (24 + (d₂.N - 1)) (u₂.univ 24 (by omega)).φ) =
        cohomologyMap ψ₁ (24 + (d₂.N - 1))
          (cohomologyMap (homotopyFiberIncl (u₂.univ 24 (by omega)).kMap (emBasepoint 24))
            (24 + (d₂.N - 1)) (u₂.univ 24 (by omega)).φ) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, homotopy_invariance Hincl,
        cohomologyMap_comp, LinearMap.comp_apply]
    rw [hpull, (u₂.univ 24 (by omega)).hφ_fiber, map_sum, map_sum]
    let L := fun i : Fin 6 => sixLoopClass S σ ι 24 (by omega) (k''.kMap (emBasepoint 24)) i
    have hloop₁_0 : cohomologyMap ψ₁ 24
        (loopClass S σ ι 24 d₂.J (by omega) ((u₂.univ 24 (by omega)).kMap (emBasepoint 24)) ⟨0, by omega⟩) =
        L 0 := by
      have hc0 : (emSpaceCast (rfl : 24 + 2 ^ (⟨0, by omega⟩ : Fin (d₂.J + 1)).1 = 25)).comp
          ((emProdProj 24 d₂.J ⟨0, by omega⟩).comp h₁) = emSixProdProj 24 0 := by
        ext x; rfl
      have hlp := loopClass_pullback_hofib hσ ι (by omega : 1 ≤ 24)
        k''.kMap (u₂.univ 24 (by omega)).kMap (emBasepoint 24) (emBasepoint 24)
        (ContinuousMap.id _) h₁ H₁ (Path.refl (emBasepoint 24))
        ⟨0, by omega⟩ 24 25 (by omega) rfl rfl (emSixProdProj 24 0) hc0
      exact hlp.trans (sixLoop_pullback_proj ι (k''.kMap (emBasepoint 24)) 0)
    have hloop₁_1 : cohomologyMap ψ₁ 25
        (loopClass S σ ι 24 d₂.J (by omega) ((u₂.univ 24 (by omega)).kMap (emBasepoint 24)) ⟨1, by omega⟩) =
        L 1 := by
      have hc1 : (emSpaceCast (rfl : 24 + 2 ^ (⟨1, by omega⟩ : Fin (d₂.J + 1)).1 = 26)).comp
          ((emProdProj 24 d₂.J ⟨1, by omega⟩).comp h₁) = emSixProdProj 24 1 := by
        ext x; rfl
      have hlp := loopClass_pullback_hofib hσ ι (by omega : 1 ≤ 24)
        k''.kMap (u₂.univ 24 (by omega)).kMap (emBasepoint 24) (emBasepoint 24)
        (ContinuousMap.id _) h₁ H₁ (Path.refl (emBasepoint 24))
        ⟨1, by omega⟩ 25 26 (by omega) rfl rfl (emSixProdProj 24 1) hc1
      exact hlp.trans (sixLoop_pullback_proj ι (k''.kMap (emBasepoint 24)) 1)
    have hloop₁_2 : cohomologyMap ψ₁ 27
        (loopClass S σ ι 24 d₂.J (by omega) ((u₂.univ 24 (by omega)).kMap (emBasepoint 24)) ⟨2, by omega⟩) =
        L 2 := by
      have hc2 : (emSpaceCast (rfl : 24 + 2 ^ (⟨2, by omega⟩ : Fin (d₂.J + 1)).1 = 28)).comp
          ((emProdProj 24 d₂.J ⟨2, by omega⟩).comp h₁) = emSixProdProj 24 2 := by
        ext x; rfl
      have hlp := loopClass_pullback_hofib hσ ι (by omega : 1 ≤ 24)
        k''.kMap (u₂.univ 24 (by omega)).kMap (emBasepoint 24) (emBasepoint 24)
        (ContinuousMap.id _) h₁ H₁ (Path.refl (emBasepoint 24))
        ⟨2, by omega⟩ 27 28 (by omega) rfl rfl (emSixProdProj 24 2) hc2
      exact hlp.trans (sixLoop_pullback_proj ι (k''.kMap (emBasepoint 24)) 2)
    let r0 : Fin (d₂.J + 1) := ⟨0, by omega⟩
    let r1 : Fin (d₂.J + 1) := ⟨1, by omega⟩
    let r2 : Fin (d₂.J + 1) := ⟨2, by omega⟩
    have huniv : (Finset.univ : Finset (Fin (d₂.J + 1))) = {r0, r1, r2} := by
      ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have := r.2
      have h : r.1 = 0 ∨ r.1 = 1 ∨ r.1 = 2 := by omega
      rcases h with h | h | h
      · left; exact Fin.ext h
      · right; left; exact Fin.ext h
      · right; right; exact Fin.ext h
    have hr01 : r0 ∉ ({r1, r2} : Finset (Fin (d₂.J + 1))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, r0, r1, r2]; omega
    have hr12 : r1 ∉ ({r2} : Finset (Fin (d₂.J + 1))) := by
      simp only [Finset.mem_singleton, Fin.ext_iff, r1, r2]; omega
    rw [huniv, Finset.sum_insert hr01, Finset.sum_insert hr12, Finset.sum_singleton]
    have hz0 : d₂.z 0 ∈ steenrodDegreePiece 4 := by have h := (d₂.hN 0).2; rw [hN2] at h; exact h
    have hz1 : d₂.z 1 ∈ steenrodDegreePiece 3 := by have h := (d₂.hN 1).2; rw [hN2] at h; exact h
    have hz2 : d₂.z 2 ∈ steenrodDegreePiece 1 := by have h := (d₂.hN 2).2; rw [hN2] at h; exact h
    have ht0 : cohomologyCast (by omega : 24 + (d₂.N - 1) = 24 + 4)
        (cohomologyMap ψ₁ (24 + (d₂.N - 1))
          (coefActLow S α d₂.z d₂.N d₂.hN 24 0 (by omega)
            (loopClass S σ ι 24 d₂.J (by omega) ((u₂.univ 24 (by omega)).kMap (emBasepoint 24)) r0))) =
        α.act 4 ⟨d₂.z 0, hz0⟩ 24 (L 0) := by
      unfold coefActLow
      rw [cohomologyMap_cast, cohomologyCast_comp, ← hα.act_natural]
      have hlp : cohomologyMap ψ₁ (24 + 2 ^ 0 - 1)
          (loopClass S σ ι 24 d₂.J (by omega) ((u₂.univ 24 (by omega)).kMap (emBasepoint 24)) r0) = L 0 := hloop₁_0
      rw [hlp]
      exact act_cast_deg_eq (by omega : d₂.N - 2 ^ 0 = 4) rfl _ hz0 (L 0) (L 0) rfl
    have ht1 : cohomologyCast (by omega : 24 + (d₂.N - 1) = 24 + 4)
        (cohomologyMap ψ₁ (24 + (d₂.N - 1))
          (coefActLow S α d₂.z d₂.N d₂.hN 24 1 (by omega)
            (loopClass S σ ι 24 d₂.J (by omega) ((u₂.univ 24 (by omega)).kMap (emBasepoint 24)) r1))) =
        cohomologyCast (by omega : 25 + 3 = 24 + 4) (α.act 3 ⟨d₂.z 1, hz1⟩ 25 (L 1)) := by
      unfold coefActLow
      rw [cohomologyMap_cast, cohomologyCast_comp, ← hα.act_natural]
      have hlp : cohomologyMap ψ₁ (24 + 2 ^ 1 - 1)
          (loopClass S σ ι 24 d₂.J (by omega) ((u₂.univ 24 (by omega)).kMap (emBasepoint 24)) r1) = L 1 := hloop₁_1
      rw [hlp]
      exact act_cast_deg (by omega : d₂.N - 2 ^ 1 = 3) rfl _ (by omega : 25 + 3 = 24 + 4) _ hz1 (L 1) (L 1) rfl
    have ht2 : cohomologyCast (by omega : 24 + (d₂.N - 1) = 24 + 4)
        (cohomologyMap ψ₁ (24 + (d₂.N - 1))
          (coefActLow S α d₂.z d₂.N d₂.hN 24 2 (by omega)
            (loopClass S σ ι 24 d₂.J (by omega) ((u₂.univ 24 (by omega)).kMap (emBasepoint 24)) r2))) =
        cohomologyCast (by omega : 27 + 1 = 24 + 4) (α.act 1 ⟨d₂.z 2, hz2⟩ 27 (L 2)) := by
      unfold coefActLow
      rw [cohomologyMap_cast, cohomologyCast_comp, ← hα.act_natural]
      have hlp : cohomologyMap ψ₁ (24 + 2 ^ 2 - 1)
          (loopClass S σ ι 24 d₂.J (by omega) ((u₂.univ 24 (by omega)).kMap (emBasepoint 24)) r2) = L 2 := hloop₁_2
      rw [hlp]
      exact act_cast_deg (by omega : d₂.N - 2 ^ 2 = 1) rfl _ (by omega : 27 + 1 = 24 + 4) _ hz2 (L 2) (L 2) rfl
    rw [ht0, ht1, ht2, Fin.sum_univ_six]
    change _ =
      sixCoefAct S α 24 5 (by omega) (iota2 d₂.z) (iota2_deg d₂) 0 (L 0) +
      sixCoefAct S α 24 5 (by omega) (iota2 d₂.z) (iota2_deg d₂) 1 (L 1) +
      sixCoefAct S α 24 5 (by omega) (iota2 d₂.z) (iota2_deg d₂) 2 (L 2) +
      sixCoefAct S α 24 5 (by omega) (iota2 d₂.z) (iota2_deg d₂) 3 (L 3) +
      sixCoefAct S α 24 5 (by omega) (iota2 d₂.z) (iota2_deg d₂) 4 (L 4) +
      sixCoefAct S α 24 5 (by omega) (iota2 d₂.z) (iota2_deg d₂) 5 (L 5)
    simp only [sixCoefAct, deg6, iota2, show (1 : ℕ) ≤ 5 by omega, show (2 : ℕ) ≤ 5 by omega,
      show (4 : ℕ) ≤ 5 by omega, show ¬ (9 ≤ 5) by omega, show ¬ (10 ≤ 5) by omega,
      show ¬ (12 ≤ 5) by omega, ↓reduceDIte, add_zero]
    abel

set_option maxHeartbeats 800000 in
lemma build_f2
    (hHomotopy : EMSpaceHomotopicOfCohomEq)
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (k'' : SixStageBase S ι 24)
    (d₂ : StdCycle S α 2) (u₂ : UniversalCosetOpK2 S α σ ι d₂)
    (b₃₂ : C(emSpace 24, emSpace 32))
    (hb₃₂ : cohomologyMap b₃₂ 32 (ι.ι 32) = S.sq 8 24 (ι.ι 24))
    (c33 : C(K6, emSpace 33)) (hc33 : c33 = emSixProdProj 24 3)
    (c34 : C(K6, emSpace 34))
    (hc34' : cohomologyMap c34 34 (ι.ι 34) =
      S.sq 9 25 (cohomologyMap (emSixProdProj 24 0) 25 (ι.ι 25)) +
      cohomologyMap (emSixProdProj 24 4) 34 (ι.ι 34))
    (c36 : C(K6, emSpace 36))
    (hc36' : cohomologyMap c36 36 (ι.ι 36) =
      S.sq 11 25 (cohomologyMap (emSixProdProj 24 0) 25 (ι.ι 25)) +
      S.sq 10 26 (cohomologyMap (emSixProdProj 24 1) 26 (ι.ι 26)) +
      cohomologyMap (emSixProdProj 24 5) 36 (ι.ι 36)) :
    ∃ f₂ : C(HomotopyFiber k''.kMap (k''.kMap (emBasepoint 24)),
             HomotopyFiber (u₂.univ 32 (by omega)).kMap
               ((u₂.univ 32 (by omega)).kMap (emBasepoint 32))),
      cohomologyMap ((homotopyFiberProj (u₂.univ 32 (by omega)).kMap
          ((u₂.univ 32 (by omega)).kMap (emBasepoint 32))).comp f₂) 32 (ι.ι 32) =
        cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint 24))) 32 (S.sq 8 24 (ι.ι 24)) ∧
      cohomologyCast (by have h := d₂.hNk; omega : 32 + (d₂.N - 1) = 36)
        (cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint 24)) (32 + (d₂.N - 1))
          (cohomologyMap f₂ (32 + (d₂.N - 1)) (u₂.univ 32 (by omega)).φ)) =
      ∑ i : Fin 6,
        cohomologyCast (by have := deg6_pos i; have := deg6_le i; omega :
            (24 + deg6 i - 1) + (13 - deg6 i) = 36)
          (α.act (13 - deg6 i) ⟨rho2 d₂.z i, rho2_deg d₂ i⟩ (24 + deg6 i - 1)
            (sixLoopClass S σ ι 24 (by omega) (k''.kMap (emBasepoint 24)) i)) := by
  have hJ2 : d₂.J = 2 := d₂.hJk
  have hN2 : d₂.N = 5 := by rw [d₂.hNk]; norm_num
  let h₂_coord : (r : Fin (d₂.J + 1)) → C(K6, emSpace (32 + 2 ^ r.1)) := fun r =>
    if hr0 : r.1 = 0 then
      (emSpaceCast (by rw [hr0]; rfl : 33 = 32 + 2 ^ r.1)).comp c33
    else if hr1 : r.1 = 1 then
      (emSpaceCast (by rw [hr1]; rfl : 34 = 32 + 2 ^ r.1)).comp c34
    else
      (emSpaceCast (by
        have := r.2
        have h2 : r.1 = 2 := by omega
        rw [h2]; rfl : 36 = 32 + 2 ^ r.1)).comp c36
  let h₂ : C(K6, ∀ r : Fin (d₂.J + 1), emSpace (32 + 2 ^ r.1)) :=
    ⟨fun x r => h₂_coord r x, continuous_pi fun r => (h₂_coord r).continuous⟩
  have hH₂_coord : ∀ r : Fin (d₂.J + 1),
      ContinuousMap.Homotopic
        ((ContinuousMap.eval r).comp (h₂.comp k''.kMap))
        ((ContinuousMap.eval r).comp ((u₂.univ 32 (by omega)).kMap.comp b₃₂)) := by
    rintro ⟨rv, hrv⟩
    apply hHomotopy ι 24 (32 + 2 ^ rv) (by omega) (Nat.le_trans (by decide : 1 ≤ 32) (Nat.le_add_right 32 _))
    have hR : cohomologyMap ((ContinuousMap.eval ⟨rv, hrv⟩).comp
        ((u₂.univ 32 (by omega)).kMap.comp b₃₂)) (32 + 2 ^ rv) (ι.ι (32 + 2 ^ rv)) =
        S.sq (2 ^ rv) 32 (S.sq 8 24 (ι.ι 24)) := by
      have h1 : (ContinuousMap.eval ⟨rv, hrv⟩).comp ((u₂.univ 32 (by omega)).kMap.comp b₃₂) =
          ((emProdProj 32 d₂.J ⟨rv, hrv⟩).comp (u₂.univ 32 (by omega)).kMap).comp b₃₂ := rfl
      rw [h1, cohomologyMap_comp, LinearMap.comp_apply, (u₂.univ 32 (by omega)).hkMap ⟨rv, hrv⟩,
        ← hS.natural, hb₃₂]
    rw [hR]
    change cohomologyMap ((h₂_coord ⟨rv, hrv⟩).comp k''.kMap) (32 + 2 ^ rv) (ι.ι (32 + 2 ^ rv)) = _
    dsimp only [h₂_coord]
    split_ifs with hr0 hr1
    · rw [ContinuousMap.comp_assoc, emSpaceCast_cohom_comp, hc33]
      have hk3 : cohomologyMap ((emSixProdProj 24 3).comp k''.kMap) 33 (ι.ι 33) = S.sq 9 24 (ι.ι 24) :=
        k''.hkMap 3
      change cohomologyCast _ (cohomologyMap ((emSixProdProj 24 3).comp k''.kMap) 33 (ι.ι 33)) = _
      rw [hk3]
      subst hr0; exact (sq1_sq8_24 hα (ι.ι 24)).symm
    · rw [ContinuousMap.comp_assoc, emSpaceCast_cohom_comp]
      have hlhs : cohomologyMap (c34.comp k''.kMap) 34 (ι.ι 34) =
          S.sq 9 25 (S.sq 1 24 (ι.ι 24)) + S.sq 10 24 (ι.ι 24) := by
        rw [cohomologyMap_comp, LinearMap.comp_apply, hc34', map_add, ← hS.natural 9 _ 25]
        have hk0 : cohomologyMap k''.kMap 25 (cohomologyMap (emSixProdProj 24 0) 25 (ι.ι 25)) = S.sq 1 24 (ι.ι 24) :=
          kMap_proj_cohom k'' 0
        have hk4 : cohomologyMap k''.kMap 34 (cohomologyMap (emSixProdProj 24 4) 34 (ι.ι 34)) = S.sq 10 24 (ι.ι 24) :=
          kMap_proj_cohom k'' 4
        rw [hk0, hk4]
      rw [hlhs]; subst hr1; exact (sq2_sq8_24 hα (ι.ι 24)).symm
    · have hr2 : rv = 2 := by omega
      rw [ContinuousMap.comp_assoc, emSpaceCast_cohom_comp]
      have hlhs : cohomologyMap (c36.comp k''.kMap) 36 (ι.ι 36) =
          S.sq 11 25 (S.sq 1 24 (ι.ι 24)) + S.sq 10 26 (S.sq 2 24 (ι.ι 24)) + S.sq 12 24 (ι.ι 24) := by
        rw [cohomologyMap_comp, LinearMap.comp_apply, hc36', map_add, map_add,
          ← hS.natural 11 _ 25, ← hS.natural 10 _ 26]
        have hk0 : cohomologyMap k''.kMap 25 (cohomologyMap (emSixProdProj 24 0) 25 (ι.ι 25)) = S.sq 1 24 (ι.ι 24) :=
          kMap_proj_cohom k'' 0
        have hk1 : cohomologyMap k''.kMap 26 (cohomologyMap (emSixProdProj 24 1) 26 (ι.ι 26)) = S.sq 2 24 (ι.ι 24) :=
          kMap_proj_cohom k'' 1
        have hk5 : cohomologyMap k''.kMap 36 (cohomologyMap (emSixProdProj 24 5) 36 (ι.ι 36)) = S.sq 12 24 (ι.ι 24) :=
          kMap_proj_cohom k'' 5
        rw [hk0, hk1, hk5]
      rw [hlhs]; subst hr2; exact (sq4_sq8_24 hα (ι.ι 24)).symm
  let H₂ := piHomotopy hH₂_coord
  obtain ⟨p₃₂⟩ := emSpace_path (by omega : 1 ≤ 32) (emBasepoint 32) (b₃₂ (emBasepoint 24))
  let f₂ := hofibMapOfSquare k''.kMap (u₂.univ 32 (by omega)).kMap
    (emBasepoint 24) (emBasepoint 32) b₃₂ h₂ H₂ p₃₂
  refine ⟨f₂, ?_, ?_⟩
  · rw [hofibMapOfSquare_proj, cohomologyMap_comp, LinearMap.comp_apply, hb₃₂]
  · obtain ⟨Hincl⟩ := hofibMapOfSquare_incl_homotopic k''.kMap (u₂.univ 32 (by omega)).kMap
      (emBasepoint 24) (emBasepoint 32) b₃₂ h₂ H₂ p₃₂
    let ψ₂ := (loopConj (baseBridge k''.kMap (u₂.univ 32 (by omega)).kMap
        (emBasepoint 24) (emBasepoint 32) b₃₂ h₂ H₂ p₃₂)
      (baseBridge_zero _ _ _ _ _ _ _ _) (baseBridge_one _ _ _ _ _ _ _ _)).comp
        (loopMapOf h₂ (k''.kMap (emBasepoint 24)))
    have hpull : cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint 24)) (32 + (d₂.N - 1))
        (cohomologyMap f₂ (32 + (d₂.N - 1)) (u₂.univ 32 (by omega)).φ) =
        cohomologyMap ψ₂ (32 + (d₂.N - 1))
          (cohomologyMap (homotopyFiberIncl (u₂.univ 32 (by omega)).kMap (emBasepoint 32))
            (32 + (d₂.N - 1)) (u₂.univ 32 (by omega)).φ) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, homotopy_invariance Hincl,
        cohomologyMap_comp, LinearMap.comp_apply]
    rw [hpull, (u₂.univ 32 (by omega)).hφ_fiber, map_sum, map_sum]
    let L := fun i : Fin 6 => sixLoopClass S σ ι 24 (by omega) (k''.kMap (emBasepoint 24)) i
    have hloop₂_0 :
        cohomologyMap ψ₂ 32
          (loopClass S σ ι 32 d₂.J (by omega) ((u₂.univ 32 (by omega)).kMap (emBasepoint 32)) ⟨0, by omega⟩) =
        L 3 := by
      unfold loopClass
      have hpl := hofibMapOfSquare_pullback_loop hσ k''.kMap (u₂.univ 32 (by omega)).kMap
        (emBasepoint 24) (emBasepoint 32) b₃₂ h₂ H₂ p₃₂
        (q := 32) (by omega)
        (cohomologyCast rfl (cohomologyMap (emProdProj 32 d₂.J ⟨0, by omega⟩) 33 (ι.ι 33)))
      have heq : cohomologyMap ((emProdProj 32 d₂.J ⟨0, by omega⟩).comp
          (evalLoop _ ((u₂.univ 32 (by omega)).kMap (emBasepoint 32)))) 33 (ι.ι 33) =
          cohomologyMap (evalLoop _ ((u₂.univ 32 (by omega)).kMap (emBasepoint 32))) 33
            (cohomologyMap (emProdProj 32 d₂.J ⟨0, by omega⟩) 33 (ι.ι 33)) := by
        rw [cohomologyMap_comp]; rfl
      change cohomologyMap ψ₂ 32 ((σ.susp 32 _).symm
        (cohomologyCast rfl (cohomologyMap ((emProdProj 32 d₂.J ⟨0, by omega⟩).comp
          (evalLoop _ ((u₂.univ 32 (by omega)).kMap (emBasepoint 32)))) 33 (ι.ι 33)))) = L 3
      rw [heq]
      change cohomologyMap ψ₂ 32 ((σ.susp 32 _).symm
        (cohomologyMap (evalLoop _ ((u₂.univ 32 (by omega)).kMap (emBasepoint 32))) 33
          (cohomologyCast rfl (cohomologyMap (emProdProj 32 d₂.J ⟨0, by omega⟩) 33 (ι.ι 33))))) = L 3
      rw [hpl, cohomologyMap_cast, ← LinearMap.comp_apply, ← cohomologyMap_comp]
      change (σ.susp 32 _).symm (cohomologyCast rfl
        (cohomologyMap (evalLoop K6 (k''.kMap (emBasepoint 24))) 33 (cohomologyMap c33 33 (ι.ι 33)))) = L 3
      rw [hc33]
      exact sixLoop_pullback_proj ι (k''.kMap (emBasepoint 24)) 3
    let L4 : SingCohomology (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K6 (k''.kMap (emBasepoint 24))) 33 := L 4
    let L5 : SingCohomology (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K6 (k''.kMap (emBasepoint 24))) 35 := L 5
    have hloop₂_1 :
        cohomologyMap ψ₂ 33
          (loopClass S σ ι 32 d₂.J (by omega) ((u₂.univ 32 (by omega)).kMap (emBasepoint 32)) ⟨1, by omega⟩) =
        S.sq 9 24 (L 0) + L4 := by
      have hc : (emSpaceCast (rfl : 32 + 2 ^ (⟨1, by omega⟩ : Fin (d₂.J + 1)).1 = 34)).comp
          ((emProdProj 32 d₂.J ⟨1, by omega⟩).comp h₂) = c34 := by
        ext x; rfl
      have hlp := loopClass_pullback_hofib hσ ι (by omega : 1 ≤ 32)
        k''.kMap (u₂.univ 32 (by omega)).kMap (emBasepoint 24) (emBasepoint 32)
        b₃₂ h₂ H₂ p₃₂ ⟨1, by omega⟩ 33 34 (by omega) rfl rfl c34 hc
      refine hlp.trans ?_
      rw [hc34', map_add, map_add, map_add]
      exact congrArg₂ (· + ·)
        (sixLoop_pullback_sq hS hσ ι (k''.kMap (emBasepoint 24)) 0 9)
        (sixLoop_pullback_proj ι (k''.kMap (emBasepoint 24)) 4)
    have hloop₂_2 :
        cohomologyMap ψ₂ 35
          (loopClass S σ ι 32 d₂.J (by omega) ((u₂.univ 32 (by omega)).kMap (emBasepoint 32)) ⟨2, by omega⟩) =
        S.sq 11 24 (L 0) + S.sq 10 25 (L 1) + L5 := by
      have hc : (emSpaceCast (rfl : 32 + 2 ^ (⟨2, by omega⟩ : Fin (d₂.J + 1)).1 = 36)).comp
          ((emProdProj 32 d₂.J ⟨2, by omega⟩).comp h₂) = c36 := by
        ext x; rfl
      have hlp := loopClass_pullback_hofib hσ ι (by omega : 1 ≤ 32)
        k''.kMap (u₂.univ 32 (by omega)).kMap (emBasepoint 24) (emBasepoint 32)
        b₃₂ h₂ H₂ p₃₂ ⟨2, by omega⟩ 35 36 (by omega) rfl rfl c36 hc
      refine hlp.trans ?_
      rw [hc36', map_add, map_add, map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·)
        (congrArg₂ (· + ·)
          (sixLoop_pullback_sq hS hσ ι (k''.kMap (emBasepoint 24)) 0 11)
          (sixLoop_pullback_sq hS hσ ι (k''.kMap (emBasepoint 24)) 1 10))
        (sixLoop_pullback_proj ι (k''.kMap (emBasepoint 24)) 5)
    let r0 : Fin (d₂.J + 1) := ⟨0, by omega⟩
    let r1 : Fin (d₂.J + 1) := ⟨1, by omega⟩
    let r2 : Fin (d₂.J + 1) := ⟨2, by omega⟩
    have huniv : (Finset.univ : Finset (Fin (d₂.J + 1))) = {r0, r1, r2} := by
      ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have := r.2
      have h : r.1 = 0 ∨ r.1 = 1 ∨ r.1 = 2 := by omega
      rcases h with h | h | h
      · left; exact Fin.ext h
      · right; left; exact Fin.ext h
      · right; right; exact Fin.ext h
    have hr01 : r0 ∉ ({r1, r2} : Finset (Fin (d₂.J + 1))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, r0, r1, r2]; omega
    have hr12 : r1 ∉ ({r2} : Finset (Fin (d₂.J + 1))) := by
      simp only [Finset.mem_singleton, Fin.ext_iff, r1, r2]; omega
    rw [huniv, Finset.sum_insert hr01, Finset.sum_insert hr12, Finset.sum_singleton]
    have hz0 : d₂.z 0 ∈ steenrodDegreePiece 4 := by have h := (d₂.hN 0).2; rw [hN2] at h; exact h
    have hz1 : d₂.z 1 ∈ steenrodDegreePiece 3 := by have h := (d₂.hN 1).2; rw [hN2] at h; exact h
    have hz2 : d₂.z 2 ∈ steenrodDegreePiece 1 := by have h := (d₂.hN 2).2; rw [hN2] at h; exact h
    have ht0 : cohomologyCast (by omega : 32 + (d₂.N - 1) = 36)
        (cohomologyMap ψ₂ (32 + (d₂.N - 1))
          (coefActLow S α d₂.z d₂.N d₂.hN 32 0 (by omega)
            (loopClass S σ ι 32 d₂.J (by omega) ((u₂.univ 32 (by omega)).kMap (emBasepoint 32)) r0))) =
        α.act 4 ⟨d₂.z 0, hz0⟩ 32 (L 3) := by
      unfold coefActLow
      rw [cohomologyMap_cast, cohomologyCast_comp, ← hα.act_natural]
      have hlp : cohomologyMap ψ₂ (32 + 2 ^ 0 - 1)
          (loopClass S σ ι 32 d₂.J (by omega) ((u₂.univ 32 (by omega)).kMap (emBasepoint 32)) r0) = L 3 := hloop₂_0
      rw [hlp]
      exact act_cast_deg_eq (by omega : d₂.N - 2 ^ 0 = 4) rfl _ hz0 (L 3) (L 3) rfl
    have ht1 : cohomologyCast (by omega : 32 + (d₂.N - 1) = 36)
        (cohomologyMap ψ₂ (32 + (d₂.N - 1))
          (coefActLow S α d₂.z d₂.N d₂.hN 32 1 (by omega)
            (loopClass S σ ι 32 d₂.J (by omega) ((u₂.univ 32 (by omega)).kMap (emBasepoint 32)) r1))) =
        α.act 12 ⟨d₂.z 1 * Sq 9, mul_sq_mem_of hz1 (c := 12) rfl⟩ 24 (L 0) +
        α.act 3 ⟨d₂.z 1, hz1⟩ 33 L4 := by
      unfold coefActLow
      rw [cohomologyMap_cast, cohomologyCast_comp, ← hα.act_natural]
      have hlp : cohomologyMap ψ₂ (32 + 2 ^ 1 - 1)
          (loopClass S σ ι 32 d₂.J (by omega) ((u₂.univ 32 (by omega)).kMap (emBasepoint 32)) r1) =
          S.sq 9 24 (L 0) + L4 := hloop₂_1
      rw [hlp, map_add, map_add]
      exact congrArg₂ (· + ·)
        (act_cast_sq_comp_deg hα (by omega : d₂.N - 2 ^ 1 = 3) (c := 12) rfl
          (by omega : (24 + 9) + (d₂.N - 2 ^ 1) = 36) (by omega : 24 + 12 = 36) _ hz1 (L 0))
        (act_cast_deg_eq (by omega : d₂.N - 2 ^ 1 = 3) rfl _ hz1 L4 L4 rfl)
    have ht2 : cohomologyCast (by omega : 32 + (d₂.N - 1) = 36)
        (cohomologyMap ψ₂ (32 + (d₂.N - 1))
          (coefActLow S α d₂.z d₂.N d₂.hN 32 2 (by omega)
            (loopClass S σ ι 32 d₂.J (by omega) ((u₂.univ 32 (by omega)).kMap (emBasepoint 32)) r2))) =
        α.act 12 ⟨d₂.z 2 * Sq 11, mul_sq_mem_of hz2 (c := 12) rfl⟩ 24 (L 0) +
        α.act 11 ⟨d₂.z 2 * Sq 10, mul_sq_mem_of hz2 (c := 11) rfl⟩ 25 (L 1) +
        α.act 1 ⟨d₂.z 2, hz2⟩ 35 L5 := by
      unfold coefActLow
      rw [cohomologyMap_cast, cohomologyCast_comp, ← hα.act_natural]
      have hlp : cohomologyMap ψ₂ (32 + 2 ^ 2 - 1)
          (loopClass S σ ι 32 d₂.J (by omega) ((u₂.univ 32 (by omega)).kMap (emBasepoint 32)) r2) =
          S.sq 11 24 (L 0) + S.sq 10 25 (L 1) + L5 := hloop₂_2
      rw [hlp, map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·)
        (congrArg₂ (· + ·)
          (act_cast_sq_comp_deg hα (by omega : d₂.N - 2 ^ 2 = 1) (c := 12) rfl
            (by omega : (24 + 11) + (d₂.N - 2 ^ 2) = 36) (by omega : 24 + 12 = 36) _ hz2 (L 0))
          (act_cast_sq_comp_deg hα (by omega : d₂.N - 2 ^ 2 = 1) (c := 11) rfl
            (by omega : (25 + 10) + (d₂.N - 2 ^ 2) = 36) (by omega : 25 + 11 = 36) _ hz2 (L 1)))
        (act_cast_deg_eq (by omega : d₂.N - 2 ^ 2 = 1) rfl _ hz2 L5 L5 rfl)
    rw [ht0, ht1, ht2, Fin.sum_univ_six]
    change _ =
      α.act 12 ⟨d₂.z 1 * Sq 9 + d₂.z 2 * Sq 11, rho2_deg d₂ 0⟩ 24 (L 0) +
      α.act 11 ⟨d₂.z 2 * Sq 10, rho2_deg d₂ 1⟩ 25 (L 1) +
      α.act 9 ⟨0, rho2_deg d₂ 2⟩ 27 (L 2) +
      α.act 4 ⟨d₂.z 0, rho2_deg d₂ 3⟩ 32 (L 3) +
      α.act 3 ⟨d₂.z 1, rho2_deg d₂ 4⟩ 33 (L 4) +
      α.act 1 ⟨d₂.z 2, rho2_deg d₂ 5⟩ 35 (L 5)
    have h0_eq : (⟨d₂.z 1 * Sq 9 + d₂.z 2 * Sq 11, rho2_deg d₂ 0⟩ : ↥(steenrodDegreePiece 12)) =
        ⟨d₂.z 1 * Sq 9, mul_sq_mem_of hz1 (c := 12) rfl⟩ +
        ⟨d₂.z 2 * Sq 11, mul_sq_mem_of hz2 (c := 12) rfl⟩ := rfl
    have h2_eq : (⟨0, rho2_deg d₂ 2⟩ : ↥(steenrodDegreePiece 9)) = 0 := rfl
    rw [h0_eq, hα.act_add, h2_eq, act_zero_elem hα]
    abel

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.BuildF12
