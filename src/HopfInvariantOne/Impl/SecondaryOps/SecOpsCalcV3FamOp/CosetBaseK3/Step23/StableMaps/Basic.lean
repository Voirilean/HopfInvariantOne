import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.BuildF12

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Basic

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
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.BuildF12

noncomputable section

set_option maxHeartbeats 800000 in
private lemma build_f3
    (hHomotopy : EMSpaceHomotopicOfCohomEq)
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (k'' : SixStageBase S ι 24)
    (d₃ : StdCycle S α 3) (u₃ : UniversalCosetOp S α σ ι 3 (by omega) d₃)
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
      cohomologyMap (emSixProdProj 24 5) 36 (ι.ι 36))
    (c40 : C(K6, emSpace 40))
    (hc40' : cohomologyMap c40 40 (ι.ι 40) =
      S.sq 15 25 (cohomologyMap (emSixProdProj 24 0) 25 (ι.ι 25)) +
      S.sq 14 26 (cohomologyMap (emSixProdProj 24 1) 26 (ι.ι 26)) +
      S.sq 12 28 (cohomologyMap (emSixProdProj 24 2) 28 (ι.ι 28))) :
    ∃ f₃ : C(HomotopyFiber k''.kMap (k''.kMap (emBasepoint 24)),
             HomotopyFiber (u₃.univ 32 (by omega)).kMap
               ((u₃.univ 32 (by omega)).kMap (emBasepoint 32))),
      cohomologyMap ((homotopyFiberProj (u₃.univ 32 (by omega)).kMap
          ((u₃.univ 32 (by omega)).kMap (emBasepoint 32))).comp f₃) 32 (ι.ι 32) =
        cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint 24))) 32 (S.sq 8 24 (ι.ι 24)) ∧
      cohomologyCast (by have h := d₃.hNk; omega : 32 + (d₃.N - 1) = 40)
        (cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint 24)) (32 + (d₃.N - 1))
          (cohomologyMap f₃ (32 + (d₃.N - 1)) (u₃.univ 32 (by omega)).φ)) =
      ∑ i : Fin 6,
        cohomologyCast (by have := deg6_pos i; have := deg6_le i; omega :
            (24 + deg6 i - 1) + (17 - deg6 i) = 40)
          (α.act (17 - deg6 i) ⟨rho3 d₃.z i, rho3_deg d₃ i⟩ (24 + deg6 i - 1)
            (sixLoopClass S σ ι 24 (by omega) (k''.kMap (emBasepoint 24)) i)) := by
  have hJ3 : d₃.J = 3 := d₃.hJk
  have hN3 : d₃.N = 9 := by rw [d₃.hNk]; norm_num
  let h₃_coord : (r : Fin (d₃.J + 1)) → C(K6, emSpace (32 + 2 ^ r.1)) := fun r =>
    if hr0 : r.1 = 0 then
      (emSpaceCast (by rw [hr0]; rfl : 33 = 32 + 2 ^ r.1)).comp c33
    else if hr1 : r.1 = 1 then
      (emSpaceCast (by rw [hr1]; rfl : 34 = 32 + 2 ^ r.1)).comp c34
    else if hr2 : r.1 = 2 then
      (emSpaceCast (by rw [hr2]; rfl : 36 = 32 + 2 ^ r.1)).comp c36
    else
      (emSpaceCast (by
        have := r.2
        have h3 : r.1 = 3 := by omega
        rw [h3]; rfl : 40 = 32 + 2 ^ r.1)).comp c40
  let h₃ : C(K6, ∀ r : Fin (d₃.J + 1), emSpace (32 + 2 ^ r.1)) :=
    ⟨fun x r => h₃_coord r x, continuous_pi fun r => (h₃_coord r).continuous⟩
  have hH₃_coord : ∀ r : Fin (d₃.J + 1),
      ContinuousMap.Homotopic
        ((ContinuousMap.eval r).comp (h₃.comp k''.kMap))
        ((ContinuousMap.eval r).comp ((u₃.univ 32 (by omega)).kMap.comp b₃₂)) := by
    rintro ⟨rv, hrv⟩
    apply hHomotopy ι 24 (32 + 2 ^ rv) (by omega) (Nat.le_trans (by decide : 1 ≤ 32) (Nat.le_add_right 32 _))
    have hR : cohomologyMap ((ContinuousMap.eval ⟨rv, hrv⟩).comp
        ((u₃.univ 32 (by omega)).kMap.comp b₃₂)) (32 + 2 ^ rv) (ι.ι (32 + 2 ^ rv)) =
        S.sq (2 ^ rv) 32 (S.sq 8 24 (ι.ι 24)) := by
      have h1 : (ContinuousMap.eval ⟨rv, hrv⟩).comp ((u₃.univ 32 (by omega)).kMap.comp b₃₂) =
          ((emProdProj 32 d₃.J ⟨rv, hrv⟩).comp (u₃.univ 32 (by omega)).kMap).comp b₃₂ := rfl
      rw [h1, cohomologyMap_comp, LinearMap.comp_apply, (u₃.univ 32 (by omega)).hkMap ⟨rv, hrv⟩,
        ← hS.natural, hb₃₂]
    rw [hR]
    change cohomologyMap ((h₃_coord ⟨rv, hrv⟩).comp k''.kMap) (32 + 2 ^ rv) (ι.ι (32 + 2 ^ rv)) = _
    dsimp only [h₃_coord]
    split_ifs with hr0 hr1 hr2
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
    · rw [ContinuousMap.comp_assoc, emSpaceCast_cohom_comp]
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
    · have hr3 : rv = 3 := by omega
      rw [ContinuousMap.comp_assoc, emSpaceCast_cohom_comp]
      have hlhs : cohomologyMap (c40.comp k''.kMap) 40 (ι.ι 40) =
          S.sq 15 25 (S.sq 1 24 (ι.ι 24)) + S.sq 14 26 (S.sq 2 24 (ι.ι 24)) + S.sq 12 28 (S.sq 4 24 (ι.ι 24)) := by
        rw [cohomologyMap_comp, LinearMap.comp_apply, hc40', map_add, map_add,
          ← hS.natural 15 _ 25, ← hS.natural 14 _ 26, ← hS.natural 12 _ 28]
        have hk0 : cohomologyMap k''.kMap 25 (cohomologyMap (emSixProdProj 24 0) 25 (ι.ι 25)) = S.sq 1 24 (ι.ι 24) :=
          kMap_proj_cohom k'' 0
        have hk1 : cohomologyMap k''.kMap 26 (cohomologyMap (emSixProdProj 24 1) 26 (ι.ι 26)) = S.sq 2 24 (ι.ι 24) :=
          kMap_proj_cohom k'' 1
        have hk2 : cohomologyMap k''.kMap 28 (cohomologyMap (emSixProdProj 24 2) 28 (ι.ι 28)) = S.sq 4 24 (ι.ι 24) :=
          kMap_proj_cohom k'' 2
        rw [hk0, hk1, hk2]
      rw [hlhs]; subst hr3; exact (sq8_sq8_24 hα (ι.ι 24)).symm
  let H₃ := piHomotopy hH₃_coord
  obtain ⟨p₃₂⟩ := emSpace_path (by omega : 1 ≤ 32) (emBasepoint 32) (b₃₂ (emBasepoint 24))
  let f₃ := hofibMapOfSquare k''.kMap (u₃.univ 32 (by omega)).kMap
    (emBasepoint 24) (emBasepoint 32) b₃₂ h₃ H₃ p₃₂
  refine ⟨f₃, ?_, ?_⟩
  · rw [hofibMapOfSquare_proj, cohomologyMap_comp, LinearMap.comp_apply, hb₃₂]
  · obtain ⟨Hincl⟩ := hofibMapOfSquare_incl_homotopic k''.kMap (u₃.univ 32 (by omega)).kMap
      (emBasepoint 24) (emBasepoint 32) b₃₂ h₃ H₃ p₃₂
    let ψ₃ := (loopConj (baseBridge k''.kMap (u₃.univ 32 (by omega)).kMap
        (emBasepoint 24) (emBasepoint 32) b₃₂ h₃ H₃ p₃₂)
      (baseBridge_zero _ _ _ _ _ _ _ _) (baseBridge_one _ _ _ _ _ _ _ _)).comp
        (loopMapOf h₃ (k''.kMap (emBasepoint 24)))
    have hpull : cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint 24)) (32 + (d₃.N - 1))
        (cohomologyMap f₃ (32 + (d₃.N - 1)) (u₃.univ 32 (by omega)).φ) =
        cohomologyMap ψ₃ (32 + (d₃.N - 1))
          (cohomologyMap (homotopyFiberIncl (u₃.univ 32 (by omega)).kMap (emBasepoint 32))
            (32 + (d₃.N - 1)) (u₃.univ 32 (by omega)).φ) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, homotopy_invariance Hincl,
        cohomologyMap_comp, LinearMap.comp_apply]
    rw [hpull, (u₃.univ 32 (by omega)).hφ_fiber, map_sum, map_sum]
    let L := fun i : Fin 6 => sixLoopClass S σ ι 24 (by omega) (k''.kMap (emBasepoint 24)) i
    have hloop₃_0 :
        cohomologyMap ψ₃ 32
          (loopClass S σ ι 32 d₃.J (by omega) ((u₃.univ 32 (by omega)).kMap (emBasepoint 32)) ⟨0, by omega⟩) =
        L 3 := by
      unfold loopClass
      have hpl := hofibMapOfSquare_pullback_loop hσ k''.kMap (u₃.univ 32 (by omega)).kMap
        (emBasepoint 24) (emBasepoint 32) b₃₂ h₃ H₃ p₃₂
        (q := 32) (by omega)
        (cohomologyCast rfl (cohomologyMap (emProdProj 32 d₃.J ⟨0, by omega⟩) 33 (ι.ι 33)))
      have heq : cohomologyMap ((emProdProj 32 d₃.J ⟨0, by omega⟩).comp
          (evalLoop _ ((u₃.univ 32 (by omega)).kMap (emBasepoint 32)))) 33 (ι.ι 33) =
          cohomologyMap (evalLoop _ ((u₃.univ 32 (by omega)).kMap (emBasepoint 32))) 33
            (cohomologyMap (emProdProj 32 d₃.J ⟨0, by omega⟩) 33 (ι.ι 33)) := by
        rw [cohomologyMap_comp]; rfl
      change cohomologyMap ψ₃ 32 ((σ.susp 32 _).symm
        (cohomologyCast rfl (cohomologyMap ((emProdProj 32 d₃.J ⟨0, by omega⟩).comp
          (evalLoop _ ((u₃.univ 32 (by omega)).kMap (emBasepoint 32)))) 33 (ι.ι 33)))) = L 3
      rw [heq]
      change cohomologyMap ψ₃ 32 ((σ.susp 32 _).symm
        (cohomologyMap (evalLoop _ ((u₃.univ 32 (by omega)).kMap (emBasepoint 32))) 33
          (cohomologyCast rfl (cohomologyMap (emProdProj 32 d₃.J ⟨0, by omega⟩) 33 (ι.ι 33))))) = L 3
      rw [hpl, cohomologyMap_cast, ← LinearMap.comp_apply, ← cohomologyMap_comp]
      change (σ.susp 32 _).symm (cohomologyCast rfl
        (cohomologyMap (evalLoop K6 (k''.kMap (emBasepoint 24))) 33 (cohomologyMap c33 33 (ι.ι 33)))) = L 3
      rw [hc33]
      exact sixLoop_pullback_proj ι (k''.kMap (emBasepoint 24)) 3
    let L4 : SingCohomology (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K6 (k''.kMap (emBasepoint 24))) 33 := L 4
    let L5 : SingCohomology (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K6 (k''.kMap (emBasepoint 24))) 35 := L 5
    have hloop₃_1 :
        cohomologyMap ψ₃ 33
          (loopClass S σ ι 32 d₃.J (by omega) ((u₃.univ 32 (by omega)).kMap (emBasepoint 32)) ⟨1, by omega⟩) =
        S.sq 9 24 (L 0) + L4 := by
      have hc : (emSpaceCast (rfl : 32 + 2 ^ (⟨1, by omega⟩ : Fin (d₃.J + 1)).1 = 34)).comp
          ((emProdProj 32 d₃.J ⟨1, by omega⟩).comp h₃) = c34 := by
        ext x; rfl
      have hlp := loopClass_pullback_hofib hσ ι (by omega : 1 ≤ 32)
        k''.kMap (u₃.univ 32 (by omega)).kMap (emBasepoint 24) (emBasepoint 32)
        b₃₂ h₃ H₃ p₃₂ ⟨1, by omega⟩ 33 34 (by omega) rfl rfl c34 hc
      refine hlp.trans ?_
      rw [hc34', map_add, map_add, map_add]
      exact congrArg₂ (· + ·)
        (sixLoop_pullback_sq hS hσ ι (k''.kMap (emBasepoint 24)) 0 9)
        (sixLoop_pullback_proj ι (k''.kMap (emBasepoint 24)) 4)
    have hloop₃_2 :
        cohomologyMap ψ₃ 35
          (loopClass S σ ι 32 d₃.J (by omega) ((u₃.univ 32 (by omega)).kMap (emBasepoint 32)) ⟨2, by omega⟩) =
        S.sq 11 24 (L 0) + S.sq 10 25 (L 1) + L5 := by
      have hc : (emSpaceCast (rfl : 32 + 2 ^ (⟨2, by omega⟩ : Fin (d₃.J + 1)).1 = 36)).comp
          ((emProdProj 32 d₃.J ⟨2, by omega⟩).comp h₃) = c36 := by
        ext x; rfl
      have hlp := loopClass_pullback_hofib hσ ι (by omega : 1 ≤ 32)
        k''.kMap (u₃.univ 32 (by omega)).kMap (emBasepoint 24) (emBasepoint 32)
        b₃₂ h₃ H₃ p₃₂ ⟨2, by omega⟩ 35 36 (by omega) rfl rfl c36 hc
      refine hlp.trans ?_
      rw [hc36', map_add, map_add, map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·)
        (congrArg₂ (· + ·)
          (sixLoop_pullback_sq hS hσ ι (k''.kMap (emBasepoint 24)) 0 11)
          (sixLoop_pullback_sq hS hσ ι (k''.kMap (emBasepoint 24)) 1 10))
        (sixLoop_pullback_proj ι (k''.kMap (emBasepoint 24)) 5)
    have hloop₃_3 :
        cohomologyMap ψ₃ 39
          (loopClass S σ ι 32 d₃.J (by omega) ((u₃.univ 32 (by omega)).kMap (emBasepoint 32)) ⟨3, by omega⟩) =
        S.sq 15 24 (L 0) + S.sq 14 25 (L 1) + S.sq 12 27 (L 2) := by
      have hc : (emSpaceCast (rfl : 32 + 2 ^ (⟨3, by omega⟩ : Fin (d₃.J + 1)).1 = 40)).comp
          ((emProdProj 32 d₃.J ⟨3, by omega⟩).comp h₃) = c40 := by
        ext x; rfl
      have hlp := loopClass_pullback_hofib hσ ι (by omega : 1 ≤ 32)
        k''.kMap (u₃.univ 32 (by omega)).kMap (emBasepoint 24) (emBasepoint 32)
        b₃₂ h₃ H₃ p₃₂ ⟨3, by omega⟩ 39 40 (by omega) rfl rfl c40 hc
      refine hlp.trans ?_
      rw [hc40', map_add, map_add, map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·)
        (congrArg₂ (· + ·)
          (sixLoop_pullback_sq hS hσ ι (k''.kMap (emBasepoint 24)) 0 15)
          (sixLoop_pullback_sq hS hσ ι (k''.kMap (emBasepoint 24)) 1 14))
        (sixLoop_pullback_sq hS hσ ι (k''.kMap (emBasepoint 24)) 2 12)
    let r0 : Fin (d₃.J + 1) := ⟨0, by omega⟩
    let r1 : Fin (d₃.J + 1) := ⟨1, by omega⟩
    let r2 : Fin (d₃.J + 1) := ⟨2, by omega⟩
    let r3 : Fin (d₃.J + 1) := ⟨3, by omega⟩
    have huniv : (Finset.univ : Finset (Fin (d₃.J + 1))) = {r0, r1, r2, r3} := by
      ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have := r.2
      have h : r.1 = 0 ∨ r.1 = 1 ∨ r.1 = 2 ∨ r.1 = 3 := by omega
      rcases h with h | h | h | h
      · left; exact Fin.ext h
      · right; left; exact Fin.ext h
      · right; right; left; exact Fin.ext h
      · right; right; right; exact Fin.ext h
    have hr01 : r0 ∉ ({r1, r2, r3} : Finset (Fin (d₃.J + 1))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, r0, r1, r2, r3]; omega
    have hr12 : r1 ∉ ({r2, r3} : Finset (Fin (d₃.J + 1))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, r1, r2, r3]; omega
    have hr23 : r2 ∉ ({r3} : Finset (Fin (d₃.J + 1))) := by
      simp only [Finset.mem_singleton, Fin.ext_iff, r2, r3]; omega
    rw [huniv, Finset.sum_insert hr01, Finset.sum_insert hr12,
      Finset.sum_insert hr23, Finset.sum_singleton]
    have hz0 : d₃.z 0 ∈ steenrodDegreePiece 8 := by have h := (d₃.hN 0).2; rw [hN3] at h; exact h
    have hz1 : d₃.z 1 ∈ steenrodDegreePiece 7 := by have h := (d₃.hN 1).2; rw [hN3] at h; exact h
    have hz2 : d₃.z 2 ∈ steenrodDegreePiece 5 := by have h := (d₃.hN 2).2; rw [hN3] at h; exact h
    have hz3 : d₃.z 3 ∈ steenrodDegreePiece 1 := by have h := (d₃.hN 3).2; rw [hN3] at h; exact h
    have ht0 : cohomologyCast (by omega : 32 + (d₃.N - 1) = 40)
        (cohomologyMap ψ₃ (32 + (d₃.N - 1))
          (coefActLow S α d₃.z d₃.N d₃.hN 32 0 (by omega)
            (loopClass S σ ι 32 d₃.J (by omega) ((u₃.univ 32 (by omega)).kMap (emBasepoint 32)) r0))) =
        α.act 8 ⟨d₃.z 0, hz0⟩ 32 (L 3) := by
      unfold coefActLow
      rw [cohomologyMap_cast, cohomologyCast_comp, ← hα.act_natural]
      have hlp : cohomologyMap ψ₃ (32 + 2 ^ 0 - 1)
          (loopClass S σ ι 32 d₃.J (by omega) ((u₃.univ 32 (by omega)).kMap (emBasepoint 32)) r0) = L 3 := hloop₃_0
      rw [hlp]
      exact act_cast_deg_eq (by omega : d₃.N - 2 ^ 0 = 8) rfl _ hz0 (L 3) (L 3) rfl
    have ht1 : cohomologyCast (by omega : 32 + (d₃.N - 1) = 40)
        (cohomologyMap ψ₃ (32 + (d₃.N - 1))
          (coefActLow S α d₃.z d₃.N d₃.hN 32 1 (by omega)
            (loopClass S σ ι 32 d₃.J (by omega) ((u₃.univ 32 (by omega)).kMap (emBasepoint 32)) r1))) =
        α.act 16 ⟨d₃.z 1 * Sq 9, mul_sq_mem_of hz1 (c := 16) rfl⟩ 24 (L 0) +
        α.act 7 ⟨d₃.z 1, hz1⟩ 33 L4 := by
      unfold coefActLow
      rw [cohomologyMap_cast, cohomologyCast_comp, ← hα.act_natural]
      have hlp : cohomologyMap ψ₃ (32 + 2 ^ 1 - 1)
          (loopClass S σ ι 32 d₃.J (by omega) ((u₃.univ 32 (by omega)).kMap (emBasepoint 32)) r1) =
          S.sq 9 24 (L 0) + L4 := hloop₃_1
      rw [hlp, map_add, map_add]
      exact congrArg₂ (· + ·)
        (act_cast_sq_comp_deg hα (by omega : d₃.N - 2 ^ 1 = 7) (c := 16) rfl
          (by omega : (24 + 9) + (d₃.N - 2 ^ 1) = 40) (by omega : 24 + 16 = 40) _ hz1 (L 0))
        (act_cast_deg_eq (by omega : d₃.N - 2 ^ 1 = 7) rfl _ hz1 L4 L4 rfl)
    have ht2 : cohomologyCast (by omega : 32 + (d₃.N - 1) = 40)
        (cohomologyMap ψ₃ (32 + (d₃.N - 1))
          (coefActLow S α d₃.z d₃.N d₃.hN 32 2 (by omega)
            (loopClass S σ ι 32 d₃.J (by omega) ((u₃.univ 32 (by omega)).kMap (emBasepoint 32)) r2))) =
        α.act 16 ⟨d₃.z 2 * Sq 11, mul_sq_mem_of hz2 (c := 16) rfl⟩ 24 (L 0) +
        α.act 15 ⟨d₃.z 2 * Sq 10, mul_sq_mem_of hz2 (c := 15) rfl⟩ 25 (L 1) +
        α.act 5 ⟨d₃.z 2, hz2⟩ 35 L5 := by
      unfold coefActLow
      rw [cohomologyMap_cast, cohomologyCast_comp, ← hα.act_natural]
      have hlp : cohomologyMap ψ₃ (32 + 2 ^ 2 - 1)
          (loopClass S σ ι 32 d₃.J (by omega) ((u₃.univ 32 (by omega)).kMap (emBasepoint 32)) r2) =
          S.sq 11 24 (L 0) + S.sq 10 25 (L 1) + L5 := hloop₃_2
      rw [hlp, map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·)
        (congrArg₂ (· + ·)
          (act_cast_sq_comp_deg hα (by omega : d₃.N - 2 ^ 2 = 5) (c := 16) rfl
            (by omega : (24 + 11) + (d₃.N - 2 ^ 2) = 40) (by omega : 24 + 16 = 40) _ hz2 (L 0))
          (act_cast_sq_comp_deg hα (by omega : d₃.N - 2 ^ 2 = 5) (c := 15) rfl
            (by omega : (25 + 10) + (d₃.N - 2 ^ 2) = 40) (by omega : 25 + 15 = 40) _ hz2 (L 1)))
        (act_cast_deg_eq (by omega : d₃.N - 2 ^ 2 = 5) rfl _ hz2 L5 L5 rfl)
    have ht3 : cohomologyCast (by omega : 32 + (d₃.N - 1) = 40)
        (cohomologyMap ψ₃ (32 + (d₃.N - 1))
          (coefActLow S α d₃.z d₃.N d₃.hN 32 3 (by omega)
            (loopClass S σ ι 32 d₃.J (by omega) ((u₃.univ 32 (by omega)).kMap (emBasepoint 32)) r3))) =
        α.act 16 ⟨d₃.z 3 * Sq 15, mul_sq_mem_of hz3 (c := 16) rfl⟩ 24 (L 0) +
        α.act 15 ⟨d₃.z 3 * Sq 14, mul_sq_mem_of hz3 (c := 15) rfl⟩ 25 (L 1) +
        α.act 13 ⟨d₃.z 3 * Sq 12, mul_sq_mem_of hz3 (c := 13) rfl⟩ 27 (L 2) := by
      unfold coefActLow
      rw [cohomologyMap_cast, cohomologyCast_comp, ← hα.act_natural]
      have hlp : cohomologyMap ψ₃ (32 + 2 ^ 3 - 1)
          (loopClass S σ ι 32 d₃.J (by omega) ((u₃.univ 32 (by omega)).kMap (emBasepoint 32)) r3) =
          S.sq 15 24 (L 0) + S.sq 14 25 (L 1) + S.sq 12 27 (L 2) := hloop₃_3
      rw [hlp, map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·)
        (congrArg₂ (· + ·)
          (act_cast_sq_comp_deg hα (by omega : d₃.N - 2 ^ 3 = 1) (c := 16) rfl
            (by omega : (24 + 15) + (d₃.N - 2 ^ 3) = 40) (by omega : 24 + 16 = 40) _ hz3 (L 0))
          (act_cast_sq_comp_deg hα (by omega : d₃.N - 2 ^ 3 = 1) (c := 15) rfl
            (by omega : (25 + 14) + (d₃.N - 2 ^ 3) = 40) (by omega : 25 + 15 = 40) _ hz3 (L 1)))
        (act_cast_sq_comp_deg hα (by omega : d₃.N - 2 ^ 3 = 1) (c := 13) rfl
          (by omega : (27 + 12) + (d₃.N - 2 ^ 3) = 40) (by omega : 27 + 13 = 40) _ hz3 (L 2))
    rw [ht0, ht1, ht2, ht3, Fin.sum_univ_six]
    change _ =
      α.act 16 ⟨d₃.z 1 * Sq 9 + d₃.z 2 * Sq 11 + d₃.z 3 * Sq 15, rho3_deg d₃ 0⟩ 24 (L 0) +
      α.act 15 ⟨d₃.z 2 * Sq 10 + d₃.z 3 * Sq 14, rho3_deg d₃ 1⟩ 25 (L 1) +
      α.act 13 ⟨d₃.z 3 * Sq 12, rho3_deg d₃ 2⟩ 27 (L 2) +
      α.act 8 ⟨d₃.z 0, rho3_deg d₃ 3⟩ 32 (L 3) +
      α.act 7 ⟨d₃.z 1, rho3_deg d₃ 4⟩ 33 (L 4) +
      α.act 5 ⟨d₃.z 2, rho3_deg d₃ 5⟩ 35 (L 5)
    have h0_eq : (⟨d₃.z 1 * Sq 9 + d₃.z 2 * Sq 11 + d₃.z 3 * Sq 15, rho3_deg d₃ 0⟩ : ↥(steenrodDegreePiece 16)) =
        ⟨d₃.z 1 * Sq 9, mul_sq_mem_of hz1 (c := 16) rfl⟩ +
        ⟨d₃.z 2 * Sq 11, mul_sq_mem_of hz2 (c := 16) rfl⟩ +
        ⟨d₃.z 3 * Sq 15, mul_sq_mem_of hz3 (c := 16) rfl⟩ := rfl
    have h1_eq : (⟨d₃.z 2 * Sq 10 + d₃.z 3 * Sq 14, rho3_deg d₃ 1⟩ : ↥(steenrodDegreePiece 15)) =
        ⟨d₃.z 2 * Sq 10, mul_sq_mem_of hz2 (c := 15) rfl⟩ +
        ⟨d₃.z 3 * Sq 14, mul_sq_mem_of hz3 (c := 15) rfl⟩ := rfl
    rw [h0_eq, h1_eq, hα.act_add, hα.act_add, hα.act_add]
    abel

/-- Main reduction theorem: `EMSpaceAddExists` and `EMSpaceHomotopicOfCohomEq` imply `Step23StableMaps`. -/
theorem step23StableMaps_of_split
    (hAdd : EMSpaceAddExists)
    (hHomotopy : EMSpaceHomotopicOfCohomEq) :
    Step23StableMaps := by
  intro S α σ hS hα hσ ι
  refine ⟨sixStageBase_exists S ι, fun k'' d₂ d₃ u₂ u₃ => ?_⟩
  obtain ⟨b₃₂, hb₃₂⟩ := rep_on_emSpace ι (by omega : 1 ≤ 32) (S.sq 8 24 (ι.ι 24))
  obtain ⟨mSq9, hmSq9⟩ := rep_on_emSpace ι (by omega : 1 ≤ 34) (S.sq 9 25 (ι.ι 25))
  obtain ⟨mSq11, hmSq11⟩ := rep_on_emSpace ι (by omega : 1 ≤ 36) (S.sq 11 25 (ι.ι 25))
  obtain ⟨mSq10, hmSq10⟩ := rep_on_emSpace ι (by omega : 1 ≤ 36) (S.sq 10 26 (ι.ι 26))
  obtain ⟨mSq15, hmSq15⟩ := rep_on_emSpace ι (by omega : 1 ≤ 40) (S.sq 15 25 (ι.ι 25))
  obtain ⟨mSq14, hmSq14⟩ := rep_on_emSpace ι (by omega : 1 ≤ 40) (S.sq 14 26 (ι.ι 26))
  obtain ⟨mSq12, hmSq12⟩ := rep_on_emSpace ι (by omega : 1 ≤ 40) (S.sq 12 28 (ι.ι 28))
  let c33 : C(K6, emSpace 33) := emSixProdProj 24 3
  obtain ⟨c34, hc34⟩ := emSpace_add_map hAdd ι (by omega : 1 ≤ 34)
    (mSq9.comp (emSixProdProj 24 0)) (emSixProdProj 24 4)
  obtain ⟨c36_01, hc36_01⟩ := emSpace_add_map hAdd ι (by omega : 1 ≤ 36)
    (mSq11.comp (emSixProdProj 24 0)) (mSq10.comp (emSixProdProj 24 1))
  obtain ⟨c36, hc36⟩ := emSpace_add_map hAdd ι (by omega : 1 ≤ 36)
    c36_01 (emSixProdProj 24 5)
  obtain ⟨c40_01, hc40_01⟩ := emSpace_add_map hAdd ι (by omega : 1 ≤ 40)
    (mSq15.comp (emSixProdProj 24 0)) (mSq14.comp (emSixProdProj 24 1))
  obtain ⟨c40, hc40⟩ := emSpace_add_map hAdd ι (by omega : 1 ≤ 40)
    c40_01 (mSq12.comp (emSixProdProj 24 2))
  have hc34' : cohomologyMap c34 34 (ι.ι 34) =
      S.sq 9 25 (cohomologyMap (emSixProdProj 24 0) 25 (ι.ι 25)) +
      cohomologyMap (emSixProdProj 24 4) 34 (ι.ι 34) := by
    rw [hc34, cohomologyMap_comp, LinearMap.comp_apply, hmSq9, ← hS.natural 9 _ 25]; rfl
  have hc36' : cohomologyMap c36 36 (ι.ι 36) =
      S.sq 11 25 (cohomologyMap (emSixProdProj 24 0) 25 (ι.ι 25)) +
      S.sq 10 26 (cohomologyMap (emSixProdProj 24 1) 26 (ι.ι 26)) +
      cohomologyMap (emSixProdProj 24 5) 36 (ι.ι 36) := by
    rw [hc36, hc36_01, cohomologyMap_comp, LinearMap.comp_apply, hmSq11, ← hS.natural 11 _ 25,
      cohomologyMap_comp, LinearMap.comp_apply, hmSq10, ← hS.natural 10 _ 26]; rfl
  have hc40' : cohomologyMap c40 40 (ι.ι 40) =
      S.sq 15 25 (cohomologyMap (emSixProdProj 24 0) 25 (ι.ι 25)) +
      S.sq 14 26 (cohomologyMap (emSixProdProj 24 1) 26 (ι.ι 26)) +
      S.sq 12 28 (cohomologyMap (emSixProdProj 24 2) 28 (ι.ι 28)) := by
    rw [hc40, hc40_01, cohomologyMap_comp, LinearMap.comp_apply, hmSq15, ← hS.natural 15 _ 25,
      cohomologyMap_comp, LinearMap.comp_apply, hmSq14, ← hS.natural 14 _ 26,
      cohomologyMap_comp, LinearMap.comp_apply, hmSq12, ← hS.natural 12 _ 28]; rfl
  obtain ⟨f₁, hf₁_base, hf₁_fiber⟩ := build_f1 hHomotopy hα hσ ι k'' d₂ u₂
  obtain ⟨f₂, hf₂_base, hf₂_fiber⟩ := build_f2 hHomotopy hS hα hσ ι k'' d₂ u₂ b₃₂ hb₃₂ c33 rfl c34 hc34' c36 hc36'
  obtain ⟨f₃, hf₃_base, hf₃_fiber⟩ := build_f3 hHomotopy hS hα hσ ι k'' d₃ u₃ b₃₂ hb₃₂ c33 rfl c34 hc34' c36 hc36' c40 hc40'
  exact ⟨⟨f₁, f₂, f₃, hf₁_base, hf₂_base, hf₃_base, hf₁_fiber, hf₂_fiber, hf₃_fiber⟩⟩

theorem step23StableMaps : Step23StableMaps :=
  step23StableMaps_of_split
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Add.Basic.emSpaceAddExists
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Homotopy.Basic.emSpaceHomotopicOfCohomEq

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Basic
