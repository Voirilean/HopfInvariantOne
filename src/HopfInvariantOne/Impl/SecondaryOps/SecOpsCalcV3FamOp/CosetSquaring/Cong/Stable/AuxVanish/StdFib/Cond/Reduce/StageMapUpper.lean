import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishStdFibCondSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Add.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Homotopy.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Maps.Aux

/-!
# Upper-half fibration map `E'' → E_z` for `M10M_SQFAM_COSET_SQ_AUXVANISH_STDFIB_REDUCE`

Constructs `build_f_upper` (`isUpper = true`) over `n = 4·2^{k+1}` by pulling back along
`Sq^{2^{k+1}}` and the Adem right-multiplication coordinate maps `c_j` (`0 ≤ j ≤ r`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Reduce.StageMapUpper

open scoped Classical
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableMapsSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.HofibSquare
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.HofibMap
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.AdemAux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Add.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Homotopy.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Maps.Aux

noncomputable section

set_option maxHeartbeats 800000 in
lemma build_f_upper
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (k : ℕ) (M : AdemRightMulMatrix k)
    (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1)))
    (r : ℕ) (hr_lo : 2 ≤ r) (hr_hi : r < k)
    (z : ℕ →₀ SteenrodAlgebra) (hz_deg : FreeHomogDeg z (2 ^ r + 1))
    (n : ℕ) (hn : n = 4 * 2 ^ (k + 1))
    (k_z : C(emSpace n, ∀ j : Fin (r + 1), emSpace (n + 2 ^ j.1)))
    (hk_z : ∀ j : Fin (r + 1),
      cohomologyMap ((emProdProj n r j).comp k_z) (n + 2 ^ j.1) (ι.ι (n + 2 ^ j.1)) =
        S.sq (2 ^ j.1) n (ι.ι n))
    (φ_z : SingCohomology (HomotopyFiber k_z (k_z (emBasepoint n))) (n + (2 ^ r + 1 - 1)))
    (hφ_fiber :
      cohomologyMap (homotopyFiberIncl k_z (emBasepoint n)) (n + (2 ^ r + 1 - 1)) φ_z =
        ∑ j : Fin (r + 1),
          coefActLow S α z (2 ^ r + 1) hz_deg n j.1
            (by have : 2 ^ j.1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega); omega)
            (loopClass S σ ι n r (by subst hn; have := Nat.two_pow_pos (k + 1); omega)
              (k_z (emBasepoint n)) j)) :
    ∃ f : C(HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))),
            HomotopyFiber k_z (k_z (emBasepoint n))),
      cohomologyMap ((homotopyFiberProj _ _).comp f) n (ι.ι n) =
        cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))) n
          (cohomologyCast (by omega : 3 * 2 ^ (k + 1) + 2 ^ (k + 1) = n)
            (S.sq (2 ^ (k + 1)) (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1))))) ∧
      cohomologyCast
          (by have := Nat.two_pow_pos r; have := Nat.two_pow_pos (k + 1)
              unfold auxStdDeg; simp only [↓reduceIte]; omega :
            n + (2 ^ r + 1 - 1) = 3 * 2 ^ (k + 1) + (auxStdDeg k r true - 1))
        (cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
          (n + (2 ^ r + 1 - 1)) (cohomologyMap f (n + (2 ^ r + 1 - 1)) φ_z)) =
      ∑ i : Fin (2 * (k + 1)),
        multiCoefAct S α k (3 * 2 ^ (k + 1)) (auxStdDeg k r true)
          (by have := auxStdDeg_bounds k r hr_lo hr_hi true; omega)
          (auxStdVec k M r hr_hi z true)
          (auxStdVec_deg k M r hr_hi z hz_deg true) i
          (multiLoopClass S σ ι k (3 * 2 ^ (k + 1))
            (by have := Nat.two_pow_pos (k + 1); omega)
            (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))) i) := by
  subst hn
  let m : ℕ := 3 * 2 ^ (k + 1)
  let m' : ℕ := 4 * 2 ^ (k + 1)
  have hm : 1 ≤ m := by dsimp [m]; have := Nat.two_pow_pos (k + 1); omega
  have hm' : 1 ≤ m' := by dsimp [m']; have := Nat.two_pow_pos (k + 1); omega
  let Ntot : ℕ := auxStdDeg k r true
  have hNtot : Ntot = 2 ^ (k + 1) + 2 ^ r + 1 := rfl
  let Dtot : ℕ := m + (Ntot - 1)
  obtain ⟨b, hb⟩ := rep_on_emSpace ι hm'
    (cohomologyCast (by omega : m + 2 ^ (k + 1) = m') (S.sq (2 ^ (k + 1)) m (ι.ι m)))
  have hc_ex : ∀ j : Fin (k + 2),
      ∃ c : C(KMulti k m, emSpace (m' + 2 ^ j.1)),
        cohomologyMap c (m' + 2 ^ j.1) (ι.ι (m' + 2 ^ j.1)) =
        ∑ i : Fin (2 * (k + 1)),
          if hle : degC0'' k i ≤ 2 ^ j.1 + 2 ^ (k + 1) then
            cohomologyCast
              (by omega : (m + degC0'' k i) + (2 ^ j.1 + 2 ^ (k + 1) - degC0'' k i) = m' + 2 ^ j.1)
              (α.act (2 ^ j.1 + 2 ^ (k + 1) - degC0'' k i)
                ⟨M.entry j i, (M.hdeg j i).2⟩ (m + degC0'' k i)
                (cohomologyMap (emMultiProdProj k m i) (m + degC0'' k i) (ι.ι (m + degC0'' k i))))
          else 0 := fun j => build_c_map emSpaceAddExists hα ι k M j
  choose c hc using hc_ex
  let rLift : Fin (r + 1) → Fin (k + 2) := fun j => ⟨j.1, by omega⟩
  let h : C(KMulti k m, ∀ j : Fin (r + 1), emSpace (m' + 2 ^ j.1)) :=
    ⟨fun x j => c (rLift j) x, continuous_pi fun j => (c (rLift j)).continuous⟩
  have hH_coord : ∀ j : Fin (r + 1),
      ContinuousMap.Homotopic
        ((ContinuousMap.eval j).comp (h.comp k''.kMap))
        ((ContinuousMap.eval j).comp (k_z.comp b)) := by
    intro j
    apply emSpaceHomotopicOfCohomEq ι m (m' + 2 ^ j.1) hm (by have := Nat.two_pow_pos j.1; omega)
    have hR : cohomologyMap ((ContinuousMap.eval j).comp (k_z.comp b))
        (m' + 2 ^ j.1) (ι.ι (m' + 2 ^ j.1)) =
        S.sq (2 ^ j.1) m'
          (cohomologyCast (by omega : m + 2 ^ (k + 1) = m') (S.sq (2 ^ (k + 1)) m (ι.ι m))) := by
      have h1 : (ContinuousMap.eval j).comp (k_z.comp b) =
          ((emProdProj m' r j).comp k_z).comp b := rfl
      rw [h1, cohomologyMap_comp, LinearMap.comp_apply, hk_z j, ← hS.natural, hb]
    rw [hR]
    exact c_map_pullback_kMap hα ι k k'' M (rLift j) (c (rLift j)) (hc (rLift j))
  let H := piHomotopy hH_coord
  obtain ⟨p⟩ := emSpace_path hm' (emBasepoint m') (b (emBasepoint m))
  let f := hofibMapOfSquare k''.kMap k_z (emBasepoint m) (emBasepoint m') b h H p
  refine ⟨f, ?_, ?_⟩
  · rw [hofibMapOfSquare_proj, cohomologyMap_comp, LinearMap.comp_apply, hb]
  · obtain ⟨Hincl⟩ := hofibMapOfSquare_incl_homotopic k''.kMap k_z
      (emBasepoint m) (emBasepoint m') b h H p
    let ψ := (loopConj (baseBridge k''.kMap k_z (emBasepoint m) (emBasepoint m') b h H p)
      (baseBridge_zero _ _ _ _ _ _ _ _) (baseBridge_one _ _ _ _ _ _ _ _)).comp
        (loopMapOf h (k''.kMap (emBasepoint m)))
    have hpull : cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint m)) (m' + (2 ^ r + 1 - 1))
        (cohomologyMap f (m' + (2 ^ r + 1 - 1)) φ_z) =
        cohomologyMap ψ (m' + (2 ^ r + 1 - 1))
          (cohomologyMap (homotopyFiberIncl k_z (emBasepoint m')) (m' + (2 ^ r + 1 - 1)) φ_z) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, homotopy_invariance Hincl,
        cohomologyMap_comp, LinearMap.comp_apply]
    rw [hpull, hφ_fiber, map_sum, map_sum]
    let L := fun i : Fin (2 * (k + 1)) =>
      multiLoopClass S σ ι k m hm (k''.kMap (emBasepoint m)) i
    have hloop : ∀ j : Fin (r + 1),
        cohomologyMap ψ (m' + 2 ^ j.1 - 1) (loopClass S σ ι m' r hm' (k_z (emBasepoint m')) j) =
        ∑ i : Fin (2 * (k + 1)),
          if hle : degC0'' k i ≤ 2 ^ j.1 + 2 ^ (k + 1) then
            cohomologyCast
              (by have := degC0''_pos k i; omega :
                (m + degC0'' k i - 1) + (2 ^ j.1 + 2 ^ (k + 1) - degC0'' k i) = m' + 2 ^ j.1 - 1)
              (α.act (2 ^ j.1 + 2 ^ (k + 1) - degC0'' k i)
                ⟨M.entry (rLift j) i, (M.hdeg (rLift j) i).2⟩ (m + degC0'' k i - 1) (L i))
          else 0 := by
      intro j
      have hcf : (emSpaceCast (rfl : m' + 2 ^ j.1 = m' + 2 ^ j.1)).comp
          ((emProdProj m' r j).comp h) = c (rLift j) := by ext x; rfl
      have hlp := loopClass_pullback_hofib hσ ι hm' k''.kMap k_z
        (emBasepoint m) (emBasepoint m') b h H p j
        (m' + 2 ^ j.1 - 1) (m' + 2 ^ j.1) (by have := Nat.two_pow_pos j.1; omega)
        rfl rfl (c (rLift j)) hcf
      refine hlp.trans ?_
      rw [hc (rLift j), map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hle : degC0'' k i ≤ 2 ^ j.1 + 2 ^ (k + 1)
      · rw [dif_pos hle, dif_pos hle, cohomologyMap_cast, cohomologyCast_comp]
        have hpa := multiLoop_pullback_act hα hσ ι hm (k''.kMap (emBasepoint m)) i
          (2 ^ j.1 + 2 ^ (k + 1) - degC0'' k i) ⟨M.entry (rLift j) i, (M.hdeg (rLift j) i).2⟩
        have hdeg1 : m + degC0'' k i + (2 ^ j.1 + 2 ^ (k + 1) - degC0'' k i) - 1 =
            m' + 2 ^ j.1 - 1 := by dsimp [m, m']; omega
        have hpa' := congrArg (cohomologyCast hdeg1) hpa
        rw [cohomologyCast_comp] at hpa'
        refine Eq.trans ?_ hpa'
        apply (σ.susp (m' + 2 ^ j.1 - 1) (by have := Nat.two_pow_pos j.1; omega)).injective
        rw [LinearEquiv.apply_symm_apply,
          susp_cohomologyCast σ hdeg1 (by have := degC0''_pos k i; omega),
          LinearEquiv.apply_symm_apply, cohomologyCast_comp]
      · rw [dif_neg hle, dif_neg hle, map_zero, map_zero, map_zero]
    have hprod_mem : ∀ (j : Fin (r + 1)) (i : Fin (2 * (k + 1))),
        z j.1 * M.entry (rLift j) i ∈ steenrodDegreePiece (Ntot - degC0'' k i) := by
      intro j i
      by_cases hle : degC0'' k i ≤ 2 ^ j.1 + 2 ^ (k + 1)
      · have h1 := (hz_deg j.1).2
        have h2 := (M.hdeg (rLift j) i).2
        have hmul := steenrodDegreePiece_mul_mem h1 h2
        have hj : 2 ^ j.1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
        have heq : (2 ^ r + 1 - 2 ^ j.1) + (2 ^ j.1 + 2 ^ (k + 1) - degC0'' k i) =
            Ntot - degC0'' k i := by omega
        rw [heq] at hmul; exact hmul
      · rw [(M.hdeg (rLift j) i).1 (by dsimp [rLift]; omega), mul_zero]
        exact Submodule.zero_mem _
    have hle_j : ∀ j : Fin (r + 1), 2 ^ j.1 ≤ 2 ^ r + 1 := fun j => by
      have : 2 ^ j.1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by have := j.2; omega)
      omega
    have hterm_j : ∀ j : Fin (r + 1),
        cohomologyCast
            (by have := Nat.two_pow_pos r; have := Nat.two_pow_pos (k + 1)
                dsimp [m, m', Dtot]; omega : m' + (2 ^ r + 1 - 1) = Dtot)
          (cohomologyMap ψ (m' + (2 ^ r + 1 - 1))
            (coefActLow S α z (2 ^ r + 1) hz_deg m' j.1 (hle_j j)
              (loopClass S σ ι m' r hm' (k_z (emBasepoint m')) j))) =
        ∑ i : Fin (2 * (k + 1)),
          if hle_N : degC0'' k i ≤ Ntot then
            cohomologyCast
              (by have := degC0''_pos k i; omega :
                (m + degC0'' k i - 1) + (Ntot - degC0'' k i) = Dtot)
              (α.act (Ntot - degC0'' k i) ⟨z j.1 * M.entry (rLift j) i, hprod_mem j i⟩
                (m + degC0'' k i - 1) (L i))
          else 0 := by
      intro j
      unfold coefActLow
      rw [cohomologyMap_cast, cohomologyCast_comp, ← hα.act_natural, hloop j, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hle : degC0'' k i ≤ 2 ^ j.1 + 2 ^ (k + 1)
      · have hj : 2 ^ j.1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
        have hle_N : degC0'' k i ≤ Ntot := by omega
        rw [dif_pos hle, dif_pos hle_N, act_cohomologyCast, cohomologyCast_comp]
        have hmul_mem : z j.1 * M.entry (rLift j) i ∈
            steenrodDegreePiece ((2 ^ r + 1 - 2 ^ j.1) + (2 ^ j.1 + 2 ^ (k + 1) - degC0'' k i)) :=
          steenrodDegreePiece_mul_mem (hz_deg j.1).2 (M.hdeg (rLift j) i).2
        rw [← hα.act_mul (2 ^ r + 1 - 2 ^ j.1) (2 ^ j.1 + 2 ^ (k + 1) - degC0'' k i)
          ⟨z j.1, (hz_deg j.1).2⟩ ⟨M.entry (rLift j) i, (M.hdeg (rLift j) i).2⟩
          (m + degC0'' k i - 1) (L i) hmul_mem, cohomologyCast_comp]
        exact act_cast_deg (by omega) rfl _ _ hmul_mem (hprod_mem j i) (L i) (L i) rfl
      · rw [dif_neg hle, map_zero, map_zero]
        split_ifs with hle_N
        · have hz : (⟨z j.1 * M.entry (rLift j) i, hprod_mem j i⟩ :
              ↥(steenrodDegreePiece (Ntot - degC0'' k i))) = 0 := by
            apply Subtype.ext
            change z j.1 * M.entry (rLift j) i = 0
            rw [(M.hdeg (rLift j) i).1 (by dsimp [rLift]; omega), mul_zero]
          rw [hz, act_zero_elem hα, map_zero]
        · rfl
    rw [Finset.sum_congr rfl fun j _ => hterm_j j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold multiCoefAct
    by_cases hle_N : degC0'' k i ≤ Ntot
    · dsimp only [Ntot] at hle_N ⊢
      rw [dif_pos hle_N]
      simp only [dif_pos hle_N]
      rw [← map_sum, ← act_sum_left hα]
      have hsub :
          (∑ j : Fin (r + 1), (⟨z j.1 * M.entry (rLift j) i, hprod_mem j i⟩ :
            ↥(steenrodDegreePiece (auxStdDeg k r true - degC0'' k i)))) =
          ⟨auxStdVec k M r hr_hi z true i, (auxStdVec_deg k M r hr_hi z hz_deg true i).2⟩ := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finset_sum]
        rfl
      rw [hsub]
    · dsimp only [Ntot] at hle_N ⊢
      rw [dif_neg hle_N]
      simp only [dif_neg hle_N, Finset.sum_const_zero]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Reduce.StageMapUpper
