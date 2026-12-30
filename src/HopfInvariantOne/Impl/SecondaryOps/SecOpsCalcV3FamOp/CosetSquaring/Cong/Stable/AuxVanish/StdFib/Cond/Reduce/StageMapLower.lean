import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishStdFibCondSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Homotopy.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Maps.Aux

/-!
# Lower-half fibration map `E'' → E_z` for `M10M_SQFAM_COSET_SQ_AUXVANISH_STDFIB_REDUCE`

Constructs `build_f_lower` (`isUpper = false`) over `n = 3·2^{k+1}` by projecting onto the
first `r + 1` coordinates of `KMulti k (3·2^{k+1})`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Reduce.StageMapLower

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
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Homotopy.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Maps.Aux

noncomputable section

private lemma cohomologyCast_sq_eq {S : SteenrodSquareOperations} {X : Type} [TopologicalSpace X]
    {a b n : ℕ} (h : a = b) (x : SingCohomology X n) :
    cohomologyCast (by rw [h] : n + a = n + b) (S.sq a n x) = S.sq b n x := by
  subst h; rfl

private lemma emSpaceCast_symm_comp {a b : ℕ} (h : a = b) :
    (emSpaceCast h.symm).comp (emSpaceCast h) = ContinuousMap.id (emSpace a) := by
  subst h; rfl

lemma build_f_lower
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (k : ℕ) (M : AdemRightMulMatrix k)
    (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1)))
    (r : ℕ) (hr_lo : 2 ≤ r) (hr_hi : r < k)
    (z : ℕ →₀ SteenrodAlgebra) (hz_deg : FreeHomogDeg z (2 ^ r + 1))
    (n : ℕ) (hn : n = 3 * 2 ^ (k + 1))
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
        cohomologyCast hn.symm
          (cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
            (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1)))) ∧
      cohomologyCast
          (by unfold auxStdDeg; simp only [Bool.false_eq_true, ↓reduceIte]; omega :
            n + (2 ^ r + 1 - 1) = 3 * 2 ^ (k + 1) + (auxStdDeg k r false - 1))
        (cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
          (n + (2 ^ r + 1 - 1)) (cohomologyMap f (n + (2 ^ r + 1 - 1)) φ_z)) =
      ∑ i : Fin (2 * (k + 1)),
        multiCoefAct S α k (3 * 2 ^ (k + 1)) (auxStdDeg k r false)
          (by have := auxStdDeg_bounds k r hr_lo hr_hi false; omega)
          (auxStdVec k M r hr_hi z false)
          (auxStdVec_deg k M r hr_hi z hz_deg false) i
          (multiLoopClass S σ ι k (3 * 2 ^ (k + 1))
            (by have := Nat.two_pow_pos (k + 1); omega)
            (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))) i) := by
  subst hn
  let m : ℕ := 3 * 2 ^ (k + 1)
  have hm : 1 ≤ m := by dsimp [m]; have := Nat.two_pow_pos (k + 1); omega
  let idx : Fin (r + 1) → Fin (2 * (k + 1)) := fun j => ⟨j.1, by have := j.2; omega⟩
  have hdeg_idx : ∀ j : Fin (r + 1), degC0'' k (idx j) = 2 ^ j.1 := fun j => by
    unfold degC0''; exact if_pos (by have := j.2; dsimp [idx]; omega)
  let h₁_coord : (j : Fin (r + 1)) → C(KMulti k m, emSpace (m + 2 ^ j.1)) := fun j =>
    (emSpaceCast (by rw [hdeg_idx j] : m + degC0'' k (idx j) = m + 2 ^ j.1)).comp
      (emMultiProdProj k m (idx j))
  let h₁ : C(KMulti k m, ∀ j : Fin (r + 1), emSpace (m + 2 ^ j.1)) :=
    ⟨fun x j => h₁_coord j x, continuous_pi fun j => (h₁_coord j).continuous⟩
  have hH₁_coord : ∀ j : Fin (r + 1),
      ContinuousMap.Homotopic
        ((ContinuousMap.eval j).comp (h₁.comp k''.kMap))
        ((ContinuousMap.eval j).comp (k_z.comp (ContinuousMap.id _))) := by
    intro j
    apply emSpaceHomotopicOfCohomEq ι m (m + 2 ^ j.1) hm (by have := Nat.two_pow_pos j.1; omega)
    have hR : cohomologyMap ((ContinuousMap.eval j).comp (k_z.comp (ContinuousMap.id _)))
        (m + 2 ^ j.1) (ι.ι (m + 2 ^ j.1)) = S.sq (2 ^ j.1) m (ι.ι m) := hk_z j
    rw [hR]
    change cohomologyMap ((h₁_coord j).comp k''.kMap) (m + 2 ^ j.1) (ι.ι (m + 2 ^ j.1)) = _
    dsimp only [h₁_coord]
    rw [ContinuousMap.comp_assoc, emSpaceCast_cohom_comp, k''.hkMap (idx j)]
    exact cohomologyCast_sq_eq (hdeg_idx j) (ι.ι m)
  let H₁ := piHomotopy hH₁_coord
  let f := hofibMapOfSquare k''.kMap k_z (emBasepoint m) (emBasepoint m)
    (ContinuousMap.id _) h₁ H₁ (Path.refl (emBasepoint m))
  refine ⟨f, ?_, ?_⟩
  · rw [hofibMapOfSquare_proj]; rfl
  · obtain ⟨Hincl⟩ := hofibMapOfSquare_incl_homotopic k''.kMap k_z
      (emBasepoint m) (emBasepoint m) (ContinuousMap.id _) h₁ H₁ (Path.refl (emBasepoint m))
    let ψ := (loopConj (baseBridge k''.kMap k_z (emBasepoint m) (emBasepoint m)
        (ContinuousMap.id _) h₁ H₁ (Path.refl (emBasepoint m)))
      (baseBridge_zero _ _ _ _ _ _ _ _) (baseBridge_one _ _ _ _ _ _ _ _)).comp
        (loopMapOf h₁ (k''.kMap (emBasepoint m)))
    have hpull : cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint m)) (m + (2 ^ r + 1 - 1))
        (cohomologyMap f (m + (2 ^ r + 1 - 1)) φ_z) =
        cohomologyMap ψ (m + (2 ^ r + 1 - 1))
          (cohomologyMap (homotopyFiberIncl k_z (emBasepoint m)) (m + (2 ^ r + 1 - 1)) φ_z) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, homotopy_invariance Hincl,
        cohomologyMap_comp, LinearMap.comp_apply]
    rw [hpull, hφ_fiber, map_sum, map_sum]
    have hloop : ∀ j : Fin (r + 1),
        cohomologyMap ψ (m + degC0'' k (idx j) - 1)
          (cohomologyCast (by rw [hdeg_idx j] : m + 2 ^ j.1 - 1 = m + degC0'' k (idx j) - 1)
            (loopClass S σ ι m r hm (k_z (emBasepoint m)) j)) =
        multiLoopClass S σ ι k m hm (k''.kMap (emBasepoint m)) (idx j) := by
      intro j
      have hc : (emSpaceCast (by rw [hdeg_idx j] : m + 2 ^ j.1 = m + degC0'' k (idx j))).comp
          ((emProdProj m r j).comp h₁) = emMultiProdProj k m (idx j) := by
        change (emSpaceCast (by rw [hdeg_idx j] : m + 2 ^ j.1 = m + degC0'' k (idx j))).comp
          ((emSpaceCast (by rw [hdeg_idx j] : m + degC0'' k (idx j) = m + 2 ^ j.1)).comp
            (emMultiProdProj k m (idx j))) = emMultiProdProj k m (idx j)
        rw [← ContinuousMap.comp_assoc, emSpaceCast_symm_comp]; rfl
      have hlp := loopClass_pullback_hofib hσ ι hm k''.kMap k_z
        (emBasepoint m) (emBasepoint m) (ContinuousMap.id _) h₁ H₁ (Path.refl (emBasepoint m))
        j (m + degC0'' k (idx j) - 1) (m + degC0'' k (idx j))
        (by have := degC0''_pos k (idx j); omega)
        (by rw [hdeg_idx j]) (by rw [hdeg_idx j]) (emMultiProdProj k m (idx j)) hc
      exact hlp.trans (multiLoop_pullback_proj ι hm (k''.kMap (emBasepoint m)) (idx j))
    have hle_j : ∀ j : Fin (r + 1), 2 ^ j.1 ≤ 2 ^ r + 1 := fun j => by
      have : 2 ^ j.1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by have := j.2; omega)
      omega
    have hterm : ∀ j : Fin (r + 1),
        cohomologyCast
            (by unfold auxStdDeg; simp only [Bool.false_eq_true, ↓reduceIte] :
              m + (2 ^ r + 1 - 1) = m + (auxStdDeg k r false - 1))
          (cohomologyMap ψ (m + (2 ^ r + 1 - 1))
            (coefActLow S α z (2 ^ r + 1) hz_deg m j.1 (hle_j j)
              (loopClass S σ ι m r hm (k_z (emBasepoint m)) j))) =
        multiCoefAct S α k m (auxStdDeg k r false)
          (by have := auxStdDeg_bounds k r hr_lo hr_hi false; omega)
          (auxStdVec k M r hr_hi z false) (auxStdVec_deg k M r hr_hi z hz_deg false) (idx j)
          (multiLoopClass S σ ι k m hm (k''.kMap (emBasepoint m)) (idx j)) := by
      intro j
      unfold coefActLow multiCoefAct
      have hle_i : degC0'' k (idx j) ≤ auxStdDeg k r false := by
        rw [hdeg_idx j]; unfold auxStdDeg; simp only [Bool.false_eq_true, ↓reduceIte]
        exact hle_j j
      rw [dif_pos hle_i, cohomologyMap_cast, cohomologyCast_comp, ← hα.act_natural]
      have hvec : auxStdVec k M r hr_hi z false (idx j) = z j.1 := by
        unfold auxStdVec; simp only [Bool.false_eq_true, ↓reduceIte, idx, j.2]
      have hmem : z j.1 ∈ steenrodDegreePiece (auxStdDeg k r false - degC0'' k (idx j)) := by
        rw [← hvec]; exact (auxStdVec_deg k M r hr_hi z hz_deg false (idx j)).2
      have hlp := hloop j
      rw [cohomologyMap_cast] at hlp
      have hact := act_cast_deg (S := S) (α := α) (d := m + (auxStdDeg k r false - 1))
        (by unfold auxStdDeg; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hdeg_idx j] :
          2 ^ r + 1 - 2 ^ j.1 = auxStdDeg k r false - degC0'' k (idx j))
        (by rw [hdeg_idx j] : m + 2 ^ j.1 - 1 = m + degC0'' k (idx j) - 1)
        (by have := Nat.two_pow_pos j.1; have := hle_j j
            unfold auxStdDeg; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
        (by have := degC0''_pos k (idx j); omega)
        (hz_deg j.1).2 hmem
        (cohomologyMap ψ (m + 2 ^ j.1 - 1) (loopClass S σ ι m r hm (k_z (emBasepoint m)) j))
        (multiLoopClass S σ ι k m hm (k''.kMap (emBasepoint m)) (idx j))
        hlp
      refine hact.trans ?_
      have hsub : (⟨z j.1, hmem⟩ :
            ↥(steenrodDegreePiece (auxStdDeg k r false - degC0'' k (idx j)))) =
          ⟨auxStdVec k M r hr_hi z false (idx j),
            (auxStdVec_deg k M r hr_hi z hz_deg false (idx j)).2⟩ := Subtype.ext hvec.symm
      rw [hsub]
    have hsum_hi :
        (∑ i : Fin (2 * (k + 1)),
          multiCoefAct S α k m (auxStdDeg k r false)
            (by have := auxStdDeg_bounds k r hr_lo hr_hi false; omega)
            (auxStdVec k M r hr_hi z false) (auxStdVec_deg k M r hr_hi z hz_deg false) i
            (multiLoopClass S σ ι k m hm (k''.kMap (emBasepoint m)) i)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => i.1 < r + 1),
          multiCoefAct S α k m (auxStdDeg k r false)
            (by have := auxStdDeg_bounds k r hr_lo hr_hi false; omega)
            (auxStdVec k M r hr_hi z false) (auxStdVec_deg k M r hr_hi z hz_deg false) i
            (multiLoopClass S σ ι k m hm (k''.kMap (emBasepoint m)) i) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      unfold multiCoefAct
      split_ifs with hle
      · have hvec0 : auxStdVec k M r hr_hi z false i = 0 := by
          unfold auxStdVec; simp only [Bool.false_eq_true, ↓reduceIte]; exact if_neg (by omega)
        have hsub0 : (⟨auxStdVec k M r hr_hi z false i,
            (auxStdVec_deg k M r hr_hi z hz_deg false i).2⟩ :
            ↥(steenrodDegreePiece (auxStdDeg k r false - degC0'' k i))) = 0 :=
          Subtype.ext hvec0
        rw [hsub0, act_zero_elem hα, map_zero]
      · rfl
    rw [hsum_hi]
    refine Finset.sum_bij (fun j _ => idx j) ?_ ?_ ?_ ?_
    · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx]; exact j.2
    · intro j₁ _ j₂ _ heq; exact Fin.ext (by simpa [idx] using congrArg Fin.val heq)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _; exact hterm j

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Reduce.StageMapLower
