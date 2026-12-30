import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Maps.Aux

/-!
# Construction of `f₁` for `M10M_SQFAM_COSET_SQUARING_CONG_STABLE_MAPS`

Constructs `f₁ : E'' → E_{d₁, 3·2^{k+1}}` by projecting onto the first `k + 1` coordinates
of `KMulti k (3 * 2 ^ (k + 1))`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Maps.BuildF1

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
open HopfInvariantOne.Specs.SecOpsCosetSquaringSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableMapsSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.HofibSquare
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.HofibMap
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.AdemAux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Maps.Aux

noncomputable section

private lemma cohomologyCast_sq_eq {S : SteenrodSquareOperations} {X : Type} [TopologicalSpace X]
    {a b n : ℕ} (h : a = b) (x : SingCohomology X n) :
    cohomologyCast (by rw [h] : n + a = n + b) (S.sq a n x) = S.sq b n x := by
  subst h; rfl

private lemma emSpaceCast_symm_comp {a b : ℕ} (h : a = b) :
    (emSpaceCast h.symm).comp (emSpaceCast h) = ContinuousMap.id (emSpace a) := by
  subst h; rfl

lemma build_f1
    (hHomotopy : EMSpaceHomotopicOfCohomEq)
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k)
    (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1)))
    (d₁ : StdCycle S α k) (u₁ : UniversalCosetOp S α σ ι k hk d₁) :
    ∃ f₁ : C(HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))),
             HomotopyFiber (u₁.univ (3 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).kMap
               ((u₁.univ (3 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).kMap
                 (emBasepoint (3 * 2 ^ (k + 1))))),
      cohomologyMap ((homotopyFiberProj _ _).comp f₁) (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1))) =
        cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
          (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1))) ∧
      cohomologyCast
          (by rw [d₁.hNk]; simp : 3 * 2 ^ (k + 1) + (d₁.N - 1) = 3 * 2 ^ (k + 1) + 2 ^ k)
        (cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
          (3 * 2 ^ (k + 1) + (d₁.N - 1))
          (cohomologyMap f₁ (3 * 2 ^ (k + 1) + (d₁.N - 1))
            (u₁.univ (3 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).φ)) =
      ∑ i : Fin (2 * (k + 1)),
        multiCoefAct S α k (3 * 2 ^ (k + 1)) (2 ^ k + 1) (Nat.succ_pos _)
          (iotaK k d₁.z) (iotaK_deg d₁) i
          (multiLoopClass S σ ι k (3 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)
            (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))) i) := by
  let m : ℕ := 3 * 2 ^ (k + 1)
  have hm : 1 ≤ m := by dsimp [m]; have := Nat.two_pow_pos (k + 1); omega
  have hJ : d₁.J = k := d₁.hJk
  have hN : d₁.N = 2 ^ k + 1 := d₁.hNk
  let idx : Fin (d₁.J + 1) → Fin (2 * (k + 1)) := fun r => ⟨r.1, by have := r.2; omega⟩
  have hdeg_idx : ∀ r : Fin (d₁.J + 1), degC0'' k (idx r) = 2 ^ r.1 := fun r => by
    unfold degC0''; exact if_pos (by have := r.2; dsimp [idx]; omega)
  let h₁_coord : (r : Fin (d₁.J + 1)) → C(KMulti k m, emSpace (m + 2 ^ r.1)) := fun r =>
    (emSpaceCast (by rw [hdeg_idx r] : m + degC0'' k (idx r) = m + 2 ^ r.1)).comp
      (emMultiProdProj k m (idx r))
  let h₁ : C(KMulti k m, ∀ r : Fin (d₁.J + 1), emSpace (m + 2 ^ r.1)) :=
    ⟨fun x r => h₁_coord r x, continuous_pi fun r => (h₁_coord r).continuous⟩
  have hH₁_coord : ∀ r : Fin (d₁.J + 1),
      ContinuousMap.Homotopic
        ((ContinuousMap.eval r).comp (h₁.comp k''.kMap))
        ((ContinuousMap.eval r).comp ((u₁.univ m hm).kMap.comp (ContinuousMap.id _))) := by
    intro r
    apply hHomotopy ι m (m + 2 ^ r.1) hm (by have := Nat.two_pow_pos r.1; omega)
    have hR : cohomologyMap ((ContinuousMap.eval r).comp
        ((u₁.univ m hm).kMap.comp (ContinuousMap.id _))) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) =
        S.sq (2 ^ r.1) m (ι.ι m) :=
      (u₁.univ m hm).hkMap r
    rw [hR]
    change cohomologyMap ((h₁_coord r).comp k''.kMap) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) = _
    dsimp only [h₁_coord]
    rw [ContinuousMap.comp_assoc, emSpaceCast_cohom_comp, k''.hkMap (idx r)]
    exact cohomologyCast_sq_eq (hdeg_idx r) (ι.ι m)
  let H₁ := piHomotopy hH₁_coord
  let f₁ := hofibMapOfSquare k''.kMap (u₁.univ m hm).kMap
    (emBasepoint m) (emBasepoint m) (ContinuousMap.id _) h₁ H₁ (Path.refl (emBasepoint m))
  refine ⟨f₁, ?_, ?_⟩
  · rw [hofibMapOfSquare_proj]; rfl
  · obtain ⟨Hincl⟩ := hofibMapOfSquare_incl_homotopic k''.kMap (u₁.univ m hm).kMap
      (emBasepoint m) (emBasepoint m) (ContinuousMap.id _) h₁ H₁ (Path.refl (emBasepoint m))
    let ψ₁ := (loopConj (baseBridge k''.kMap (u₁.univ m hm).kMap
        (emBasepoint m) (emBasepoint m) (ContinuousMap.id _) h₁ H₁ (Path.refl (emBasepoint m)))
      (baseBridge_zero _ _ _ _ _ _ _ _) (baseBridge_one _ _ _ _ _ _ _ _)).comp
        (loopMapOf h₁ (k''.kMap (emBasepoint m)))
    have hpull : cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint m)) (m + (d₁.N - 1))
        (cohomologyMap f₁ (m + (d₁.N - 1)) (u₁.univ m hm).φ) =
        cohomologyMap ψ₁ (m + (d₁.N - 1))
          (cohomologyMap (homotopyFiberIncl (u₁.univ m hm).kMap (emBasepoint m))
            (m + (d₁.N - 1)) (u₁.univ m hm).φ) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, homotopy_invariance Hincl,
        cohomologyMap_comp, LinearMap.comp_apply]
    rw [hpull, (u₁.univ m hm).hφ_fiber, map_sum, map_sum]
    have hloop : ∀ r : Fin (d₁.J + 1),
        cohomologyMap ψ₁ (m + degC0'' k (idx r) - 1)
          (cohomologyCast (by rw [hdeg_idx r] : m + 2 ^ r.1 - 1 = m + degC0'' k (idx r) - 1)
            (loopClass S σ ι m d₁.J hm ((u₁.univ m hm).kMap (emBasepoint m)) r)) =
        multiLoopClass S σ ι k m hm (k''.kMap (emBasepoint m)) (idx r) := by
      intro r
      have hc : (emSpaceCast (by rw [hdeg_idx r] : m + 2 ^ r.1 = m + degC0'' k (idx r))).comp
          ((emProdProj m d₁.J r).comp h₁) = emMultiProdProj k m (idx r) := by
        change (emSpaceCast (by rw [hdeg_idx r] : m + 2 ^ r.1 = m + degC0'' k (idx r))).comp
          ((emSpaceCast (by rw [hdeg_idx r] : m + degC0'' k (idx r) = m + 2 ^ r.1)).comp
            (emMultiProdProj k m (idx r))) = emMultiProdProj k m (idx r)
        rw [← ContinuousMap.comp_assoc, emSpaceCast_symm_comp]; rfl
      have hlp := loopClass_pullback_hofib hσ ι hm k''.kMap (u₁.univ m hm).kMap
        (emBasepoint m) (emBasepoint m) (ContinuousMap.id _) h₁ H₁ (Path.refl (emBasepoint m))
        r (m + degC0'' k (idx r) - 1) (m + degC0'' k (idx r))
        (by have := degC0''_pos k (idx r); omega)
        (by rw [hdeg_idx r]) (by rw [hdeg_idx r]) (emMultiProdProj k m (idx r)) hc
      exact hlp.trans (multiLoop_pullback_proj ι hm (k''.kMap (emBasepoint m)) (idx r))
    have hle_r : ∀ r : Fin (d₁.J + 1), 2 ^ r.1 ≤ d₁.N := fun r => by
      rw [hN]
      have : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by have := r.2; omega)
      omega
    have hterm : ∀ r : Fin (d₁.J + 1),
        cohomologyCast (by rw [hN]; simp : m + (d₁.N - 1) = m + 2 ^ k)
          (cohomologyMap ψ₁ (m + (d₁.N - 1))
            (coefActLow S α d₁.z d₁.N d₁.hN m r.1 (hle_r r)
              (loopClass S σ ι m d₁.J hm ((u₁.univ m hm).kMap (emBasepoint m)) r))) =
        multiCoefAct S α k m (2 ^ k + 1) (Nat.succ_pos _) (iotaK k d₁.z) (iotaK_deg d₁) (idx r)
          (multiLoopClass S σ ι k m hm (k''.kMap (emBasepoint m)) (idx r)) := by
      intro r
      unfold coefActLow multiCoefAct
      have hle_i : degC0'' k (idx r) ≤ 2 ^ k + 1 := by
        rw [hdeg_idx r]; have := hle_r r; omega
      rw [dif_pos hle_i, cohomologyMap_cast, cohomologyCast_comp, ← hα.act_natural]
      have hiota : iotaK k d₁.z (idx r) = d₁.z r.1 := if_pos (by have := r.2; dsimp [idx]; omega)
      have hmem : d₁.z r.1 ∈ steenrodDegreePiece (2 ^ k + 1 - degC0'' k (idx r)) := by
        rw [← hiota]; exact (iotaK_deg d₁ (idx r)).2
      have hlp := hloop r
      rw [cohomologyMap_cast] at hlp
      have hact := act_cast_deg (S := S) (α := α) (d := m + 2 ^ k)
        (by rw [hN, hdeg_idx r] : d₁.N - 2 ^ r.1 = 2 ^ k + 1 - degC0'' k (idx r))
        (by rw [hdeg_idx r] : m + 2 ^ r.1 - 1 = m + degC0'' k (idx r) - 1)
        (by have := Nat.two_pow_pos r.1; have := hle_r r; omega)
        (by have := degC0''_pos k (idx r); omega)
        (d₁.hN r.1).2 hmem
        (cohomologyMap ψ₁ (m + 2 ^ r.1 - 1)
          (loopClass S σ ι m d₁.J hm ((u₁.univ m hm).kMap (emBasepoint m)) r))
        (multiLoopClass S σ ι k m hm (k''.kMap (emBasepoint m)) (idx r))
        hlp
      refine hact.trans ?_
      have hsub : (⟨d₁.z r.1, hmem⟩ : ↥(steenrodDegreePiece (2 ^ k + 1 - degC0'' k (idx r)))) =
          ⟨iotaK k d₁.z (idx r), (iotaK_deg d₁ (idx r)).2⟩ := Subtype.ext hiota.symm
      rw [hsub]; rfl
    have hsum_hi :
        (∑ i : Fin (2 * (k + 1)),
          multiCoefAct S α k m (2 ^ k + 1) (Nat.succ_pos _) (iotaK k d₁.z) (iotaK_deg d₁) i
            (multiLoopClass S σ ι k m hm (k''.kMap (emBasepoint m)) i)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => i.1 < k + 1),
          multiCoefAct S α k m (2 ^ k + 1) (Nat.succ_pos _) (iotaK k d₁.z) (iotaK_deg d₁) i
            (multiLoopClass S σ ι k m hm (k''.kMap (emBasepoint m)) i) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      unfold multiCoefAct
      split_ifs with hle
      · have hdeg_big : 2 ^ (k + 1) + 1 ≤ degC0'' k i := by
          unfold degC0''; rw [if_neg (by omega)]
          have := Nat.two_pow_pos (i.1 - (k + 1)); omega
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        have := Nat.two_pow_pos k
        omega
      · rfl
    rw [hsum_hi]
    refine Finset.sum_bij (fun r _ => idx r) ?_ ?_ ?_ ?_
    · intro r _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx]; have := r.2; omega
    · intro r₁ _ r₂ _ heq; exact Fin.ext (by simpa [idx] using congrArg Fin.val heq)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro r _; exact hterm r

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Maps.BuildF1
