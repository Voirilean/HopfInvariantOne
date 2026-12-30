import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Add.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Homotopy.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Maps.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Maps.BuildF1

/-!
# Proof of `M10M_SQFAM_COSET_SQUARING_CONG_STABLE_MAPS`

Constructs the `2(k + 1)`-stage classifying map `k''` and the three fibration maps
`f₁ : E'' → E_{d₁, 3·2^{k+1}}`, `f₂ : E'' → E_{d₁, 4·2^{k+1}}`, `f₃ : E'' → E_{d₂, 4·2^{k+1}}`
for all `k ≥ 3`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Maps.Basic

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
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Maps.BuildF1

noncomputable section

set_option maxHeartbeats 800000 in
private lemma build_f_rho
    (hAdd : EMSpaceAddExists) (hHomotopy : EMSpaceHomotopicOfCohomEq)
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (k : ℕ) (M : AdemRightMulMatrix k)
    (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1)))
    (J : ℕ) (hJ_ge3 : 3 ≤ J) (hJ_ge : k ≤ J) (hJ_le : J ≤ k + 1)
    (d : StdCycle S α J) (u : UniversalCosetOp S α σ ι J hJ_ge3 d)
    (Ntot Dtot : ℕ)
    (hNtot : Ntot = 2 ^ J + 1 + 2 ^ (k + 1))
    (hDtot : Dtot = 4 * 2 ^ (k + 1) + 2 ^ J)
    (w : Fin (2 * (k + 1)) → SteenrodAlgebra)
    (hw_def : ∀ i, w i = ∑ r : Fin (J + 1), d.z r.1 * M.entry ⟨r.1, by omega⟩ i)
    (hw_deg : ∀ i, w i ∈ steenrodDegreePiece (Ntot - degC0'' k i)) :
    ∃ f : C(HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))),
            HomotopyFiber (u.univ (4 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).kMap
              ((u.univ (4 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).kMap
                (emBasepoint (4 * 2 ^ (k + 1))))),
      cohomologyMap ((homotopyFiberProj _ _).comp f) (4 * 2 ^ (k + 1)) (ι.ι (4 * 2 ^ (k + 1))) =
        cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
          (4 * 2 ^ (k + 1))
          (cohomologyCast (by omega : 3 * 2 ^ (k + 1) + 2 ^ (k + 1) = 4 * 2 ^ (k + 1))
            (S.sq (2 ^ (k + 1)) (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1))))) ∧
      cohomologyCast (by rw [d.hNk]; simp only [Nat.add_sub_cancel]; omega :
          4 * 2 ^ (k + 1) + (d.N - 1) = Dtot)
        (cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
          (4 * 2 ^ (k + 1) + (d.N - 1))
          (cohomologyMap f (4 * 2 ^ (k + 1) + (d.N - 1))
            (u.univ (4 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)).φ)) =
      ∑ i : Fin (2 * (k + 1)),
        cohomologyCast
          (by
            have h1 := degC0''_pos k i
            have h2 := degC0''_le k i
            have h3 : 2 ^ k ≤ 2 ^ J := Nat.pow_le_pow_right (by omega) (by omega)
            omega : (3 * 2 ^ (k + 1) + degC0'' k i - 1) + (Ntot - degC0'' k i) = Dtot)
          (α.act (Ntot - degC0'' k i) ⟨w i, hw_deg i⟩ (3 * 2 ^ (k + 1) + degC0'' k i - 1)
            (multiLoopClass S σ ι k (3 * 2 ^ (k + 1)) (by have := Nat.two_pow_pos (k + 1); omega)
              (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))) i)) := by
  let m : ℕ := 3 * 2 ^ (k + 1)
  let m' : ℕ := 4 * 2 ^ (k + 1)
  have hm : 1 ≤ m := by dsimp [m]; have := Nat.two_pow_pos (k + 1); omega
  have hm' : 1 ≤ m' := by dsimp [m']; have := Nat.two_pow_pos (k + 1); omega
  have hJd : d.J = J := d.hJk
  have hNd : d.N = 2 ^ J + 1 := d.hNk
  obtain ⟨b, hb⟩ := rep_on_emSpace ι hm'
    (cohomologyCast (by omega : m + 2 ^ (k + 1) = m') (S.sq (2 ^ (k + 1)) m (ι.ι m)))
  have hc_ex : ∀ r : Fin (k + 2),
      ∃ c : C(KMulti k m, emSpace (m' + 2 ^ r.1)),
        cohomologyMap c (m' + 2 ^ r.1) (ι.ι (m' + 2 ^ r.1)) =
        ∑ i : Fin (2 * (k + 1)),
          if hle : degC0'' k i ≤ 2 ^ r.1 + 2 ^ (k + 1) then
            cohomologyCast
              (by omega : (m + degC0'' k i) + (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i) = m' + 2 ^ r.1)
              (α.act (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i)
                ⟨M.entry r i, (M.hdeg r i).2⟩ (m + degC0'' k i)
                (cohomologyMap (emMultiProdProj k m i) (m + degC0'' k i) (ι.ι (m + degC0'' k i))))
          else 0 := fun r => build_c_map hAdd hα ι k M r
  choose c hc using hc_ex
  let rLift : Fin (d.J + 1) → Fin (k + 2) := fun r => ⟨r.1, by omega⟩
  let h : C(KMulti k m, ∀ r : Fin (d.J + 1), emSpace (m' + 2 ^ r.1)) :=
    ⟨fun x r => c (rLift r) x, continuous_pi fun r => (c (rLift r)).continuous⟩
  have hH_coord : ∀ r : Fin (d.J + 1),
      ContinuousMap.Homotopic
        ((ContinuousMap.eval r).comp (h.comp k''.kMap))
        ((ContinuousMap.eval r).comp ((u.univ m' hm').kMap.comp b)) := by
    intro r
    apply hHomotopy ι m (m' + 2 ^ r.1) hm (by have := Nat.two_pow_pos r.1; omega)
    have hR : cohomologyMap ((ContinuousMap.eval r).comp ((u.univ m' hm').kMap.comp b))
        (m' + 2 ^ r.1) (ι.ι (m' + 2 ^ r.1)) =
        S.sq (2 ^ r.1) m'
          (cohomologyCast (by omega : m + 2 ^ (k + 1) = m') (S.sq (2 ^ (k + 1)) m (ι.ι m))) := by
      have h1 : (ContinuousMap.eval r).comp ((u.univ m' hm').kMap.comp b) =
          ((emProdProj m' d.J r).comp (u.univ m' hm').kMap).comp b := rfl
      rw [h1, cohomologyMap_comp, LinearMap.comp_apply, (u.univ m' hm').hkMap r, ← hS.natural, hb]
    rw [hR]
    exact c_map_pullback_kMap hα ι k k'' M (rLift r) (c (rLift r)) (hc (rLift r))
  let H := piHomotopy hH_coord
  obtain ⟨p⟩ := emSpace_path hm' (emBasepoint m') (b (emBasepoint m))
  let f := hofibMapOfSquare k''.kMap (u.univ m' hm').kMap
    (emBasepoint m) (emBasepoint m') b h H p
  refine ⟨f, ?_, ?_⟩
  · rw [hofibMapOfSquare_proj, cohomologyMap_comp, LinearMap.comp_apply, hb]
  · obtain ⟨Hincl⟩ := hofibMapOfSquare_incl_homotopic k''.kMap (u.univ m' hm').kMap
      (emBasepoint m) (emBasepoint m') b h H p
    let ψ := (loopConj (baseBridge k''.kMap (u.univ m' hm').kMap
        (emBasepoint m) (emBasepoint m') b h H p)
      (baseBridge_zero _ _ _ _ _ _ _ _) (baseBridge_one _ _ _ _ _ _ _ _)).comp
        (loopMapOf h (k''.kMap (emBasepoint m)))
    have hpull : cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint m)) (m' + (d.N - 1))
        (cohomologyMap f (m' + (d.N - 1)) (u.univ m' hm').φ) =
        cohomologyMap ψ (m' + (d.N - 1))
          (cohomologyMap (homotopyFiberIncl (u.univ m' hm').kMap (emBasepoint m'))
            (m' + (d.N - 1)) (u.univ m' hm').φ) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, homotopy_invariance Hincl,
        cohomologyMap_comp, LinearMap.comp_apply]
    rw [hpull, (u.univ m' hm').hφ_fiber, map_sum, map_sum]
    let L := fun i : Fin (2 * (k + 1)) =>
      multiLoopClass S σ ι k m hm (k''.kMap (emBasepoint m)) i
    have hloop : ∀ r : Fin (d.J + 1),
        cohomologyMap ψ (m' + 2 ^ r.1 - 1)
          (loopClass S σ ι m' d.J hm' ((u.univ m' hm').kMap (emBasepoint m')) r) =
        ∑ i : Fin (2 * (k + 1)),
          if hle : degC0'' k i ≤ 2 ^ r.1 + 2 ^ (k + 1) then
            cohomologyCast
              (by have := degC0''_pos k i; omega :
                (m + degC0'' k i - 1) + (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i) = m' + 2 ^ r.1 - 1)
              (α.act (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i)
                ⟨M.entry (rLift r) i, (M.hdeg (rLift r) i).2⟩
                (m + degC0'' k i - 1) (L i))
          else 0 := by
      intro r
      have hcf : (emSpaceCast (rfl : m' + 2 ^ r.1 = m' + 2 ^ r.1)).comp
          ((emProdProj m' d.J r).comp h) = c (rLift r) := by ext x; rfl
      have hlp := loopClass_pullback_hofib hσ ι hm' k''.kMap (u.univ m' hm').kMap
        (emBasepoint m) (emBasepoint m') b h H p r
        (m' + 2 ^ r.1 - 1) (m' + 2 ^ r.1) (by have := Nat.two_pow_pos r.1; omega)
        rfl rfl (c (rLift r)) hcf
      refine hlp.trans ?_
      rw [hc (rLift r), map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hle : degC0'' k i ≤ 2 ^ r.1 + 2 ^ (k + 1)
      · rw [dif_pos hle, dif_pos hle, cohomologyMap_cast, cohomologyCast_comp]
        have hpa := multiLoop_pullback_act hα hσ ι hm (k''.kMap (emBasepoint m)) i
          (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i) ⟨M.entry (rLift r) i, (M.hdeg (rLift r) i).2⟩
        have hdeg1 : m + degC0'' k i + (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i) - 1 =
            m' + 2 ^ r.1 - 1 := by dsimp [m, m']; omega
        have hpa' := congrArg (cohomologyCast hdeg1) hpa
        rw [cohomologyCast_comp] at hpa'
        refine Eq.trans ?_ hpa'
        apply (σ.susp (m' + 2 ^ r.1 - 1) (by have := Nat.two_pow_pos r.1; omega)).injective
        rw [LinearEquiv.apply_symm_apply, susp_cohomologyCast σ hdeg1 (by have := degC0''_pos k i; omega),
          LinearEquiv.apply_symm_apply, cohomologyCast_comp]
      · rw [dif_neg hle, dif_neg hle, map_zero, map_zero, map_zero]
    have hprod_mem : ∀ (r : Fin (d.J + 1)) (i : Fin (2 * (k + 1))),
        d.z r.1 * M.entry (rLift r) i ∈ steenrodDegreePiece (Ntot - degC0'' k i) := by
      intro r i
      by_cases hle : degC0'' k i ≤ 2 ^ r.1 + 2 ^ (k + 1)
      · have h1 := (d.hN r.1).2
        have h2 := (M.hdeg (rLift r) i).2
        have hmul := steenrodDegreePiece_mul_mem h1 h2
        have hr : 2 ^ r.1 ≤ 2 ^ J := Nat.pow_le_pow_right (by omega) (by omega)
        have heq : (d.N - 2 ^ r.1) + (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i) =
            Ntot - degC0'' k i := by omega
        rw [heq] at hmul; exact hmul
      · rw [(M.hdeg (rLift r) i).1 (by dsimp [rLift]; omega), mul_zero]
        exact Submodule.zero_mem _
    have hle_r : ∀ r : Fin (d.J + 1), 2 ^ r.1 ≤ d.N := fun r => by
      rw [hNd]
      have : 2 ^ r.1 ≤ 2 ^ J := Nat.pow_le_pow_right (by omega) (by have := r.2; omega)
      omega
    have hterm_r : ∀ r : Fin (d.J + 1),
        cohomologyCast (by rw [hNd]; simp only [Nat.add_sub_cancel]; omega :
            m' + (d.N - 1) = Dtot)
          (cohomologyMap ψ (m' + (d.N - 1))
            (coefActLow S α d.z d.N d.hN m' r.1 (hle_r r)
              (loopClass S σ ι m' d.J hm' ((u.univ m' hm').kMap (emBasepoint m')) r))) =
        ∑ i : Fin (2 * (k + 1)),
          cohomologyCast
            (by
              have h1 := degC0''_pos k i; have h2 := degC0''_le k i
              have h3 : 2 ^ k ≤ 2 ^ J := Nat.pow_le_pow_right (by omega) (by omega)
              omega : (m + degC0'' k i - 1) + (Ntot - degC0'' k i) = Dtot)
            (α.act (Ntot - degC0'' k i) ⟨d.z r.1 * M.entry (rLift r) i, hprod_mem r i⟩
              (m + degC0'' k i - 1) (L i)) := by
      intro r
      unfold coefActLow
      rw [cohomologyMap_cast, cohomologyCast_comp, ← hα.act_natural, hloop r, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hle : degC0'' k i ≤ 2 ^ r.1 + 2 ^ (k + 1)
      · rw [dif_pos hle, act_cohomologyCast, cohomologyCast_comp]
        have hr : 2 ^ r.1 ≤ 2 ^ J := Nat.pow_le_pow_right (by omega) (by omega)
        have hmul_mem : d.z r.1 * M.entry (rLift r) i ∈
            steenrodDegreePiece ((d.N - 2 ^ r.1) + (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i)) :=
          steenrodDegreePiece_mul_mem (d.hN r.1).2 (M.hdeg (rLift r) i).2
        rw [← hα.act_mul (d.N - 2 ^ r.1) (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i)
          ⟨d.z r.1, (d.hN r.1).2⟩ ⟨M.entry (rLift r) i, (M.hdeg (rLift r) i).2⟩
          (m + degC0'' k i - 1) (L i) hmul_mem, cohomologyCast_comp]
        exact act_cast_deg (by omega) rfl _ _ hmul_mem (hprod_mem r i) (L i) (L i) rfl
      · rw [dif_neg hle, map_zero, map_zero]
        have hz : (⟨d.z r.1 * M.entry (rLift r) i, hprod_mem r i⟩ :
            ↥(steenrodDegreePiece (Ntot - degC0'' k i))) = 0 := by
          apply Subtype.ext
          change d.z r.1 * M.entry (rLift r) i = 0
          rw [(M.hdeg (rLift r) i).1 (by dsimp [rLift]; omega), mul_zero]
        rw [hz, act_zero_elem hα, map_zero]
    rw [Finset.sum_congr rfl fun r _ => hterm_r r, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_sum, ← act_sum_left hα]
    have hsub :
        (∑ r : Fin (d.J + 1), (⟨d.z r.1 * M.entry (rLift r) i, hprod_mem r i⟩ :
          ↥(steenrodDegreePiece (Ntot - degC0'' k i)))) = ⟨w i, hw_deg i⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum]
      change ∑ r : Fin (d.J + 1), d.z r.1 * M.entry (rLift r) i = w i
      rw [hw_def i]
      refine Finset.sum_bij (fun r _ => (⟨r.1, by have := r.2; omega⟩ : Fin (J + 1))) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_univ _
      · intro r₁ _ r₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro r _; exact ⟨⟨r.1, by have := r.2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro r _; rfl
    rw [hsub]

theorem cosetSquaringStableMaps : CosetSquaringStableMaps := by
  intro S α σ hS hα hσ ι k hk hk1
  refine ⟨multiStageBase_exists S ι k (3 * 2 ^ (k + 1)), ?_⟩
  intro k'' M d₁ d₂ u₁ u₂
  obtain ⟨f₁, hf₁_base, hf₁_fiber⟩ :=
    build_f1 emSpaceHomotopicOfCohomEq hα hσ ι k hk k'' d₁ u₁
  obtain ⟨f₂, hf₂_base, hf₂_fiber⟩ :=
    build_f_rho emSpaceAddExists emSpaceHomotopicOfCohomEq hS hα hσ ι k M k''
      k hk (le_refl _) (by omega) d₁ u₁ (3 * 2 ^ k + 1) (4 * 2 ^ (k + 1) + 2 ^ k)
      (by rw [Nat.pow_succ]; ring) rfl
      (rhoK k M d₁.z) (fun _ => rfl) (rhoK_deg M d₁)
  obtain ⟨f₃, hf₃_base, hf₃_fiber⟩ :=
    build_f_rho emSpaceAddExists emSpaceHomotopicOfCohomEq hS hα hσ ι k M k''
      (k + 1) hk1 (by omega) (le_refl _) d₂ u₂ (2 ^ (k + 2) + 1) (5 * 2 ^ (k + 1))
      (by rw [Nat.pow_succ]; ring) (by ring)
      (rhoKSucc k M d₂.z) (fun _ => rfl) (rhoKSucc_deg M d₂)
  exact ⟨{
    f₁ := f₁
    f₂ := f₂
    f₃ := f₃
    hf₁_base := hf₁_base
    hf₂_base := hf₂_base
    hf₃_base := hf₃_base
    hf₁_fiber := hf₁_fiber
    hf₂_fiber := hf₂_fiber
    hf₃_fiber := hf₃_fiber
  }⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Maps.Basic
