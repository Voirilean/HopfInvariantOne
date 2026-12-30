import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.HofibSquare

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.HofibMap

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
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.HofibSquare

noncomputable section

def hofibMapOfSquare {B₁ B₂ K₁ K₂ : Type}
    [TopologicalSpace B₁] [TopologicalSpace B₂] [TopologicalSpace K₁] [TopologicalSpace K₂]
    (k₁ : C(B₁, K₁)) (k₂ : C(B₂, K₂)) (x₀ : B₁) (y₀ : B₂)
    (b : C(B₁, B₂)) (h : C(K₁, K₂))
    (H : ContinuousMap.Homotopy (h.comp k₁) (k₂.comp b))
    (p : Path y₀ (b x₀)) :
    C(HomotopyFiber k₁ (k₁ x₀), HomotopyFiber k₂ (k₂ y₀)) :=
  let α := baseBridge k₁ k₂ x₀ y₀ b h H p
  { toFun := fun q =>
      ⟨(b q.1.1,
        ⟨concat3Fun (fun t => α t) (fun t => h (q.1.2 t)) (fun t => H (t, q.1.1)),
         by
           have hc := continuous_concat3 (X := Unit)
             (fun _ t => α t) (fun _ t => h (q.1.2 t)) (fun _ t => H (t, q.1.1))
             (α.continuous.comp continuous_snd)
             (h.continuous.comp (q.1.2.continuous.comp continuous_snd))
             (H.continuous.comp (continuous_snd.prod_mk continuous_const))
             (fun _ => by dsimp only; rw [baseBridge_one, q.2.1])
             (fun _ => by dsimp only; rw [q.2.2, H.apply_zero]; rfl)
           exact hc.comp ((continuous_const (y := ())).prod_mk continuous_id)⟩),
       by
         constructor
         · dsimp only [ContinuousMap.coe_mk]
           rw [concat3Fun_zero, baseBridge_zero]
         · dsimp only [ContinuousMap.coe_mk]
           rw [concat3Fun_one, H.apply_one]
           rfl⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine (b.continuous.comp (continuous_fst.comp continuous_subtype_val)).prod_mk ?_
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact continuous_concat3
        (fun (_ : HomotopyFiber k₁ (k₁ x₀)) t => α t)
        (fun q t => h (q.1.2 t))
        (fun q t => H (t, q.1.1))
        (α.continuous.comp continuous_snd)
        (h.continuous.comp (ContinuousEval.continuous_eval.comp
          ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prod_mk continuous_snd)))
        (H.continuous.comp (continuous_snd.prod_mk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))))
        (fun q => by dsimp only; rw [baseBridge_one, q.2.1])
        (fun q => by dsimp only; rw [q.2.2, H.apply_zero]; rfl) }

lemma hofibMapOfSquare_proj {B₁ B₂ K₁ K₂ : Type}
    [TopologicalSpace B₁] [TopologicalSpace B₂] [TopologicalSpace K₁] [TopologicalSpace K₂]
    (k₁ : C(B₁, K₁)) (k₂ : C(B₂, K₂)) (x₀ : B₁) (y₀ : B₂)
    (b : C(B₁, B₂)) (h : C(K₁, K₂))
    (H : ContinuousMap.Homotopy (h.comp k₁) (k₂.comp b))
    (p : Path y₀ (b x₀)) :
    (homotopyFiberProj k₂ (k₂ y₀)).comp (hofibMapOfSquare k₁ k₂ x₀ y₀ b h H p) =
      b.comp (homotopyFiberProj k₁ (k₁ x₀)) := rfl

def loopMapOf {K₁ K₂ : Type} [TopologicalSpace K₁] [TopologicalSpace K₂]
    (h : C(K₁, K₂)) (b₁ : K₁) :
    C(HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K₁ b₁, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K₂ (h b₁)) where
  toFun γ := ⟨h.comp γ.1, by simp [γ.2.1], by simp [γ.2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact h.continuous.comp (ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd))

lemma evalLoop_comp_suspMap_loopMapOf {K₁ K₂ : Type}
    [TopologicalSpace K₁] [TopologicalSpace K₂] (h : C(K₁, K₂)) (b₁ : K₁) :
    (evalLoop K₂ (h b₁)).comp (suspMap (loopMapOf h b₁)) = h.comp (evalLoop K₁ b₁) := by
  ext z
  refine Quot.inductionOn z fun ⟨γ, t⟩ => ?_
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, evalLoop, suspMap, loopMapOf]

set_option maxHeartbeats 800000 in
lemma hofibMapOfSquare_incl_homotopic {B₁ B₂ K₁ K₂ : Type}
    [TopologicalSpace B₁] [TopologicalSpace B₂] [TopologicalSpace K₁] [TopologicalSpace K₂]
    (k₁ : C(B₁, K₁)) (k₂ : C(B₂, K₂)) (x₀ : B₁) (y₀ : B₂)
    (b : C(B₁, B₂)) (h : C(K₁, K₂))
    (H : ContinuousMap.Homotopy (h.comp k₁) (k₂.comp b))
    (p : Path y₀ (b x₀)) :
    ContinuousMap.Homotopic
      ((hofibMapOfSquare k₁ k₂ x₀ y₀ b h H p).comp (homotopyFiberIncl k₁ x₀))
      ((homotopyFiberIncl k₂ y₀).comp
        ((loopConj (baseBridge k₁ k₂ x₀ y₀ b h H p)
          (baseBridge_zero k₁ k₂ x₀ y₀ b h H p)
          (baseBridge_one k₁ k₂ x₀ y₀ b h H p)).comp (loopMapOf h (k₁ x₀)))) := by
  let α := baseBridge k₁ k₂ x₀ y₀ b h H p
  let seg3 : unitInterval → unitInterval → unitInterval := fun s u =>
    Set.projIcc 0 1 zero_le_one (1 - ((1 : ℝ) / 2 + (1 : ℝ) / 2 * (s : ℝ)) * (u : ℝ))
  have hseg3_cont : Continuous (fun q : unitInterval × unitInterval => seg3 q.1 q.2) :=
    continuous_projIcc.comp
      (continuous_const.sub
        ((continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
          (continuous_subtype_val.comp continuous_snd)))
  have hseg3_zero : ∀ s : unitInterval, seg3 s 0 = 1 := fun s =>
    Set.projIcc_of_right_le zero_le_one (by norm_num)
  have hseg3_one : ∀ s : unitInterval, α (seg3 s 1) = k₂ (p (unitInterval.symm s)) := fun s => by
    have hval : 1 - ((1 : ℝ) / 2 + (1 : ℝ) / 2 * (s : ℝ)) * ((1 : unitInterval) : ℝ) =
        (1 - (s : ℝ)) / 2 := by simp; ring
    have hs1 : (1 - (s : ℝ)) / 2 ≤ 1 / 2 := by linarith [s.2.1]
    have hs0 : 0 ≤ (1 - (s : ℝ)) / 2 := by linarith [s.2.2]
    have hmem : seg3 s 1 = ⟨(1 - (s : ℝ)) / 2, hs0, by linarith [s.2.1]⟩ := by
      unfold seg3; rw [hval]; exact Set.projIcc_of_mem zero_le_one ⟨hs0, by linarith [s.2.1]⟩
    change (if ((seg3 s 1 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [hmem, if_pos hs1]
    congr 1
    have h2 : seg 2 0 ⟨(1 - (s : ℝ)) / 2, hs0, by linarith [s.2.1]⟩ = unitInterval.symm s := by
      apply Subtype.ext
      have harg : (2 : ℝ) * ((1 - (s : ℝ)) / 2) + 0 = 1 - (s : ℝ) := by ring
      unfold seg; simp only [harg]
      exact congrArg Subtype.val
        (Set.projIcc_of_mem zero_le_one ⟨by linarith [s.2.2], by linarith [s.2.1]⟩)
    rw [h2]
  refine ⟨{
    toFun := fun q =>
      ⟨(p (unitInterval.symm q.1),
        ⟨concat3Fun (fun t => α t) (fun t => h (q.2.1 t)) (fun t => α (seg3 q.1 t)),
         by
           have hc := continuous_concat3 (X := Unit)
             (fun _ t => α t) (fun _ t => h (q.2.1 t)) (fun _ t => α (seg3 q.1 t))
             (α.continuous.comp continuous_snd)
             (h.continuous.comp (q.2.1.continuous.comp continuous_snd))
             (α.continuous.comp (hseg3_cont.comp (continuous_const.prod_mk continuous_snd)))
             (fun _ => by dsimp only; rw [baseBridge_one, q.2.2.1])
             (fun _ => by dsimp only; rw [q.2.2.2, hseg3_zero, baseBridge_one])
           exact hc.comp ((continuous_const (y := ())).prod_mk continuous_id)⟩),
       by
         constructor
         · dsimp only [ContinuousMap.coe_mk]
           rw [concat3Fun_zero, baseBridge_zero]
         · dsimp only [ContinuousMap.coe_mk]
           rw [concat3Fun_one, hseg3_one]⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine (p.continuous.comp (unitInterval.continuous_symm.comp continuous_fst)).prod_mk ?_
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact continuous_concat3
        (fun (_ : unitInterval × HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K₁ (k₁ x₀)) t => α t)
        (fun q t => h (q.2.1 t))
        (fun q t => α (seg3 q.1 t))
        (α.continuous.comp continuous_snd)
        (h.continuous.comp (ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk continuous_snd)))
        (α.continuous.comp (hseg3_cont.comp
          ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)))
        (fun q => by dsimp only; rw [baseBridge_one, q.2.2.1])
        (fun q => by dsimp only; rw [q.2.2.2, hseg3_zero, baseBridge_one])
    map_zero_left := fun γ => by
      apply Subtype.ext
      apply Prod.ext
      · change p (unitInterval.symm 0) = b x₀
        rw [unitInterval.symm_zero, p.target]
      · ext t
        dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hofibMapOfSquare,
          homotopyFiberIncl, loopConj, loopMapOf]
        unfold concat3Fun
        split_ifs with h1 h2
        · rfl
        · rfl
        · let u := seg 3 (-2) t
          have hu : seg3 0 u = ⟨1 - (u : ℝ) / 2, by linarith [u.2.2], by linarith [u.2.1]⟩ := by
            unfold seg3
            have hval : 1 - ((1 : ℝ) / 2 + (1 : ℝ) / 2 * ((0 : unitInterval) : ℝ)) * (u : ℝ) =
                1 - (u : ℝ) / 2 := by simp; ring
            rw [hval]
            exact Set.projIcc_of_mem zero_le_one ⟨by linarith [u.2.2], by linarith [u.2.1]⟩
          change α (seg3 0 u) = H (u, x₀)
          rw [hu]
          exact baseBridge_seg3_zero k₁ k₂ x₀ y₀ b h H p u
    map_one_left := fun γ => by
      apply Subtype.ext
      apply Prod.ext
      · change p (unitInterval.symm 1) = y₀
        rw [unitInterval.symm_one, p.source]
      · ext t
        dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hofibMapOfSquare,
          homotopyFiberIncl, loopConj, loopMapOf]
        unfold concat3Fun
        split_ifs with h1 h2
        · rfl
        · rfl
        · dsimp only
          congr 1
          let u := seg 3 (-2) t
          apply Subtype.ext
          unfold seg3
          have hval : 1 - ((1 : ℝ) / 2 + (1 : ℝ) / 2 * ((1 : unitInterval) : ℝ)) * (u : ℝ) =
              1 - (u : ℝ) := by simp only [Set.Icc.coe_one]; ring
          rw [hval]
          exact congrArg Subtype.val
            (Set.projIcc_of_mem zero_le_one ⟨by linarith [u.2.2], by linarith [u.2.1]⟩) }⟩

lemma hofibMapOfSquare_pullback_loop {S : SteenrodSquareOperations}
    {σ : SuspensionStructure S} (hσ : SuspensionPropsV3 S σ)
    {B₁ B₂ K₁ K₂ : Type} [TopologicalSpace B₁] [TopologicalSpace B₂]
    [TopologicalSpace K₁] [TopologicalSpace K₂]
    (k₁ : C(B₁, K₁)) (k₂ : C(B₂, K₂)) (x₀ : B₁) (y₀ : B₂)
    (b : C(B₁, B₂)) (h : C(K₁, K₂))
    (H : ContinuousMap.Homotopy (h.comp k₁) (k₂.comp b))
    (p : Path y₀ (b x₀))
    {q : ℕ} (hq : 1 ≤ q) (c : SingCohomology K₂ (q + 1)) :
    cohomologyMap
      ((loopConj (baseBridge k₁ k₂ x₀ y₀ b h H p)
        (baseBridge_zero k₁ k₂ x₀ y₀ b h H p)
        (baseBridge_one k₁ k₂ x₀ y₀ b h H p)).comp (loopMapOf h (k₁ x₀))) q
      ((σ.susp q hq).symm (cohomologyMap (evalLoop K₂ (k₂ y₀)) (q + 1) c)) =
    (σ.susp q hq).symm
      (cohomologyMap (evalLoop K₁ (k₁ x₀)) (q + 1) (cohomologyMap h (q + 1) c)) := by
  apply (σ.susp q hq).injective
  rw [hσ.natural, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
  have hcomp_susp :
      suspMap ((loopConj (baseBridge k₁ k₂ x₀ y₀ b h H p)
          (baseBridge_zero k₁ k₂ x₀ y₀ b h H p)
          (baseBridge_one k₁ k₂ x₀ y₀ b h H p)).comp (loopMapOf h (k₁ x₀))) =
        (suspMap (loopConj (baseBridge k₁ k₂ x₀ y₀ b h H p)
          (baseBridge_zero k₁ k₂ x₀ y₀ b h H p)
          (baseBridge_one k₁ k₂ x₀ y₀ b h H p))).comp (suspMap (loopMapOf h (k₁ x₀))) := by
    ext z
    refine Quot.inductionOn z fun ⟨γ, t⟩ => ?_
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, suspMap]
  rw [hcomp_susp, ← ContinuousMap.comp_assoc]
  obtain ⟨Hconj⟩ := evalLoop_comp_suspMap_loopConj_homotopic
    (baseBridge k₁ k₂ x₀ y₀ b h H p)
    (baseBridge_zero k₁ k₂ x₀ y₀ b h H p)
    (baseBridge_one k₁ k₂ x₀ y₀ b h H p)
  rw [cohomologyMap_comp, LinearMap.comp_apply, homotopy_invariance Hconj (q + 1),
    ← LinearMap.comp_apply, ← cohomologyMap_comp,
    evalLoop_comp_suspMap_loopMapOf, cohomologyMap_comp, LinearMap.comp_apply]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.HofibMap
