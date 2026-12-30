import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Hofib.SquareHtpy
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.PairCompressEquiv
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.PairRed
import HopfInvariantOne.Impl.Cohomology.TwoCell.Toolkit

/-!
# Homotopy-Fiber Comparison Maps and Cohomology Equivalences

Given a homotopy-commutative square `H : hFiber ∘ kU ≃ kV ∘ gBase` with `gBase x₀ = y₀`,
constructs:
- `fiberInducedMap : C(HomotopyFiber kU (kU x₀), HomotopyFiber kV (kV y₀))`
- `fiberLoopInducedMap : C(LoopSpace K (kU x₀), LoopSpace L (kV y₀))`
strictly commuting with `homotopyFiberProj` and `homotopyFiberIncl`, and proves that both induce
bijections on `SingCohomology` in every degree `q ≥ 0` whenever `gBase` and `hFiber` satisfy
`HasBallLift` in all dimensions and the relevant spaces are path-connected.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Hofib.HofibBallLift

open scoped Classical Topology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj (exists_smul_cohomologyOne_of_pathConnected)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.DoubleSuspSwap
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.LoopConj
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.CylHomeo
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.LoopBallLift
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.PairCompressEquiv
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Hofib.SquareHtpy

noncomputable section

/-! ## Section 1: Degree-0 Cohomology Bijection and Path-Connectedness of Homotopy Fibers -/

private lemma clamp01_eq_zero' {x : ℝ} (hx : x ≤ 0) : clamp01 x = 0 := by
  apply Subtype.ext
  change max 0 (min 1 x) = 0
  rw [min_eq_right (le_trans hx zero_le_one), max_eq_left hx]

private lemma clamp01_eq_one' {x : ℝ} (hx : 1 ≤ x) : clamp01 x = 1 := by
  apply Subtype.ext
  change max 0 (min 1 x) = 1
  rw [min_eq_left hx, max_eq_right zero_le_one]

theorem cohomologyMap_bijective_zero_of_pathConnected {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : C(X, Y)) :
    Function.Bijective (cohomologyMap f 0) := by
  constructor
  · intro u v huv
    obtain ⟨a, rfl⟩ := exists_smul_cohomologyOne_of_pathConnected u
    obtain ⟨b, rfl⟩ := exists_smul_cohomologyOne_of_pathConnected v
    simp only [map_smul, cohomologyMap_zero_cohomologyOne] at huv
    have hsub : (a - b) • cohomologyOne X = 0 := by rw [sub_smul, huv, sub_self]
    have hab : a = b := by
      by_contra hne
      have h1 : a - b = 1 := by
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | decide
      rw [h1, one_smul] at hsub
      exact cohomologyOne_ne_zero X hsub
    rw [hab]
  · intro w
    obtain ⟨a, rfl⟩ := exists_smul_cohomologyOne_of_pathConnected w
    exact ⟨a • cohomologyOne Y, by rw [map_smul, cohomologyMap_zero_cohomologyOne]⟩

theorem pathConnectedSpace_homotopyFiber {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    [PathConnectedSpace B] (k : C(B, K)) (x₀ : B)
    [PathConnectedSpace (Specs.SecOpsCosetModelSplit.LoopSpace K (k x₀))] :
    PathConnectedSpace (HomotopyFiber k (k x₀)) := by
  let pt0 : HomotopyFiber k (k x₀) := ⟨(x₀, ContinuousMap.const unitInterval (k x₀)), rfl, rfl⟩
  refine ⟨⟨pt0⟩, fun p q => ?_⟩
  have hjoin : ∀ z : HomotopyFiber k (k x₀), Joined z pt0 := fun z => by
    obtain ⟨α⟩ := PathConnectedSpace.joined z.1.1 x₀
    let pathEnd : Specs.SecOpsCosetModelSplit.LoopSpace K (k x₀) :=
      ⟨⟨fun t => seg3 (fun u => z.1.2 u) (fun u => k (α u)) (fun _ => k x₀) t,
        continuous_seg3_I z.1.2.continuous (k.continuous.comp α.continuous) continuous_const
          (z.2.2.trans (congrArg k α.source.symm)) (congrArg k α.target)⟩,
       by simp only [ContinuousMap.coe_mk]; exact (seg3_zero _ _ _).trans z.2.1,
       by simp only [ContinuousMap.coe_mk]; exact seg3_one _ _ _⟩
    let zMid : HomotopyFiber k (k x₀) :=
      ⟨(z.1.1, ⟨fun t => seg3 (fun u => z.1.2 u) (fun _ => k z.1.1) (fun _ => k z.1.1) t,
        continuous_seg3_I z.1.2.continuous continuous_const continuous_const z.2.2 rfl⟩),
       by simp only [ContinuousMap.coe_mk]; exact (seg3_zero _ _ _).trans z.2.1,
       by simp only [ContinuousMap.coe_mk]; exact seg3_one _ _ _⟩
    have h1 : Joined z zMid := by
      refine ⟨{
        toFun := fun s =>
          ⟨(z.1.1, ⟨fun t => z.1.2 (clamp01 ((1 + 2 * (s : ℝ)) * (t : ℝ))),
            z.1.2.continuous.comp (continuous_clamp01.comp (continuous_const.mul continuous_subtype_val))⟩),
           by
             simp only [ContinuousMap.coe_mk]
             have h0 : clamp01 ((1 + 2 * (s : ℝ)) * ((0 : unitInterval) : ℝ)) = 0 := by
               apply clamp01_eq_zero'; simp
             rw [h0, z.2.1],
           by
             simp only [ContinuousMap.coe_mk]
             have h1 : clamp01 ((1 + 2 * (s : ℝ)) * ((1 : unitInterval) : ℝ)) = 1 := by
               apply clamp01_eq_one'; simp; linarith [s.2.1]
             rw [h1, z.2.2]⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (continuous_const.prod_mk ?_) _
          refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
          exact z.1.2.continuous.comp (continuous_clamp01.comp
            ((continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
              (continuous_subtype_val.comp continuous_snd)))
        source' := by
          apply Subtype.ext; refine Prod.ext rfl ?_; apply ContinuousMap.ext; intro t
          change z.1.2 (clamp01 ((1 + 2 * (0 : ℝ)) * (t : ℝ))) = z.1.2 t
          congr 1; apply Subtype.ext
          change max 0 (min 1 ((1 + 2 * (0 : ℝ)) * (t : ℝ))) = (t : ℝ)
          rw [show (1 + 2 * (0 : ℝ)) * (t : ℝ) = (t : ℝ) by ring,
            min_eq_right t.2.2, max_eq_right t.2.1]
        target' := by
          apply Subtype.ext; refine Prod.ext rfl ?_; apply ContinuousMap.ext; intro t
          change z.1.2 (clamp01 ((1 + 2 * (1 : ℝ)) * (t : ℝ))) =
            seg3 (fun u => z.1.2 u) (fun _ => k z.1.1) (fun _ => k z.1.1) t
          unfold seg3
          split_ifs with h1 h2
          · congr 1; apply Subtype.ext; simp [clamp01]; norm_num
          · rw [clamp01_eq_one' (by linarith), z.2.2]
          · rw [clamp01_eq_one' (by linarith), z.2.2] }⟩
    let seg2 : unitInterval × unitInterval → K := fun q =>
      k (α ⟨(q.1 : ℝ) * (q.2 : ℝ), mul_nonneg q.1.2.1 q.2.2.1, mul_le_one₀ q.1.2.2 q.2.2.1 q.2.2.2⟩)
    let seg3f : unitInterval × unitInterval → K := fun q => k (α q.1)
    have h2 : Joined zMid (homotopyFiberIncl k x₀ pathEnd) := by
      refine ⟨{
        toFun := fun s =>
          ⟨(α s, ⟨fun t => seg3 (fun u => z.1.2 u) (fun u => seg2 (s, u)) (fun u => seg3f (s, u)) t,
            continuous_seg3_I z.1.2.continuous
              (by
                dsimp only [seg2]
                exact k.continuous.comp (α.continuous.comp (Continuous.subtype_mk
                  (continuous_const.mul continuous_subtype_val) _)))
              (by dsimp only [seg3f]; exact continuous_const)
              (by
                dsimp only [seg2]
                have hz : ∀ h, (⟨(s : ℝ) * ((0 : unitInterval) : ℝ), h⟩ : unitInterval) = 0 := fun _ =>
                  Subtype.ext (by simp)
                rw [hz, α.source, z.2.2])
              (by
                dsimp only [seg2, seg3f]
                have h1 : ∀ h, (⟨(s : ℝ) * ((1 : unitInterval) : ℝ), h⟩ : unitInterval) = s := fun _ =>
                  Subtype.ext (by simp)
                rw [h1])⟩),
           by simp only [ContinuousMap.coe_mk]; exact (seg3_zero _ _ _).trans z.2.1,
           by simp only [ContinuousMap.coe_mk]; exact seg3_one _ _ _⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ((α.continuous).prod_mk ?_) _
          refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
          refine continuous_seg3 (f₁ := fun q : unitInterval × unitInterval => z.1.2 q.2)
            (f₂ := seg2) (f₃ := seg3f)
            (z.1.2.continuous.comp continuous_snd)
            (k.continuous.comp (α.continuous.comp (Continuous.subtype_mk
              ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)) _)))
            (k.continuous.comp (α.continuous.comp continuous_fst))
            (fun s => by
              dsimp only [seg2]
              have hz : ∀ h, (⟨(s : ℝ) * ((0 : unitInterval) : ℝ), h⟩ : unitInterval) = 0 := fun _ =>
                Subtype.ext (by simp)
              rw [hz, α.source, z.2.2])
            (fun s => by
              dsimp only [seg2, seg3f]
              have h1 : ∀ h, (⟨(s : ℝ) * ((1 : unitInterval) : ℝ), h⟩ : unitInterval) = s := fun _ =>
                Subtype.ext (by simp)
              rw [h1])
        source' := by
          apply Subtype.ext; apply Prod.ext α.source; apply ContinuousMap.ext; intro t
          dsimp only [zMid, ContinuousMap.coe_mk]
          unfold seg3; split_ifs
          · rfl
          · dsimp only [seg2]
            have hz : ∀ (r : unitInterval) h, (⟨((0 : unitInterval) : ℝ) * (r : ℝ), h⟩ : unitInterval) = 0 := fun _ _ =>
              Subtype.ext (by simp)
            rw [hz, α.source]
          · dsimp only [seg3f]; rw [α.source]
        target' := by
          apply Subtype.ext; apply Prod.ext α.target; apply ContinuousMap.ext; intro t
          dsimp only [homotopyFiberIncl, pathEnd, ContinuousMap.coe_mk]
          unfold seg3; split_ifs
          · rfl
          · dsimp only [seg2]
            have h1 : ∀ (r : unitInterval) h, (⟨((1 : unitInterval) : ℝ) * (r : ℝ), h⟩ : unitInterval) = r := fun _ _ =>
              Subtype.ext (by simp)
            rw [h1]
          · dsimp only [seg3f]; rw [α.target] }⟩
    obtain ⟨h3⟩ := PathConnectedSpace.joined pathEnd ⟨ContinuousMap.const unitInterval (k x₀), rfl, rfl⟩
    exact h1.trans (h2.trans ⟨h3.map (homotopyFiberIncl k x₀).continuous⟩)
  exact (hjoin p).trans (hjoin q).symm

/-! ## Section 2: `loopConj` is a Homotopy Equivalence -/

private def seg3ConstHtpy {Y : Type} [TopologicalSpace Y] (y₀ : Y) :
    ContinuousMap.Homotopy
      (⟨fun γ : Specs.SecOpsCosetModelSplit.LoopSpace Y y₀ =>
        ⟨⟨fun t => seg3 (fun _ => y₀) (fun u => γ.1 u) (fun _ => y₀) t,
          continuous_seg3_I continuous_const γ.1.continuous continuous_const γ.2.1.symm γ.2.2⟩,
         by simp only [ContinuousMap.coe_mk]; exact seg3_zero _ _ _,
         by simp only [ContinuousMap.coe_mk]; exact seg3_one _ _ _⟩,
        by
          refine Continuous.subtype_mk ?_ _
          refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
          exact continuous_seg3 continuous_const
            (ContinuousEval.continuous_eval.comp
              ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd))
            continuous_const (fun γ => γ.2.1.symm) (fun γ => γ.2.2)⟩ :
        C(Specs.SecOpsCosetModelSplit.LoopSpace Y y₀, Specs.SecOpsCosetModelSplit.LoopSpace Y y₀))
      (ContinuousMap.id _) where
  toFun p :=
    let s : ℝ := p.1
    let γ := p.2
    ⟨⟨fun t => γ.1 (clamp01 ((3 - 2 * s) * (t : ℝ) - (1 - s))),
      γ.1.continuous.comp (continuous_clamp01.comp
        ((continuous_const.mul continuous_subtype_val).sub continuous_const))⟩,
     by
       simp only [ContinuousMap.coe_mk]
       rw [clamp01_eq_zero' (by simp; linarith [p.1.2.2]), γ.2.1],
     by
       simp only [ContinuousMap.coe_mk]
       rw [clamp01_eq_one' (by simp; linarith [p.1.2.2]), γ.2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk
        (continuous_clamp01.comp
          (((continuous_const.sub (continuous_const.mul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))).mul
            (continuous_subtype_val.comp continuous_snd)).sub
            (continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))))))
  map_zero_left γ := by
    apply Subtype.ext; apply ContinuousMap.ext; intro t
    change γ.1 (clamp01 ((3 - 2 * (0 : ℝ)) * (t : ℝ) - (1 - (0 : ℝ)))) =
      seg3 (fun _ => y₀) (fun u => γ.1 u) (fun _ => y₀) t
    unfold seg3
    split_ifs with h1 h2
    · rw [clamp01_eq_zero' (by linarith), γ.2.1]
    · congr 1; apply Subtype.ext; simp [clamp01]
    · rw [clamp01_eq_one' (by linarith), γ.2.2]
  map_one_left γ := by
    apply Subtype.ext; apply ContinuousMap.ext; intro t
    change γ.1 (clamp01 ((3 - 2 * (1 : ℝ)) * (t : ℝ) - (1 - (1 : ℝ)))) = γ.1 t
    congr 1; apply Subtype.ext
    change max 0 (min 1 ((3 - 2 * (1 : ℝ)) * (t : ℝ) - (1 - (1 : ℝ)))) = (t : ℝ)
    rw [show (3 - 2 * (1 : ℝ)) * (t : ℝ) - (1 - (1 : ℝ)) = (t : ℝ) by ring,
      min_eq_right t.2.2, max_eq_right t.2.1]

private lemma loopConj_comp_symm_homotopic {Y : Type} [TopologicalSpace Y] {y₀ y₁ : Y}
    (p : Path y₀ y₁) :
    ContinuousMap.Homotopic ((loopConj p).comp (loopConj p.symm)) (ContinuousMap.id _) := by
  let mulI : unitInterval → unitInterval → unitInterval := fun u r =>
    ⟨(u : ℝ) * (r : ℝ), mul_nonneg u.2.1 r.2.1, mul_le_one₀ u.2.2 r.2.1 r.2.2⟩
  have hmulI_cont : Continuous (fun q : unitInterval × unitInterval => mulI q.1 q.2) :=
    Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)) _
  let midFun : (unitInterval × Specs.SecOpsCosetModelSplit.LoopSpace Y y₀) × unitInterval → Y := fun q =>
    seg3 (fun v => p (mulI q.1.1 (unitInterval.symm v)))
      (fun v => q.1.2.1 v)
      (fun v => p (mulI q.1.1 v)) q.2
  have hmid_cont : Continuous midFun := by
    refine continuous_seg3
      (f₁ := fun q : (unitInterval × Specs.SecOpsCosetModelSplit.LoopSpace Y y₀) × unitInterval =>
        p (mulI q.1.1 (unitInterval.symm q.2)))
      (f₂ := fun q : (unitInterval × Specs.SecOpsCosetModelSplit.LoopSpace Y y₀) × unitInterval =>
        q.1.2.1 q.2)
      (f₃ := fun q : (unitInterval × Specs.SecOpsCosetModelSplit.LoopSpace Y y₀) × unitInterval =>
        p (mulI q.1.1 q.2))
      (p.continuous.comp (hmulI_cont.comp ((continuous_fst.comp continuous_fst).prod_mk
        (((continuous_const.sub continuous_subtype_val).subtype_mk _).comp continuous_snd))))
      (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk continuous_snd))
      (p.continuous.comp (hmulI_cont.comp ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)))
      (fun a => by
        dsimp only
        have hz : mulI a.1 (unitInterval.symm 1) = 0 := Subtype.ext (by simp [mulI, unitInterval.symm])
        rw [hz, p.source, a.2.2.1])
      (fun a => by
        dsimp only
        have hz : mulI a.1 0 = 0 := Subtype.ext (by simp [mulI])
        rw [hz, p.source, a.2.2.2])
  let bigFun : (unitInterval × Specs.SecOpsCosetModelSplit.LoopSpace Y y₀) × unitInterval → Y := fun q =>
    seg3 (fun r => p (mulI q.1.1 r))
      (fun r => midFun (q.1, r))
      (fun r => p (mulI q.1.1 (unitInterval.symm r))) q.2
  have hbig_cont : Continuous bigFun := by
    refine continuous_seg3
      (f₁ := fun q : (unitInterval × Specs.SecOpsCosetModelSplit.LoopSpace Y y₀) × unitInterval =>
        p (mulI q.1.1 q.2))
      (f₂ := midFun)
      (f₃ := fun q : (unitInterval × Specs.SecOpsCosetModelSplit.LoopSpace Y y₀) × unitInterval =>
        p (mulI q.1.1 (unitInterval.symm q.2)))
      (p.continuous.comp (hmulI_cont.comp ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)))
      hmid_cont
      (p.continuous.comp (hmulI_cont.comp ((continuous_fst.comp continuous_fst).prod_mk
        (((continuous_const.sub continuous_subtype_val).subtype_mk _).comp continuous_snd))))
      (fun a => by
        dsimp only [midFun]; rw [seg3_zero, unitInterval.symm_zero])
      (fun a => by
        dsimp only [midFun]; rw [seg3_one, unitInterval.symm_zero])
  let innerC : C(Specs.SecOpsCosetModelSplit.LoopSpace Y y₀, Specs.SecOpsCosetModelSplit.LoopSpace Y y₀) :=
    ⟨fun γ =>
      ⟨⟨fun t => seg3 (fun _ => y₀) (fun u => γ.1 u) (fun _ => y₀) t,
        continuous_seg3_I continuous_const γ.1.continuous continuous_const γ.2.1.symm γ.2.2⟩,
       by simp only [ContinuousMap.coe_mk]; exact seg3_zero _ _ _,
       by simp only [ContinuousMap.coe_mk]; exact seg3_one _ _ _⟩,
      by
        refine Continuous.subtype_mk ?_ _
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact continuous_seg3 continuous_const
          (ContinuousEval.continuous_eval.comp
            ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd))
          continuous_const (fun γ => γ.2.1.symm) (fun γ => γ.2.2)⟩
  have h1 : ContinuousMap.Homotopic (innerC.comp innerC) ((loopConj p).comp (loopConj p.symm)) :=
    ⟨{ toFun := fun a =>
        ⟨⟨fun t => bigFun (a, t), hbig_cont.comp (continuous_const.prod_mk continuous_id)⟩,
         by
           change bigFun (a, 0) = y₀
           dsimp only [bigFun]; rw [seg3_zero]
           have hz : mulI a.1 0 = 0 := Subtype.ext (by simp [mulI])
           rw [hz, p.source],
         by
           change bigFun (a, 1) = y₀
           dsimp only [bigFun]; rw [seg3_one]
           have hz : mulI a.1 (unitInterval.symm 1) = 0 := Subtype.ext (by simp [mulI, unitInterval.symm])
           rw [hz, p.source]⟩
       continuous_toFun := Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ hbig_cont) _
       map_zero_left := fun γ => by
         apply Subtype.ext; apply ContinuousMap.ext; intro t
         change bigFun ((0, γ), t) = _
         have hz : ∀ r, mulI 0 r = 0 := fun _ => Subtype.ext (by simp [mulI])
         dsimp only [bigFun, midFun, innerC, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
         unfold seg3; split_ifs
         · dsimp only; rw [hz, p.source]
         · dsimp only; split_ifs
           · rw [hz, p.source]
           · rfl
           · rw [hz, p.source]
         · dsimp only; rw [hz, p.source]
       map_one_left := fun γ => by
         apply Subtype.ext; apply ContinuousMap.ext; intro t
         change bigFun ((1, γ), t) = _
         have h1' : ∀ r, mulI 1 r = r := fun _ => Subtype.ext (by simp [mulI])
         dsimp only [bigFun, midFun, loopConj, Path.symm, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
         unfold seg3; split_ifs
         · dsimp only; rw [h1']
         · dsimp only; split_ifs
           · rw [h1']; rfl
           · rfl
           · rw [h1']; change p _ = p (unitInterval.symm (unitInterval.symm _)); rw [unitInterval.symm_symm]
         · dsimp only; rw [h1'] }⟩
  have h2 : ContinuousMap.Homotopic innerC (ContinuousMap.id _) := ⟨seg3ConstHtpy y₀⟩
  have h3 : ContinuousMap.Homotopic (innerC.comp innerC) (ContinuousMap.id _) :=
    (h2.hcomp h2).trans (by simpa using ContinuousMap.Homotopic.refl (ContinuousMap.id _))
  exact h1.symm.trans h3

def loopConjHomotopyEquiv {Y : Type} [TopologicalSpace Y] {y₀ y₁ : Y} (p : Path y₀ y₁) :
    ContinuousMap.HomotopyEquiv (Specs.SecOpsCosetModelSplit.LoopSpace Y y₁)
      (Specs.SecOpsCosetModelSplit.LoopSpace Y y₀) where
  toFun := loopConj p
  invFun := loopConj p.symm
  left_inv := by
    have h := loopConj_comp_symm_homotopic p.symm
    simpa [Path.symm_symm] using h
  right_inv := loopConj_comp_symm_homotopic p

/-! ## Section 3: Three-Factor Decomposition of `fiberInducedMap` -/

/-- Factor 1: postcompose the path coordinate by `hFiber`. -/
def hofibMapFiber {U K L : Type} [TopologicalSpace U] [TopologicalSpace K] [TopologicalSpace L]
    (kU : C(U, K)) (hFiber : C(K, L)) (x₀ : U) :
    C(HomotopyFiber kU (kU x₀), HomotopyFiber (hFiber.comp kU) (hFiber (kU x₀))) where
  toFun p := ⟨(p.1.1, hFiber.comp p.1.2), congrArg hFiber p.2.1, congrArg hFiber p.2.2⟩
  continuous_toFun :=
    Continuous.subtype_mk
      ((continuous_fst.comp continuous_subtype_val).prod_mk
        ((ContinuousMap.continuous_postcomp hFiber).comp (continuous_snd.comp continuous_subtype_val))) _

/-- Factor 1 preserves `HasBallLift` (shifted by 1, mirroring `loopMap_hasBallLift`). -/
theorem hofibMapFiber_hasBallLift {U K L : Type} [TopologicalSpace U] [TopologicalSpace K]
    [TopologicalSpace L] (kU : C(U, K)) (hFiber : C(K, L)) (x₀ : U) (m : ℕ)
    (hh : HasBallLift hFiber (m + 1)) :
    HasBallLift (hofibMapFiber kU hFiber x₀) m := by
  intro D₁ g hbd
  let e := cylBallHomeo m
  let D₁' : C(ClosedBall (m + 2), L) :=
    ⟨fun z => (D₁ (e.symm z).1).1.2 (e.symm z).2,
     continuous_eval.comp
       ((continuous_snd.comp (continuous_subtype_val.comp
         (D₁.continuous.comp (continuous_fst.comp e.symm.continuous)))).prod_mk
         (continuous_snd.comp e.symm.continuous))⟩
  let g'fun : Sphere (m + 1) → K := fun u =>
    let p := e.symm ⟨u.1, Metric.sphere_subset_closedBall u.2⟩
    if hw : ‖p.1.1‖ = 1 then
      (g ⟨p.1.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩).1.2 p.2
    else if p.2 = 0 then kU x₀
    else kU (D₁ p.1).1.1
  have hg'_cont : Continuous g'fun := by
    let A : Set (Sphere (m + 1)) := {u | ‖(e.symm ⟨u.1, Metric.sphere_subset_closedBall u.2⟩).1.1‖ = 1}
    let B0 : Set (Sphere (m + 1)) := {u | (e.symm ⟨u.1, Metric.sphere_subset_closedBall u.2⟩).2 = 0}
    let B1 : Set (Sphere (m + 1)) := {u | (e.symm ⟨u.1, Metric.sphere_subset_closedBall u.2⟩).2 = 1}
    have he_cont : Continuous (fun u : Sphere (m + 1) => e.symm ⟨u.1, Metric.sphere_subset_closedBall u.2⟩) :=
      e.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
    have hA_cl : IsClosed A :=
      isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp he_cont))) continuous_const
    have hB0_cl : IsClosed B0 := isClosed_eq (continuous_snd.comp he_cont) continuous_const
    have hB1_cl : IsClosed B1 := isClosed_eq (continuous_snd.comp he_cont) continuous_const
    have hcov : A ∪ B0 ∪ B1 = Set.univ := by
      ext u; simp only [Set.mem_union, Set.mem_univ, iff_true, A, B0, B1, Set.mem_setOf_eq]
      have h1 : ‖(e (e.symm ⟨u.1, Metric.sphere_subset_closedBall u.2⟩)).1‖ = 1 := by
        rw [e.apply_symm_apply]; have hu := u.2; rw [Metric.mem_sphere, dist_zero_right] at hu; exact hu
      rcases (norm_cylBallHomeo_eq_one_iff _ _).mp h1 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hA_cont : ContinuousOn g'fun A := by
      rw [continuousOn_iff_continuous_restrict]
      have heq : A.restrict g'fun = fun u : A =>
          (g ⟨(e.symm ⟨u.1.1, Metric.sphere_subset_closedBall u.1.2⟩).1.1,
            by rw [Metric.mem_sphere, dist_zero_right]; exact u.2⟩).1.2
            (e.symm ⟨u.1.1, Metric.sphere_subset_closedBall u.1.2⟩).2 := by
        ext u; simp only [Set.restrict_apply, g'fun]; exact dif_pos u.2
      rw [heq]
      exact continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp (g.continuous.comp (Continuous.subtype_mk
          (continuous_subtype_val.comp (continuous_fst.comp (he_cont.comp continuous_subtype_val))) _)))).prod_mk
          (continuous_snd.comp (he_cont.comp continuous_subtype_val)))
    have hB0_cont : ContinuousOn g'fun B0 := by
      have heq : Set.EqOn g'fun (fun _ => kU x₀) B0 := fun u hu => by
        dsimp only [g'fun]; split_ifs with hw h0
        · rw [hu]; exact (g _).2.1
        · rfl
        · exact absurd hu h0
      exact continuousOn_const.congr heq
    have hB1_cont : ContinuousOn g'fun B1 := by
      have heq : Set.EqOn g'fun (fun u => kU (D₁ (e.symm ⟨u.1, Metric.sphere_subset_closedBall u.2⟩).1).1.1) B1 :=
        fun u hu => by
          dsimp only [g'fun]; split_ifs with hw h0
          · rw [hu, (g _).2.2]
            have h := congrArg (fun q : HomotopyFiber (hFiber.comp kU) (hFiber (kU x₀)) => q.1.1)
              (hbd (e.symm ⟨u.1, Metric.sphere_subset_closedBall u.2⟩).1 hw)
            exact congrArg kU h.symm
          · exfalso; rw [hu] at h0; exact one_ne_zero h0
          · rfl
      exact (kU.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp
        (D₁.continuous.comp (continuous_fst.comp he_cont))))).continuousOn.congr heq
    rw [continuous_iff_isClosed]
    intro s hs
    have hpre : g'fun ⁻¹' s = (A ∩ g'fun ⁻¹' s) ∪ (B0 ∩ g'fun ⁻¹' s) ∪ (B1 ∩ g'fun ⁻¹' s) := by
      rw [← Set.union_inter_distrib_right, ← Set.union_inter_distrib_right, hcov, Set.univ_inter]
    rw [hpre]
    exact ((hA_cont.preimage_isClosed_of_isClosed hA_cl hs).union
      (hB0_cont.preimage_isClosed_of_isClosed hB0_cl hs)).union
      (hB1_cont.preimage_isClosed_of_isClosed hB1_cl hs)
  let g' : C(Sphere (m + 1), K) := ⟨g'fun, hg'_cont⟩
  have hbd' : ∀ (z : ClosedBall (m + 2)) (hz : ‖z.1‖ = 1),
      D₁' z = hFiber (g' ⟨z.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hz⟩) := by
    intro z hz
    change (D₁ (e.symm z).1).1.2 (e.symm z).2 = hFiber (g'fun _)
    dsimp only [g'fun]
    split_ifs with hw h0
    · have h := hbd (e.symm z).1 hw
      exact congrArg (fun q => q.1.2 (e.symm z).2) h
    · rw [h0]; exact (D₁ _).2.1
    · have h1 : ‖(e (e.symm z)).1‖ = 1 := by rw [e.apply_symm_apply]; exact hz
      rcases (norm_cylBallHomeo_eq_one_iff (e.symm z).1 (e.symm z).2).mp h1 with h' | h0' | h1'
      · exact absurd h' hw
      · exact absurd h0' h0
      · rw [h1']; exact (D₁ _).2.2
  obtain ⟨β', K', hβ', hK'0, hK'1, hK'bd⟩ := hh D₁' g' hbd'
  have hβ'_0 : ∀ w : ClosedBall (m + 1), β' (e (w, 0)) = kU x₀ := fun w => by
    have hz : ‖(e (w, 0)).1‖ = 1 := (norm_cylBallHomeo_eq_one_iff w 0).mpr (Or.inr (Or.inl rfl))
    rw [hβ' (e (w, 0)) hz]; dsimp only [g', ContinuousMap.coe_mk, g'fun]
    have hsym : e.symm ⟨(e (w, 0)).1, Metric.sphere_subset_closedBall (by rw [Metric.mem_sphere, dist_zero_right]; exact hz)⟩ = (w, 0) :=
      e.symm_apply_apply (w, 0)
    simp only [hsym]; split_ifs with hw
    · exact (g _).2.1
    · rfl
  have hβ'_1 : ∀ w : ClosedBall (m + 1), β' (e (w, 1)) = kU (D₁ w).1.1 := fun w => by
    have hz : ‖(e (w, 1)).1‖ = 1 := (norm_cylBallHomeo_eq_one_iff w 1).mpr (Or.inr (Or.inr rfl))
    rw [hβ' (e (w, 1)) hz]; dsimp only [g', ContinuousMap.coe_mk, g'fun]
    have hsym : e.symm ⟨(e (w, 1)).1, Metric.sphere_subset_closedBall (by rw [Metric.mem_sphere, dist_zero_right]; exact hz)⟩ = (w, 1) :=
      e.symm_apply_apply (w, 1)
    simp only [hsym]; split_ifs with hw h0
    · rw [(g _).2.2]
      have h := congrArg (fun q : HomotopyFiber (hFiber.comp kU) (hFiber (kU x₀)) => q.1.1) (hbd w hw)
      exact congrArg kU h.symm
    · exact absurd h0 one_ne_zero
    · rfl
  let β : C(ClosedBall (m + 1), HomotopyFiber kU (kU x₀)) :=
    ⟨fun w =>
      ⟨((D₁ w).1.1, ⟨fun t => β' (e (w, t)), β'.continuous.comp (e.continuous.comp (continuous_const.prod_mk continuous_id))⟩),
       hβ'_0 w, hβ'_1 w⟩,
     by
       refine Continuous.subtype_mk ((continuous_fst.comp (continuous_subtype_val.comp D₁.continuous)).prod_mk ?_) _
       refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
       exact β'.continuous.comp e.continuous⟩
  let K : C(unitInterval × ClosedBall (m + 1), HomotopyFiber (hFiber.comp kU) (hFiber (kU x₀))) :=
    ⟨fun sw =>
      ⟨((D₁ sw.2).1.1, ⟨fun t => K' (sw.1, e (sw.2, t)),
        K'.continuous.comp (continuous_const.prod_mk (e.continuous.comp (continuous_const.prod_mk continuous_id)))⟩),
       by
         change K' (sw.1, e (sw.2, 0)) = hFiber (kU x₀)
         have hz : ‖(e (sw.2, 0)).1‖ = 1 := (norm_cylBallHomeo_eq_one_iff sw.2 0).mpr (Or.inr (Or.inl rfl))
         rw [hK'bd sw.1 (e (sw.2, 0)) hz, hβ'_0 sw.2],
       by
         change K' (sw.1, e (sw.2, 1)) = hFiber (kU (D₁ sw.2).1.1)
         have hz : ‖(e (sw.2, 1)).1‖ = 1 := (norm_cylBallHomeo_eq_one_iff sw.2 1).mpr (Or.inr (Or.inr rfl))
         rw [hK'bd sw.1 (e (sw.2, 1)) hz, hβ'_1 sw.2]⟩,
     by
       refine Continuous.subtype_mk
         ((continuous_fst.comp (continuous_subtype_val.comp (D₁.continuous.comp continuous_snd))).prod_mk ?_) _
       refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
       exact K'.continuous.comp ((continuous_fst.comp continuous_fst).prod_mk
         (e.continuous.comp ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)))⟩
  refine ⟨β, K, ?_, ?_, ?_, ?_⟩
  · intro w hw
    apply Subtype.ext; apply Prod.ext
    · exact congrArg (fun q => q.1.1) (hbd w hw)
    · apply ContinuousMap.ext; intro t
      change β' (e (w, t)) = _
      have hz : ‖(e (w, t)).1‖ = 1 := (norm_cylBallHomeo_eq_one_iff w t).mpr (Or.inl hw)
      rw [hβ' (e (w, t)) hz]; dsimp only [g', ContinuousMap.coe_mk, g'fun]
      have hsym : e.symm ⟨(e (w, t)).1, Metric.sphere_subset_closedBall (by rw [Metric.mem_sphere, dist_zero_right]; exact hz)⟩ = (w, t) :=
        e.symm_apply_apply (w, t)
      simp only [hsym, dif_pos hw]
  · intro w
    apply Subtype.ext; refine Prod.ext rfl ?_; apply ContinuousMap.ext; intro t
    change K' (0, e (w, t)) = (D₁ w).1.2 t
    rw [hK'0 (e (w, t))]
    change (D₁ (e.symm (e (w, t))).1).1.2 (e.symm (e (w, t))).2 = _
    rw [e.symm_apply_apply]
  · intro w
    apply Subtype.ext; refine Prod.ext rfl ?_; apply ContinuousMap.ext; intro t
    change K' (1, e (w, t)) = hFiber (β' (e (w, t)))
    exact hK'1 (e (w, t))
  · intro s w hw
    apply Subtype.ext; refine Prod.ext rfl ?_; apply ContinuousMap.ext; intro t
    change K' (s, e (w, t)) = hFiber (β' (e (w, t)))
    exact hK'bd s (e (w, t)) ((norm_cylBallHomeo_eq_one_iff w t).mpr (Or.inl hw))

/-- Factor 2: homotopy-induced map on homotopy fibers. -/
def hofibMapHtpyFun {U L : Type} [TopologicalSpace U] [TopologicalSpace L]
    {k₁ k₂ : C(U, L)} (x₀ : U) (H : ContinuousMap.Homotopy k₁ k₂) :
    C(HomotopyFiber k₁ (k₁ x₀), HomotopyFiber k₂ (k₂ x₀)) where
  toFun p :=
    ⟨(p.1.1, ⟨fun t => seg3 (fun u => H (unitInterval.symm u, x₀)) (fun u => p.1.2 u) (fun u => H (u, p.1.1)) t,
      continuous_seg3_I
        (H.continuous.comp ((((continuous_const.sub continuous_subtype_val).subtype_mk _)).prod_mk continuous_const))
        p.1.2.continuous
        (H.continuous.comp (continuous_id.prod_mk continuous_const))
        (by rw [unitInterval.symm_one, H.apply_zero, p.2.1])
        (by rw [H.apply_zero, p.2.2])⟩),
     by simp only [ContinuousMap.coe_mk]; rw [seg3_zero, unitInterval.symm_zero, H.apply_one],
     by simp only [ContinuousMap.coe_mk]; rw [seg3_one, H.apply_one]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prod_mk ?_) _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine continuous_seg3
      (f₁ := fun q : HomotopyFiber k₁ (k₁ x₀) × unitInterval => H (unitInterval.symm q.2, x₀))
      (f₂ := fun q : HomotopyFiber k₁ (k₁ x₀) × unitInterval => q.1.1.2 q.2)
      (f₃ := fun q : HomotopyFiber k₁ (k₁ x₀) × unitInterval => H (q.2, q.1.1.1))
      (H.continuous.comp ((((continuous_const.sub continuous_subtype_val).subtype_mk _).comp continuous_snd).prod_mk continuous_const))
      (ContinuousEval.continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prod_mk continuous_snd))
      (H.continuous.comp (continuous_snd.prod_mk (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))))
      (fun p => by dsimp only; rw [unitInterval.symm_one, H.apply_zero, p.2.1])
      (fun p => by dsimp only; rw [H.apply_zero, p.2.2])

private def hofibSeg3ConstHtpy {U L : Type} [TopologicalSpace U] [TopologicalSpace L]
    (k : C(U, L)) (x₀ : U) :
    ContinuousMap.Homotopy
      (⟨fun p : HomotopyFiber k (k x₀) =>
        ⟨(p.1.1, ⟨fun t => seg3 (fun _ => k x₀) (fun u => p.1.2 u) (fun _ => k p.1.1) t,
          continuous_seg3_I continuous_const p.1.2.continuous continuous_const p.2.1.symm p.2.2⟩),
         by simp only [ContinuousMap.coe_mk]; exact seg3_zero _ _ _,
         by simp only [ContinuousMap.coe_mk]; exact seg3_one _ _ _⟩,
        by
          refine Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prod_mk ?_) _
          refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
          exact continuous_seg3 continuous_const
            (ContinuousEval.continuous_eval.comp
              ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prod_mk continuous_snd))
            (k.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))
            (fun p => p.2.1.symm) (fun p => p.2.2)⟩ :
        C(HomotopyFiber k (k x₀), HomotopyFiber k (k x₀)))
      (ContinuousMap.id _) where
  toFun q :=
    let s : ℝ := q.1
    let p := q.2
    ⟨(p.1.1, ⟨fun t => p.1.2 (clamp01 ((3 - 2 * s) * (t : ℝ) - (1 - s))),
      p.1.2.continuous.comp (continuous_clamp01.comp
        ((continuous_const.mul continuous_subtype_val).sub continuous_const))⟩),
     by
       simp only [ContinuousMap.coe_mk]
       rw [clamp01_eq_zero' (by simp; linarith [q.1.2.2]), p.2.1],
     by
       simp only [ContinuousMap.coe_mk]
       rw [clamp01_eq_one' (by simp; linarith [q.1.2.2]), p.2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prod_mk ?_) _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact ContinuousEval.continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prod_mk
        (continuous_clamp01.comp
          (((continuous_const.sub (continuous_const.mul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))).mul
            (continuous_subtype_val.comp continuous_snd)).sub
            (continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))))))
  map_zero_left p := by
    apply Subtype.ext; refine Prod.ext rfl ?_; apply ContinuousMap.ext; intro t
    change p.1.2 (clamp01 ((3 - 2 * (0 : ℝ)) * (t : ℝ) - (1 - (0 : ℝ)))) =
      seg3 (fun _ => k x₀) (fun u => p.1.2 u) (fun _ => k p.1.1) t
    unfold seg3
    split_ifs with h1 h2
    · rw [clamp01_eq_zero' (by linarith), p.2.1]
    · congr 1; apply Subtype.ext; simp [clamp01]
    · rw [clamp01_eq_one' (by linarith), p.2.2]
  map_one_left p := by
    apply Subtype.ext; refine Prod.ext rfl ?_; apply ContinuousMap.ext; intro t
    change p.1.2 (clamp01 ((3 - 2 * (1 : ℝ)) * (t : ℝ) - (1 - (1 : ℝ)))) = p.1.2 t
    congr 1; apply Subtype.ext
    change max 0 (min 1 ((3 - 2 * (1 : ℝ)) * (t : ℝ) - (1 - (1 : ℝ)))) = (t : ℝ)
    rw [show (3 - 2 * (1 : ℝ)) * (t : ℝ) - (1 - (1 : ℝ)) = (t : ℝ) by ring,
      min_eq_right t.2.2, max_eq_right t.2.1]

private lemma hofibMapHtpy_comp_symm {U L : Type} [TopologicalSpace U] [TopologicalSpace L]
    {k₁ k₂ : C(U, L)} (x₀ : U) (H : ContinuousMap.Homotopy k₁ k₂) :
    ContinuousMap.Homotopic ((hofibMapHtpyFun x₀ H).comp (hofibMapHtpyFun x₀ H.symm)) (ContinuousMap.id _) := by
  let scaleI : unitInterval → unitInterval → unitInterval := fun u r =>
    ⟨1 - (u : ℝ) * (r : ℝ), by nlinarith [u.2.1, u.2.2, r.2.1, r.2.2],
      by nlinarith [u.2.1, u.2.2, r.2.1, r.2.2]⟩
  have hscale_cont : Continuous (fun q : unitInterval × unitInterval => scaleI q.1 q.2) :=
    Continuous.subtype_mk
      (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd))) _
  let midFun : (unitInterval × HomotopyFiber k₂ (k₂ x₀)) × unitInterval → L := fun q =>
    seg3 (fun v => H (scaleI q.1.1 (unitInterval.symm v), x₀))
      (fun v => q.1.2.1.2 v)
      (fun v => H (scaleI q.1.1 v, q.1.2.1.1)) q.2
  have hmid_cont : Continuous midFun := by
    refine continuous_seg3
      (f₁ := fun q : (unitInterval × HomotopyFiber k₂ (k₂ x₀)) × unitInterval =>
        H (scaleI q.1.1 (unitInterval.symm q.2), x₀))
      (f₂ := fun q : (unitInterval × HomotopyFiber k₂ (k₂ x₀)) × unitInterval => q.1.2.1.2 q.2)
      (f₃ := fun q : (unitInterval × HomotopyFiber k₂ (k₂ x₀)) × unitInterval =>
        H (scaleI q.1.1 q.2, q.1.2.1.1))
      (H.continuous.comp ((hscale_cont.comp ((continuous_fst.comp continuous_fst).prod_mk
        (((continuous_const.sub continuous_subtype_val).subtype_mk _).comp continuous_snd))).prod_mk continuous_const))
      (ContinuousEval.continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prod_mk continuous_snd))
      (H.continuous.comp ((hscale_cont.comp ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)).prod_mk
        (continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))))
      (fun a => by
        dsimp only
        have h1 : scaleI a.1 (unitInterval.symm 1) = 1 := Subtype.ext (by simp [scaleI, unitInterval.symm])
        rw [h1, H.apply_one, a.2.2.1])
      (fun a => by
        dsimp only
        have h1 : scaleI a.1 0 = 1 := Subtype.ext (by simp [scaleI])
        rw [h1, H.apply_one, a.2.2.2])
  let bigFun : (unitInterval × HomotopyFiber k₂ (k₂ x₀)) × unitInterval → L := fun q =>
    seg3 (fun r => H (scaleI q.1.1 r, x₀))
      (fun r => midFun (q.1, r))
      (fun r => H (scaleI q.1.1 (unitInterval.symm r), q.1.2.1.1)) q.2
  have hbig_cont : Continuous bigFun := by
    refine continuous_seg3
      (f₁ := fun q : (unitInterval × HomotopyFiber k₂ (k₂ x₀)) × unitInterval => H (scaleI q.1.1 q.2, x₀))
      (f₂ := midFun)
      (f₃ := fun q : (unitInterval × HomotopyFiber k₂ (k₂ x₀)) × unitInterval =>
        H (scaleI q.1.1 (unitInterval.symm q.2), q.1.2.1.1))
      (H.continuous.comp ((hscale_cont.comp ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)).prod_mk continuous_const))
      hmid_cont
      (H.continuous.comp ((hscale_cont.comp ((continuous_fst.comp continuous_fst).prod_mk
        (((continuous_const.sub continuous_subtype_val).subtype_mk _).comp continuous_snd))).prod_mk
        (continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))))
      (fun a => by dsimp only [midFun]; rw [seg3_zero, unitInterval.symm_zero])
      (fun a => by dsimp only [midFun]; rw [seg3_one, unitInterval.symm_zero])
  let innerC : C(HomotopyFiber k₂ (k₂ x₀), HomotopyFiber k₂ (k₂ x₀)) :=
    ⟨fun p =>
      ⟨(p.1.1, ⟨fun t => seg3 (fun _ => k₂ x₀) (fun u => p.1.2 u) (fun _ => k₂ p.1.1) t,
        continuous_seg3_I continuous_const p.1.2.continuous continuous_const p.2.1.symm p.2.2⟩),
       by simp only [ContinuousMap.coe_mk]; exact seg3_zero _ _ _,
       by simp only [ContinuousMap.coe_mk]; exact seg3_one _ _ _⟩,
      by
        refine Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prod_mk ?_) _
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact continuous_seg3 continuous_const
          (ContinuousEval.continuous_eval.comp
            ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prod_mk continuous_snd))
          (k₂.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))
          (fun p => p.2.1.symm) (fun p => p.2.2)⟩
  have h1 : ContinuousMap.Homotopic (innerC.comp innerC) ((hofibMapHtpyFun x₀ H).comp (hofibMapHtpyFun x₀ H.symm)) :=
    ⟨{ toFun := fun a =>
        ⟨(a.2.1.1, ⟨fun t => bigFun (a, t), hbig_cont.comp (continuous_const.prod_mk continuous_id)⟩),
         by
           change bigFun (a, 0) = k₂ x₀
           dsimp only [bigFun]; rw [seg3_zero]
           have h1' : scaleI a.1 0 = 1 := Subtype.ext (by simp [scaleI])
           rw [h1', H.apply_one],
         by
           change bigFun (a, 1) = k₂ a.2.1.1
           dsimp only [bigFun]; rw [seg3_one]
           have h1' : scaleI a.1 (unitInterval.symm 1) = 1 := Subtype.ext (by simp [scaleI, unitInterval.symm])
           rw [h1', H.apply_one]⟩
       continuous_toFun :=
         Continuous.subtype_mk
           ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prod_mk
             (ContinuousMap.continuous_of_continuous_uncurry _ hbig_cont)) _
       map_zero_left := fun p => by
         apply Subtype.ext; refine Prod.ext rfl ?_; apply ContinuousMap.ext; intro t
         change bigFun ((0, p), t) = _
         have h0 : ∀ r, scaleI 0 r = 1 := fun _ => Subtype.ext (by simp [scaleI])
         dsimp only [bigFun, midFun, innerC, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
         unfold seg3; split_ifs
         · dsimp only; rw [h0, H.apply_one]
         · dsimp only; split_ifs
           · rw [h0, H.apply_one]
           · rfl
           · rw [h0, H.apply_one]
         · dsimp only; rw [h0, H.apply_one]
       map_one_left := fun p => by
         apply Subtype.ext; refine Prod.ext rfl ?_; apply ContinuousMap.ext; intro t
         change bigFun ((1, p), t) = _
         have h1' : ∀ r, scaleI 1 r = unitInterval.symm r := fun _ => Subtype.ext (by simp [scaleI, unitInterval.symm])
         dsimp only [bigFun, midFun, hofibMapHtpyFun, ContinuousMap.Homotopy.symm,
           ContinuousMap.comp_apply, ContinuousMap.coe_mk]
         unfold seg3; split_ifs
         · dsimp only; rw [h1']
         · dsimp only; split_ifs
           · rw [h1', unitInterval.symm_symm]
             change H (_, x₀) = H (unitInterval.symm (unitInterval.symm _), x₀)
             rw [unitInterval.symm_symm]
           · rfl
           · rw [h1']; rfl
         · dsimp only; rw [h1', unitInterval.symm_symm] }⟩
  have h2 : ContinuousMap.Homotopic innerC (ContinuousMap.id _) := ⟨hofibSeg3ConstHtpy k₂ x₀⟩
  have h3 : ContinuousMap.Homotopic (innerC.comp innerC) (ContinuousMap.id _) :=
    (h2.hcomp h2).trans (by simpa using ContinuousMap.Homotopic.refl (ContinuousMap.id _))
  exact h1.symm.trans h3

def hofibMapHtpy {U L : Type} [TopologicalSpace U] [TopologicalSpace L]
    {k₁ k₂ : C(U, L)} (x₀ : U) (H : ContinuousMap.Homotopy k₁ k₂) :
    ContinuousMap.HomotopyEquiv (HomotopyFiber k₁ (k₁ x₀)) (HomotopyFiber k₂ (k₂ x₀)) where
  toFun := hofibMapHtpyFun x₀ H
  invFun := hofibMapHtpyFun x₀ H.symm
  left_inv := by
    have h := hofibMapHtpy_comp_symm x₀ H.symm
    have hsym : H.symm.symm = H := by
      ext p; change H (unitInterval.symm (unitInterval.symm p.1), p.2) = H p
      rw [unitInterval.symm_symm]
    rw [hsym] at h
    exact h
  right_inv := hofibMapHtpy_comp_symm x₀ H

/-- Factor 3: apply `gBase` to the base coordinate. -/
def hofibMapBase {U V L : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace L]
    (kV : C(V, L)) (gBase : C(U, V)) (y₀ : V) :
    C(HomotopyFiber (kV.comp gBase) (kV y₀), HomotopyFiber kV (kV y₀)) where
  toFun p := ⟨(gBase p.1.1, p.1.2), p.2.1, p.2.2⟩
  continuous_toFun :=
    Continuous.subtype_mk
      ((gBase.continuous.comp (continuous_fst.comp continuous_subtype_val)).prod_mk
        (continuous_snd.comp continuous_subtype_val)) _

/-- Factor 3 preserves `HasBallLift` in the same dimension `m` (via radial collar + tube lemma). -/
theorem hofibMapBase_hasBallLift {U V L : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace L] (kV : C(V, L)) (gBase : C(U, V)) (y₀ : V) (m : ℕ)
    (hg : HasBallLift gBase m) :
    HasBallLift (hofibMapBase kV gBase y₀) m := by
  intro D₁ g hbd
  obtain ⟨βB, KB, hβB, hKB0, hKB1, hKBbd⟩ :=
    hg ((homotopyFiberProj kV (kV y₀)).comp D₁)
      ((homotopyFiberProj (kV.comp gBase) (kV y₀)).comp g)
      (fun w hw => congrArg (fun q => q.1.1) (hbd w hw))
  let c : ClosedBall (m + 1) → ℝ := fun w => (1 + ‖w.1‖) / 2
  have hc_pos : ∀ w, (1 : ℝ) / 2 ≤ c w := fun w => by dsimp only [c]; linarith [norm_nonneg w.1]
  have hc_le : ∀ w, c w ≤ 1 := fun w => by
    have hw : ‖w.1‖ ≤ 1 := by have h := Metric.mem_closedBall.mp w.2; rwa [dist_zero_right] at h
    dsimp only [c]; linarith
  have hc_cont : Continuous c :=
    ((continuous_const.add (continuous_norm.comp continuous_subtype_val)).div_const 2)
  let Pfun : (unitInterval × ClosedBall (m + 1)) × unitInterval → L := fun q =>
    let s := q.1.1
    let w := q.1.2
    let t := q.2
    if (t : ℝ) ≤ c w then (D₁ w).1.2 (clamp01 ((t : ℝ) / c w))
    else kV (KB (clamp01 ((s : ℝ) * (((t : ℝ) - c w) / (1 - c w))), w))
  have hP_cont : Continuous Pfun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨⟨s₀, w₀⟩, t₀⟩
    have hw₀_le : ‖w₀.1‖ ≤ 1 := by have h := Metric.mem_closedBall.mp w₀.2; rwa [dist_zero_right] at h
    by_cases hw1 : ‖w₀.1‖ < 1
    · have h1mc : 0 < 1 - c w₀ := by dsimp only [c]; linarith
      let Uopen : Set ((unitInterval × ClosedBall (m + 1)) × unitInterval) :=
        {q | ‖q.1.2.1‖ < 1}
      have hU_open : IsOpen Uopen :=
        isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
          continuous_const
      have hmem : ((s₀, w₀), t₀) ∈ Uopen := hw1
      have hcontOn : ContinuousOn Pfun Uopen := by
        rw [continuousOn_iff_continuous_restrict]
        have hf1 : Continuous (fun q : Uopen => (D₁ q.1.1.2).1.2 (clamp01 ((q.1.2 : ℝ) / c q.1.1.2))) :=
          ContinuousEval.continuous_eval.comp
            ((continuous_snd.comp (continuous_subtype_val.comp (D₁.continuous.comp
              (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))))).prod_mk
              (continuous_clamp01.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).div
                (hc_cont.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))
                (fun q => by dsimp only [Function.comp_apply]; linarith [hc_pos q.1.1.2]))))
        have hf2 : Continuous (fun q : Uopen =>
            kV (KB (clamp01 ((q.1.1.1 : ℝ) * (((q.1.2 : ℝ) - c q.1.1.2) / (1 - c q.1.1.2))), q.1.1.2))) :=
          kV.continuous.comp (KB.continuous.comp
            ((continuous_clamp01.comp
              ((continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).mul
                (((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).sub
                  (hc_cont.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))).div
                  (continuous_const.sub (hc_cont.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))))
                  (fun q => by
                    have hlt : ‖q.1.1.2.1‖ < 1 := q.2
                    dsimp only [Function.comp_apply, c]; linarith)))).prod_mk
              (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))))
        refine Continuous.if_le hf1 hf2
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
          (hc_cont.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))) ?_
        intro q hq
        have h1' : clamp01 ((q.1.2 : ℝ) / c q.1.1.2) = 1 := by
          rw [hq, div_self (by linarith [hc_pos q.1.1.2])]; exact clamp01_eq_one' le_rfl
        have h0' : clamp01 ((q.1.1.1 : ℝ) * (((q.1.2 : ℝ) - c q.1.1.2) / (1 - c q.1.1.2))) = 0 := by
          rw [hq, sub_self, zero_div, mul_zero]; exact clamp01_eq_zero' le_rfl
        rw [h1', h0', (D₁ q.1.1.2).2.2, hKB0 q.1.1.2]; rfl
      exact hcontOn.continuousAt (hU_open.mem_nhds hmem)
    · have hw_eq : ‖w₀.1‖ = 1 := le_antisymm hw₀_le (not_lt.mp hw1)
      have hc0 : c w₀ = 1 := by dsimp only [c]; rw [hw_eq]; norm_num
      by_cases ht1 : (t₀ : ℝ) < 1
      · let Uopen : Set ((unitInterval × ClosedBall (m + 1)) × unitInterval) :=
          {q | (q.2 : ℝ) < c q.1.2}
        have hU_open : IsOpen Uopen :=
          isOpen_lt (continuous_subtype_val.comp continuous_snd)
            (hc_cont.comp (continuous_snd.comp continuous_fst))
        have hmem : ((s₀, w₀), t₀) ∈ Uopen := by change (t₀ : ℝ) < c w₀; rw [hc0]; exact ht1
        have heq : ∀ᶠ q in 𝓝 ((s₀, w₀), t₀), Pfun q = (D₁ q.1.2).1.2 (clamp01 ((q.2 : ℝ) / c q.1.2)) := by
          filter_upwards [hU_open.mem_nhds hmem] with q hq
          exact if_pos (le_of_lt hq)
        have hf1 : Continuous (fun q : (unitInterval × ClosedBall (m + 1)) × unitInterval =>
            (D₁ q.1.2).1.2 (clamp01 ((q.2 : ℝ) / c q.1.2))) :=
          ContinuousEval.continuous_eval.comp
            ((continuous_snd.comp (continuous_subtype_val.comp (D₁.continuous.comp
              (continuous_snd.comp continuous_fst)))).prod_mk
              (continuous_clamp01.comp ((continuous_subtype_val.comp continuous_snd).div
                (hc_cont.comp (continuous_snd.comp continuous_fst))
                (fun q => by dsimp only [Function.comp_apply]; linarith [hc_pos q.1.2]))))
        exact hf1.continuousAt.congr (heq.mono fun _ h => h.symm)
      · have ht_eq : t₀ = 1 := Subtype.ext (le_antisymm t₀.2.2 (not_lt.mp ht1))
        have hval : Pfun ((s₀, w₀), t₀) = kV (gBase (βB w₀)) := by
          dsimp only [Pfun]; rw [hc0, ht_eq]
          rw [if_pos (by norm_num : ((1 : unitInterval) : ℝ) ≤ 1)]
          rw [show ((1 : unitInterval) : ℝ) / 1 = 1 by norm_num, clamp01_eq_one' le_rfl,
            (D₁ w₀).2.2]
          have h0 : (D₁ w₀).1.1 = KB (0, w₀) := (hKB0 w₀).symm
          rw [h0, hKBbd 0 w₀ hw_eq]
        rw [ContinuousAt, hval]
        intro W hW
        rw [Filter.mem_map]
        obtain ⟨U_open, hU_sub, hU_open, hU_mem⟩ := mem_nhds_iff.mp hW
        have hKB_open : IsOpen ((fun p : unitInterval × ClosedBall (m + 1) => kV (KB p)) ⁻¹' U_open) :=
          hU_open.preimage (kV.continuous.comp KB.continuous)
        have htube : ∃ B_w : Set (ClosedBall (m + 1)), IsOpen B_w ∧ w₀ ∈ B_w ∧
            ∀ (u : unitInterval) (w : ClosedBall (m + 1)), w ∈ B_w → kV (KB (u, w)) ∈ U_open := by
          have hex : ∀ u : unitInterval, ∃ A_u : Set unitInterval, ∃ B_u : Set (ClosedBall (m + 1)),
              IsOpen A_u ∧ IsOpen B_u ∧ u ∈ A_u ∧ w₀ ∈ B_u ∧
              A_u ×ˢ B_u ⊆ (fun p : unitInterval × ClosedBall (m + 1) => kV (KB p)) ⁻¹' U_open := fun u => by
            have hmemu : (u, w₀) ∈ (fun p : unitInterval × ClosedBall (m + 1) => kV (KB p)) ⁻¹' U_open := by
              change kV (KB (u, w₀)) ∈ U_open; rw [hKBbd u w₀ hw_eq]; exact hU_mem
            exact isOpen_prod_iff.mp hKB_open u w₀ hmemu
          choose A_u B_u hAo hBo huA hwB hsub using hex
          obtain ⟨sfin, hsfin⟩ := isCompact_univ.elim_finite_subcover A_u hAo (fun u _ => Set.mem_iUnion.mpr ⟨u, huA u⟩)
          refine ⟨⋂ u ∈ sfin, B_u u, isOpen_biInter_finset fun u _ => hBo u,
            Set.mem_iInter₂.mpr fun u _ => hwB u, fun u w hw => ?_⟩
          have hu_mem : u ∈ ⋃ v ∈ sfin, A_u v := hsfin (Set.mem_univ u)
          obtain ⟨v, hv, huv⟩ := Set.mem_iUnion₂.mp hu_mem
          exact hsub v ⟨huv, Set.mem_iInter₂.mp hw v hv⟩
        obtain ⟨B_w, hBw_open, hBw_mem, hBw_sub⟩ := htube
        have hD_open : IsOpen ((fun p : ClosedBall (m + 1) × unitInterval => (D₁ p.1).1.2 p.2) ⁻¹' U_open) :=
          hU_open.preimage (ContinuousEval.continuous_eval.comp
            ((continuous_snd.comp (continuous_subtype_val.comp (D₁.continuous.comp continuous_fst))).prod_mk continuous_snd))
        have hD_mem : (w₀, (1 : unitInterval)) ∈
            (fun p : ClosedBall (m + 1) × unitInterval => (D₁ p.1).1.2 p.2) ⁻¹' U_open := by
          change (D₁ w₀).1.2 1 ∈ U_open
          rw [(D₁ w₀).2.2]
          have h0 : (D₁ w₀).1.1 = KB (0, w₀) := (hKB0 w₀).symm
          rw [h0, hKBbd 0 w₀ hw_eq]; exact hU_mem
        obtain ⟨B_w2, B_t, hBw2_open, hBt_open, hBw2_mem, hBt_mem, hD_sub⟩ :=
          isOpen_prod_iff.mp hD_open w₀ 1 hD_mem
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hBt_open 1 hBt_mem
        let T_open : Set unitInterval := {t | 1 - δ < (t : ℝ)}
        have hT_open : IsOpen T_open := isOpen_lt continuous_const continuous_subtype_val
        have hT_mem : t₀ ∈ T_open := by change 1 - δ < (t₀ : ℝ); rw [ht_eq]; simp; linarith
        let N : Set ((unitInterval × ClosedBall (m + 1)) × unitInterval) :=
          (Set.univ ×ˢ (B_w ∩ B_w2)) ×ˢ T_open
        have hN_open : IsOpen N :=
          (isOpen_univ.prod (hBw_open.inter hBw2_open)).prod hT_open
        have hN_mem : ((s₀, w₀), t₀) ∈ N := ⟨⟨Set.mem_univ _, hBw_mem, hBw2_mem⟩, hT_mem⟩
        refine Filter.mem_of_superset (hN_open.mem_nhds hN_mem) ?_
        rintro ⟨⟨s, w⟩, t⟩ ⟨⟨_, hwB, hwB2⟩, htT⟩
        change Pfun ((s, w), t) ∈ W
        dsimp only [Pfun]
        split_ifs with htc
        · apply hU_sub
          have hmem_D : (w, clamp01 ((t : ℝ) / c w)) ∈ B_w2 ×ˢ B_t := by
            refine ⟨hwB2, hδ_sub ?_⟩
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
            have hge : (t : ℝ) ≤ (clamp01 ((t : ℝ) / c w) : ℝ) := by
              have hle1 : (t : ℝ) / c w ≤ 1 := (div_le_one (by linarith [hc_pos w])).mpr htc
              have hnn : 0 ≤ (t : ℝ) / c w := div_nonneg t.2.1 (by linarith [hc_pos w])
              have hclamp : (clamp01 ((t : ℝ) / c w) : ℝ) = (t : ℝ) / c w := by
                change max 0 (min 1 ((t : ℝ) / c w)) = (t : ℝ) / c w
                rw [min_eq_right hle1, max_eq_right hnn]
              rw [hclamp]
              exact le_div_iff₀ (by linarith [hc_pos w]) |>.mpr (by nlinarith [hc_le w, t.2.1])
            have hle : (clamp01 ((t : ℝ) / c w) : ℝ) ≤ 1 := (clamp01 _).2.2
            dsimp only
            rw [abs_of_nonpos (by simp only [Set.Icc.coe_one]; linarith)]
            simp only [Set.Icc.coe_one]
            have htT' : 1 - δ < (t : ℝ) := htT
            linarith
          exact hD_sub hmem_D
        · exact hU_sub (hBw_sub _ w hwB)
  let β : C(ClosedBall (m + 1), HomotopyFiber (kV.comp gBase) (kV y₀)) :=
    ⟨fun w =>
      ⟨(βB w, ⟨fun t => Pfun ((1, w), t), hP_cont.comp (continuous_const.prod_mk continuous_id)⟩),
       by
         change Pfun ((1, w), 0) = kV y₀
         dsimp only [Pfun]
         rw [if_pos (by simp; linarith [hc_pos w])]
         have h0 : clamp01 (((0 : unitInterval) : ℝ) / c w) = 0 := by
           rw [Set.Icc.coe_zero, zero_div]; exact clamp01_eq_zero' le_rfl
         rw [h0, (D₁ w).2.1],
       by
         change Pfun ((1, w), 1) = kV (gBase (βB w))
         dsimp only [Pfun]
         by_cases h1 : ((1 : unitInterval) : ℝ) ≤ c w
         · rw [if_pos h1]
           have hc1 : c w = 1 := le_antisymm (hc_le w) (by simpa using h1)
           have hw1 : ‖w.1‖ = 1 := by dsimp only [c] at hc1; linarith
           rw [hc1, show ((1 : unitInterval) : ℝ) / 1 = 1 by norm_num, clamp01_eq_one' le_rfl, (D₁ w).2.2]
           have h0 : (D₁ w).1.1 = KB (0, w) := (hKB0 w).symm
           rw [h0, hKBbd 0 w hw1]
         · rw [if_neg h1]
           have hne : 1 - c w ≠ 0 := by simp at h1; linarith
           have h1' : clamp01 (((1 : unitInterval) : ℝ) * ((((1 : unitInterval) : ℝ) - c w) / (1 - c w))) = 1 := by
             simp only [Set.Icc.coe_one, one_mul, div_self hne]
             exact clamp01_eq_one' le_rfl
           rw [h1', hKB1 w]⟩,
     by
       refine Continuous.subtype_mk (βB.continuous.prod_mk ?_) _
       refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
       exact hP_cont.comp ((continuous_const.prod_mk continuous_fst).prod_mk continuous_snd)⟩
  let Qfun : (unitInterval × ClosedBall (m + 1)) × unitInterval → L := fun q =>
    (D₁ q.1.2).1.2 (clamp01 ((q.2 : ℝ) / ((1 - (q.1.1 : ℝ)) + (q.1.1 : ℝ) * c q.1.2)))
  have hQ_denom : ∀ (s : unitInterval) (w : ClosedBall (m + 1)),
      0 < (1 - (s : ℝ)) + (s : ℝ) * c w := fun s w => by
    have := hc_pos w; nlinarith [s.2.1, s.2.2]
  have hQ_cont : Continuous Qfun :=
    ContinuousEval.continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp (D₁.continuous.comp
        (continuous_snd.comp continuous_fst)))).prod_mk
        (continuous_clamp01.comp ((continuous_subtype_val.comp continuous_snd).div
          ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).add
            ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
              (hc_cont.comp (continuous_snd.comp continuous_fst))))
          (fun q => ne_of_gt (hQ_denom q.1.1 q.1.2)))))
  let f1 : unitInterval × ClosedBall (m + 1) → HomotopyFiber kV (kV y₀) := fun sw =>
    let s' := clamp01 (2 * (sw.1 : ℝ))
    ⟨((D₁ sw.2).1.1, ⟨fun t => Qfun ((s', sw.2), t), hQ_cont.comp (continuous_const.prod_mk continuous_id)⟩),
     by
       change Qfun ((s', sw.2), 0) = kV y₀
       dsimp only [Qfun]; rw [Set.Icc.coe_zero, zero_div, clamp01_eq_zero' le_rfl, (D₁ sw.2).2.1],
     by
       change Qfun ((s', sw.2), 1) = kV (D₁ sw.2).1.1
       dsimp only [Qfun]
       have hle : (1 - (s' : ℝ)) + (s' : ℝ) * c sw.2 ≤ 1 := by nlinarith [hc_le sw.2, s'.2.1]
       have hge : 1 ≤ ((1 : unitInterval) : ℝ) / ((1 - (s' : ℝ)) + (s' : ℝ) * c sw.2) := by
         rw [Set.Icc.coe_one, one_le_div (hQ_denom s' sw.2)]; exact hle
       rw [clamp01_eq_one' hge, (D₁ sw.2).2.2]⟩
  let f2 : unitInterval × ClosedBall (m + 1) → HomotopyFiber kV (kV y₀) := fun sw =>
    let s' := clamp01 (2 * (sw.1 : ℝ) - 1)
    ⟨(KB (s', sw.2), ⟨fun t => Pfun ((s', sw.2), t), hP_cont.comp (continuous_const.prod_mk continuous_id)⟩),
     by
       change Pfun ((s', sw.2), 0) = kV y₀
       dsimp only [Pfun]
       rw [if_pos (by simp; linarith [hc_pos sw.2]), Set.Icc.coe_zero, zero_div,
         clamp01_eq_zero' le_rfl, (D₁ sw.2).2.1],
     by
       change Pfun ((s', sw.2), 1) = kV (KB (s', sw.2))
       dsimp only [Pfun]
       by_cases h1 : ((1 : unitInterval) : ℝ) ≤ c sw.2
       · rw [if_pos h1]
         have hc1 : c sw.2 = 1 := le_antisymm (hc_le sw.2) (by simpa using h1)
         have hw1 : ‖sw.2.1‖ = 1 := by dsimp only [c] at hc1; linarith
         rw [hc1, show ((1 : unitInterval) : ℝ) / 1 = 1 by norm_num, clamp01_eq_one' le_rfl, (D₁ sw.2).2.2]
         have h0 : (D₁ sw.2).1.1 = KB (0, sw.2) := (hKB0 sw.2).symm
         rw [h0, hKBbd 0 sw.2 hw1, hKBbd s' sw.2 hw1]
       · rw [if_neg h1]
         have hne : 1 - c sw.2 ≠ 0 := by simp at h1; linarith
         have h1' : clamp01 ((s' : ℝ) * ((((1 : unitInterval) : ℝ) - c sw.2) / (1 - c sw.2))) = s' := by
           simp only [Set.Icc.coe_one, div_self hne, mul_one]
           apply Subtype.ext; change max 0 (min 1 (s' : ℝ)) = (s' : ℝ)
           rw [min_eq_right s'.2.2, max_eq_right s'.2.1]
         rw [h1']⟩
  have hf1 : Continuous f1 := by
    refine Continuous.subtype_mk
      ((continuous_fst.comp (continuous_subtype_val.comp (D₁.continuous.comp continuous_snd))).prod_mk ?_) _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact hQ_cont.comp (((continuous_clamp01.comp (continuous_const.mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))).prod_mk
      (continuous_snd.comp continuous_fst)).prod_mk continuous_snd)
  have hf2 : Continuous f2 := by
    refine Continuous.subtype_mk
      ((KB.continuous.comp ((continuous_clamp01.comp ((continuous_const.mul
        (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prod_mk continuous_snd)).prod_mk ?_) _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact hP_cont.comp (((continuous_clamp01.comp ((continuous_const.mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).sub continuous_const)).prod_mk
      (continuous_snd.comp continuous_fst)).prod_mk continuous_snd)
  let K : C(unitInterval × ClosedBall (m + 1), HomotopyFiber kV (kV y₀)) :=
    ⟨fun sw => if (sw.1 : ℝ) ≤ 1 / 2 then f1 sw else f2 sw,
     by
       refine Continuous.if_le hf1 hf2 (continuous_subtype_val.comp continuous_fst) continuous_const ?_
       intro sw hsw
       have h1 : clamp01 (2 * (sw.1 : ℝ)) = 1 := by rw [hsw]; norm_num; exact clamp01_eq_one' le_rfl
       have h0 : clamp01 (2 * (sw.1 : ℝ) - 1) = 0 := by rw [hsw]; norm_num; exact clamp01_eq_zero' le_rfl
       apply Subtype.ext; apply Prod.ext
       · dsimp only [f1, f2]; rw [h0, hKB0 sw.2]; rfl
       · apply ContinuousMap.ext; intro t
         dsimp only [f1, f2, Qfun, Pfun, ContinuousMap.coe_mk]; rw [h1, h0]
         simp only [Set.Icc.coe_one, sub_self, zero_add, one_mul, Set.Icc.coe_zero, zero_mul]
         split_ifs with htc
         · rfl
         · rw [clamp01_eq_zero' le_rfl, hKB0 sw.2]
           have hge : 1 ≤ (t : ℝ) / c sw.2 := (one_le_div (by linarith [hc_pos sw.2])).mpr (le_of_not_ge htc)
           rw [clamp01_eq_one' hge, (D₁ sw.2).2.2]; rfl⟩
  refine ⟨β, K, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hc1 : c w = 1 := by dsimp only [c]; rw [hw]; norm_num
    apply Subtype.ext; apply Prod.ext
    · exact hβB w hw
    · apply ContinuousMap.ext; intro t
      change Pfun ((1, w), t) = _
      dsimp only [Pfun]; rw [hc1, if_pos t.2.2, div_one]
      have hct : clamp01 (t : ℝ) = t := Subtype.ext (by
        change max 0 (min 1 (t : ℝ)) = (t : ℝ); rw [min_eq_right t.2.2, max_eq_right t.2.1])
      rw [hct]; exact congrArg (fun q => q.1.2 t) (hbd w hw)
  · intro w
    apply Subtype.ext; apply Prod.ext
    · dsimp only [K, ContinuousMap.coe_mk]; rw [if_pos (by norm_num : ((0 : unitInterval) : ℝ) ≤ 1 / 2)]
    · apply ContinuousMap.ext; intro t
      dsimp only [K, ContinuousMap.coe_mk]; rw [if_pos (by norm_num : ((0 : unitInterval) : ℝ) ≤ 1 / 2)]
      change Qfun ((clamp01 (2 * ((0 : unitInterval) : ℝ)), w), t) = (D₁ w).1.2 t
      dsimp only [Qfun]
      have h0 : clamp01 (2 * ((0 : unitInterval) : ℝ)) = 0 := by simp; exact clamp01_eq_zero' le_rfl
      rw [h0]; simp only [Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, div_one]
      have hct : clamp01 (t : ℝ) = t := Subtype.ext (by
        change max 0 (min 1 (t : ℝ)) = (t : ℝ); rw [min_eq_right t.2.2, max_eq_right t.2.1])
      rw [hct]
  · intro w
    have h1 : clamp01 (2 * ((1 : unitInterval) : ℝ) - 1) = 1 := by norm_num; exact clamp01_eq_one' le_rfl
    apply Subtype.ext; apply Prod.ext
    · dsimp only [K, ContinuousMap.coe_mk, hofibMapBase, β]
      rw [if_neg (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2)]
      change KB (clamp01 (2 * ((1 : unitInterval) : ℝ) - 1), w) = gBase (βB w)
      rw [h1, hKB1 w]
    · apply ContinuousMap.ext; intro t
      dsimp only [K, ContinuousMap.coe_mk, hofibMapBase, β]
      rw [if_neg (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2)]
      change Pfun ((clamp01 (2 * ((1 : unitInterval) : ℝ) - 1), w), t) = Pfun ((1, w), t)
      rw [h1]
  · intro s w hw
    have hc1 : c w = 1 := by dsimp only [c]; rw [hw]; norm_num
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · apply Subtype.ext; apply Prod.ext
      · dsimp only [K, ContinuousMap.coe_mk, hofibMapBase, β]
        rw [if_pos hs]
        change (D₁ w).1.1 = gBase (βB w)
        have h0 : (D₁ w).1.1 = KB (0, w) := (hKB0 w).symm
        rw [h0, hKBbd 0 w hw]
      · apply ContinuousMap.ext; intro t
        dsimp only [K, ContinuousMap.coe_mk, hofibMapBase, β]
        rw [if_pos hs]
        change Qfun ((clamp01 (2 * (s : ℝ)), w), t) = Pfun ((1, w), t)
        dsimp only [Qfun, Pfun]; rw [hc1, if_pos t.2.2, div_one]
        simp only [mul_one, sub_add_cancel, div_one]
    · apply Subtype.ext; apply Prod.ext
      · dsimp only [K, ContinuousMap.coe_mk, hofibMapBase, β]
        rw [if_neg hs]
        change KB (clamp01 (2 * (s : ℝ) - 1), w) = gBase (βB w)
        exact hKBbd _ w hw
      · apply ContinuousMap.ext; intro t
        dsimp only [K, ContinuousMap.coe_mk, hofibMapBase, β]
        rw [if_neg hs]
        change Pfun ((clamp01 (2 * (s : ℝ) - 1), w), t) = Pfun ((1, w), t)
        dsimp only [Pfun]; rw [hc1, if_pos t.2.2, if_pos t.2.2]

/-! ## Section 4: Assembled Square-Induced Maps and Cohomology Bijections -/

/-- Basepoint-change homeomorphism `HomotopyFiber k b₁ ≃ₜ HomotopyFiber k b₂` for `b₁ = b₂`. -/
def hofibEqHomeo {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) {b₁ b₂ : K} (hb : b₁ = b₂) :
    HomotopyFiber k b₁ ≃ₜ HomotopyFiber k b₂ where
  toFun p := ⟨p.1, p.2.1.trans hb, p.2.2⟩
  invFun p := ⟨p.1, p.2.1.trans hb.symm, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
  continuous_invFun := Continuous.subtype_mk continuous_subtype_val _

/-- Path `α : Path (kV y₀) (hFiber (kU x₀))` from `H` and `gBase x₀ = y₀`. -/
def squarePath {U V K L : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace K] [TopologicalSpace L]
    (kU : C(U, K)) (kV : C(V, L)) (gBase : C(U, V)) (hFiber : C(K, L))
    (x₀ : U) (y₀ : V) (hg0 : gBase x₀ = y₀)
    (H : ContinuousMap.Homotopy (hFiber.comp kU) (kV.comp gBase)) :
    Path (kV y₀) (hFiber (kU x₀)) where
  toFun u := H (unitInterval.symm u, x₀)
  continuous_toFun :=
    H.continuous.comp (((continuous_const.sub continuous_subtype_val).subtype_mk _).prod_mk continuous_const)
  source' := by change H (unitInterval.symm 0, x₀) = kV y₀; rw [unitInterval.symm_zero, H.apply_one]; exact congrArg kV hg0
  target' := by change H (unitInterval.symm 1, x₀) = hFiber (kU x₀); rw [unitInterval.symm_one, H.apply_zero]; rfl

/-- Induced map on homotopy fibers for a homotopy-commutative square. -/
def fiberInducedMap {U V K L : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace K] [TopologicalSpace L]
    (kU : C(U, K)) (kV : C(V, L)) (gBase : C(U, V)) (hFiber : C(K, L))
    (x₀ : U) (y₀ : V) (hg0 : gBase x₀ = y₀)
    (H : ContinuousMap.Homotopy (hFiber.comp kU) (kV.comp gBase)) :
    C(HomotopyFiber kU (kU x₀), HomotopyFiber kV (kV y₀)) :=
  (hofibMapBase kV gBase y₀).comp
    ((⟨hofibEqHomeo (kV.comp gBase) (congrArg kV hg0),
       (hofibEqHomeo (kV.comp gBase) (congrArg kV hg0)).continuous⟩ : C(_, _)).comp
      ((hofibMapHtpy x₀ H).toFun.comp (hofibMapFiber kU hFiber x₀)))

/-- Induced map on loop fibers for a homotopy-commutative square. -/
def fiberLoopInducedMap {U V K L : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace K] [TopologicalSpace L]
    (kU : C(U, K)) (kV : C(V, L)) (gBase : C(U, V)) (hFiber : C(K, L))
    (x₀ : U) (y₀ : V) (hg0 : gBase x₀ = y₀)
    (H : ContinuousMap.Homotopy (hFiber.comp kU) (kV.comp gBase)) :
    C(Specs.SecOpsCosetModelSplit.LoopSpace K (kU x₀),
      Specs.SecOpsCosetModelSplit.LoopSpace L (kV y₀)) :=
  (loopConj (squarePath kU kV gBase hFiber x₀ y₀ hg0 H)).comp (loopMap hFiber (kU x₀))

lemma homotopyFiberProj_comp_fiberInducedMap {U V K L : Type}
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace K] [TopologicalSpace L]
    (kU : C(U, K)) (kV : C(V, L)) (gBase : C(U, V)) (hFiber : C(K, L))
    (x₀ : U) (y₀ : V) (hg0 : gBase x₀ = y₀)
    (H : ContinuousMap.Homotopy (hFiber.comp kU) (kV.comp gBase)) :
    (homotopyFiberProj kV (kV y₀)).comp (fiberInducedMap kU kV gBase hFiber x₀ y₀ hg0 H) =
      gBase.comp (homotopyFiberProj kU (kU x₀)) := rfl

lemma fiberInducedMap_comp_homotopyFiberIncl {U V K L : Type}
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace K] [TopologicalSpace L]
    (kU : C(U, K)) (kV : C(V, L)) (gBase : C(U, V)) (hFiber : C(K, L))
    (x₀ : U) (y₀ : V) (hg0 : gBase x₀ = y₀)
    (H : ContinuousMap.Homotopy (hFiber.comp kU) (kV.comp gBase)) :
    (fiberInducedMap kU kV gBase hFiber x₀ y₀ hg0 H).comp (homotopyFiberIncl kU x₀) =
      (homotopyFiberIncl kV y₀).comp (fiberLoopInducedMap kU kV gBase hFiber x₀ y₀ hg0 H) := by
  ext γ
  apply Subtype.ext; apply Prod.ext hg0; apply ContinuousMap.ext; intro t
  change seg3 (fun u => H (unitInterval.symm u, x₀)) (fun u => hFiber (γ.1 u)) (fun u => H (u, x₀)) t =
    seg3 (fun u => H (unitInterval.symm u, x₀)) (fun u => hFiber (γ.1 u))
      (fun u => H (unitInterval.symm (unitInterval.symm u), x₀)) t
  simp only [unitInterval.symm_symm]

theorem fiberLoopInducedMap_cohomology_bijective {U V K L : Type}
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace K] [TopologicalSpace L]
    (kU : C(U, K)) (kV : C(V, L)) (gBase : C(U, V)) (hFiber : C(K, L))
    (x₀ : U) (y₀ : V) (hg0 : gBase x₀ = y₀)
    (H : ContinuousMap.Homotopy (hFiber.comp kU) (kV.comp gBase))
    [PathConnectedSpace (Specs.SecOpsCosetModelSplit.LoopSpace K (kU x₀))]
    [PathConnectedSpace (Specs.SecOpsCosetModelSplit.LoopSpace L (hFiber (kU x₀)))]
    (hh : ∀ m, HasBallLift hFiber m) (q : ℕ) :
    Function.Bijective (cohomologyMap (fiberLoopInducedMap kU kV gBase hFiber x₀ y₀ hg0 H) q) := by
  unfold fiberLoopInducedMap
  rw [cohomologyMap_comp]
  have h1 : Function.Bijective (cohomologyMap (loopConj (squarePath kU kV gBase hFiber x₀ y₀ hg0 H)) q) :=
    bijective_cohomologyMap_of_homotopyEquiv
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
      (loopConjHomotopyEquiv (squarePath kU kV gBase hFiber x₀ y₀ hg0 H)) q
  have h2 : Function.Bijective (cohomologyMap (loopMap hFiber (kU x₀)) q) := by
    cases q with
    | zero => exact cohomologyMap_bijective_zero_of_pathConnected _
    | succ q' =>
      exact cohomologyMap_bijective_of_mappingCyl_pairCompress (loopMap hFiber (kU x₀))
        (pairCompress_of_hasBallLift ⟨ContinuousMap.const unitInterval (kU x₀), rfl, rfl⟩
          (loopMap hFiber (kU x₀))
          (fun m => loopMap_hasBallLift hFiber (kU x₀) m (hh (m + 1))) (q' + 2))
        (q' + 1) (Nat.succ_pos q') le_rfl
  exact h2.comp h1

theorem fiberInducedMap_cohomology_bijective {U V K L : Type}
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace K] [TopologicalSpace L]
    (kU : C(U, K)) (kV : C(V, L)) (gBase : C(U, V)) (hFiber : C(K, L))
    (x₀ : U) (y₀ : V) (hg0 : gBase x₀ = y₀)
    (H : ContinuousMap.Homotopy (hFiber.comp kU) (kV.comp gBase))
    [PathConnectedSpace (HomotopyFiber kU (kU x₀))]
    [PathConnectedSpace (HomotopyFiber (hFiber.comp kU) (hFiber (kU x₀)))]
    [PathConnectedSpace (HomotopyFiber (kV.comp gBase) (kV y₀))]
    [PathConnectedSpace (HomotopyFiber kV (kV y₀))]
    (hg : ∀ m, HasBallLift gBase m) (hh : ∀ m, HasBallLift hFiber m) (q : ℕ) :
    Function.Bijective (cohomologyMap (fiberInducedMap kU kV gBase hFiber x₀ y₀ hg0 H) q) := by
  unfold fiberInducedMap
  rw [cohomologyMap_comp, cohomologyMap_comp, cohomologyMap_comp]
  have hF1 : Function.Bijective (cohomologyMap (hofibMapFiber kU hFiber x₀) q) := by
    cases q with
    | zero => exact cohomologyMap_bijective_zero_of_pathConnected _
    | succ q' =>
      exact cohomologyMap_bijective_of_mappingCyl_pairCompress (hofibMapFiber kU hFiber x₀)
        (pairCompress_of_hasBallLift ⟨(x₀, ContinuousMap.const unitInterval (kU x₀)), rfl, rfl⟩
          (hofibMapFiber kU hFiber x₀)
          (fun m => hofibMapFiber_hasBallLift kU hFiber x₀ m (hh (m + 1))) (q' + 2))
        (q' + 1) (Nat.succ_pos q') le_rfl
  have hF2 : Function.Bijective (cohomologyMap (hofibMapHtpy x₀ H).toFun q) :=
    bijective_cohomologyMap_of_homotopyEquiv
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle (hofibMapHtpy x₀ H) q
  have hEq : Function.Bijective (cohomologyMap
      (⟨hofibEqHomeo (kV.comp gBase) (congrArg kV hg0),
        (hofibEqHomeo (kV.comp gBase) (congrArg kV hg0)).continuous⟩ : C(_, _)) q) :=
    bijective_cohomologyMap_of_homotopyEquiv
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
      (hofibEqHomeo (kV.comp gBase) (congrArg kV hg0)).toHomotopyEquiv q
  have hF3 : Function.Bijective (cohomologyMap (hofibMapBase kV gBase y₀) q) := by
    cases q with
    | zero => exact cohomologyMap_bijective_zero_of_pathConnected _
    | succ q' =>
      exact cohomologyMap_bijective_of_mappingCyl_pairCompress (hofibMapBase kV gBase y₀)
        (pairCompress_of_hasBallLift ⟨(x₀, ContinuousMap.const unitInterval (kV y₀)), rfl, congrArg kV hg0.symm⟩
          (hofibMapBase kV gBase y₀)
          (fun m => hofibMapBase_hasBallLift kV gBase y₀ m (hg m)) (q' + 2))
        (q' + 1) (Nat.succ_pos q') le_rfl
  exact hF1.comp (hF2.comp (hEq.comp hF3))

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Hofib.HofibBallLift
