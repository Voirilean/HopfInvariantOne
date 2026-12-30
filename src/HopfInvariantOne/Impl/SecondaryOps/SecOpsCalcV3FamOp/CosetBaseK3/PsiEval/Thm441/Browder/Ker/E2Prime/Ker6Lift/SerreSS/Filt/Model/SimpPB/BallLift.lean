import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.LoopBallLift
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.Pullback
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.RelLift
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.CompMaps

/-!
# Relative Ball Lifting for `simppbToHofib` and `emToLoop`

Proves `HasBallLift (simppbToHofib φ hφ0) k` and `HasBallLift (emToLoop φ hφ0) k` for all `k : ℕ`
via a shared path-cylinder lift and fiberwise mod-2 contraction homotopy.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.BallLift

open scoped Classical
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.LoopBallLift
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.Pullback
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.RelLift
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.CompMaps

noncomputable section

private lemma pathCylinder_lift_and_homotopy (k : ℕ)
    (G : C(ClosedBall (k + 1) × unitInterval, emSpace 3))
    (hG0 : ∀ w, G (w, 0) = emBasepoint 3)
    (q_bd : C(Sphere k, GeomReal (pathEM 2)))
    (hbd : ∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1) (t : unitInterval),
      G (w, t) = geomRealMap (pathProj 2)
        (pathRevContract (t, q_bd ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩))) :
    ∃ (q : C(ClosedBall (k + 1), GeomReal (pathEM 2)))
      (P : C(unitInterval × ClosedBall (k + 1) × unitInterval, emSpace 3)),
      (∀ w, geomRealMap (pathProj 2) (q w) = G (w, 1)) ∧
      (∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
        q w = q_bd ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩) ∧
      (∀ w t, P (0, w, t) = G (w, t)) ∧
      (∀ w t, P (1, w, t) = geomRealMap (pathProj 2) (pathRevContract (t, q w))) ∧
      (∀ s w, P (s, w, 0) = emBasepoint 3) ∧
      (∀ s w, P (s, w, 1) = G (w, 1)) ∧
      (∀ s w t, ‖w.1‖ = 1 →
        P (s, w, t) = geomRealMap (pathProj 2) (pathRevContract (t, q w))) := by
  haveI : CompactSpace (ClosedBall (k + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let Q₀fun : BoxBdry k → GeomReal (pathEM 2) := fun b =>
    if hw : ‖b.1.1.1‖ = 1 then
      pathRevContract (b.1.2, q_bd ⟨b.1.1.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩)
    else pathBasePt 2
  have hQ₀_cont : Continuous Q₀fun := by
    let A : Set (BoxBdry k) := { b | ‖b.1.1.1‖ = 1 }
    let B : Set (BoxBdry k) := { b | b.1.2 = 0 }
    have hA_cl : IsClosed A := isClosed_eq
      (continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))
      continuous_const
    have hB_cl : IsClosed B := isClosed_eq
      (continuous_snd.comp continuous_subtype_val) continuous_const
    have hAB : A ∪ B = Set.univ := by
      ext b; simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, Set.mem_setOf_eq]
      exact b.2.symm
    have hA_cont : ContinuousOn Q₀fun A := by
      rw [continuousOn_iff_continuous_restrict]
      have heq : A.restrict Q₀fun = fun b : A =>
          pathRevContract (b.1.1.2,
            q_bd ⟨b.1.1.1.1, by rw [Metric.mem_sphere, dist_zero_right]; exact b.2⟩) := by
        ext b; simp only [Set.restrict_apply, Q₀fun]; exact dif_pos b.2
      rw [heq]
      exact pathRevContract.continuous.comp
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).prod_mk
          (q_bd.continuous.comp (Continuous.subtype_mk
            (continuous_subtype_val.comp (continuous_fst.comp
              (continuous_subtype_val.comp continuous_subtype_val))) _)))
    have hB_cont : ContinuousOn Q₀fun B := by
      have heq : Set.EqOn Q₀fun (fun _ => pathBasePt 2) B := fun b hb => by
        dsimp only [Q₀fun]; split_ifs with hw
        · rw [show b.1.2 = 0 from hb, pathRevContract_zero]
        · rfl
      exact continuousOn_const.congr heq
    rw [continuous_iff_isClosed]
    intro s hs
    have hpre : Q₀fun ⁻¹' s = (A ∩ Q₀fun ⁻¹' s) ∪ (B ∩ Q₀fun ⁻¹' s) := by
      rw [← Set.union_inter_distrib_right, hAB, Set.univ_inter]
    rw [hpre]
    exact (hA_cont.preimage_isClosed_of_isClosed hA_cl hs).union
      (hB_cont.preimage_isClosed_of_isClosed hB_cl hs)
  let Q₀ : C(BoxBdry k, GeomReal (pathEM 2)) := ⟨Q₀fun, hQ₀_cont⟩
  have hQ₀ : ∀ b : BoxBdry k, geomRealMap (pathProj 2) (Q₀ b) = G b.1 := fun b => by
    change geomRealMap (pathProj 2) (Q₀fun b) = G b.1
    dsimp only [Q₀fun]; split_ifs with hw
    · exact (hbd b.1.1 hw b.1.2).symm
    · rcases b.2 with h0 | h1
      · rw [geomRealMap_pathProj_basePt, show b.1 = (b.1.1, 0) from Prod.ext rfl h0, hG0]
      · exact absurd h1 hw
  obtain ⟨Q, hQproj, hQbd⟩ := relLift_pathProj2 k G Q₀ hQ₀
  let q : C(ClosedBall (k + 1), GeomReal (pathEM 2)) :=
    ⟨fun w => Q (w, 1), Q.continuous.comp (continuous_id.prod_mk continuous_const)⟩
  let Q3 : C(unitInterval × ClosedBall (k + 1) × unitInterval, GeomReal (pathEM 2)) :=
    ⟨fun x => Q (x.2.1, x.2.2), Q.continuous.comp continuous_snd⟩
  let H3 : C(unitInterval × ClosedBall (k + 1) × unitInterval, GeomReal (pathEM 2)) :=
    ⟨fun x => pathRevContract (x.2.2, q x.2.1),
     pathRevContract.continuous.comp
       ((continuous_snd.comp continuous_snd).prod_mk (q.continuous.comp (continuous_fst.comp continuous_snd)))⟩
  let diff3 : C(unitInterval × ClosedBall (k + 1) × unitInterval, GeomReal (pathEM 2)) :=
    ⟨fun x => pathAddFun 2 (Q3 x) (H3 x), continuous_pathAddFun_of_compact 2 Q3 H3⟩
  let contr3 : C(unitInterval × ClosedBall (k + 1) × unitInterval, GeomReal (pathEM 2)) :=
    ⟨fun x => pathRevContract (unitInterval.symm x.1, diff3 x),
     pathRevContract.continuous.comp
       ((unitInterval.continuous_symm.comp continuous_fst).prod_mk diff3.continuous)⟩
  let L : C(unitInterval × ClosedBall (k + 1) × unitInterval, GeomReal (pathEM 2)) :=
    ⟨fun x => pathAddFun 2 (contr3 x) (H3 x), continuous_pathAddFun_of_compact 2 contr3 H3⟩
  let P : C(unitInterval × ClosedBall (k + 1) × unitInterval, emSpace 3) :=
    (geomRealMap (pathProj 2)).comp L
  have hq_bd : ∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
      q w = q_bd ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩ := fun w hw => by
    change Q (w, 1) = _
    rw [hQbd (w, 1) (Or.inr hw)]
    change Q₀fun ⟨(w, 1), Or.inr hw⟩ = _
    dsimp only [Q₀fun]; rw [dif_pos hw, pathRevContract_one]
  refine ⟨q, P, fun w => hQproj (w, 1), hq_bd, ?_, ?_, ?_, ?_, ?_⟩
  · intro w t
    change geomRealMap (pathProj 2) (pathAddFun 2 (pathRevContract (unitInterval.symm 0,
      pathAddFun 2 (Q (w, t)) (pathRevContract (t, q w)))) (pathRevContract (t, q w))) = G (w, t)
    rw [unitInterval.symm_zero, pathRevContract_one, pathAddFun_comm 2 (Q (w, t)),
      pathAddFun_comm 2 (pathAddFun 2 (pathRevContract (t, q w)) (Q (w, t))),
      pathAddFun_cancel_left, hQproj]
  · intro w t
    change geomRealMap (pathProj 2) (pathAddFun 2 (pathRevContract (unitInterval.symm 1,
      pathAddFun 2 (Q (w, t)) (pathRevContract (t, q w)))) (pathRevContract (t, q w))) = _
    rw [unitInterval.symm_one, pathRevContract_zero, pathAddFun_zero_left]
  · intro s w
    change geomRealMap (pathProj 2) (pathAddFun 2 (pathRevContract (unitInterval.symm s,
      pathAddFun 2 (Q (w, 0)) (pathRevContract (0, q w)))) (pathRevContract (0, q w))) = _
    have hQ0 : Q (w, 0) = pathBasePt 2 := by
      rw [hQbd (w, 0) (Or.inl rfl)]
      change Q₀fun ⟨(w, 0), Or.inl rfl⟩ = pathBasePt 2
      dsimp only [Q₀fun]; split_ifs with hw
      · exact pathRevContract_zero _
      · rfl
    rw [hQ0, pathRevContract_zero, pathAddFun_self, pathRevContract_basePt,
      pathAddFun_zero_left, geomRealMap_pathProj_basePt]
  · intro s w
    change geomRealMap (pathProj 2) (pathAddFun 2 (pathRevContract (unitInterval.symm s,
      pathAddFun 2 (Q (w, 1)) (pathRevContract (1, q w)))) (pathRevContract (1, q w))) = G (w, 1)
    change geomRealMap (pathProj 2) (pathAddFun 2 (pathRevContract (unitInterval.symm s,
      pathAddFun 2 (q w) (pathRevContract (1, q w)))) (pathRevContract (1, q w))) = G (w, 1)
    rw [pathRevContract_one, pathAddFun_self, pathRevContract_basePt, pathAddFun_zero_left]
    exact hQproj (w, 1)
  · intro s w t hw
    change geomRealMap (pathProj 2) (pathAddFun 2 (pathRevContract (unitInterval.symm s,
      pathAddFun 2 (Q (w, t)) (pathRevContract (t, q w)))) (pathRevContract (t, q w))) = _
    have hQt : Q (w, t) = pathRevContract (t, q w) := by
      rw [hQbd (w, t) (Or.inr hw)]
      change Q₀fun ⟨(w, t), Or.inr hw⟩ = _
      dsimp only [Q₀fun]; rw [dif_pos hw, hq_bd w hw]
    rw [hQt, pathAddFun_self, pathRevContract_basePt, pathAddFun_zero_left]

theorem simppbToHofib_hasBallLift (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) (k : ℕ) :
    HasBallLift (simppbToHofib φ hφ0) k := by
  haveI : CompactSpace (ClosedBall (k + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  intro D₁ g hbd
  let b : C(ClosedBall (k + 1), emSpace 2) :=
    ⟨fun w => (D₁ w).1.1, continuous_fst.comp (continuous_subtype_val.comp D₁.continuous)⟩
  let G : C(ClosedBall (k + 1) × unitInterval, emSpace 3) :=
    ⟨fun p => (D₁ p.1).1.2 p.2,
     continuous_eval.comp
       ((continuous_snd.comp (continuous_subtype_val.comp (D₁.continuous.comp continuous_fst))).prod_mk
         continuous_snd)⟩
  have hG0 : ∀ w, G (w, 0) = emBasepoint 3 := fun w =>
    (D₁ w).2.1.trans (geomRealMap_phi_basePt φ hφ0)
  let q_bd : C(Sphere k, GeomReal (pathEM 2)) := (geomRealMap (emPathPullbackToPath φ)).comp g
  have hbdG : ∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1) (t : unitInterval),
      G (w, t) = geomRealMap (pathProj 2)
        (pathRevContract (t, q_bd ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩)) := by
    intro w hw t
    exact congrArg (fun p => p.1.2 t) (hbd w hw)
  obtain ⟨q, P, hq_proj, hq_bd, hP0, hP1, hPt0, hPt1, hPbd⟩ :=
    pathCylinder_lift_and_homotopy k G hG0 q_bd hbdG
  have hcomm : ∀ w, geomRealMap φ (b w) = geomRealMap (emPathProj 2) (q w) := fun w => by
    change geomRealMap φ (b w) = geomRealMap (pathProj 2) (q w)
    rw [hq_proj w]; exact (D₁ w).2.2.symm
  let β : C(ClosedBall (k + 1), GeomReal (emPathPullbackSimp φ)) := pbLiftOfCompact φ b q hcomm
  have hβ_bd : ∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
      β w = g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩ := fun w hw => by
    refine (pbLiftOfCompact_unique φ b q hcomm w _ ?_ ?_).symm
    · exact (congrArg (fun p => p.1.1) (hbd w hw)).symm
    · exact (hq_bd w hw).symm
  let K : C(unitInterval × ClosedBall (k + 1),
      HomotopyFiber (geomRealMap φ) (geomRealMap φ (emBasepoint 2))) :=
    ⟨fun p =>
      ⟨(b p.2,
        ⟨fun t => P (p.1, p.2, t),
         P.continuous.comp (continuous_const.prod_mk (continuous_const.prod_mk continuous_id))⟩),
       (hPt0 p.1 p.2).trans (geomRealMap_phi_basePt φ hφ0).symm,
       (hPt1 p.1 p.2).trans (D₁ p.2).2.2⟩,
     Continuous.subtype_mk
       (Continuous.prod_mk (b.continuous.comp continuous_snd)
         (ContinuousMap.continuous_of_continuous_uncurry
           (fun p : unitInterval × ClosedBall (k + 1) =>
             ⟨fun t => P (p.1, p.2, t),
              P.continuous.comp (continuous_const.prod_mk (continuous_const.prod_mk continuous_id))⟩)
           (P.continuous.comp
             ((continuous_fst.comp continuous_fst).prod_mk
               ((continuous_snd.comp continuous_fst).prod_mk continuous_snd))))) _⟩
  refine ⟨β, K, hβ_bd, ?_, ?_, ?_⟩
  · intro w
    apply Subtype.ext; apply Prod.ext; · rfl
    ext t; exact hP0 w t
  · intro w
    apply Subtype.ext; apply Prod.ext
    · exact (pbLiftOfCompact_proj φ b q hcomm w).symm
    · ext t
      change P (1, w, t) = geomRealMap (pathProj 2)
        (pathRevContract (t, geomRealMap (emPathPullbackToPath φ) (β w)))
      rw [hP1 w t, pbLiftOfCompact_toPath]; rfl
  · intro s w hw
    apply Subtype.ext; apply Prod.ext
    · exact (pbLiftOfCompact_proj φ b q hcomm w).symm
    · ext t
      change P (s, w, t) = geomRealMap (pathProj 2)
        (pathRevContract (t, geomRealMap (emPathPullbackToPath φ) (β w)))
      rw [hPbd s w t hw, pbLiftOfCompact_toPath]; rfl

theorem emToLoop_hasBallLift (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) (k : ℕ) :
    HasBallLift (emToLoop φ hφ0) k := by
  intro D₁ g hbd
  let G : C(ClosedBall (k + 1) × unitInterval, emSpace 3) :=
    ⟨fun p => (D₁ p.1).1 p.2,
     continuous_eval.comp
       ((continuous_subtype_val.comp (D₁.continuous.comp continuous_fst)).prod_mk continuous_snd)⟩
  have hG0 : ∀ w, G (w, 0) = emBasepoint 3 := fun w =>
    (D₁ w).2.1.trans (geomRealMap_phi_basePt φ hφ0)
  let q_bd : C(Sphere k, GeomReal (pathEM 2)) := (geomRealMap (fiberIncl 2)).comp g
  have hbdG : ∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1) (t : unitInterval),
      G (w, t) = geomRealMap (pathProj 2)
        (pathRevContract (t, q_bd ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩)) := by
    intro w hw t
    exact congrArg (fun γ => γ.1 t) (hbd w hw)
  obtain ⟨q, P, hq_proj, hq_bd, hP0, hP1, hPt0, hPt1, hPbd⟩ :=
    pathCylinder_lift_and_homotopy k G hG0 q_bd hbdG
  have hmem : ∀ w, q w ∈ Set.range (geomRealMap (fiberIncl 2)) := fun w => by
    rw [mem_range_fiberIncl_iff, hq_proj w]
    exact ((D₁ w).2.2.trans (geomRealMap_phi_basePt φ hφ0)).trans (emBasepoint_eq_emBasePt 3)
  let βfun : ClosedBall (k + 1) → emSpace 2 := fun w => (hmem w).choose
  have hβspec : ∀ w, geomRealMap (fiberIncl 2) (βfun w) = q w := fun w => (hmem w).choose_spec
  have hβcont : Continuous βfun := by
    rw [(isClosedEmbedding_fiberIncl 2).isEmbedding.continuous_iff]
    change Continuous (fun w => geomRealMap (fiberIncl 2) (βfun w))
    simp_rw [hβspec]
    exact q.continuous
  let β : C(ClosedBall (k + 1), emSpace 2) := ⟨βfun, hβcont⟩
  have hβ_bd : ∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
      β w = g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩ := fun w hw =>
    (isClosedEmbedding_fiberIncl 2).injective ((hβspec w).trans (hq_bd w hw))
  let K : C(unitInterval × ClosedBall (k + 1),
      LoopSpace (emSpace 3) (geomRealMap φ (emBasepoint 2))) :=
    ⟨fun p =>
      ⟨⟨fun t => P (p.1, p.2, t),
        P.continuous.comp (continuous_const.prod_mk (continuous_const.prod_mk continuous_id))⟩,
       (hPt0 p.1 p.2).trans (geomRealMap_phi_basePt φ hφ0).symm,
       (hPt1 p.1 p.2).trans (D₁ p.2).2.2⟩,
     Continuous.subtype_mk
       (ContinuousMap.continuous_of_continuous_uncurry
         (fun p : unitInterval × ClosedBall (k + 1) =>
           ⟨fun t => P (p.1, p.2, t),
            P.continuous.comp (continuous_const.prod_mk (continuous_const.prod_mk continuous_id))⟩)
         (P.continuous.comp
           ((continuous_fst.comp continuous_fst).prod_mk
             ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)))) _⟩
  refine ⟨β, K, hβ_bd, ?_, ?_, ?_⟩
  · intro w; apply Subtype.ext; ext t; exact hP0 w t
  · intro w; apply Subtype.ext; ext t
    change P (1, w, t) = geomRealMap (pathProj 2) (pathRevContract (t, geomRealMap (fiberIncl 2) (β w)))
    rw [hP1 w t]
    exact congrArg (fun e => geomRealMap (pathProj 2) (pathRevContract (t, e))) (hβspec w).symm
  · intro s w hw; apply Subtype.ext; ext t
    change P (s, w, t) = geomRealMap (pathProj 2) (pathRevContract (t, geomRealMap (fiberIncl 2) (β w)))
    rw [hPbd s w t hw]
    exact congrArg (fun e => geomRealMap (pathProj 2) (pathRevContract (t, e))) (hβspec w).symm

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.BallLift
