import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltModelSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.PairCompressEquiv
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.BallLift

/-!
# Simplicial Path-Pullback vs Homotopy-Fiber Cohomology Comparison

Assembles `emPathPullbackHofibComp : EMPathPullbackHofibComp` for
`M10M_BROWDER_KER_E2PRIME_KER6_FILT_MODEL_SIMPPB`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.Basic

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.HopfInvariantOneGoal HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltModelSplit
open HopfInvariantOne.Impl.Cohomology.Main HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.BallCube
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.PairCompressEquiv
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.Pullback
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.RelLift
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.CompMaps
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.BallLift

noncomputable section

/-! ## Section 1: Path-Connectedness of the Four Spaces -/

private lemma pathConnectedSpace_geomReal_of_subsingleton_obj0 (S : SimpSet)
    (x₀ : S.obj 0) (h0 : Subsingleton (S.obj 0)) : PathConnectedSpace (GeomReal S) := by
  let p₀ : GeomReal S := Quot.mk (GeomRealRel S) ⟨⟨0, x₀⟩, stdSimplex0Pt⟩
  refine ⟨⟨p₀⟩, fun y₁ y₂ => ?_⟩
  suffices hjoin : ∀ y : GeomReal S, Joined p₀ y from (hjoin y₁).symm.trans (hjoin y₂)
  intro y
  refine Quot.inductionOn y fun ⟨⟨q, a⟩, w⟩ => ?_
  let v₀ : SimplexCategory.mk 0 ⟶ SimplexCategory.mk q :=
    SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩
  let w₀ : StdSimplex q := SimplexCategory.toTop.map v₀ stdSimplex0Pt
  let seg : C(unitInterval, StdSimplex q) :=
    ⟨fun t =>
      ⟨fun i => ⟨(1 - (t : ℝ)) * (w₀.1 i : ℝ) + (t : ℝ) * (w.1 i : ℝ), by
        have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
        have h2 : 0 ≤ (t : ℝ) := t.2.1
        positivity⟩, by
        apply NNReal.coe_injective
        simp only [NNReal.coe_sum, NNReal.coe_mk, NNReal.coe_one,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        have hw0 : (∑ i, (w₀.1 i : ℝ)) = 1 := by exact_mod_cast w₀.2
        have hw1 : (∑ i, (w.1 i : ℝ)) = 1 := by exact_mod_cast w.2
        rw [hw0, hw1]; ring⟩,
     by
       apply Continuous.subtype_mk
       exact continuous_pi fun i => by
         apply Continuous.subtype_mk
         exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
           (continuous_subtype_val.mul continuous_const)⟩
  have hseg0 : seg 0 = w₀ := by
    apply Subtype.ext; funext i; apply NNReal.coe_injective
    change (1 - (0 : ℝ)) * (w₀.1 i : ℝ) + (0 : ℝ) * (w.1 i : ℝ) = (w₀.1 i : ℝ); ring
  have hseg1 : seg 1 = w := by
    apply Subtype.ext; funext i; apply NNReal.coe_injective
    change (1 - (1 : ℝ)) * (w₀.1 i : ℝ) + (1 : ℝ) * (w.1 i : ℝ) = (w.1 i : ℝ); ring
  have hp₀ : Quot.mk (GeomRealRel S) ⟨⟨q, a⟩, w₀⟩ = p₀ := by
    have hglue : Quot.mk (GeomRealRel S) ⟨⟨q, a⟩, w₀⟩ =
        Quot.mk (GeomRealRel S) ⟨⟨0, S.map v₀ a⟩, stdSimplex0Pt⟩ :=
      (Quot.sound (GeomRealRel.glue (S := S) v₀ a stdSimplex0Pt)).symm
    rw [hglue, h0.elim (S.map v₀ a) x₀]
  exact ⟨⟨⟨fun t => Quot.mk (GeomRealRel S) ⟨⟨q, a⟩, seg t⟩,
    ((geomRealUnit S).toFun q a : C(StdSimplex q, GeomReal S)).continuous.comp seg.continuous⟩,
    by change Quot.mk (GeomRealRel S) ⟨⟨q, a⟩, seg 0⟩ = p₀; rw [hseg0, hp₀],
    by change Quot.mk (GeomRealRel S) ⟨⟨q, a⟩, seg 1⟩ = _; rw [hseg1]⟩⟩

private lemma subsingleton_emCocycle_zero : Subsingleton (EMCocycle 2 0) :=
  ⟨fun c₁ c₂ => Subtype.ext (funext fun α => by
    have hnot : ¬ Function.Injective α.toOrderHom := fun hinj => by
      have h0 : (α.toOrderHom (0 : Fin 3)).val = 0 := Nat.lt_one_iff.mp (α.toOrderHom (0 : Fin 3)).isLt
      have h1 : (α.toOrderHom (1 : Fin 3)).val = 0 := Nat.lt_one_iff.mp (α.toOrderHom (1 : Fin 3)).isLt
      exact (by decide : (0 : Fin 3) ≠ 1) (hinj (Fin.ext (h0.trans h1.symm)))
    rw [c₁.2.1 α hnot, c₂.2.1 α hnot])⟩

private lemma subsingleton_emCochain_zero : Subsingleton (EMCochain 2 0) :=
  ⟨fun a₁ a₂ => Subtype.ext (funext fun α => by
    have hnot : ¬ Function.Injective α.toOrderHom := fun hinj => by
      have h0 : (α.toOrderHom (0 : Fin 3)).val = 0 := Nat.lt_one_iff.mp (α.toOrderHom (0 : Fin 3)).isLt
      have h1 : (α.toOrderHom (1 : Fin 3)).val = 0 := Nat.lt_one_iff.mp (α.toOrderHom (1 : Fin 3)).isLt
      exact (by decide : (0 : Fin 3) ≠ 1) (hinj (Fin.ext (h0.trans h1.symm)))
    rw [a₁.2 α hnot, a₂.2 α hnot])⟩

private lemma pathConnectedSpace_emSpace2 : PathConnectedSpace (emSpace 2) :=
  pathConnectedSpace_geomReal_of_subsingleton_obj0 (emSimpSet 2) (zeroEMSimplex 2 0)
    subsingleton_emCocycle_zero

private lemma pathConnectedSpace_emPathPullback (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) :
    PathConnectedSpace (GeomReal (emPathPullbackSimp φ)) := by
  haveI : Subsingleton ((emPathPullbackSimp φ).obj 0) :=
    ⟨fun p₁ p₂ => Subtype.ext (Prod.ext
      (subsingleton_emCocycle_zero.elim _ _) (subsingleton_emCochain_zero.elim _ _))⟩
  let z₀ : (emPathPullbackSimp φ).obj 0 :=
    ⟨(zeroEMSimplex 2 0, zeroEMCochain 2 0), by
      rw [hφ0 0]; apply Subtype.ext; funext γ
      simp [emPathProj, pathProj, zeroEMCochain, zeroEMSimplex]⟩
  exact pathConnectedSpace_geomReal_of_subsingleton_obj0 (emPathPullbackSimp φ) z₀ inferInstance

private lemma lift_path_em3 (γ : C(unitInterval, emSpace 3)) (hγ0 : γ 0 = emBasepoint 3) :
    ∃ Q : C(unitInterval, GeomReal (pathEM 2)),
      (∀ t, geomRealMap (pathProj 2) (Q t) = γ t) ∧ Q 0 = pathBasePt 2 := by
  obtain ⟨K, hK⟩ := geomReal_compact_subset_skSet (emSimpSet 3) (Set.range γ)
    (isCompact_range γ.continuous)
  let b1ToI : C(ClosedBall 1, unitInterval) :=
    ⟨fun w => ⟨(w.1 0 + 1) / 2, by
      have hw : ‖w.1‖ ≤ 1 := by
        have h := w.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
        Real.norm_eq_abs] at hw
      have hlo : -1 ≤ w.1 0 := (abs_le.mp hw).1
      have hhi : w.1 0 ≤ 1 := (abs_le.mp hw).2
      constructor <;> linarith⟩, by
     apply Continuous.subtype_mk
     exact (((continuous_apply (0 : Fin 1)).comp continuous_subtype_val).add continuous_const).div_const 2⟩
  let iToB1 : C(unitInterval, ClosedBall 1) :=
    ⟨fun t => ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => 2 * (t : ℝ) - 1), by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hsq : ‖2 * (t : ℝ) - 1‖ ^ 2 ≤ 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith
      exact Real.sqrt_le_one.mpr hsq⟩, by
     apply Continuous.subtype_mk
     exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
       (continuous_pi fun _ => (continuous_const.mul continuous_subtype_val).sub continuous_const)⟩
  have hcomp : ∀ t : unitInterval, b1ToI (iToB1 t) = t := fun t => by
    apply Subtype.ext; change ((2 * (t : ℝ) - 1) + 1) / 2 = (t : ℝ); ring
  let γsk : C(ClosedBall 1, skSet (emSimpSet 3) K) :=
    ⟨fun w => ⟨γ (b1ToI w), hK ⟨b1ToI w, rfl⟩⟩, (γ.continuous.comp b1ToI.continuous).subtype_mk _⟩
  obtain ⟨g_raw, hg_raw⟩ := lift_ball_sk 2 K 1 γsk
  let Q_raw : C(unitInterval, GeomReal (pathEM 2)) := g_raw.comp iToB1
  have hQ_raw : ∀ t, geomRealMap (pathProj 2) (Q_raw t) = γ t := fun t => by
    change geomRealMap (pathProj 2) (g_raw (iToB1 t)) = γ t
    rw [hg_raw (iToB1 t)]; change γ (b1ToI (iToB1 t)) = γ t; rw [hcomp]
  let Q : C(unitInterval, GeomReal (pathEM 2)) :=
    ⟨fun t => pathAddFun 2 (Q_raw 0) (Q_raw t),
     continuous_pathAddFun_of_compact 2 (ContinuousMap.const unitInterval (Q_raw 0)) Q_raw⟩
  refine ⟨Q, fun t => ?_, pathAddFun_self 2 (Q_raw 0)⟩
  have h0 : geomRealMap (pathProj 2) (Q_raw 0) = emBasePt 3 :=
    (hQ_raw 0).trans (hγ0.trans (emBasepoint_eq_emBasePt 3))
  exact (pathProj_pathAddFun_fiber 2 (Q_raw 0) (Q_raw t) h0).trans (hQ_raw t)

private lemma pathConnectedSpace_loopSpace_em3 (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) :
    PathConnectedSpace (LoopSpace (emSpace 3) (geomRealMap φ (emBasepoint 2))) := by
  haveI := pathConnectedSpace_emSpace2
  let γ₀ := emToLoop φ hφ0 (emBasepoint 2)
  refine ⟨⟨γ₀⟩, fun γ₁ γ₂ => ?_⟩
  suffices hjoin : ∀ γ, Joined γ₀ γ from (hjoin γ₁).symm.trans (hjoin γ₂)
  intro γ
  obtain ⟨Q, hQproj, hQ0⟩ := lift_path_em3 γ.1 (γ.2.1.trans (geomRealMap_phi_basePt φ hφ0))
  have hmem : Q 1 ∈ Set.range (geomRealMap (fiberIncl 2)) := by
    rw [mem_range_fiberIncl_iff, hQproj 1]
    exact (γ.2.2.trans (geomRealMap_phi_basePt φ hφ0)).trans (emBasepoint_eq_emBasePt 3)
  obtain ⟨x, hx⟩ := hmem
  let Q2 : C(unitInterval × unitInterval, GeomReal (pathEM 2)) := Q.comp ContinuousMap.snd
  let H2 : C(unitInterval × unitInterval, GeomReal (pathEM 2)) :=
    ⟨fun p => pathRevContract (p.2, Q 1),
     pathRevContract.continuous.comp (continuous_snd.prod_mk continuous_const)⟩
  let diff2 : C(unitInterval × unitInterval, GeomReal (pathEM 2)) :=
    ⟨fun p => pathAddFun 2 (Q2 p) (H2 p), continuous_pathAddFun_of_compact 2 Q2 H2⟩
  let contr2 : C(unitInterval × unitInterval, GeomReal (pathEM 2)) :=
    ⟨fun p => pathRevContract (unitInterval.symm p.1, diff2 p),
     pathRevContract.continuous.comp
       ((unitInterval.continuous_symm.comp continuous_fst).prod_mk diff2.continuous)⟩
  let P : C(unitInterval × unitInterval, emSpace 3) :=
    (geomRealMap (pathProj 2)).comp
      ⟨fun p => pathAddFun 2 (contr2 p) (H2 p), continuous_pathAddFun_of_compact 2 contr2 H2⟩
  have hPath : Joined γ (emToLoop φ hφ0 x) := by
    refine ⟨⟨⟨fun s =>
      ⟨⟨fun t => P (s, t), P.continuous.comp (continuous_const.prod_mk continuous_id)⟩,
       by
         change geomRealMap (pathProj 2) (pathAddFun 2 (pathRevContract (unitInterval.symm s,
           pathAddFun 2 (Q 0) (pathRevContract (0, Q 1)))) (pathRevContract (0, Q 1))) = _
         rw [hQ0, pathRevContract_zero, pathAddFun_self, pathRevContract_basePt,
           pathAddFun_zero_left, geomRealMap_pathProj_basePt, geomRealMap_phi_basePt φ hφ0],
       by
         change geomRealMap (pathProj 2) (pathAddFun 2 (pathRevContract (unitInterval.symm s,
           pathAddFun 2 (Q 1) (pathRevContract (1, Q 1)))) (pathRevContract (1, Q 1))) = _
         rw [pathRevContract_one, pathAddFun_self, pathRevContract_basePt,
           pathAddFun_zero_left, hQproj 1, γ.2.2]⟩,
      Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry
        (fun s : unitInterval => ⟨fun t => P (s, t), P.continuous.comp (continuous_const.prod_mk continuous_id)⟩)
        P.continuous) _⟩, ?_, ?_⟩⟩
    · apply Subtype.ext; ext t
      change geomRealMap (pathProj 2) (pathAddFun 2 (pathRevContract (unitInterval.symm 0,
        pathAddFun 2 (Q t) (pathRevContract (t, Q 1)))) (pathRevContract (t, Q 1))) = γ.1 t
      rw [unitInterval.symm_zero, pathRevContract_one, pathAddFun_comm 2 (Q t),
        pathAddFun_comm 2 (pathAddFun 2 (pathRevContract (t, Q 1)) (Q t)),
        pathAddFun_cancel_left, hQproj t]
    · apply Subtype.ext; ext t
      change geomRealMap (pathProj 2) (pathAddFun 2 (pathRevContract (unitInterval.symm 1,
        pathAddFun 2 (Q t) (pathRevContract (t, Q 1)))) (pathRevContract (t, Q 1))) =
        geomRealMap (pathProj 2) (pathRevContract (t, geomRealMap (fiberIncl 2) x))
      rw [unitInterval.symm_one, pathRevContract_zero, pathAddFun_zero_left, hx]
  obtain ⟨γx⟩ := PathConnectedSpace.joined (emBasepoint 2) x
  obtain ⟨γp⟩ := hPath
  exact ⟨(γx.map (emToLoop φ hφ0).continuous).trans γp.symm⟩

private lemma pathConnectedSpace_homotopyFiber_em (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) :
    PathConnectedSpace (HomotopyFiber (geomRealMap φ) (geomRealMap φ (emBasepoint 2))) := by
  haveI := pathConnectedSpace_emPathPullback φ hφ0
  let z₀ : GeomReal (emPathPullbackSimp φ) :=
    geomRealMap (emPathPullbackFiberIncl φ hφ0) (emBasepoint 2)
  let p₀ := simppbToHofib φ hφ0 z₀
  refine ⟨⟨p₀⟩, fun p₁ p₂ => ?_⟩
  suffices hjoin : ∀ p, Joined p₀ p from (hjoin p₁).symm.trans (hjoin p₂)
  intro p
  obtain ⟨Q, hQproj, hQ0⟩ := lift_path_em3 p.1.2 (p.2.1.trans (geomRealMap_phi_basePt φ hφ0))
  have hcomm : ∀ _ : Unit, geomRealMap φ p.1.1 = geomRealMap (emPathProj 2) (Q 1) := fun _ => by
    change geomRealMap φ p.1.1 = geomRealMap (pathProj 2) (Q 1)
    rw [hQproj 1, p.2.2]
  let z : GeomReal (emPathPullbackSimp φ) :=
    pbLiftOfCompact φ (ContinuousMap.const Unit p.1.1) (ContinuousMap.const Unit (Q 1)) hcomm ()
  have hz_proj : geomRealMap (emPathPullbackProj φ) z = p.1.1 :=
    pbLiftOfCompact_proj φ _ _ hcomm ()
  have hz_toPath : geomRealMap (emPathPullbackToPath φ) z = Q 1 :=
    pbLiftOfCompact_toPath φ _ _ hcomm ()
  let Q2 : C(unitInterval × unitInterval, GeomReal (pathEM 2)) := Q.comp ContinuousMap.snd
  let H2 : C(unitInterval × unitInterval, GeomReal (pathEM 2)) :=
    ⟨fun q => pathRevContract (q.2, Q 1),
     pathRevContract.continuous.comp (continuous_snd.prod_mk continuous_const)⟩
  let diff2 : C(unitInterval × unitInterval, GeomReal (pathEM 2)) :=
    ⟨fun q => pathAddFun 2 (Q2 q) (H2 q), continuous_pathAddFun_of_compact 2 Q2 H2⟩
  let contr2 : C(unitInterval × unitInterval, GeomReal (pathEM 2)) :=
    ⟨fun q => pathRevContract (unitInterval.symm q.1, diff2 q),
     pathRevContract.continuous.comp
       ((unitInterval.continuous_symm.comp continuous_fst).prod_mk diff2.continuous)⟩
  let P : C(unitInterval × unitInterval, emSpace 3) :=
    (geomRealMap (pathProj 2)).comp
      ⟨fun q => pathAddFun 2 (contr2 q) (H2 q), continuous_pathAddFun_of_compact 2 contr2 H2⟩
  have hPath : Joined p (simppbToHofib φ hφ0 z) := by
    refine ⟨⟨⟨fun s =>
      ⟨(p.1.1, ⟨fun t => P (s, t), P.continuous.comp (continuous_const.prod_mk continuous_id)⟩),
       by
         change geomRealMap (pathProj 2) (pathAddFun 2 (pathRevContract (unitInterval.symm s,
           pathAddFun 2 (Q 0) (pathRevContract (0, Q 1)))) (pathRevContract (0, Q 1))) = _
         rw [hQ0, pathRevContract_zero, pathAddFun_self, pathRevContract_basePt,
           pathAddFun_zero_left, geomRealMap_pathProj_basePt, geomRealMap_phi_basePt φ hφ0],
       by
         change geomRealMap (pathProj 2) (pathAddFun 2 (pathRevContract (unitInterval.symm s,
           pathAddFun 2 (Q 1) (pathRevContract (1, Q 1)))) (pathRevContract (1, Q 1))) = _
         rw [pathRevContract_one, pathAddFun_self, pathRevContract_basePt,
           pathAddFun_zero_left, hQproj 1, p.2.2]⟩,
      Continuous.subtype_mk (Continuous.prod_mk continuous_const
        (ContinuousMap.continuous_of_continuous_uncurry
          (fun s : unitInterval => ⟨fun t => P (s, t), P.continuous.comp (continuous_const.prod_mk continuous_id)⟩)
          P.continuous)) _⟩, ?_, ?_⟩⟩
    · apply Subtype.ext; apply Prod.ext; · rfl
      ext t
      change geomRealMap (pathProj 2) (pathAddFun 2 (pathRevContract (unitInterval.symm 0,
        pathAddFun 2 (Q t) (pathRevContract (t, Q 1)))) (pathRevContract (t, Q 1))) = p.1.2 t
      rw [unitInterval.symm_zero, pathRevContract_one, pathAddFun_comm 2 (Q t),
        pathAddFun_comm 2 (pathAddFun 2 (pathRevContract (t, Q 1)) (Q t)),
        pathAddFun_cancel_left, hQproj t]
    · apply Subtype.ext; apply Prod.ext; · exact hz_proj.symm
      ext t
      change geomRealMap (pathProj 2) (pathAddFun 2 (pathRevContract (unitInterval.symm 1,
        pathAddFun 2 (Q t) (pathRevContract (t, Q 1)))) (pathRevContract (t, Q 1))) =
        geomRealMap (pathProj 2) (pathRevContract (t, geomRealMap (emPathPullbackToPath φ) z))
      rw [unitInterval.symm_one, pathRevContract_zero, pathAddFun_zero_left, hz_toPath]
  obtain ⟨γz⟩ := PathConnectedSpace.joined z₀ z
  obtain ⟨γp⟩ := hPath
  exact ⟨(γz.map (simppbToHofib φ hφ0).continuous).trans γp.symm⟩

/-! ## Section 2: Cohomology Isomorphisms and Assembly of `EMPathPullbackHofibComp` -/

private lemma cohomologyMap_zero_bijective_of_pathConnected {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    (x₀ : X) (f : C(X, Y)) : Function.Bijective (cohomologyMap f 0) := by
  let eX := singCohomologyZeroEquivOfPathConnected x₀
  let eY := singCohomologyZeroEquivOfPathConnected (f x₀)
  have hcomp : (eX : SingCohomology X 0 → ZMod 2) ∘ cohomologyMap f 0 = eY := by
    funext φ
    change φ.1 (f.comp (ContinuousMap.const (StdSimplex 0) x₀)) =
      φ.1 (ContinuousMap.const (StdSimplex 0) (f x₀))
    congr 1
  exact (Function.Bijective.of_comp_iff' eX.bijective _).mp (hcomp ▸ eY.bijective)

private lemma emToLoop_cohomologyMap_bijective (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) (n : ℕ) :
    Function.Bijective (cohomologyMap (emToLoop φ hφ0) n) := by
  haveI := pathConnectedSpace_emSpace2
  haveI := pathConnectedSpace_loopSpace_em3 φ hφ0
  cases n with
  | zero => exact cohomologyMap_zero_bijective_of_pathConnected (emBasepoint 2) (emToLoop φ hφ0)
  | succ m =>
    exact cohomologyMap_bijective_of_mappingCyl_pairCompress (emToLoop φ hφ0)
      (pairCompress_of_hasBallLift (emBasepoint 2) (emToLoop φ hφ0) (emToLoop_hasBallLift φ hφ0) (m + 2))
      (m + 1) (Nat.succ_pos m) le_rfl

private lemma simppbToHofib_cohomologyMap_bijective (φ : SimpMap (emSimpSet 2) (emSimpSet 3))
    (hφ0 : ∀ m, φ.toFun m (zeroEMSimplex 2 m) = zeroEMSimplex 3 m) (n : ℕ) :
    Function.Bijective (cohomologyMap (simppbToHofib φ hφ0) n) := by
  haveI := pathConnectedSpace_emPathPullback φ hφ0
  haveI := pathConnectedSpace_homotopyFiber_em φ hφ0
  let z₀ := geomRealMap (emPathPullbackFiberIncl φ hφ0) (emBasepoint 2)
  cases n with
  | zero => exact cohomologyMap_zero_bijective_of_pathConnected z₀ (simppbToHofib φ hφ0)
  | succ m =>
    exact cohomologyMap_bijective_of_mappingCyl_pairCompress (simppbToHofib φ hφ0)
      (pairCompress_of_hasBallLift z₀ (simppbToHofib φ hφ0) (simppbToHofib_hasBallLift φ hφ0) (m + 2))
      (m + 1) (Nat.succ_pos m) le_rfl

/-- Target theorem for `M10M_BROWDER_KER_E2PRIME_KER6_FILT_MODEL_SIMPPB`. -/
theorem emPathPullbackHofibComp : EMPathPullbackHofibComp := by
  intro φ hφ0
  let eF₂ : ∀ n, SingCohomology (LoopSpace (emSpace 3) (geomRealMap φ (emBasepoint 2))) n ≃ₗ[ZMod 2]
      SingCohomology (emSpace 2) n := fun n =>
    LinearEquiv.ofBijective (cohomologyMap (emToLoop φ hφ0) n)
      (emToLoop_cohomologyMap_bijective φ hφ0 n)
  let eE₂ : ∀ n, SingCohomology (HomotopyFiber (geomRealMap φ) (geomRealMap φ (emBasepoint 2))) n ≃ₗ[ZMod 2]
      SingCohomology (GeomReal (emPathPullbackSimp φ)) n := fun n =>
    LinearEquiv.ofBijective (cohomologyMap (simppbToHofib φ hφ0) n)
      (simppbToHofib_cohomologyMap_bijective φ hφ0 n)
  refine ⟨eF₂, eE₂, ?_, ?_, ?_, ?_⟩
  · intro n₁ n₂ f₁ f₂
    exact cupProduct_natural (emToLoop φ hφ0) n₁ n₂ f₁ f₂
  · intro n b
    change cohomologyMap (simppbToHofib φ hφ0) n
        (cohomologyMap (homotopyFiberProj (geomRealMap φ) (geomRealMap φ (emBasepoint 2))) n b) =
      cohomologyMap (geomRealMap (emPathPullbackProj φ)) n b
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, homotopyFiberProj_comp_simppbToHofib]
  · intro n c
    change cohomologyMap (emToLoop φ hφ0) n
        (cohomologyMap (homotopyFiberIncl (geomRealMap φ) (emBasepoint 2)) n c) =
      cohomologyMap (geomRealMap (emPathPullbackFiberIncl φ hφ0)) n
        (cohomologyMap (simppbToHofib φ hφ0) n c)
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, homotopyFiberIncl_comp_emToLoop,
      cohomologyMap_comp, LinearMap.comp_apply]
  · intro S hS x
    exact (hS.natural 1 (emToLoop φ hφ0) 2 x).symm

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.Basic
