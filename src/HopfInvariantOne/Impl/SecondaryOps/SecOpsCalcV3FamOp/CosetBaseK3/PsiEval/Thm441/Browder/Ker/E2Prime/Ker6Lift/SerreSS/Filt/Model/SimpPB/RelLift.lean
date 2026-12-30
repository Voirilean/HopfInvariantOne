import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.BallCube
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.CylHomeo

/-!
# Relative Cylinder Lifting for `pathProj 2 : |pathEM 2| → |emSimpSet 3|`

Constructs an explicit continuous retraction of `ClosedBall (k + 1) × unitInterval` onto its
bottom-and-sides boundary `{ (w, t) | t = 0 ∨ ‖w‖ = 1 }`, and combines it with `lift_ball_sk`
and the fiberwise mod-2 action `pathAddFun 2` to obtain relative lifting along `pathProj 2`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.RelLift

open scoped Classical
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.BallCube
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.CylHomeo

noncomputable section

/-- Continuity of fiberwise mod-2 addition `pathAddFun n` on any compact domain. -/
lemma continuous_pathAddFun_of_compact {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (n : ℕ) (f₁ f₂ : C(Z, GeomReal (pathEM n))) :
    Continuous (fun z => pathAddFun n (f₁ z) (f₂ z)) := by
  obtain ⟨L, hL⟩ := geomReal_compact_subset_skSet (pathEM n) (Set.range f₁)
    (isCompact_range f₁.continuous)
  let f₁' : C(Z, skSet (pathEM n) L) := ⟨fun z => ⟨f₁ z, hL ⟨z, rfl⟩⟩, f₁.continuous.subtype_mk _⟩
  exact (pathAddSk n L).continuous.comp (f₁'.continuous.prod_mk f₂.continuous)

/-- Bottom-and-sides boundary `D^{k+1} × {0} ∪ S^k × I` of the cylinder `D^{k+1} × I`. -/
def BoxBdry (k : ℕ) : Type :=
  { p : ClosedBall (k + 1) × unitInterval // p.2 = 0 ∨ ‖p.1.1‖ = 1 }

instance (k : ℕ) : TopologicalSpace (BoxBdry k) :=
  inferInstanceAs (TopologicalSpace { p : ClosedBall (k + 1) × unitInterval // p.2 = 0 ∨ ‖p.1.1‖ = 1 })

private def boxDenom (k : ℕ) (p : ClosedBall (k + 1) × unitInterval) : ℝ :=
  max (2 * ‖p.1.1‖) (2 - (p.2 : ℝ))

private lemma boxDenom_ge_one (k : ℕ) (p : ClosedBall (k + 1) × unitInterval) :
    1 ≤ boxDenom k p := by
  unfold boxDenom
  have ht : (p.2 : ℝ) ≤ 1 := p.2.2.2
  exact le_trans (by linarith) (le_max_right _ _)

private lemma boxDenom_pos (k : ℕ) (p : ClosedBall (k + 1) × unitInterval) :
    0 < boxDenom k p :=
  lt_of_lt_of_le zero_lt_one (boxDenom_ge_one k p)

private lemma boxDenom_le_two (k : ℕ) (p : ClosedBall (k + 1) × unitInterval) :
    boxDenom k p ≤ 2 := by
  unfold boxDenom
  have hw : ‖p.1.1‖ ≤ 1 := by
    have h := p.1.2
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h
  have ht : 0 ≤ (p.2 : ℝ) := p.2.2.1
  exact max_le (by linarith) (by linarith)

private lemma boxDenom_eq_two_of_bdry (k : ℕ) (p : ClosedBall (k + 1) × unitInterval)
    (hp : p.2 = 0 ∨ ‖p.1.1‖ = 1) : boxDenom k p = 2 := by
  apply le_antisymm (boxDenom_le_two k p)
  unfold boxDenom
  rcases hp with h0 | h1
  · have ht : (p.2 : ℝ) = 0 := congrArg Subtype.val h0
    exact le_trans (by linarith) (le_max_right _ _)
  · exact le_trans (by linarith) (le_max_left _ _)

private lemma continuous_boxDenom (k : ℕ) : Continuous (boxDenom k) :=
  (continuous_const.mul (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))).max
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd))

/-- Explicit continuous retraction `D^{k+1} × I → BoxBdry k`. -/
def boxRetract (k : ℕ) : C(ClosedBall (k + 1) × unitInterval, BoxBdry k) where
  toFun p :=
    let d := boxDenom k p
    let lam := 2 / d
    let w' : ClosedBall (k + 1) := ⟨lam • p.1.1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
      have hd : 0 < d := boxDenom_pos k p
      have hlam_nonneg : 0 ≤ lam := by positivity
      rw [abs_of_nonneg hlam_nonneg]
      have hle : 2 * ‖p.1.1‖ ≤ d := le_max_left _ _
      calc (2 / d) * ‖p.1.1‖ = (2 * ‖p.1.1‖) / d := by ring
        _ ≤ d / d := div_le_div_of_nonneg_right hle (le_of_lt hd)
        _ = 1 := div_self (ne_of_gt hd)⟩
    let t' : unitInterval := ⟨2 - lam * (2 - (p.2 : ℝ)), by
      have hd : 0 < d := boxDenom_pos k p
      have hd2 : d ≤ 2 := boxDenom_le_two k p
      have ht0 : 0 ≤ (p.2 : ℝ) := p.2.2.1
      have ht1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
      have hle : 2 - (p.2 : ℝ) ≤ d := le_max_right _ _
      constructor
      · have h1 : lam * (2 - (p.2 : ℝ)) ≤ 2 := by
          have : (2 / d) * (2 - (p.2 : ℝ)) = 2 * ((2 - (p.2 : ℝ)) / d) := by ring
          rw [this]
          have hdiv : (2 - (p.2 : ℝ)) / d ≤ 1 := (div_le_one hd).mpr hle
          linarith
        linarith
      · have hlam_ge : 1 ≤ lam := (one_le_div hd).mpr hd2
        have h2t : 1 ≤ 2 - (p.2 : ℝ) := by linarith
        have hprod : 1 ≤ lam * (2 - (p.2 : ℝ)) := by nlinarith
        linarith⟩
    ⟨(w', t'), by
      by_cases h : 2 * ‖p.1.1‖ ≤ 2 - (p.2 : ℝ)
      · left
        have hd_eq : d = 2 - (p.2 : ℝ) := max_eq_right h
        have hd_ne : d ≠ 0 := ne_of_gt (boxDenom_pos k p)
        apply Subtype.ext
        change 2 - (2 / d) * (2 - (p.2 : ℝ)) = 0
        rw [← hd_eq, div_mul_cancel₀ _ hd_ne, sub_self]
      · right
        push_neg at h
        have hd_eq : d = 2 * ‖p.1.1‖ := max_eq_left (le_of_lt h)
        have hd_pos : 0 < d := boxDenom_pos k p
        have hd_ne : d ≠ 0 := ne_of_gt hd_pos
        change ‖(2 / d) • p.1.1‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc (2 / d) * ‖p.1.1‖ = (2 * ‖p.1.1‖) / d := by ring
          _ = d / d := by rw [← hd_eq]
          _ = 1 := div_self hd_ne⟩
  continuous_toFun := by
    have hlam : Continuous (fun p : ClosedBall (k + 1) × unitInterval => 2 / boxDenom k p) :=
      continuous_const.div (continuous_boxDenom k) (fun p => ne_of_gt (boxDenom_pos k p))
    refine Continuous.subtype_mk (Continuous.prod_mk ?_ ?_) _
    · exact Continuous.subtype_mk
        (hlam.smul (continuous_subtype_val.comp continuous_fst)) _
    · exact Continuous.subtype_mk
        (continuous_const.sub (hlam.mul (continuous_const.sub
          (continuous_subtype_val.comp continuous_snd)))) _

lemma boxRetract_eq_self (k : ℕ) (p : ClosedBall (k + 1) × unitInterval)
    (hp : p.2 = 0 ∨ ‖p.1.1‖ = 1) : (boxRetract k p).1 = p := by
  have hd : boxDenom k p = 2 := boxDenom_eq_two_of_bdry k p hp
  apply Prod.ext
  · apply Subtype.ext
    change (2 / boxDenom k p) • p.1.1 = p.1.1
    rw [hd, div_self (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  · apply Subtype.ext
    change 2 - (2 / boxDenom k p) * (2 - (p.2 : ℝ)) = (p.2 : ℝ)
    rw [hd, div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    ring

/-- Relative cylinder lifting along `geomRealMap (pathProj 2) : |pathEM 2| → emSpace 3`. -/
theorem relLift_pathProj2 (k : ℕ)
    (G : C(ClosedBall (k + 1) × unitInterval, emSpace 3))
    (Q₀ : C(BoxBdry k, GeomReal (pathEM 2)))
    (hQ₀ : ∀ b : BoxBdry k, geomRealMap (pathProj 2) (Q₀ b) = G b.1) :
    ∃ Q : C(ClosedBall (k + 1) × unitInterval, GeomReal (pathEM 2)),
      (∀ p, geomRealMap (pathProj 2) (Q p) = G p) ∧
      (∀ (p : ClosedBall (k + 1) × unitInterval) (hp : p.2 = 0 ∨ ‖p.1.1‖ = 1),
        Q p = Q₀ ⟨p, hp⟩) := by
  haveI : CompactSpace (ClosedBall (k + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨K, hK⟩ := geomReal_compact_subset_skSet (emSimpSet 3) (Set.range G)
    (isCompact_range G.continuous)
  let e := cylBallHomeo k
  let Gsk : C(ClosedBall (k + 2), skSet (emSimpSet 3) K) :=
    ⟨fun z => ⟨G (e.symm z), hK ⟨e.symm z, rfl⟩⟩,
     (G.continuous.comp e.symm.continuous).subtype_mk _⟩
  obtain ⟨g_raw, hg_raw⟩ := lift_ball_sk 2 K (k + 2) Gsk
  let Q_raw : C(ClosedBall (k + 1) × unitInterval, GeomReal (pathEM 2)) :=
    ⟨fun p => g_raw (e p), g_raw.continuous.comp e.continuous⟩
  have hQ_raw : ∀ p, geomRealMap (pathProj 2) (Q_raw p) = G p := fun p => by
    have h := hg_raw (e p)
    change geomRealMap (pathProj 2) (g_raw (e p)) = G (e.symm (e p)) at h
    rw [e.symm_apply_apply] at h
    exact h
  let r := boxRetract k
  let Q_raw_r : C(ClosedBall (k + 1) × unitInterval, GeomReal (pathEM 2)) :=
    ⟨fun p => Q_raw (r p).1, Q_raw.continuous.comp (continuous_subtype_val.comp r.continuous)⟩
  let Q₀_r : C(ClosedBall (k + 1) × unitInterval, GeomReal (pathEM 2)) := Q₀.comp r
  let corr : C(ClosedBall (k + 1) × unitInterval, GeomReal (pathEM 2)) :=
    ⟨fun p => pathAddFun 2 (Q_raw_r p) (Q₀_r p),
     continuous_pathAddFun_of_compact 2 Q_raw_r Q₀_r⟩
  let Q : C(ClosedBall (k + 1) × unitInterval, GeomReal (pathEM 2)) :=
    ⟨fun p => pathAddFun 2 (Q_raw p) (corr p),
     continuous_pathAddFun_of_compact 2 Q_raw corr⟩
  refine ⟨Q, fun p => ?_, fun p hp => ?_⟩
  · have hcorr : geomRealMap (pathProj 2) (corr p) = emBasePt 3 := by
      apply pathProj_pathAddFun_eq_of_eq 2 (Q_raw (r p).1) (Q₀ (r p))
      rw [hQ_raw, hQ₀]
    change geomRealMap (pathProj 2) (pathAddFun 2 (Q_raw p) (corr p)) = G p
    rw [pathAddFun_comm, pathProj_pathAddFun_fiber 2 (corr p) (Q_raw p) hcorr, hQ_raw]
  · change pathAddFun 2 (Q_raw p) (pathAddFun 2 (Q_raw (r p).1) (Q₀ (r p))) = Q₀ ⟨p, hp⟩
    have hr : r p = ⟨p, hp⟩ := Subtype.ext (boxRetract_eq_self k p hp)
    rw [hr]
    exact pathAddFun_cancel_left 2 (Q_raw p) (Q₀ ⟨p, hp⟩)

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.SimpPB.RelLift
