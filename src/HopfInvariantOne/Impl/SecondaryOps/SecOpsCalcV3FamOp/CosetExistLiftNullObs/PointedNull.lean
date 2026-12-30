import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.SimplexBall

/-!
# Pointed (Rel-Boundary) Nullhomotopy from Free Nullhomotopy on `S^q`

Given a continuous map `g : C(StdSimplex q, Y)` (`q ≥ 1`) sending `stdSimplexBoundary q` to `y₀`
whose descent `f : C(Sphere q, Y)` is freely nullhomotopic to the constant map `y₀`, constructs
a rel-boundary nullhomotopy `K : C(unitInterval × StdSimplex q, Y)` from `g` to `const y₀` that
is constantly `y₀` on `unitInterval × stdSimplexBoundary q`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.PointedNull

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced

private lemma norm_le_one_closedBall' {d : ℕ} (w : ClosedBall d) : ‖w.1‖ ≤ 1 := by
  have h := Metric.mem_closedBall.mp w.2
  rwa [dist_zero_right] at h

/-- Stage 1 homotopy on `ClosedBall (p + 1)`: pushes the boundary loop `γ(r) = F(r, ∂D)` inward
into an outer radial collar `1 - r/2 ≤ ‖x‖ ≤ 1` so that `G₁(r, x) = y₀` on `‖x‖ = 1`. -/
private noncomputable def stage1Homotopy {p : ℕ} {Y : Type} [TopologicalSpace Y] (_y₀ : Y)
    (F : C(unitInterval × ClosedBall (p + 1), Y))
    (γ : C(unitInterval, Y))
    (hF_bdry : ∀ (r : unitInterval) (x : ClosedBall (p + 1)), ‖x.1‖ = 1 → F (r, x) = γ r) :
    C(unitInterval × ClosedBall (p + 1), Y) := by
  let A : Set (unitInterval × ClosedBall (p + 1)) := { q | ‖q.2.1‖ ≤ 1 - (q.1 : ℝ) / 2 }
  let B : Set (unitInterval × ClosedBall (p + 1)) := { q | 1 - (q.1 : ℝ) / 2 ≤ ‖q.2.1‖ }
  have hA_closed : IsClosed A :=
    isClosed_le (continuous_subtype_val.comp continuous_snd).norm
      (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2))
  have hB_closed : IsClosed B :=
    isClosed_le (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2))
      (continuous_subtype_val.comp continuous_snd).norm
  let fA : C(A, Y) :=
    F.comp ⟨fun q =>
      (q.1.1, ⟨(1 / (1 - (q.1.1 : ℝ) / 2)) • q.1.2.1, by
        have hpos : 0 < 1 - (q.1.1 : ℝ) / 2 := by linarith [q.1.1.2.2]
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos hpos), one_div_mul_eq_div, div_le_one hpos]
        exact q.2⟩), by
      refine Continuous.prod_mk (continuous_fst.comp continuous_subtype_val) ?_
      refine Continuous.subtype_mk ?_ _
      have hden_ne : ∀ q : A, 1 - (q.1.1 : ℝ) / 2 ≠ 0 := fun q => by linarith [q.1.1.2.2]
      exact (continuous_const.div
        (continuous_const.sub ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).div_const 2))
        hden_ne).smul (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))⟩
  let fB : C(B, Y) :=
    γ.comp ⟨fun q =>
      ⟨2 * (1 - ‖q.1.2.1‖), by
        have hx1 : ‖q.1.2.1‖ ≤ 1 := norm_le_one_closedBall' q.1.2
        have hB' : 1 - (q.1.1 : ℝ) / 2 ≤ ‖q.1.2.1‖ := q.2
        constructor <;> linarith [q.1.1.2.2]⟩, by
      refine Continuous.subtype_mk ?_ _
      exact continuous_const.mul
        (continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).norm)⟩
  let Gfun : unitInterval × ClosedBall (p + 1) → Y := fun q =>
    if hq : q ∈ A then fA ⟨q, hq⟩
    else fB ⟨q, le_of_not_ge (show ¬ (‖q.2.1‖ ≤ 1 - (q.1 : ℝ) / 2) from hq)⟩
  have hagree : ∀ q : unitInterval × ClosedBall (p + 1), ∀ (ha : q ∈ A) (hb : q ∈ B),
      fA ⟨q, ha⟩ = fB ⟨q, hb⟩ := by
    intro q ha hb
    have heq : ‖q.2.1‖ = 1 - (q.1 : ℝ) / 2 := le_antisymm ha hb
    have hpos : 0 < 1 - (q.1 : ℝ) / 2 := by linarith [q.1.2.2]
    have hnorm : ‖((1 / (1 - (q.1 : ℝ) / 2)) • q.2.1 : EuclideanSpace ℝ (Fin (p + 1)))‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hpos), one_div_mul_eq_div,
        heq, div_self (ne_of_gt hpos)]
    have h1 : fA ⟨q, ha⟩ = γ q.1 := hF_bdry q.1 _ hnorm
    have h2 : (⟨2 * (1 - ‖q.2.1‖), by constructor <;> linarith [q.1.2.1, q.1.2.2]⟩ : unitInterval) = q.1 := by
      apply Subtype.ext; change 2 * (1 - ‖q.2.1‖) = (q.1 : ℝ); linarith
    exact h1.trans (congrArg γ h2.symm)
  have hG_cont : Continuous Gfun := by
    rw [continuous_iff_isClosed]
    intro K hK
    have hpre : Gfun ⁻¹' K = (Subtype.val '' (fA ⁻¹' K)) ∪ (Subtype.val '' (fB ⁻¹' K)) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists]
      constructor
      · intro hq
        by_cases ha : q ∈ A
        · left; refine ⟨q, ha, ?_, rfl⟩
          simpa [Gfun, dif_pos ha] using hq
        · right; refine ⟨q, le_of_not_ge (show ¬ (‖q.2.1‖ ≤ 1 - (q.1 : ℝ) / 2) from ha), ?_, rfl⟩
          simpa [Gfun, dif_neg ha] using hq
      · rintro (⟨q', ha, hfa, rfl⟩ | ⟨q', hb, hfb, rfl⟩)
        · simpa [Gfun, dif_pos ha] using hfa
        · by_cases ha : q' ∈ A
          · simpa [Gfun, dif_pos ha, hagree q' ha hb] using hfb
          · simpa [Gfun, dif_neg ha] using hfb
    rw [hpre]
    exact (hA_closed.isClosedMap_subtype_val _ (hK.preimage fA.continuous)).union
      (hB_closed.isClosedMap_subtype_val _ (hK.preimage fB.continuous))
  exact ⟨Gfun, hG_cont⟩

/-- Stage 2 homotopy on `ClosedBall (p + 1)`: contracts the radial collar loop `γ(min 1 (2(1-‖x‖)))`
down to `γ(0) = y₀` while keeping `‖x‖ = 1` fixed at `y₀`. -/
private noncomputable def stage2Homotopy {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (γ : C(unitInterval, Y)) : C(unitInterval × ClosedBall (p + 1), Y) :=
  γ.comp ⟨fun q =>
    ⟨(1 - (q.1 : ℝ)) * min 1 (2 * (1 - ‖q.2.1‖)), by
      have hx0 : 0 ≤ ‖q.2.1‖ := norm_nonneg _
      have hx1 : ‖q.2.1‖ ≤ 1 := norm_le_one_closedBall' q.2
      have hm0 : 0 ≤ min 1 (2 * (1 - ‖q.2.1‖)) := le_min zero_le_one (by linarith)
      have hm1 : min 1 (2 * (1 - ‖q.2.1‖)) ≤ 1 := min_le_left _ _
      constructor
      · exact mul_nonneg (by linarith [q.1.2.2]) hm0
      · nlinarith [q.1.2.1, q.1.2.2]⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_const.min (continuous_const.mul
        (continuous_const.sub (continuous_subtype_val.comp continuous_snd).norm)))⟩

/-- Given a map `g : StdSimplex q → Y` (`q ≥ 1`) constant `y₀` on `stdSimplexBoundary q`
whose descent `f : Sphere q → Y` is freely nullhomotopic to `y₀`, constructs a rel-boundary
nullhomotopy `K : unitInterval × StdSimplex q → Y` from `g` to `const y₀`. -/
theorem relBdry_nullhomotopy_of_sphere_nullhomotopic {q : ℕ} (hq : 1 ≤ q)
    {Y : Type} [TopologicalSpace Y] (y₀ : Y)
    (g : C(StdSimplex q, Y))
    (hg_bdry : ∀ t ∈ stdSimplexBoundary q, g t = y₀)
    (f : C(Sphere q, Y))
    (hf_comp : f.comp (stdSimplexToSphere q) = g)
    (hnull : ContinuousMap.Homotopic f (ContinuousMap.const (Sphere q) y₀)) :
    ∃ K : C(unitInterval × StdSimplex q, Y),
      (∀ t, K (0, t) = g t) ∧
      (∀ t, K (1, t) = y₀) ∧
      (∀ r t, t ∈ stdSimplexBoundary q → K (r, t) = y₀) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨p, rfl⟩
  obtain ⟨H⟩ := hnull
  let F : C(unitInterval × ClosedBall (p + 1), Y) :=
    H.toContinuousMap.comp (ContinuousMap.prodMk ContinuousMap.fst
      ((stdSimplexToSphere (p + 1)).comp
        (((simplexBallHomeo p).symm : C(ClosedBall (p + 1), StdSimplex (p + 1))).comp ContinuousMap.snd)))
  let γ : C(unitInterval, Y) :=
    H.toContinuousMap.comp (ContinuousMap.prodMk (ContinuousMap.id unitInterval)
      (ContinuousMap.const unitInterval (sphereSouth (p + 1))))
  have hγ0 : γ 0 = y₀ := by
    change H (0, sphereSouth (p + 1)) = y₀
    rw [H.apply_zero]
    let t₀ : StdSimplex (p + 1) := faceMap (0 : Fin (p + 2))
      ⟨fun (i : Fin (p + 1)) => if i = 0 then (1 : NNReal) else 0, by
        change ∑ i : Fin (p + 1), (if i = 0 then (1 : NNReal) else 0) = 1
        simp⟩
    have ht : t₀ ∈ stdSimplexBoundary (p + 1) := faceMap_mem_boundary 0 _
    have hsouth := stdSimplexToSphere_boundary (p + 1) t₀ ht
    rw [← hsouth]
    have h1 := congrArg (fun m : C(StdSimplex (p + 1), Y) => m t₀) hf_comp
    exact h1.trans (hg_bdry t₀ ht)
  have hγ1 : γ 1 = y₀ := by
    change H (1, sphereSouth (p + 1)) = y₀
    exact H.apply_one _
  have hF_bdry : ∀ (r : unitInterval) (x : ClosedBall (p + 1)), ‖x.1‖ = 1 → F (r, x) = γ r := by
    intro r x hx
    have hbd : (simplexBallHomeo p).symm x ∈ stdSimplexBoundary (p + 1) := by
      have h1 : ‖(simplexBallHomeo p ((simplexBallHomeo p).symm x)).1‖ = 1 := by
        rw [(simplexBallHomeo p).apply_symm_apply]; exact hx
      obtain ⟨i, hi⟩ := (simplexBallHomeo_boundary_iff _).mp h1
      exact ⟨i, NNReal.coe_eq_zero.mp hi⟩
    change H (r, stdSimplexToSphere (p + 1) ((simplexBallHomeo p).symm x)) = H (r, sphereSouth (p + 1))
    rw [stdSimplexToSphere_boundary (p + 1) _ hbd]
  let G1 := stage1Homotopy y₀ F γ hF_bdry
  let G2 := stage2Homotopy (p := p) γ
  have hG1_zero : ∀ x : ClosedBall (p + 1), G1 (0, x) = g ((simplexBallHomeo p).symm x) := by
    intro x
    have hA : ((0 : unitInterval), x) ∈ { q : unitInterval × ClosedBall (p + 1) | ‖q.2.1‖ ≤ 1 - (q.1 : ℝ) / 2 } := by
      change ‖x.1‖ ≤ 1 - (0 : ℝ) / 2
      linarith [norm_le_one_closedBall' x]
    change (if h : _ then _ else _) = _
    rw [dif_pos hA]
    have harg : ∀ hmem, (⟨(1 / (1 - ((0 : unitInterval) : ℝ) / 2)) • x.1, hmem⟩ : ClosedBall (p + 1)) = x := fun _ => by
      apply Subtype.ext; change (1 / (1 - (0 : ℝ) / 2)) • x.1 = x.1; norm_num
    change F (0, ⟨(1 / (1 - ((0 : unitInterval) : ℝ) / 2)) • x.1, _⟩) = _
    rw [harg]
    change H (0, stdSimplexToSphere (p + 1) ((simplexBallHomeo p).symm x)) = _
    rw [H.apply_zero]
    exact congrArg (fun m : C(StdSimplex (p + 1), Y) => m ((simplexBallHomeo p).symm x)) hf_comp
  have hG1_one : ∀ x : ClosedBall (p + 1), G1 (1, x) = G2 (0, x) := by
    intro x
    by_cases hle : ‖x.1‖ ≤ 1 - ((1 : unitInterval) : ℝ) / 2
    · have hA : ((1 : unitInterval), x) ∈ { q : unitInterval × ClosedBall (p + 1) | ‖q.2.1‖ ≤ 1 - (q.1 : ℝ) / 2 } := hle
      change (if h : _ then _ else _) = _
      rw [dif_pos hA]
      have h1 : ∀ z : ClosedBall (p + 1), F (1, z) = y₀ := fun z =>
        H.apply_one (stdSimplexToSphere (p + 1) ((simplexBallHomeo p).symm z))
      have h2 : (1 - ((0 : unitInterval) : ℝ)) * min 1 (2 * (1 - ‖x.1‖)) = 1 := by
        change (1 - (0 : ℝ)) * min 1 (2 * (1 - ‖x.1‖)) = 1
        have : 1 ≤ 2 * (1 - ‖x.1‖) := by change ‖x.1‖ ≤ 1 - (1 : ℝ) / 2 at hle; linarith
        rw [min_eq_left this]; ring
      have harg : ∀ hmem, (⟨(1 - ((0 : unitInterval) : ℝ)) * min 1 (2 * (1 - ‖x.1‖)), hmem⟩ : unitInterval) = 1 :=
        fun _ => Subtype.ext h2
      change F (1, _) = γ ⟨(1 - ((0 : unitInterval) : ℝ)) * min 1 (2 * (1 - ‖x.1‖)), _⟩
      rw [h1, harg, hγ1]
    · have hA : ¬ (((1 : unitInterval), x) ∈ { q : unitInterval × ClosedBall (p + 1) | ‖q.2.1‖ ≤ 1 - (q.1 : ℝ) / 2 }) := hle
      change (if h : _ then _ else _) = _
      rw [dif_neg hA]
      have hlt : 2 * (1 - ‖x.1‖) ≤ 1 := by change ¬ (‖x.1‖ ≤ 1 - (1 : ℝ) / 2) at hle; linarith
      have harg : ∀ hmem1 hmem2, (⟨2 * (1 - ‖x.1‖), hmem1⟩ : unitInterval) =
          ⟨(1 - ((0 : unitInterval) : ℝ)) * min 1 (2 * (1 - ‖x.1‖)), hmem2⟩ := fun _ _ => by
        apply Subtype.ext
        change 2 * (1 - ‖x.1‖) = (1 - (0 : ℝ)) * min 1 (2 * (1 - ‖x.1‖))
        rw [min_eq_right hlt]; ring
      exact congrArg γ (harg _ _)
  have hG2_one : ∀ x : ClosedBall (p + 1), G2 (1, x) = y₀ := by
    intro x
    have harg : ∀ hmem, (⟨(1 - ((1 : unitInterval) : ℝ)) * min 1 (2 * (1 - ‖x.1‖)), hmem⟩ : unitInterval) = 0 := fun _ => by
      apply Subtype.ext; change (1 - (1 : ℝ)) * _ = 0; ring
    change γ ⟨(1 - ((1 : unitInterval) : ℝ)) * min 1 (2 * (1 - ‖x.1‖)), _⟩ = y₀
    rw [harg, hγ0]
  have hG1_bdry : ∀ (r : unitInterval) (x : ClosedBall (p + 1)), ‖x.1‖ = 1 → G1 (r, x) = y₀ := by
    intro r x hx
    by_cases hA : (r, x) ∈ { q : unitInterval × ClosedBall (p + 1) | ‖q.2.1‖ ≤ 1 - (q.1 : ℝ) / 2 }
    · have hr0 : r = 0 := by
        apply Subtype.ext
        change (r : ℝ) = 0
        change ‖x.1‖ ≤ 1 - (r : ℝ) / 2 at hA
        linarith [r.2.1]
      subst hr0
      rw [hG1_zero x]
      have hbd : (simplexBallHomeo p).symm x ∈ stdSimplexBoundary (p + 1) := by
        have h1 : ‖(simplexBallHomeo p ((simplexBallHomeo p).symm x)).1‖ = 1 := by
          rw [(simplexBallHomeo p).apply_symm_apply]; exact hx
        obtain ⟨i, hi⟩ := (simplexBallHomeo_boundary_iff _).mp h1
        exact ⟨i, NNReal.coe_eq_zero.mp hi⟩
      exact hg_bdry _ hbd
    · change (if h : _ then _ else _) = y₀
      rw [dif_neg hA]
      have harg : ∀ hmem, (⟨2 * (1 - ‖x.1‖), hmem⟩ : unitInterval) = 0 := fun _ => by
        apply Subtype.ext; change 2 * (1 - ‖x.1‖) = 0; rw [hx]; ring
      change γ ⟨2 * (1 - ‖x.1‖), _⟩ = y₀
      rw [harg, hγ0]
  have hG2_bdry : ∀ (r : unitInterval) (x : ClosedBall (p + 1)), ‖x.1‖ = 1 → G2 (r, x) = y₀ := by
    intro r x hx
    have harg : ∀ hmem, (⟨(1 - (r : ℝ)) * min 1 (2 * (1 - ‖x.1‖)), hmem⟩ : unitInterval) = 0 := fun _ => by
      apply Subtype.ext
      change (1 - (r : ℝ)) * min 1 (2 * (1 - ‖x.1‖)) = 0
      rw [hx]; norm_num
    change γ ⟨(1 - (r : ℝ)) * min 1 (2 * (1 - ‖x.1‖)), _⟩ = y₀
    rw [harg, hγ0]
  -- Concatenate `G1` on `[0, 1/2]` and `G2` on `[1/2, 1]`
  let C1 : Set (unitInterval × ClosedBall (p + 1)) := { q | (q.1 : ℝ) ≤ 1 / 2 }
  let C2 : Set (unitInterval × ClosedBall (p + 1)) := { q | 1 / 2 ≤ (q.1 : ℝ) }
  have hC1 : IsClosed C1 := isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
  have hC2 : IsClosed C2 := isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
  let p1 : C(C1, Y) :=
    G1.comp ⟨fun q => (⟨2 * (q.1.1 : ℝ), ⟨by linarith [q.1.1.2.1], by have hq2 : (q.1.1 : ℝ) ≤ 1 / 2 := q.2; linarith⟩⟩, q.1.2),
      Continuous.prod_mk
        (Continuous.subtype_mk (continuous_const.mul (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))) _)
        (continuous_snd.comp continuous_subtype_val)⟩
  let p2 : C(C2, Y) :=
    G2.comp ⟨fun q => (⟨2 * (q.1.1 : ℝ) - 1, ⟨by have hq2 : 1 / 2 ≤ (q.1.1 : ℝ) := q.2; linarith, by linarith [q.1.1.2.2]⟩⟩, q.1.2),
      Continuous.prod_mk
        (Continuous.subtype_mk ((continuous_const.mul (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).sub continuous_const) _)
        (continuous_snd.comp continuous_subtype_val)⟩
  let Gfun : unitInterval × ClosedBall (p + 1) → Y := fun q =>
    if hq : q ∈ C1 then p1 ⟨q, hq⟩ else p2 ⟨q, le_of_not_ge (show ¬ ((q.1 : ℝ) ≤ 1 / 2) from hq)⟩
  have hG_agree : ∀ q (h1 : q ∈ C1) (h2 : q ∈ C2), p1 ⟨q, h1⟩ = p2 ⟨q, h2⟩ := by
    intro q h1 h2
    have hhalf : (q.1 : ℝ) = 1 / 2 := le_antisymm h1 h2
    have ha1 : ∀ hmem, (⟨2 * (q.1 : ℝ), hmem⟩ : unitInterval) = 1 := fun _ => Subtype.ext (by change 2 * (q.1 : ℝ) = 1; linarith)
    have ha2 : ∀ hmem, (⟨2 * (q.1 : ℝ) - 1, hmem⟩ : unitInterval) = 0 := fun _ => Subtype.ext (by change 2 * (q.1 : ℝ) - 1 = 0; linarith)
    change G1 (⟨2 * (q.1 : ℝ), _⟩, q.2) = G2 (⟨2 * (q.1 : ℝ) - 1, _⟩, q.2)
    rw [ha1, ha2, hG1_one]
  have hG_cont : Continuous Gfun := by
    rw [continuous_iff_isClosed]
    intro S' hS'
    have hpre : Gfun ⁻¹' S' = (Subtype.val '' (p1 ⁻¹' S')) ∪ (Subtype.val '' (p2 ⁻¹' S')) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists]
      constructor
      · intro hq
        by_cases h1 : q ∈ C1
        · left; exact ⟨q, h1, by simpa [Gfun, dif_pos h1] using hq, rfl⟩
        · right; exact ⟨q, le_of_not_ge (show ¬ ((q.1 : ℝ) ≤ 1 / 2) from h1), by simpa [Gfun, dif_neg h1] using hq, rfl⟩
      · rintro (⟨q', h1, hp, rfl⟩ | ⟨q', h2, hp, rfl⟩)
        · simpa [Gfun, dif_pos h1] using hp
        · by_cases h1 : q' ∈ C1
          · simpa [Gfun, dif_pos h1, hG_agree q' h1 h2] using hp
          · simpa [Gfun, dif_neg h1] using hp
    rw [hpre]
    exact (hC1.isClosedMap_subtype_val _ (hS'.preimage p1.continuous)).union
      (hC2.isClosedMap_subtype_val _ (hS'.preimage p2.continuous))
  let G : C(unitInterval × ClosedBall (p + 1), Y) := ⟨Gfun, hG_cont⟩
  let K : C(unitInterval × StdSimplex (p + 1), Y) :=
    G.comp (ContinuousMap.prodMk ContinuousMap.fst
      ((simplexBallHomeo p : C(StdSimplex (p + 1), ClosedBall (p + 1))).comp ContinuousMap.snd))
  refine ⟨K, ?_, ?_, ?_⟩
  · intro t
    have h0 : ((0 : unitInterval), simplexBallHomeo p t) ∈ C1 := by
      change (0 : ℝ) ≤ 1 / 2; norm_num
    change Gfun (0, simplexBallHomeo p t) = g t
    simp only [Gfun, dif_pos h0, p1, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    have ha0 : ∀ hmem, (⟨2 * ((0 : unitInterval) : ℝ), hmem⟩ : unitInterval) = 0 := fun _ => by
      apply Subtype.ext; change 2 * (0 : ℝ) = 0; norm_num
    rw [ha0, hG1_zero, (simplexBallHomeo p).symm_apply_apply]
  · intro t
    have h1 : ¬ (((1 : unitInterval), simplexBallHomeo p t) ∈ C1) := by
      change ¬ ((1 : ℝ) ≤ 1 / 2); norm_num
    change Gfun (1, simplexBallHomeo p t) = y₀
    simp only [Gfun, dif_neg h1, p2, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    have ha1 : ∀ hmem, (⟨2 * ((1 : unitInterval) : ℝ) - 1, hmem⟩ : unitInterval) = 1 := fun _ => by
      apply Subtype.ext; change 2 * (1 : ℝ) - 1 = 1; norm_num
    rw [ha1, hG2_one]
  · intro r t ht
    rcases ht with ⟨i, hi⟩
    have hnorm : ‖(simplexBallHomeo p t).1‖ = 1 :=
      (simplexBallHomeo_boundary_iff t).mpr ⟨i, by exact_mod_cast hi⟩
    change Gfun (r, simplexBallHomeo p t) = y₀
    dsimp only [Gfun]
    split_ifs with h1
    · exact hG1_bdry _ _ hnorm
    · exact hG2_bdry _ _ hnorm

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.PointedNull
