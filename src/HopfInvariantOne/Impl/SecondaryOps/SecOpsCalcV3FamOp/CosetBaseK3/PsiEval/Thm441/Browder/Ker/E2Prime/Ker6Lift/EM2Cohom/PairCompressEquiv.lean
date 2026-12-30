import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.LoopBallLift
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.SimplexRetract
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.CylCompress
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.SimplexBall
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.Main

/-!
# Pair Compression and Cohomology Bijection from Ball Lifting

Proves:
- `cohomologyMap_bijective_of_mappingCyl_pairCompress`
- `pairCompress_of_hasBallLift`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.PairCompressEquiv

open scoped Classical
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.LoopBallLift

noncomputable section

/-- `cohomologyMap f q` is bijective whenever `(MappingCyl f, range cylInX)` satisfies `PairCompress`
up to `q + 1`. -/
theorem cohomologyMap_bijective_of_mappingCyl_pairCompress
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {N : ℕ} (hcomp : PairCompress (MappingCyl f) (Set.range (cylInX f)) N)
    (q : ℕ) (hq1 : 1 ≤ q) (hqN : q + 1 ≤ N) :
    Function.Bijective (cohomologyMap f q) := by
  refine ⟨cohomologyMap_injective_of_mappingCyl_pairCompress f hcomp q hq1 (by omega), ?_⟩
  haveI : Subsingleton (RelSingCohomology (MappingCyl f) (Set.range (cylInX f)) (q + 1)) :=
    subsingleton_relCohomology_of_pairCompress hcomp (q + 1) (by omega) hqN
  have hsurj_sub : Function.Surjective (cohomologyMap (subtypeIncl (Set.range (cylInX f))) q) := by
    intro y
    have hmem : y ∈ LinearMap.ker (connectingMap (MappingCyl f) (Set.range (cylInX f)) q) :=
      Subsingleton.elim _ 0
    rw [← range_pullback_eq_ker_connectingMap] at hmem
    exact hmem
  let eC : C(X, Set.range (cylInX f)) := ⟨cylInX_homeo f, (cylInX_homeo f).continuous⟩
  let eInv : C(Set.range (cylInX f), X) := ⟨(cylInX_homeo f).symm, (cylInX_homeo f).symm.continuous⟩
  have hsurj_homeo : Function.Surjective (cohomologyMap eC q) := fun a => by
    refine ⟨cohomologyMap eInv q a, ?_⟩
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
    have hcomp_id : eInv.comp eC = ContinuousMap.id X :=
      ContinuousMap.ext fun x => (cylInX_homeo f).symm_apply_apply x
    rw [hcomp_id, cohomologyMap_id, LinearMap.id_apply]
  have hsurj_inX : Function.Surjective (cohomologyMap (cylInX f) q) := by
    have hfac : cylInX f = (subtypeIncl (Set.range (cylInX f))).comp eC :=
      ContinuousMap.ext fun _ => rfl
    rw [hfac, cohomologyMap_comp]
    exact hsurj_homeo.comp hsurj_sub
  have hsurj_ret : Function.Surjective (cohomologyMap (cylRetract f) q) := fun a => by
    refine ⟨cohomologyMap (cylInY f) q a, ?_⟩
    obtain ⟨H⟩ := cylInY_comp_cylRetract_homotopic f
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
    have hhom := HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance H q
    rw [hhom, cohomologyMap_id, LinearMap.id_apply]
  rw [← cylRetract_comp_cylInX f, cohomologyMap_comp]
  exact hsurj_inX.comp hsurj_ret

/-- Build `PairCompress (MappingCyl f) (range cylInX) N` from `HasBallLift f k` for all `k`. -/
theorem pairCompress_of_hasBallLift {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace Y] (x₀ : X) (f : C(X, Y))
    (hlift : ∀ k, HasBallLift f k) (N : ℕ) :
    PairCompress (MappingCyl f) (Set.range (cylInX f)) N where
  compress_zero z := by
    obtain ⟨H⟩ := cylInY_comp_cylRetract_homotopic f
    obtain ⟨γ⟩ := PathConnectedSpace.joined (cylRetract f z) (f x₀)
    let α : unitInterval → MappingCyl f := fun t =>
      if (t : ℝ) ≤ 1 / 3 then H (clamp01 (1 - 3 * (t : ℝ)), z)
      else if (t : ℝ) ≤ 2 / 3 then cylInY f (γ (clamp01 (3 * (t : ℝ) - 1)))
      else Quot.mk (CylRel f) (Sum.inl (x₀, clamp01 (3 - 3 * (t : ℝ))))
    have hα_cont : Continuous α := by
      have hc23 : Continuous (fun t : unitInterval =>
          if (t : ℝ) ≤ 2 / 3 then cylInY f (γ (clamp01 (3 * (t : ℝ) - 1)))
          else Quot.mk (CylRel f) (Sum.inl (x₀, clamp01 (3 - 3 * (t : ℝ))))) := by
        refine Continuous.if_le
          ((cylInY f).continuous.comp (γ.continuous.comp (continuous_clamp01.comp
            ((continuous_const.mul continuous_subtype_val).sub continuous_const))))
          (continuous_quot_mk.comp (continuous_inl.comp (continuous_const.prod_mk
            (continuous_clamp01.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val))))))
          continuous_subtype_val continuous_const fun t ht => ?_
        rw [show 3 * (t : ℝ) - 1 = 1 by linarith, clamp01_one le_rfl, γ.target,
          show 3 - 3 * (t : ℝ) = 1 by linarith, clamp01_one le_rfl]
        exact (Quot.sound (CylRel.glue x₀)).symm
      refine Continuous.if_le
        (H.continuous.comp ((continuous_clamp01.comp
          (continuous_const.sub (continuous_const.mul continuous_subtype_val))).prod_mk continuous_const))
        hc23 continuous_subtype_val continuous_const fun t ht => ?_
      rw [if_pos (by linarith), show 1 - 3 * (t : ℝ) = 0 by linarith, clamp01_zero le_rfl, H.apply_zero,
        show 3 * (t : ℝ) - 1 = 0 by linarith, clamp01_zero le_rfl, γ.source]; rfl
    refine ⟨⟨α, hα_cont⟩, ?_, ⟨x₀, ?_⟩⟩
    · change α 0 = z; dsimp only [α]
      rw [if_pos (by norm_num), Set.Icc.coe_zero, show 1 - 3 * (0 : ℝ) = 1 by norm_num,
        clamp01_one le_rfl, H.apply_one]; rfl
    · change cylInX f x₀ = α 1; dsimp only [α]
      rw [if_neg (by norm_num), if_neg (by norm_num), Set.Icc.coe_one,
        show 3 - 3 * (1 : ℝ) = 0 by norm_num, clamp01_zero le_rfl]; rfl
  compress_succ k _ σ hbd := by
    let e := simplexBallHomeo k
    let σB : C(ClosedBall (k + 1), MappingCyl f) := σ.comp ⟨e.symm, e.symm.continuous⟩
    have hbdB : ∀ w : ClosedBall (k + 1), ‖w.1‖ = 1 → σB w ∈ Set.range (cylInX f) := fun w hw => by
      have hiff := simplexBallHomeo_boundary_iff (e.symm w)
      rw [e.apply_symm_apply w] at hiff
      obtain ⟨i, hi⟩ := hiff.mp hw
      exact hbd (e.symm w) ⟨i, by exact_mod_cast hi⟩
    let gS : C(Sphere k, X) :=
      ⟨fun x => (cylInX_homeo f).symm ⟨σB ⟨x.1, by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_of_eq (by rw [← dist_zero_right, ← Metric.mem_sphere]; exact x.2)⟩,
        hbdB _ (by rw [← dist_zero_right, ← Metric.mem_sphere]; exact x.2)⟩,
        (cylInX_homeo f).symm.continuous.comp (Continuous.subtype_mk
          (σB.continuous.comp (Continuous.subtype_mk continuous_subtype_val (fun x => by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact le_of_eq (by rw [← dist_zero_right, ← Metric.mem_sphere]; exact x.2)))) _)⟩
    have hgS_eq : ∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
        σB w = cylInX f (gS ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩) := fun w hw => by
      have h1 := (cylInX_homeo f).apply_symm_apply ⟨σB w, hbdB w hw⟩
      exact (congrArg Subtype.val h1).symm
    let D₁ : C(ClosedBall (k + 1), Y) := (cylRetract f).comp σB
    obtain ⟨β, K, hβ, hK0, hK1, hKbd⟩ := hlift k D₁ gS (fun w hw => by
      change cylRetract f (σB w) = _; rw [hgS_eq w hw]; rfl)
    have hβ' : ∀ w, ‖w.1‖ = 1 → σB w = cylInX f (β w) := fun w hw => by
      rw [hgS_eq w hw, hβ w hw]
    obtain ⟨G, hG0, hG1, hGbd⟩ := mappingCyl_rel_boundary_compress f σB β hβ' K hK0 hK1 hKbd
    refine ⟨G.comp ⟨fun p => (p.1, e p.2), continuous_fst.prod_mk (e.continuous.comp continuous_snd)⟩,
      fun u => by change G (0, e u) = σ u; rw [hG0 (e u)]; exact congrArg σ (e.symm_apply_apply u),
      fun u => hG1 (e u),
      fun t u hu => by
        have hw : ‖(e u).1‖ = 1 := by
          rw [simplexBallHomeo_boundary_iff]; obtain ⟨i, hi⟩ := hu; exact ⟨i, by exact_mod_cast hi⟩
        change G (t, e u) = σ u
        rw [hGbd t (e u) hw]; exact congrArg σ (e.symm_apply_apply u)⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.PairCompressEquiv
