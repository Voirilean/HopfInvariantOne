import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.BallCube

/-!
# Based Deformation and Path-Space Lifting for Maps `S^{n+1} → emSpace (n+1)`

Deforms any map `f : S^{n+1} → emSpace (n+1)` to a based map sending `southPole n` to
`emBasePt (n + 1)` and lifts `f' ∘ sphereCollapse n : D^{n+1} → emSpace (n+1)` across
`|pathProj n|` with boundary landing in the fiber `emSpace n`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.DegModTwo

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SerreLift
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.BallCube

lemma based_deform (n : ℕ) (f : C(Sphere (n + 1), emSpace (n + 1))) :
    ∃ f' : C(Sphere (n + 1), emSpace (n + 1)),
      ContinuousMap.Homotopic f f' ∧ f' (southPole n) = emBasePt (n + 1) := by
  haveI : PathConnectedSpace (emSpace (n + 1)) := emSpacePathConn (n + 1) (Nat.succ_pos n)
  haveI : CompactSpace (ClosedBall (n + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  obtain ⟨γ⟩ := PathConnectedSpace.joined (f (southPole n)) (emBasePt (n + 1))
  let clamp2 : C(ClosedBall (n + 1), ClosedBall (n + 1)) :=
    ⟨fun w => radialClamp 2 (by norm_num) w, by
      refine Continuous.subtype_mk ?_ _
      have hden : Continuous (fun w : ClosedBall (n + 1) => max (1 : ℝ) (2 * ‖w.1‖)) :=
        continuous_const.max (continuous_const.mul continuous_subtype_val.norm)
      have hne : ∀ w : ClosedBall (n + 1), max (1 : ℝ) (2 * ‖w.1‖) ≠ 0 :=
        fun w => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
      exact (continuous_const.div hden hne).smul continuous_subtype_val⟩
  let A : Set (unitInterval × ClosedBall (n + 1)) := { p | ‖p.2.1‖ ≤ (1 : ℝ) / 2 }
  let B : Set (unitInterval × ClosedBall (n + 1)) := { p | (1 : ℝ) / 2 ≤ ‖p.2.1‖ }
  have hA_closed : IsClosed A :=
    isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const
  have hB_closed : IsClosed B :=
    isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd).norm
  have hAB_univ : A ∪ B = Set.univ := by
    ext p; simp only [A, B, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact le_total ‖p.2.1‖ (1 / 2)
  let fA : C(A, emSpace (n + 1)) :=
    ⟨fun p => f (sphereCollapse n (clamp2 p.1.2)),
      f.continuous.comp ((sphereCollapse n).continuous.comp
        (clamp2.continuous.comp (continuous_snd.comp continuous_subtype_val)))⟩
  let sParam : C(B, unitInterval) :=
    ⟨fun p => ⟨(p.1.1 : ℝ) * (2 * ‖p.1.2.1‖ - 1), by
      have hs0 : (0 : ℝ) ≤ p.1.1 := p.1.1.2.1
      have hw1 : (1 : ℝ) / 2 ≤ ‖p.1.2.1‖ := p.2
      nlinarith, by
      have hs0 : (0 : ℝ) ≤ p.1.1 := p.1.1.2.1
      have hs1 : (p.1.1 : ℝ) ≤ 1 := p.1.1.2.2
      have hw1 : (1 : ℝ) / 2 ≤ ‖p.1.2.1‖ := p.2
      have hw2 : ‖p.1.2.1‖ ≤ 1 := closedBall_norm_le p.1.2
      nlinarith⟩,
      Continuous.subtype_mk
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul
          ((continuous_const.mul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).norm).sub
            continuous_const)) _⟩
  let fB : C(B, emSpace (n + 1)) :=
    ⟨fun p => γ (sParam p), γ.continuous.comp sParam.continuous⟩
  have hagree : ∀ p (hpA : p ∈ A) (hpB : p ∈ B), fA ⟨p, hpA⟩ = fB ⟨p, hpB⟩ := by
    intro p hpA hpB
    have hnorm : ‖p.2.1‖ = (1 : ℝ) / 2 := le_antisymm hpA hpB
    have hs0 : sParam ⟨p, hpB⟩ = 0 := by
      apply Subtype.ext
      change (p.1 : ℝ) * (2 * ‖p.2.1‖ - 1) = 0
      rw [hnorm]; ring
    have hcl_norm : ‖(clamp2 p.2).1‖ = 1 :=
      norm_radialClamp_eq_one (by norm_num) p.2 (by rw [hnorm]; norm_num)
    change f (sphereCollapse n (clamp2 p.2)) = γ (sParam ⟨p, hpB⟩)
    rw [sphereCollapse_of_norm_eq_one n _ hcl_norm, hs0, γ.source]
  obtain ⟨Hp, hHpA, hHpB⟩ := continuous_paste_closed hA_closed hB_closed fA fB hagree
  let Hball : C(unitInterval × ClosedBall (n + 1), emSpace (n + 1)) :=
    ⟨fun p => Hp ⟨p, hAB_univ.symm ▸ Set.mem_univ p⟩,
      Hp.continuous.comp (Continuous.subtype_mk continuous_id _)⟩
  have hHball_bdry : ∀ (s : unitInterval) (w : ClosedBall (n + 1)), ‖w.1‖ = 1 →
      Hball (s, w) = γ s := by
    intro s w hw
    have hB : (s, w) ∈ B := by change (1 : ℝ) / 2 ≤ ‖w.1‖; rw [hw]; norm_num
    have hEq : Hball (s, w) = fB ⟨(s, w), hB⟩ := hHpB (s, w) hB
    rw [hEq]
    have hsp : sParam ⟨(s, w), hB⟩ = s := by
      apply Subtype.ext; change (s : ℝ) * (2 * ‖w.1‖ - 1) = (s : ℝ); rw [hw]; ring
    change γ (sParam ⟨(s, w), hB⟩) = γ s
    rw [hsp]
  have hHball_zero : ∀ w : ClosedBall (n + 1),
      Hball (0, w) = f (sphereCollapse n (clamp2 w)) := by
    intro w
    by_cases hA : ((0 : unitInterval), w) ∈ A
    · exact hHpA (0, w) hA
    · have hB : ((0 : unitInterval), w) ∈ B := by
        change (1 : ℝ) / 2 ≤ ‖w.1‖
        have : ¬ ‖w.1‖ ≤ (1 : ℝ) / 2 := hA
        linarith
      have hEq : Hball (0, w) = fB ⟨(0, w), hB⟩ := hHpB (0, w) hB
      rw [hEq]
      have hsp : sParam ⟨(0, w), hB⟩ = 0 := by
        apply Subtype.ext; change ((0 : unitInterval) : ℝ) * (2 * ‖w.1‖ - 1) = 0; simp
      change γ (sParam ⟨(0, w), hB⟩) = f (sphereCollapse n (clamp2 w))
      rw [hsp, γ.source]
      have hge : 1 ≤ 2 * ‖w.1‖ := by change (1 : ℝ) / 2 ≤ ‖w.1‖ at hB; linarith
      have hcl_norm : ‖(clamp2 w).1‖ = 1 := norm_radialClamp_eq_one (by norm_num) w hge
      rw [sphereCollapse_of_norm_eq_one n (clamp2 w) hcl_norm]
  let Hfun : unitInterval × Sphere (n + 1) → emSpace (n + 1) :=
    fun p => Hball (p.1, Classical.choose (sphereCollapse_surjective n p.2))
  have hH_comp : ∀ (s : unitInterval) (w : ClosedBall (n + 1)),
      Hfun (s, sphereCollapse n w) = Hball (s, w) := by
    intro s w
    have hspec := Classical.choose_spec (sphereCollapse_surjective n (sphereCollapse n w))
    rcases (sphereCollapse_eq_iff n _ w).mp hspec with heq | ⟨h1, h2⟩
    · exact congrArg (fun x => Hball (s, x)) heq
    · dsimp only [Hfun]; rw [hHball_bdry s _ h1, hHball_bdry s w h2]
  have hquot_prod : Topology.IsQuotientMap
      (fun p : unitInterval × ClosedBall (n + 1) => (p.1, sphereCollapse n p.2)) := by
    have hq := isQuotientMap_prod_map_id (Z := unitInterval)
      (sphereCollapse n) (sphereCollapse n).continuous (sphereCollapse_surjective n)
    have hswap1 : Topology.IsQuotientMap
        (Prod.swap : unitInterval × ClosedBall (n + 1) → ClosedBall (n + 1) × unitInterval) :=
      (Homeomorph.prodComm unitInterval (ClosedBall (n + 1))).isQuotientMap
    have hswap2 : Topology.IsQuotientMap
        (Prod.swap : Sphere (n + 1) × unitInterval → unitInterval × Sphere (n + 1)) :=
      (Homeomorph.prodComm (Sphere (n + 1)) unitInterval).isQuotientMap
    exact hswap2.comp (hq.comp hswap1)
  have hH_cont : Continuous Hfun := by
    rw [hquot_prod.continuous_iff]
    exact Hball.continuous.congr fun p => (hH_comp p.1 p.2).symm
  let Hbar : C(unitInterval × Sphere (n + 1), emSpace (n + 1)) := ⟨Hfun, hH_cont⟩
  let f' : C(Sphere (n + 1), emSpace (n + 1)) :=
    ⟨fun y => Hbar (1, y), Hbar.continuous.comp (continuous_const.prod_mk continuous_id)⟩
  obtain ⟨r, hr_eq, hr_hom⟩ := exists_reparamMap_homotopic_id n
  have hf'_south : f' (southPole n) = emBasePt (n + 1) := by
    let w0 : ClosedBall (n + 1) :=
      ⟨EuclideanSpace.single (0 : Fin (n + 1)) 1, by simp [Metric.mem_closedBall]⟩
    have hw0 : ‖w0.1‖ = 1 := by simp [w0]
    have hs : sphereCollapse n w0 = southPole n := sphereCollapse_of_norm_eq_one n w0 hw0
    change Hfun (1, southPole n) = emBasePt (n + 1)
    rw [← hs, hH_comp 1 w0, hHball_bdry 1 w0 hw0, γ.target]
  have hfr_f' : ContinuousMap.Homotopic (f.comp r) f' := by
    refine ⟨⟨Hbar, fun y => ?_, fun _ => rfl⟩⟩
    obtain ⟨w, rfl⟩ := sphereCollapse_surjective n y
    change Hfun (0, sphereCollapse n w) = f (r (sphereCollapse n w))
    rw [hH_comp 0 w, hHball_zero w, hr_eq w]
    rfl
  have hf_fr : ContinuousMap.Homotopic (f.comp r) f := by
    obtain ⟨Hr⟩ := hr_hom
    exact ⟨⟨⟨fun p => f (Hr p), f.continuous.comp Hr.continuous⟩,
      fun y => congrArg f (Hr.map_zero_left y),
      fun y => congrArg f (Hr.map_one_left y)⟩⟩
  exact ⟨f', hf_fr.symm.trans hfr_f', hf'_south⟩

lemma lift_based_map (n : ℕ) (f : C(Sphere (n + 1), emSpace (n + 1)))
    (hf_south : f (southPole n) = emBasePt (n + 1)) :
    ∃ (g : C(ClosedBall (n + 1), GeomReal (pathEM n))) (h : C(Sphere n, emSpace n)),
      (∀ w : ClosedBall (n + 1), geomRealMap (pathProj n) (g w) = f (sphereCollapse n w)) ∧
      (∀ u : Sphere n, g (sphereToClosedBall n u) = geomRealMap (fiberIncl n) (h u)) ∧
      h ⟨EuclideanSpace.single (0 : Fin (n + 1)) 1, by simp⟩ = emBasePt n := by
  classical
  haveI : CompactSpace (ClosedBall (n + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  let fComp : C(ClosedBall (n + 1), emSpace (n + 1)) := f.comp (sphereCollapse n)
  obtain ⟨K, hK⟩ := geomReal_compact_subset_skSet (emSimpSet (n + 1)) (fComp '' Set.univ)
    (isCompact_univ.image fComp.continuous)
  let fSk : C(ClosedBall (n + 1), skSet (emSimpSet (n + 1)) K) :=
    ⟨fun w => ⟨fComp w, hK ⟨w, Set.mem_univ w, rfl⟩⟩, fComp.continuous.subtype_mk _⟩
  obtain ⟨g0, hg0⟩ := lift_ball_sk n K (n + 1) fSk
  let u₀ : Sphere n := ⟨EuclideanSpace.single (0 : Fin (n + 1)) 1, by simp⟩
  let e₀ : GeomReal (pathEM n) := g0 (sphereToClosedBall n u₀)
  obtain ⟨L₀, hL₀_sub⟩ := geomReal_compact_subset_skSet (pathEM n) {e₀} isCompact_singleton
  have hL₀ : e₀ ∈ skSet (pathEM n) L₀ := hL₀_sub (Set.mem_singleton e₀)
  have he₀_proj : geomRealMap (pathProj n) e₀ = emBasePt (n + 1) := by
    dsimp only [e₀]
    rw [hg0 (sphereToClosedBall n u₀)]
    change f (sphereCollapse n (sphereToClosedBall n u₀)) = emBasePt (n + 1)
    have hu0 : ‖(sphereToClosedBall n u₀).1‖ = 1 := by
      have h := Metric.mem_sphere.mp u₀.2; rwa [dist_zero_right] at h
    rw [sphereCollapse_of_norm_eq_one n _ hu0, hf_south]
  let g : C(ClosedBall (n + 1), GeomReal (pathEM n)) :=
    ⟨fun w => pathAddSk n L₀ (⟨e₀, hL₀⟩, g0 w),
      (pathAddSk n L₀).continuous.comp (continuous_const.prod_mk g0.continuous)⟩
  have hg_proj : ∀ w : ClosedBall (n + 1), geomRealMap (pathProj n) (g w) = f (sphereCollapse n w) := by
    intro w
    change geomRealMap (pathProj n) (pathAddFun n e₀ (g0 w)) = _
    rw [pathProj_pathAddFun_fiber n e₀ (g0 w) he₀_proj, hg0 w]
    rfl
  have hfib_mem : ∀ u : Sphere n,
      g (sphereToClosedBall n u) ∈ Set.range (geomRealMap (fiberIncl n)) := by
    intro u
    rw [mem_range_fiberIncl_iff, hg_proj]
    have hu : ‖(sphereToClosedBall n u).1‖ = 1 := by
      have h := Metric.mem_sphere.mp u.2; rwa [dist_zero_right] at h
    rw [sphereCollapse_of_norm_eq_one n _ hu, hf_south]
  let hFun : Sphere n → emSpace n := fun u => Classical.choose (hfib_mem u)
  have hh_spec : ∀ u : Sphere n,
      geomRealMap (fiberIncl n) (hFun u) = g (sphereToClosedBall n u) :=
    fun u => Classical.choose_spec (hfib_mem u)
  have hh_cont : Continuous hFun := by
    rw [(isClosedEmbedding_fiberIncl n).isInducing.continuous_iff]
    exact (g.continuous.comp (sphereToClosedBall n).continuous).congr fun u => (hh_spec u).symm
  have hh_u0 : hFun u₀ = emBasePt n := by
    apply (isClosedEmbedding_fiberIncl n).injective
    rw [hh_spec u₀]
    change pathAddFun n e₀ e₀ = geomRealMap (fiberIncl n) (emBasePt n)
    rw [pathAddFun_self]
    rfl
  exact ⟨g, ⟨hFun, hh_cont⟩, hg_proj, fun u => (hh_spec u).symm, hh_u0⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.DegModTwo
