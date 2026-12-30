import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.CylHomeo

/-!
# Relative Ball Lifting for Loop Maps

Defines `HasBallLift f k` and proves that it is preserved under post-composition by homeomorphisms
and shifted down by 1 under `loopMap`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.LoopBallLift

open scoped Classical
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.CylHomeo

noncomputable section

/-- Relative ball lifting property for a continuous map `f : C(X, Y)` in dimension `k`. -/
def HasBallLift {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (k : ℕ) : Prop :=
  ∀ (D₁ : C(ClosedBall (k + 1), Y)) (g : C(Sphere k, X)),
    (∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
      D₁ w = f (g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩)) →
    ∃ (β : C(ClosedBall (k + 1), X)) (K : C(unitInterval × ClosedBall (k + 1), Y)),
      (∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
        β w = g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩) ∧
      (∀ w, K (0, w) = D₁ w) ∧
      (∀ w, K (1, w) = f (β w)) ∧
      (∀ s w, ‖w.1‖ = 1 → K (s, w) = f (β w))

lemma hasBallLift_postcomp_homeo {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (e : Y ≃ₜ Z) (k : ℕ) (hf : HasBallLift f k) :
    HasBallLift ((⟨e, e.continuous⟩ : C(Y, Z)).comp f) k := by
  intro D₁ g hbd
  obtain ⟨β, K, hβ, hK0, hK1, hKbd⟩ := hf ((⟨e.symm, e.symm.continuous⟩ : C(Z, Y)).comp D₁) g
    (fun w hw => by
      change e.symm (D₁ w) = f (g _); rw [hbd w hw]; exact e.symm_apply_apply _)
  refine ⟨β, (⟨e, e.continuous⟩ : C(Y, Z)).comp K, hβ,
    fun w => by change e (K (0, w)) = D₁ w; rw [hK0 w]; exact e.apply_symm_apply _,
    fun w => by change e (K (1, w)) = e (f (β w)); rw [hK1 w],
    fun s w hw => by change e (K (s, w)) = e (f (β w)); rw [hKbd s w hw]⟩

/-- If `f : C(X, Y)` has relative ball lifting in dimension `k + 1`, then `loopMap f x₀` has
relative ball lifting in dimension `k`. -/
theorem loopMap_hasBallLift {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x₀ : X) (k : ℕ) (hf : HasBallLift f (k + 1)) :
    HasBallLift (loopMap f x₀) k := by
  intro D₁ g hbd
  let e := cylBallHomeo k
  let D₁' : C(ClosedBall (k + 2), Y) :=
    ⟨fun z => (D₁ (e.symm z).1).1 (e.symm z).2,
     continuous_eval.comp
       ((continuous_subtype_val.comp (D₁.continuous.comp (continuous_fst.comp e.symm.continuous))).prod_mk
         (continuous_snd.comp e.symm.continuous))⟩
  let g'fun : Sphere (k + 1) → X := fun u =>
    let p := e.symm ⟨u.1, Metric.sphere_subset_closedBall u.2⟩
    if hw : ‖p.1.1‖ = 1 then
      (g ⟨p.1.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩).1 p.2
    else x₀
  have hg'_cont : Continuous g'fun := by
    let A : Set (Sphere (k + 1)) := {u | ‖(e.symm ⟨u.1, Metric.sphere_subset_closedBall u.2⟩).1.1‖ = 1}
    let B : Set (Sphere (k + 1)) := {u | (e.symm ⟨u.1, Metric.sphere_subset_closedBall u.2⟩).2 = 0 ∨
      (e.symm ⟨u.1, Metric.sphere_subset_closedBall u.2⟩).2 = 1}
    have hA_cl : IsClosed A := isClosed_eq
      (continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp
        (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))))) continuous_const
    have hB_cl : IsClosed B := (isClosed_eq (continuous_snd.comp (e.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))) continuous_const).union
      (isClosed_eq (continuous_snd.comp (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))) continuous_const)
    have hAB : A ∪ B = Set.univ := by
      ext u; simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, Set.mem_setOf_eq]
      have h1 : ‖(e (e.symm ⟨u.1, Metric.sphere_subset_closedBall u.2⟩)).1‖ = 1 := by
        rw [e.apply_symm_apply]; have hu := u.2; rw [Metric.mem_sphere, dist_zero_right] at hu; exact hu
      exact (norm_cylBallHomeo_eq_one_iff _ _).mp h1
    have hA_cont : ContinuousOn g'fun A := by
      rw [continuousOn_iff_continuous_restrict]
      have heq : A.restrict g'fun = fun u : A =>
          (g ⟨(e.symm ⟨u.1.1, Metric.sphere_subset_closedBall u.1.2⟩).1.1,
            by rw [Metric.mem_sphere, dist_zero_right]; exact u.2⟩).1
            (e.symm ⟨u.1.1, Metric.sphere_subset_closedBall u.1.2⟩).2 := by
        ext u; simp only [Set.restrict_apply, g'fun]; exact dif_pos u.2
      rw [heq]
      exact continuous_eval.comp
        ((continuous_subtype_val.comp (g.continuous.comp (Continuous.subtype_mk
          (continuous_subtype_val.comp (continuous_fst.comp (e.symm.continuous.comp
            (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)))) _))).prod_mk
          (continuous_snd.comp (e.symm.continuous.comp
            (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))))
    have hB_cont : ContinuousOn g'fun B := by
      have heq : Set.EqOn g'fun (fun _ => x₀) B := fun u hu => by
        dsimp only [g'fun]; split_ifs with hw
        · rcases hu with h0 | h1
          · rw [h0]; exact (g _).2.1
          · rw [h1]; exact (g _).2.2
        · rfl
      exact continuousOn_const.congr heq
    rw [continuous_iff_isClosed]
    intro s hs
    have hpre : g'fun ⁻¹' s = (A ∩ g'fun ⁻¹' s) ∪ (B ∩ g'fun ⁻¹' s) := by
      rw [← Set.union_inter_distrib_right, hAB, Set.univ_inter]
    rw [hpre]
    exact (hA_cont.preimage_isClosed_of_isClosed hA_cl hs).union
      (hB_cont.preimage_isClosed_of_isClosed hB_cl hs)
  let g' : C(Sphere (k + 1), X) := ⟨g'fun, hg'_cont⟩
  have hbd' : ∀ (z : ClosedBall (k + 2)) (hz : ‖z.1‖ = 1),
      D₁' z = f (g' ⟨z.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hz⟩) := by
    intro z hz
    change (D₁ (e.symm z).1).1 (e.symm z).2 = f (g'fun _)
    dsimp only [g'fun]
    split_ifs with hw
    · have h := hbd (e.symm z).1 hw
      exact congrArg (fun γ => γ.1 (e.symm z).2) h
    · have h1 : ‖(e (e.symm z)).1‖ = 1 := by rw [e.apply_symm_apply]; exact hz
      rcases (norm_cylBallHomeo_eq_one_iff (e.symm z).1 (e.symm z).2).mp h1 with h' | h0 | h1'
      · exact absurd h' hw
      · rw [h0]; exact (D₁ _).2.1
      · rw [h1']; exact (D₁ _).2.2
  obtain ⟨β', K', hβ', hK'0, hK'1, hK'bd⟩ := hf D₁' g' hbd'
  have hβ'_end : ∀ (w : ClosedBall (k + 1)) (t : unitInterval), (t = 0 ∨ t = 1) → β' (e (w, t)) = x₀ := by
    intro w t ht
    have hz : ‖(e (w, t)).1‖ = 1 := (norm_cylBallHomeo_eq_one_iff w t).mpr (Or.inr ht)
    rw [hβ' (e (w, t)) hz]
    change g'fun ⟨(e (w, t)).1, _⟩ = x₀
    dsimp only [g'fun]
    have hsym : e.symm ⟨(e (w, t)).1, Metric.sphere_subset_closedBall (by rw [Metric.mem_sphere, dist_zero_right]; exact hz)⟩ = (w, t) := e.symm_apply_apply (w, t)
    simp only [hsym]
    split_ifs with hw
    · rcases ht with rfl | rfl
      · exact (g _).2.1
      · exact (g _).2.2
    · rfl
  let β : C(ClosedBall (k + 1), LoopSpace X x₀) :=
    ⟨fun w => ⟨⟨fun t => β' (e (w, t)), β'.continuous.comp (e.continuous.comp (continuous_const.prod_mk continuous_id))⟩,
      hβ'_end w 0 (Or.inl rfl), hβ'_end w 1 (Or.inr rfl)⟩,
     continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry
       (fun w => ⟨fun t => β' (e (w, t)), β'.continuous.comp (e.continuous.comp (continuous_const.prod_mk continuous_id))⟩)
       (β'.continuous.comp e.continuous))⟩
  let K : C(unitInterval × ClosedBall (k + 1), LoopSpace Y (f x₀)) :=
    ⟨fun sw =>
      ⟨⟨fun t => K' (sw.1, e (sw.2, t)),
        K'.continuous.comp (continuous_const.prod_mk (e.continuous.comp (continuous_const.prod_mk continuous_id)))⟩,
       by
         change K' (sw.1, e (sw.2, 0)) = f x₀
         have hz : ‖(e (sw.2, 0)).1‖ = 1 := (norm_cylBallHomeo_eq_one_iff sw.2 0).mpr (Or.inr (Or.inl rfl))
         rw [hK'bd sw.1 (e (sw.2, 0)) hz, hβ'_end sw.2 0 (Or.inl rfl)],
       by
         change K' (sw.1, e (sw.2, 1)) = f x₀
         have hz : ‖(e (sw.2, 1)).1‖ = 1 := (norm_cylBallHomeo_eq_one_iff sw.2 1).mpr (Or.inr (Or.inr rfl))
         rw [hK'bd sw.1 (e (sw.2, 1)) hz, hβ'_end sw.2 1 (Or.inr rfl)]⟩,
     continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry
       (fun sw : unitInterval × ClosedBall (k + 1) => ⟨fun t => K' (sw.1, e (sw.2, t)),
         K'.continuous.comp (continuous_const.prod_mk (e.continuous.comp (continuous_const.prod_mk continuous_id)))⟩)
       (K'.continuous.comp ((continuous_fst.comp continuous_fst).prod_mk
         (e.continuous.comp ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)))))⟩
  refine ⟨β, K, ?_, ?_, ?_, ?_⟩
  · intro w hw
    apply Subtype.ext; ext t
    change β' (e (w, t)) = (g _).1 t
    have hz : ‖(e (w, t)).1‖ = 1 := (norm_cylBallHomeo_eq_one_iff w t).mpr (Or.inl hw)
    rw [hβ' (e (w, t)) hz]
    change g'fun ⟨(e (w, t)).1, _⟩ = _
    dsimp only [g'fun]
    have hsym : e.symm ⟨(e (w, t)).1, Metric.sphere_subset_closedBall (by rw [Metric.mem_sphere, dist_zero_right]; exact hz)⟩ = (w, t) := e.symm_apply_apply (w, t)
    simp only [hsym, dif_pos hw]
  · intro w; apply Subtype.ext; ext t
    change K' (0, e (w, t)) = (D₁ w).1 t
    rw [hK'0 (e (w, t))]
    change (D₁ (e.symm (e (w, t))).1).1 (e.symm (e (w, t))).2 = (D₁ w).1 t
    rw [e.symm_apply_apply]
  · intro w; apply Subtype.ext; ext t
    exact hK'1 (e (w, t))
  · intro s w hw; apply Subtype.ext; ext t
    exact hK'bd s (e (w, t)) ((norm_cylBallHomeo_eq_one_iff w t).mpr (Or.inl hw))

/-- If every map `S^{k+1} → X` extends to `D^{k+2} → X`, then every map `S^k → Ω(X, x₀)`
extends to `D^{k+1} → Ω(X, x₀)`. -/
theorem loopSpace_sphere_ball_extend {X : Type} [TopologicalSpace X] (x₀ : X) (k : ℕ)
    (hext : ∀ g : C(Sphere (k + 1), X), ∃ β : C(ClosedBall (k + 2), X),
      ∀ (w : ClosedBall (k + 2)) (hw : ‖w.1‖ = 1),
        β w = g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩)
    (f : C(Sphere k, LoopSpace X x₀)) :
    ∃ D : C(ClosedBall (k + 1), LoopSpace X x₀),
      ∀ (x : Sphere k), D ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = f x := by
  let e := cylBallHomeo k
  let gfun : Sphere (k + 1) → X := fun u =>
    let p := e.symm ⟨u.1, Metric.sphere_subset_closedBall u.2⟩
    if hw : ‖p.1.1‖ = 1 then
      (f ⟨p.1.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩).1 p.2
    else x₀
  have hg_cont : Continuous gfun := by
    let A : Set (Sphere (k + 1)) := {u | ‖(e.symm ⟨u.1, Metric.sphere_subset_closedBall u.2⟩).1.1‖ = 1}
    let B : Set (Sphere (k + 1)) := {u | (e.symm ⟨u.1, Metric.sphere_subset_closedBall u.2⟩).2 = 0 ∨
      (e.symm ⟨u.1, Metric.sphere_subset_closedBall u.2⟩).2 = 1}
    have hA_cl : IsClosed A := isClosed_eq
      (continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp
        (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))))) continuous_const
    have hB_cl : IsClosed B := (isClosed_eq (continuous_snd.comp (e.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))) continuous_const).union
      (isClosed_eq (continuous_snd.comp (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))) continuous_const)
    have hAB : A ∪ B = Set.univ := by
      ext u; simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, Set.mem_setOf_eq]
      have h1 : ‖(e (e.symm ⟨u.1, Metric.sphere_subset_closedBall u.2⟩)).1‖ = 1 := by
        rw [e.apply_symm_apply]; have hu := u.2; rw [Metric.mem_sphere, dist_zero_right] at hu; exact hu
      exact (norm_cylBallHomeo_eq_one_iff _ _).mp h1
    have hA_cont : ContinuousOn gfun A := by
      rw [continuousOn_iff_continuous_restrict]
      have heq : A.restrict gfun = fun u : A =>
          (f ⟨(e.symm ⟨u.1.1, Metric.sphere_subset_closedBall u.1.2⟩).1.1,
            by rw [Metric.mem_sphere, dist_zero_right]; exact u.2⟩).1
            (e.symm ⟨u.1.1, Metric.sphere_subset_closedBall u.1.2⟩).2 := by
        ext u; simp only [Set.restrict_apply, gfun]; exact dif_pos u.2
      rw [heq]
      exact continuous_eval.comp
        ((continuous_subtype_val.comp (f.continuous.comp (Continuous.subtype_mk
          (continuous_subtype_val.comp (continuous_fst.comp (e.symm.continuous.comp
            (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)))) _))).prod_mk
          (continuous_snd.comp (e.symm.continuous.comp
            (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))))
    have hB_cont : ContinuousOn gfun B := by
      have heq : Set.EqOn gfun (fun _ => x₀) B := fun u hu => by
        dsimp only [gfun]; split_ifs with hw
        · rcases hu with h0 | h1
          · rw [h0]; exact (f _).2.1
          · rw [h1]; exact (f _).2.2
        · rfl
      exact continuousOn_const.congr heq
    rw [continuous_iff_isClosed]; intro s hs
    have hpre : gfun ⁻¹' s = (A ∩ gfun ⁻¹' s) ∪ (B ∩ gfun ⁻¹' s) := by
      rw [← Set.union_inter_distrib_right, hAB, Set.univ_inter]
    rw [hpre]
    exact (hA_cont.preimage_isClosed_of_isClosed hA_cl hs).union
      (hB_cont.preimage_isClosed_of_isClosed hB_cl hs)
  obtain ⟨β, hβ⟩ := hext ⟨gfun, hg_cont⟩
  have hβ_end : ∀ (w : ClosedBall (k + 1)) (t : unitInterval), (t = 0 ∨ t = 1) → β (e (w, t)) = x₀ := by
    intro w t ht
    have hz : ‖(e (w, t)).1‖ = 1 := (norm_cylBallHomeo_eq_one_iff w t).mpr (Or.inr ht)
    rw [hβ (e (w, t)) hz]; change gfun ⟨(e (w, t)).1, _⟩ = x₀; dsimp only [gfun]
    have hsym : e.symm ⟨(e (w, t)).1, Metric.sphere_subset_closedBall (by rw [Metric.mem_sphere, dist_zero_right]; exact hz)⟩ = (w, t) :=
      e.symm_apply_apply (w, t)
    simp only [hsym]; split_ifs with hw
    · rcases ht with rfl | rfl; exact (f _).2.1; exact (f _).2.2
    · rfl
  refine ⟨⟨fun w => ⟨⟨fun t => β (e (w, t)), β.continuous.comp (e.continuous.comp (continuous_const.prod_mk continuous_id))⟩,
      hβ_end w 0 (Or.inl rfl), hβ_end w 1 (Or.inr rfl)⟩,
     continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry
       (fun w => ⟨fun t => β (e (w, t)), β.continuous.comp (e.continuous.comp (continuous_const.prod_mk continuous_id))⟩)
       (β.continuous.comp e.continuous))⟩, fun x => ?_⟩
  apply Subtype.ext; ext t
  change β (e (⟨x.1, Metric.sphere_subset_closedBall x.2⟩, t)) = (f x).1 t
  have hx1 : ‖x.1‖ = 1 := by rw [← dist_zero_right, ← Metric.mem_sphere]; exact x.2
  have hz : ‖(e (⟨x.1, Metric.sphere_subset_closedBall x.2⟩, t)).1‖ = 1 :=
    (norm_cylBallHomeo_eq_one_iff _ t).mpr (Or.inl hx1)
  rw [hβ _ hz]; change gfun ⟨_, _⟩ = _; dsimp only [gfun]
  have hsym : e.symm ⟨(e (⟨x.1, Metric.sphere_subset_closedBall x.2⟩, t)).1,
      Metric.sphere_subset_closedBall (by rw [Metric.mem_sphere, dist_zero_right]; exact hz)⟩ =
      (⟨x.1, Metric.sphere_subset_closedBall x.2⟩, t) := e.symm_apply_apply _
  simp only [hsym, dif_pos hx1]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.LoopBallLift
