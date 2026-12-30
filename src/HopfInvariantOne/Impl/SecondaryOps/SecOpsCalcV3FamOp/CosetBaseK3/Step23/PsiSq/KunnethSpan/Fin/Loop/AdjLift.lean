import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop.BallGeom

/-!
# Relative Ball Lifting for the Adjoint Map `adjMap ε x₀`

Proves `adjMap_ball_lift`: for an `EMSpaceFamily` `M`, `n ≥ 1`, `x₀ : M.K n`, and
`ε : C(Suspension (M.K n), M.K (n + 1))` satisfying `ε^* (ι_{n+1}) = suspCohomMap (ι_n)`,
any disk `D₁ : D^{k+1} → PathFiber (M.K (n + 1)) b₀ b₁` whose boundary equals `(adjMap ε x₀) ∘ g`
lifts to a disk `β : D^{k+1} → M.K n` extending `g` together with a rel-boundary homotopy
from `D₁` to `(adjMap ε x₀) ∘ β`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop

open scoped Classical
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber
open HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq
open HopfInvariantOne.Impl.SecondaryOps.SuspensionV3Nat
open HopfInvariantOne.Impl.SteenrodSquares.Adem (suspCohomMap)

noncomputable section

private lemma adjMap_eval {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (ε : C(Suspension X, B)) (x₀ x : X) (s : unitInterval) :
    (adjMap ε x₀ x).1.1 s = ε (Quot.mk (SuspRel (X := X)) (x, s)) := by
  simp [adjMap, restrictPair, coneBaseHomeo, coneToPath]

private lemma pathFiberAdj_comp_adjMap {k : ℕ} {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (ε : C(Suspension X, B)) (x₀ : X) (g : C(Sphere k, X)) :
    pathFiberAdj ((adjMap ε x₀).comp g) =
      (ε.comp (suspMap g)).comp ⟨(suspSphereHomeo k).symm, (suspSphereHomeo k).symm.continuous⟩ := by
  ext y
  change (Quot.lift _ _ ((suspSphereHomeo k).symm y)) = ε (suspMap g ((suspSphereHomeo k).symm y))
  refine Quot.inductionOn ((suspSphereHomeo k).symm y) fun ⟨u, s⟩ => ?_
  exact adjMap_eval ε x₀ (g u) s

private lemma lift_stepA_critical (M : EMSpaceFamily) (m : ℕ) (x₀ : M.K (m + 1))
    (ε : @ContinuousMap (@Suspension (M.K (m + 1)) (M.top (m + 1))) (M.K (m + 2)) _ (M.top (m + 2)))
    (hε_eq : letI : TopologicalSpace (M.K (m + 1)) := M.top (m + 1)
      letI : TopologicalSpace (M.K (m + 2)) := M.top (m + 2)
      cohomologyMap ε (m + 2) (M.ι (m + 2)) = suspCohomMap (X := M.K (m + 1)) (m + 1) (M.ι (m + 1)))
    (D₁ : letI : TopologicalSpace (M.K (m + 1)) := M.top (m + 1)
      letI : TopologicalSpace (M.K (m + 2)) := M.top (m + 2)
      C(ClosedBall (m + 2), PathFiber (M.K (m + 2)) (ε (suspSouth x₀)) (ε (suspNorth x₀))))
    (g : letI : TopologicalSpace (M.K (m + 1)) := M.top (m + 1)
      C(Sphere (m + 1), M.K (m + 1)))
    (hg_bd : letI : TopologicalSpace (M.K (m + 1)) := M.top (m + 1)
      letI : TopologicalSpace (M.K (m + 2)) := M.top (m + 2)
      ∀ (w : ClosedBall (m + 2)) (hw : ‖w.1‖ = 1),
        D₁ w = adjMap ε x₀ (g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩)) :
    letI : TopologicalSpace (M.K (m + 1)) := M.top (m + 1)
    ∃ c : M.K (m + 1), ContinuousMap.Homotopic g (ContinuousMap.const (Sphere (m + 1)) c) := by
  letI : TopologicalSpace (M.K (m + 1)) := M.top (m + 1)
  letI : TopologicalSpace (M.K (m + 2)) := M.top (m + 2)
  let f := adjMap ε x₀
  refine ⟨x₀, M.pi_n_iso (m + 1) (by omega) g (ContinuousMap.const (Sphere (m + 1)) x₀) ?_⟩
  rw [cohomologyMap_const_eq_zero x₀ (m + 1) (by omega)]
  have hfg_null : ∃ c0, ContinuousMap.Homotopic (f.comp g) (ContinuousMap.const (Sphere (m + 1)) c0) :=
    sphere_nullhomotopic_of_ball_extend D₁ (f.comp g) (fun x => by
      have hx1 : ‖x.1‖ = 1 := by rw [← dist_zero_right, ← Metric.mem_sphere]; exact x.2
      exact hg_bd ⟨x.1, by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq hx1⟩ hx1)
  have hadj_null := pathFiberAdj_nullhomotopic_of_nullhomotopic (f.comp g) hfg_null
  have hzero : cohomologyMap (pathFiberAdj (f.comp g)) (m + 2) (M.ι (m + 2)) = 0 :=
    cohomologyMap_eq_zero_of_nullhomotopic (by omega) (M.ι (m + 2)) hadj_null
  rw [pathFiberAdj_comp_adjMap, cohomologyMap_comp, LinearMap.comp_apply] at hzero
  have hzero' : cohomologyMap (ε.comp (suspMap g)) (m + 2) (M.ι (m + 2)) = 0 :=
    cohomologyMap_homeo_injective (suspSphereHomeo (m + 1)).symm (m + 2)
      (by rw [hzero, map_zero])
  rw [cohomologyMap_comp, LinearMap.comp_apply, hε_eq, ← suspCohomMap_natural] at hzero'
  exact (suspCohomMap_bijective (X := Sphere (m + 1)) (m + 1) (by omega)).1
    (by rw [hzero', map_zero])

private lemma lift_stepA_extend (M : EMSpaceFamily) (n : ℕ) (hn : 1 ≤ n) (x₀ : M.K n)
    (ε : @ContinuousMap (@Suspension (M.K n) (M.top n)) (M.K (n + 1)) _ (M.top (n + 1)))
    (hε_eq : letI : TopologicalSpace (M.K n) := M.top n
      letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
      cohomologyMap ε (n + 1) (M.ι (n + 1)) = suspCohomMap (X := M.K n) n (M.ι n))
    (k : ℕ)
    (D₁ : letI : TopologicalSpace (M.K n) := M.top n
      letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
      C(ClosedBall (k + 1), PathFiber (M.K (n + 1)) (ε (suspSouth x₀)) (ε (suspNorth x₀))))
    (g : letI : TopologicalSpace (M.K n) := M.top n
      C(Sphere k, M.K n))
    (hg_bd : letI : TopologicalSpace (M.K n) := M.top n
      letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
      ∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
        D₁ w = adjMap ε x₀ (g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩)) :
    letI : TopologicalSpace (M.K n) := M.top n
    ∃ β₀ : C(ClosedBall (k + 1), M.K n),
      ∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
        β₀ w = g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩ := by
  letI : TopologicalSpace (M.K n) := M.top n
  letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
  haveI : PathConnectedSpace (M.K n) := M.path_conn n hn
  cases k with
  | zero => exact sphere0_extend_ball_of_pathConnected g
  | succ m =>
    have hg_null : ∃ c : M.K n, ContinuousMap.Homotopic g (ContinuousMap.const (Sphere (m + 1)) c) := by
      by_cases hmeq : m + 1 = n
      · subst hmeq
        exact lift_stepA_critical M m x₀ ε hε_eq D₁ g hg_bd
      · exact ⟨x₀, M.pi_vanish n hn (m + 1) hmeq g (ContinuousMap.const (Sphere (m + 1)) x₀)⟩
    exact sphere_extend_ball_of_nullhomotopic g hg_null

private lemma lift_stepB_critical (M : EMSpaceFamily) (k : ℕ) (x₀ : M.K (k + 1))
    (ε : @ContinuousMap (@Suspension (M.K (k + 1)) (M.top (k + 1))) (M.K (k + 2)) _ (M.top (k + 2)))
    (hε_eq : letI : TopologicalSpace (M.K (k + 1)) := M.top (k + 1)
      letI : TopologicalSpace (M.K (k + 2)) := M.top (k + 2)
      cohomologyMap ε (k + 2) (M.ι (k + 2)) = suspCohomMap (X := M.K (k + 1)) (k + 1) (M.ι (k + 1)))
    (D₁ : letI : TopologicalSpace (M.K (k + 1)) := M.top (k + 1)
      letI : TopologicalSpace (M.K (k + 2)) := M.top (k + 2)
      C(ClosedBall (k + 1), PathFiber (M.K (k + 2)) (ε (suspSouth x₀)) (ε (suspNorth x₀))))
    (g : letI : TopologicalSpace (M.K (k + 1)) := M.top (k + 1)
      C(Sphere k, M.K (k + 1)))
    (hg_bd : letI : TopologicalSpace (M.K (k + 1)) := M.top (k + 1)
      letI : TopologicalSpace (M.K (k + 2)) := M.top (k + 2)
      ∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
        D₁ w = adjMap ε x₀ (g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩))
    (β₀ : letI : TopologicalSpace (M.K (k + 1)) := M.top (k + 1)
      C(ClosedBall (k + 1), M.K (k + 1)))
    (hβ₀ : letI : TopologicalSpace (M.K (k + 1)) := M.top (k + 1)
      ∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
        β₀ w = g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩) :
    letI : TopologicalSpace (M.K (k + 1)) := M.top (k + 1)
    letI : TopologicalSpace (M.K (k + 2)) := M.top (k + 2)
    let f := adjMap ε x₀
    ∃ (β : C(ClosedBall (k + 1), M.K (k + 1)))
      (K : C(unitInterval × ClosedBall (k + 1),
        PathFiber (M.K (k + 2)) (ε (suspSouth x₀)) (ε (suspNorth x₀)))),
      (∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
        β w = g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩) ∧
      (∀ w, K (0, w) = D₁ w) ∧ (∀ w, K (1, w) = f (β w)) ∧
      (∀ s w, ‖w.1‖ = 1 → K (s, w) = f (β w)) := by
  letI : TopologicalSpace (M.K (k + 1)) := M.top (k + 1)
  letI : TopologicalSpace (M.K (k + 2)) := M.top (k + 2)
  haveI : PathConnectedSpace (M.K (k + 1)) := M.path_conn (k + 1) (by omega)
  let b₀ := ε (suspSouth x₀)
  let b₁ := ε (suspNorth x₀)
  let f : C(M.K (k + 1), PathFiber (M.K (k + 2)) b₀ b₁) := adjMap ε x₀
  have hbd_of : ∀ (β : C(ClosedBall (k + 1), M.K (k + 1))),
      (∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
        β w = g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩) →
      ∀ w : ClosedBall (k + 1), ‖w.1‖ = 1 → D₁ w = f (β w) := fun β hβ w hw => by
    rw [hβ w hw]; exact hg_bd w hw
  obtain ⟨ψ, hψ⟩ := exists_sphere_map_pullback_iota_ne_zero M (k + 1) (by omega)
  obtain ⟨β₁, β₂, h1bd, h2bd, h12_out, h1_in, h2_in⟩ := modify_ball_on_half_disk β₀ ψ
  have hβ₁ : ∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
      β₁ w = g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩ :=
    fun w hw => (h1bd w hw).trans (hβ₀ w hw)
  have hβ₂ : ∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
      β₂ w = g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩ :=
    fun w hw => (h2bd w hw).trans (hβ₀ w hw)
  let Φ₁ := glueHemispheres D₁ (f.comp β₁) (hbd_of β₁ hβ₁)
  let Φ₂ := glueHemispheres D₁ (f.comp β₂) (hbd_of β₂ hβ₂)
  let F₁ : C(Suspension (Sphere (k + 1)), M.K (k + 2)) :=
    ⟨Quot.lift (fun p : Sphere (k + 1) × unitInterval => (Φ₁ p.1).1.1 p.2) (fun _ _ h => by
      cases h with
      | zero u v => exact ((Φ₁ u).1.2).trans ((Φ₁ v).1.2).symm
      | one u v => exact ((Φ₁ u).2).trans ((Φ₁ v).2).symm),
      continuous_quot_lift _ (continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_subtype_val.comp
          (Φ₁.continuous.comp continuous_fst))).prod_mk continuous_snd))⟩
  let F₂ : C(Suspension (Sphere (k + 1)), M.K (k + 2)) :=
    ⟨Quot.lift (fun p : Sphere (k + 1) × unitInterval => (Φ₂ p.1).1.1 p.2) (fun _ _ h => by
      cases h with
      | zero u v => exact ((Φ₂ u).1.2).trans ((Φ₂ v).1.2).symm
      | one u v => exact ((Φ₂ u).2).trans ((Φ₂ v).2).symm),
      continuous_quot_lift _ (continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_subtype_val.comp
          (Φ₂.continuous.comp continuous_fst))).prod_mk continuous_snd))⟩
  let G : C(Suspension (Sphere (k + 1)), M.K (k + 2)) := ε.comp (suspMap ψ)
  let γ : C(Suspension Unit, M.K (k + 2)) :=
    ε.comp (suspMap (ContinuousMap.const Unit (ψ (northPole (k + 1)))))
  have hG_ne : cohomologyMap G (k + 2) (M.ι (k + 2)) ≠ 0 := by
    change cohomologyMap (ε.comp (suspMap ψ)) (k + 2) (M.ι (k + 2)) ≠ 0
    rw [cohomologyMap_comp, LinearMap.comp_apply, hε_eq, ← suspCohomMap_natural]
    intro h0
    exact hψ ((suspCohomMap_bijective (X := Sphere (k + 1)) (k + 1) (by omega)).1 (by rw [h0, map_zero]))
  have hF_ne : cohomologyMap F₂ (k + 2) (M.ι (k + 2)) ≠ cohomologyMap F₁ (k + 2) (M.ι (k + 2)) := by
    refine susp_diff_ne_zero_of_disk_modification F₁ F₂ G γ (M.ι (k + 2)) ?_ ?_ ?_ ?_ hG_ne
    · intro x t hx
      change (Φ₁ x).1.1 t = (Φ₂ x).1.1 t
      dsimp only [Φ₁, Φ₂, glueHemispheres, ContinuousMap.coe_mk]
      rcases hx with hlat | hnorm
      · rw [if_pos hlat, if_pos hlat]
      · by_cases hlat : 0 ≤ x.1 (Fin.last (k + 1))
        · rw [if_pos hlat, if_pos hlat]
        · rw [if_neg hlat, if_neg hlat]
          change (f (β₁ (sphereToBall x))).1.1 t = (f (β₂ (sphereToBall x))).1.1 t
          rw [h12_out _ hnorm]
    · intro w t
      change (Φ₁ (lowerDiskEmbed k w)).1.1 t = _
      have hlt : (lowerDiskEmbed k w).1 (Fin.last (k + 1)) < 0 := by
        simp only [lowerDiskEmbed, ContinuousMap.coe_mk, euclid_symm_apply, Fin.val_last,
          lt_self_iff_false, ↓reduceDIte]
        have hpos : 0 < Real.sqrt (1 - (1 / 4 : ℝ) * ‖w.1‖ ^ 2) :=
          Real.sqrt_pos.mpr (by nlinarith [SqUniqueSuspInjAdj.norm_le_one_closedBall w, norm_nonneg w.1])
        linarith
      dsimp only [Φ₁, glueHemispheres, ContinuousMap.coe_mk]
      rw [if_neg (not_le.mpr hlt)]
      have hsb : sphereToBall (lowerDiskEmbed k w) =
          ⟨(1 / 2 : ℝ) • w.1, by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
            linarith [SqUniqueSuspInjAdj.norm_le_one_closedBall w]⟩ := by
        apply Subtype.ext; ext i
        simp [sphereToBall, lowerDiskEmbed, euclid_symm_apply, Fin.coe_castSucc, i.isLt]
      rw [hsb]
      change (f (β₁ _)).1.1 t = _
      rw [h1_in _ (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [SqUniqueSuspInjAdj.norm_le_one_closedBall w])]
      exact adjMap_eval ε x₀ (ψ (northPole (k + 1))) t
    · intro w t
      change (Φ₂ (lowerDiskEmbed k w)).1.1 t = _
      have hlt : (lowerDiskEmbed k w).1 (Fin.last (k + 1)) < 0 := by
        simp only [lowerDiskEmbed, ContinuousMap.coe_mk, euclid_symm_apply, Fin.val_last,
          lt_self_iff_false, ↓reduceDIte]
        have hpos : 0 < Real.sqrt (1 - (1 / 4 : ℝ) * ‖w.1‖ ^ 2) :=
          Real.sqrt_pos.mpr (by nlinarith [SqUniqueSuspInjAdj.norm_le_one_closedBall w, norm_nonneg w.1])
        linarith
      dsimp only [Φ₂, glueHemispheres, ContinuousMap.coe_mk]
      rw [if_neg (not_le.mpr hlt)]
      have hsb : sphereToBall (lowerDiskEmbed k w) =
          ⟨(1 / 2 : ℝ) • w.1, by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
            linarith [SqUniqueSuspInjAdj.norm_le_one_closedBall w]⟩ := by
        apply Subtype.ext; ext i
        simp [sphereToBall, lowerDiskEmbed, euclid_symm_apply, Fin.coe_castSucc, i.isLt]
      rw [hsb]
      change (f (β₂ _)).1.1 t = _
      rw [h2_in w]
      exact adjMap_eval ε x₀ (ψ (pinchCap k (ballToSphere k w))) t
    · intro t; rfl
  have hadj_ne : cohomologyMap (pathFiberAdj Φ₂) (k + 2) (M.ι (k + 2)) ≠
      cohomologyMap (pathFiberAdj Φ₁) (k + 2) (M.ι (k + 2)) := by
    intro heq; apply hF_ne
    have h1 : pathFiberAdj Φ₁ = F₁.comp ⟨(suspSphereHomeo (k + 1)).symm, (suspSphereHomeo (k + 1)).symm.continuous⟩ := rfl
    have h2 : pathFiberAdj Φ₂ = F₂.comp ⟨(suspSphereHomeo (k + 1)).symm, (suspSphereHomeo (k + 1)).symm.continuous⟩ := rfl
    rw [h1, h2, cohomologyMap_comp, cohomologyMap_comp, LinearMap.comp_apply, LinearMap.comp_apply] at heq
    exact cohomologyMap_homeo_injective (suspSphereHomeo (k + 1)).symm (k + 2) heq
  have hdim : Module.finrank (ZMod 2) (SingCohomology (Sphere (k + 2)) (k + 2)) = 1 :=
    (HopfInvariantOne.Impl.Cohomology.Main.sphere_cohomology (k + 2) (by omega) (k + 2)).1 (Or.inr rfl)
  rcases eq_zero_or_eq_zero_of_finrank_zmod2_eq_one hdim hadj_ne with h0 | h0
  · have hnull : ∃ c', ContinuousMap.Homotopic Φ₂ (ContinuousMap.const (Sphere (k + 1)) c') :=
      sphere_pathFiber_nullhomotopic_of_adj_nullhomotopic Φ₂ ⟨b₀,
        M.pi_n_iso (k + 2) (by omega) (pathFiberAdj Φ₂) (ContinuousMap.const (Sphere (k + 2)) b₀)
          (by rw [h0, cohomologyMap_const_eq_zero b₀ (k + 2) (by omega)])⟩
    obtain ⟨K, hK0, hK1, hKbd⟩ := hemisphere_rel_boundary_homotopy D₁ (f.comp β₂) (hbd_of β₂ hβ₂) hnull
    exact ⟨β₂, K, hβ₂, hK0, hK1, hKbd⟩
  · have hnull : ∃ c', ContinuousMap.Homotopic Φ₁ (ContinuousMap.const (Sphere (k + 1)) c') :=
      sphere_pathFiber_nullhomotopic_of_adj_nullhomotopic Φ₁ ⟨b₀,
        M.pi_n_iso (k + 2) (by omega) (pathFiberAdj Φ₁) (ContinuousMap.const (Sphere (k + 2)) b₀)
          (by rw [h0, cohomologyMap_const_eq_zero b₀ (k + 2) (by omega)])⟩
    obtain ⟨K, hK0, hK1, hKbd⟩ := hemisphere_rel_boundary_homotopy D₁ (f.comp β₁) (hbd_of β₁ hβ₁) hnull
    exact ⟨β₁, K, hβ₁, hK0, hK1, hKbd⟩

/-- Relative closed-ball lifting for `adjMap ε x₀ : M.K n → PathFiber (M.K (n + 1)) b₀ b₁`. -/
theorem adjMap_ball_lift (M : EMSpaceFamily) (n : ℕ) (hn : 1 ≤ n) (x₀ : M.K n)
    (ε : @ContinuousMap (@Suspension (M.K n) (M.top n)) (M.K (n + 1)) _ (M.top (n + 1)))
    (hε_eq : letI : TopologicalSpace (M.K n) := M.top n
      letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
      cohomologyMap ε (n + 1) (M.ι (n + 1)) = suspCohomMap (X := M.K n) n (M.ι n))
    (k : ℕ)
    (D₁ : letI : TopologicalSpace (M.K n) := M.top n
      letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
      C(ClosedBall (k + 1), PathFiber (M.K (n + 1)) (ε (suspSouth x₀)) (ε (suspNorth x₀))))
    (g : letI : TopologicalSpace (M.K n) := M.top n
      C(Sphere k, M.K n))
    (hg_bd : letI : TopologicalSpace (M.K n) := M.top n
      letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
      ∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
        D₁ w = adjMap ε x₀ (g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩)) :
    letI : TopologicalSpace (M.K n) := M.top n
    letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
    let f := adjMap ε x₀
    ∃ (β : C(ClosedBall (k + 1), M.K n))
      (K : C(unitInterval × ClosedBall (k + 1),
        PathFiber (M.K (n + 1)) (ε (suspSouth x₀)) (ε (suspNorth x₀)))),
      (∀ (w : ClosedBall (k + 1)) (hw : ‖w.1‖ = 1),
        β w = g ⟨w.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hw⟩) ∧
      (∀ w, K (0, w) = D₁ w) ∧ (∀ w, K (1, w) = f (β w)) ∧
      (∀ s w, ‖w.1‖ = 1 → K (s, w) = f (β w)) := by
  letI : TopologicalSpace (M.K n) := M.top n
  letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
  obtain ⟨β₀, hβ₀⟩ := lift_stepA_extend M n hn x₀ ε hε_eq k D₁ g hg_bd
  by_cases hkn : k + 1 = n
  · subst hkn
    exact lift_stepB_critical M k x₀ ε hε_eq D₁ g hg_bd β₀ hβ₀
  · let b₀ := ε (suspSouth x₀)
    let f := adjMap ε x₀
    have hbd₀ : ∀ w : ClosedBall (k + 1), ‖w.1‖ = 1 → D₁ w = f (β₀ w) := fun w hw => by
      rw [hβ₀ w hw]; exact hg_bd w hw
    let Φ₀ := glueHemispheres D₁ (f.comp β₀) hbd₀
    have hnull : ∃ c', ContinuousMap.Homotopic Φ₀ (ContinuousMap.const (Sphere (k + 1)) c') :=
      sphere_pathFiber_nullhomotopic_of_adj_nullhomotopic Φ₀
        ⟨b₀, M.pi_vanish (n + 1) (by omega) (k + 2) (by omega)
          (pathFiberAdj Φ₀) (ContinuousMap.const (Sphere (k + 2)) b₀)⟩
    obtain ⟨K, hK0, hK1, hKbd⟩ := hemisphere_rel_boundary_homotopy D₁ (f.comp β₀) hbd₀ hnull
    exact ⟨β₀, K, hβ₀, hK0, hK1, hKbd⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop
