import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.CellOps
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.SphereSumCoho
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

/-!
# Degree-3 Cohomology of Finite 2-Connected CW Complexes

1. `mappingCone_nullhomotopy_sphere`: from a nullhomotopy of `g : S² → Y`, constructs a pointed
   map `β : S³ → MappingCone g` whose composition with `mappingCone_collapseS3 g` is homotopic to `id`.
2. `mappingCone_h3_inj` & `mappingCone_h3_finrank_lt`: attaching a `p`-cell (`p ≥ 3`) is injective
   on `H³`, and for `p = 3` strictly drops `finrank H³` when `g^* ≠ 0` on `H³`.
3. `cw_h3_finite_and_detect`: for `IsFinReducedCW 2 W`, `H³(W; ℤ₂)` is finite-dimensional and
   detected by pointed maps `S³ → W`.
4. `cw_h3_exists_killing_sphere`: if `y ∉ ℤ₂·u` in `H³(W; ℤ₂)`, there exists pointed `α : S³ → W`
   with `α^*(u) = 0` and `α^*(y) ≠ 0`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.CellCoho

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.Cohomology.SphereCoho (northPole sphere_sum_sq_eq_one)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.SphereOps
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.CWConn
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.CellOps

noncomputable section

private def hiB := HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
private def lesB := HopfInvariantOne.Impl.Cohomology.PairLES.bundle
private def excB := HopfInvariantOne.Impl.Cohomology.Excision.bundle
private def sphB := HopfInvariantOne.Impl.Cohomology.SphereCoho.bundle hiB lesB excB

lemma cohomologyMap_const_eq_zero_of_pos {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y₀ : Y) {k : ℕ} (hk : 1 ≤ k) (z : SingCohomology Y k) :
    cohomologyMap (ContinuousMap.const X y₀) k z = 0 :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux.cohomologyMap_const_eq_zero
    y₀ k hk z

/-! ### Detecting the new 3-cell when `g : S² → Y` is nullhomotopic -/

lemma mappingCone_nullhomotopy_sphere {Y : Type} [TopologicalSpace Y]
    (g : C(Sphere 2, Y)) (y₀ : Y)
    (H : ContinuousMap.Homotopy g (ContinuousMap.const (Sphere 2) y₀)) :
    ∃ β : C(Sphere 3, MappingCone g),
      β (northPole 3) = mappingConeInr g y₀ ∧
      ContinuousMap.Homotopic ((mappingCone_collapseS3 g).comp β) (ContinuousMap.id (Sphere 3)) := by
  -- Lower hemisphere (`t ≤ 0`) maps into `ClosedBall 3` via `z(w)_j = w_j / √(1 - t)`
  let lowerDisk : { w : Sphere 3 // w.1 (Fin.last 3) ≤ 0 } → ClosedBall 3 := fun w =>
    ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm
      (fun j => w.1.1 j.castSucc / Real.sqrt (1 - w.1.1 (Fin.last 3))), by
      have hden : 0 < 1 - w.1.1 (Fin.last 3) := by linarith [w.2]
      have hS := sphere_sum_sq_eq_one w.1
      rw [Fin.sum_univ_castSucc] at hS
      have hu : ∑ j : Fin 3, (w.1.1 j.castSucc) ^ 2 = 1 - (w.1.1 (Fin.last 3)) ^ 2 := by linarith
      have hsq : Real.sqrt (1 - w.1.1 (Fin.last 3)) ^ 2 = 1 - w.1.1 (Fin.last 3) :=
        Real.sq_sqrt hden.le
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      have hsum : ∑ j : Fin 3, ‖w.1.1 j.castSucc / Real.sqrt (1 - w.1.1 (Fin.last 3))‖ ^ 2 =
          1 + w.1.1 (Fin.last 3) := by
        calc ∑ j : Fin 3, ‖w.1.1 j.castSucc / Real.sqrt (1 - w.1.1 (Fin.last 3))‖ ^ 2
            = (∑ j : Fin 3, (w.1.1 j.castSucc) ^ 2) / (1 - w.1.1 (Fin.last 3)) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs, div_pow, hsq]
          _ = (1 - (w.1.1 (Fin.last 3)) ^ 2) / (1 - w.1.1 (Fin.last 3)) := by rw [hu]
          _ = 1 + w.1.1 (Fin.last 3) := by field_simp [hden.ne']; ring
      change Real.sqrt (∑ j : Fin 3, ‖w.1.1 j.castSucc / Real.sqrt (1 - w.1.1 (Fin.last 3))‖ ^ 2) ≤ 1
      rw [hsum]
      exact Real.sqrt_le_one.mpr (by linarith [w.2])⟩
  have hlow_cont : Continuous lowerDisk := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
    exact ((EuclideanSpace.proj j.castSucc).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).div
      ((continuous_const.sub ((EuclideanSpace.proj (Fin.last 3)).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val))).sqrt)
      (fun w => ne_of_gt (Real.sqrt_pos.mpr (by linarith [w.2])))
  have hlow_norm_sq : ∀ w : { w : Sphere 3 // w.1 (Fin.last 3) ≤ 0 },
      ‖(lowerDisk w).1‖ ^ 2 = 1 + w.1.1 (Fin.last 3) := by
    intro w
    have hden : 0 < 1 - w.1.1 (Fin.last 3) := by linarith [w.2]
    have hS := sphere_sum_sq_eq_one w.1
    rw [Fin.sum_univ_castSucc] at hS
    have hu : ∑ j : Fin 3, (w.1.1 j.castSucc) ^ 2 = 1 - (w.1.1 (Fin.last 3)) ^ 2 := by linarith
    have hsq : Real.sqrt (1 - w.1.1 (Fin.last 3)) ^ 2 = 1 - w.1.1 (Fin.last 3) :=
      Real.sq_sqrt hden.le
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc ∑ j : Fin 3, ‖w.1.1 j.castSucc / Real.sqrt (1 - w.1.1 (Fin.last 3))‖ ^ 2
        = (∑ j : Fin 3, (w.1.1 j.castSucc) ^ 2) / (1 - w.1.1 (Fin.last 3)) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs, div_pow, hsq]
      _ = (1 - (w.1.1 (Fin.last 3)) ^ 2) / (1 - w.1.1 (Fin.last 3)) := by rw [hu]
      _ = 1 + w.1.1 (Fin.last 3) := by field_simp [hden.ne']; ring
  -- Upper hemisphere (`0 ≤ t`) maps into `Y` via `H (t, u / √(1 - t²))`, sending `northPole 3 ↦ y₀`
  let upperY : { w : Sphere 3 // 0 ≤ w.1 (Fin.last 3) } → Y := fun w =>
    if hw : w.1.1 (Fin.last 3) < 1 then
      H (⟨w.1.1 (Fin.last 3), ⟨w.2, hw.le⟩⟩,
        ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm
          (fun j => w.1.1 j.castSucc / Real.sqrt (1 - (w.1.1 (Fin.last 3)) ^ 2)), by
          have hden : 0 < 1 - (w.1.1 (Fin.last 3)) ^ 2 := by nlinarith [w.2]
          have hS := sphere_sum_sq_eq_one w.1
          rw [Fin.sum_univ_castSucc] at hS
          have hu : ∑ j : Fin 3, (w.1.1 j.castSucc) ^ 2 = 1 - (w.1.1 (Fin.last 3)) ^ 2 := by linarith
          have hsq : Real.sqrt (1 - (w.1.1 (Fin.last 3)) ^ 2) ^ 2 = 1 - (w.1.1 (Fin.last 3)) ^ 2 :=
            Real.sq_sqrt hden.le
          rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
          have hsum : ∑ j : Fin 3,
              ‖w.1.1 j.castSucc / Real.sqrt (1 - (w.1.1 (Fin.last 3)) ^ 2)‖ ^ 2 = 1 := by
            calc ∑ j : Fin 3, ‖w.1.1 j.castSucc / Real.sqrt (1 - (w.1.1 (Fin.last 3)) ^ 2)‖ ^ 2
                = (∑ j : Fin 3, (w.1.1 j.castSucc) ^ 2) / (1 - (w.1.1 (Fin.last 3)) ^ 2) := by
                  rw [Finset.sum_div]
                  refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs, div_pow, hsq]
              _ = 1 := by rw [hu, div_self hden.ne']
          change Real.sqrt (∑ j : Fin 3, ‖w.1.1 j.castSucc / Real.sqrt (1 - (w.1.1 (Fin.last 3)) ^ 2)‖ ^ 2) = 1
          rw [hsum, Real.sqrt_one]⟩)
    else y₀
  have hup_cont : Continuous upperY := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w.1.1 (Fin.last 3) < 1
    · have hopen : IsOpen { u : { w : Sphere 3 // 0 ≤ w.1 (Fin.last 3) } | u.1.1 (Fin.last 3) < 1 } :=
        isOpen_lt ((EuclideanSpace.proj (Fin.last 3)).continuous.comp
          (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
      let gLt : { u : { w : Sphere 3 // 0 ≤ w.1 (Fin.last 3) } // u.1.1 (Fin.last 3) < 1 } → Y :=
        fun u => H (⟨u.1.1.1 (Fin.last 3), ⟨u.1.2, u.2.le⟩⟩,
          ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm
            (fun j => u.1.1.1 j.castSucc / Real.sqrt (1 - (u.1.1.1 (Fin.last 3)) ^ 2)), by
            have hden : 0 < 1 - (u.1.1.1 (Fin.last 3)) ^ 2 := by nlinarith [u.1.2, u.2]
            have hS := sphere_sum_sq_eq_one u.1.1
            rw [Fin.sum_univ_castSucc] at hS
            have hu : ∑ j : Fin 3, (u.1.1.1 j.castSucc) ^ 2 = 1 - (u.1.1.1 (Fin.last 3)) ^ 2 := by linarith
            have hsq : Real.sqrt (1 - (u.1.1.1 (Fin.last 3)) ^ 2) ^ 2 = 1 - (u.1.1.1 (Fin.last 3)) ^ 2 :=
              Real.sq_sqrt hden.le
            rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
            have hsum : ∑ j : Fin 3,
                ‖u.1.1.1 j.castSucc / Real.sqrt (1 - (u.1.1.1 (Fin.last 3)) ^ 2)‖ ^ 2 = 1 := by
              calc ∑ j : Fin 3, ‖u.1.1.1 j.castSucc / Real.sqrt (1 - (u.1.1.1 (Fin.last 3)) ^ 2)‖ ^ 2
                  = (∑ j : Fin 3, (u.1.1.1 j.castSucc) ^ 2) / (1 - (u.1.1.1 (Fin.last 3)) ^ 2) := by
                    rw [Finset.sum_div]
                    refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs, div_pow, hsq]
                _ = 1 := by rw [hu, div_self hden.ne']
            change Real.sqrt (∑ j : Fin 3, ‖u.1.1.1 j.castSucc / Real.sqrt (1 - (u.1.1.1 (Fin.last 3)) ^ 2)‖ ^ 2) = 1
            rw [hsum, Real.sqrt_one]⟩)
      have hgLt : Continuous gLt := by
        refine H.continuous.comp (Continuous.prod_mk ?_ ?_)
        · exact Continuous.subtype_mk
            ((EuclideanSpace.proj (Fin.last 3)).continuous.comp
              (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))) _
        · refine Continuous.subtype_mk ?_ _
          refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
          exact ((EuclideanSpace.proj j.castSucc).continuous.comp
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))).div
            ((continuous_const.sub (((EuclideanSpace.proj (Fin.last 3)).continuous.comp
              (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))).pow 2)).sqrt)
            (fun u => ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [u.1.2, u.2])))
      rw [ContinuousAt, show upperY w = gLt ⟨w, hw⟩ by dsimp only [upperY]; rw [dif_pos hw]]
      rw [tendsto_nhds]
      intro V hV hmem
      have hpre := (hopen.isOpenMap_subtype_val _ (hgLt.isOpen_preimage _ hV)).mem_nhds
        ⟨⟨w, hw⟩, hmem, rfl⟩
      filter_upwards [hpre] with u hu
      rcases hu with ⟨⟨u', hu'⟩, hV', rfl⟩
      change upperY u' ∈ V
      dsimp only [upperY]; rw [dif_pos hu']; exact hV'
    · -- At `t = 1` use generalized tube lemma on `H`
      rw [ContinuousAt, show upperY w = y₀ by dsimp only [upperY]; rw [dif_neg hw]]
      rw [tendsto_nhds]
      intro V hV hy₀V
      haveI : CompactSpace (Sphere 2) := compactSpace_sphere 2
      have htube : ∀ s : Sphere 2, ((1 : unitInterval), s) ∈ H ⁻¹' V := fun s => by
        change H (1, s) ∈ V; rw [H.apply_one]; exact hy₀V
      obtain ⟨U, hUopen, h1U, hUV⟩ : ∃ U : Set unitInterval, IsOpen U ∧ (1 : unitInterval) ∈ U ∧
          U ×ˢ (Set.univ : Set (Sphere 2)) ⊆ H ⁻¹' V := by
        obtain ⟨U, W, hUo, _, h1U, hWuniv, hsub⟩ :=
          generalized_tube_lemma (s := ({(1 : unitInterval)} : Set unitInterval))
            isCompact_singleton isCompact_univ (H.continuous.isOpen_preimage _ hV)
            (by rintro ⟨t, s⟩ ⟨ht, _⟩; have ht1 : t = 1 := Set.mem_singleton_iff.mp ht; subst ht1; exact htube s)
        exact ⟨U, hUo, h1U (Set.mem_singleton _), fun p hp => hsub ⟨hp.1, hWuniv hp.2⟩⟩
      obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp hUopen (1 : unitInterval) h1U
      have hWopen : IsOpen { u : { w : Sphere 3 // 0 ≤ w.1 (Fin.last 3) } | 1 - δ < u.1.1 (Fin.last 3) } :=
        isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last 3)).continuous.comp
          (continuous_subtype_val.comp continuous_subtype_val))
      have hwW : w ∈ { u : { w : Sphere 3 // 0 ≤ w.1 (Fin.last 3) } | 1 - δ < u.1.1 (Fin.last 3) } := by
        have hw1 : 1 ≤ w.1.1 (Fin.last 3) := not_lt.mp hw
        change 1 - δ < w.1.1 (Fin.last 3); linarith
      filter_upwards [hWopen.mem_nhds hwW] with u hu
      change upperY u ∈ V
      by_cases hu1 : u.1.1 (Fin.last 3) < 1
      · dsimp only [upperY]; rw [dif_pos hu1]
        have htU : (⟨u.1.1 (Fin.last 3), ⟨u.2, hu1.le⟩⟩ : unitInterval) ∈ U := by
          apply hδsub
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
          change |u.1.1 (Fin.last 3) - 1| < δ
          rw [abs_of_neg (by linarith)]; change 1 - δ < u.1.1 (Fin.last 3) at hu; linarith
        exact hUV (Set.mk_mem_prod htU (Set.mem_univ _))
      · dsimp only [upperY]; rw [dif_neg hu1]; exact hy₀V
  -- Glue `lowerDisk` and `upperY` along the equator `w.1 (Fin.last 3) = 0`
  let βFun : Sphere 3 → MappingCone g := fun w =>
    if hw : w.1 (Fin.last 3) ≤ 0 then Quot.mk (MappingConeRel g) (Sum.inl (lowerDisk ⟨w, hw⟩))
    else mappingConeInr g (upperY ⟨w, le_of_not_ge hw⟩)
  have hβ_eq_zero : ∀ (w : Sphere 3) (hw0 : w.1 (Fin.last 3) = 0),
      Quot.mk (MappingConeRel g) (Sum.inl (lowerDisk ⟨w, hw0.le⟩)) =
      mappingConeInr g (upperY ⟨w, hw0.symm.le⟩) := by
    intro w hw0
    have hw1 : w.1 (Fin.last 3) < 1 := by linarith
    dsimp only [upperY]; rw [dif_pos hw1]
    have ht0 : (⟨w.1 (Fin.last 3), ⟨hw0.symm.le, hw1.le⟩⟩ : unitInterval) = 0 := Subtype.ext hw0
    rw [ht0, H.apply_zero]
    let s : Sphere 2 :=
      ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm (fun j => w.1 j.castSucc), by
        have hS := sphere_sum_sq_eq_one w
        rw [Fin.sum_univ_castSucc, hw0] at hS
        rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
        have hsum : ∑ j : Fin 3, ‖w.1 j.castSucc‖ ^ 2 = 1 := by
          have : ∑ j : Fin 3, (w.1 j.castSucc) ^ 2 = 1 := by linarith
          simpa [Real.norm_eq_abs, sq_abs] using this
        change Real.sqrt (∑ j : Fin 3, ‖w.1 j.castSucc‖ ^ 2) = 1
        rw [hsum, Real.sqrt_one]⟩
    have hs1 : lowerDisk ⟨w, hw0.le⟩ = sb 2 s := by
      apply Subtype.ext; ext j
      change w.1 j.castSucc / Real.sqrt (1 - w.1 (Fin.last 3)) = w.1 j.castSucc
      rw [hw0]; simp
    have hs2 : ∀ hp, (⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun j => w.1 j.castSucc / Real.sqrt (1 - (w.1 (Fin.last 3)) ^ 2)), hp⟩ : Sphere 2) = s := by
      intro hp
      apply Subtype.ext; ext j
      change w.1 j.castSucc / Real.sqrt (1 - (w.1 (Fin.last 3)) ^ 2) = w.1 j.castSucc
      rw [hw0]; simp
    rw [hs1, hs2]
    exact Quot.sound (MappingConeRel.glue s)
  have hβ_cont : Continuous βFun := by
    have hC1 : IsClosed { w : Sphere 3 | w.1 (Fin.last 3) ≤ 0 } :=
      isClosed_le ((EuclideanSpace.proj (Fin.last 3)).continuous.comp continuous_subtype_val) continuous_const
    have hC2 : IsClosed { w : Sphere 3 | 0 ≤ w.1 (Fin.last 3) } :=
      isClosed_le continuous_const ((EuclideanSpace.proj (Fin.last 3)).continuous.comp continuous_subtype_val)
    rw [continuous_iff_isClosed]
    intro F hF
    have hsplit : βFun ⁻¹' F =
        Subtype.val '' ((fun w : { w : Sphere 3 // w.1 (Fin.last 3) ≤ 0 } =>
          Quot.mk (MappingConeRel g) (Sum.inl (lowerDisk w))) ⁻¹' F) ∪
        Subtype.val '' ((fun w : { w : Sphere 3 // 0 ≤ w.1 (Fin.last 3) } =>
          mappingConeInr g (upperY w)) ⁻¹' F) := by
      ext w; constructor
      · intro hwF
        by_cases hw : w.1 (Fin.last 3) ≤ 0
        · left; refine ⟨⟨w, hw⟩, ?_, rfl⟩
          change Quot.mk (MappingConeRel g) (Sum.inl (lowerDisk ⟨w, hw⟩)) ∈ F
          have : βFun w = Quot.mk (MappingConeRel g) (Sum.inl (lowerDisk ⟨w, hw⟩)) := by
            dsimp only [βFun]; rw [dif_pos hw]
          rwa [← this]
        · right; refine ⟨⟨w, le_of_not_ge hw⟩, ?_, rfl⟩
          change mappingConeInr g (upperY ⟨w, le_of_not_ge hw⟩) ∈ F
          have : βFun w = mappingConeInr g (upperY ⟨w, le_of_not_ge hw⟩) := by
            dsimp only [βFun]; rw [dif_neg hw]
          rwa [← this]
      · rintro (⟨⟨w', hw'⟩, hF', rfl⟩ | ⟨⟨w', hw'⟩, hF', rfl⟩)
        · change βFun w' ∈ F
          dsimp only [βFun]; rw [dif_pos hw']; exact hF'
        · change βFun w' ∈ F
          by_cases hw0 : w'.1 (Fin.last 3) ≤ 0
          · have heq0 : w'.1 (Fin.last 3) = 0 := le_antisymm hw0 hw'
            dsimp only [βFun]; rw [dif_pos hw0, hβ_eq_zero w' heq0]; exact hF'
          · dsimp only [βFun]; rw [dif_neg hw0]; exact hF'
    rw [hsplit]
    have h1 : IsClosed (Subtype.val '' ((fun w : { w : Sphere 3 // w.1 (Fin.last 3) ≤ 0 } =>
        Quot.mk (MappingConeRel g) (Sum.inl (lowerDisk w))) ⁻¹' F)) :=
      hC1.isClosedMap_subtype_val _
        (hF.preimage ((continuous_quot_mk.comp continuous_inl).comp hlow_cont))
    have h2 : IsClosed (Subtype.val '' ((fun w : { w : Sphere 3 // 0 ≤ w.1 (Fin.last 3) } =>
        mappingConeInr g (upperY w)) ⁻¹' F)) :=
      hC2.isClosedMap_subtype_val _
        (hF.preimage ((mappingConeInr g).continuous.comp hup_cont))
    exact h1.union h2
  let β : C(Sphere 3, MappingCone g) := ⟨βFun, hβ_cont⟩
  refine ⟨β, ?_, ?_⟩
  · change βFun (northPole 3) = mappingConeInr g y₀
    have hnotle : ¬ (northPole 3).1 (Fin.last 3) ≤ 0 := by simp [northPole]
    dsimp only [βFun]; rw [dif_neg hnotle]
    congr 1
    dsimp only [upperY]; rw [dif_neg (by simp [northPole])]
  · -- Straight-line homotopy from `φ := (mappingCone_collapseS3 g).comp β` to `id (Sphere 3)`
    let φ : C(Sphere 3, Sphere 3) := (mappingCone_collapseS3 g).comp β
    have hno_anti : ∀ (s : unitInterval) (w : Sphere 3),
        (1 - (s : ℝ)) • (φ w).1 + (s : ℝ) • w.1 ≠ 0 := by
      intro s w h0
      have h1 : (1 - (s : ℝ)) • (φ w).1 = -((s : ℝ) • w.1) := eq_neg_of_add_eq_zero_left h0
      have hn := congrArg norm h1
      have hφ1 : ‖(φ w).1‖ = 1 := by
        have h := (φ w).2; rwa [Metric.mem_sphere, dist_zero_right] at h
      have hw1 : ‖w.1‖ = 1 := by
        have h := w.2; rwa [Metric.mem_sphere, dist_zero_right] at h
      rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr s.2.2), abs_of_nonneg s.2.1, hφ1, hw1, mul_one, mul_one] at hn
      have hs : (s : ℝ) = 1 / 2 := by linarith
      have hanti : (φ w).1 = -w.1 := by
        rw [hs, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] at h1
        have h2 : (1 / 2 : ℝ) • (φ w).1 = (1 / 2 : ℝ) • (-w.1) := by
          simpa [smul_neg] using h1
        exact smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h2
      by_cases hw : w.1 (Fin.last 3) ≤ 0
      · have hφeq : φ w = diskToSphere3 (lowerDisk ⟨w, hw⟩) := by
          change mappingCone_collapseS3 g (βFun w) = _
          dsimp only [βFun]; rw [dif_pos hw]; rfl
        have hlast : (φ w).1 (Fin.last 3) = 2 * w.1 (Fin.last 3) + 1 := by
          rw [hφeq]
          dsimp only [diskToSphere3, diskToSphere3Fun]
          change Fin.snoc (α := fun _ => ℝ)
            (fun j : Fin 3 => 2 * Real.sqrt (1 - ‖(lowerDisk ⟨w, hw⟩).1‖ ^ 2) * (lowerDisk ⟨w, hw⟩).1 j)
            (2 * ‖(lowerDisk ⟨w, hw⟩).1‖ ^ 2 - 1) (Fin.last 3) = 2 * w.1 (Fin.last 3) + 1
          rw [Fin.snoc_last, hlow_norm_sq]; ring
        have hcoord : ∀ j : Fin 3, w.1 j.castSucc = 0 := by
          intro j
          have hj := congrFun (congrArg (fun v => (v : Fin 4 → ℝ)) hanti) j.castSucc
          have hφj : (φ w).1 j.castSucc =
              (2 * Real.sqrt (-w.1 (Fin.last 3)) / Real.sqrt (1 - w.1 (Fin.last 3))) * w.1 j.castSucc := by
            rw [hφeq]
            dsimp only [diskToSphere3, diskToSphere3Fun]
            change Fin.snoc (α := fun _ => ℝ)
              (fun k : Fin 3 => 2 * Real.sqrt (1 - ‖(lowerDisk ⟨w, hw⟩).1‖ ^ 2) * (lowerDisk ⟨w, hw⟩).1 k)
              (2 * ‖(lowerDisk ⟨w, hw⟩).1‖ ^ 2 - 1) j.castSucc = _
            rw [Fin.snoc_castSucc, hlow_norm_sq]
            change 2 * Real.sqrt (1 - (1 + w.1 (Fin.last 3))) *
              (w.1 j.castSucc / Real.sqrt (1 - w.1 (Fin.last 3))) = _
            rw [show 1 - (1 + w.1 (Fin.last 3)) = -w.1 (Fin.last 3) by ring]
            ring
          change (φ w).1 j.castSucc = -(w.1 j.castSucc) at hj
          rw [hφj] at hj
          have hpos : 0 < 2 * Real.sqrt (-w.1 (Fin.last 3)) / Real.sqrt (1 - w.1 (Fin.last 3)) + 1 := by
            have h1 : 0 ≤ 2 * Real.sqrt (-w.1 (Fin.last 3)) / Real.sqrt (1 - w.1 (Fin.last 3)) :=
              div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
            linarith
          have hmul : (2 * Real.sqrt (-w.1 (Fin.last 3)) / Real.sqrt (1 - w.1 (Fin.last 3)) + 1) *
              w.1 j.castSucc = 0 := by linarith
          exact (mul_eq_zero.mp hmul).resolve_left hpos.ne'
        have hS := sphere_sum_sq_eq_one w
        rw [Fin.sum_univ_castSucc] at hS
        have hsum0 : ∑ j : Fin 3, (w.1 j.castSucc) ^ 2 = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hcoord j]; norm_num
        have ht2 : (w.1 (Fin.last 3)) ^ 2 = 1 := by linarith
        have htneg1 : w.1 (Fin.last 3) = -1 := by nlinarith
        have hlast_anti : (φ w).1 (Fin.last 3) = -(w.1 (Fin.last 3)) :=
          congrFun (congrArg (fun v => (v : Fin 4 → ℝ)) hanti) (Fin.last 3)
        rw [hlast, htneg1] at hlast_anti; norm_num at hlast_anti
      · have hφeq : φ w = northPole 3 := by
          change mappingCone_collapseS3 g (βFun w) = _
          dsimp only [βFun]; rw [dif_neg hw]; rfl
        have hlast_anti : (φ w).1 (Fin.last 3) = -(w.1 (Fin.last 3)) :=
          congrFun (congrArg (fun v => (v : Fin 4 → ℝ)) hanti) (Fin.last 3)
        rw [hφeq] at hlast_anti
        have hnp1 : (northPole 3).1 (Fin.last 3) = 1 := by simp [northPole]
        rw [hnp1] at hlast_anti
        linarith [not_le.mp hw]
    refine ⟨{
      toFun := fun sw =>
        let v := (1 - (sw.1 : ℝ)) • (φ sw.2).1 + (sw.1 : ℝ) • sw.2.1
        ⟨(‖v‖)⁻¹ • v, by
          have hv : v ≠ 0 := hno_anti sw.1 sw.2
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
      continuous_toFun := by
        let V : unitInterval × Sphere 3 → EuclideanSpace ℝ (Fin 4) := fun sw =>
          (1 - (sw.1 : ℝ)) • (φ sw.2).1 + (sw.1 : ℝ) • sw.2.1
        have hV : Continuous V :=
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp (φ.continuous.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp continuous_snd))
        exact Continuous.subtype_mk
          (((continuous_norm.comp hV).inv₀ (fun sw => norm_ne_zero_iff.mpr (hno_anti sw.1 sw.2))).smul hV) _
      map_zero_left := fun w => by
        apply Subtype.ext
        have hφ1 : ‖(φ w).1‖ = 1 := by
          have h := (φ w).2; rwa [Metric.mem_sphere, dist_zero_right] at h
        simp [φ, hφ1]
      map_one_left := fun w => by
        apply Subtype.ext
        have hw1 : ‖w.1‖ = 1 := by
          have h := w.2; rwa [Metric.mem_sphere, dist_zero_right] at h
        simp [hw1] }⟩

/-! ### Cohomology of cell attachments in degree 3 -/

private lemma mappingConeInr_factors_Aimg {p : ℕ} {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] (g : C(Sphere p, Y)) :
    ∃ (e : SingCohomology { z : MappingCone g // z ∈ Aimg g (1 / 4) } 3 ≃ₗ[ZMod 2] SingCohomology Y 3),
      cohomologyMap (mappingConeInr g) 3 =
        e.toLinearMap.comp (cohomologyMap (subtypeIncl (Aimg g (1 / 4))) 3) := by
  have ha0 : (0 : ℝ) < 1 / 4 := by norm_num
  have ha1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  let iYA : C(Y, { z : MappingCone g // z ∈ Aimg g (1 / 4) }) :=
    (inclAY g (1 / 4)).comp (homeomorph_Y_Yset g).toContinuousMap
  have hbi1 : Function.Bijective (cohomologyMap (inclAY g (1 / 4)) 3) :=
    bijective_cohomologyMap_of_homotopyEquiv hiB (homotopyEquiv_A_Yset g ha0 ha1).symm 3
  have hbi2 : Function.Bijective (cohomologyMap (homeomorph_Y_Yset g).toContinuousMap 3) :=
    bijective_cohomologyMap_of_homeomorph hiB (homeomorph_Y_Yset g) 3
  have hbi : Function.Bijective (cohomologyMap iYA 3) := by
    rw [cohomologyMap_comp]
    exact hbi2.comp hbi1
  refine ⟨LinearEquiv.ofBijective (cohomologyMap iYA 3) hbi, ?_⟩
  have hcomp : (subtypeIncl (Aimg g (1 / 4))).comp iYA = mappingConeInr g := by
    ext y; rfl
  rw [← hcomp, cohomologyMap_comp]; rfl

lemma mappingCone_h3_inj {p : ℕ} (hp : 3 ≤ p) {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] (g : C(Sphere p, Y)) :
    Function.Injective (cohomologyMap (mappingConeInr g) 3) := by
  obtain ⟨e, he⟩ := mappingConeInr_factors_Aimg g
  rw [he]
  have hrel3 : Subsingleton (RelSingCohomology (MappingCone g) (Aimg g (1 / 4)) 3) :=
    rel_X_subsingleton_ne_succ hiB lesB excB sphB g
      (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by omega) 3 (by omega)
  have hrel0 : relToAbsMap (MappingCone g) (Aimg g (1 / 4)) 3 = 0 := by
    apply LinearMap.ext; intro z
    rw [@Subsingleton.elim _ hrel3 z 0, map_zero]; rfl
  have hker : LinearMap.ker (cohomologyMap (subtypeIncl (Aimg g (1 / 4))) 3) = ⊥ := by
    rw [← les_range_relToAbs lesB (MappingCone g) (Aimg g (1 / 4)) 3, hrel0]
    exact LinearMap.range_zero
  have hinj : Function.Injective (cohomologyMap (subtypeIncl (Aimg g (1 / 4))) 3) :=
    LinearMap.ker_eq_bot.mp hker
  exact e.injective.comp hinj

lemma mappingConeInr_comp_attaching_nullhomotopic {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (g : C(Sphere p, Y)) :
    ContinuousMap.Homotopic ((mappingConeInr g).comp g)
      (ContinuousMap.const (Sphere p) (Quot.mk (MappingConeRel g) (Sum.inl ⟨0, by simp⟩))) := by
  have hmem : ∀ ts : unitInterval × Sphere p,
      (1 - (ts.1 : ℝ)) • (sb p ts.2).1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 := by
    intro ts
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ts.1.2.2), norm_sb_eq_one, mul_one]
    linarith [ts.1.2.1]
  refine ⟨{
    toFun := fun ts =>
      Quot.mk (MappingConeRel g) (Sum.inl ⟨(1 - (ts.1 : ℝ)) • (sb p ts.2).1, hmem ts⟩)
    continuous_toFun :=
      (continuous_quot_mk.comp continuous_inl).comp
        (Continuous.subtype_mk
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp ((sb p).continuous.comp continuous_snd))) hmem)
    map_zero_left := fun s => by
      have hsb : (⟨(1 - ((0 : unitInterval) : ℝ)) • (sb p s).1, hmem (0, s)⟩ : ClosedBall (p + 1)) = sb p s := by
        apply Subtype.ext; simp
      dsimp only
      rw [hsb]
      exact Quot.sound (MappingConeRel.glue s)
    map_one_left := fun s => by
      dsimp only
      congr 2; apply Subtype.ext; simp }⟩

lemma mappingCone_h3_finrank_lt {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [Module.Finite (ZMod 2) (SingCohomology Y 3)]
    (g : C(Sphere 3, Y)) (hy : ∃ y : SingCohomology Y 3, cohomologyMap g 3 y ≠ 0) :
    Module.Finite (ZMod 2) (SingCohomology (MappingCone g) 3) ∧
    Module.finrank (ZMod 2) (SingCohomology (MappingCone g) 3) <
      Module.finrank (ZMod 2) (SingCohomology Y 3) := by
  have hinj : Function.Injective (cohomologyMap (mappingConeInr g) 3) :=
    mappingCone_h3_inj (by decide) g
  have hfin : Module.Finite (ZMod 2) (SingCohomology (MappingCone g) 3) :=
    Module.Finite.of_injective (cohomologyMap (mappingConeInr g) 3) hinj
  refine ⟨hfin, ?_⟩
  rcases hy with ⟨y, hyne⟩
  have hnotmem : y ∉ LinearMap.range (cohomologyMap (mappingConeInr g) 3) := by
    rintro ⟨z, hz⟩
    obtain ⟨H⟩ := mappingConeInr_comp_attaching_nullhomotopic g
    have h0 : cohomologyMap g 3 y = 0 := by
      rw [← hz, ← LinearMap.comp_apply, ← cohomologyMap_comp, homotopy_invariance H 3]
      exact cohomologyMap_const_eq_zero_of_pos _ (by decide) z
    exact hyne h0
  have hlt_sub : LinearMap.range (cohomologyMap (mappingConeInr g) 3) < ⊤ :=
    lt_top_iff_ne_top.mpr fun htop => hnotmem (by rw [htop]; trivial)
  have hfr_eq : Module.finrank (ZMod 2) (SingCohomology (MappingCone g) 3) =
      Module.finrank (ZMod 2) (LinearMap.range (cohomologyMap (mappingConeInr g) 3)) :=
    (LinearEquiv.ofInjective (cohomologyMap (mappingConeInr g) 3) hinj).finrank_eq
  rw [hfr_eq]
  exact Submodule.finrank_lt hlt_sub

/-! ### Finite-dimensionality and sphere detection of `H³(W; ℤ₂)` for `IsFinReducedCW 2 W` -/

lemma cw_h3_finite_and_detect {W : PointedSpace} (hW : IsFinReducedCW 2 W) :
    Module.Finite (ZMod 2) (SingCohomology W.space 3) ∧
    (∀ y : SingCohomology W.space 3, y ≠ 0 →
      ∃ α : C(Sphere 3, W.space), α (northPole 3) = W.base ∧ cohomologyMap α 3 y ≠ 0) := by
  induction hW with
  | @pt X hU =>
    haveI : Unique X.space := hU
    have hsub : Subsingleton (SingCohomology X.space 3) := by
      constructor; intro a b
      have hid : ContinuousMap.id X.space = ContinuousMap.const X.space X.base := by
        ext x; exact Subsingleton.elim x X.base
      have ha : a = 0 := by
        have := congrArg (fun L => L a) (by rw [← cohomologyMap_id, hid] :
          LinearMap.id = cohomologyMap (ContinuousMap.const X.space X.base) 3)
        simpa [cohomologyMap_const_eq_zero_of_pos X.base (by decide) a] using this
      have hb : b = 0 := by
        have := congrArg (fun L => L b) (by rw [← cohomologyMap_id, hid] :
          LinearMap.id = cohomologyMap (ContinuousMap.const X.space X.base) 3)
        simpa [cohomologyMap_const_eq_zero_of_pos X.base (by decide) b] using this
      rw [ha, hb]
    haveI := hsub
    exact ⟨Module.Finite.of_surjective (0 : ZMod 2 →ₗ[ZMod 2] SingCohomology X.space 3)
      (fun y => ⟨0, Subsingleton.elim _ _⟩),
      fun y hy => absurd (Subsingleton.elim y 0) hy⟩
  | @attach X hX p hp g ih =>
    haveI : CompactSpace X.space := compactSpace_finReducedCW hX
    haveI : T2Space X.space := t2Space_finReducedCW hX
    haveI : Module.Finite (ZMod 2) (SingCohomology X.space 3) := ih.1
    by_cases hp3 : 3 ≤ p
    · have hinj : Function.Injective (cohomologyMap (mappingConeInr g) 3) :=
        mappingCone_h3_inj hp3 g
      refine ⟨Module.Finite.of_injective _ hinj, fun y hy => ?_⟩
      have hy' : cohomologyMap (mappingConeInr g) 3 y ≠ 0 := fun h0 =>
        hy (hinj (h0.trans (map_zero _).symm))
      obtain ⟨α, hαbase, hαne⟩ := ih.2 _ hy'
      refine ⟨(mappingConeInr g).comp α, ?_, ?_⟩
      · change mappingConeInr g (α (northPole 3)) = mappingConeInr g X.base
        rw [hαbase]
      · rw [cohomologyMap_comp, LinearMap.comp_apply]; exact hαne
    · have hp2 : p = 2 := by omega
      subst hp2
      -- Pair LES at degree 3 for `(MappingCone g, Aimg g (1/4))`
      obtain ⟨e, he⟩ := mappingConeInr_factors_Aimg g
      have hrelFin : Module.finrank (ZMod 2) (RelSingCohomology (MappingCone g) (Aimg g (1 / 4)) 3) = 1 :=
        rel_X_finrank_succ hiB lesB excB sphB g
          (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by decide)
      have hrelFin_mod : Module.Finite (ZMod 2) (RelSingCohomology (MappingCone g) (Aimg g (1 / 4)) 3) :=
        Module.finite_of_finrank_pos (by omega)
      have hker_eq : LinearMap.ker (cohomologyMap (mappingConeInr g) 3) =
          LinearMap.range (relToAbsMap (MappingCone g) (Aimg g (1 / 4)) 3) := by
        rw [he, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr e.injective),
          les_range_relToAbs lesB]
      have hker_fin : Module.Finite (ZMod 2) (LinearMap.ker (cohomologyMap (mappingConeInr g) 3)) := by
        rw [hker_eq]; exact Module.Finite.range _
      have hker_rank_le : Module.finrank (ZMod 2) (LinearMap.ker (cohomologyMap (mappingConeInr g) 3)) ≤ 1 := by
        rw [hker_eq]
        exact (LinearMap.finrank_range_le _).trans hrelFin.le
      have hfin_MC : Module.Finite (ZMod 2) (SingCohomology (MappingCone g) 3) := by
        obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.ker (cohomologyMap (mappingConeInr g) 3))
        have hQinj : Function.Injective ((cohomologyMap (mappingConeInr g) 3).comp Q.subtype) := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro q hq
          have hqK : (q : SingCohomology (MappingCone g) 3) ∈
              LinearMap.ker (cohomologyMap (mappingConeInr g) 3) := LinearMap.mem_ker.mp hq
          have hbot : (q : SingCohomology (MappingCone g) 3) ∈ (⊥ : Submodule (ZMod 2) _) := by
            rw [← hQ.inf_eq_bot]; exact ⟨hqK, q.2⟩
          exact Subtype.ext (by simpa using hbot)
        haveI : Module.Finite (ZMod 2) Q := Module.Finite.of_injective _ hQinj
        exact Module.Finite.equiv (Submodule.prodEquivOfIsCompl _ Q hQ)
      -- Since `X` is 2-connected, `g : S² → X` is nullhomotopic; build detecting `β : S³ → MappingCone g`
      have hconn := isNConnected_finReducedCW hX
      obtain ⟨H⟩ := hconn.2 2 (by decide) (by decide) g (ContinuousMap.const (Sphere 2) X.base)
      obtain ⟨β, hβbase, hβhtpy⟩ := mappingCone_nullhomotopy_sphere g X.base H
      have hS3_nt : Nontrivial (SingCohomology (Sphere 3) 3) :=
        Module.nontrivial_of_finrank_eq_succ ((sphere_cohomology 3 (by decide) 3).1 (Or.inr rfl))
      obtain ⟨ι₃, hι₃⟩ := exists_ne (0 : SingCohomology (Sphere 3) 3)
      let z₀ : SingCohomology (MappingCone g) 3 := cohomologyMap (mappingCone_collapseS3 g) 3 ι₃
      have hz₀_ker : z₀ ∈ LinearMap.ker (cohomologyMap (mappingConeInr g) 3) := by
        rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← cohomologyMap_comp]
        have hconst : (mappingCone_collapseS3 g).comp (mappingConeInr g) =
            ContinuousMap.const X.space (northPole 3) := ContinuousMap.ext fun _ => rfl
        rw [hconst]
        exact cohomologyMap_const_eq_zero_of_pos (northPole 3) (by decide) ι₃
      have hβz₀ : cohomologyMap β 3 z₀ = ι₃ := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
        obtain ⟨Hβ⟩ := hβhtpy
        rw [homotopy_invariance Hβ 3, cohomologyMap_id, LinearMap.id_apply]
      have hz₀_ne : z₀ ≠ 0 := fun h0 => hι₃ (by rw [← hβz₀, h0, map_zero])
      refine ⟨hfin_MC, fun y hy => ?_⟩
      by_cases hyker : cohomologyMap (mappingConeInr g) 3 y = 0
      · -- `y` and `z₀` are both nonzero in `ker` of `finrank ≤ 1` over `ZMod 2`, so `y = z₀`
        have hy_mem : y ∈ LinearMap.ker (cohomologyMap (mappingConeInr g) 3) := hyker
        have hkr1 : Module.finrank (ZMod 2) (LinearMap.ker (cohomologyMap (mappingConeInr g) 3)) = 1 := by
          have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.ker (cohomologyMap (mappingConeInr g) 3)) :=
            Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨z₀, hz₀_ker⟩, fun h => hz₀_ne (congrArg Subtype.val h)⟩
          omega
        have hli : LinearIndependent (ZMod 2) (fun _ : Unit => (⟨z₀, hz₀_ker⟩ : LinearMap.ker (cohomologyMap (mappingConeInr g) 3))) :=
          linearIndependent_unique _ (fun h => hz₀_ne (congrArg Subtype.val h))
        have htop : Submodule.span (ZMod 2)
            (Set.range (fun _ : Unit => (⟨z₀, hz₀_ker⟩ : LinearMap.ker (cohomologyMap (mappingConeInr g) 3)))) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [finrank_span_eq_card hli, Fintype.card_unit, hkr1]
        have hmem : (⟨y, hy_mem⟩ : LinearMap.ker (cohomologyMap (mappingConeInr g) 3)) ∈
            Submodule.span (ZMod 2)
              (Set.range (fun _ : Unit => (⟨z₀, hz₀_ker⟩ : LinearMap.ker (cohomologyMap (mappingConeInr g) 3)))) := by
          rw [htop]; trivial
        rw [Set.range_const, Submodule.mem_span_singleton] at hmem
        rcases hmem with ⟨c, hc⟩
        have hyc : c • z₀ = y := congrArg Subtype.val hc
        fin_cases c
        · exfalso; change (0 : ZMod 2) • z₀ = y at hyc; rw [zero_smul] at hyc; exact hy hyc.symm
        · change (1 : ZMod 2) • z₀ = y at hyc; rw [one_smul] at hyc; subst hyc
          exact ⟨β, hβbase, by change cohomologyMap β 3 z₀ ≠ 0; rw [hβz₀]; exact hι₃⟩
      · obtain ⟨α, hαbase, hαne⟩ := ih.2 _ hyker
        refine ⟨(mappingConeInr g).comp α, ?_, ?_⟩
        · change mappingConeInr g (α (northPole 3)) = mappingConeInr g X.base
          rw [hαbase]
        · rw [cohomologyMap_comp, LinearMap.comp_apply]; exact hαne

/-! ### Finite-dimensional duality: separating `y ∉ ℤ₂·u` by a pointed `S³ → W` -/

lemma cw_h3_exists_killing_sphere {W : PointedSpace} (hW : IsFinReducedCW 2 W)
    (u y : SingCohomology W.space 3) (hnot : ¬ ∃ a : ZMod 2, y = a • u) :
    ∃ α : C(Sphere 3, W.space),
      α (northPole 3) = W.base ∧ cohomologyMap α 3 u = 0 ∧ cohomologyMap α 3 y ≠ 0 := by
  have hfd := cw_h3_finite_and_detect hW
  haveI : Module.Finite (ZMod 2) (SingCohomology W.space 3) := hfd.1
  have hS3_fr : Module.finrank (ZMod 2) (SingCohomology (Sphere 3) 3) = 1 :=
    (sphere_cohomology 3 (by decide) 3).1 (Or.inr rfl)
  haveI : Module.Finite (ZMod 2) (SingCohomology (Sphere 3) 3) :=
    Module.finite_of_finrank_pos (by omega)
  have hS3_nt : Nontrivial (SingCohomology (Sphere 3) 3) :=
    Module.nontrivial_of_finrank_eq_succ hS3_fr
  obtain ⟨ι₃, hι₃⟩ := exists_ne (0 : SingCohomology (Sphere 3) 3)
  let eS3 : SingCohomology (Sphere 3) 3 ≃ₗ[ZMod 2] ZMod 2 := by
    let f : ZMod 2 →ₗ[ZMod 2] SingCohomology (Sphere 3) 3 := LinearMap.toSpanSingleton (ZMod 2) _ ι₃
    have hinj : Function.Injective f := by
      intro a b hab
      have h1 : (a - b) • ι₃ = 0 := by
        simpa [f, sub_smul] using sub_eq_zero.mpr hab
      rcases smul_eq_zero.mp h1 with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact absurd h0 hι₃
    have hsurj : Function.Surjective f := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [(LinearEquiv.ofInjective f hinj).finrank_eq.symm, Module.finrank_self, hS3_fr]
    exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).symm
  -- Subspace `S ⊆ Dual (H³(W))` of pullbacks `eS3 ∘ α^*` for pointed `α : S³ → W`
  let S : Submodule (ZMod 2) (Module.Dual (ZMod 2) (SingCohomology W.space 3)) :=
    { carrier := { φ | ∃ α : C(Sphere 3, W.space), α (northPole 3) = W.base ∧
        φ = eS3.toLinearMap.comp (cohomologyMap α 3) }
      add_mem' := by
        rintro φ₁ φ₂ ⟨α₁, hα₁, rfl⟩ ⟨α₂, hα₂, rfl⟩
        refine ⟨sphereSum W.base α₁ α₂ hα₁ hα₂, sphereSum_northPole W.base α₁ α₂ hα₁ hα₂, ?_⟩
        ext z
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          sphereSum_cohomologyMap, map_add]
      zero_mem' := by
        refine ⟨ContinuousMap.const (Sphere 3) W.base, rfl, ?_⟩
        ext z
        simp only [LinearMap.zero_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          cohomologyMap_const_eq_zero_of_pos W.base (by decide) z, map_zero]
      smul_mem' := by
        rintro c φ ⟨α, hα, rfl⟩
        fin_cases c
        · change (0 : ZMod 2) • _ ∈ _
          rw [zero_smul]
          refine ⟨ContinuousMap.const (Sphere 3) W.base, rfl, ?_⟩
          ext z
          simp only [LinearMap.zero_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
            cohomologyMap_const_eq_zero_of_pos W.base (by decide) z, map_zero]
        · change (1 : ZMod 2) • _ ∈ _
          rw [one_smul]; exact ⟨α, hα, rfl⟩ }
  -- `S = ⊤` because `S` separates all nonzero elements of `H³(W)`
  have hStop : S = ⊤ := by
    let ev : SingCohomology W.space 3 →ₗ[ZMod 2] Module.Dual (ZMod 2) S :=
      { toFun := fun z =>
          { toFun := fun φ => φ.1 z
            map_add' := fun φ₁ φ₂ => rfl
            map_smul' := fun c φ => rfl }
        map_add' := fun z₁ z₂ => by ext φ; exact map_add φ.1 z₁ z₂
        map_smul' := fun c z => by ext φ; exact map_smul φ.1 c z }
    have hev_inj : Function.Injective ev := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      by_contra hzne
      obtain ⟨α, hαbase, hαne⟩ := hfd.2 z hzne
      have hφmem : eS3.toLinearMap.comp (cohomologyMap α 3) ∈ S := ⟨α, hαbase, rfl⟩
      have h0 : ev z ⟨eS3.toLinearMap.comp (cohomologyMap α 3), hφmem⟩ = 0 := by
        rw [LinearMap.mem_ker.mp hz]; rfl
      exact hαne (eS3.injective (h0.trans (map_zero eS3).symm))
    have hle1 : Module.finrank (ZMod 2) (SingCohomology W.space 3) ≤ Module.finrank (ZMod 2) S := by
      have h1 := LinearMap.finrank_le_finrank_of_injective hev_inj
      rwa [Subspace.dual_finrank_eq] at h1
    have hle2 : Module.finrank (ZMod 2) S ≤ Module.finrank (ZMod 2) (SingCohomology W.space 3) := by
      have h1 := Submodule.finrank_le S
      rwa [Subspace.dual_finrank_eq] at h1
    apply Submodule.eq_top_of_finrank_eq
    rw [Subspace.dual_finrank_eq]
    exact le_antisymm hle2 hle1
  -- Construct a dual functional `ψ` with `ψ u = 0` and `ψ y = 1` via complement of `span {qy}`
  let K := Submodule.span (ZMod 2) ({u} : Set (SingCohomology W.space 3))
  have hy_not_span : y ∉ K := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨a, rfl⟩
    exact hnot ⟨a, rfl⟩
  let qy : SingCohomology W.space 3 ⧸ K := Submodule.Quotient.mk y
  have hqy_ne : qy ≠ 0 := fun h0 => hy_not_span ((Submodule.Quotient.mk_eq_zero K).mp h0)
  let L := Submodule.span (ZMod 2) ({qy} : Set (SingCohomology W.space 3 ⧸ K))
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl L
  let eL : ZMod 2 ≃ₗ[ZMod 2] L := by
    let fL : ZMod 2 →ₗ[ZMod 2] L :=
      { toFun := fun a => ⟨a • qy, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩⟩
        map_add' := fun a b => Subtype.ext (add_smul a b qy)
        map_smul' := fun a b => Subtype.ext (smul_assoc a b qy) }
    refine LinearEquiv.ofBijective fL ⟨?_, ?_⟩
    · intro a b hab
      have h1 : (a - b) • qy = 0 := by
        simpa [sub_smul] using sub_eq_zero.mpr (congrArg Subtype.val hab)
      rcases smul_eq_zero.mp h1 with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact absurd h0 hqy_ne
    · rintro ⟨v, hv⟩
      rcases Submodule.mem_span_singleton.mp hv with ⟨a, rfl⟩
      exact ⟨a, rfl⟩
  let eLC : (L × C) ≃ₗ[ZMod 2] (SingCohomology W.space 3 ⧸ K) := Submodule.prodEquivOfIsCompl L C hC
  let ψq : Module.Dual (ZMod 2) (SingCohomology W.space 3 ⧸ K) :=
    eL.symm.toLinearMap.comp ((LinearMap.fst (ZMod 2) L C).comp eLC.symm.toLinearMap)
  have hψq : ψq qy = 1 := by
    have hqy_mem : qy ∈ L := Submodule.subset_span (Set.mem_singleton qy)
    have heLC_apply : eLC (⟨qy, hqy_mem⟩, 0) = qy := by
      change (qy : SingCohomology W.space 3 ⧸ K) + 0 = qy; rw [add_zero]
    have hsymm : eLC.symm qy = (⟨qy, hqy_mem⟩, 0) :=
      eLC.injective (by rw [LinearEquiv.apply_symm_apply, heLC_apply])
    change eL.symm ((LinearMap.fst (ZMod 2) L C) (eLC.symm qy)) = 1
    rw [hsymm]
    change eL.symm ⟨qy, hqy_mem⟩ = 1
    apply eL.injective
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.ext (one_smul (ZMod 2) qy).symm
  let ψ : Module.Dual (ZMod 2) (SingCohomology W.space 3) := ψq.comp (Submodule.mkQ K)
  have hψmem : ψ ∈ S := by rw [hStop]; trivial
  rcases hψmem with ⟨α, hαbase, hαeq⟩
  refine ⟨α, hαbase, ?_, ?_⟩
  · apply eS3.injective
    rw [map_zero]
    have h1 : ψ u = 0 := by
      change ψq (Submodule.Quotient.mk u) = 0
      rw [(Submodule.Quotient.mk_eq_zero K).mpr (Submodule.subset_span (Set.mem_singleton u)), map_zero]
    simpa [hαeq] using h1
  · intro h0
    have h1 : ψ y = 1 := hψq
    rw [hαeq, LinearMap.comp_apply, h0, map_zero] at h1
    exact zero_ne_one h1

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.CellCoho
