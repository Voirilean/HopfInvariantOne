import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.SimplexBdry

/-!
# Radial Nullhomotopy Extension from `∂Δ^{d+1}` to `Δ^{d+1}`

Constructs `extendFromBdry`: any continuous map `g : ∂Δ^{d+1} → F` whose transport
along `bdryHomeoSphere d` is homotopic to `const x₀` extends continuously to `Δ^{d+1} → F`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal

/-- Normalized radial parameter `t(x) = (d + 2) * min_i x_i ∈ [0, 1]`. -/
private noncomputable def radialTime (d : ℕ) (x : StdSimplex (d + 1)) : unitInterval :=
  ⟨((d + 2 : ℕ) : ℝ) * minCoord x,
    ⟨mul_nonneg (Nat.cast_nonneg _) (minCoord_nonneg x), minCoord_mul_le_one x⟩⟩

private lemma continuous_radialTime (d : ℕ) : Continuous (radialTime d) :=
  Continuous.subtype_mk (continuous_const.mul (continuous_minCoord (d + 1))) _

/-- Radial projection from the barycenter onto `∂Δ^{d+1}` for `x ≠ b_{d+1}`. -/
private noncomputable def radialProj {d : ℕ} (x : StdSimplex (d + 1))
    (hx : x ≠ barycenter (d + 1)) : SimplexBdry (d + 1) := by
  have hlt : ((d + 2 : ℕ) : ℝ) * minCoord x < 1 :=
    lt_of_le_of_ne (minCoord_mul_le_one x) (fun h => hx ((minCoord_mul_eq_one_iff x).mp h))
  have hdenom : 0 < 1 - ((d + 2 : ℕ) : ℝ) * minCoord x := sub_pos.mpr hlt
  refine ⟨⟨fun i => ⟨((x.1 i : ℝ) - minCoord x) / (1 - ((d + 2 : ℕ) : ℝ) * minCoord x),
      div_nonneg (sub_nonneg.mpr (minCoord_le x i)) (le_of_lt hdenom)⟩, ?_⟩, ?_⟩
  · apply NNReal.eq
    simp only [NNReal.coe_sum, NNReal.coe_one, NNReal.coe_mk]
    change (∑ i : Fin (d + 2),
      ((x.1 i : ℝ) - minCoord x) / (1 - ((d + 2 : ℕ) : ℝ) * minCoord x)) = 1
    rw [← Finset.sum_div, Finset.sum_sub_distrib, stdSimplex_sum_coe,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact div_self (ne_of_gt hdenom)
  · obtain ⟨i, hi⟩ := exists_coord_eq_minCoord x
    refine ⟨i, NNReal.eq ?_⟩
    show ((x.1 i : ℝ) - minCoord x) / (1 - ((d + 2 : ℕ) : ℝ) * minCoord x) = 0
    rw [hi, sub_self, zero_div]

private lemma radialProj_of_bdry {d : ℕ} (x : SimplexBdry (d + 1)) :
    radialProj x.1 (bdry_ne_barycenter x) = x := by
  have hm : minCoord x.1 = 0 := (minCoord_eq_zero_iff x.1).mpr x.2
  apply Subtype.ext
  ext i
  show ((x.1.1 i : ℝ) - minCoord x.1) / (1 - ((d + 2 : ℕ) : ℝ) * minCoord x.1) = (x.1.1 i : ℝ)
  simp [hm]

/-- Any continuous map `g : ∂Δ^{d+1} → F` whose transport to `S^d` is homotopic to the
constant map `x₀` extends to a continuous map `h : Δ^{d+1} → F`. -/
noncomputable def extendFromBdry (d : ℕ) {F : Type} [TopologicalSpace F] (x₀ : F)
    (g : C(SimplexBdry (d + 1), F))
    (hH : ContinuousMap.Homotopic
      (g.comp ((bdryHomeoSphere d).symm : C(Sphere d, SimplexBdry (d + 1))))
      (ContinuousMap.const (Sphere d) x₀)) :
    { h : C(StdSimplex (d + 1), F) // ∀ x : SimplexBdry (d + 1), h x.1 = g x } := by
  classical
  let H : ContinuousMap.Homotopy
      (g.comp ((bdryHomeoSphere d).symm : C(Sphere d, SimplexBdry (d + 1))))
      (ContinuousMap.const (Sphere d) x₀) := Classical.choice hH
  let hfun : StdSimplex (d + 1) → F := fun x =>
    if hx : x = barycenter (d + 1) then x₀
    else H (radialTime d x, bdryHomeoSphere d (radialProj x hx))
  have hcont : Continuous hfun := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = barycenter (d + 1)
    · subst hx
      rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem]
      intro U hU
      have hxb : hfun (barycenter (d + 1)) = x₀ := dif_pos rfl
      rw [hxb] at hU
      obtain ⟨V, hVU, hVopen, hx0V⟩ := mem_nhds_iff.mp hU
      have htube : ({(1 : unitInterval)} : Set unitInterval) ×ˢ (Set.univ : Set (Sphere d)) ⊆
          H ⁻¹' V := by
        rintro ⟨t, u⟩ ⟨ht, _⟩
        rw [Set.mem_singleton_iff] at ht
        subst ht
        change H (1, u) ∈ V
        simpa [H.map_one_left] using hx0V
      obtain ⟨W₁, W₂, hW₁_open, _, h1W₁, hunivW₂, hWsub⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_univ
          (hVopen.preimage H.continuous) htube
      have h1mem : (1 : unitInterval) ∈ W₁ := h1W₁ rfl
      have htb : radialTime d (barycenter (d + 1)) = 1 := by
        apply Subtype.ext
        exact (minCoord_mul_eq_one_iff (barycenter (d + 1))).mpr rfl
      have hpre : (radialTime d) ⁻¹' W₁ ∈ nhds (barycenter (d + 1)) := by
        refine (hW₁_open.preimage (continuous_radialTime d)).mem_nhds ?_
        show radialTime d (barycenter (d + 1)) ∈ W₁
        rw [htb]
        exact h1mem
      filter_upwards [hpre] with y hy
      dsimp only [hfun]
      by_cases hyb : y = barycenter (d + 1)
      · rw [dif_pos hyb]
        exact hVU hx0V
      · rw [dif_neg hyb]
        exact hVU (hWsub ⟨hy, hunivW₂ (Set.mem_univ _)⟩)
    · let U : Set (StdSimplex (d + 1)) := { y | y ≠ barycenter (d + 1) }
      have hUopen : IsOpen U := isClosed_singleton.isOpen_compl
      have hUmem : U ∈ nhds x := hUopen.mem_nhds hx
      have hproj_cont : Continuous (fun y : U => radialProj y.1 y.2) := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        refine continuous_pi (fun i => Continuous.subtype_mk ?_ _)
        have hnum : Continuous (fun y : U => (y.1.1 i : ℝ) - minCoord y.1) :=
          (NNReal.continuous_coe.comp ((continuous_apply i).comp
            (continuous_subtype_val.comp continuous_subtype_val))).sub
            ((continuous_minCoord (d + 1)).comp continuous_subtype_val)
        have hden : Continuous (fun y : U => 1 - ((d + 2 : ℕ) : ℝ) * minCoord y.1) :=
          continuous_const.sub (continuous_const.mul
            ((continuous_minCoord (d + 1)).comp continuous_subtype_val))
        refine hnum.div hden (fun y => ?_)
        have hlt : ((d + 2 : ℕ) : ℝ) * minCoord y.1 < 1 :=
          lt_of_le_of_ne (minCoord_mul_le_one y.1) (fun h => y.2 ((minCoord_mul_eq_one_iff y.1).mp h))
        linarith
      have hcontU : ContinuousOn hfun U := by
        rw [continuousOn_iff_continuous_restrict]
        have heq : U.restrict hfun = fun y : U =>
            H (radialTime d y.1, bdryHomeoSphere d (radialProj y.1 y.2)) := by
          ext y
          exact dif_neg y.2
        rw [heq]
        exact H.continuous.comp
          (Continuous.prod_mk
            ((continuous_radialTime d).comp continuous_subtype_val)
            ((bdryHomeoSphere d).continuous.comp hproj_cont))
      exact hcontU.continuousAt hUmem
  refine ⟨⟨hfun, hcont⟩, fun x => ?_⟩
  show hfun x.1 = g x
  dsimp only [hfun]
  rw [dif_neg (bdry_ne_barycenter x), radialProj_of_bdry x]
  have ht0 : radialTime d x.1 = 0 := by
    apply Subtype.ext
    show ((d + 2 : ℕ) : ℝ) * minCoord x.1 = 0
    rw [(minCoord_eq_zero_iff x.1).mpr x.2, mul_zero]
  rw [ht0]
  have h0 : H (0, bdryHomeoSphere d x) =
      (g.comp ((bdryHomeoSphere d).symm : C(Sphere d, SimplexBdry (d + 1)))) (bdryHomeoSphere d x) :=
    H.map_zero_left (bdryHomeoSphere d x)
  rw [h0]
  change g ((bdryHomeoSphere d).symm (bdryHomeoSphere d x)) = g x
  rw [(bdryHomeoSphere d).symm_apply_apply]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish
