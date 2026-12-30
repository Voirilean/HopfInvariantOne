import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.SimplexRetract

/-!
# Tube-Lemma Gluing of Simplex Homotopies

Given `H₁, H₂ : C(I × Δ^{k+1}, Z)` with `H₂(0, u) = H₁(1, u)` and `H₂(s, u) = H₁(1, u)`
for all `u ∈ ∂Δ^{k+1}`, glues them into a continuous homotopy `tubeGlue H₁ H₂` that equals
`H₁` along `∂Δ^{k+1}` and ends in `A` at `t = 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

open HopfInvariantOne.Specs.SingularCohomology

noncomputable section

private def clampUnit (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma continuous_clampUnit : Continuous clampUnit :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private lemma clampUnit_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (clampUnit x : ℝ) = x := by
  change max 0 (min 1 x) = x
  rw [min_eq_right h1, max_eq_right h0]

def tubeGlue {Z : Type} [TopologicalSpace Z] {k : ℕ}
    (H₁ H₂ : C(unitInterval × StdSimplex (k + 1), Z))
    (hmatch : ∀ u, H₂ (0, u) = H₁ (1, u))
    (hstat : ∀ s u, u ∈ simplexBoundary k → H₂ (s, u) = H₁ (1, u)) :
    C(unitInterval × StdSimplex (k + 1), Z) where
  toFun p :=
    if (p.1 : ℝ) ≤ 1 - minCoord p.2 then
      H₁ (clampUnit ((p.1 : ℝ) / (1 - minCoord p.2)), p.2)
    else
      H₂ (clampUnit (((p.1 : ℝ) - (1 - minCoord p.2)) / minCoord p.2), p.2)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, u₀⟩
    let f₁ : unitInterval × StdSimplex (k + 1) → Z :=
      fun p => H₁ (clampUnit ((p.1 : ℝ) / (1 - minCoord p.2)), p.2)
    let f₂ : unitInterval × StdSimplex (k + 1) → Z :=
      fun p => H₂ (clampUnit (((p.1 : ℝ) - (1 - minCoord p.2)) / minCoord p.2), p.2)
    have hf₁_cont : Continuous f₁ :=
      H₁.continuous.comp ((continuous_clampUnit.comp ((continuous_subtype_val.comp continuous_fst).div
        (continuous_const.sub ((continuous_minCoord k).comp continuous_snd))
        (fun p => by dsimp only [Function.comp_apply]; linarith [minCoord_le_half p.2]))).prod_mk
        continuous_snd)
    by_cases hlt : (t₀ : ℝ) < 1 - minCoord u₀
    · have hopen : IsOpen {p : unitInterval × StdSimplex (k + 1) | (p.1 : ℝ) < 1 - minCoord p.2} :=
        isOpen_lt (continuous_subtype_val.comp continuous_fst)
          (continuous_const.sub ((continuous_minCoord k).comp continuous_snd))
      have hev : (fun p => if (p.1 : ℝ) ≤ 1 - minCoord p.2 then f₁ p else f₂ p) =ᶠ[nhds (t₀, u₀)] f₁ := by
        filter_upwards [hopen.mem_nhds hlt] with p hp
        exact if_pos (le_of_lt hp)
      exact hf₁_cont.continuousAt.congr hev.symm
    · by_cases hm : 0 < minCoord u₀
      · have hopen : IsOpen {p : unitInterval × StdSimplex (k + 1) | 0 < minCoord p.2} :=
          isOpen_lt continuous_const ((continuous_minCoord k).comp continuous_snd)
        have hcont_on : ContinuousOn (fun p => if (p.1 : ℝ) ≤ 1 - minCoord p.2 then f₁ p else f₂ p)
            {p | 0 < minCoord p.2} := by
          rw [continuousOn_iff_continuous_restrict]
          refine Continuous.if_le (hf₁_cont.comp continuous_subtype_val) ?_
            ((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val)
            ((continuous_const.sub ((continuous_minCoord k).comp continuous_snd)).comp
              continuous_subtype_val) ?_
          · refine H₂.continuous.comp ((continuous_clampUnit.comp ?_).prod_mk
              (continuous_snd.comp continuous_subtype_val))
            exact (((continuous_subtype_val.comp continuous_fst).sub
              (continuous_const.sub ((continuous_minCoord k).comp continuous_snd))).comp
              continuous_subtype_val).div
              (((continuous_minCoord k).comp continuous_snd).comp continuous_subtype_val)
              (fun p => ne_of_gt p.2)
          · rintro ⟨p, _⟩ heq
            dsimp only [Function.comp_apply] at heq
            have h1 : clampUnit ((p.1 : ℝ) / (1 - minCoord p.2)) = 1 := by
              apply Subtype.ext
              rw [heq, div_self (by linarith [minCoord_le_half p.2])]
              exact clampUnit_of_mem (by norm_num) le_rfl
            have h2 : clampUnit (((p.1 : ℝ) - (1 - minCoord p.2)) / minCoord p.2) = 0 := by
              apply Subtype.ext
              rw [heq, sub_self, zero_div]
              exact clampUnit_of_mem le_rfl (by norm_num)
            simp only [f₁, f₂, h1, h2, hmatch]
        exact hcont_on.continuousAt (hopen.mem_nhds hm)
      · have hm0 : minCoord u₀ = 0 := le_antisymm (le_of_not_gt hm) (minCoord_nonneg u₀)
        have ht1 : (t₀ : ℝ) = 1 := le_antisymm t₀.2.2 (by linarith)
        have hu₀ : u₀ ∈ simplexBoundary k := (minCoord_eq_zero_iff u₀).mp hm0
        rw [continuousAt_def]
        intro W hW
        have hval : (if (t₀ : ℝ) ≤ 1 - minCoord u₀ then f₁ (t₀, u₀) else f₂ (t₀, u₀)) =
            H₁ (1, u₀) := by
          rw [if_pos (by linarith)]
          have hc : clampUnit ((t₀ : ℝ) / (1 - minCoord u₀)) = 1 := by
            apply Subtype.ext; rw [ht1, hm0, sub_zero, div_one]
            exact clampUnit_of_mem (by norm_num) le_rfl
          simp only [f₁, hc]
        rw [hval] at hW
        obtain ⟨W₀, hW₀_sub, hW₀_open, hW₀_mem⟩ := mem_nhds_iff.mp hW
        have hV₁ : f₁ ⁻¹' W₀ ∈ nhds (t₀, u₀) := by
          refine hf₁_cont.continuousAt.preimage_mem_nhds ?_
          have hc : clampUnit ((t₀ : ℝ) / (1 - minCoord u₀)) = 1 := by
            apply Subtype.ext; rw [ht1, hm0, sub_zero, div_one]
            exact clampUnit_of_mem (by norm_num) le_rfl
          simpa [f₁, hc] using hW₀_open.mem_nhds hW₀_mem
        have htube : Set.univ ×ˢ ({u₀} : Set (StdSimplex (k + 1))) ⊆ H₂ ⁻¹' W₀ := by
          rintro ⟨s, u⟩ ⟨_, hu⟩
          rw [Set.mem_singleton_iff] at hu
          subst hu
          show H₂ (s, u) ∈ W₀
          rw [hstat s u hu₀]
          exact hW₀_mem
        obtain ⟨U₁, U₂, _, hU₂_open, hU₁_univ, hu₀U₂, hU_sub⟩ :=
          generalized_tube_lemma isCompact_univ isCompact_singleton
            (hW₀_open.preimage H₂.continuous) htube
        have hV₂ : (Set.univ ×ˢ U₂ : Set (unitInterval × StdSimplex (k + 1))) ∈ nhds (t₀, u₀) :=
          prod_mem_nhds Filter.univ_mem (hU₂_open.mem_nhds (hu₀U₂ rfl))
        filter_upwards [Filter.inter_mem hV₁ hV₂] with p ⟨hp₁, _, hp₂⟩
        apply hW₀_sub
        dsimp only
        by_cases hle : (p.1 : ℝ) ≤ 1 - minCoord p.2
        · rw [if_pos hle]; exact hp₁
        · rw [if_neg hle]
          exact hU_sub ⟨hU₁_univ (Set.mem_univ _), hp₂⟩

lemma tubeGlue_zero {Z : Type} [TopologicalSpace Z] {k : ℕ}
    (H₁ H₂ : C(unitInterval × StdSimplex (k + 1), Z))
    (hmatch : ∀ u, H₂ (0, u) = H₁ (1, u))
    (hstat : ∀ s u, u ∈ simplexBoundary k → H₂ (s, u) = H₁ (1, u))
    (u : StdSimplex (k + 1)) :
    tubeGlue H₁ H₂ hmatch hstat (0, u) = H₁ (0, u) := by
  change (if ((0 : unitInterval) : ℝ) ≤ 1 - minCoord u then _ else _) = _
  simp only [Set.Icc.coe_zero]
  rw [if_pos (by linarith [minCoord_le_half u])]
  have hc : clampUnit ((0 : ℝ) / (1 - minCoord u)) = 0 := by
    apply Subtype.ext; rw [zero_div]; exact clampUnit_of_mem le_rfl (by norm_num)
  rw [hc]

lemma tubeGlue_one_mem {Z : Type} [TopologicalSpace Z] {A : Set Z} {k : ℕ}
    (H₁ H₂ : C(unitInterval × StdSimplex (k + 1), Z))
    (hmatch : ∀ u, H₂ (0, u) = H₁ (1, u))
    (hstat : ∀ s u, u ∈ simplexBoundary k → H₂ (s, u) = H₁ (1, u))
    (h1A : ∀ u ∈ simplexBoundary k, H₁ (1, u) ∈ A)
    (h2A : ∀ u, H₂ (1, u) ∈ A) (u : StdSimplex (k + 1)) :
    tubeGlue H₁ H₂ hmatch hstat (1, u) ∈ A := by
  change (if ((1 : unitInterval) : ℝ) ≤ 1 - minCoord u then _ else _) ∈ A
  simp only [Set.Icc.coe_one]
  by_cases hle : (1 : ℝ) ≤ 1 - minCoord u
  · rw [if_pos hle]
    have hm0 : minCoord u = 0 := le_antisymm (by linarith) (minCoord_nonneg u)
    have hc : clampUnit ((1 : ℝ) / (1 - minCoord u)) = 1 := by
      apply Subtype.ext; rw [hm0, sub_zero, div_one]; exact clampUnit_of_mem (by norm_num) le_rfl
    rw [hc]
    exact h1A u ((minCoord_eq_zero_iff u).mp hm0)
  · rw [if_neg hle]
    have hm : 0 < minCoord u := by linarith
    have hc : clampUnit (((1 : ℝ) - (1 - minCoord u)) / minCoord u) = 1 := by
      apply Subtype.ext
      rw [sub_sub_cancel, div_self (ne_of_gt hm)]
      exact clampUnit_of_mem (by norm_num) le_rfl
    rw [hc]
    exact h2A u

lemma tubeGlue_boundary {Z : Type} [TopologicalSpace Z] {k : ℕ}
    (H₁ H₂ : C(unitInterval × StdSimplex (k + 1), Z))
    (hmatch : ∀ u, H₂ (0, u) = H₁ (1, u))
    (hstat : ∀ s u, u ∈ simplexBoundary k → H₂ (s, u) = H₁ (1, u))
    (t : unitInterval) {u : StdSimplex (k + 1)} (hu : u ∈ simplexBoundary k) :
    tubeGlue H₁ H₂ hmatch hstat (t, u) = H₁ (t, u) := by
  have hm0 : minCoord u = 0 := (minCoord_eq_zero_iff u).mpr hu
  change (if (t : ℝ) ≤ 1 - minCoord u then _ else _) = _
  rw [hm0, sub_zero, if_pos t.2.2]
  have hc : clampUnit ((t : ℝ) / 1) = t := by
    apply Subtype.ext; rw [div_one]; exact clampUnit_of_mem t.2.1 t.2.2
  rw [hc]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
