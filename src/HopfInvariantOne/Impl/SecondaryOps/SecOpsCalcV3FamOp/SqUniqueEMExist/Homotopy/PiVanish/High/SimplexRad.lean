import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProdHomeo
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.Main

/-!
# Simplex Compactness, Boundary, and Radial Projection

Proves compactness of `StdSimplex d`, defines the boundary `simpBoundary d`,
constructs the barycentric radial projection `radProj` and radial cone extension `radExtend`,
and proves basic face-coordinate and factorization lemmas.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexRad

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor

/-- Boundary of `StdSimplex d`: points with at least one zero coordinate. -/
def simpBoundary (d : ℕ) : Set (StdSimplex d) :=
  { t | ∃ i : Fin (d + 1), t.1 i = 0 }

lemma isClosed_simpBoundary (d : ℕ) : IsClosed (simpBoundary d) := by
  have hEq : simpBoundary d = ⋃ i : Fin (d + 1), { t : StdSimplex d | t.1 i = 0 } := by
    ext t; simp [simpBoundary]
  rw [hEq]
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const

/-- `StdSimplex d` is compact (closed subset of `[0, 1]^{d+1}`). -/
instance instCompactSpaceStdSimplex (d : ℕ) : CompactSpace (StdSimplex d) := by
  let emb : StdSimplex d → (Fin (d + 1) → unitInterval) := fun t i =>
    ⟨(t.1 i : ℝ), ⟨NNReal.coe_nonneg _, by
      have hle : (t.1 i : ℝ) ≤ ∑ j : Fin (d + 1), (t.1 j : ℝ) :=
        Finset.single_le_sum (fun j _ => NNReal.coe_nonneg (t.1 j)) (Finset.mem_univ i)
      have hsum : ∑ j : Fin (d + 1), (t.1 j : ℝ) = 1 := by
        simpa [NNReal.coe_sum] using congrArg NNReal.toReal t.2
      linarith⟩⟩
  let rev : (Fin (d + 1) → unitInterval) → (Fin (d + 1) → NNReal) := fun f i =>
    ⟨(f i : ℝ), (f i).2.1⟩
  have hemb_cont : Continuous emb :=
    continuous_pi fun i =>
      (NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
  have hrev_cont : Continuous rev :=
    continuous_pi fun i => (continuous_subtype_val.comp (continuous_apply i)).subtype_mk _
  have hclosed : IsClosed (Set.range emb) := by
    have hEq : Set.range emb = { f : Fin (d + 1) → unitInterval | ∑ i : Fin (d + 1), (f i : ℝ) = 1 } := by
      ext f; simp only [Set.mem_range, Set.mem_setOf_eq]
      constructor
      · rintro ⟨t, rfl⟩
        simpa [emb, NNReal.coe_sum] using congrArg NNReal.toReal t.2
      · intro hf
        refine ⟨⟨rev f, NNReal.coe_injective (by simpa [rev, NNReal.coe_sum] using hf)⟩, ?_⟩
        ext i; rfl
    rw [hEq]
    exact isClosed_eq (continuous_finset_sum _ fun i _ =>
      continuous_subtype_val.comp (continuous_apply i)) continuous_const
  have hcomp_range : IsCompact (Set.range emb) := hclosed.isCompact
  have htop : Topology.IsInducing emb := by
    refine Topology.isInducing_iff_nhds.mpr fun t => le_antisymm
      (hemb_cont.continuousAt.tendsto.le_comap) ?_
    have hcomp : rev ∘ emb = Subtype.val := by ext x i; rfl
    have hsub : Topology.IsInducing (Subtype.val : StdSimplex d → Fin (d + 1) → NNReal) :=
      Topology.IsInducing.subtypeVal
    rw [hsub.nhds_eq_comap, ← hcomp, ← Filter.comap_comap]
    exact Filter.comap_mono hrev_cont.continuousAt.tendsto.le_comap
  have huniv : emb ⁻¹' Set.range emb = Set.univ := by ext x; simp
  refine isCompact_univ_iff.mp ?_
  rw [← huniv]
  exact htop.isCompact_preimage' hcomp_range (by simp)

/-- Minimum coordinate of a point in `StdSimplex d`. -/
noncomputable def minCoord {d : ℕ} (t : StdSimplex d) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (d + 1) => (t.1 i : ℝ))

lemma continuous_minCoord (d : ℕ) : Continuous (minCoord (d := d)) := by
  have hfin : ∀ (s : Finset (Fin (d + 1))) (hs : s.Nonempty),
      Continuous (fun t : StdSimplex d => s.inf' hs (fun i => (t.1 i : ℝ))) := by
    intro s hs
    refine Finset.Nonempty.cons_induction (fun a => ?_) (fun a s ha hs ih => ?_) hs
    · simp only [Finset.inf'_singleton]
      exact NNReal.continuous_coe.comp ((continuous_apply a).comp continuous_subtype_val)
    · convert (NNReal.continuous_coe.comp ((continuous_apply a).comp continuous_subtype_val)).min ih using 1
      ext t; exact Finset.inf'_cons hs _
  exact hfin Finset.univ Finset.univ_nonempty

lemma minCoord_le {d : ℕ} (t : StdSimplex d) (i : Fin (d + 1)) :
    minCoord t ≤ (t.1 i : ℝ) :=
  Finset.inf'_le (fun j : Fin (d + 1) => (t.1 j : ℝ)) (Finset.mem_univ i)

lemma minCoord_nonneg {d : ℕ} (t : StdSimplex d) : 0 ≤ minCoord t := by
  rw [minCoord, Finset.le_inf'_iff]; intro i _; exact NNReal.coe_nonneg _

lemma exists_eq_minCoord {d : ℕ} (t : StdSimplex d) :
    ∃ i : Fin (d + 1), (t.1 i : ℝ) = minCoord t := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin (d + 1) => (t.1 j : ℝ))
  exact ⟨i, hi.symm⟩

/-- Radial parameter `λ(t) = (d + 1) * min_i t_i ∈ [0, 1]`. -/
noncomputable def radLam {d : ℕ} (t : StdSimplex d) : ℝ :=
  ((d + 1 : ℕ) : ℝ) * minCoord t

lemma continuous_radLam (d : ℕ) : Continuous (radLam (d := d)) :=
  continuous_const.mul (continuous_minCoord d)

lemma radLam_le_one {d : ℕ} (t : StdSimplex d) : radLam t ≤ 1 := by
  have hsum : ∑ i : Fin (d + 1), (t.1 i : ℝ) = 1 := by
    simpa [NNReal.coe_sum] using congrArg NNReal.toReal t.2
  have hle : ∑ _i : Fin (d + 1), minCoord t ≤ ∑ i : Fin (d + 1), (t.1 i : ℝ) :=
    Finset.sum_le_sum fun i _ => minCoord_le t i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  unfold radLam; linarith

lemma radLam_eq_zero_of_mem_boundary {d : ℕ} {t : StdSimplex d} (ht : t ∈ simpBoundary d) :
    radLam t = 0 := by
  rcases ht with ⟨i, hi⟩
  have hle : minCoord t ≤ 0 := by
    have := minCoord_le t i; rw [hi] at this; exact this
  have h0 : minCoord t = 0 := le_antisymm hle (minCoord_nonneg t)
  simp [radLam, h0]

/-- Radial projection from the barycenter onto `∂Δ^d` (defined when `radLam t < 1`). -/
noncomputable def radProj {d : ℕ} (t : StdSimplex d) (ht : radLam t < 1) : StdSimplex d :=
  ⟨fun i => ⟨((t.1 i : ℝ) - minCoord t) / (1 - radLam t),
    div_nonneg (sub_nonneg.mpr (minCoord_le t i)) (sub_nonneg.mpr (le_of_lt ht))⟩,
   by
     apply NNReal.coe_injective
     have hsum : ∑ i : Fin (d + 1), (t.1 i : ℝ) = 1 := by
       simpa [NNReal.coe_sum] using congrArg NNReal.toReal t.2
     have hpos : (1 : ℝ) - radLam t ≠ 0 := ne_of_gt (sub_pos.mpr ht)
     rw [NNReal.coe_sum]
     change (∑ i : Fin (d + 1), ((t.1 i : ℝ) - minCoord t) / (1 - radLam t)) = 1
     rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
       Fintype.card_fin, nsmul_eq_mul]
     exact div_self hpos⟩

lemma radProj_mem_boundary {d : ℕ} (t : StdSimplex d) (ht : radLam t < 1) :
    radProj t ht ∈ simpBoundary d := by
  obtain ⟨i, hi⟩ := exists_eq_minCoord t
  refine ⟨i, NNReal.coe_injective ?_⟩
  change ((t.1 i : ℝ) - minCoord t) / (1 - radLam t) = 0
  rw [hi, sub_self, zero_div]

lemma radProj_eq_self {d : ℕ} {t : StdSimplex d} (hbd : t ∈ simpBoundary d) (ht : radLam t < 1) :
    radProj t ht = t := by
  have hlam : radLam t = 0 := radLam_eq_zero_of_mem_boundary hbd
  have hm : minCoord t = 0 := by
    have hpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    unfold radLam at hlam; nlinarith
  apply Subtype.ext; funext i; apply NNReal.coe_injective
  change ((t.1 i : ℝ) - minCoord t) / (1 - radLam t) = (t.1 i : ℝ)
  rw [hm, hlam, sub_zero, sub_zero, div_one]

lemma continuous_radProj (d : ℕ) :
    Continuous (fun u : { u : StdSimplex d // radLam u < 1 } =>
      (⟨radProj u.1 u.2, radProj_mem_boundary u.1 u.2⟩ : simpBoundary d)) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
  refine Continuous.subtype_mk ?_ _
  have hnum : Continuous (fun u : { u : StdSimplex d // radLam u < 1 } =>
      (u.1.1 i : ℝ) - minCoord u.1) :=
    (NNReal.continuous_coe.comp ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_subtype_val))).sub
      ((continuous_minCoord d).comp continuous_subtype_val)
  have hden : Continuous (fun u : { u : StdSimplex d // radLam u < 1 } =>
      1 - radLam u.1) :=
    continuous_const.sub ((continuous_radLam d).comp continuous_subtype_val)
  exact hnum.div hden fun u => ne_of_gt (sub_pos.mpr u.2)

/-- Radial cone extension of a continuous function `g : ∂Δ^{k+1} → ℝ` to `Δ^{k+1} → ℝ`. -/
noncomputable def radExtend {k : ℕ} (g : C(simpBoundary (k + 1), ℝ)) :
    C(StdSimplex (k + 1), ℝ) where
  toFun t := if ht : radLam t < 1 then (1 - radLam t) * g ⟨radProj t ht, radProj_mem_boundary t ht⟩ else 0
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : radLam t < 1
    · have hopen : IsOpen { u : StdSimplex (k + 1) | radLam u < 1 } :=
        isOpen_lt (continuous_radLam (k + 1)) continuous_const
      have hcont_sub : Continuous (fun u : { u : StdSimplex (k + 1) // radLam u < 1 } =>
          (1 - radLam u.1) * g ⟨radProj u.1 u.2, radProj_mem_boundary u.1 u.2⟩) :=
        (continuous_const.sub ((continuous_radLam (k + 1)).comp continuous_subtype_val)).mul
          (g.continuous.comp (continuous_radProj (k + 1)))
      have hcontOn : ContinuousOn (fun u => if hu : radLam u < 1 then
            (1 - radLam u) * g ⟨radProj u hu, radProj_mem_boundary u hu⟩ else 0)
          { u : StdSimplex (k + 1) | radLam u < 1 } := by
        rw [continuousOn_iff_continuous_restrict]
        convert hcont_sub using 1
        ext ⟨u, hu⟩; exact dif_pos hu
      exact hcontOn.continuousAt (hopen.mem_nhds ht)
    · have hlam1 : radLam t = 1 := le_antisymm (radLam_le_one t) (not_lt.mp ht)
      haveI : CompactSpace (simpBoundary (k + 1)) :=
        isCompact_iff_compactSpace.mp (isClosed_simpBoundary (k + 1)).isCompact
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
      have hM0 : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right M 1)
      rw [ContinuousAt, dif_neg ht, tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ u : StdSimplex (k + 1),
          ‖(if hu : radLam u < 1 then (1 - radLam u) * g ⟨radProj u hu, radProj_mem_boundary u hu⟩ else 0) - 0‖ ≤
          max M 1 * (1 - radLam u) := by
        intro u
        rw [sub_zero, Real.norm_eq_abs]
        by_cases hu : radLam u < 1
        · rw [dif_pos hu, abs_mul, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hu))]
          have hg : |g ⟨radProj u hu, radProj_mem_boundary u hu⟩| ≤ max M 1 :=
            le_trans (by simpa [Real.norm_eq_abs] using hM _ (Set.mem_univ _)) (le_max_left M 1)
          nlinarith [sub_nonneg.mpr (le_of_lt hu)]
        · rw [dif_neg hu, abs_zero]
          exact mul_nonneg hM0 (sub_nonneg.mpr (radLam_le_one u))
      have hlim : Filter.Tendsto (fun u : StdSimplex (k + 1) => max M 1 * (1 - radLam u))
          (nhds t) (nhds 0) := by
        have h1 : Filter.Tendsto (fun u : StdSimplex (k + 1) => max M 1 * (1 - radLam u))
            (nhds t) (nhds (max M 1 * (1 - radLam t))) :=
          (continuous_const.mul (continuous_const.sub (continuous_radLam (k + 1)))).continuousAt
        simpa [hlam1] using h1
      exact squeeze_zero (fun _ => norm_nonneg _) hbound hlim

lemma radExtend_boundary {k : ℕ} (g : C(simpBoundary (k + 1), ℝ))
    (t : StdSimplex (k + 1)) (ht : t ∈ simpBoundary (k + 1)) :
    radExtend g t = g ⟨t, ht⟩ := by
  have hlam : radLam t = 0 := radLam_eq_zero_of_mem_boundary ht
  have hlt : radLam t < 1 := by linarith
  change (if h : radLam t < 1 then (1 - radLam t) * g ⟨radProj t h, radProj_mem_boundary t h⟩ else 0) = _
  rw [dif_pos hlt, hlam, sub_zero, one_mul]
  congr 1; exact Subtype.ext (radProj_eq_self ht hlt)

lemma toTopMap_delta_zero {k : ℕ} (i : Fin (k + 2)) (t : StdSimplex k) :
    (SimplexCategory.toTop.map (SimplexCategory.δ i) t).1 i = 0 := by
  rw [toTopMap_apply]
  have hemp : Finset.univ.filter (fun j : Fin (k + 1) =>
      (SimplexCategory.δ i).toOrderHom j = i) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
    exact Fin.succAbove_ne i j
  rw [hemp, Finset.sum_empty]

lemma toTopMap_delta_succAbove {k : ℕ} (i : Fin (k + 2)) (t : StdSimplex k) (j : Fin (k + 1)) :
    (SimplexCategory.toTop.map (SimplexCategory.δ i) t).1 (i.succAbove j) = t.1 j := by
  rw [toTopMap_apply]
  have hsing : Finset.univ.filter (fun a : Fin (k + 1) =>
      (SimplexCategory.δ i).toOrderHom a = i.succAbove j) = {j} := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => Fin.succAbove_right_injective h, fun h => by rw [h]; rfl⟩
  rw [hsing, Finset.sum_singleton]

/-- Recover the `k`-simplex point from a `(k + 1)`-simplex point with `t.1 i = 0`. -/
def dropCoord {k : ℕ} (i : Fin (k + 2)) (t : StdSimplex (k + 1)) (hi : t.1 i = 0) :
    StdSimplex k :=
  ⟨fun j => t.1 (i.succAbove j), by
    change ∑ j : Fin (k + 1), t.1 (i.succAbove j) = 1
    have hsum : ∑ a : Fin (k + 2), t.1 a = 1 := t.2
    rw [Fin.sum_univ_succAbove _ i, hi, zero_add] at hsum; exact hsum⟩

lemma toTopMap_delta_dropCoord {k : ℕ} (i : Fin (k + 2)) (t : StdSimplex (k + 1)) (hi : t.1 i = 0) :
    SimplexCategory.toTop.map (SimplexCategory.δ i) (dropCoord i t hi) = t := by
  apply Subtype.ext; funext a
  by_cases hai : a = i
  · subst hai; rw [toTopMap_delta_zero, hi]
  · obtain ⟨b, rfl⟩ : a ∈ Set.range i.succAbove := by rw [Fin.range_succAbove]; exact hai
    exact toTopMap_delta_succAbove i (dropCoord i t hi) b

lemma dropCoord_toTopMap_delta {k : ℕ} (i : Fin (k + 2)) (t : StdSimplex k) :
    dropCoord i (SimplexCategory.toTop.map (SimplexCategory.δ i) t) (toTopMap_delta_zero i t) = t := by
  apply Subtype.ext; funext j; exact toTopMap_delta_succAbove i t j

/-- Any injective morphism `ι : [r] ↪ [k + 1]` with `r ≤ k` factors through some face `δ i`. -/
lemma mono_factors_delta {r k : ℕ} (hr : r ≤ k)
    (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk (k + 1))
    (hinj : Function.Injective ι.toOrderHom) :
    ∃ (i : Fin (k + 2)) (ι' : SimplexCategory.mk r ⟶ SimplexCategory.mk k),
      ι' ≫ SimplexCategory.δ i = ι := by
  classical
  let img : Finset (Fin (k + 2)) := Finset.univ.image (fun j : Fin (r + 1) => ι.toOrderHom j)
  have hcard : img.card < k + 2 := by
    have h1 : img.card = r + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]; rfl
    omega
  obtain ⟨i, hi⟩ : ∃ i : Fin (k + 2), i ∉ img := by
    by_contra hall; push_neg at hall
    have hEq : img = Finset.univ := by ext j; simp [hall j]
    rw [hEq, Finset.card_univ, Fintype.card_fin] at hcard; omega
  have hmem : ∀ j : Fin (r + 1), ι.toOrderHom j ∈ Set.range i.succAbove := by
    intro j; rw [Fin.range_succAbove]
    intro heq; exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩)
  let f : Fin (r + 1) → Fin (k + 1) := fun j => Classical.choose (hmem j)
  have hf_succ : ∀ j : Fin (r + 1), i.succAbove (f j) = ι.toOrderHom j := fun j =>
    Classical.choose_spec (hmem j)
  have hf_mono : Monotone f := fun a b hab => by
    have hlt := ι.toOrderHom.monotone hab
    rw [← hf_succ a, ← hf_succ b] at hlt
    exact (Fin.succAbove_le_succAbove_iff (p := i)).mp hlt
  refine ⟨i, SimplexCategory.mkHom ⟨f, hf_mono⟩, ?_⟩
  apply SimplexCategory.Hom.ext; ext j
  exact congrArg Fin.val (hf_succ j)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexRad
