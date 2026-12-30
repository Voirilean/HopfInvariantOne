import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Hemispheres

/-!
# Sphere Pinch-Sum Operations on `S³`

Defines the pointed pinch sum `sphereSum x₀ α β : C(Sphere 3, X)` for maps
`α, β : C(Sphere 3, X)` sending `northPole 3 ↦ x₀`, and proves:
1. `cohomologyMap_homeo_sphere3_eq_id`: every homeomorphism of `S³` induces `id` on `H³(S³; ℤ₂)`.
2. `sphereSum_northPole`: `(sphereSum x₀ α β hα hβ) (northPole 3) = x₀`.
3. `sphereSum_self_nullhomotopic`: `sphereSum x₀ α α hα hα` is nullhomotopic.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.SphereOps

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho

noncomputable section

lemma linearEquiv_eq_id_of_finrank_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (hV : Module.finrank (ZMod 2) V = 1) (e : V ≃ₗ[ZMod 2] V) (x : V) :
    e x = x := by
  have hfin : Module.Finite (ZMod 2) V := Module.finite_of_finrank_pos (by omega)
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hspan : ∀ w : V, w = 0 ∨ w = v := by
    intro w
    have hli : LinearIndependent (ZMod 2) (fun _ : Unit => v) :=
      linearIndependent_unique (fun _ : Unit => v) hv
    have htop : Submodule.span (ZMod 2) (Set.range (fun _ : Unit => v)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Fintype.card_unit, hV]
    have hw : w ∈ Submodule.span (ZMod 2) (Set.range (fun _ : Unit => v)) := by
      rw [htop]; trivial
    rw [Set.range_const, Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    fin_cases c
    · exact Or.inl (zero_smul _ _)
    · exact Or.inr (one_smul _ _)
  have hev : e v = v := by
    rcases hspan (e v) with h0 | h1
    · exact absurd (e.injective (h0.trans (map_zero e).symm)) hv
    · exact h1
  rcases hspan x with rfl | rfl
  · exact map_zero e
  · exact hev

lemma cohomologyMap_homeo_sphere3_eq_id (e : Sphere 3 ≃ₜ Sphere 3) :
    cohomologyMap (e : C(Sphere 3, Sphere 3)) 3 = LinearMap.id := by
  have hbi : Function.Bijective (cohomologyMap (e : C(Sphere 3, Sphere 3)) 3) := by
    have h1 : (e.symm : C(Sphere 3, Sphere 3)).comp (e : C(Sphere 3, Sphere 3)) =
        ContinuousMap.id (Sphere 3) := ContinuousMap.ext fun x => e.symm_apply_apply x
    have h2 : (e : C(Sphere 3, Sphere 3)).comp (e.symm : C(Sphere 3, Sphere 3)) =
        ContinuousMap.id (Sphere 3) := ContinuousMap.ext fun x => e.apply_symm_apply x
    refine ⟨fun a b hab => ?_, fun b => ⟨cohomologyMap (e.symm : C(Sphere 3, Sphere 3)) 3 b, ?_⟩⟩
    · have ha := congrArg (cohomologyMap (e.symm : C(Sphere 3, Sphere 3)) 3) hab
      simp only [← LinearMap.comp_apply, ← cohomologyMap_comp, h2, cohomologyMap_id,
        LinearMap.id_apply] at ha
      exact ha
    · simp only [← LinearMap.comp_apply, ← cohomologyMap_comp, h1, cohomologyMap_id,
        LinearMap.id_apply]
  let le : SingCohomology (Sphere 3) 3 ≃ₗ[ZMod 2] SingCohomology (Sphere 3) 3 :=
    LinearEquiv.ofBijective _ hbi
  ext x
  exact linearEquiv_eq_id_of_finrank_one ((sphere_cohomology 3 (by decide) 3).1 (Or.inr rfl)) le x

def reflLastFun (x : Sphere 3) : Sphere 3 :=
  ⟨(EuclideanSpace.equiv (Fin 4) ℝ).symm
    (fun i => if i = Fin.last 3 then -(x.1 i) else x.1 i), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 4,
        ‖((EuclideanSpace.equiv (Fin 4) ℝ).symm
          (fun j => if j = Fin.last 3 then -(x.1 j) else x.1 j)) i‖ ^ 2 =
        ∑ i : Fin 4, (x.1 i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖if i = Fin.last 3 then -(x.1 i) else x.1 i‖ ^ 2 = (x.1 i) ^ 2
      split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
    rw [hsum, sphere_sum_sq_eq_one, Real.sqrt_one]⟩

def reflLast : Sphere 3 ≃ₜ Sphere 3 where
  toFun := reflLastFun
  invFun := reflLastFun
  left_inv x := by
    apply Subtype.ext; ext i
    change (if i = Fin.last 3 then -(if i = Fin.last 3 then -(x.1 i) else x.1 i)
      else if i = Fin.last 3 then -(x.1 i) else x.1 i) = x.1 i
    split_ifs <;> ring
  right_inv x := by
    apply Subtype.ext; ext i
    change (if i = Fin.last 3 then -(if i = Fin.last 3 then -(x.1 i) else x.1 i)
      else if i = Fin.last 3 then -(x.1 i) else x.1 i) = x.1 i
    split_ifs <;> ring
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    split_ifs
    · exact ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).neg
    · exact (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    split_ifs
    · exact ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).neg
    · exact (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

def swapCoord03Fun (x : Sphere 3) : Sphere 3 :=
  ⟨(EuclideanSpace.equiv (Fin 4) ℝ).symm
    (fun i => x.1 (Equiv.swap (0 : Fin 4) (Fin.last 3) i)), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 4,
        ‖((EuclideanSpace.equiv (Fin 4) ℝ).symm
          (fun j => x.1 (Equiv.swap (0 : Fin 4) (Fin.last 3) j))) i‖ ^ 2 =
        ∑ i : Fin 4, (x.1 i) ^ 2 := by
      have h1 : ∀ i : Fin 4,
          ‖((EuclideanSpace.equiv (Fin 4) ℝ).symm
            (fun j => x.1 (Equiv.swap (0 : Fin 4) (Fin.last 3) j))) i‖ ^ 2 =
          (x.1 (Equiv.swap (0 : Fin 4) (Fin.last 3) i)) ^ 2 := by
        intro i; change ‖x.1 (Equiv.swap (0 : Fin 4) (Fin.last 3) i)‖ ^ 2 = _
        simp [Real.norm_eq_abs, sq_abs]
      simp_rw [h1]
      exact Equiv.sum_comp (Equiv.swap (0 : Fin 4) (Fin.last 3)) (fun i => (x.1 i) ^ 2)
    rw [hsum, sphere_sum_sq_eq_one, Real.sqrt_one]⟩

def swapCoord03 : Sphere 3 ≃ₜ Sphere 3 where
  toFun := swapCoord03Fun
  invFun := swapCoord03Fun
  left_inv x := by
    apply Subtype.ext; ext i
    change x.1 (Equiv.swap (0 : Fin 4) (Fin.last 3) (Equiv.swap (0 : Fin 4) (Fin.last 3) i)) = x.1 i
    rw [Equiv.swap_apply_self]
  right_inv x := by
    apply Subtype.ext; ext i
    change x.1 (Equiv.swap (0 : Fin 4) (Fin.last 3) (Equiv.swap (0 : Fin 4) (Fin.last 3) i)) = x.1 i
    rw [Equiv.swap_apply_self]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    exact (EuclideanSpace.proj (Equiv.swap (0 : Fin 4) (Fin.last 3) i)).continuous.comp
      continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    exact (EuclideanSpace.proj (Equiv.swap (0 : Fin 4) (Fin.last 3) i)).continuous.comp
      continuous_subtype_val

lemma swapCoord03_northPole : swapCoord03 (northPole 3) = eqPt 3 := by
  apply Subtype.ext; ext i
  change (northPole 3).1 (Equiv.swap (0 : Fin 4) (Fin.last 3) i) = (eqPt 3).1 i
  rw [northPole_apply, eqPt_apply]
  fin_cases i <;> simp [Equiv.swap_apply_def]

private def collapseT (z : ℝ) : ℝ := min 1 ((8 / 3 : ℝ) * z + 5 / 3)

private def collapseS (z : ℝ) : ℝ :=
  Real.sqrt (max 0 ((8 / 3 : ℝ) * (1 - collapseT z) / (1 - min 0 z)))

private lemma collapseS_sq_mul (x : Sphere 3) :
    (collapseS (x.1 (Fin.last 3))) ^ 2 * (1 - (x.1 (Fin.last 3)) ^ 2) +
      (collapseT (x.1 (Fin.last 3))) ^ 2 = 1 := by
  set z := x.1 (Fin.last 3)
  have hz_abs : |z| ≤ 1 := by
    have h := sphere_sum_sq_eq_one x
    have hle : z ^ 2 ≤ 1 := by
      rw [← h]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (x.1 i)) (Finset.mem_univ (Fin.last 3))
    nlinarith [sq_abs z]
  have hz1 : -1 ≤ z := (abs_le.mp hz_abs).1
  have hz2 : z ≤ 1 := (abs_le.mp hz_abs).2
  by_cases hle : z ≤ -1 / 4
  · have ht : collapseT z = (8 / 3 : ℝ) * z + 5 / 3 := by
      unfold collapseT; exact min_eq_right (by linarith)
    have hmin : min 0 z = z := min_eq_right (by linarith)
    have hden : 0 < 1 - z := by linarith
    have hnum : 0 ≤ (8 / 3 : ℝ) * (1 - collapseT z) / (1 - min 0 z) := by
      rw [ht, hmin]
      exact div_nonneg (by linarith) hden.le
    rw [collapseS, Real.sq_sqrt (le_max_left _ _), max_eq_right hnum, ht, hmin]
    field_simp [hden.ne']
    ring
  · push_neg at hle
    have ht : collapseT z = 1 := by
      unfold collapseT; exact min_eq_left (by linarith)
    have hs : collapseS z = 0 := by
      unfold collapseS; rw [ht]; norm_num
    rw [hs, ht]; ring

/-- Collapses `{x ∈ S³ | x₃ ≥ -1/4}` to `northPole 3` and stretches `{x₃ ≤ -1/4}` onto `S³`. -/
def collapseLower : C(Sphere 3, Sphere 3) where
  toFun x :=
    ⟨(EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i =>
      if i = Fin.last 3 then collapseT (x.1 (Fin.last 3))
      else collapseS (x.1 (Fin.last 3)) * x.1 i), by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin 4,
          ‖((EuclideanSpace.equiv (Fin 4) ℝ).symm (fun j =>
            if j = Fin.last 3 then collapseT (x.1 (Fin.last 3))
            else collapseS (x.1 (Fin.last 3)) * x.1 j)) i‖ ^ 2 =
          (collapseS (x.1 (Fin.last 3))) ^ 2 * (1 - (x.1 (Fin.last 3)) ^ 2) +
            (collapseT (x.1 (Fin.last 3))) ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        have hhoriz : ∑ i : Fin 3, (x.1 i.castSucc) ^ 2 = 1 - (x.1 (Fin.last 3)) ^ 2 := by
          have h := sphere_sum_sq_eq_one x
          rw [Fin.sum_univ_castSucc] at h; linarith
        have h1 : (∑ i : Fin 3,
            ‖((EuclideanSpace.equiv (Fin 4) ℝ).symm (fun j =>
              if j = Fin.last 3 then collapseT (x.1 (Fin.last 3))
              else collapseS (x.1 (Fin.last 3)) * x.1 j)) i.castSucc‖ ^ 2) =
            (collapseS (x.1 (Fin.last 3))) ^ 2 * (1 - (x.1 (Fin.last 3)) ^ 2) := by
          rw [← hhoriz, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hne : i.castSucc ≠ Fin.last 3 := Fin.ne_of_lt i.isLt
          change ‖if i.castSucc = Fin.last 3 then collapseT (x.1 (Fin.last 3))
            else collapseS (x.1 (Fin.last 3)) * x.1 i.castSucc‖ ^ 2 = _
          rw [if_neg hne, Real.norm_eq_abs, sq_abs, mul_pow]
        have h2 : ‖((EuclideanSpace.equiv (Fin 4) ℝ).symm (fun j =>
              if j = Fin.last 3 then collapseT (x.1 (Fin.last 3))
              else collapseS (x.1 (Fin.last 3)) * x.1 j)) (Fin.last 3)‖ ^ 2 =
            (collapseT (x.1 (Fin.last 3))) ^ 2 := by
          change ‖if Fin.last 3 = Fin.last 3 then collapseT (x.1 (Fin.last 3))
            else collapseS (x.1 (Fin.last 3)) * x.1 (Fin.last 3)‖ ^ 2 = _
          rw [if_pos rfl, Real.norm_eq_abs, sq_abs]
        rw [h1, h2]
      rw [hsum, collapseS_sq_mul, Real.sqrt_one]⟩
  continuous_toFun := by
    have hz : Continuous (fun x : Sphere 3 => x.1 (Fin.last 3)) :=
      (EuclideanSpace.proj (Fin.last 3)).continuous.comp continuous_subtype_val
    have ht : Continuous (fun x : Sphere 3 => collapseT (x.1 (Fin.last 3))) :=
      continuous_const.min ((continuous_const.mul hz).add continuous_const)
    have hden : Continuous (fun x : Sphere 3 => 1 - min (0 : ℝ) (x.1 (Fin.last 3))) :=
      continuous_const.sub (continuous_const.min hz)
    have hden_ne : ∀ x : Sphere 3, 1 - min (0 : ℝ) (x.1 (Fin.last 3)) ≠ 0 := fun x => by
      have : min (0 : ℝ) (x.1 (Fin.last 3)) ≤ 0 := min_le_left _ _
      linarith
    have hs : Continuous (fun x : Sphere 3 => collapseS (x.1 (Fin.last 3))) :=
      Real.continuous_sqrt.comp (continuous_const.max
        ((continuous_const.mul (continuous_const.sub ht)).div hden hden_ne))
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    split_ifs
    · exact ht
    · exact hs.mul ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)

lemma collapseLower_of_ge {x : Sphere 3} (hx : -1 / 4 ≤ x.1 (Fin.last 3)) :
    collapseLower x = northPole 3 := by
  have ht : collapseT (x.1 (Fin.last 3)) = 1 := by
    unfold collapseT; exact min_eq_left (by linarith)
  have hs : collapseS (x.1 (Fin.last 3)) = 0 := by
    unfold collapseS; rw [ht]; norm_num
  apply Subtype.ext; ext i
  change (if i = Fin.last 3 then collapseT (x.1 (Fin.last 3))
    else collapseS (x.1 (Fin.last 3)) * x.1 i) = (northPole 3).1 i
  rw [northPole_apply, ht, hs]
  split_ifs <;> simp

lemma collapseLower_pointed_homotopy :
    ∃ K : ContinuousMap.Homotopy collapseLower (ContinuousMap.id (Sphere 3)),
      ∀ t : unitInterval, K (t, northPole 3) = northPole 3 := by
  have hne : ∀ x : Sphere 3, (collapseLower x).1 + x.1 ≠ 0 := by
    intro x h0
    have hlast : (collapseLower x).1 (Fin.last 3) + x.1 (Fin.last 3) = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v (Fin.last 3)) h0
    change collapseT (x.1 (Fin.last 3)) + x.1 (Fin.last 3) = 0 at hlast
    by_cases hle : x.1 (Fin.last 3) ≤ -1 / 4
    · have ht : collapseT (x.1 (Fin.last 3)) = (8 / 3 : ℝ) * x.1 (Fin.last 3) + 5 / 3 := by
        unfold collapseT; exact min_eq_right (by linarith)
      rw [ht] at hlast
      have hz : x.1 (Fin.last 3) = -5 / 11 := by linarith
      have hs_pos : 0 < collapseS (x.1 (Fin.last 3)) := by
        unfold collapseS collapseT; rw [hz]; apply Real.sqrt_pos.mpr; norm_num
      have hhoriz : ∀ i : Fin 3, x.1 i.castSucc = 0 := by
        intro i
        have hi : (collapseLower x).1 i.castSucc + x.1 i.castSucc = 0 := by
          simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i.castSucc) h0
        have hne_i : i.castSucc ≠ Fin.last 3 := Fin.ne_of_lt i.isLt
        change (if i.castSucc = Fin.last 3 then collapseT (x.1 (Fin.last 3))
          else collapseS (x.1 (Fin.last 3)) * x.1 i.castSucc) + x.1 i.castSucc = 0 at hi
        rw [if_neg hne_i] at hi; nlinarith
      have hsq := sphere_sum_sq_eq_one x
      rw [Fin.sum_univ_castSucc] at hsq
      simp only [hhoriz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, zero_add, hz] at hsq
      norm_num at hsq
    · push_neg at hle
      have ht : collapseT (x.1 (Fin.last 3)) = 1 := by
        unfold collapseT; exact min_eq_left (by linarith)
      rw [ht] at hlast; linarith
  refine ⟨{
    toFun := fun p =>
      normalizeVec ((1 - (p.1 : ℝ)) • (collapseLower p.2).1 + (p.1 : ℝ) • p.2.1)
        (convex_combo_ne_zero (hne p.2) p.1)
    continuous_toFun := by
      let v : unitInterval × Sphere 3 → EuclideanSpace ℝ (Fin 4) := fun p =>
        (1 - (p.1 : ℝ)) • (collapseLower p.2).1 + (p.1 : ℝ) • p.2.1
      have hv : Continuous v :=
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp (collapseLower.continuous.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp continuous_snd))
      have hv_ne : ∀ p, v p ≠ 0 := fun p => convex_combo_ne_zero (hne p.2) p.1
      exact Continuous.subtype_mk
        ((continuous_norm.comp hv).inv₀ (fun p => norm_ne_zero_iff.mpr (hv_ne p)) |>.smul hv) _
    map_zero_left := fun x => by
      apply Subtype.ext; simp [normalizeVec, sphere_norm_eq_one]
    map_one_left := fun x => by
      apply Subtype.ext; simp [normalizeVec, sphere_norm_eq_one]
  }, fun t => by
    apply Subtype.ext
    have hnp : collapseLower (northPole 3) = northPole 3 :=
      collapseLower_of_ge (by rw [northPole_apply]; simp; norm_num)
    change (normalizeVec ((1 - (t : ℝ)) • (collapseLower (northPole 3)).1 + (t : ℝ) • (northPole 3).1)
      (convex_combo_ne_zero (hne (northPole 3)) t)).1 = (northPole 3).1
    simp only [normalizeVec, hnp, ← add_smul, sub_add_cancel, one_smul, sphere_norm_eq_one, inv_one]⟩

lemma collapseLower_homotopic_id :
    ContinuousMap.Homotopic collapseLower (ContinuousMap.id (Sphere 3)) :=
  let ⟨K, _⟩ := collapseLower_pointed_homotopy; ⟨K⟩

def collapseUpper : C(Sphere 3, Sphere 3) :=
  collapseLower.comp (reflLast : C(Sphere 3, Sphere 3))

lemma collapseUpper_of_le {x : Sphere 3} (hx : x.1 (Fin.last 3) ≤ 1 / 4) :
    collapseUpper x = northPole 3 := by
  apply collapseLower_of_ge
  change -(x.1 (Fin.last 3)) ≥ -1 / 4
  linarith

def sphereSumRaw {X : Type} [TopologicalSpace X] (x₀ : X)
    (α β : C(Sphere 3, X)) (hα : α (northPole 3) = x₀) (hβ : β (northPole 3) = x₀) :
    C(Sphere 3, X) where
  toFun x := if x.1 (Fin.last 3) ≤ 0 then α (collapseLower x) else β (collapseUpper x)
  continuous_toFun := by
    have hz : Continuous (fun x : Sphere 3 => x.1 (Fin.last 3)) :=
      (EuclideanSpace.proj (Fin.last 3)).continuous.comp continuous_subtype_val
    refine Continuous.if_le (α.continuous.comp collapseLower.continuous)
      (β.continuous.comp collapseUpper.continuous) hz continuous_const ?_
    intro x hx
    rw [collapseLower_of_ge (by linarith), collapseUpper_of_le (by linarith), hα, hβ]

def sphereSum {X : Type} [TopologicalSpace X] (x₀ : X)
    (α β : C(Sphere 3, X)) (hα : α (northPole 3) = x₀) (hβ : β (northPole 3) = x₀) :
    C(Sphere 3, X) :=
  (sphereSumRaw x₀ α β hα hβ).comp (swapCoord03 : C(Sphere 3, Sphere 3))

lemma sphereSum_northPole {X : Type} [TopologicalSpace X] (x₀ : X)
    (α β : C(Sphere 3, X)) (hα : α (northPole 3) = x₀) (hβ : β (northPole 3) = x₀) :
    sphereSum x₀ α β hα hβ (northPole 3) = x₀ := by
  change sphereSumRaw x₀ α β hα hβ (swapCoord03 (northPole 3)) = x₀
  rw [swapCoord03_northPole]
  have hz : (eqPt 3).1 (Fin.last 3) = 0 := by
    rw [eqPt_apply]; simp
  simp only [sphereSumRaw, ContinuousMap.coe_mk, hz, le_refl, ↓reduceIte]
  rw [collapseLower_of_ge (by linarith), hα]

lemma sphereSum_self_nullhomotopic {X : Type} [TopologicalSpace X] (x₀ : X)
    (α : C(Sphere 3, X)) (hα : α (northPole 3) = x₀) :
    ContinuousMap.Homotopic (sphereSum x₀ α α hα hα) (ContinuousMap.const (Sphere 3) x₀) := by
  let fold : C(Sphere 3, Sphere 3) :=
    { toFun := fun x => if x.1 (Fin.last 3) ≤ 0 then x else reflLast x
      continuous_toFun := by
        have hz : Continuous (fun x : Sphere 3 => x.1 (Fin.last 3)) :=
          (EuclideanSpace.proj (Fin.last 3)).continuous.comp continuous_subtype_val
        refine Continuous.if_le continuous_id reflLast.continuous hz continuous_const ?_
        intro x hx
        apply Subtype.ext; ext i
        change x.1 i = if i = Fin.last 3 then -(x.1 i) else x.1 i
        split_ifs with hi
        · subst hi; linarith
        · rfl }
  have hfac : sphereSumRaw x₀ α α hα hα = (α.comp collapseLower).comp fold := by
    ext x
    simp only [sphereSumRaw, fold, collapseUpper, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    split_ifs <;> rfl
  have hfold_ne : ∀ x : Sphere 3, (fold x).1 + (southPole 3).1 ≠ 0 := by
    intro x h0
    have hlast : (fold x).1 (Fin.last 3) + (southPole 3).1 (Fin.last 3) = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v (Fin.last 3)) h0
    have hsp : (southPole 3).1 (Fin.last 3) = -1 := by rw [southPole_apply]; simp
    have hfold_le : (fold x).1 (Fin.last 3) ≤ 0 := by
      simp only [fold, ContinuousMap.coe_mk]
      split_ifs with h
      · exact h
      · push_neg at h; change -(x.1 (Fin.last 3)) ≤ 0; linarith
    linarith
  have hfold_null : ContinuousMap.Homotopic fold (ContinuousMap.const (Sphere 3) (southPole 3)) :=
    ⟨{ toFun := fun p =>
        normalizeVec ((1 - (p.1 : ℝ)) • (fold p.2).1 + (p.1 : ℝ) • (southPole 3).1)
          (convex_combo_ne_zero (hfold_ne p.2) p.1)
       continuous_toFun := by
        let v : unitInterval × Sphere 3 → EuclideanSpace ℝ (Fin 4) := fun p =>
          (1 - (p.1 : ℝ)) • (fold p.2).1 + (p.1 : ℝ) • (southPole 3).1
        have hv : Continuous v :=
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp (fold.continuous.comp continuous_snd))).add
            ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
        have hv_ne : ∀ p, v p ≠ 0 := fun p => convex_combo_ne_zero (hfold_ne p.2) p.1
        exact Continuous.subtype_mk
          ((continuous_norm.comp hv).inv₀ (fun p => norm_ne_zero_iff.mpr (hv_ne p)) |>.smul hv) _
       map_zero_left := fun x => by apply Subtype.ext; simp [normalizeVec, sphere_norm_eq_one]
       map_one_left := fun x => by apply Subtype.ext; simp [normalizeVec, sphere_norm_eq_one] }⟩
  have hraw : ContinuousMap.Homotopic (sphereSumRaw x₀ α α hα hα)
      (ContinuousMap.const (Sphere 3) (α (collapseLower (southPole 3)))) := by
    rw [hfac]
    exact ContinuousMap.Homotopic.hcomp hfold_null (ContinuousMap.Homotopic.refl (α.comp collapseLower))
  have hraw2 : ContinuousMap.Homotopic (sphereSum x₀ α α hα hα)
      (ContinuousMap.const (Sphere 3) (α (collapseLower (southPole 3)))) :=
    ContinuousMap.Homotopic.hcomp (ContinuousMap.Homotopic.refl (swapCoord03 : C(Sphere 3, Sphere 3))) hraw
  -- Connect `collapseLower (southPole 3)` (= `southPole 3`) to `northPole 3` via `eqPt 3`.
  have hcs : collapseLower (southPole 3) = southPole 3 := by
    have hsp : (southPole 3).1 (Fin.last 3) = -1 := by rw [southPole_apply]; simp
    have ht : collapseT (-1) = -1 := by unfold collapseT; norm_num
    apply Subtype.ext; ext i
    change (if i = Fin.last 3 then collapseT ((southPole 3).1 (Fin.last 3))
      else collapseS ((southPole 3).1 (Fin.last 3)) * (southPole 3).1 i) = (southPole 3).1 i
    rw [hsp, ht, southPole_apply]
    split_ifs <;> simp
  have hse_ne : (southPole 3).1 + (eqPt 3).1 ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h0
    simp [southPole_apply, eqPt_apply] at h
  have hen_ne : (eqPt 3).1 + (northPole 3).1 ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h0
    simp [northPole_apply, eqPt_apply] at h
  let γ := (sphereArc hse_ne).trans (sphereArc hen_ne)
  rw [hcs] at hraw2
  exact hraw2.trans ⟨{
    toFun := fun p => α (γ p.1)
    continuous_toFun := α.continuous.comp (γ.continuous.comp continuous_fst)
    map_zero_left := fun _ => by simp [γ]
    map_one_left := fun _ => by simp [γ, hα]
  }⟩

end
end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.SphereOps
