import HopfInvariantOne.Specs.UnitalSliceAux
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.DiskModel.OpenCell

/-!
# Slice-compatible disk model of the Hopf construction (`M3H3C1`)

This module proves `HopfInvariantOne.Specs.UnitalSliceAux.SliceModelBundle`
(Z. Kirsche, *Topological K-theory*, Claim 2.6; H. Miller, *Vector Fields on Spheres, etc.*,
pp. 5–6; course notes Lecture 15, Lemma 15.6).

## Construction

Given `n = m + 1 ≥ 2`, a two-sided unital multiplication `μ` on `S^m`, and a Hopf construction
`f = e₂ ∘ hopfConstructionJoin μ ∘ e₁ : S^{2m+1} → S^{m+1}`:

1. **Join–boundary homeomorphism `joinToBoundaryHomeo`**:
   `[u, v, t] ↦ (min(2t, 1) · u, min(2(1-t), 1) · v)` is a continuous bijection from the compact
   space `Join (S^m) (S^m)` onto the Hausdorff boundary `∂(D^{m+1} × D^{m+1})`, hence a
   homeomorphism `ψ⁻¹ : Join (S^m) (S^m) ≃ₜ ∂(D^{m+1} × D^{m+1})`.
2. **Radial extension `radExtHomeo`**:
   Coning `h = e₁⁻¹ ∘ ψ : ∂(D^{m+1} × D^{m+1}) ≃ₜ S^{2m+1}` radially via the max-norm
   `r(x, y) = max ‖x‖ ‖y‖` produces a homeomorphism `Φ : D^{m+1} × D^{m+1} ≃ₜ D^{2m+2}`
   agreeing with `h` on `∂(D^{m+1} × D^{m+1})` and preserving interior/boundary.
3. **Characteristic map and axial slices**:
   Setting `char = mappingConeInl f ∘ Φ` yields a `RelativeHomeomorph` (using `OpenCell`).
   On `D^{m+1} × {e}` (`t = ‖x‖/2 ∈ [0, 1/2]`) and `{e} × D^{m+1}` (`t = 1 - ‖y‖/2 ∈ [1/2, 1]`),
   the two-sided unit laws `μ(u, e) = u` and `μ(e, v) = v` imply that `char` maps the two axial
   disks injectively onto `mappingConeInr f '' (e₂ '' suspLower n)` and
   `mappingConeInr f '' (e₂ '' suspUpper n)`, respectively.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.SliceModel

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.HopfCupSquareAux
open HopfInvariantOne.Specs.UnitalSliceAux
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.DiskModel.OpenCell

/-! ### Elementary norm and quotient helpers -/

private lemma closedBall_norm_le {d : ℕ} (z : ClosedBall d) :
    ‖(z : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
  have h := z.2
  rw [Metric.mem_closedBall, dist_zero_right] at h
  exact h

private lemma sphere_norm_eq {d : ℕ} (u : Sphere d) :
    ‖(u : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := by
  have h := u.2
  rw [Metric.mem_sphere, dist_zero_right] at h
  exact h

private lemma mem_diskProductBoundary_iff {d : ℕ} {p : ClosedBall d × ClosedBall d} :
    p ∈ diskProductBoundary d ↔
      ‖(p.1 : EuclideanSpace ℝ (Fin d))‖ = 1 ∨ ‖(p.2 : EuclideanSpace ℝ (Fin d))‖ = 1 := by
  simp [diskProductBoundary, Metric.mem_sphere, dist_zero_right]

private lemma max_norm_eq_one_iff {d : ℕ} (p : ClosedBall d × ClosedBall d) :
    max ‖(p.1 : EuclideanSpace ℝ (Fin d))‖ ‖(p.2 : EuclideanSpace ℝ (Fin d))‖ = 1 ↔
      p ∈ diskProductBoundary d := by
  rw [mem_diskProductBoundary_iff]
  have h1 : ‖(p.1 : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := closedBall_norm_le p.1
  have h2 : ‖(p.2 : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := closedBall_norm_le p.2
  constructor
  · intro hmax
    rcases max_choice ‖(p.1 : EuclideanSpace ℝ (Fin d))‖ ‖(p.2 : EuclideanSpace ℝ (Fin d))‖ with
      h | h
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · rw [h, max_eq_left h2]
    · rw [h, max_eq_right h1]

/-- `mappingConeInr f : Y → MappingCone f` is always injective. -/
private lemma mappingConeInr_injective {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) : Function.Injective (mappingConeInr f) := by
  classical
  let rep : ClosedBall (p + 1) ⊕ Y → Option Y
    | Sum.inl z =>
        if hz : (z : EuclideanSpace ℝ (Fin (p + 1))) ∈ Metric.sphere 0 1 then
          some (f ⟨z.1, hz⟩)
        else none
    | Sum.inr y => some y
  have hrel : ∀ a b, MappingConeRel f a b → rep a = rep b := by
    intro a b h
    cases h with
    | glue x =>
      change (if hz : (x : EuclideanSpace ℝ (Fin (p + 1))) ∈ Metric.sphere 0 1 then
        some (f ⟨x.1, hz⟩) else none) = some (f x)
      rw [dif_pos x.2]
  let lift : MappingCone f → Option Y := Quot.lift rep hrel
  intro y₁ y₂ h
  have h' : lift (mappingConeInr f y₁) = lift (mappingConeInr f y₂) := congrArg lift h
  exact Option.some.inj h'

/-- Test function on `Suspension (Sphere m)` that recovers `t` and `(t * (1 - t)) • u`. -/
private noncomputable def suspTest {m : ℕ} :
    Suspension (Sphere m) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) :=
  Quot.lift
    (fun p : Sphere m × unitInterval =>
      ((p.2 : ℝ), ((p.2 : ℝ) * (1 - (p.2 : ℝ))) • (p.1 : EuclideanSpace ℝ (Fin (m + 1)))))
    (by
      intro a b h
      cases h with
      | zero x x' => simp
      | one x x' => simp)

private lemma susp_mk_eq_imp {m : ℕ} {u₁ u₂ : Sphere m} {t₁ t₂ : unitInterval}
    (h : Quot.mk (SuspRel (X := Sphere m)) (u₁, t₁) =
         Quot.mk (SuspRel (X := Sphere m)) (u₂, t₂)) :
    t₁ = t₂ ∧ (0 < (t₁ : ℝ) → (t₁ : ℝ) < 1 → u₁ = u₂) := by
  have ht := congrArg suspTest h
  have ht_val : (t₁ : ℝ) = (t₂ : ℝ) := congrArg Prod.fst ht
  have ht_eq : t₁ = t₂ := Subtype.ext ht_val
  refine ⟨ht_eq, ?_⟩
  intro h0 h1
  subst ht_eq
  have hvec : ((t₁ : ℝ) * (1 - (t₁ : ℝ))) • (u₁ : EuclideanSpace ℝ (Fin (m + 1))) =
      ((t₁ : ℝ) * (1 - (t₁ : ℝ))) • (u₂ : EuclideanSpace ℝ (Fin (m + 1))) :=
    congrArg Prod.snd ht
  have hne : (t₁ : ℝ) * (1 - (t₁ : ℝ)) ≠ 0 := mul_ne_zero (ne_of_gt h0) (by linarith)
  exact Subtype.ext (smul_right_injective _ hne hvec)

/-! ### Homeomorphism `Join (S^m) (S^m) ≃ₜ ∂(D^{m+1} × D^{m+1})` -/

private lemma min_two_mul_nonneg (t : unitInterval) : 0 ≤ min (2 * (t : ℝ)) 1 :=
  le_min (by linarith [t.2.1]) zero_le_one

private lemma min_two_sub_nonneg (t : unitInterval) : 0 ≤ min (2 * (1 - (t : ℝ))) 1 :=
  le_min (by linarith [t.2.2]) zero_le_one

private lemma min_two_sub_diff (t : unitInterval) :
    min (2 * (t : ℝ)) 1 - min (2 * (1 - (t : ℝ))) 1 = 2 * (t : ℝ) - 1 := by
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [min_eq_left (by linarith), min_eq_right (by linarith)]
  · rw [min_eq_right (by linarith), min_eq_left (by linarith)]
    ring

private noncomputable def joinToBoundaryRaw {m : ℕ}
    (p : Sphere m × Sphere m × unitInterval) :
    { q : ClosedBall (m + 1) × ClosedBall (m + 1) // q ∈ diskProductBoundary (m + 1) } :=
  let u := p.1
  let v := p.2.1
  let t := p.2.2
  let a : ℝ := min (2 * (t : ℝ)) 1
  let b : ℝ := min (2 * (1 - (t : ℝ))) 1
  have ha0 : 0 ≤ a := min_two_mul_nonneg t
  have hb0 : 0 ≤ b := min_two_sub_nonneg t
  have ha1 : a ≤ 1 := min_le_right _ _
  have hb1 : b ≤ 1 := min_le_right _ _
  have hna : ‖a • (u : EuclideanSpace ℝ (Fin (m + 1)))‖ = a := by
    rw [norm_smul, Real.norm_of_nonneg ha0, sphere_norm_eq, mul_one]
  have hnb : ‖b • (v : EuclideanSpace ℝ (Fin (m + 1)))‖ = b := by
    rw [norm_smul, Real.norm_of_nonneg hb0, sphere_norm_eq, mul_one]
  ⟨(⟨a • (u : EuclideanSpace ℝ (Fin (m + 1))), by
      rw [Metric.mem_closedBall, dist_zero_right, hna]; exact ha1⟩,
    ⟨b • (v : EuclideanSpace ℝ (Fin (m + 1))), by
      rw [Metric.mem_closedBall, dist_zero_right, hnb]; exact hb1⟩),
   by
     rw [mem_diskProductBoundary_iff]
     change ‖a • (u : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 ∨
            ‖b • (v : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1
     rw [hna, hnb]
     by_cases ht : (t : ℝ) ≤ 1 / 2
     · right; exact min_eq_right (by linarith)
     · left; exact min_eq_right (by linarith)⟩

private noncomputable def joinToBoundary {m : ℕ} :
    C(Join (Sphere m) (Sphere m),
      { q : ClosedBall (m + 1) × ClosedBall (m + 1) // q ∈ diskProductBoundary (m + 1) }) where
  toFun := Quot.lift joinToBoundaryRaw (by
    intro a b h
    cases h with
    | zero x x' y =>
      apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext <;> simp [joinToBoundaryRaw]
    | one x y y' =>
      apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext <;> simp [joinToBoundaryRaw])
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prod_mk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      have ht : Continuous (fun p : Sphere m × Sphere m × unitInterval => (p.2.2 : ℝ)) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
      have ha : Continuous (fun p : Sphere m × Sphere m × unitInterval =>
          min (2 * (p.2.2 : ℝ)) 1) :=
        (continuous_const.mul ht).min continuous_const
      exact ha.smul (continuous_subtype_val.comp continuous_fst)
    · refine Continuous.subtype_mk ?_ _
      have ht : Continuous (fun p : Sphere m × Sphere m × unitInterval => (p.2.2 : ℝ)) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
      have hb : Continuous (fun p : Sphere m × Sphere m × unitInterval =>
          min (2 * (1 - (p.2.2 : ℝ))) 1) :=
        (continuous_const.mul (continuous_const.sub ht)).min continuous_const
      exact hb.smul (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))

private lemma joinToBoundary_mk_fst {m : ℕ} (u v : Sphere m) (t : unitInterval) :
    ((joinToBoundary (m := m) (Quot.mk _ (u, v, t))).1.1 : EuclideanSpace ℝ (Fin (m + 1))) =
      min (2 * (t : ℝ)) 1 • (u : EuclideanSpace ℝ (Fin (m + 1))) := by
  simp [joinToBoundary, joinToBoundaryRaw]

private lemma joinToBoundary_mk_snd {m : ℕ} (u v : Sphere m) (t : unitInterval) :
    ((joinToBoundary (m := m) (Quot.mk _ (u, v, t))).1.2 : EuclideanSpace ℝ (Fin (m + 1))) =
      min (2 * (1 - (t : ℝ))) 1 • (v : EuclideanSpace ℝ (Fin (m + 1))) := by
  simp [joinToBoundary, joinToBoundaryRaw]

private lemma joinToBoundary_injective (m : ℕ) :
    Function.Injective (joinToBoundary (m := m)) := by
  intro z₁ z₂ h
  obtain ⟨⟨u₁, v₁, t₁⟩, rfl⟩ := Quot.exists_rep z₁
  obtain ⟨⟨u₂, v₂, t₂⟩, rfl⟩ := Quot.exists_rep z₂
  have h1 : min (2 * (t₁ : ℝ)) 1 • (u₁ : EuclideanSpace ℝ (Fin (m + 1))) =
      min (2 * (t₂ : ℝ)) 1 • (u₂ : EuclideanSpace ℝ (Fin (m + 1))) := by
    have := congrArg (fun q => (q.1.1 : EuclideanSpace ℝ (Fin (m + 1)))) h
    dsimp only at this
    rwa [joinToBoundary_mk_fst, joinToBoundary_mk_fst] at this
  have h2 : min (2 * (1 - (t₁ : ℝ))) 1 • (v₁ : EuclideanSpace ℝ (Fin (m + 1))) =
      min (2 * (1 - (t₂ : ℝ))) 1 • (v₂ : EuclideanSpace ℝ (Fin (m + 1))) := by
    have := congrArg (fun q => (q.1.2 : EuclideanSpace ℝ (Fin (m + 1)))) h
    dsimp only at this
    rwa [joinToBoundary_mk_snd, joinToBoundary_mk_snd] at this
  have ha : min (2 * (t₁ : ℝ)) 1 = min (2 * (t₂ : ℝ)) 1 := by
    have := congrArg norm h1
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (min_two_mul_nonneg t₁),
      Real.norm_of_nonneg (min_two_mul_nonneg t₂), sphere_norm_eq, sphere_norm_eq,
      mul_one, mul_one] at this
    exact this
  have hb : min (2 * (1 - (t₁ : ℝ))) 1 = min (2 * (1 - (t₂ : ℝ))) 1 := by
    have := congrArg norm h2
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (min_two_sub_nonneg t₁),
      Real.norm_of_nonneg (min_two_sub_nonneg t₂), sphere_norm_eq, sphere_norm_eq,
      mul_one, mul_one] at this
    exact this
  have ht_eq : t₁ = t₂ := by
    apply Subtype.ext
    have d1 := min_two_sub_diff t₁
    have d2 := min_two_sub_diff t₂
    linarith
  subst ht_eq
  by_cases ht0 : (t₁ : ℝ) = 0
  · have ht0' : t₁ = 0 := Subtype.ext ht0
    subst ht0'
    have hv : v₁ = v₂ := by
      apply Subtype.ext
      simpa using h2
    subst hv
    exact Quot.sound (JoinRel.zero u₁ u₂ v₁)
  · by_cases ht1 : (t₁ : ℝ) = 1
    · have ht1' : t₁ = 1 := Subtype.ext ht1
      subst ht1'
      have hu : u₁ = u₂ := by
        apply Subtype.ext
        simpa using h1
      subst hu
      exact Quot.sound (JoinRel.one u₁ v₁ v₂)
    · have ha_pos : 0 < min (2 * (t₁ : ℝ)) 1 :=
        lt_min (by have := lt_of_le_of_ne t₁.2.1 (Ne.symm ht0); linarith) zero_lt_one
      have hb_pos : 0 < min (2 * (1 - (t₁ : ℝ))) 1 :=
        lt_min (by have := lt_of_le_of_ne t₁.2.2 ht1; linarith) zero_lt_one
      have hu : u₁ = u₂ := Subtype.ext (smul_right_injective _ (ne_of_gt ha_pos) h1)
      have hv : v₁ = v₂ := Subtype.ext (smul_right_injective _ (ne_of_gt hb_pos) h2)
      subst hu; subst hv; rfl

private lemma joinToBoundary_surjective {m : ℕ} (u₀ : Sphere m) :
    Function.Surjective (joinToBoundary (m := m)) := by
  intro ⟨⟨x, y⟩, hbd⟩
  have hxle : ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ 1 := closedBall_norm_le x
  have hyle : ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ 1 := closedBall_norm_le y
  rcases mem_diskProductBoundary_iff.mp hbd with hx1 | hy1
  · let u : Sphere m := ⟨x.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hx1⟩
    let t : unitInterval := ⟨1 - ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖ / 2,
      by constructor <;> linarith [norm_nonneg (y : EuclideanSpace ℝ (Fin (m + 1)))]⟩
    by_cases hy0 : (y : EuclideanSpace ℝ (Fin (m + 1))) = 0
    · refine ⟨Quot.mk _ (u, u₀, t), ?_⟩
      apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
      · rw [joinToBoundary_mk_fst]; dsimp only [u, t]; rw [hy0, norm_zero]; norm_num
      · rw [joinToBoundary_mk_snd]; dsimp only [t]; rw [hy0, norm_zero]; norm_num
    · have hyn : ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
      let v : Sphere m := ⟨‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖⁻¹ • y.1, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ hyn]⟩
      refine ⟨Quot.mk _ (u, v, t), ?_⟩
      apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
      · rw [joinToBoundary_mk_fst]; dsimp only [u, t]
        rw [min_eq_right (by linarith), one_smul]
      · rw [joinToBoundary_mk_snd]; dsimp only [v, t]
        have hmin : min (2 * (1 - (1 - ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖ / 2))) 1 =
            ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
          have : 2 * (1 - (1 - ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖ / 2)) =
              ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖ := by ring
          rw [this, min_eq_left hyle]
        rw [hmin, smul_smul, mul_inv_cancel₀ hyn, one_smul]
  · let v : Sphere m := ⟨y.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hy1⟩
    let t : unitInterval := ⟨‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ / 2,
      by constructor <;> linarith [norm_nonneg (x : EuclideanSpace ℝ (Fin (m + 1)))]⟩
    by_cases hx0 : (x : EuclideanSpace ℝ (Fin (m + 1))) = 0
    · refine ⟨Quot.mk _ (u₀, v, t), ?_⟩
      apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
      · rw [joinToBoundary_mk_fst]; dsimp only [t]; rw [hx0, norm_zero]; norm_num
      · rw [joinToBoundary_mk_snd]; dsimp only [v, t]; rw [hx0, norm_zero]; norm_num
    · have hxn : ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      let u : Sphere m := ⟨‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖⁻¹ • x.1, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ hxn]⟩
      refine ⟨Quot.mk _ (u, v, t), ?_⟩
      apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
      · rw [joinToBoundary_mk_fst]; dsimp only [u, t]
        have hmin : min (2 * (‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ / 2)) 1 =
            ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
          have : 2 * (‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ / 2) =
              ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ := by ring
          rw [this, min_eq_left hxle]
        rw [hmin, smul_smul, mul_inv_cancel₀ hxn, one_smul]
      · rw [joinToBoundary_mk_snd]; dsimp only [v, t]
        rw [min_eq_right (by linarith), one_smul]

private lemma compactSpace_join (m : ℕ) : CompactSpace (Join (Sphere m) (Sphere m)) := by
  haveI : CompactSpace (Sphere m) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact ⟨by
    have hsurj : Function.Surjective (Quot.mk (JoinRel (X := Sphere m) (Y := Sphere m))) :=
      Quot.exists_rep
    rw [← Set.range_eq_univ.mpr hsurj]
    exact isCompact_range continuous_quot_mk⟩

/-- Homeomorphism `Join (S^m) (S^m) ≃ₜ ∂(D^{m+1} × D^{m+1})`. -/
private noncomputable def joinToBoundaryHomeo {m : ℕ} (u₀ : Sphere m) :
    Join (Sphere m) (Sphere m) ≃ₜ
      { q : ClosedBall (m + 1) × ClosedBall (m + 1) // q ∈ diskProductBoundary (m + 1) } := by
  haveI : CompactSpace (Join (Sphere m) (Sphere m)) := compactSpace_join m
  let e : Join (Sphere m) (Sphere m) ≃
      { q : ClosedBall (m + 1) × ClosedBall (m + 1) // q ∈ diskProductBoundary (m + 1) } :=
    Equiv.ofBijective (joinToBoundary (m := m))
      ⟨joinToBoundary_injective m, joinToBoundary_surjective u₀⟩
  exact (joinToBoundary (m := m)).continuous.homeoOfEquivCompactToT2 (f := e)

/-! ### Radial extension `∂(D^{m+1} × D^{m+1}) ≃ₜ S^p` to `D^{m+1} × D^{m+1} ≃ₜ D^{p+1}` -/

private noncomputable def maxNorm {d : ℕ} (q : ClosedBall d × ClosedBall d) : ℝ :=
  max ‖(q.1 : EuclideanSpace ℝ (Fin d))‖ ‖(q.2 : EuclideanSpace ℝ (Fin d))‖

private lemma continuous_maxNorm {d : ℕ} : Continuous (maxNorm (d := d)) :=
  (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)).max
    (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))

private lemma maxNorm_nonneg {d : ℕ} (q : ClosedBall d × ClosedBall d) : 0 ≤ maxNorm q :=
  le_max_of_le_left (norm_nonneg _)

private lemma maxNorm_le_one {d : ℕ} (q : ClosedBall d × ClosedBall d) : maxNorm q ≤ 1 :=
  max_le (closedBall_norm_le q.1) (closedBall_norm_le q.2)

private lemma maxNorm_eq_zero_iff {d : ℕ} (q : ClosedBall d × ClosedBall d) :
    maxNorm q = 0 ↔
      (q.1 : EuclideanSpace ℝ (Fin d)) = 0 ∧ (q.2 : EuclideanSpace ℝ (Fin d)) = 0 := by
  constructor
  · intro h
    have h1 : ‖(q.1 : EuclideanSpace ℝ (Fin d))‖ ≤ 0 := le_trans (le_max_left _ _) (le_of_eq h)
    have h2 : ‖(q.2 : EuclideanSpace ℝ (Fin d))‖ ≤ 0 := le_trans (le_max_right _ _) (le_of_eq h)
    exact ⟨norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _)),
           norm_eq_zero.mp (le_antisymm h2 (norm_nonneg _))⟩
  · rintro ⟨h1, h2⟩
    simp [maxNorm, h1, h2]

private noncomputable def projBoundary {d : ℕ} (q : ClosedBall d × ClosedBall d)
    (hq : maxNorm q ≠ 0) :
    { p : ClosedBall d × ClosedBall d // p ∈ diskProductBoundary d } :=
  have hrpos : 0 < maxNorm q := lt_of_le_of_ne (maxNorm_nonneg q) (Ne.symm hq)
  have h1 : ‖(maxNorm q)⁻¹ • (q.1 : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hrpos)),
      inv_mul_le_iff₀ hrpos, mul_one]
    exact le_max_left _ _
  have h2 : ‖(maxNorm q)⁻¹ • (q.2 : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hrpos)),
      inv_mul_le_iff₀ hrpos, mul_one]
    exact le_max_right _ _
  ⟨(⟨(maxNorm q)⁻¹ • q.1.1, by rw [Metric.mem_closedBall, dist_zero_right]; exact h1⟩,
    ⟨(maxNorm q)⁻¹ • q.2.1, by rw [Metric.mem_closedBall, dist_zero_right]; exact h2⟩),
   by
     rw [mem_diskProductBoundary_iff]
     change ‖(maxNorm q)⁻¹ • (q.1 : EuclideanSpace ℝ (Fin d))‖ = 1 ∨
            ‖(maxNorm q)⁻¹ • (q.2 : EuclideanSpace ℝ (Fin d))‖ = 1
     rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hrpos))]
     rcases max_choice ‖(q.1 : EuclideanSpace ℝ (Fin d))‖ ‖(q.2 : EuclideanSpace ℝ (Fin d))‖ with
       hmax | hmax
     · left; change (maxNorm q)⁻¹ * ‖(q.1 : EuclideanSpace ℝ (Fin d))‖ = 1
       rw [← hmax]; exact inv_mul_cancel₀ hq
     · right; change (maxNorm q)⁻¹ * ‖(q.2 : EuclideanSpace ℝ (Fin d))‖ = 1
       rw [← hmax]; exact inv_mul_cancel₀ hq⟩

private noncomputable def radExtFun {d p : ℕ}
    (h : { q : ClosedBall d × ClosedBall d // q ∈ diskProductBoundary d } ≃ₜ Sphere p)
    (q : ClosedBall d × ClosedBall d) : ClosedBall (p + 1) :=
  if hq : maxNorm q = 0 then
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  else
    ⟨maxNorm q • (h (projBoundary q hq) : EuclideanSpace ℝ (Fin (p + 1))), by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (maxNorm_nonneg q), sphere_norm_eq, mul_one]
      exact maxNorm_le_one q⟩

private lemma radExtFun_norm {d p : ℕ}
    (h : { q : ClosedBall d × ClosedBall d // q ∈ diskProductBoundary d } ≃ₜ Sphere p)
    (q : ClosedBall d × ClosedBall d) :
    ‖(radExtFun h q : EuclideanSpace ℝ (Fin (p + 1)))‖ = maxNorm q := by
  unfold radExtFun
  split_ifs with hq
  · simp [hq]
  · simp [norm_smul, Real.norm_of_nonneg (maxNorm_nonneg q), sphere_norm_eq]

private lemma radExtFun_on_boundary {d p : ℕ}
    (h : { q : ClosedBall d × ClosedBall d // q ∈ diskProductBoundary d } ≃ₜ Sphere p)
    (q : ClosedBall d × ClosedBall d) (hq : q ∈ diskProductBoundary d) :
    radExtFun h q = sphereToClosedBall p (h ⟨q, hq⟩) := by
  have hr : maxNorm q = 1 := (max_norm_eq_one_iff q).mpr hq
  have hne : maxNorm q ≠ 0 := by rw [hr]; norm_num
  apply Subtype.ext
  unfold radExtFun
  rw [dif_neg hne]
  have hproj : projBoundary q hne = ⟨q, hq⟩ := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> simp [projBoundary, hr]
  simp [hr, hproj, sphereToClosedBall]

private lemma continuous_radExtFun {d p : ℕ}
    (h : { q : ClosedBall d × ClosedBall d // q ∈ diskProductBoundary d } ≃ₜ Sphere p) :
    Continuous (radExtFun h) := by
  rw [continuous_iff_continuousAt]
  intro q₀
  by_cases hq₀ : maxNorm q₀ = 0
  · rw [ContinuousAt, tendsto_subtype_rng]
    have hval0 : (radExtFun h q₀ : EuclideanSpace ℝ (Fin (p + 1))) = 0 := by
      unfold radExtFun; rw [dif_pos hq₀]
    rw [hval0, tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq : (fun q => ‖(radExtFun h q : EuclideanSpace ℝ (Fin (p + 1)))‖) = maxNorm := by
      funext q; exact radExtFun_norm h q
    rw [hnorm_eq, ← hq₀]
    exact continuous_maxNorm.continuousAt
  · let U : Set (ClosedBall d × ClosedBall d) := { q | maxNorm q ≠ 0 }
    have hUopen : IsOpen U := isOpen_ne.preimage continuous_maxNorm
    have hq₀U : q₀ ∈ U := hq₀
    let g : U → ClosedBall (p + 1) := fun q =>
      ⟨maxNorm q.1 • (h (projBoundary q.1 q.2) : EuclideanSpace ℝ (Fin (p + 1))), by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (maxNorm_nonneg q.1), sphere_norm_eq, mul_one]
        exact maxNorm_le_one q.1⟩
    have hg_cont : Continuous g := by
      refine Continuous.subtype_mk ?_ _
      have hr : Continuous (fun q : U => maxNorm q.1) :=
        continuous_maxNorm.comp continuous_subtype_val
      have hinv : Continuous (fun q : U => (maxNorm q.1)⁻¹) :=
        hr.inv₀ (fun q => q.2)
      have hproj_cont : Continuous (fun q : U => projBoundary q.1 q.2) := by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.prod_mk ?_ ?_
        · exact Continuous.subtype_mk
            (hinv.smul (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))) _
        · exact Continuous.subtype_mk
            (hinv.smul (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))) _
      exact hr.smul (continuous_subtype_val.comp (h.continuous.comp hproj_cont))
    have hEq : Set.EqOn (radExtFun h) (fun q => if hq : q ∈ U then g ⟨q, hq⟩ else radExtFun h q) U := by
      intro q hq
      simp only [dif_pos hq, g, radExtFun, dif_neg hq]
    have hcontOn : ContinuousOn (radExtFun h) U := by
      rw [continuousOn_iff_continuous_restrict]
      have hreq : U.restrict (radExtFun h) = g := by
        funext ⟨q, hq⟩
        simp only [Set.restrict_apply, radExtFun, dif_neg hq, g]
      rw [hreq]
      exact hg_cont
    exact hcontOn.continuousAt (hUopen.mem_nhds hq₀U)

open Classical in
private noncomputable def radExtInv {d p : ℕ}
    (h : { q : ClosedBall d × ClosedBall d // q ∈ diskProductBoundary d } ≃ₜ Sphere p)
    (z : ClosedBall (p + 1)) : ClosedBall d × ClosedBall d :=
  if hz : (z : EuclideanSpace ℝ (Fin (p + 1))) = 0 then
    (⟨0, Metric.mem_closedBall_self zero_le_one⟩, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  else
    let r : ℝ := ‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖
    have hrne : r ≠ 0 := norm_ne_zero_iff.mpr hz
    have hr0 : 0 ≤ r := norm_nonneg _
    have hr1 : r ≤ 1 := closedBall_norm_le z
    let u : Sphere p := ⟨r⁻¹ • z.1, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0),
        inv_mul_cancel₀ hrne]⟩
    let ab := (h.symm u).1
    (⟨r • ab.1.1, by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0]
        exact mul_le_one₀ hr1 (norm_nonneg _) (closedBall_norm_le ab.1)⟩,
     ⟨r • ab.2.1, by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0]
        exact mul_le_one₀ hr1 (norm_nonneg _) (closedBall_norm_le ab.2)⟩)

private lemma radExt_leftInv {d p : ℕ}
    (h : { q : ClosedBall d × ClosedBall d // q ∈ diskProductBoundary d } ≃ₜ Sphere p)
    (q : ClosedBall d × ClosedBall d) : radExtInv h (radExtFun h q) = q := by
  by_cases hq : maxNorm q = 0
  · have ⟨h1, h2⟩ := (maxNorm_eq_zero_iff q).mp hq
    have hz : (radExtFun h q : EuclideanSpace ℝ (Fin (p + 1))) = 0 := by
      unfold radExtFun; rw [dif_pos hq]
    unfold radExtInv
    rw [dif_pos hz]
    exact Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm)
  · have hnorm : ‖(radExtFun h q : EuclideanSpace ℝ (Fin (p + 1)))‖ = maxNorm q :=
      radExtFun_norm h q
    have hz : (radExtFun h q : EuclideanSpace ℝ (Fin (p + 1))) ≠ 0 := by
      intro h0; apply hq; rw [← hnorm, h0, norm_zero]
    unfold radExtInv
    rw [dif_neg hz]
    have hu : (⟨‖(radExtFun h q : EuclideanSpace ℝ (Fin (p + 1)))‖⁻¹ •
        (radExtFun h q : EuclideanSpace ℝ (Fin (p + 1))), by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩ : Sphere p) = h (projBoundary q hq) := by
      apply Subtype.ext
      change ‖(radExtFun h q : EuclideanSpace ℝ (Fin (p + 1)))‖⁻¹ •
        (radExtFun h q : EuclideanSpace ℝ (Fin (p + 1))) = _
      rw [hnorm]
      dsimp only [radExtFun]
      rw [dif_neg hq]
      change (maxNorm q)⁻¹ • (maxNorm q • (h (projBoundary q hq) : EuclideanSpace ℝ (Fin (p + 1)))) = _
      rw [smul_smul, inv_mul_cancel₀ hq, one_smul]
    apply Prod.ext <;> apply Subtype.ext
    · change ‖(radExtFun h q : EuclideanSpace ℝ (Fin (p + 1)))‖ •
        ((h.symm _).1.1 : EuclideanSpace ℝ (Fin d)) = q.1.1
      rw [hu, Homeomorph.symm_apply_apply, hnorm]
      simp [projBoundary, smul_smul, mul_inv_cancel₀ hq]
    · change ‖(radExtFun h q : EuclideanSpace ℝ (Fin (p + 1)))‖ •
        ((h.symm _).1.2 : EuclideanSpace ℝ (Fin d)) = q.2.1
      rw [hu, Homeomorph.symm_apply_apply, hnorm]
      simp [projBoundary, smul_smul, mul_inv_cancel₀ hq]

private lemma radExt_rightInv {d p : ℕ}
    (h : { q : ClosedBall d × ClosedBall d // q ∈ diskProductBoundary d } ≃ₜ Sphere p)
    (z : ClosedBall (p + 1)) : radExtFun h (radExtInv h z) = z := by
  by_cases hz : (z : EuclideanSpace ℝ (Fin (p + 1))) = 0
  · have hq : maxNorm (radExtInv h z) = 0 := by
      unfold radExtInv; rw [dif_pos hz]; simp [maxNorm]
    apply Subtype.ext
    unfold radExtFun
    rw [dif_pos hq]
    exact hz.symm
  · have hrne : ‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hr0 : 0 ≤ ‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖ := norm_nonneg _
    let u : Sphere p := ⟨‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖⁻¹ • z.1, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0),
        inv_mul_cancel₀ hrne]⟩
    have hmax : maxNorm (radExtInv h z) = ‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖ := by
      unfold radExtInv
      rw [dif_neg hz]
      change max ‖‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖ • ((h.symm u).1.1 : EuclideanSpace ℝ (Fin d))‖
          ‖‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖ • ((h.symm u).1.2 : EuclideanSpace ℝ (Fin d))‖ = _
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hr0, ← mul_max_of_nonneg _ _ hr0]
      have h1 : max ‖((h.symm u).1.1 : EuclideanSpace ℝ (Fin d))‖
          ‖((h.symm u).1.2 : EuclideanSpace ℝ (Fin d))‖ = 1 :=
        (max_norm_eq_one_iff (h.symm u).1).mpr (h.symm u).2
      rw [h1, mul_one]
    have hq : maxNorm (radExtInv h z) ≠ 0 := by rw [hmax]; exact hrne
    have hproj : projBoundary (radExtInv h z) hq = h.symm u := by
      apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext
      · change (maxNorm (radExtInv h z))⁻¹ • ((radExtInv h z).1 : EuclideanSpace ℝ (Fin d)) = _
        rw [hmax]
        unfold radExtInv
        rw [dif_neg hz]
        change ‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖⁻¹ •
          (‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖ • ((h.symm u).1.1 : EuclideanSpace ℝ (Fin d))) = _
        rw [smul_smul, inv_mul_cancel₀ hrne, one_smul]
      · change (maxNorm (radExtInv h z))⁻¹ • ((radExtInv h z).2 : EuclideanSpace ℝ (Fin d)) = _
        rw [hmax]
        unfold radExtInv
        rw [dif_neg hz]
        change ‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖⁻¹ •
          (‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖ • ((h.symm u).1.2 : EuclideanSpace ℝ (Fin d))) = _
        rw [smul_smul, inv_mul_cancel₀ hrne, one_smul]
    apply Subtype.ext
    dsimp only [radExtFun]
    rw [dif_neg hq]
    change (maxNorm (radExtInv h z)) •
      (h (projBoundary (radExtInv h z) hq) : EuclideanSpace ℝ (Fin (p + 1))) = z.1
    rw [hproj, Homeomorph.apply_symm_apply, hmax]
    change ‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖ •
      (‖(z : EuclideanSpace ℝ (Fin (p + 1)))‖⁻¹ • (z : EuclideanSpace ℝ (Fin (p + 1)))) = z.1
    rw [smul_smul, mul_inv_cancel₀ hrne, one_smul]

/-- Homeomorphism `D^d × D^d ≃ₜ D^{p+1}` extending a boundary homeomorphism `∂(D^d × D^d) ≃ₜ S^p`. -/
private noncomputable def radExtHomeo {d p : ℕ}
    (h : { q : ClosedBall d × ClosedBall d // q ∈ diskProductBoundary d } ≃ₜ Sphere p) :
    ClosedBall d × ClosedBall d ≃ₜ ClosedBall (p + 1) := by
  haveI : CompactSpace (ClosedBall d) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let e : ClosedBall d × ClosedBall d ≃ ClosedBall (p + 1) :=
    { toFun := radExtFun h
      invFun := radExtInv h
      left_inv := radExt_leftInv h
      right_inv := radExt_rightInv h }
  exact (continuous_radExtFun h).homeoOfEquivCompactToT2 (f := e)

/-! ### Main construction and proof of `SliceModelBundle` -/

/-- **Main theorem (`M3H3C1`)**: every Hopf construction of a two-sided unital multiplication
on `S^{n-1}` (`n ≥ 2`) admits a slice-compatible disk model `(D^n × D^n, ∂) → (M_f, S^n)`. -/
theorem sliceModel : SliceModelBundle := by
  refine ⟨fun n hn μ f hf => ?_⟩
  cases n with
  | zero => omega
  | succ m =>
    rcases hf with ⟨e₁, e₂, hf_eq⟩
    -- Boundary homeomorphism `h : ∂(D^{m+1} × D^{m+1}) ≃ₜ S^{2(m+1)-1}`
    let ψ : { q : ClosedBall (m + 1) × ClosedBall (m + 1) //
        q ∈ diskProductBoundary (m + 1) } ≃ₜ Join (Sphere m) (Sphere m) :=
      (joinToBoundaryHomeo μ.one).symm
    let h : { q : ClosedBall (m + 1) × ClosedBall (m + 1) //
        q ∈ diskProductBoundary (m + 1) } ≃ₜ Sphere (2 * (m + 1) - 1) :=
      ψ.trans e₁.symm
    let Φ : ClosedBall (m + 1) × ClosedBall (m + 1) ≃ₜ ClosedBall (2 * (m + 1) - 1 + 1) :=
      radExtHomeo h
    let char : C(ClosedBall (m + 1) × ClosedBall (m + 1), MappingCone f) :=
      (mappingConeInl f).comp (Φ : C(ClosedBall (m + 1) × ClosedBall (m + 1),
        ClosedBall (2 * (m + 1) - 1 + 1)))
    -- Formula for `char` on the boundary `∂(D^{m+1} × D^{m+1})`
    have hchar_bd : ∀ (q : ClosedBall (m + 1) × ClosedBall (m + 1))
        (hq : q ∈ diskProductBoundary (m + 1)),
        char q = mappingConeInr f (e₂ (hopfConstructionJoin μ (ψ ⟨q, hq⟩))) := by
      intro q hq
      have hΦ : Φ q = sphereToClosedBall (2 * (m + 1) - 1) (h ⟨q, hq⟩) :=
        radExtFun_on_boundary h q hq
      change Quot.mk (MappingConeRel f) (Sum.inl (Φ q)) = _
      rw [hΦ]
      have hglue := Quot.sound (MappingConeRel.glue (f := f) (h ⟨q, hq⟩))
      rw [hglue]
      change mappingConeInr f (f (h ⟨q, hq⟩)) = _
      have hfx : f (h ⟨q, hq⟩) = e₂ (hopfConstructionJoin μ (ψ ⟨q, hq⟩)) := by
        rw [hf_eq]
        change e₂ (hopfConstructionJoin μ (e₁ (e₁.symm (ψ ⟨q, hq⟩)))) = _
        rw [Homeomorph.apply_symm_apply]
      rw [hfx]
    -- Relative homeomorphism `(D^{m+1} × D^{m+1}, ∂) → (M_f, S^{m+1})`
    have hmapsTo : Set.MapsTo char (diskProductBoundary (m + 1)) (bottomCell f) := by
      intro q hq
      rw [hchar_bd q hq]
      exact Set.mem_range_self _
    have hinterior : ∀ q : ClosedBall (m + 1) × ClosedBall (m + 1),
        q ∉ diskProductBoundary (m + 1) →
        Φ q ∈ openDisk (2 * (m + 1) - 1) := by
      intro q hq
      rw [mem_openDisk_iff]
      change ‖(radExtFun h q : EuclideanSpace ℝ (Fin (2 * (m + 1) - 1 + 1)))‖ < 1
      rw [radExtFun_norm]
      exact lt_of_le_of_ne (maxNorm_le_one q) (fun h1 => hq ((max_norm_eq_one_iff q).mp h1))
    have hmapsTo_compl : Set.MapsTo char (diskProductBoundary (m + 1))ᶜ (bottomCell f)ᶜ := by
      intro q hq
      exact fun hy => mk_inl_ne_inr f (hinterior q hq) hy rfl
    have hinv_mem : ∀ y : { y : MappingCone f // y ∉ bottomCell f },
        Φ.symm (openCellSection f y) ∉ diskProductBoundary (m + 1) := by
      intro y hbd
      have hnorm1 : ‖(Φ (Φ.symm (openCellSection f y)) :
          EuclideanSpace ℝ (Fin (2 * (m + 1) - 1 + 1)))‖ = 1 := by
        change ‖(radExtFun h (Φ.symm (openCellSection f y)) :
            EuclideanSpace ℝ (Fin (2 * (m + 1) - 1 + 1)))‖ = 1
        rw [radExtFun_norm]
        exact (max_norm_eq_one_iff _).mpr hbd
      rw [Homeomorph.apply_symm_apply] at hnorm1
      have hlt : ‖(openCellSection f y : EuclideanSpace ℝ (Fin (2 * (m + 1) - 1 + 1)))‖ < 1 :=
        mem_openDisk_iff.mp (openCellSection_mem f y)
      linarith
    have hrelHomeo : RelativeHomeomorph (diskProductBoundary (m + 1)) (bottomCell f) char := by
      refine ⟨hmapsTo, hmapsTo_compl, ?_⟩
      refine ⟨⟨fun y => ⟨Φ.symm (openCellSection f y), hinv_mem y⟩,
        Continuous.subtype_mk (Φ.symm.continuous.comp (openCellSection f).continuous) _⟩, ?_, ?_⟩
      · intro x
        apply Subtype.ext
        have hmem : Φ x.1 ∈ openDisk (2 * (m + 1) - 1) := hinterior x.1 x.2
        have hsec : openCellSection f ⟨char x.1, hmapsTo_compl x.2⟩ = Φ x.1 :=
          openCellSection_mk_inl f hmem
        show Φ.symm (openCellSection f ⟨char x.1, hmapsTo_compl x.2⟩) = x.1
        rw [hsec, Homeomorph.symm_apply_apply]
      · intro y
        change Quot.mk (MappingConeRel f) (Sum.inl (Φ (Φ.symm (openCellSection f y)))) = y.1
        rw [Homeomorph.apply_symm_apply]
        exact mk_inl_openCellSection f y
    -- Note that `unitPoint hn μ` is definitionally `sphereToClosedBall m μ.one` for `n = m + 1`
    let e0 : Sphere m := μ.one
    -- Helper: evaluating `char` on `axialSliceFirst`
    have hfirst_formula : ∀ x : ClosedBall (m + 1),
        let q : ClosedBall (m + 1) × ClosedBall (m + 1) := (x, unitPoint hn μ)
        ∃ (u : Sphere m) (t : unitInterval),
          (t : ℝ) = ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ / 2 ∧
          (x : EuclideanSpace ℝ (Fin (m + 1))) = (2 * (t : ℝ)) • (u : EuclideanSpace ℝ (Fin (m + 1))) ∧
          char q = mappingConeInr f (e₂ (Quot.mk (SuspRel (X := Sphere m)) (u, t))) := by
      intro x q
      have hq_bd : q ∈ diskProductBoundary (m + 1) := by
        rw [mem_diskProductBoundary_iff]; right
        change ‖(e0 : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1
        exact sphere_norm_eq e0
      have hxle : ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ 1 := closedBall_norm_le x
      let t : unitInterval := ⟨‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ / 2,
        by constructor <;> linarith [norm_nonneg (x : EuclideanSpace ℝ (Fin (m + 1)))]⟩
      by_cases hx0 : (x : EuclideanSpace ℝ (Fin (m + 1))) = 0
      · refine ⟨e0, t, rfl, ?_, ?_⟩
        · simp [t, hx0]
        · have hj : joinToBoundaryHomeo e0 (Quot.mk _ (e0, e0, t)) = ⟨q, hq_bd⟩ := by
            apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
            · rw [show (joinToBoundaryHomeo e0 _ : _) = joinToBoundary _ from rfl, joinToBoundary_mk_fst]
              dsimp only [t, q]; rw [hx0, norm_zero]; norm_num
            · rw [show (joinToBoundaryHomeo e0 _ : _) = joinToBoundary _ from rfl, joinToBoundary_mk_snd]
              dsimp only [t, q]; rw [hx0, norm_zero]; norm_num; rfl
          have hψ : ψ ⟨q, hq_bd⟩ = Quot.mk _ (e0, e0, t) := by
            rw [← hj]; exact (joinToBoundaryHomeo e0).symm_apply_apply _
          rw [hchar_bd q hq_bd, hψ]
          change mappingConeInr f (e₂ (Quot.mk _ (μ.mul (e0, μ.one), t))) = _
          rw [μ.mul_one]
      · have hxn : ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
        let u : Sphere m := ⟨‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖⁻¹ • x.1, by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hxn]⟩
        refine ⟨u, t, rfl, ?_, ?_⟩
        · change x.1 = (2 * (‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ / 2)) •
            (‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖⁻¹ • x.1)
          have h2 : 2 * (‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ / 2) =
              ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ := by ring
          rw [h2, smul_smul, mul_inv_cancel₀ hxn, one_smul]
        · have hj : joinToBoundaryHomeo e0 (Quot.mk _ (u, e0, t)) = ⟨q, hq_bd⟩ := by
            apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
            · rw [show (joinToBoundaryHomeo e0 _ : _) = joinToBoundary _ from rfl, joinToBoundary_mk_fst]
              dsimp only [u, t, q]
              have hmin : min (2 * (‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ / 2)) 1 =
                  ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
                have : 2 * (‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ / 2) =
                    ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ := by ring
                rw [this, min_eq_left hxle]
              rw [hmin, smul_smul, mul_inv_cancel₀ hxn, one_smul]
            · rw [show (joinToBoundaryHomeo e0 _ : _) = joinToBoundary _ from rfl, joinToBoundary_mk_snd]
              dsimp only [t, q]
              rw [min_eq_right (by linarith), one_smul]; rfl
          have hψ : ψ ⟨q, hq_bd⟩ = Quot.mk _ (u, e0, t) := by
            rw [← hj]; exact (joinToBoundaryHomeo e0).symm_apply_apply _
          rw [hchar_bd q hq_bd, hψ]
          change mappingConeInr f (e₂ (Quot.mk _ (μ.mul (u, μ.one), t))) = _
          rw [μ.mul_one]
    -- Helper: evaluating `char` on `axialSliceSecond`
    have hsecond_formula : ∀ y : ClosedBall (m + 1),
        let q : ClosedBall (m + 1) × ClosedBall (m + 1) := (unitPoint hn μ, y)
        ∃ (v : Sphere m) (t : unitInterval),
          (t : ℝ) = 1 - ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖ / 2 ∧
          (y : EuclideanSpace ℝ (Fin (m + 1))) = (2 * (1 - (t : ℝ))) • (v : EuclideanSpace ℝ (Fin (m + 1))) ∧
          char q = mappingConeInr f (e₂ (Quot.mk (SuspRel (X := Sphere m)) (v, t))) := by
      intro y q
      have hq_bd : q ∈ diskProductBoundary (m + 1) := by
        rw [mem_diskProductBoundary_iff]; left
        change ‖(e0 : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1
        exact sphere_norm_eq e0
      have hyle : ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ 1 := closedBall_norm_le y
      let t : unitInterval := ⟨1 - ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖ / 2,
        by constructor <;> linarith [norm_nonneg (y : EuclideanSpace ℝ (Fin (m + 1)))]⟩
      by_cases hy0 : (y : EuclideanSpace ℝ (Fin (m + 1))) = 0
      · refine ⟨e0, t, rfl, ?_, ?_⟩
        · simp [t, hy0]
        · have hj : joinToBoundaryHomeo e0 (Quot.mk _ (e0, e0, t)) = ⟨q, hq_bd⟩ := by
            apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
            · rw [show (joinToBoundaryHomeo e0 _ : _) = joinToBoundary _ from rfl, joinToBoundary_mk_fst]
              dsimp only [t, q]; rw [hy0, norm_zero]; norm_num; rfl
            · rw [show (joinToBoundaryHomeo e0 _ : _) = joinToBoundary _ from rfl, joinToBoundary_mk_snd]
              dsimp only [t, q]; rw [hy0, norm_zero]; norm_num
          have hψ : ψ ⟨q, hq_bd⟩ = Quot.mk _ (e0, e0, t) := by
            rw [← hj]; exact (joinToBoundaryHomeo e0).symm_apply_apply _
          rw [hchar_bd q hq_bd, hψ]
          change mappingConeInr f (e₂ (Quot.mk _ (μ.mul (μ.one, e0), t))) = _
          rw [μ.one_mul]
      · have hyn : ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
        let v : Sphere m := ⟨‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖⁻¹ • y.1, by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hyn]⟩
        refine ⟨v, t, rfl, ?_, ?_⟩
        · change y.1 = (2 * (1 - (1 - ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖ / 2))) •
            (‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖⁻¹ • y.1)
          have h2 : 2 * (1 - (1 - ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖ / 2)) =
              ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖ := by ring
          rw [h2, smul_smul, mul_inv_cancel₀ hyn, one_smul]
        · have hj : joinToBoundaryHomeo e0 (Quot.mk _ (e0, v, t)) = ⟨q, hq_bd⟩ := by
            apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
            · rw [show (joinToBoundaryHomeo e0 _ : _) = joinToBoundary _ from rfl, joinToBoundary_mk_fst]
              dsimp only [t, q]
              rw [min_eq_right (by linarith), one_smul]; rfl
            · rw [show (joinToBoundaryHomeo e0 _ : _) = joinToBoundary _ from rfl, joinToBoundary_mk_snd]
              dsimp only [v, t, q]
              have hmin : min (2 * (1 - (1 - ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖ / 2))) 1 =
                  ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
                have : 2 * (1 - (1 - ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖ / 2)) =
                    ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖ := by ring
                rw [this, min_eq_left hyle]
              rw [hmin, smul_smul, mul_inv_cancel₀ hyn, one_smul]
          have hψ : ψ ⟨q, hq_bd⟩ = Quot.mk _ (e0, v, t) := by
            rw [← hj]; exact (joinToBoundaryHomeo e0).symm_apply_apply _
          rw [hchar_bd q hq_bd, hψ]
          change mappingConeInr f (e₂ (Quot.mk _ (μ.mul (μ.one, v), t))) = _
          rw [μ.one_mul]
    -- Slice 1 image
    have hslice1_img : char '' axialSliceFirst (m + 1) hn μ =
        mappingConeInr f '' (e₂ '' suspLower (m + 1)) := by
      ext w
      constructor
      · rintro ⟨⟨x, y⟩, hy, rfl⟩
        have hy_eq : y = unitPoint hn μ := hy
        subst hy_eq
        rcases hfirst_formula x with ⟨u, t, ht_eq, _, hchar_eq⟩
        rw [hchar_eq]
        refine ⟨e₂ (Quot.mk _ (u, t)), ⟨Quot.mk _ (u, t), ⟨u, t, ?_, rfl⟩, rfl⟩, rfl⟩
        linarith [closedBall_norm_le x]
      · rintro ⟨_, ⟨_, ⟨u, t, ht_le, rfl⟩, rfl⟩, rfl⟩
        let u' : Sphere m := u
        let x : ClosedBall (m + 1) := ⟨(2 * (t : ℝ)) • (u' : EuclideanSpace ℝ (Fin (m + 1))), by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (by linarith [t.2.1]), sphere_norm_eq, mul_one]
          linarith⟩
        have hq_bd : (x, unitPoint hn μ) ∈ diskProductBoundary (m + 1) := by
          rw [mem_diskProductBoundary_iff]; right
          change ‖(e0 : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1
          exact sphere_norm_eq e0
        have hj : joinToBoundaryHomeo e0 (Quot.mk _ (u', e0, t)) =
            ⟨(x, unitPoint hn μ), hq_bd⟩ := by
          apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
          · rw [show (joinToBoundaryHomeo e0 _ : _) = joinToBoundary _ from rfl, joinToBoundary_mk_fst]
            dsimp only [x]; rw [min_eq_left (by linarith)]
          · rw [show (joinToBoundaryHomeo e0 _ : _) = joinToBoundary _ from rfl, joinToBoundary_mk_snd]
            rw [min_eq_right (by linarith), one_smul]; rfl
        have hψ : ψ ⟨(x, unitPoint hn μ), hq_bd⟩ = Quot.mk _ (u', e0, t) := by
          rw [← hj]; exact (joinToBoundaryHomeo e0).symm_apply_apply _
        refine ⟨(x, unitPoint hn μ), rfl, ?_⟩
        rw [hchar_bd (x, unitPoint hn μ) hq_bd, hψ]
        change mappingConeInr f (e₂ (Quot.mk _ (μ.mul (u, μ.one), t))) = _
        rw [μ.mul_one]
    -- Slice 2 image
    have hslice2_img : char '' axialSliceSecond (m + 1) hn μ =
        mappingConeInr f '' (e₂ '' suspUpper (m + 1)) := by
      ext w
      constructor
      · rintro ⟨⟨x, y⟩, hx, rfl⟩
        have hx_eq : x = unitPoint hn μ := hx
        subst hx_eq
        rcases hsecond_formula y with ⟨v, t, ht_eq, _, hchar_eq⟩
        rw [hchar_eq]
        refine ⟨e₂ (Quot.mk _ (v, t)), ⟨Quot.mk _ (v, t), ⟨v, t, ?_, rfl⟩, rfl⟩, rfl⟩
        linarith [closedBall_norm_le y]
      · rintro ⟨_, ⟨_, ⟨v, t, ht_ge, rfl⟩, rfl⟩, rfl⟩
        let v' : Sphere m := v
        let y : ClosedBall (m + 1) := ⟨(2 * (1 - (t : ℝ))) • (v' : EuclideanSpace ℝ (Fin (m + 1))), by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (by linarith [t.2.2]), sphere_norm_eq, mul_one]
          linarith⟩
        have hq_bd : (unitPoint hn μ, y) ∈ diskProductBoundary (m + 1) := by
          rw [mem_diskProductBoundary_iff]; left
          change ‖(e0 : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1
          exact sphere_norm_eq e0
        have hj : joinToBoundaryHomeo e0 (Quot.mk _ (e0, v', t)) =
            ⟨(unitPoint hn μ, y), hq_bd⟩ := by
          apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
          · rw [show (joinToBoundaryHomeo e0 _ : _) = joinToBoundary _ from rfl, joinToBoundary_mk_fst]
            rw [min_eq_right (by linarith), one_smul]; rfl
          · rw [show (joinToBoundaryHomeo e0 _ : _) = joinToBoundary _ from rfl, joinToBoundary_mk_snd]
            dsimp only [y]; rw [min_eq_left (by linarith)]
        have hψ : ψ ⟨(unitPoint hn μ, y), hq_bd⟩ = Quot.mk _ (e0, v', t) := by
          rw [← hj]; exact (joinToBoundaryHomeo e0).symm_apply_apply _
        refine ⟨(unitPoint hn μ, y), rfl, ?_⟩
        rw [hchar_bd (unitPoint hn μ, y) hq_bd, hψ]
        change mappingConeInr f (e₂ (Quot.mk _ (μ.mul (μ.one, v), t))) = _
        rw [μ.one_mul]
    -- Slice 1 injectivity
    have hslice1_inj : Set.InjOn char (axialSliceFirst (m + 1) hn μ) := by
      rintro ⟨x₁, y₁⟩ hy₁ ⟨x₂, y₂⟩ hy₂ hchar_eq
      have hy₁' : y₁ = unitPoint hn μ := hy₁
      have hy₂' : y₂ = unitPoint hn μ := hy₂
      subst hy₁'; subst hy₂'
      rcases hfirst_formula x₁ with ⟨u₁, t₁, ht₁, hx₁, hch₁⟩
      rcases hfirst_formula x₂ with ⟨u₂, t₂, ht₂, hx₂, hch₂⟩
      rw [hch₁, hch₂] at hchar_eq
      have hsusp := e₂.injective (mappingConeInr_injective f hchar_eq)
      obtain ⟨ht_eq, hu_eq⟩ := susp_mk_eq_imp hsusp
      subst ht_eq
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      by_cases ht0 : (t₁ : ℝ) = 0
      · rw [hx₁, hx₂, ht0]; simp
      · have hpos : 0 < (t₁ : ℝ) := lt_of_le_of_ne t₁.2.1 (Ne.symm ht0)
        have hlt1 : (t₁ : ℝ) < 1 := by linarith [closedBall_norm_le x₁]
        rw [hx₁, hx₂, hu_eq hpos hlt1]
    -- Slice 2 injectivity
    have hslice2_inj : Set.InjOn char (axialSliceSecond (m + 1) hn μ) := by
      rintro ⟨x₁, y₁⟩ hx₁ ⟨x₂, y₂⟩ hx₂ hchar_eq
      have hx₁' : x₁ = unitPoint hn μ := hx₁
      have hx₂' : x₂ = unitPoint hn μ := hx₂
      subst hx₁'; subst hx₂'
      rcases hsecond_formula y₁ with ⟨v₁, t₁, ht₁, hy₁, hch₁⟩
      rcases hsecond_formula y₂ with ⟨v₂, t₂, ht₂, hy₂, hch₂⟩
      rw [hch₁, hch₂] at hchar_eq
      have hsusp := e₂.injective (mappingConeInr_injective f hchar_eq)
      obtain ⟨ht_eq, hv_eq⟩ := susp_mk_eq_imp hsusp
      subst ht_eq
      refine Prod.ext rfl ?_
      apply Subtype.ext
      by_cases ht1 : (t₁ : ℝ) = 1
      · rw [hy₁, hy₂, ht1]; simp
      · have hpos : 0 < (t₁ : ℝ) := by linarith [closedBall_norm_le y₁]
        have hlt1 : (t₁ : ℝ) < 1 := lt_of_le_of_ne t₁.2.2 ht1
        rw [hy₁, hy₂, hv_eq hpos hlt1]
    exact ⟨⟨char, hrelHomeo, e₁, e₂, hf_eq, hslice1_img, hslice2_img, hslice1_inj, hslice2_inj⟩⟩

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.SliceModel
