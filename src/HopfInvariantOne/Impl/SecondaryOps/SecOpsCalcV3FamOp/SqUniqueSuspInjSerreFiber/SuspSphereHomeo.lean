import HopfInvariantOne.Specs.HopfConstructionAux

/-!
# Homeomorphism `Suspension (Sphere m) ≃ₜ Sphere (m + 1)`

Provides the standard suspension-sphere homeomorphism `suspSphereHomeo m`
mapping `[x, t] ↦ (√(1 - (2t - 1)²) · x, 2t - 1) ∈ S^{m+1}`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux

lemma mem_sphere_iff_sum_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↔ ∑ i : Fin d, (v i) ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
  constructor
  · intro h
    have hsq : (Real.sqrt (∑ i : Fin d, ‖v i‖ ^ 2)) ^ 2 = 1 ^ 2 := by rw [h]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  · intro h
    have h' : ∑ i : Fin d, ‖v i‖ ^ 2 = 1 := by simpa [Real.norm_eq_abs, sq_abs] using h
    rw [h', Real.sqrt_one]

lemma euclid_symm_apply {d : ℕ} (f : Fin d → ℝ) (i : Fin d) :
    ((EuclideanSpace.equiv (Fin d) ℝ).symm f) i = f i := rfl

/-- Standard basepoint `(1, 0, …, 0) ∈ Sphere m`. -/
noncomputable def sphereBasepoint (m : ℕ) : Sphere m :=
  ⟨(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (fun i => if i = 0 then 1 else 0), by
    rw [mem_sphere_iff_sum_sq]
    simp [euclid_symm_apply]⟩

/-- Antipodal basepoint `(-1, 0, …, 0) ∈ Sphere m`. -/
noncomputable def sphereNegBasepoint (m : ℕ) : Sphere m :=
  ⟨(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (fun i => if i = 0 then -1 else 0), by
    rw [mem_sphere_iff_sum_sq]
    simp [euclid_symm_apply]⟩

private instance instCompactSpaceSuspSphere (m : ℕ) :
    CompactSpace (Suspension (Sphere m)) := by
  haveI : CompactSpace (Sphere m) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
  haveI : CompactSpace (Sphere m × unitInterval) := inferInstance
  refine ⟨?_⟩
  have hrange : Set.range (Quot.mk (SuspRel (X := Sphere m))) = Set.univ :=
    Set.range_eq_univ.mpr Quot.exists_rep
  rw [← hrange]
  exact isCompact_range continuous_quot_mk

private lemma susp_rad_nonneg (t : unitInterval) : 0 ≤ 1 - (2 * (t : ℝ) - 1) ^ 2 := by
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  nlinarith

private noncomputable def suspRaw (m : ℕ)
    (p : Sphere m × unitInterval) : Sphere (m + 1) :=
  ⟨(EuclideanSpace.equiv (Fin (m + 1 + 1)) ℝ).symm (fun k =>
      if hk : k.val < m + 1 then
        Real.sqrt (1 - (2 * (p.2 : ℝ) - 1) ^ 2) * p.1.1 ⟨k.val, hk⟩
      else
        2 * (p.2 : ℝ) - 1), by
    rw [mem_sphere_iff_sum_sq, Fin.sum_univ_castSucc]
    have hx : ∑ i : Fin (m + 1), (p.1.1 i) ^ 2 = 1 :=
      (mem_sphere_iff_sum_sq p.1.1).mp p.1.2
    have hrad : 0 ≤ 1 - (2 * (p.2 : ℝ) - 1) ^ 2 := susp_rad_nonneg p.2
    have h1 : (∑ i : Fin (m + 1),
        (((EuclideanSpace.equiv (Fin (m + 1 + 1)) ℝ).symm fun k =>
          if hk : k.val < m + 1 then
            Real.sqrt (1 - (2 * (p.2 : ℝ) - 1) ^ 2) * p.1.1 ⟨k.val, hk⟩
          else 2 * (p.2 : ℝ) - 1) i.castSucc) ^ 2) = 1 - (2 * (p.2 : ℝ) - 1) ^ 2 := by
      have hterm : ∀ i : Fin (m + 1),
          (((EuclideanSpace.equiv (Fin (m + 1 + 1)) ℝ).symm fun k =>
            if hk : k.val < m + 1 then
              Real.sqrt (1 - (2 * (p.2 : ℝ) - 1) ^ 2) * p.1.1 ⟨k.val, hk⟩
            else 2 * (p.2 : ℝ) - 1) i.castSucc) ^ 2 =
          (1 - (2 * (p.2 : ℝ) - 1) ^ 2) * (p.1.1 i) ^ 2 := by
        intro i
        simp only [euclid_symm_apply, Fin.coe_castSucc, i.isLt, ↓reduceDIte,
          mul_pow, Real.sq_sqrt hrad, Fin.eta]
      simp_rw [hterm, ← Finset.mul_sum, hx, mul_one]
    have h2 : (((EuclideanSpace.equiv (Fin (m + 1 + 1)) ℝ).symm fun k =>
          if hk : k.val < m + 1 then
            Real.sqrt (1 - (2 * (p.2 : ℝ) - 1) ^ 2) * p.1.1 ⟨k.val, hk⟩
          else 2 * (p.2 : ℝ) - 1) (Fin.last (m + 1))) ^ 2 = (2 * (p.2 : ℝ) - 1) ^ 2 := by
      simp [Fin.val_last]
    rw [h1, h2]
    ring⟩

private lemma suspRaw_continuous (m : ℕ) : Continuous (suspRaw m) := by
  refine Continuous.subtype_mk ?_ _
  refine ((EuclideanSpace.equiv (Fin (m + 1 + 1)) ℝ).symm.continuous).comp ?_
  refine continuous_pi fun k => ?_
  by_cases hk : k.val < m + 1
  · simp only [hk, ↓reduceDIte]
    have ht : Continuous (fun p : Sphere m × unitInterval => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hrad : Continuous (fun p : Sphere m × unitInterval =>
        Real.sqrt (1 - (2 * (p.2 : ℝ) - 1) ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (((continuous_const.mul ht).sub continuous_const).pow 2))
    have hx : Continuous (fun p : Sphere m × unitInterval => p.1.1 ⟨k.val, hk⟩) :=
      (EuclideanSpace.proj (⟨k.val, hk⟩ : Fin (m + 1))).continuous.comp
        (continuous_subtype_val.comp continuous_fst)
    exact hrad.mul hx
  · simp only [hk, ↓reduceDIte]
    have ht : Continuous (fun p : Sphere m × unitInterval => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact (continuous_const.mul ht).sub continuous_const

private noncomputable def suspToSphere (m : ℕ) :
    Suspension (Sphere m) → Sphere (m + 1) :=
  Quot.lift (suspRaw m) (by
    intro a b h
    cases h with
    | zero x x' =>
      apply Subtype.ext
      ext k
      simp only [suspRaw, euclid_symm_apply]
      by_cases hk : k.val < m + 1
      · simp only [hk, ↓reduceDIte]; norm_num
      · simp [hk]
    | one x x' =>
      apply Subtype.ext
      ext k
      simp only [suspRaw, euclid_symm_apply]
      by_cases hk : k.val < m + 1
      · simp only [hk, ↓reduceDIte]; norm_num
      · simp [hk])

private lemma suspToSphere_continuous (m : ℕ) : Continuous (suspToSphere m) :=
  continuous_quot_lift _ (suspRaw_continuous m)

private lemma suspToSphere_injective (m : ℕ) : Function.Injective (suspToSphere m) := by
  intro q₁ q₂ hq
  induction q₁ using Quot.ind with
  | _ p₁ =>
    induction q₂ using Quot.ind with
    | _ p₂ =>
      rcases p₁ with ⟨x₁, t₁⟩
      rcases p₂ with ⟨x₂, t₂⟩
      change suspRaw m (x₁, t₁) = suspRaw m (x₂, t₂) at hq
      have hcoord : ∀ k : Fin (m + 1 + 1),
          (suspRaw m (x₁, t₁)).1 k = (suspRaw m (x₂, t₂)).1 k := fun k => by rw [hq]
      have hlast : 2 * (t₁ : ℝ) - 1 = 2 * (t₂ : ℝ) - 1 := by
        have h := hcoord (Fin.last (m + 1))
        simpa [suspRaw, Fin.val_last] using h
      have ht : t₁ = t₂ := Subtype.ext (by linarith)
      subst ht
      by_cases ht0 : (t₁ : ℝ) = 0
      · have ht_eq : t₁ = 0 := Subtype.ext ht0
        subst ht_eq
        exact Quot.sound (SuspRel.zero x₁ x₂)
      · by_cases ht1 : (t₁ : ℝ) = 1
        · have ht_eq : t₁ = 1 := Subtype.ext ht1
          subst ht_eq
          exact Quot.sound (SuspRel.one x₁ x₂)
        · have hpos : 0 < 1 - (2 * (t₁ : ℝ) - 1) ^ 2 := by
            have h0 : 0 < (t₁ : ℝ) := lt_of_le_of_ne t₁.2.1 (Ne.symm ht0)
            have h1 : (t₁ : ℝ) < 1 := lt_of_le_of_ne t₁.2.2 ht1
            nlinarith
          have hsqrt : Real.sqrt (1 - (2 * (t₁ : ℝ) - 1) ^ 2) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr hpos)
          have hx : x₁ = x₂ := by
            apply Subtype.ext
            ext i
            have h := hcoord i.castSucc
            simp only [suspRaw, euclid_symm_apply, Fin.coe_castSucc,
              i.isLt, ↓reduceDIte, Fin.eta] at h
            exact mul_left_cancel₀ hsqrt h
          subst hx
          rfl

private lemma suspToSphere_surjective (m : ℕ) : Function.Surjective (suspToSphere m) := by
  intro w
  let s : ℝ := w.1 (Fin.last (m + 1))
  let r : ℝ := ∑ i : Fin (m + 1), (w.1 i.castSucc) ^ 2
  have hr_nonneg : 0 ≤ r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : r + s ^ 2 = 1 := by
    have hw := (mem_sphere_iff_sum_sq w.1).mp w.2
    rw [Fin.sum_univ_castSucc] at hw
    exact hw
  have hs_le1 : s ≤ 1 := by nlinarith
  have hs_ge1 : -1 ≤ s := by nlinarith
  let t : unitInterval := ⟨(s + 1) / 2, ⟨by linarith, by linarith⟩⟩
  have ht_eq : 2 * (t : ℝ) - 1 = s := by
    change 2 * ((s + 1) / 2) - 1 = s
    ring
  have hr_eq : 1 - (2 * (t : ℝ) - 1) ^ 2 = r := by
    rw [ht_eq]
    linarith
  by_cases hr0 : r = 0
  · have hw' : ∀ i : Fin (m + 1), w.1 i.castSucc = 0 := by
      intro i
      have hsq : (w.1 i.castSucc) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w.1 j.castSucc))).mp hr0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hsq
    refine ⟨Quot.mk _ (sphereBasepoint m, t), ?_⟩
    apply Subtype.ext
    ext k
    simp only [suspToSphere, suspRaw, euclid_symm_apply]
    by_cases hk : k.val < m + 1
    · simp only [hk, ↓reduceDIte, hr_eq, hr0, Real.sqrt_zero, zero_mul]
      have h := hw' ⟨k.val, hk⟩
      have hk_eq : (⟨k.val, hk⟩ : Fin (m + 1)).castSucc = k := Fin.ext rfl
      rw [hk_eq] at h
      exact h.symm
    · simp only [hk, ↓reduceDIte, ht_eq]
      have hk_eq : k = Fin.last (m + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hk_eq]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
    have hsqrt_ne : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr_pos)
    let x : Sphere m :=
      ⟨(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (fun i => (Real.sqrt r)⁻¹ * w.1 i.castSucc), by
        rw [mem_sphere_iff_sum_sq]
        simp only [euclid_symm_apply, mul_pow, ← Finset.mul_sum]
        rw [inv_pow, Real.sq_sqrt hr_nonneg]
        exact inv_mul_cancel₀ hr0⟩
    refine ⟨Quot.mk _ (x, t), ?_⟩
    apply Subtype.ext
    ext k
    simp only [suspToSphere, suspRaw, euclid_symm_apply]
    by_cases hk : k.val < m + 1
    · simp only [hk, ↓reduceDIte, hr_eq, x, euclid_symm_apply]
      rw [← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
      congr 1
    · simp only [hk, ↓reduceDIte, ht_eq]
      have hk_eq : k = Fin.last (m + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hk_eq]

/-- Homeomorphism `Suspension (Sphere m) ≃ₜ Sphere (m + 1)`. -/
noncomputable def suspSphereHomeo (m : ℕ) :
    Suspension (Sphere m) ≃ₜ Sphere (m + 1) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (suspToSphere m) ⟨suspToSphere_injective m, suspToSphere_surjective m⟩)
    (suspToSphere_continuous m)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber
