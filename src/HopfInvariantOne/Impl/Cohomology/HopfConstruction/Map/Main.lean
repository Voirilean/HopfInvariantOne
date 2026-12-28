import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph
import Mathlib.Topology.UnitInterval
import HopfInvariantOne.Specs.HopfConstructionAux

/-!
# Hopf Construction Map (Adams 1960, §1.1, p. 21, [36])

For every `n ≥ 2` and every continuous multiplication with unit
`μ : ContinuousProductWithUnit (Sphere (n - 1))`, this module constructs a
continuous map `f : C(Sphere (2 * n - 1), Sphere n)` satisfying
`IsHopfConstruction n μ f` by exhibiting explicit homeomorphisms:

* `joinSphereHomeo m : Join (Sphere m) (Sphere m) ≃ₜ Sphere (2 * m + 1)`,
  defined via `[x, y, t] ↦ (√t · x, √(1 - t) · y) ∈ ℝ^{m+1} × ℝ^{m+1}`;
* `suspSphereHomeo m : Suspension (Sphere m) ≃ₜ Sphere (m + 1)`,
  defined via `[x, t] ↦ (√(1 - (2t - 1)²) · x, 2t - 1) ∈ ℝ^{m+1} × ℝ`.

Both maps are continuous bijections from a compact quotient space to a Hausdorff
sphere, hence homeomorphisms by `Continuous.homeoOfEquivCompactToT2`.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.Map

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux

/-! ### Auxiliary Euclidean-sphere and compactness lemmas -/

@[simp] private lemma euclid_symm_apply {d : ℕ} (f : Fin d → ℝ) (i : Fin d) :
    (EuclideanSpace.equiv (Fin d) ℝ).symm f i = f i := rfl

private lemma sphere_sum_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs]

private lemma mem_sphere_iff_sum_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↔ ∑ i : Fin d, (x i) ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  constructor
  · intro h
    rw [← sphere_sum_sq, h, one_pow]
  · intro h
    rw [EuclideanSpace.norm_eq]
    have h' : (∑ i : Fin d, ‖x i‖ ^ 2) = 1 := by
      simpa [Real.norm_eq_abs] using h
    rw [h', Real.sqrt_one]

private noncomputable def sphereBasepoint (m : ℕ) : Sphere m :=
  ⟨(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (fun i => if i.val = 0 then 1 else 0), by
    rw [mem_sphere_iff_sum_sq]
    have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1))]
    · simp
    · intro b _ hb
      have hne : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [hne]
    · intro h
      exact (h h0).elim⟩

private def sphereCast {a b : ℕ} (h : a = b) : Sphere a ≃ₜ Sphere b := by
  subst h
  exact Homeomorph.refl _

private instance instCompactSpaceSphere (m : ℕ) : CompactSpace (Sphere m) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)

private instance instCompactSpaceJoinSphere (m : ℕ) :
    CompactSpace (Join (Sphere m) (Sphere m)) :=
  ⟨by
    have h : (Set.univ : Set (Join (Sphere m) (Sphere m))) =
        Set.range (Quot.mk (JoinRel (X := Sphere m) (Y := Sphere m))) :=
      (Set.range_eq_univ.mpr Quot.exists_rep).symm
    rw [h]
    exact isCompact_range continuous_quot_mk⟩

private instance instCompactSpaceSuspSphere (m : ℕ) :
    CompactSpace (Suspension (Sphere m)) :=
  ⟨by
    have h : (Set.univ : Set (Suspension (Sphere m))) =
        Set.range (Quot.mk (SuspRel (X := Sphere m))) :=
      (Set.range_eq_univ.mpr Quot.exists_rep).symm
    rw [h]
    exact isCompact_range continuous_quot_mk⟩

private lemma sum_fin_double (m : ℕ) (f : Fin (2 * m + 1 + 1) → ℝ) :
    ∑ k : Fin (2 * m + 1 + 1), f k =
      (∑ i : Fin (m + 1), f ⟨i.val, by omega⟩) +
      (∑ j : Fin (m + 1), f ⟨m + 1 + j.val, by omega⟩) := by
  rw [← Equiv.sum_comp (finCongr (by omega : (m + 1) + (m + 1) = 2 * m + 1 + 1))]
  rw [Fin.sum_univ_add]
  congr 1

/-! ### Homeomorphism `Join (Sphere m) (Sphere m) ≃ₜ Sphere (2 * m + 1)` -/

private noncomputable def joinRaw (m : ℕ)
    (p : Sphere m × Sphere m × unitInterval) : Sphere (2 * m + 1) :=
  ⟨(EuclideanSpace.equiv (Fin (2 * m + 1 + 1)) ℝ).symm (fun k =>
      if hk : k.val < m + 1 then
        Real.sqrt (p.2.2 : ℝ) * p.1.1 ⟨k.val, hk⟩
      else
        Real.sqrt (1 - (p.2.2 : ℝ)) * p.2.1.1 ⟨k.val - (m + 1), by omega⟩), by
    rw [mem_sphere_iff_sum_sq, sum_fin_double m]
    have hx : ∑ i : Fin (m + 1), (p.1.1 i) ^ 2 = 1 :=
      (mem_sphere_iff_sum_sq p.1.1).mp p.1.2
    have hy : ∑ j : Fin (m + 1), (p.2.1.1 j) ^ 2 = 1 :=
      (mem_sphere_iff_sum_sq p.2.1.1).mp p.2.1.2
    have ht0 : 0 ≤ (p.2.2 : ℝ) := p.2.2.2.1
    have ht1 : 0 ≤ 1 - (p.2.2 : ℝ) := sub_nonneg.mpr p.2.2.2.2
    have h1 : (∑ i : Fin (m + 1),
        (((EuclideanSpace.equiv (Fin (2 * m + 1 + 1)) ℝ).symm fun k =>
          if hk : k.val < m + 1 then Real.sqrt (p.2.2 : ℝ) * p.1.1 ⟨k.val, hk⟩
          else Real.sqrt (1 - (p.2.2 : ℝ)) * p.2.1.1 ⟨k.val - (m + 1), by omega⟩)
          ⟨i.val, by omega⟩) ^ 2) = (p.2.2 : ℝ) := by
      have hterm : ∀ i : Fin (m + 1),
          (((EuclideanSpace.equiv (Fin (2 * m + 1 + 1)) ℝ).symm fun k =>
            if hk : k.val < m + 1 then Real.sqrt (p.2.2 : ℝ) * p.1.1 ⟨k.val, hk⟩
            else Real.sqrt (1 - (p.2.2 : ℝ)) * p.2.1.1 ⟨k.val - (m + 1), by omega⟩)
            ⟨i.val, by omega⟩) ^ 2 = (p.2.2 : ℝ) * (p.1.1 i) ^ 2 := by
        intro i
        simp only [euclid_symm_apply, i.isLt, ↓reduceDIte, mul_pow, Real.sq_sqrt ht0, Fin.eta]
      simp_rw [hterm, ← Finset.mul_sum, hx, mul_one]
    have h2 : (∑ j : Fin (m + 1),
        (((EuclideanSpace.equiv (Fin (2 * m + 1 + 1)) ℝ).symm fun k =>
          if hk : k.val < m + 1 then Real.sqrt (p.2.2 : ℝ) * p.1.1 ⟨k.val, hk⟩
          else Real.sqrt (1 - (p.2.2 : ℝ)) * p.2.1.1 ⟨k.val - (m + 1), by omega⟩)
          ⟨m + 1 + j.val, by omega⟩) ^ 2) = 1 - (p.2.2 : ℝ) := by
      have hterm : ∀ j : Fin (m + 1),
          (((EuclideanSpace.equiv (Fin (2 * m + 1 + 1)) ℝ).symm fun k =>
            if hk : k.val < m + 1 then Real.sqrt (p.2.2 : ℝ) * p.1.1 ⟨k.val, hk⟩
            else Real.sqrt (1 - (p.2.2 : ℝ)) * p.2.1.1 ⟨k.val - (m + 1), by omega⟩)
            ⟨m + 1 + j.val, by omega⟩) ^ 2 = (1 - (p.2.2 : ℝ)) * (p.2.1.1 j) ^ 2 := by
        intro j
        have hnot : ¬ (m + 1 + j.val < m + 1) := by omega
        have hsub : (⟨m + 1 + j.val - (m + 1), by omega⟩ : Fin (m + 1)) = j :=
          Fin.ext (by dsimp; omega)
        simp only [euclid_symm_apply, hnot, ↓reduceDIte, mul_pow, Real.sq_sqrt ht1]
        congr 2
        exact congrArg p.2.1.1 hsub
      simp_rw [hterm, ← Finset.mul_sum, hy, mul_one]
    rw [h1, h2]
    ring⟩

private lemma joinRaw_continuous (m : ℕ) : Continuous (joinRaw m) := by
  refine Continuous.subtype_mk ?_ _
  refine ((EuclideanSpace.equiv (Fin (2 * m + 1 + 1)) ℝ).symm.continuous).comp ?_
  refine continuous_pi fun k => ?_
  by_cases hk : k.val < m + 1
  · simp only [hk, ↓reduceDIte]
    have ht : Continuous (fun p : Sphere m × Sphere m × unitInterval => (p.2.2 : ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    have hx : Continuous (fun p : Sphere m × Sphere m × unitInterval => p.1.1 ⟨k.val, hk⟩) :=
      (EuclideanSpace.proj (⟨k.val, hk⟩ : Fin (m + 1))).continuous.comp
        (continuous_subtype_val.comp continuous_fst)
    exact (Real.continuous_sqrt.comp ht).mul hx
  · simp only [hk, ↓reduceDIte]
    have ht : Continuous (fun p : Sphere m × Sphere m × unitInterval => 1 - (p.2.2 : ℝ)) :=
      continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    have hy : Continuous (fun p : Sphere m × Sphere m × unitInterval =>
        p.2.1.1 ⟨k.val - (m + 1), by omega⟩) :=
      (EuclideanSpace.proj (⟨k.val - (m + 1), by omega⟩ : Fin (m + 1))).continuous.comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    exact (Real.continuous_sqrt.comp ht).mul hy

private noncomputable def joinToSphere (m : ℕ) :
    Join (Sphere m) (Sphere m) → Sphere (2 * m + 1) :=
  Quot.lift (joinRaw m) (by
    intro a b h
    cases h with
    | zero x x' y =>
      apply Subtype.ext
      ext k
      simp only [joinRaw, euclid_symm_apply]
      by_cases hk : k.val < m + 1 <;> simp [hk]
    | one x y y' =>
      apply Subtype.ext
      ext k
      simp only [joinRaw, euclid_symm_apply]
      by_cases hk : k.val < m + 1 <;> simp [hk])

private lemma joinToSphere_continuous (m : ℕ) : Continuous (joinToSphere m) :=
  continuous_quot_lift _ (joinRaw_continuous m)

private lemma joinToSphere_injective (m : ℕ) : Function.Injective (joinToSphere m) := by
  intro q₁ q₂ hq
  induction q₁ using Quot.ind with
  | _ p₁ =>
    induction q₂ using Quot.ind with
    | _ p₂ =>
      rcases p₁ with ⟨x₁, y₁, t₁⟩
      rcases p₂ with ⟨x₂, y₂, t₂⟩
      change joinRaw m (x₁, y₁, t₁) = joinRaw m (x₂, y₂, t₂) at hq
      have hcoord : ∀ k : Fin (2 * m + 1 + 1),
          (joinRaw m (x₁, y₁, t₁)).1 k = (joinRaw m (x₂, y₂, t₂)).1 k := fun k => by
        rw [hq]
      have hfirst : ∀ i : Fin (m + 1),
          Real.sqrt (t₁ : ℝ) * x₁.1 i = Real.sqrt (t₂ : ℝ) * x₂.1 i := by
        intro i
        have h := hcoord ⟨i.val, by omega⟩
        simp only [joinRaw, euclid_symm_apply, i.isLt, ↓reduceDIte, Fin.eta] at h
        exact h
      have hsecond : ∀ j : Fin (m + 1),
          Real.sqrt (1 - (t₁ : ℝ)) * y₁.1 j = Real.sqrt (1 - (t₂ : ℝ)) * y₂.1 j := by
        intro j
        have h := hcoord ⟨m + 1 + j.val, by omega⟩
        have hnot : ¬ (m + 1 + j.val < m + 1) := by omega
        have hsub : (⟨m + 1 + j.val - (m + 1), by omega⟩ : Fin (m + 1)) = j :=
          Fin.ext (by dsimp; omega)
        simp only [joinRaw, euclid_symm_apply, hnot, ↓reduceDIte] at h
        convert h using 2 <;> exact congrArg _ hsub.symm
      have ht_val : (t₁ : ℝ) = (t₂ : ℝ) := by
        have hsum :
            (∑ i : Fin (m + 1), (Real.sqrt (t₁ : ℝ) * x₁.1 i) ^ 2) =
            (∑ i : Fin (m + 1), (Real.sqrt (t₂ : ℝ) * x₂.1 i) ^ 2) :=
          Finset.sum_congr rfl fun i _ => by rw [hfirst i]
        have hx₁ : ∑ i : Fin (m + 1), (x₁.1 i) ^ 2 = 1 :=
          (mem_sphere_iff_sum_sq x₁.1).mp x₁.2
        have hx₂ : ∑ i : Fin (m + 1), (x₂.1 i) ^ 2 = 1 :=
          (mem_sphere_iff_sum_sq x₂.1).mp x₂.2
        simp_rw [mul_pow, Real.sq_sqrt t₁.2.1, Real.sq_sqrt t₂.2.1, ← Finset.mul_sum] at hsum
        rw [hx₁, hx₂, mul_one, mul_one] at hsum
        exact hsum
      have ht : t₁ = t₂ := Subtype.ext ht_val
      subst ht
      by_cases ht0 : (t₁ : ℝ) = 0
      · have ht_eq : t₁ = 0 := Subtype.ext ht0
        subst ht_eq
        have hy : y₁ = y₂ := by
          apply Subtype.ext
          ext j
          have h := hsecond j
          simpa using h
        subst hy
        exact Quot.sound (JoinRel.zero x₁ x₂ y₁)
      · by_cases ht1 : (t₁ : ℝ) = 1
        · have ht_eq : t₁ = 1 := Subtype.ext ht1
          subst ht_eq
          have hx : x₁ = x₂ := by
            apply Subtype.ext
            ext i
            have h := hfirst i
            simpa using h
          subst hx
          exact Quot.sound (JoinRel.one x₁ y₁ y₂)
        · have hsqrt1 : Real.sqrt (t₁ : ℝ) ≠ 0 := by
            have hpos : 0 < (t₁ : ℝ) := lt_of_le_of_ne t₁.2.1 (Ne.symm ht0)
            exact ne_of_gt (Real.sqrt_pos.mpr hpos)
          have hsqrt2 : Real.sqrt (1 - (t₁ : ℝ)) ≠ 0 := by
            have hpos : 0 < 1 - (t₁ : ℝ) := by
              have hlt : (t₁ : ℝ) < 1 := lt_of_le_of_ne t₁.2.2 ht1
              linarith
            exact ne_of_gt (Real.sqrt_pos.mpr hpos)
          have hx : x₁ = x₂ := by
            apply Subtype.ext
            ext i
            exact mul_left_cancel₀ hsqrt1 (hfirst i)
          have hy : y₁ = y₂ := by
            apply Subtype.ext
            ext j
            exact mul_left_cancel₀ hsqrt2 (hsecond j)
          subst hx; subst hy
          rfl

private lemma joinToSphere_surjective (m : ℕ) : Function.Surjective (joinToSphere m) := by
  intro v
  let s₁ : ℝ := ∑ i : Fin (m + 1), (v.1 ⟨i.val, by omega⟩) ^ 2
  let s₂ : ℝ := ∑ j : Fin (m + 1), (v.1 ⟨m + 1 + j.val, by omega⟩) ^ 2
  have hs₁_nonneg : 0 ≤ s₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs₂_nonneg : 0 ≤ s₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : s₁ + s₂ = 1 := by
    have hv := (mem_sphere_iff_sum_sq v.1).mp v.2
    rw [sum_fin_double m] at hv
    exact hv
  have hs₁_le : s₁ ≤ 1 := by linarith
  have hs₂_eq : 1 - s₁ = s₂ := by linarith
  let t : unitInterval := ⟨s₁, ⟨hs₁_nonneg, hs₁_le⟩⟩
  by_cases h1 : s₁ = 0
  · have hv1 : ∀ i : Fin (m + 1), v.1 ⟨i.val, by omega⟩ = 0 := by
      intro i
      have hsq : (v.1 ⟨i.val, by omega⟩) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v.1 ⟨j.val, by omega⟩))).mp h1 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hsq
    have hs₂1 : s₂ = 1 := by linarith
    let y : Sphere m :=
      ⟨(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (fun j => v.1 ⟨m + 1 + j.val, by omega⟩), by
        rw [mem_sphere_iff_sum_sq]
        simpa using hs₂1⟩
    refine ⟨Quot.mk _ (sphereBasepoint m, y, t), ?_⟩
    apply Subtype.ext
    ext k
    simp only [joinToSphere, joinRaw, euclid_symm_apply]
    by_cases hk : k.val < m + 1
    · simp only [hk, ↓reduceDIte, t, h1, Real.sqrt_zero, zero_mul]
      have hk_eq : (⟨k.val, by omega⟩ : Fin (2 * m + 1 + 1)) = k := Fin.ext rfl
      have h := hv1 ⟨k.val, hk⟩
      rw [hk_eq] at h
      exact h.symm
    · simp only [hk, ↓reduceDIte, t, h1, sub_zero, Real.sqrt_one, one_mul, y, euclid_symm_apply]
      exact congrArg v.1 (Fin.ext (by dsimp; omega))
  · by_cases h2 : s₂ = 0
    · have hv2 : ∀ j : Fin (m + 1), v.1 ⟨m + 1 + j.val, by omega⟩ = 0 := by
        intro j
        have hsq : (v.1 ⟨m + 1 + j.val, by omega⟩) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (v.1 ⟨m + 1 + l.val, by omega⟩))).mp h2 j (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp hsq
      have hs₁1 : s₁ = 1 := by linarith
      let x : Sphere m :=
        ⟨(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (fun i => v.1 ⟨i.val, by omega⟩), by
          rw [mem_sphere_iff_sum_sq]
          simpa using hs₁1⟩
      refine ⟨Quot.mk _ (x, sphereBasepoint m, t), ?_⟩
      apply Subtype.ext
      ext k
      simp only [joinToSphere, joinRaw, euclid_symm_apply]
      by_cases hk : k.val < m + 1
      · simp only [hk, ↓reduceDIte, t, hs₁1, Real.sqrt_one, one_mul, x, euclid_symm_apply]
      · simp only [hk, ↓reduceDIte, t, hs₁1, sub_self, Real.sqrt_zero, zero_mul]
        have h := hv2 ⟨k.val - (m + 1), by omega⟩
        have hk_eq : (⟨m + 1 + (k.val - (m + 1)), by omega⟩ : Fin (2 * m + 1 + 1)) = k :=
          Fin.ext (by dsimp; omega)
        rw [hk_eq] at h
        exact h.symm
    · have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁_nonneg (Ne.symm h1)
      have hs₂_pos : 0 < s₂ := lt_of_le_of_ne hs₂_nonneg (Ne.symm h2)
      have hr₁_ne : Real.sqrt s₁ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs₁_pos)
      have hr₂_ne : Real.sqrt s₂ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs₂_pos)
      let x : Sphere m :=
        ⟨(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
            (fun i => (Real.sqrt s₁)⁻¹ * v.1 ⟨i.val, by omega⟩), by
          rw [mem_sphere_iff_sum_sq]
          simp only [euclid_symm_apply, mul_pow, ← Finset.mul_sum]
          rw [inv_pow, Real.sq_sqrt hs₁_nonneg]
          exact inv_mul_cancel₀ h1⟩
      let y : Sphere m :=
        ⟨(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
            (fun j => (Real.sqrt s₂)⁻¹ * v.1 ⟨m + 1 + j.val, by omega⟩), by
          rw [mem_sphere_iff_sum_sq]
          simp only [euclid_symm_apply, mul_pow, ← Finset.mul_sum]
          rw [inv_pow, Real.sq_sqrt hs₂_nonneg]
          exact inv_mul_cancel₀ h2⟩
      refine ⟨Quot.mk _ (x, y, t), ?_⟩
      apply Subtype.ext
      ext k
      simp only [joinToSphere, joinRaw, euclid_symm_apply]
      by_cases hk : k.val < m + 1
      · simp only [hk, ↓reduceDIte, t, x, euclid_symm_apply]
        rw [← mul_assoc, mul_inv_cancel₀ hr₁_ne, one_mul]
      · simp only [hk, ↓reduceDIte, t, hs₂_eq, y, euclid_symm_apply]
        rw [← mul_assoc, mul_inv_cancel₀ hr₂_ne, one_mul]
        exact congrArg v.1 (Fin.ext (by dsimp; omega))

private noncomputable def joinSphereHomeo (m : ℕ) :
    Join (Sphere m) (Sphere m) ≃ₜ Sphere (2 * m + 1) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (joinToSphere m) ⟨joinToSphere_injective m, joinToSphere_surjective m⟩)
    (joinToSphere_continuous m)

/-! ### Homeomorphism `Suspension (Sphere m) ≃ₜ Sphere (m + 1)` -/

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
      · simp only [hk, ↓reduceDIte]
        norm_num
      · simp [hk]
    | one x x' =>
      apply Subtype.ext
      ext k
      simp only [suspRaw, euclid_symm_apply]
      by_cases hk : k.val < m + 1
      · simp only [hk, ↓reduceDIte]
        norm_num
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
          (suspRaw m (x₁, t₁)).1 k = (suspRaw m (x₂, t₂)).1 k := fun k => by
        rw [hq]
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

private noncomputable def suspSphereHomeo (m : ℕ) :
    Suspension (Sphere m) ≃ₜ Sphere (m + 1) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (suspToSphere m) ⟨suspToSphere_injective m, suspToSphere_surjective m⟩)
    (suspToSphere_continuous m)

/-! ### Main Theorem (`M3H1`) -/

/-- For every `n ≥ 2` and every continuous multiplication with unit
`μ : ContinuousProductWithUnit (Sphere (n - 1))`, there exists a continuous map
`f : C(Sphere (2 * n - 1), Sphere n)` which is a Hopf construction of `μ`
(Adams 1960, §1.1, p. 21, [36]). -/
theorem exists_hopfConstruction (n : ℕ) (hn : 2 ≤ n)
    (μ : ContinuousProductWithUnit (Sphere (n - 1))) :
    ∃ f : C(Sphere (2 * n - 1), Sphere n),
      IsHopfConstruction n μ f := by
  let e₁ : Sphere (2 * n - 1) ≃ₜ Join (Sphere (n - 1)) (Sphere (n - 1)) :=
    (sphereCast (by omega : 2 * n - 1 = 2 * (n - 1) + 1)).trans (joinSphereHomeo (n - 1)).symm
  let e₂ : Suspension (Sphere (n - 1)) ≃ₜ Sphere n :=
    (suspSphereHomeo (n - 1)).trans (sphereCast (by omega : (n - 1) + 1 = n))
  refine ⟨(e₂ : C(Suspension (Sphere (n - 1)), Sphere n)).comp
      ((hopfConstructionJoin μ).comp
        (e₁ : C(Sphere (2 * n - 1), Join (Sphere (n - 1)) (Sphere (n - 1))))),
    e₁, e₂, rfl⟩

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.Map
