import HopfInvariantOne.Specs.SuspensionV2StabAux
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SuspensionV2StabAux
open HopfInvariantOne.Impl.Cohomology.Main

private noncomputable def circlePoint (t : unitInterval) : Sphere 1 :=
  ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![Real.cos (2 * Real.pi * (t : ℝ)), Real.sin (2 * Real.pi * (t : ℝ))], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩

private lemma circlePoint_eq_at_poles {t₁ t₂ : unitInterval}
    (h₁ : t₁ = 0 ∨ t₁ = 1) (h₂ : t₂ = 0 ∨ t₂ = 1) :
    circlePoint t₁ = circlePoint t₂ := by
  have hval : ∀ t : unitInterval, (t = 0 ∨ t = 1) →
      circlePoint t = ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0], by
        rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two]⟩ := by
    intro t ht
    apply Subtype.ext
    ext i
    fin_cases i <;> rcases ht with rfl | rfl <;>
      simp [circlePoint, Real.cos_two_pi, Real.sin_two_pi]
  rw [hval t₁ h₁, hval t₂ h₂]

private noncomputable def pinchedCircleToSphere1 : PinchedCircle → Sphere 1 :=
  Quot.lift (fun p : PUnit × unitInterval => circlePoint p.2) (by
    intro a b h
    cases h with
    | pole _ _ t₁ t₂ h₁ h₂ => exact circlePoint_eq_at_poles h₁ h₂)

private lemma continuous_pinchedCircleToSphere1 : Continuous pinchedCircleToSphere1 := by
  refine continuous_quot_lift _ ?_
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact Real.continuous_cos.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  · exact Real.continuous_sin.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))

private lemma bijective_pinchedCircleToSphere1 : Function.Bijective pinchedCircleToSphere1 := by
  constructor
  · intro a b
    refine Quot.inductionOn a fun ⟨u₁, t₁⟩ => ?_
    refine Quot.inductionOn b fun ⟨u₂, t₂⟩ => ?_
    intro h
    have h0 : Real.cos (2 * Real.pi * (t₁ : ℝ)) = Real.cos (2 * Real.pi * (t₂ : ℝ)) := by
      have := congrArg (fun p : Sphere 1 => p.1 0) h
      simpa [pinchedCircleToSphere1, circlePoint] using this
    have h1 : Real.sin (2 * Real.pi * (t₁ : ℝ)) = Real.sin (2 * Real.pi * (t₂ : ℝ)) := by
      have := congrArg (fun p : Sphere 1 => p.1 1) h
      simpa [pinchedCircleToSphere1, circlePoint] using this
    have hexp : Complex.exp ((2 * Real.pi * (t₁ : ℝ) : ℝ) * Complex.I) =
        Complex.exp ((2 * Real.pi * (t₂ : ℝ) : ℝ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, h0, h1]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat,
      mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero] at him
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hdiff : (t₁ : ℝ) - (t₂ : ℝ) = (k : ℝ) := by
      apply mul_left_cancel₀ hpi
      linarith
    have ht1_0 : (0 : ℝ) ≤ t₁ := t₁.2.1
    have ht1_1 : (t₁ : ℝ) ≤ 1 := t₁.2.2
    have ht2_0 : (0 : ℝ) ≤ t₂ := t₂.2.1
    have ht2_1 : (t₂ : ℝ) ≤ 1 := t₂.2.2
    have hk_le : k ≤ 1 := by
      have : (k : ℝ) ≤ (1 : ℤ) := by norm_num; linarith
      exact Int.cast_le.mp this
    have hk_ge : -1 ≤ k := by
      have : ((-1 : ℤ) : ℝ) ≤ (k : ℝ) := by norm_num; linarith
      exact Int.cast_le.mp this
    have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · have ht1 : t₁ = 0 := Subtype.ext (show (t₁ : ℝ) = 0 by norm_num at hdiff; linarith)
      have ht2 : t₂ = 1 := Subtype.ext (show (t₂ : ℝ) = 1 by norm_num at hdiff; linarith)
      exact Quot.sound (PinchedRel.pole u₁ u₂ t₁ t₂ (Or.inl ht1) (Or.inr ht2))
    · have ht : t₁ = t₂ := Subtype.ext (by norm_num at hdiff; linarith)
      cases u₁; cases u₂; subst ht; rfl
    · have ht1 : t₁ = 1 := Subtype.ext (show (t₁ : ℝ) = 1 by norm_num at hdiff; linarith)
      have ht2 : t₂ = 0 := Subtype.ext (show (t₂ : ℝ) = 0 by norm_num at hdiff; linarith)
      exact Quot.sound (PinchedRel.pole u₁ u₂ t₁ t₂ (Or.inr ht1) (Or.inl ht2))
  · intro y
    let a : ℝ := y.1 0
    let b : ℝ := y.1 1
    have hnorm : a ^ 2 + b ^ 2 = 1 := by
      have hy := y.2
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq] at hy
      have hsq : (Real.sqrt (∑ i : Fin 2, ‖y.1 i‖ ^ 2)) ^ 2 = 1 ^ 2 := by rw [hy]
      rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hsq
      simpa [a, b, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
    let z : ℂ := ⟨a, b⟩
    have hz_norm : Complex.abs z = 1 := by
      rw [Complex.abs_apply]
      have : Complex.normSq z = 1 := by
        simp [Complex.normSq_apply, z]; linarith
      rw [this, Real.sqrt_one]
    have hcos : Real.cos (Complex.arg z) = a := by
      have h := Complex.cos_arg (show z ≠ 0 by intro h0; rw [h0, map_zero] at hz_norm; norm_num at hz_norm)
      simpa [hz_norm, z] using h
    have hsin : Real.sin (Complex.arg z) = b := by
      have h := Complex.sin_arg z
      simpa [hz_norm, z] using h
    let θ := Complex.arg z
    have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_arg z
    have hθ_le : θ ≤ Real.pi := Complex.arg_le_pi z
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    by_cases hθ0 : 0 ≤ θ
    · let t : unitInterval := ⟨θ / (2 * Real.pi),
        ⟨div_nonneg hθ0 (le_of_lt h2pi_pos), (div_le_one h2pi_pos).mpr (by linarith)⟩⟩
      refine ⟨Quot.mk (PinchedRel PUnit) (PUnit.unit, t), ?_⟩
      apply Subtype.ext
      ext i
      have hmul : 2 * Real.pi * (t : ℝ) = θ := mul_div_cancel₀ θ (ne_of_gt h2pi_pos)
      fin_cases i
      · simpa [pinchedCircleToSphere1, circlePoint, hmul, a] using hcos
      · simpa [pinchedCircleToSphere1, circlePoint, hmul, b] using hsin
    · push_neg at hθ0
      let t : unitInterval := ⟨(θ + 2 * Real.pi) / (2 * Real.pi),
        ⟨div_nonneg (by linarith) (le_of_lt h2pi_pos), (div_le_one h2pi_pos).mpr (by linarith)⟩⟩
      refine ⟨Quot.mk (PinchedRel PUnit) (PUnit.unit, t), ?_⟩
      apply Subtype.ext
      ext i
      have hmul : 2 * Real.pi * (t : ℝ) = θ + 2 * Real.pi :=
        mul_div_cancel₀ (θ + 2 * Real.pi) (ne_of_gt h2pi_pos)
      fin_cases i
      · simpa [pinchedCircleToSphere1, circlePoint, hmul, Real.cos_add_two_pi, a] using hcos
      · simpa [pinchedCircleToSphere1, circlePoint, hmul, Real.sin_add_two_pi, b] using hsin

private noncomputable def pinchedCircleHomeoSphere1 : PinchedCircle ≃ₜ Sphere 1 := by
  haveI : CompactSpace PinchedCircle := ⟨by
    have hsurj : Function.Surjective (Quot.mk (PinchedRel PUnit)) := Quot.exists_rep
    rw [← Set.range_eq_univ.mpr hsurj]
    exact isCompact_range continuous_quot_mk⟩
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective pinchedCircleToSphere1 bijective_pinchedCircleToSphere1)
    continuous_pinchedCircleToSphere1

theorem circle_h2_zero : CircleH2ZeroStatement := by
  haveI : Subsingleton (SingCohomology (Sphere 1) 2) :=
    (sphere_cohomology 1 (by omega) 2).2 (by omega) (by omega)
  let e := pinchedCircleHomeoSphere1
  constructor
  intro x y
  have hid : ∀ z : SingCohomology PinchedCircle 2,
      cohomologyMap (e : C(PinchedCircle, Sphere 1)) 2
        (cohomologyMap (e.symm : C(Sphere 1, PinchedCircle)) 2 z) = z := by
    intro z
    have hcomp := congrArg (fun φ => φ z)
      (HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp
        (e.symm : C(Sphere 1, PinchedCircle)) (e : C(PinchedCircle, Sphere 1)) 2)
    simp only [LinearMap.comp_apply] at hcomp
    rw [← hcomp]
    have heq : (e.symm : C(Sphere 1, PinchedCircle)).comp (e : C(PinchedCircle, Sphere 1)) =
        ContinuousMap.id PinchedCircle := by
      ext p; exact e.symm_apply_apply p
    rw [heq]
    exact congrArg (fun φ => φ z)
      (HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_id (X := PinchedCircle) 2)
  rw [← hid x, ← hid y]
  exact congrArg (cohomologyMap (e : C(PinchedCircle, Sphere 1)) 2) (Subsingleton.elim _ _)

end HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab
