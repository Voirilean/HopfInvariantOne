import HopfInvariantOne.Specs.RPInf
import HopfInvariantOne.Specs.SingularCohomology
import Mathlib.Topology.Homeomorph
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Auxiliary contracts for the cohomology ranks of finite real projective spaces

Definitions and reduction statements for `M6C1`: the quotient map `S^n → ℝP^n`,
the equatorial embedding `ℝP^n ↪ ℝP^{n+1}` with image `rpEquator n`, and the three
independent geometric contracts (basic topology, relative cohomology of the
one-cell pair, and surjectivity of the restriction in degree `n`).
-/

namespace HopfInvariantOne.Specs.RPInfFinrankAux

open HopfInvariantOne.Specs.RPInf
open HopfInvariantOne.Specs.SingularCohomology

/-- The canonical quotient map `S^n → ℝP^n` (antipodal quotient). -/
noncomputable def rpQuot (n : ℕ) : C(EucSphere n, RPFin n) where
  toFun x := Quotient.mk (rpFinSetoid n) x
  continuous_toFun := continuous_quotient_mk'

/-- Append a final zero coordinate to a vector in `ℝ^{n+1}`. -/
noncomputable def equatorVec (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm (Fin.snoc (fun i => v i) 0)

@[simp] lemma equatorVec_castSucc (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) : equatorVec n v j.castSucc = v j := by
  simp [equatorVec]

@[simp] lemma equatorVec_last (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    equatorVec n v (Fin.last (n + 1)) = 0 := by
  simp [equatorVec]

lemma euclideanSpace_norm_sq' {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ i : Fin d, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

lemma equatorVec_norm_sq (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖equatorVec n v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [euclideanSpace_norm_sq', euclideanSpace_norm_sq', Fin.sum_univ_castSucc]
  simp

lemma equatorVec_norm (n : ℕ) (x : EucSphere n) : ‖equatorVec n x.1‖ = 1 := by
  have hx : ‖x.1‖ = 1 := by
    have h := x.2
    rwa [Metric.mem_sphere, dist_zero_right] at h
  have hsq := equatorVec_norm_sq n x.1
  rw [hx] at hsq
  nlinarith [norm_nonneg (equatorVec n x.1)]

lemma equatorVec_neg (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    equatorVec n (-v) = -equatorVec n v := by
  ext i
  refine Fin.lastCases ?_ ?_ i <;> simp

lemma continuous_equatorVec (n : ℕ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin (n + 1)) => equatorVec n v) := by
  rw [← (EuclideanSpace.equiv (Fin (n + 2)) ℝ).comp_continuous_iff]
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using continuous_const
  · simpa using (EuclideanSpace.proj j).continuous

/-- The equatorial inclusion `S^n → S^{n+1}`, `v ↦ (v, 0)`. -/
noncomputable def equatorSphereIncl (n : ℕ) : C(EucSphere n, EucSphere (n + 1)) where
  toFun x := ⟨equatorVec n x.1, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact equatorVec_norm n x⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_equatorVec n).comp continuous_subtype_val

/-- The equatorial inclusion `ℝP^n → ℝP^{n+1}` induced by `v ↦ (v, 0)`. -/
noncomputable def rpEquatorFun (n : ℕ) : RPFin n → RPFin (n + 1) :=
  Quotient.lift
    (fun x : EucSphere n => Quotient.mk (rpFinSetoid (n + 1)) (equatorSphereIncl n x))
    (by
      intro x y hxy
      apply Quotient.sound
      rcases hxy with h | h
      · left
        exact congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => equatorVec n z) h
      · right
        have h' : (equatorVec n (y.1 : EuclideanSpace ℝ (Fin (n + 1)))) =
            -(equatorVec n (x.1 : EuclideanSpace ℝ (Fin (n + 1)))) := by
          have hyx : (y.1 : EuclideanSpace ℝ (Fin (n + 1))) =
              -(x.1 : EuclideanSpace ℝ (Fin (n + 1))) := h
          rw [hyx, equatorVec_neg]
        exact h')

lemma continuous_rpEquatorFun (n : ℕ) : Continuous (rpEquatorFun n) := by
  have hcont : Continuous
      (fun x : EucSphere n => Quotient.mk (rpFinSetoid (n + 1)) (equatorSphereIncl n x)) :=
    continuous_quotient_mk'.comp (equatorSphereIncl n).continuous
  exact Continuous.quotient_lift hcont _

/-- The equatorial embedding `ℝP^n ↪ ℝP^{n+1}`. -/
noncomputable def rpEquatorEmbedding (n : ℕ) : C(RPFin n, RPFin (n + 1)) where
  toFun := rpEquatorFun n
  continuous_toFun := continuous_rpEquatorFun n

/-- The image of the equatorial embedding `ℝP^n ↪ ℝP^{n+1}`. -/
noncomputable def rpEquator (n : ℕ) : Set (RPFin (n + 1)) :=
  Set.range (rpEquatorEmbedding n)

/-- Basic topological facts about the finite real projective spaces used by the
induction computing `H^k(ℝP^n; ℤ₂)`. -/
structure RpBasicTopology : Prop where
  /-- `ℝP^0` is a point. -/
  zero_homeo : Nonempty (RPFin 0 ≃ₜ PUnit.{1})
  /-- The equator subspace of `ℝP^{n+1}` is homeomorphic to `ℝP^n`. -/
  equator_homeo : ∀ n : ℕ,
    Nonempty ({x : RPFin (n + 1) // x ∈ rpEquator n} ≃ₜ RPFin n)

/-- Relative cohomology of the one-cell pair `(ℝP^{n+1}, ℝP^n)`: `ℤ₂` in degree
`n + 1` and trivial in all other degrees. -/
def RpStepRel : Prop :=
  ∀ (n k : ℕ),
    (k = n + 1 →
      Module.finrank (ZMod 2) (RelSingCohomology (RPFin (n + 1)) (rpEquator n) k) = 1) ∧
    (k ≠ n + 1 →
      Subsingleton (RelSingCohomology (RPFin (n + 1)) (rpEquator n) k))

/-- The restriction map `H^n(ℝP^{n+1}; ℤ₂) → H^n(ℝP^n; ℤ₂)` is surjective. -/
def RpStepSurj : Prop :=
  ∀ n : ℕ, Function.Surjective (cohomologyMap (subtypeIncl (rpEquator n)) n)

end HopfInvariantOne.Specs.RPInfFinrankAux
