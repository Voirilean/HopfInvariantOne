import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Constructions

/-!
# Hopf Invariant One Theorem — Topological Goal Specifications

Strict formalization of the topological objects and main statement of
J. F. Adams, *On the non-existence of elements of Hopf invariant one*,
Annals of Mathematics, Vol. 72, No. 1 (1960), pp. 20–104, Chapter 1 (§1.1).
-/

namespace HopfInvariantOne.Specs.HopfInvariantOneGoal

/-- The `m`-dimensional unit sphere `S^m ⊆ ℝ^{m+1}` (Adams 1960, §1.1). -/
abbrev Sphere (m : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1

/-- The `d`-dimensional closed unit ball `D^d ⊆ ℝ^d`. -/
abbrev ClosedBall (d : ℕ) : Type :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1

/-- The canonical boundary inclusion `S^p ↪ D^{p+1}`. -/
def sphereToClosedBall (p : ℕ) : C(Sphere p, ClosedBall (p + 1)) where
  toFun x := ⟨x.1, Metric.sphere_subset_closedBall x.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- A *continuous product with unit* on a topological space `X`:
a continuous map `μ : X × X → X` with a point `e : X` such that
`μ (x, e) = x` and `μ (e, x) = x` for all `x : X` (Adams 1960, §1.1, p. 20). -/
structure ContinuousProductWithUnit (X : Type*) [TopologicalSpace X] where
  mul : C(X × X, X)
  one : X
  mul_one : ∀ x : X, mul (x, one) = x
  one_mul : ∀ x : X, mul (one, x) = x

/-- An *H-space* is a topological space admitting a continuous product with unit
(Adams 1960, §1.1, p. 20). -/
def IsHSpace (X : Type*) [TopologicalSpace X] : Prop :=
  Nonempty (ContinuousProductWithUnit X)

/-- Gluing relation for attaching a `(p + 1)`-cell `D^{p+1}` to `Y` along `f : S^p → Y`. -/
inductive MappingConeRel {p : ℕ} {Y : Type*} [TopologicalSpace Y] (f : C(Sphere p, Y)) :
    ClosedBall (p + 1) ⊕ Y → ClosedBall (p + 1) ⊕ Y → Prop
  | glue (x : Sphere p) :
      MappingConeRel f (Sum.inl (sphereToClosedBall p x)) (Sum.inr (f x))

/-- The mapping cone / 2-cell attachment space `Y ∪_f D^{p+1}` (for `Y = S^m` and
`p = m + n - 1`, this is `K = S^m ∪_f E^{m+n}` in Adams 1960, Theorem 1.1.1(d)). -/
def MappingCone {p : ℕ} {Y : Type*} [TopologicalSpace Y] (f : C(Sphere p, Y)) : Type _ :=
  Quot (MappingConeRel f)

instance instTopologicalSpaceMappingCone {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) : TopologicalSpace (MappingCone f) :=
  inferInstanceAs (TopologicalSpace (Quot (MappingConeRel f)))

/-- Canonical inclusion of the base space `Y` into `MappingCone f`. -/
def mappingConeInr {p : ℕ} {Y : Type*} [TopologicalSpace Y] (f : C(Sphere p, Y)) :
    C(Y, MappingCone f) where
  toFun y := Quot.mk (MappingConeRel f) (Sum.inr y)
  continuous_toFun := continuous_quot_mk.comp continuous_inr

/-- Canonical characteristic map `D^{p+1} → MappingCone f`. -/
def mappingConeInl {p : ℕ} {Y : Type*} [TopologicalSpace Y] (f : C(Sphere p, Y)) :
    C(ClosedBall (p + 1), MappingCone f) where
  toFun x := Quot.mk (MappingConeRel f) (Sum.inl x)
  continuous_toFun := continuous_quot_mk.comp continuous_inl

/-- Adams's Hopf Invariant One Theorem, form (a) (Adams 1960, Theorem 1.1.1(a), p. 20):
unless `n = 1, 2, 4, 8`, the sphere `S^{n-1}` is not an H-space. -/
def HopfInvariantOneHSpaceStatement : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsHSpace (Sphere (n - 1)) → n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8

/-! ### Positive and Negative Witnesses (Non-vacuity & Non-triviality) -/

/-- Positive witness: `S^0` is an H-space (`n = 1` case of Theorem 1.1.1). -/
theorem isHSpace_sphere_zero : IsHSpace (Sphere 0) := by
  let e : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => 1)
  have he : e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [e]
  refine ⟨⟨⟨fun xy => ⟨(xy.1.1 0 * xy.2.1 0) • e, ?_⟩, ?_⟩, ⟨e, he⟩, ?_, ?_⟩⟩
  · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_mul]
    have h1 : |xy.1.1 0| = 1 := by
      have hx := xy.1.2
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq] at hx
      simp at hx
      rcases hx with h | h <;> simp [h]
    have h2 : |xy.2.1 0| = 1 := by
      have hy := xy.2.2
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq] at hy
      simp at hy
      rcases hy with h | h <;> simp [h]
    have he' : ‖e‖ = 1 := by
      rw [Metric.mem_sphere, dist_zero_right] at he
      exact he
    rw [h1, h2, he', one_mul, one_mul]
  · refine Continuous.subtype_mk ?_ _
    refine Continuous.smul ?_ continuous_const
    have hcoord : Continuous (fun p : Sphere 0 => p.1 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val
    exact (hcoord.comp continuous_fst).mul (hcoord.comp continuous_snd)
  · intro x
    apply Subtype.ext
    ext i
    fin_cases i
    simp [e]
  · intro x
    apply Subtype.ext
    ext i
    fin_cases i
    simp [e]

/-- Negative witness: `Empty` is not an H-space (proving `IsHSpace` is not vacuously true). -/
theorem not_isHSpace_empty : ¬ IsHSpace Empty := by
  rintro ⟨h⟩
  exact Empty.elim h.one

/-- Positive witness: every `MappingCone f` is nonempty (contains the center of `D^{p+1}`). -/
theorem mappingCone_nonempty {p : ℕ} {Y : Type*} [TopologicalSpace Y] (f : C(Sphere p, Y)) :
    Nonempty (MappingCone f) :=
  ⟨mappingConeInl f ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩

end HopfInvariantOne.Specs.HopfInvariantOneGoal
