import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.SimpApprox.Mesh
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.SimplexBall
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit

/-!
# Standard Triangulation of `(ClosedBall (j + 1), Sphere j)`

Defines the finite simplicial complex pair `(stdSimplexComplex j, stdBdryComplex j)`
modeling `(Δ^{j+1}, ∂Δ^{j+1})`, and constructs compatible homeomorphisms
`ClosedBall (j + 1) ≃ₜ Polyhedron (stdSimplexComplex j)` and
`Sphere j ≃ₜ Polyhedron (stdBdryComplex j)` via `simplexBallHomeo j`.
-/

open scoped BigOperators

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.SimpApprox

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced

/-- The standard `(j + 1)`-simplex as a `FinSimpComplex` on `Fin (j + 2)`. -/
def stdSimplexComplex (j : ℕ) : FinSimpComplex where
  V := Fin (j + 2)
  fintypeV := inferInstance
  linOrderV := inferInstance
  isSimplex _ := True
  isSimplex_mono _ _ := trivial

/-- The boundary `∂Δ^{j+1}` as a `FinSimpComplex` on `Fin (j + 2)`. -/
def stdBdryComplex (j : ℕ) : FinSimpComplex where
  V := Fin (j + 2)
  fintypeV := inferInstance
  linOrderV := inferInstance
  isSimplex s := s ≠ Finset.univ
  isSimplex_mono hst ht hsu := ht (Finset.eq_univ_of_forall fun i => hst (hsu ▸ Finset.mem_univ i))

lemma stdBdryComplex_dimBound (j : ℕ) : SimplexDimBound (stdBdryComplex j) j := by
  intro s hs
  have hlt : s.card < (Finset.univ : Finset (Fin (j + 2))).card :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs)
  simp only [Finset.card_univ, Fintype.card_fin] at hlt
  omega

/-- Vertex inclusion `stdBdryComplex j ↪ stdSimplexComplex j`. -/
def stdBdryIncl (j : ℕ) : (stdBdryComplex j).V ↪ (stdSimplexComplex j).V :=
  Function.Embedding.refl (Fin (j + 2))

lemma stdBdryIncl_isSimplex (j : ℕ) (s : Finset (stdBdryComplex j).V)
    (_ : (stdBdryComplex j).isSimplex s) :
    (stdSimplexComplex j).isSimplex (s.map (stdBdryIncl j)) :=
  trivial

lemma polyMapOfEmb_stdBdryIncl_val (j : ℕ) (b : Polyhedron (stdBdryComplex j)) :
    (polyMapOfEmb (stdBdryIncl j) (stdBdryIncl_isSimplex j) b).1 = b.1 := by
  funext v
  simp only [polyMapOfEmb, ContinuousMap.coe_mk]
  refine (Finset.sum_congr ?_ fun _ _ => rfl).trans (Finset.sum_singleton _ _)
  ext w; simp [stdBdryIncl]; rfl

/-- Homeomorphism `StdSimplex (j + 1) ≃ₜ Polyhedron (stdSimplexComplex j)`. -/
noncomputable def stdSimplexToPoly (j : ℕ) :
    StdSimplex (j + 1) ≃ₜ Polyhedron (stdSimplexComplex j) := by
  letI : CompactSpace (StdSimplex (j + 1)) :=
    HopfInvariantOne.Impl.Cohomology.Excision.isCompact_stdSimplex (j + 1)
  refine Continuous.homeoOfEquivCompactToT2
    (f :=
      { toFun := fun t =>
          ⟨fun i => (t.1 i : ℝ),
            fun i => (t.1 i).2,
            by
              change ∑ i : Fin (j + 2), (t.1 i : ℝ) = 1
              exact_mod_cast t.2,
            trivial⟩
        invFun := fun b =>
          ⟨fun i => ⟨b.1 i, b.2.1 i⟩, by
            ext
            simpa using b.2.2.1⟩
        left_inv := fun t => by
          apply Subtype.ext; funext i; apply Subtype.ext; rfl
        right_inv := fun b => by
          apply Subtype.ext; funext i; rfl })
    ?_
  refine Continuous.subtype_mk ?_ _
  exact continuous_pi fun i =>
    NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)

/-- Homeomorphism `ClosedBall (j + 1) ≃ₜ Polyhedron (stdSimplexComplex j)`. -/
noncomputable def ballToPoly (j : ℕ) :
    ClosedBall (j + 1) ≃ₜ Polyhedron (stdSimplexComplex j) :=
  (simplexBallHomeo j).symm.trans (stdSimplexToPoly j)

lemma ballToPoly_sphere_mem_bdry (j : ℕ) (x : Sphere j) :
    Finset.univ.filter (fun i : Fin (j + 2) => 0 < (ballToPoly j (sphereToClosedBall j x)).1 i) ≠
      Finset.univ := by
  let t : StdSimplex (j + 1) := (simplexBallHomeo j).symm (sphereToClosedBall j x)
  have hnorm : ‖(simplexBallHomeo j t).1‖ = 1 := by
    simp only [t, Homeomorph.apply_symm_apply]
    have hx := Metric.mem_sphere.mp x.2
    rwa [dist_zero_right] at hx
  obtain ⟨i, hi⟩ := (simplexBallHomeo_boundary_iff t).mp hnorm
  intro huniv
  have hi_mem : i ∈ Finset.univ.filter
      (fun i : Fin (j + 2) => 0 < (ballToPoly j (sphereToClosedBall j x)).1 i) :=
    huniv.symm ▸ Finset.mem_univ i
  have hi_pos : (0 : ℝ) < (t.1 i : ℝ) := (Finset.mem_filter.mp hi_mem).2
  linarith

/-- Homeomorphism `Sphere j ≃ₜ Polyhedron (stdBdryComplex j)`. -/
noncomputable def sphereToPoly (j : ℕ) :
    Sphere j ≃ₜ Polyhedron (stdBdryComplex j) := by
  letI : CompactSpace (Sphere j) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let toF : Sphere j → Polyhedron (stdBdryComplex j) := fun x =>
    let b := ballToPoly j (sphereToClosedBall j x)
    ⟨b.1, b.2.1, b.2.2.1, ballToPoly_sphere_mem_bdry j x⟩
  let invF : Polyhedron (stdBdryComplex j) → Sphere j := fun b =>
    let b' : Polyhedron (stdSimplexComplex j) := ⟨b.1, b.2.1, b.2.2.1, trivial⟩
    let w := (ballToPoly j).symm b'
    ⟨w.1, by
      rw [Metric.mem_sphere, dist_zero_right]
      have hne : polySupp b ≠ Finset.univ := polySupp_isSimplex b
      obtain ⟨i, hi⟩ : ∃ i : Fin (j + 2), i ∉ polySupp b := by
        by_contra hall; push_neg at hall
        exact hne (Finset.eq_univ_of_forall hall)
      have hb0 : b.1 i = 0 := by
        have hnot : ¬ (0 < b.1 i) := fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
        exact le_antisymm (not_lt.mp hnot) (b.2.1 i)
      exact (simplexBallHomeo_boundary_iff ((stdSimplexToPoly j).symm b')).mpr ⟨i, hb0⟩⟩
  refine Continuous.homeoOfEquivCompactToT2
    (f :=
      { toFun := toF
        invFun := invF
        left_inv := fun x => by
          apply Subtype.ext
          change ((ballToPoly j).symm (ballToPoly j (sphereToClosedBall j x))).1 = x.1
          rw [Homeomorph.symm_apply_apply]
          rfl
        right_inv := fun b => by
          apply Subtype.ext; funext i
          change (ballToPoly j (sphereToClosedBall j (invF b))).1 i = b.1 i
          have hsb : sphereToClosedBall j (invF b) =
              (ballToPoly j).symm ⟨b.1, b.2.1, b.2.2.1, trivial⟩ := by
            apply Subtype.ext; rfl
          rw [hsb, Homeomorph.apply_symm_apply] })
    ?_
  refine Continuous.subtype_mk ?_ _
  have hsb_cont : Continuous (sphereToClosedBall j) :=
    continuous_subtype_val.subtype_mk _
  exact continuous_subtype_val.comp ((ballToPoly j).continuous.comp hsb_cont)

lemma ballToPoly_sphereToClosedBall (j : ℕ) (x : Sphere j) :
    ballToPoly j (sphereToClosedBall j x) =
      polyMapOfEmb (stdBdryIncl j) (stdBdryIncl_isSimplex j) (sphereToPoly j x) := by
  apply Subtype.ext
  rw [polyMapOfEmb_stdBdryIncl_val]
  rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.SimpApprox
