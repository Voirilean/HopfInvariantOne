import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitSub

/-!
# Split contracts for `M10M_BROWDER_KER_SPLIT_COUNIT_ISO`

Decomposes `CounitFiberCohomIso` into two independent sub-obligations:
1. `CounitSphereExtend` (`M10M_BROWDER_KER_SPLIT_COUNIT_SPHERE_EXT`): relative sphere extension
   property for `geomRealCounit B : |Sing(B)| → B` (for every `j : ℕ`, if `g : S^j → |Sing(B)|`
   has `geomRealCounit B ∘ g` extending to `D^{j+1} → B`, then `g` extends to `D^{j+1} → |Sing(B)|`).
2. `CounitSimplexDeformOfSphereExtend` (`M10M_BROWDER_KER_SPLIT_COUNIT_DEFORM`): from
   `CounitSphereExtend`, deduce face-compatible homotopies deforming any finite set of
   `(r + 1)`-simplices in `|Sing(B)|` into characteristic simplices `geomRealCharSimplex`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSplit

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-- Characteristic `n`-simplex `η_B(σ) : Δ^n → |Sing(B)|` attached to `σ : SingSimplex B n`. -/
noncomputable def geomRealCharSimplex {B : Type} [TopologicalSpace B] (n : ℕ)
    (σ : SingSimplex B n) : SingSimplex (GeomReal (singSimpSet B)) n :=
  (geomRealUnit (singSimpSet B)).toFun n σ

/-- Child 1 (`M10M_BROWDER_KER_SPLIT_COUNIT_SPHERE_EXT`): Milnor's relative sphere extension
property for the geometric realization counit `geomRealCounit B : |Sing(B)| → B`. -/
def CounitSphereExtend : Prop :=
  ∀ {B : Type} [TopologicalSpace B] (j : ℕ)
    (g : C(Sphere j, GeomReal (singSimpSet B)))
    (G : C(ClosedBall (j + 1), B)),
    (∀ x : Sphere j, G (sphereToClosedBall j x) = geomRealCounit B (g x)) →
    ∃ H : C(ClosedBall (j + 1), GeomReal (singSimpSet B)),
      ∀ x : Sphere j, H (sphereToClosedBall j x) = g x

/-- Face-compatible deformation of any finite set of `(r + 1)`-simplices in `|Sing(B)|` into
characteristic simplices `geomRealCharSimplex (r + 1) (α σ)`. -/
def CounitSimplexDeform : Prop :=
  ∀ {B : Type} [TopologicalSpace B] (r : ℕ)
    (S : Finset (SingSimplex (GeomReal (singSimpSet B)) (r + 1))),
    ∃ (α : SingSimplex (GeomReal (singSimpSet B)) (r + 1) → SingSimplex B (r + 1))
      (H : SingSimplex (GeomReal (singSimpSet B)) (r + 1) →
        C(unitInterval × StdSimplex (r + 1), GeomReal (singSimpSet B)))
      (H_face : SingSimplex (GeomReal (singSimpSet B)) r →
        C(unitInterval × StdSimplex r, GeomReal (singSimpSet B))),
      (∀ σ ∈ S, ∀ t, H σ (0, t) = σ t) ∧
      (∀ σ ∈ S, ∀ t, H σ (1, t) = geomRealCharSimplex (r + 1) (α σ) t) ∧
      (∀ σ ∈ S, ∀ (j : Fin (r + 2)) (s : unitInterval) (t : StdSimplex r),
        H σ (s, faceMap j t) = H_face (σ.comp (faceMap j)) (s, t))

/-- Child 2 (`M10M_BROWDER_KER_SPLIT_COUNIT_DEFORM`): deducing `CounitSimplexDeform` from
`CounitSphereExtend`. -/
def CounitSimplexDeformOfSphereExtend : Prop :=
  CounitSphereExtend → CounitSimplexDeform

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSplit
