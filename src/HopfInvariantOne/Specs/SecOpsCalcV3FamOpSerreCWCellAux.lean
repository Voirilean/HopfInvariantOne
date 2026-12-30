import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux

/-!
# Split contracts for `M10M_SQFAM_SQ_UNIQUE_SUSP_INJ_SERRE_CWCELL`

Decomposes `PullbackCWInjStatement` into two independent sub-obligations:
1. `TripleLESStatement`: the natural long exact cohomology sequence of a topological
   triple `(X, A, C)` with `C ⊆ A` in mod 2 singular cohomology.
2. `PullbackCellStepStatement`: relative cohomology bijectivity (`q ≤ 2n`) and
   injectivity (`q = 2n + 1`) for the pullback projection on a single attached
   `(p + 1)`-cell `(X', AX)` with `p ≥ n`.
-/

namespace HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux

/-- The center `0 ∈ ClosedBall d`. -/
def closedBallCenter (d : ℕ) : ClosedBall d :=
  ⟨0, by simp [ClosedBall]⟩

/-- For a topological triple `C ⊆ A ⊆ X`, the subset `C` viewed inside the subtype `↥A`. -/
def tripleSubSet {X : Type} (A C : Set X) : Set (↥A) :=
  { a : ↥A | (a : X) ∈ C }

/-- Sub-obligation 1: Natural long exact cohomology sequence of a topological triple `(X, A, C)`
with `C ⊆ A` in mod 2 singular cohomology. -/
def TripleLESStatement : Prop :=
  ∃ δ : ∀ (X : Type) [TopologicalSpace X] (A C : Set X) (_hCA : C ⊆ A) (n : ℕ),
      RelSingCohomology (↥A) (tripleSubSet A C) n →ₗ[ZMod 2] RelSingCohomology X A (n + 1),
    (∀ (X : Type) [TopologicalSpace X] (A C : Set X) (hCA : C ⊆ A),
      Function.Injective (relCohomologyMap (ContinuousMap.id X) hCA 0) ∧
      ∀ (n : ℕ),
        LinearMap.range (relCohomologyMap (ContinuousMap.id X) hCA n) =
          LinearMap.ker (relCohomologyMap (subtypeIncl A) (fun _ h => h) n) ∧
        LinearMap.range (relCohomologyMap (subtypeIncl A) (fun _ h => h) n) =
          LinearMap.ker (δ X A C hCA n) ∧
        LinearMap.range (δ X A C hCA n) =
          LinearMap.ker (relCohomologyMap (ContinuousMap.id X) hCA (n + 1))) ∧
    (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      (A₁ C₁ : Set X) (hCA₁ : C₁ ⊆ A₁) (A₂ C₂ : Set Y) (hCA₂ : C₂ ⊆ A₂)
      (f : C(X, Y)) (hfA : Set.MapsTo f A₁ A₂) (hfC : Set.MapsTo f C₁ C₂)
      (n : ℕ) (x : RelSingCohomology (↥A₂) (tripleSubSet A₂ C₂) n),
      let fA : C(↥A₁, ↥A₂) :=
        ⟨fun a => ⟨f a.1, hfA a.2⟩,
         (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
      relCohomologyMap f hfA (n + 1) (δ Y A₂ C₂ hCA₂ n x) =
        δ X A₁ C₁ hCA₁ n (relCohomologyMap fA (fun _ ha => hfC ha) n x))

/-- Sub-obligation 2: Single-cell relative cohomology step for the pullback of the path
fibration over `attachCell X p g` with `p ≥ n`. -/
def PullbackCellStepStatement : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ {B : Type} [TopologicalSpace B] (b₀ : B),
      ∀ (X : PointedSpace) (p : ℕ), n ≤ p →
        ∀ (g : C(Sphere p, X.space)) (f' : C((attachCell X p g).space, B)),
          IsNConnected (n - 1)
            (PathFiber B b₀ (f' (mappingConeInl g (closedBallCenter (p + 1))))) →
          let AX : Set (MappingCone g) := Set.range (mappingConeInr g)
          (∀ q ≤ 2 * n,
            Function.Bijective
              (relCohomologyMap (pullbackProj b₀ f')
                (Set.mapsTo_preimage (pullbackProj b₀ f') AX) q)) ∧
          Function.Injective
            (relCohomologyMap (pullbackProj b₀ f')
              (Set.mapsTo_preimage (pullbackProj b₀ f') AX) (2 * n + 1))

end HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux
