import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux

/-!
# Split contracts for `M10M_SQFAM_SQ_UNIQUE_SUSP_INJ_SERRE_CWCELL_STEP`

Decomposes `PullbackCellStepStatement` into three independent sub-obligations:
1. `PullbackCellExcisionStatement`: collar thickening, excision, and radial trivialization
   reducing relative cohomology of the single-cell path-fibration pullback to the first
   projection `(ClosedBall (p + 1) × F, S^p × F) → (ClosedBall (p + 1), S^p)`.
2. `ConnectedCohomologyVanishingStatement`: vanishing of positive-degree mod 2 singular
   cohomology `H^k(F; ℤ₂)` for `1 ≤ k ≤ m` when `IsNConnected m F`.
3. `DiskProductRelCohomologyStatement`: injectivity and bijectivity criteria for the
   first-projection map on `(ClosedBall (p + 1) × F, S^p × F)`.
-/

namespace HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellStepAux

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux

/-- The boundary sphere `S^p` viewed as a subset of `ClosedBall (p + 1)`. -/
def closedBallBoundary (p : ℕ) : Set (ClosedBall (p + 1)) :=
  Set.range (sphereToClosedBall p)

/-- Sub-obligation 1: Excision and radial trivialization reduce relative cohomology
bijectivity and injectivity for `pullbackProj b₀ f'` on `(MappingCone g, AX)` to
the first projection on `(ClosedBall (p + 1) × F, S^p × F)`. -/
def PullbackCellExcisionStatement : Prop :=
  ∀ {B : Type} [TopologicalSpace B] (b₀ : B),
    ∀ (X : PointedSpace) (p : ℕ), 1 ≤ p →
      ∀ (g : C(Sphere p, X.space)) (f' : C((attachCell X p g).space, B)),
        let F := PathFiber B b₀ (f' (mappingConeInl g (closedBallCenter (p + 1))))
        let AX : Set (MappingCone g) := Set.range (mappingConeInr g)
        let pr₁ : C(ClosedBall (p + 1) × F, ClosedBall (p + 1)) := ContinuousMap.fst
        ∀ (q : ℕ),
          (Function.Bijective
            (relCohomologyMap pr₁ (Set.mapsTo_preimage pr₁ (closedBallBoundary p)) q) →
           Function.Bijective
            (relCohomologyMap (pullbackProj b₀ f')
              (Set.mapsTo_preimage (pullbackProj b₀ f') AX) q)) ∧
          (Function.Injective
            (relCohomologyMap pr₁ (Set.mapsTo_preimage pr₁ (closedBallBoundary p)) q) →
           Function.Injective
            (relCohomologyMap (pullbackProj b₀ f')
              (Set.mapsTo_preimage (pullbackProj b₀ f') AX) q))

/-- Sub-obligation 2: An `m`-connected space has vanishing mod 2 singular cohomology
in all degrees `1 ≤ k ≤ m`. -/
def ConnectedCohomologyVanishingStatement : Prop :=
  ∀ (m : ℕ) (F : Type) [TopologicalSpace F],
    IsNConnected m F →
    ∀ (k : ℕ), 1 ≤ k → k ≤ m →
      Subsingleton (SingCohomology F k)

/-- Sub-obligation 3: Relative mod 2 cohomology projection criteria for
`(ClosedBall (p + 1) × F, S^p × F) → (ClosedBall (p + 1), S^p)` when `p ≥ 1` and
`F` is path-connected. -/
def DiskProductRelCohomologyStatement : Prop :=
  ∀ (p : ℕ), 1 ≤ p →
    ∀ (F : Type) [TopologicalSpace F], PathConnectedSpace F →
      ∀ (q : ℕ),
        let pr₁ : C(ClosedBall (p + 1) × F, ClosedBall (p + 1)) := ContinuousMap.fst
        let hmap := Set.mapsTo_preimage pr₁ (closedBallBoundary p)
        Function.Injective (relCohomologyMap pr₁ hmap q) ∧
        (q ≤ p + 1 → Function.Bijective (relCohomologyMap pr₁ hmap q)) ∧
        (p + 1 < q → Subsingleton (SingCohomology F (q - (p + 1))) →
          Function.Bijective (relCohomologyMap pr₁ hmap q))

end HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellStepAux
