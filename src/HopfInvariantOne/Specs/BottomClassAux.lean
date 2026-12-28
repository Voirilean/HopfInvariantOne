import HopfInvariantOne.Specs.HopfConstructionAux
import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Specs.SingularCohomology
import Mathlib.Topology.Maps.Basic

/-!
# Auxiliary contracts for the bottom-cell generator (Adams 1960, §1.1, p. 21)

Shared propositions used by the flat split of card `M3H2`. For `n ≥ 2` and
`f : S^{2n-1} → S^n`, write `M_f` for the mapping cone and `S^n ⊂ M_f` for the
image of `mappingConeInr f`. The three independent facts packaged here are:

* `BottomCellClosedEmbedding` — the bottom-cell inclusion is a closed embedding
  (Adams 1960, p. 20: `K = S^m ∪ E^{m+n}` is a CW-complex);
* `DiskSphereRelVanishing` — `H^n(D^{2n}, S^{2n-1}; ℤ₂) = H^{n+1}(D^{2n}, S^{2n-1}; ℤ₂) = 0`;
* `MappingConeDiskRelEquiv` — the characteristic map identifies
  `H^*(M_f, S^n; ℤ₂)` with `H^*(D^{2n}, S^{2n-1}; ℤ₂)`
  (Eilenberg–Steenrod [15]; the excision argument of Hatcher, Prop. 2.22).
-/

namespace HopfInvariantOne.Specs.BottomClassAux

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology

/-- The attached cell dimension: `f : S^{2n-1} → S^n` attaches a `2n`-cell, so the
disk is `ClosedBall ((2n-1)+1)`. -/
abbrev coneDiskDim (n : ℕ) : ℕ := 2 * n - 1 + 1

/-- Image of the bottom cell `S^n ↪ M_f`. -/
def bottomSet (n : ℕ)
    (f : C(Sphere (2 * n - 1), Sphere n)) : Set (MappingCone f) :=
  Set.range (mappingConeInr f)

/-- Boundary sphere of the attached disk, as a subset of `D^{2n}`. -/
def diskBoundary (n : ℕ) : Set (ClosedBall (coneDiskDim n)) :=
  Set.range (sphereToClosedBall (2 * n - 1))

/-- The inclusion `S^n ↪ M_f` is a closed embedding. -/
def BottomCellClosedEmbedding (n : ℕ)
    (f : C(Sphere (2 * n - 1), Sphere n)) : Prop :=
  Topology.IsClosedEmbedding (mappingConeInr f)

/-- Vanishing of the disk-sphere relative groups in the two degrees used by the
pair LES of `(M_f, S^n)`. -/
def DiskSphereRelVanishing (n : ℕ) : Prop :=
  Subsingleton (RelSingCohomology (ClosedBall (coneDiskDim n)) (diskBoundary n) n) ∧
    Subsingleton (RelSingCohomology (ClosedBall (coneDiskDim n)) (diskBoundary n) (n + 1))

/-- The characteristic map of the attached cell identifies relative cohomology of
`(M_f, S^n)` with that of `(D^{2n}, S^{2n-1})`. -/
structure MappingConeDiskRelEquiv (n : ℕ)
    (f : C(Sphere (2 * n - 1), Sphere n)) : Prop where
  equiv : ∀ k : ℕ,
    Nonempty
      (RelSingCohomology (MappingCone f) (bottomSet n f) k ≃ₗ[ZMod 2]
        RelSingCohomology (ClosedBall (coneDiskDim n)) (diskBoundary n) k)

end HopfInvariantOne.Specs.BottomClassAux
