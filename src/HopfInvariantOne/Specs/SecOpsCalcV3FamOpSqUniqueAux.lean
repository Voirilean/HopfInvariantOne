import Mathlib.Topology.Homotopy.Basic
import HopfInvariantOne.Specs.HopfConstructionAux
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqSuspSplit

/-!
# Split contracts for `M10M_SQFAM_SQ_UNIQUE`

Packages the Steenrod–Epstein (1962), Ch. I–II uniqueness reduction for mod 2 Steenrod squares
into two independent obligations:
1. `Nonempty EMSpaceFamily`: existence of a family of mod 2 Eilenberg–MacLane spaces
   `K(ℤ₂, n)` (`n ≥ 1`) with CW-approximation cohomology representability and nontrivial
   suspension-adjoint maps `ε : Σ K_n → K_{n+1}`.
2. `EMSpaceSuspInj`: for any such `EMSpaceFamily`, Serre–Freudenthal injectivity of
   `ε^* : H^q(K_{n+1}; ℤ₂) → H^q(Σ K_n; ℤ₂)` for `q ≤ 2n + 1`.
-/

namespace HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux

/-- A family of mod 2 Eilenberg–MacLane spaces `K(ℤ₂, n)` (`n ≥ 1`) with fundamental classes
`ι n ∈ H^n(K n; ℤ₂)`, CW-approximation cohomology representability, homotopy group
characterization, and nontrivial suspension-adjoint maps `Σ K_n → K_{n+1}`. -/
structure EMSpaceFamily : Type 1 where
  K : ℕ → Type
  top : ∀ n, TopologicalSpace (K n)
  ι : ∀ n, @SingCohomology (K n) (top n) n
  ι_ne_zero : ∀ n, 1 ≤ n → ι n ≠ 0
  h_n_span : ∀ n, 1 ≤ n → ∀ x : @SingCohomology (K n) (top n) n, x = 0 ∨ x = ι n
  rep : ∀ (n : ℕ), 1 ≤ n →
    ∀ {X : Type} [TopologicalSpace X] (x : SingCohomology X n),
      ∃ (Y : Type) (_ : TopologicalSpace Y) (p : C(Y, X))
        (f : @ContinuousMap Y (K n) _ (top n)),
        (∀ q, Function.Injective (cohomologyMap p q)) ∧
        cohomologyMap p n x = @cohomologyMap Y (K n) _ (top n) f n (ι n)
  path_conn : ∀ n, 1 ≤ n → @PathConnectedSpace (K n) (top n)
  pi_vanish : ∀ n, 1 ≤ n → ∀ m : ℕ, m ≠ n →
    ∀ (f g : @ContinuousMap (Sphere m) (K n) _ (top n)),
      @ContinuousMap.Homotopic (Sphere m) (K n) _ (top n) f g
  pi_n_iso : ∀ n, 1 ≤ n →
    ∀ (f g : @ContinuousMap (Sphere n) (K n) _ (top n)),
      @cohomologyMap (Sphere n) (K n) _ (top n) f n (ι n) =
        @cohomologyMap (Sphere n) (K n) _ (top n) g n (ι n) →
      @ContinuousMap.Homotopic (Sphere n) (K n) _ (top n) f g
  susp_map : ∀ n, 1 ≤ n →
    ∃ ε : @ContinuousMap (@Suspension (K n) (top n)) (K (n + 1)) _ (top (n + 1)),
      @cohomologyMap (@Suspension (K n) (top n)) (K (n + 1)) _ (top (n + 1))
        ε (n + 1) (ι (n + 1)) ≠ 0

/-- Serre–Freudenthal suspension injectivity for any mod 2 Eilenberg–MacLane family:
if `ε : Σ (M.K n) → M.K (n + 1)` pulls back `ι (n + 1)` to a nonzero class, then
`ε^* : H^q(M.K (n + 1); ℤ₂) → H^q(Σ (M.K n); ℤ₂)` is injective for all `q ≤ 2n + 1`. -/
def EMSpaceSuspInj : Prop :=
  ∀ (M : EMSpaceFamily) (n : ℕ), 1 ≤ n →
    ∀ (ε : @ContinuousMap (@Suspension (M.K n) (M.top n)) (M.K (n + 1)) _ (M.top (n + 1))),
      @cohomologyMap (@Suspension (M.K n) (M.top n)) (M.K (n + 1)) _ (M.top (n + 1))
        ε (n + 1) (M.ι (n + 1)) ≠ 0 →
      ∀ (q : ℕ), q ≤ 2 * n + 1 →
        Function.Injective
          (@cohomologyMap (@Suspension (M.K n) (M.top n)) (M.K (n + 1)) _ (M.top (n + 1)) ε q)

end HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
