import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux

/-!
# Split contracts for `M10M_SQFAM_SQ_UNIQUE_SUSP_INJ_SERRE`

Decomposes `PathFibrationTransgressionInj` via finite reduced CW detection and
pullback of the path fibration `P_{b₀} B → B` into three independent obligations:
1. `ReducedCWDetectionStatement`: every nonzero `z ∈ H^q(B, {b₁}; ℤ₂)` of an `n`-connected
   space `B` (`n ≥ 1`) is detected by a pointed map `f : (X, x₀) → (B, b₁)` from a finite
   reduced CW complex `X` with cells in dimensions `≥ n + 1`.
2. `PathFiberConnectedStatement`: every path fiber `PathFiber B b₀ b₁` of an `n`-connected
   space `B` (`n ≥ 1`) is `(n - 1)`-connected.
3. `PullbackCWInjStatement`: for any finite reduced CW complex `X` (cells in dimensions `≥ n + 1`)
   and any `f : C(X.space, B)` into a space with `(n - 1)`-connected path fibers, the pullback
   projection `pullbackProj b₀ f` is injective on `H^q(-; ℤ₂)` for all `q ≤ 2n + 1`.
-/

namespace HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux

/-- A space `X` is `n`-connected: it is path-connected and for every `1 ≤ m ≤ n`,
any two continuous maps `S^m → X` are homotopic. -/
def IsNConnected (n : ℕ) (X : Type) [TopologicalSpace X] : Prop :=
  PathConnectedSpace X ∧
    ∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ (f g : C(Sphere m, X)), ContinuousMap.Homotopic f g

/-- A pointed topological space in `Type 0`. -/
structure PointedSpace where
  space : Type
  top : TopologicalSpace space
  base : space

instance instTopologicalSpacePointedSpace (X : PointedSpace) : TopologicalSpace X.space :=
  X.top

/-- Attaching a `(p + 1)`-cell `D^{p+1}` to a pointed space `X` along `g : S^p → X.space`. -/
def attachCell (X : PointedSpace) (p : ℕ) (g : C(Sphere p, X.space)) : PointedSpace where
  space := MappingCone g
  top := instTopologicalSpaceMappingCone g
  base := mappingConeInr g X.base

/-- A finite reduced CW complex whose cells (beyond the basepoint) all have dimension `≥ n + 1`
(i.e. attached along maps from `Sphere p` with `p ≥ n`). -/
inductive IsFinReducedCW (n : ℕ) : PointedSpace → Prop
  | pt (X : PointedSpace) [Unique X.space] : IsFinReducedCW n X
  | attach {X : PointedSpace} (hX : IsFinReducedCW n X) (p : ℕ) (hp : n ≤ p)
      (g : C(Sphere p, X.space)) : IsFinReducedCW n (attachCell X p g)

/-- The pullback of the path fibration `pathEval B b₀ : P_{b₀} B → B` along `f : X → B`. -/
def PullbackPath {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (b₀ : B) (f : C(X, B)) : Type :=
  { p : X × PathSpace B b₀ // f p.1 = pathEval B b₀ p.2 }

instance instTopologicalSpacePullbackPath {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (b₀ : B) (f : C(X, B)) : TopologicalSpace (PullbackPath b₀ f) :=
  inferInstanceAs (TopologicalSpace { p : X × PathSpace B b₀ // f p.1 = pathEval B b₀ p.2 })

/-- First projection `f^* P_{b₀} B → X`. -/
def pullbackProj {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (b₀ : B) (f : C(X, B)) : C(PullbackPath b₀ f, X) where
  toFun p := p.1.1
  continuous_toFun := continuous_fst.comp continuous_subtype_val

/-- Second projection `f^* P_{b₀} B → P_{b₀} B`. -/
def pullbackToPath {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (b₀ : B) (f : C(X, B)) : C(PullbackPath b₀ f, PathSpace B b₀) where
  toFun p := p.1.2
  continuous_toFun := continuous_snd.comp continuous_subtype_val

/-- The fiber of `pullbackProj b₀ f` over `x₀ ∈ X`. -/
def PullbackFiber {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (b₀ : B) (f : C(X, B)) (x₀ : X) : Set (PullbackPath b₀ f) :=
  { p | p.1.1 = x₀ }

lemma pullbackProj_mapsTo {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (b₀ : B) (f : C(X, B)) (x₀ : X) :
    Set.MapsTo (pullbackProj b₀ f) (PullbackFiber b₀ f x₀) {x₀} :=
  fun _ h => h

lemma pullbackToPath_mapsTo {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (b₀ b₁ : B) (f : C(X, B)) (x₀ : X) (hf : f x₀ = b₁) :
    Set.MapsTo (pullbackToPath b₀ f) (PullbackFiber b₀ f x₀) (PathFiber B b₀ b₁) := by
  intro p hp
  change p.1.2.1 1 = b₁
  have h1 : f p.1.1 = p.1.2.1 1 := p.2
  have h2 : p.1.1 = x₀ := hp
  rw [← h1, h2, hf]

lemma pathEval_comp_pullbackToPath {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (b₀ : B) (f : C(X, B)) :
    (pathEval B b₀).comp (pullbackToPath b₀ f) = f.comp (pullbackProj b₀ f) := by
  ext p
  exact p.2.symm

/-- Sub-obligation 1: Every nonzero class in `H^q(B, {b₁}; ℤ₂)` of an `n`-connected space `B`
(`n ≥ 1`) is detected by a pointed map from a finite reduced CW complex with cells in
dimensions `≥ n + 1`. -/
def ReducedCWDetectionStatement : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ {B : Type} [TopologicalSpace B],
      IsNConnected n B →
      ∀ (b₁ : B) (q : ℕ) (z : RelSingCohomology B {b₁} q),
        z ≠ 0 →
        ∃ (X : PointedSpace) (_ : IsFinReducedCW n X) (f : C(X.space, B)) (hf : f X.base = b₁),
          relCohomologyMap f
            (fun _ hx => by rw [Set.mem_singleton_iff] at hx ⊢; rw [hx, hf]) q z ≠ 0

/-- Sub-obligation 2: Every path fiber `PathFiber B b₀ b₁` of an `n`-connected space `B`
(`n ≥ 1`) is `(n - 1)`-connected. -/
def PathFiberConnectedStatement : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ {B : Type} [TopologicalSpace B],
      IsNConnected n B →
      ∀ (b₀ b₁ : B), IsNConnected (n - 1) (PathFiber B b₀ b₁)

/-- Sub-obligation 3: Over any finite reduced CW complex `X` with cells in dimensions `≥ n + 1`,
if every path fiber `PathFiber B b₀ b` is `(n - 1)`-connected, then `pullbackProj b₀ f` induces
an injection on `H^q(-; ℤ₂)` for all `q ≤ 2n + 1`. -/
def PullbackCWInjStatement : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ {B : Type} [TopologicalSpace B] (b₀ : B),
      (∀ b : B, IsNConnected (n - 1) (PathFiber B b₀ b)) →
      ∀ (X : PointedSpace), IsFinReducedCW n X →
        ∀ (f : C(X.space, B)) (q : ℕ), q ≤ 2 * n + 1 →
          Function.Injective
            (relCohomologyMap (pullbackProj b₀ f) (pullbackProj_mapsTo b₀ f X.base) q)

end HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
