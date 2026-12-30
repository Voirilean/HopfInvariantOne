import Mathlib.Topology.CompactOpen
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux

/-!
# Split contracts for `M10M_SQFAM_SQ_UNIQUE_SUSP_INJ`

Factors `EMSpaceSuspInj` via the strictly commuting pair diagram
`(Cone X, coneBase X) --coneToPath--> (PathSpace B b₀, PathFiber B b₀ b₁) --pathEval--> (B, {b₁})`
into two independent obligations:
1. `PathFibrationTransgressionInj`: Serre exact sequence injectivity of `pathEval^*` on
   `RelSingCohomology B {b₁} q` for any `n`-connected space `B` (`n ≥ 1`) and `q ≤ 2n + 1`.
2. `ConeToPathRelInj`: Whitehead cohomology injectivity of `coneToPath^*` on
   `RelSingCohomology (PathSpace B b₀) (PathFiber B b₀ b₁) q` for all `q ≥ 1`.
-/

namespace HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux

/-- The based path space `P_{b₀} B = { α : [0, 1] → B | α(0) = b₀ }`. -/
def PathSpace (B : Type) [TopologicalSpace B] (b₀ : B) : Type :=
  { α : C(unitInterval, B) // α 0 = b₀ }

instance instTopologicalSpacePathSpace (B : Type) [TopologicalSpace B] (b₀ : B) :
    TopologicalSpace (PathSpace B b₀) :=
  inferInstanceAs (TopologicalSpace { α : C(unitInterval, B) // α 0 = b₀ })

/-- The path fiber `Ω_{b₀, b₁} B = { α ∈ P_{b₀} B | α(1) = b₁ }`. -/
def PathFiber (B : Type) [TopologicalSpace B] (b₀ b₁ : B) : Set (PathSpace B b₀) :=
  { α | α.1 1 = b₁ }

/-- The endpoint evaluation map `ev₁ : P_{b₀} B → B`. -/
def pathEval (B : Type) [TopologicalSpace B] (b₀ : B) : C(PathSpace B b₀, B) where
  toFun α := α.1 1
  continuous_toFun := (ContinuousEvalConst.continuous_eval_const (1 : unitInterval)).comp continuous_subtype_val

lemma pathEval_mapsTo (B : Type) [TopologicalSpace B] (b₀ b₁ : B) :
    Set.MapsTo (pathEval B b₀) (PathFiber B b₀ b₁) {b₁} :=
  fun _ h => h

/-- Gluing relation for the unreduced cone `Cone X = (X × [0, 1]) / (X × {0})`. -/
inductive ConeRel (X : Type) : X × unitInterval → X × unitInterval → Prop
  | zero (x x' : X) : ConeRel X (x, 0) (x', 0)

/-- The unreduced cone `Cone X = (X × [0, 1]) / (X × {0})`. -/
def Cone (X : Type) [TopologicalSpace X] : Type :=
  Quot (ConeRel X)

instance instTopologicalSpaceCone (X : Type) [TopologicalSpace X] :
    TopologicalSpace (Cone X) :=
  inferInstanceAs (TopologicalSpace (Quot (ConeRel X)))

/-- The base `X × {1}` inside `Cone X`. -/
def coneBase (X : Type) [TopologicalSpace X] : Set (Cone X) :=
  { c | ∃ x : X, c = Quot.mk (ConeRel X) (x, 1) }

/-- The south pole `t = 0` of `Suspension X`. -/
def suspSouth {X : Type} [TopologicalSpace X] (x₀ : X) : Suspension X :=
  Quot.mk (SuspRel (X := X)) (x₀, 0)

/-- The north pole `t = 1` of `Suspension X`. -/
def suspNorth {X : Type} [TopologicalSpace X] (x₀ : X) : Suspension X :=
  Quot.mk (SuspRel (X := X)) (x₀, 1)

/-- The canonical quotient map `Cone X → Suspension X`. -/
def coneToSusp (X : Type) [TopologicalSpace X] : C(Cone X, Suspension X) where
  toFun := Quot.lift
    (fun p : X × unitInterval => Quot.mk (SuspRel (X := X)) p)
    (fun _ _ h => by cases h with | zero x x' => exact Quot.sound (SuspRel.zero x x'))
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk

lemma coneToSusp_mapsTo {X : Type} [TopologicalSpace X] (x₀ : X) :
    Set.MapsTo (coneToSusp X) (coneBase X) {suspNorth x₀} := by
  rintro c ⟨x, rfl⟩
  exact Quot.sound (SuspRel.one x x₀)

private lemma continuous_unitInterval_mul {Y : Type*} [TopologicalSpace Y]
    {f g : Y → unitInterval} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun y => f y * g y) :=
  Continuous.subtype_mk
    ((continuous_subtype_val.comp hf).mul (continuous_subtype_val.comp hg)) _

/-- The adjoint cone-to-path map `Cone X → PathSpace B (ε (suspSouth x₀))`
sending `[x, t]` to the path `s ↦ ε [x, t * s]`. -/
def coneToPath {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (ε : C(Suspension X, B)) (x₀ : X) :
    C(Cone X, PathSpace B (ε (suspSouth x₀))) where
  toFun := Quot.lift
    (fun p : X × unitInterval =>
      ⟨⟨fun s : unitInterval => ε (Quot.mk (SuspRel (X := X)) (p.1, p.2 * s)),
        ε.continuous.comp (continuous_quot_mk.comp
          (continuous_const.prod_mk (continuous_unitInterval_mul continuous_const continuous_id)))⟩,
       by
         change ε (Quot.mk (SuspRel (X := X)) (p.1, p.2 * 0)) = ε (suspSouth x₀)
         rw [mul_zero]
         exact congrArg ε (Quot.sound (SuspRel.zero p.1 x₀))⟩)
    (fun _ _ h => by
      cases h with
      | zero x x' =>
        apply Subtype.ext
        ext s
        change ε (Quot.mk (SuspRel (X := X)) (x, 0 * s)) =
          ε (Quot.mk (SuspRel (X := X)) (x', 0 * s))
        rw [zero_mul]
        exact congrArg ε (Quot.sound (SuspRel.zero x x')))
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    refine Continuous.subtype_mk ?_ _
    let F : C((X × unitInterval) × unitInterval, B) :=
      ⟨fun q => ε (Quot.mk (SuspRel (X := X)) (q.1.1, q.1.2 * q.2)),
        ε.continuous.comp (continuous_quot_mk.comp
          ((continuous_fst.comp continuous_fst).prod_mk
            (continuous_unitInterval_mul (continuous_snd.comp continuous_fst) continuous_snd)))⟩
    exact (ContinuousMap.curry F).continuous

lemma coneToPath_mapsTo {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (ε : C(Suspension X, B)) (x₀ : X) :
    Set.MapsTo (coneToPath ε x₀) (coneBase X)
      (PathFiber B (ε (suspSouth x₀)) (ε (suspNorth x₀))) := by
  rintro c ⟨x, rfl⟩
  simp only [coneToPath, PathFiber, Set.mem_setOf_eq, ContinuousMap.coe_mk, one_mul]
  exact congrArg ε (Quot.sound (SuspRel.one x x₀))

lemma pathEval_comp_coneToPath {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (ε : C(Suspension X, B)) (x₀ : X) :
    (pathEval B (ε (suspSouth x₀))).comp (coneToPath ε x₀) = ε.comp (coneToSusp X) := by
  ext c
  refine Quot.inductionOn c ?_
  intro ⟨x, t⟩
  simp only [pathEval, coneToPath, coneToSusp, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_one]

/-- Serre exact sequence for the path-loop fibration of an `n`-connected space `B` (`n ≥ 1`):
`pathEval^* : H^q(B, {b₁}; ℤ₂) → H^q(P_{b₀} B, Ω_{b₀, b₁} B; ℤ₂)` is injective for `q ≤ 2n + 1`. -/
def PathFibrationTransgressionInj : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ {B : Type} [TopologicalSpace B] [PathConnectedSpace B],
      (∀ m : ℕ, 1 ≤ m → m ≤ n →
        ∀ (f g : C(Sphere m, B)), ContinuousMap.Homotopic f g) →
      ∀ (b₀ b₁ : B) (q : ℕ), q ≤ 2 * n + 1 →
        Function.Injective
          (relCohomologyMap (pathEval B b₀) (pathEval_mapsTo B b₀ b₁) q)

/-- Whitehead cohomology injectivity for the adjoint cone-to-path map
`(Cone K_n, coneBase K_n) → (P_{b₀} K_{n+1}, Ω_{b₀, b₁} K_{n+1})` for all `q ≥ 1`. -/
def ConeToPathRelInj : Prop :=
  ∀ (M : EMSpaceFamily) (n : ℕ) (_hn : 1 ≤ n)
    (x₀ : M.K n)
    (ε : @ContinuousMap (@Suspension (M.K n) (M.top n)) (M.K (n + 1)) _ (M.top (n + 1))),
    @cohomologyMap (@Suspension (M.K n) (M.top n)) (M.K (n + 1)) _ (M.top (n + 1))
      ε (n + 1) (M.ι (n + 1)) ≠ 0 →
    ∀ (q : ℕ), 1 ≤ q →
      Function.Injective
        (@relCohomologyMap
          (@Cone (M.K n) (M.top n))
          (@PathSpace (M.K (n + 1)) (M.top (n + 1)) (ε (@suspSouth (M.K n) (M.top n) x₀)))
          _ _
          (@coneBase (M.K n) (M.top n))
          (@PathFiber (M.K (n + 1)) (M.top (n + 1))
            (ε (@suspSouth (M.K n) (M.top n) x₀))
            (ε (@suspNorth (M.K n) (M.top n) x₀)))
          (@coneToPath (M.K n) (M.K (n + 1)) (M.top n) (M.top (n + 1)) ε x₀)
          (@coneToPath_mapsTo (M.K n) (M.K (n + 1)) (M.top n) (M.top (n + 1)) ε x₀)
          q)

end HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
