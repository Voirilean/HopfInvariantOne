import HopfInvariantOne.Specs.SecondaryOpsV2
import HopfInvariantOne.Specs.Chapter4V2SecOpsAux

/-!
# Natural suspension interface for Adams (1960), Chapters 3–4 (`SecondaryOpsV3`)

Strengthens `Specs.SecondaryOpsV2.SuspensionProps` by adding naturality of
`σ.susp` with respect to the functorial suspension map `suspMap f : C(ΣX, ΣY)`
induced by any continuous map `f : C(X, Y)`.  This eliminates the non-natural
shear counterexample on `S^16 ⊔ ℂP^12` that refuted `M10L` / `M10L_SECOPS_SYS`,
while reusing all definitions (`SecondarySystem`, `SysLin`, `CPValue`, etc.)
and completed mainline theorems from `SecondaryOpsV2` and `Chapter4V2SecOpsAux`.
-/

namespace HopfInvariantOne.Specs.SecondaryOpsV3

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.Chapter4V2SecOpsAux

/-- The continuous map `Σf : ΣX → ΣY` induced on unreduced suspensions by `f : C(X, Y)`. -/
def suspMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(Suspension X, Suspension Y) where
  toFun := Quot.lift
    (fun p : X × unitInterval => Quot.mk (SuspRel (X := Y)) (f p.1, p.2))
    (by
      intro a b h
      cases h with
      | zero x x' => exact Quot.sound (SuspRel.zero (f x) (f x'))
      | one x x' => exact Quot.sound (SuspRel.one (f x) (f x')))
  continuous_toFun :=
    continuous_quot_lift _
      (continuous_quot_mk.comp ((f.continuous.comp continuous_fst).prod_mk continuous_snd))

/-- Naturality of a suspension structure `σ` with respect to all continuous maps `f : C(X, Y)`. -/
def SuspensionNatural (S : SteenrodSquareOperations) (σ : SuspensionStructure S) : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (n : ℕ) (hn : 1 ≤ n) (x : SingCohomology Y n),
    σ.susp n hn (cohomologyMap f n x) =
      cohomologyMap (suspMap f) (n + 1) (σ.susp n hn x)

/-- Strengthened suspension axioms: `σ.susp` commutes with all Steenrod squares
(`SuspensionProps`) and is natural in the space `X` (`SuspensionNatural`). -/
structure SuspensionPropsV3 (S : SteenrodSquareOperations) (σ : SuspensionStructure S) : Prop where
  props : SuspensionProps S σ
  natural : SuspensionNatural S σ

/-- Adams (1960), §3.4–3.5: existence of a natural suspension isomorphism
commuting with all Steenrod squares. -/
def NaturalSuspensionStatement : Prop :=
  ∀ (S : SteenrodSquareOperations), SteenrodSquaresAxioms S →
    ∃ σ : SuspensionStructure S, SuspensionPropsV3 S σ

/-- Adams (1960), §§3.6–4.5: for any natural suspension isomorphism `σ` commuting
with Steenrod squares, there exists a system `sys` of stable secondary cohomology
operations satisfying Theorem 3.7.1 linearity (`SysLin`) and Theorem 4.5.1
evaluations on `ℂP^∞` (`CPValue`). -/
def SecOpsCalcNaturalStatement : Prop :=
  ∀ (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2),
    MilnorPairingProps P →
    ∀ (S : SteenrodSquareOperations) (_hS : SteenrodSquaresAxioms S)
      (α : SteenrodAction S) (_hα : SteenrodActionProps S α)
      (σ : SuspensionStructure S) (_hσ : SuspensionPropsV3 S σ),
      ∃ sys : SecondarySystem S α σ, SysLin S α sys ∧ CPValue P S α sys

end HopfInvariantOne.Specs.SecondaryOpsV3
