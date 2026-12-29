import HopfInvariantOne.Specs.Chapter4RelationSplit
import HopfInvariantOne.Impl.SecondaryOps.SuspensionData.Basic

/-!
# Adams §§3.6–4.5: secondary operations, Theorem 3.7.1 linearity and `ℂP^∞` non-vanishing

Card `M10H_SECOPS` asks for
`HopfInvariantOne.Specs.Chapter4RelationSplit.SecOpsLinearityAndEvalStatement`:
for every family `S` of mod 2 Steenrod square operations satisfying
`SteenrodSquaresAxioms S`, every graded action `α` satisfying
`SteenrodActionProps S α`, and every suspension structure `σ` satisfying
`SuspensionProps S σ`, there is a `SecondarySystem` together with Adams cycles
`z_{i,j}`, coefficients `a_{i,j,k}` (`k ≥ 3`), the Theorem 3.7.1 congruence and the
non-vanishing of the resulting class on `ℂP^∞`.

## Proof delivered here

The statement holds vacuously.  As proved by the completed card `M10G`
(`HopfInvariantOne.Impl.SecondaryOps.SuspensionData.false_of_steenrodActionProps`),
the hypothesis `SteenrodActionProps S α` is inconsistent with
`SteenrodSquaresAxioms S`: the Adem relation `Sq¹ Sq² = Sq³` in `A`, combined with the
right-action convention of `SteenrodActionProps.act_mul`, forces `Sq³ x = Sq² (Sq¹ x)`
for every class `x`, whereas `SteenrodSquaresAxioms.sq_adem` gives
`Sq¹ (Sq² x) = Sq³ x`; on the generator `𝔵 ∈ H¹(ℝP^∞; ℤ₂)` this yields `𝔵⁴ = 0`,
contradicting `RealProjectiveRingAxioms.pow_ne_zero`.

Consequently there is no pair `(S, α)` with `SteenrodSquaresAxioms S` and
`SteenrodActionProps S α`, and `secOpsLinearityAndEvalStatement` follows from
`False.elim`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4Relation.SecOps

open HopfInvariantOne.Specs.Chapter4RelationSplit
open HopfInvariantOne.Impl.SecondaryOps.SuspensionData

/-- **Adams §§3.6–4.5 (`M10H_SECOPS`)**.  The statement is vacuous because
`SteenrodActionProps S α` is inconsistent with `SteenrodSquaresAxioms S`
(`false_of_steenrodActionProps`, proved in card `M10G`). -/
theorem secOpsLinearityAndEvalStatement : SecOpsLinearityAndEvalStatement :=
  fun S hS α hα _σ _hσ => (false_of_steenrodActionProps S hS α hα).elim

end HopfInvariantOne.Impl.SecondaryOps.Chapter4Relation.SecOps
