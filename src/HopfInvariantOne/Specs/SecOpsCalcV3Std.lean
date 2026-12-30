import HopfInvariantOne.Specs.SecOpsCalcV3Aux

/-!
# Standard-cycle evaluation interface for card `M10M_SYS` (Adams §§3.6–4.5)

The family `SecOpsCalcV3Aux.PhiFamily` of the previous split quantified its particular
operations `Φ_{0,k}` over *all* minimal cycles `z` of internal degree `2^k + 1` cut off at
`J = k`, including the zero cycle `z = 0`, and `FamilyProps` required the Adams Theorem 4.5.1
evaluations on every such cycle.  Since the indeterminacy of the zero cycle is trivial, that
interface is incompatible with the H-space multiplication of `ℂP^∞` (see
`docs/shared/notes/m10m-sys-phi-zero-cycle-gap-v2.md`).

Here a system `sys : SecondarySystem S α σ` is required to satisfy the Theorem 4.5.1
evaluations only on the *standard* cycles `z` of internal degree `2^k + 1` cut off at `J = k`
with top coefficient `z k = Sq^1` (the `StandardCycles` normalization of Adams §4.2, which is
exactly the class of cycles that occurs at the pair `(0,k)` of a standard syzygy), together
with the Theorem 3.7.1 linearity `SysLin`.  The predicate `CPValue` of
`Chapter4V2SecOpsAux`, which is quantified over all `StandardCycles` syzygies `d` and all
pairs `p : PairIdx k`, is then derived from these per-cycle values by `CPValueFromEvalStatement`.
-/

namespace HopfInvariantOne.Specs.SecOpsCalcV3Std

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.Chapter4V2SecOpsAux

/-- Adams 1960, §4.5, Theorem 4.5.1, on the standard cycles of internal degree `2^k + 1`
(`k ≥ 3`, cutoff `J = k`, top coefficient `z k = Sq^1`), for a system `sys` of stable
secondary cohomology operations. -/
structure FamilyEvalStd (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (sys : SecondarySystem S α σ) : Prop where
  /-- Adams 1960, Theorem 4.5.1 (`i = 0`, `t = 1`): `Φ_{0,k}(y^{2^k}) = y^{2^k + 2^{k-1}}`. -/
  cp_value : ∀ (k : ℕ) (hk : 3 ≤ k) (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N)
      (J : ℕ) (hcut : ∀ r : ℕ, J < r → z r = 0) (hz : IsMinimalCycle z)
      (hrel : RelHolds S α z N hN) (hNk : N = 2 ^ k + 1) (hJk : J = k)
      (hstd : z k = SteenrodAlgebra.sq 1)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      (sys.op z N hN J hcut hz hrel).val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
        cohomologyCast (by
          have h1 : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← Nat.pow_succ]; congr 1; omega
          rw [hNk]
          have h2 : 2 ^ k + 1 - 1 = 2 ^ k := by omega
          rw [h2]
          omega) (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1)))
  /-- Adams 1960, Theorem 4.5.1 (vanishing clause, `t` even): `Φ_{0,k}(y^{2^{k'}}) = 0`
  whenever `k' > k` and `k' ≥ 3`.  The clause `k ≠ 1` reflects the fact that the pair
  `(0,1)` is excluded from `PairIdx k'` (`j ≠ i + 1`). -/
  cp_vanish : ∀ (k k' : ℕ) (_hk0 : k ≠ 1) (hk' : 3 ≤ k') (_hkk' : k < k')
      (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) (J : ℕ)
      (hcut : ∀ r : ℕ, J < r → z r = 0) (hz : IsMinimalCycle z)
      (hrel : RelHolds S α z N hN) (hNk : N = 2 ^ k + 1) (hJk : J = k)
      (hstd : z k = SteenrodAlgebra.sq 1)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      (sys.op z N hN J hcut hz hrel).val (2 * 2 ^ k') (cupPowEven CP.y (2 ^ k')) = 0

/-- Adams 1960, §§3.6–4.5: existence of a system `sys` of stable secondary cohomology
operations with the Theorem 3.7.1 linearity congruence and the Theorem 4.5.1 evaluations on
the standard cycles of `ℂP^∞`. -/
def SecOpsValuesStatement : Prop :=
  ∀ (S : SteenrodSquareOperations) (_hS : SteenrodSquaresAxioms S)
    (α : SteenrodAction S) (_hα : SteenrodActionProps S α)
    (σ : SuspensionStructure S) (_hσ : SuspensionPropsV3 S σ),
    ∃ sys : SecondarySystem S α σ, SysLin S α sys ∧ FamilyEvalStd S α σ sys

/-- Adams 1960, §4.5: the `CPValue` contract of `Chapter4V2SecOpsAux` follows from the
per-cycle Theorem 4.5.1 evaluations on the standard cycles. -/
def CPValueFromEvalStatement : Prop :=
  ∀ (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2), MilnorPairingProps P →
    ∀ (S : SteenrodSquareOperations) (_hS : SteenrodSquaresAxioms S)
      (α : SteenrodAction S) (_hα : SteenrodActionProps S α)
      (σ : SuspensionStructure S) (_hσ : SuspensionPropsV3 S σ)
      (sys : SecondarySystem S α σ), FamilyEvalStd S α σ sys →
      CPValue P S α sys

end HopfInvariantOne.Specs.SecOpsCalcV3Std
