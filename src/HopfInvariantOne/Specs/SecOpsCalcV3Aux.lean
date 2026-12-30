import HopfInvariantOne.Specs.SecondaryOpsV3

/-!
# Auxiliary contracts for card `M10M_SYS` (Adams §§3.6–4.5, natural suspension)

Factorization of `HopfInvariantOne.Specs.SecondaryOpsV3.SecOpsCalcNaturalStatement`:

* `PhiFamily` — a family of particular stable secondary operations `Φ_{0,k}` (`k ≥ 3`), defined on
  every minimal cycle `z` of internal degree `2^k + 1` cut off at `J = k` (Adams 1960, §4.2);
* `assembleSystem` — the system obtained from such a family by using the particular operation on
  the cycles of internal degree `2^k + 1` cut off at `J = k` and the zero operation elsewhere;
* `FamilyProps` — the Theorem 4.5.1 evaluations on `ℂP^∞` (Adams 1960, §4.5) together with the
  Theorem 3.7.1 linearity congruence (Adams 1960, §3.7) for the assembled system;
* `PhiStatement` — existence of a family with these properties (Adams 1960, §§3.6, 3.7, 4.2, 4.5);
* `CPStatement` — the `CPValue` contract of `Chapter4V2SecOpsAux` for an assembled system.
-/

namespace HopfInvariantOne.Specs.SecOpsCalcV3Aux

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.Chapter4V2SecOpsAux

/-- Adams 1960, §§3.6 and 4.2: a family of particular stable secondary cohomology operations
`Φ_{0,k}` (`k ≥ 3`), given for every minimal cycle `z` of internal degree `2^k + 1` cut off at
`J = k` (that is, for the pair `(0,k)` of `Chapter4V2SecOpsAux.PairIdx k`). -/
structure PhiFamily (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) : Type 1 where
  /-- The particular operation `Φ_{0,k}` carried by the minimal cycle `z` of internal degree
  `2^k + 1`, cut off at `J = k`. -/
  op : ∀ (k : ℕ), 3 ≤ k → ∀ (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) (J : ℕ),
      (∀ r : ℕ, J < r → z r = 0) → IsMinimalCycle z → RelHolds S α z N hN →
      N = 2 ^ k + 1 → J = k → SecondaryOp S α σ z N hN J

/-- The zero stable secondary operation of Adams 1960, §3.6: it satisfies Axioms 1–5, because
every indeterminacy submodule contains `0` and all the maps involved are `ℤ₂`-linear. -/
noncomputable def zeroSecondaryOp (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N)
    (J : ℕ) : SecondaryOp S α σ z N hN J where
  val := fun _ _ => 0
  additive := by intro _ _ m u v _ _; simp
  natural := by intro _ _ _ _ f m u _; simp
  stable := by intro _ _ m _ u _; simp
  peterson_stein := by intro _ _ A m u _ _; simp

/-- The system assembled from a family `f` of particular operations (Adams 1960, §§3.6–3.7):
the particular operation `Φ_{0,k}` on the cycles of internal degree `2^k + 1` cut off at
`J = k` (`k ≥ 3`), and the zero operation on every other cycle. -/
noncomputable def assembleSystem (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (f : PhiFamily S α σ) : SecondarySystem S α σ where
  op := fun z N hN J hcut hz hrel =>
    if hJ : 3 ≤ J ∧ N = 2 ^ J + 1 then
      f.op J hJ.1 z N hN J hcut hz hrel hJ.2 rfl
    else zeroSecondaryOp S α σ z N hN J

/-- The properties of an assembled family required by Adams 1960, §§3.7 and 4.5: the
Theorem 4.5.1 evaluations on `ℂP^∞` and the Theorem 3.7.1 linearity of the assembled system. -/
structure FamilyProps (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S)
    (f : PhiFamily S α σ) : Prop where
  /-- Adams 1960, Theorem 4.5.1 (`i = 0`, `t = 1`): `Φ_{0,k}(y^{2^k}) = y^{2^k + 2^{k-1}}`. -/
  cp_value : ∀ (k : ℕ) (hk : 3 ≤ k) (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N)
      (J : ℕ) (hcut : ∀ r : ℕ, J < r → z r = 0) (hz : IsMinimalCycle z)
      (hrel : RelHolds S α z N hN) (hNk : N = 2 ^ k + 1) (hJk : J = k)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      (f.op k hk z N hN J hcut hz hrel hNk hJk).val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
        cohomologyCast (by
          have h1 : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← Nat.pow_succ]; congr 1; omega
          rw [hNk]
          have h2 : 2 ^ k + 1 - 1 = 2 ^ k := by omega
          rw [h2]
          omega) (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1)))
  /-- Adams 1960, Theorem 4.5.1 (vanishing clause, `t` even): `Φ_{0,k}(y^{2^{k'}}) = 0`
  whenever `k' > k`. -/
  cp_vanish : ∀ (k k' : ℕ) (hk : 3 ≤ k) (_hkk' : k < k') (z : ℕ →₀ SteenrodAlgebra) (N : ℕ)
      (hN : FreeHomogDeg z N) (J : ℕ) (hcut : ∀ r : ℕ, J < r → z r = 0) (hz : IsMinimalCycle z)
      (hrel : RelHolds S α z N hN) (hNk : N = 2 ^ k + 1) (hJk : J = k)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      (f.op k hk z N hN J hcut hz hrel hNk hJk).val (2 * 2 ^ k') (cupPowEven CP.y (2 ^ k')) = 0
  /-- Adams 1960, Theorem 3.7.1: the system assembled from the family satisfies the linearity
  congruence of `Chapter4V2SecOpsAux.SysLin`. -/
  lin : SysLin S α (assembleSystem S α σ f)

/-- Adams 1960, §§3.6, 3.7, 4.2 and 4.5: for every natural suspension structure `σ`
(`SuspensionPropsV3`) there is a family of particular secondary operations whose assembled system
realises the Theorem 4.5.1 evaluations on `ℂP^∞` and the Theorem 3.7.1 linearity. -/
def PhiStatement : Prop :=
  ∀ (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2), MilnorPairingProps P →
    ∀ (S : SteenrodSquareOperations) (_hS : SteenrodSquaresAxioms S)
      (α : SteenrodAction S) (_hα : SteenrodActionProps S α)
      (σ : SuspensionStructure S) (_hσ : SuspensionPropsV3 S σ),
      ∃ f : PhiFamily S α σ, FamilyProps P S α σ f

/-- Adams 1960, §4.5: the `CPValue` contract of `Chapter4V2SecOpsAux` holds for the system
assembled from a family carrying the Theorem 4.5.1 evaluations. -/
def CPStatement : Prop :=
  ∀ (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2), MilnorPairingProps P →
    ∀ (S : SteenrodSquareOperations) (_hS : SteenrodSquaresAxioms S)
      (α : SteenrodAction S) (_hα : SteenrodActionProps S α)
      (σ : SuspensionStructure S) (_hσ : SuspensionPropsV3 S σ)
      (f : PhiFamily S α σ), FamilyProps P S α σ f →
      CPValue P S α (assembleSystem S α σ f)

end HopfInvariantOne.Specs.SecOpsCalcV3Aux
