import HopfInvariantOne.Specs.SecOpsCalcV3FamAux

/-!
# Auxiliary contracts for card `M10M_SYS_VAL_FAMOP` (Adams §§3.3–3.6, 4.3–4.5)

This file factors the existence and ℂP^∞ evaluation of a particular stable secondary
operation `Φ_{0,k}` associated with a standard cycle `d : StdCycle S α k` (Adams 1960,
Theorem 3.6.1, Theorem 3.9.4 and Theorem 4.5.1) into two independent statements:

* `BaseValue` — the value `op(y^{2^k}) = y^{2^k + 2^{k-1}}` on every model of `ℂP^∞`
  (Adams 1960, Theorem 4.5.1, `i = 0`, `t = 1`);
* `CartanPow` — the Cartan-power formula of Adams 1960, Theorem 3.9.4 on `ℂP^∞`:
  `op(y^{2^k (t+1)}) = op(y^{2^k t}) · y^{2^k} + y^{2^k t} · op(y^{2^k})` for all `t ≥ 1`;
* `ExistenceStatement` — existence of a particular operation satisfying `BaseValue` and
  `CartanPow` (Adams 1960, §§3.3–3.6: universal examples, canonical fiberings, Axioms 1–5;
  §3.7/§3.9: Theorems 3.7.1, 3.7.2 and the Cartan formula; §4.2: standard cycles;
  §4.4: Theorem 4.4.1; §4.5: the induction over `t`);
* `CartanEvalStatement` — `BaseValue` and `CartanPow` imply all Theorem 4.5.1 evaluations
  `OpEvalStd` (value clause at `t = 1` and vanishing clause at `t = 2^{k' - k}` even).
-/

namespace HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux

/-- Adams 1960, Theorem 4.5.1 (`i = 0`, `t = 1`): the value of the particular operation
`op` at the class `y^{2^k}` on every model of `ℂP^∞`. -/
def BaseValue (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (k : ℕ) (hk : 3 ≤ k)
    (d : StdCycle S α k) (op : SecondaryOp S α σ d.z d.N d.hN d.J) : Prop :=
  ∀ (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
    op.val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
      cohomologyCast (by
        have h1 : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← Nat.pow_succ]; congr 1; omega
        rw [d.hNk]
        have h2 : 2 ^ k + 1 - 1 = 2 ^ k := by omega
        rw [h2]
        omega) (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1)))

/-- Adams 1960, Theorem 3.9.4 (Cartan formula) for the particular operation `op` acting
on the powers `y^{2^k t}` and `y^{2^k}` of the fundamental class of `ℂP^∞`:
`op(y^{2^k(t+1)}) = op(y^{2^k t}) · y^{2^k} + y^{2^k t} · op(y^{2^k})` for every `t ≥ 1`. -/
def CartanPow (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (k : ℕ) (hk : 3 ≤ k)
    (d : StdCycle S α k) (op : SecondaryOp S α σ d.z d.N d.hN d.J) : Prop :=
  ∀ (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
    ∀ t : ℕ, 1 ≤ t →
      op.val (2 * (2 ^ k * (t + 1))) (cupPowEven CP.y (2 ^ k * (t + 1))) =
        cohomologyCast (by
            have hN : d.N - 1 = 2 ^ k := by rw [d.hNk]; simp
            rw [hN]
            ring)
          (cupProduct ((2 * (2 ^ k * t)) + (d.N - 1)) (2 * 2 ^ k)
            (op.val (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)))
            (cupPowEven CP.y (2 ^ k))) +
          cohomologyCast (by
            have hN : d.N - 1 = 2 ^ k := by rw [d.hNk]; simp
            rw [hN]
            ring)
            (cupProduct (2 * (2 ^ k * t)) ((2 * 2 ^ k) + (d.N - 1))
              (cupPowEven CP.y (2 ^ k * t))
              (op.val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))))

/-- Adams 1960, §§3.3–3.6, §3.7/§3.9, §4.2–§4.5: for every standard cycle `d` there is a
particular stable secondary operation satisfying the Theorem 4.5.1 base value and the
Cartan-power formula on `ℂP^∞`. -/
def ExistenceStatement : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k),
      ∃ op : SecondaryOp S α σ d.z d.N d.hN d.J,
        BaseValue S α σ k hk d op ∧ CartanPow S α σ k hk d op

/-- Adams 1960, Theorem 4.5.1 (full formula on `ℂP^∞`): for every `t ≥ 1`,
`Φ_{0,k}(y^{2^k t}) = t · y^{2^k t + 2^{k-1}}` modulo zero indeterminacy. -/
def PowFormula (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (k : ℕ) (hk : 3 ≤ k)
    (d : StdCycle S α k) (op : SecondaryOp S α σ d.z d.N d.hN d.J) : Prop :=
  ∀ (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
    ∀ t : ℕ, 1 ≤ t →
      op.val (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) =
        cohomologyCast (by
            have h1 : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← Nat.pow_succ]; congr 1; omega
            have hN : d.N - 1 = 2 ^ k := by rw [d.hNk]; simp
            rw [hN, ← h1]
            ring)
          (((t : ZMod 2)) • cupPowEven CP.y (2 ^ k * t + 2 ^ (k - 1)))

/-- Adams 1960, §4.5 (Theorem 4.5.1): the base value together with the Cartan-power
formula implies the full power formula `PowFormula` on `ℂP^∞`. -/
def CartanInductionStatement : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
      (op : SecondaryOp S α σ d.z d.N d.hN d.J),
      BaseValue S α σ k hk d op → CartanPow S α σ k hk d op →
      PowFormula S α σ k hk d op

/-- Adams 1960, §4.5 (Theorem 4.5.1): the full power formula `PowFormula` implies all the
Theorem 4.5.1 evaluations `OpEvalStd`, including the vanishing clause for `k' > k`. -/
def PowEvalStatement : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
      (op : SecondaryOp S α σ d.z d.N d.hN d.J),
      PowFormula S α σ k hk d op →
      OpEvalStd S α σ k hk d.z d.N d.hN d.J op

/-- Compatibility wrapper: `BaseValue` and `CartanPow` imply `OpEvalStd`. -/
def CartanEvalStatement : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
      (op : SecondaryOp S α σ d.z d.N d.hN d.J),
      BaseValue S α σ k hk d op → CartanPow S α σ k hk d op →
      OpEvalStd S α σ k hk d.z d.N d.hN d.J op

theorem cartanEval_of_induction
    (h1 : CartanInductionStatement) (h2 : PowEvalStatement) : CartanEvalStatement := by
  intro S α σ hS hα hσ k hk d op hb hc
  exact h2 S α σ hS hα hσ k hk d op (h1 S α σ hS hα hσ k hk d op hb hc)

end HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux
