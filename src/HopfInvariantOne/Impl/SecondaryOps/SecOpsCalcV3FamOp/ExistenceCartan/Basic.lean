import HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux
import HopfInvariantOne.Impl.Cohomology.Main

/-!
# Adams §4.5 (Theorem 4.5.1): the power formula implies the base value and the Cartan-power formula

We prove the "packaging" half of Adams (1960), §4.5 (Theorem 4.5.1).  For a standard cycle
`d : StdCycle S α k` with `k ≥ 3` and a secondary operation `op` associated with `d`, the full
power formula on `ℂP^∞`

* `PowFormula` (`op(y^{2^k t}) = t · y^{2^k t + 2^{k-1}}` for every `t ≥ 1`)

implies both

* `BaseValue` — the value `op(y^{2^k}) = y^{2^k + 2^{k-1}}`, which is the instance `t = 1`; and
* `CartanPow` — the Cartan-power formula (Adams 1960, Theorem 3.9.4)
  `op(y^{2^k (t+1)}) = op(y^{2^k t}) ⌣ y^{2^k} + y^{2^k t} ⌣ op(y^{2^k})` for all `t ≥ 1`.

For `CartanPow` we combine the instances of `PowFormula` at `t` and at `t + 1` with the
iterated cup-power identity `cupProduct (2*a) (2*b) (cupPowEven y a) (cupPowEven y b)
= cohomologyCast (cupPowEven y (a + b))`; both sides of the Cartan-power identity then
become `(t + 1) • y^{2^k (t+1) + 2^{k-1}}` in degree `2 * (2^k (t+1)) + (d.N - 1)`, because
`2^k t + 2^{k-1} + 2^k = 2^k (t+1) + 2^{k-1}` and `(t : ZMod 2) + 1 = (t + 1 : ZMod 2)`.

All degree bookkeeping is absorbed by `cohomologyCast`, whose value does not depend on the
chosen proof of the degree equality (proof irrelevance); the only genuine arithmetic input is
`d.hNk : d.N = 2 ^ k + 1`, i.e. `d.N - 1 = 2 ^ k`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ExistenceCartan.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux
open HopfInvariantOne.Impl.Cohomology.Main

/-! ### Transport lemmas for `cohomologyCast` -/

private lemma cohomologyCast_rfl {X : Type} [TopologicalSpace X] {n : ℕ}
    (x : SingCohomology X n) : cohomologyCast rfl x = x := rfl

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (x : SingCohomology X a) :
    cohomologyCast h₂ (cohomologyCast h₁ x) = cohomologyCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

private lemma cohomologyCast_congr {X : Type} [TopologicalSpace X] {a b : ℕ}
    (h₁ h₂ : a = b) (x : SingCohomology X a) :
    cohomologyCast h₁ x = cohomologyCast h₂ x := by
  rw [Subsingleton.elim h₁ h₂]

private lemma cohomologyCast_self {X : Type} [TopologicalSpace X] {a : ℕ}
    (h : a = a) (x : SingCohomology X a) : cohomologyCast h x = x := by
  rw [show h = rfl from Subsingleton.elim h (rfl : a = a)]
  rfl

private lemma cohomologyCast_inv {X : Type} [TopologicalSpace X] {a b : ℕ}
    (h : a = b) (x : SingCohomology X b) :
    cohomologyCast h (cohomologyCast h.symm x) = x := by
  rw [cohomologyCast_trans]
  exact cohomologyCast_self _ _

private lemma cohomologyCast_inv' {X : Type} [TopologicalSpace X] {a b : ℕ}
    (h : a = b) (x : SingCohomology X a) :
    cohomologyCast h.symm (cohomologyCast h x) = x := by
  rw [cohomologyCast_trans]
  exact cohomologyCast_self _ _

/-- A secondary operation `val` is compatible with `cohomologyCast` in its input-degree
argument (by dependent function coherence). -/
private lemma val_cohomologyCast {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {z : ℕ →₀ SteenrodAlgebra} {N : ℕ}
    {hN : FreeHomogDeg z N} {J : ℕ} (op : SecondaryOp S α σ z N hN J)
    {X : Type} [TopologicalSpace X] {m m' : ℕ} (h : m = m')
    (u : SingCohomology X m) :
    cohomologyCast (congrArg (· + (N - 1)) h) (op.val m u) =
      op.val m' (cohomologyCast h u) := by
  subst h
  rfl

/-! ### Compatibility of the cup product with `cohomologyCast` -/

private lemma cupProduct_cohomologyCast_left {X : Type} [TopologicalSpace X]
    {p p' q : ℕ} (h : p = p') (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p' q (cohomologyCast h x) y =
      cohomologyCast (congrArg (· + q) h) (cupProduct p q x y) := by
  subst h; rfl

private lemma cupProduct_cohomologyCast_right {X : Type} [TopologicalSpace X]
    {p q q' : ℕ} (h : q = q') (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p q' x (cohomologyCast h y) =
      cohomologyCast (congrArg (p + ·) h) (cupProduct p q x y) := by
  subst h; rfl

private lemma cupProduct_smul_left {X : Type} [TopologicalSpace X] (p q : ℕ)
    (c : ZMod 2) (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p q (c • x) y = c • cupProduct p q x y := by
  rw [map_smul]
  rfl

private lemma cupProduct_smul_right' {X : Type} [TopologicalSpace X] (p q : ℕ)
    (c : ZMod 2) (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p q x (c • y) = c • cupProduct p q x y :=
  (cupProduct p q x).map_smul c y

/-! ### Powers of the degree-two class `y` under the cup product -/

private lemma cupPowEven_zero {X : Type} [TopologicalSpace X] (y : SingCohomology X 2) :
    cupPowEven y 0 = cohomologyOne X := by
  unfold cupPowEven
  exact cohomologyCast_self _ _

private lemma cupPowEven_cast {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) {a b : ℕ} (h : a = b) :
    cohomologyCast (congrArg (2 * ·) h) (cupPowEven y a) = cupPowEven y b := by
  subst h; rfl

/-- The definitional unfolding of `y^{a+1}`. -/
private lemma cupPowEven_succ_eq {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) (a : ℕ) :
    cupPowEven y (a + 1) =
      cohomologyCast (by omega : 2 + 2 * a = 2 * (a + 1))
        (cupProduct 2 (2 * a) y (cupPowEven y a)) := rfl

/-- `y ⌣ y^a = y^{a+1}`. -/
private lemma cupProduct_two_cupPowEven {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) (a : ℕ) :
    cupProduct 2 (2 * a) y (cupPowEven y a) =
      cohomologyCast (by omega : 2 * (a + 1) = 2 + 2 * a) (cupPowEven y (a + 1)) := by
  change cupProduct 2 (2 * a) y (cupPowEven y a) =
    cohomologyCast (by omega : 2 * (a + 1) = 2 + 2 * a)
      (cohomologyCast (by omega : 2 + 2 * a = 2 * (a + 1))
        (cupProduct 2 (2 * a) y (cupPowEven y a)))
  rw [cohomologyCast_trans, cohomologyCast_rfl]

/-- `y^a ⌣ y = y^{a+1}`. -/
private lemma cupPowEven_mul_right {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) (a : ℕ) :
    cupProduct (2 * a) 2 (cupPowEven y a) y =
      cohomologyCast (by omega : 2 * (a + 1) = 2 * a + 2) (cupPowEven y (a + 1)) := by
  calc
    cupProduct (2 * a) 2 (cupPowEven y a) y
        = cohomologyCast (Nat.add_comm 2 (2 * a))
            (cupProduct 2 (2 * a) y (cupPowEven y a)) :=
          cupProduct_comm X (2 * a) 2 (cupPowEven y a) y
    _ = cohomologyCast (Nat.add_comm 2 (2 * a))
          (cohomologyCast (by omega : 2 * (a + 1) = 2 + 2 * a) (cupPowEven y (a + 1))) := by
          rw [cupProduct_two_cupPowEven y a]
    _ = cohomologyCast (by omega : 2 * (a + 1) = 2 * a + 2) (cupPowEven y (a + 1)) := by
          rw [cohomologyCast_trans]

/-- The cup-power multiplication law `y^a ⌣ y^b = y^{a+b}` for `y ∈ H^2(X; ℤ₂)`. -/
private lemma cupPowEven_add {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) :
    ∀ a b : ℕ,
      cupProduct (2 * a) (2 * b) (cupPowEven y a) (cupPowEven y b) =
        cohomologyCast (by omega : 2 * (a + b) = 2 * a + 2 * b)
          (cupPowEven y (a + b)) := by
  intro a
  induction a with
  | zero =>
      intro b
      rw [cupPowEven_zero y, (cupProduct_one X (2 * b) (cupPowEven y b)).1,
        ← cupPowEven_cast y (Nat.zero_add b)]
      rw [cohomologyCast_trans]
  | succ a ih =>
      intro b
      have hpow : 2 + 2 * a = 2 * (a + 1) := by omega
      rw [cupPowEven_succ_eq y a]
      rw [cupProduct_cohomologyCast_left (h := hpow)]
      rw [cupProduct_assoc X 2 (2 * a) (2 * b) y (cupPowEven y a) (cupPowEven y b)]
      rw [cohomologyCast_trans]
      rw [ih b]
      rw [cupProduct_cohomologyCast_right]
      rw [cupProduct_two_cupPowEven y (a + b)]
      rw [cohomologyCast_trans, cohomologyCast_trans]
      rw [← cupPowEven_cast y (by omega : (a + b) + 1 = (a + 1) + b)]
      rw [cohomologyCast_trans]

/-! ### The power formula implies `BaseValue` and `CartanPow` -/

/-- Adams 1960, §4.5 (Theorem 4.5.1): the full power formula on `ℂP^∞` implies the base value
at `t = 1` and the Cartan-power formula (Theorem 3.9.4). -/
theorem powFormulaImply
    (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S)
    (_hS : SteenrodSquaresAxioms S) (_hα : SteenrodActionProps S α)
    (_hσ : SuspensionPropsV3 S σ)
    (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
    (op : SecondaryOp S α σ d.z d.N d.hN d.J) :
    PowFormula S α σ k hk d op → BaseValue S α σ k hk d op ∧ CartanPow S α σ k hk d op := by
  intro hpow
  -- The degree identity entering `PowFormula`, uniformly in the exponent `m`.
  have hcast : ∀ m : ℕ, 2 * (m + 2 ^ (k - 1)) = 2 * m + (d.N - 1) := by
    intro m
    have h1 : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← Nat.pow_succ]; congr 1; omega
    have hN : d.N - 1 = 2 ^ k := by rw [d.hNk]; simp
    rw [hN, ← h1]
    ring
  constructor
  · -- `BaseValue`: the instance `t = 1` of the power formula, transported along
    -- `2^k * 1 = 2^k` (stated through the predicate `P` to avoid a dependent rewrite
    -- inside `op.val`).
    intro CP hCP
    let P : ℕ → Prop := fun m =>
      op.val (2 * m) (cupPowEven CP.y m) =
        cohomologyCast (hcast m) (cupPowEven CP.y (m + 2 ^ (k - 1)))
    have hP1 : P (2 ^ k * 1) := by
      have hv := hpow CP hCP 1 (le_refl 1)
      simpa only [Nat.cast_one, one_smul] using hv
    have hgoal : P (2 ^ k) := by
      rw [show 2 ^ k = 2 ^ k * 1 from (Nat.mul_one _).symm]
      exact hP1
    exact hgoal
  · -- `CartanPow`: combine the power formula at `t` and at `t + 1` with the
    -- cup-power multiplication law.
    intro CP hCP t ht
    -- The degree identities.
    have hGoal : 2 * (2 ^ k * (t + 1) + 2 ^ (k - 1))
        = 2 * (2 ^ k * (t + 1)) + (d.N - 1) := hcast (2 ^ k * (t + 1))
    have hD1 : 2 * (2 ^ k * t + 2 ^ (k - 1)) = 2 * (2 ^ k * t) + (d.N - 1) :=
      hcast (2 ^ k * t)
    have hD2 : 2 * (2 ^ k + 2 ^ (k - 1)) = 2 * 2 ^ k + (d.N - 1) := hcast (2 ^ k)
    have hC1 : (2 * (2 ^ k * t) + (d.N - 1)) + 2 * 2 ^ k
        = 2 * (2 ^ k * (t + 1)) + (d.N - 1) := by
      have hN1 : d.N - 1 = 2 ^ k := by rw [d.hNk]; simp
      rw [hN1]
      ring
    have hC2 : 2 * (2 ^ k * t) + (2 * 2 ^ k + (d.N - 1))
        = 2 * (2 ^ k * (t + 1)) + (d.N - 1) := by
      have hN1 : d.N - 1 = 2 ^ k := by rw [d.hNk]; simp
      rw [hN1]
      ring
    -- The base value in the uniform form `P (2^k)`.
    have hBase : op.val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
        cohomologyCast (hD2) (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1))) := by
      let P : ℕ → Prop := fun m =>
        op.val (2 * m) (cupPowEven CP.y m) =
          cohomologyCast (hcast m) (cupPowEven CP.y (m + 2 ^ (k - 1)))
      have hP1 : P (2 ^ k * 1) := by
        have hv := hpow CP hCP 1 (le_refl 1)
        simpa only [Nat.cast_one, one_smul] using hv
      have hgoal : P (2 ^ k) := by
        rw [show 2 ^ k = 2 ^ k * 1 from (Nat.mul_one _).symm]
        exact hP1
      exact hgoal
    -- Rewrite the left-hand side with the power formula at `t + 1`.
    rw [hpow CP hCP (t + 1) (by omega)]
    -- First summand: the power formula at `t`, then `y^a ⌣ y^b = y^{a+b}`.
    have hA : cohomologyCast hC1
        (cupProduct (2 * (2 ^ k * t) + (d.N - 1)) (2 * 2 ^ k)
          (op.val (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)))
          (cupPowEven CP.y (2 ^ k)))
        = cohomologyCast hGoal
            ((t : ZMod 2) • cupPowEven CP.y (2 ^ k * (t + 1) + 2 ^ (k - 1))) := by
      rw [hpow CP hCP t ht]
      rw [cupProduct_cohomologyCast_left (h := hD1)]
      rw [cohomologyCast_trans]
      rw [cupProduct_smul_left]
      rw [cupPowEven_add CP.y (2 ^ k * t + 2 ^ (k - 1)) (2 ^ k)]
      rw [← map_smul]
      rw [cohomologyCast_trans]
      have hshift : (2 ^ k * t + 2 ^ (k - 1)) + 2 ^ k
          = 2 ^ k * (t + 1) + 2 ^ (k - 1) := by ring
      rw [← cupPowEven_cast CP.y hshift]
      rw [← map_smul]
      rw [cohomologyCast_trans]
    -- Second summand: the base value, then `y^a ⌣ y^b = y^{a+b}`.
    have hB : cohomologyCast hC2
        (cupProduct (2 * (2 ^ k * t)) (2 * 2 ^ k + (d.N - 1))
          (cupPowEven CP.y (2 ^ k * t))
          (op.val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))))
        = cohomologyCast hGoal
            (cupPowEven CP.y (2 ^ k * (t + 1) + 2 ^ (k - 1))) := by
      rw [hBase]
      rw [cupProduct_cohomologyCast_right (h := hD2)]
      rw [cohomologyCast_trans]
      rw [cupPowEven_add CP.y (2 ^ k * t) (2 ^ k + 2 ^ (k - 1))]
      rw [cohomologyCast_trans]
      have hshift : 2 ^ k * t + (2 ^ k + 2 ^ (k - 1))
          = 2 ^ k * (t + 1) + 2 ^ (k - 1) := by ring
      rw [← cupPowEven_cast CP.y hshift]
      rw [cohomologyCast_trans]
    rw [hA, hB, ← map_add]
    -- Combine the two scalar coefficients in `ZMod 2`.
    have hcoeff : (t : ZMod 2) • cupPowEven CP.y (2 ^ k * (t + 1) + 2 ^ (k - 1)) +
          cupPowEven CP.y (2 ^ k * (t + 1) + 2 ^ (k - 1)) =
        (((t + 1 : ℕ) : ZMod 2)) • cupPowEven CP.y (2 ^ k * (t + 1) + 2 ^ (k - 1)) := by
      calc
        (t : ZMod 2) • cupPowEven CP.y (2 ^ k * (t + 1) + 2 ^ (k - 1)) +
            cupPowEven CP.y (2 ^ k * (t + 1) + 2 ^ (k - 1))
            = (t : ZMod 2) • cupPowEven CP.y (2 ^ k * (t + 1) + 2 ^ (k - 1)) +
                (1 : ZMod 2) • cupPowEven CP.y (2 ^ k * (t + 1) + 2 ^ (k - 1)) := by
              rw [one_smul]
        _ = ((t : ZMod 2) + 1) • cupPowEven CP.y (2 ^ k * (t + 1) + 2 ^ (k - 1)) := by
              rw [add_smul]
        _ = (((t + 1 : ℕ) : ZMod 2)) • cupPowEven CP.y (2 ^ k * (t + 1) + 2 ^ (k - 1)) := by
              rw [Nat.cast_add, Nat.cast_one]
    rw [hcoeff]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ExistenceCartan.Basic
