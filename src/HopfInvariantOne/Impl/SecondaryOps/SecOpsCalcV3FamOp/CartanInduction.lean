import HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux
import HopfInvariantOne.Impl.Cohomology.Main
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Adams §4.5 (Theorem 4.5.1): the Cartan-power induction on `ℂP^∞`

We prove `HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux.CartanInductionStatement`:
`BaseValue` together with `CartanPow` implies the full power formula `PowFormula`
on every model of `ℂP^∞`.

The proof is the induction over `t = 1, 2, ...` in Adams (1960), Theorem 4.5.1.
The only algebra needed is the cup-power multiplication formula
`y^a ⌣ y^b = y^{a+b}` for `y ∈ H^2(X; ℤ₂)`, which follows from associativity
and graded commutativity of the cup product; the coefficient recurrence
`f(t+1) = f(t) + 1` in `ZMod 2` then gives `f(t) = t`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CartanInduction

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

/-! ### Classification of classes in the even degrees of `ℂP^∞` -/

/-- Every class in `H^{2t}(ℂP^∞; ℤ₂)` is a `ℤ₂`-scalar multiple of `y^t`. -/
private lemma exists_smul_cupPowEven
    {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (t : ℕ)
    (w : SingCohomology CP.space (2 * t)) :
    ∃ c : ZMod 2, c • cupPowEven CP.y t = w := by
  have hfin : Module.finrank (ZMod 2) (SingCohomology CP.space (2 * t)) = 1 :=
    hCP.even_finrank t
  haveI : FiniteDimensional (ZMod 2) (SingCohomology CP.space (2 * t)) :=
    FiniteDimensional.of_finrank_pos (by omega)
  have hspan_fin :
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({cupPowEven CP.y t} : Set _)) = 1 :=
    finrank_span_singleton (hCP.pow_ne_zero t)
  have htop : Submodule.span (ZMod 2) ({cupPowEven CP.y t} : Set _) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hspan_fin.trans hfin.symm)
  have hw : w ∈ Submodule.span (ZMod 2) ({cupPowEven CP.y t} : Set _) := by
    rw [htop]; trivial
  exact Submodule.mem_span_singleton.mp hw

/-! ### Main theorem: the Cartan-power induction -/

/-- Adams 1960, §4.5 (Theorem 4.5.1): `BaseValue` and `CartanPow` imply the full
power formula `PowFormula` on every model of `ℂP^∞`. -/
theorem cartanInduction : CartanInductionStatement := by
  intro S α σ hS hα hσ k hk d op hBase hCartan
  intro CP hCP t
  induction t with
  | zero =>
      intro ht
      omega
  | succ t ih =>
      intro ht
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · -- `t = 0`, so `t + 1 = 1`: this is `BaseValue`, transported along
        -- `2^k * 1 = 2^k`.
        have hN1 : d.N - 1 = 2 ^ k := by rw [d.hNk]; simp
        have hP2 : 2 * 2 ^ (k - 1) = 2 ^ k := by
          rw [mul_comm, ← Nat.pow_succ]
          congr 1
          omega
        have hT : 2 ^ k * 1 = 2 ^ k := Nat.mul_one _
        have hIdx : 2 * (2 ^ k * 1) = 2 * 2 ^ k := congrArg (2 * ·) hT
        have hDeg : 2 * (2 ^ k * 1) + (d.N - 1) = 2 * 2 ^ k + (d.N - 1) :=
          congrArg (· + (d.N - 1)) hIdx
        have hB : 2 * (2 ^ k + 2 ^ (k - 1)) = 2 * 2 ^ k + (d.N - 1) := by
          calc
            2 * (2 ^ k + 2 ^ (k - 1))
                = 2 * 2 ^ k + 2 * 2 ^ (k - 1) := by ring
            _ = 2 * 2 ^ k + 2 ^ k := by rw [hP2]
            _ = 2 * 2 ^ k + (d.N - 1) := by rw [hN1]
        have hGoalBase :
            2 * (2 ^ k * 1 + 2 ^ (k - 1)) = 2 * (2 ^ k * 1) + (d.N - 1) := by
          calc
            2 * (2 ^ k * 1 + 2 ^ (k - 1))
                = 2 * (2 ^ k * 1) + 2 * 2 ^ (k - 1) := by ring
            _ = 2 * (2 ^ k * 1) + 2 ^ k := by rw [hP2]
            _ = 2 * (2 ^ k * 1) + (d.N - 1) := by rw [hN1]
        -- Transport `BaseValue` to the index `2 * (2^k * 1)`.
        have hval := val_cohomologyCast (op := op) (X := CP.space) hIdx
          (cupPowEven CP.y (2 ^ k * 1))
        rw [cupPowEven_cast CP.y hT] at hval
        rw [hBase CP hCP] at hval
        have hX : op.val (2 * (2 ^ k * 1)) (cupPowEven CP.y (2 ^ k * 1)) =
            cohomologyCast (hB.trans hDeg.symm)
              (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1))) := by
          calc
            op.val (2 * (2 ^ k * 1)) (cupPowEven CP.y (2 ^ k * 1))
                = cohomologyCast hDeg.symm
                    (cohomologyCast hDeg
                      (op.val (2 * (2 ^ k * 1)) (cupPowEven CP.y (2 ^ k * 1)))) :=
                  (cohomologyCast_inv' hDeg _).symm
            _ = cohomologyCast hDeg.symm
                  (cohomologyCast hB (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1)))) := by
                  rw [hval]
            _ = cohomologyCast (hB.trans hDeg.symm)
                  (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1))) := by
                  rw [cohomologyCast_trans]
        -- Relate the exponent `2^k * 1 + 2^(k-1)` to `2^k + 2^(k-1)`.
        have hshift : 2 ^ k * 1 + 2 ^ (k - 1) = 2 ^ k + 2 ^ (k - 1) := by
          rw [Nat.mul_one]
        have hR : cohomologyCast hGoalBase
              (cupPowEven CP.y (2 ^ k * 1 + 2 ^ (k - 1))) =
            cohomologyCast (hB.trans hDeg.symm)
              (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1))) := by
          have hs : 2 * (2 ^ k * 1 + 2 ^ (k - 1))
              = 2 * (2 ^ k + 2 ^ (k - 1)) := congrArg (2 * ·) hshift
          have hy : cupPowEven CP.y (2 ^ k * 1 + 2 ^ (k - 1)) =
              cohomologyCast hs.symm (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1))) := by
            calc
              cupPowEven CP.y (2 ^ k * 1 + 2 ^ (k - 1))
                  = cohomologyCast hs.symm
                      (cohomologyCast hs
                        (cupPowEven CP.y (2 ^ k * 1 + 2 ^ (k - 1)))) :=
                    (cohomologyCast_inv' hs _).symm
              _ = cohomologyCast hs.symm
                    (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1))) := by
                    rw [cupPowEven_cast CP.y hshift]
          rw [hy, cohomologyCast_trans]
        change op.val (2 * (2 ^ k * 1)) (cupPowEven CP.y (2 ^ k * 1)) =
          cohomologyCast hGoalBase
            ((1 : ZMod 2) • cupPowEven CP.y (2 ^ k * 1 + 2 ^ (k - 1)))
        rw [one_smul, hX, hR]
      · -- `t ≥ 1`: apply the Cartan formula at `t` and the induction hypothesis.
        -- Arithmetic facts on the degrees.
        have hN1 : d.N - 1 = 2 ^ k := by rw [d.hNk]; simp
        have hP2 : 2 * 2 ^ (k - 1) = 2 ^ k := by
          rw [mul_comm, ← Nat.pow_succ]
          congr 1
          omega
        have hD1 : 2 * (2 ^ k * t + 2 ^ (k - 1)) = 2 * (2 ^ k * t) + (d.N - 1) := by
          calc
            2 * (2 ^ k * t + 2 ^ (k - 1))
                = 2 * (2 ^ k * t) + 2 * 2 ^ (k - 1) := by ring
            _ = 2 * (2 ^ k * t) + 2 ^ k := by rw [hP2]
            _ = 2 * (2 ^ k * t) + (d.N - 1) := by rw [hN1]
        have hD2 : 2 * (2 ^ k + 2 ^ (k - 1)) = 2 * 2 ^ k + (d.N - 1) := by
          calc
            2 * (2 ^ k + 2 ^ (k - 1))
                = 2 * 2 ^ k + 2 * 2 ^ (k - 1) := by ring
            _ = 2 * 2 ^ k + 2 ^ k := by rw [hP2]
            _ = 2 * 2 ^ k + (d.N - 1) := by rw [hN1]
        have hGoal : 2 * (2 ^ k * (t + 1) + 2 ^ (k - 1))
            = 2 * (2 ^ k * (t + 1)) + (d.N - 1) := by
          calc
            2 * (2 ^ k * (t + 1) + 2 ^ (k - 1))
                = 2 * (2 ^ k * (t + 1)) + 2 * 2 ^ (k - 1) := by ring
            _ = 2 * (2 ^ k * (t + 1)) + 2 ^ k := by rw [hP2]
            _ = 2 * (2 ^ k * (t + 1)) + (d.N - 1) := by rw [hN1]
        have hC1 : (2 * (2 ^ k * t) + (d.N - 1)) + 2 * 2 ^ k
            = 2 * (2 ^ k * (t + 1)) + (d.N - 1) := by
          rw [hN1]
          ring
        have hC2 : 2 * (2 ^ k * t) + (2 * 2 ^ k + (d.N - 1))
            = 2 * (2 ^ k * (t + 1)) + (d.N - 1) := by
          rw [hN1]
          ring
        -- Rewrite the goal with the Cartan-power formula.
        rw [hCartan CP hCP t htpos]
        -- The two summands of the Cartan formula.
        -- First summand.
        have hA : cohomologyCast hC1
            (cupProduct (2 * (2 ^ k * t) + (d.N - 1)) (2 * 2 ^ k)
              (op.val (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)))
              (cupPowEven CP.y (2 ^ k)))
            = cohomologyCast hGoal
                ((t : ZMod 2) • cupPowEven CP.y (2 ^ k * (t + 1) + 2 ^ (k - 1))) := by
          rw [ih htpos]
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
        -- Second summand.
        have hB : cohomologyCast hC2
            (cupProduct (2 * (2 ^ k * t)) (2 * 2 ^ k + (d.N - 1))
              (cupPowEven CP.y (2 ^ k * t))
              (op.val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))))
            = cohomologyCast hGoal
                (cupPowEven CP.y (2 ^ k * (t + 1) + 2 ^ (k - 1))) := by
          rw [hBase CP hCP]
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

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CartanInduction
