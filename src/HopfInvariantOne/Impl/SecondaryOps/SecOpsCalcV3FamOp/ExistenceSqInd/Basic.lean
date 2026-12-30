import HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSquaring
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamCycle.Basic

/-!
# Adams §4.5: induction on `k ≥ 3` from the squaring family to `BaseValue` and `CartanPow`

We prove `HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux.ExistenceStatement` from the Adams
squaring-family contract `HopfInvariantOne.Specs.SecOpsCalcV3FamOpSquaring.AdamsSquaringFamilyStatement`
(Adams 1960, §4.5).

A family `fam : AdamsSquaringFamily S α σ` provides, for every `k ≥ 3` and every standard
cycle `d : StdCycle S α k`, a particular stable secondary operation `Φ_{0,k} := fam.op k _ d`
together with the Cartan-power formula `CartanPow` (`fam.cartan`), the `k = 3` base value
`fam.base_k3`, and the §4.5 squaring relation
`Φ_{0,k+1}(y^{2^{k+1}}) = (Φ_{0,k}(y^{2^k}))^2` on every model of `ℂP^∞` (`fam.squaring_step`).

It therefore only remains to propagate the base value `BaseValue` from `k` to `k + 1`:

* `k = 3`: this is `fam.base_k3`;
* `k ↦ k + 1`: given `d₂ : StdCycle S α (k + 1)` with `k ≥ 3`, pick any standard cycle
  `d₁ : StdCycle S α k` (`stdCycleExists`, Adams §4.2). By the induction hypothesis
  `Φ_{0,k}(y^{2^k}) = y^{2^k + 2^{k-1}}` on `ℂP^∞`; the squaring relation then yields
  `Φ_{0,k+1}(y^{2^{k+1}}) = (y^{2^k + 2^{k-1}})^2 = y^{2(2^k + 2^{k-1})} = y^{2^{k+1} + 2^k}`,
  where the last step is the cup-power identity `y^a ⌣ y^b = y^{a+b}` (`cupPowEven_add`).

All degree bookkeeping is absorbed by `cohomologyCast`, whose value does not depend on the
chosen proof of the degree equality (definitional proof irrelevance).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ExistenceSqInd.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSquaring
open HopfInvariantOne.Impl.Cohomology.Main

/-! ### Transport lemmas for `cohomologyCast` -/

private lemma cohomologyCast_rfl {X : Type} [TopologicalSpace X] {n : ℕ}
    (x : SingCohomology X n) : cohomologyCast rfl x = x := rfl

private lemma cohomologyCast_self {X : Type} [TopologicalSpace X] {a : ℕ}
    (h : a = a) (x : SingCohomology X a) : cohomologyCast h x = x := by
  rw [show h = rfl from Subsingleton.elim h (rfl : a = a)]
  rfl

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (x : SingCohomology X a) :
    cohomologyCast h₂ (cohomologyCast h₁ x) = cohomologyCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

private lemma cohomologyCast_congr {X : Type} [TopologicalSpace X] {a b : ℕ}
    (h₁ h₂ : a = b) (x : SingCohomology X a) :
    cohomologyCast h₁ x = cohomologyCast h₂ x := by
  rw [Subsingleton.elim h₁ h₂]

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

/-- Two `cohomologyCast`s of the same iterated cup power agree as soon as the exponents
are equal. -/
private lemma cast_cupPowEven_congr {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) {a b m : ℕ} (hab : a = b)
    (h₁ : 2 * a = m) (h₂ : 2 * b = m) :
    cohomologyCast h₁ (cupPowEven y a) = cohomologyCast h₂ (cupPowEven y b) := by
  subst hab
  exact cohomologyCast_congr h₁ h₂ (cupPowEven y a)

/-! ### Propagating the base value along the squaring relation -/

/-- Adams 1960, §4.5: the squaring relation `Φ_{0,k+1}(y^{2^{k+1}}) = (Φ_{0,k}(y^{2^k}))^2`
propagates `BaseValue` from `k` to `k + 1`. -/
private theorem baseValueStep {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (fam : AdamsSquaringFamily S α σ)
    (k : ℕ) (hk3 : 3 ≤ k)
    (d₂ : StdCycle S α (k + 1))
    (d₁ : StdCycle S α k)
    (ih : BaseValue S α σ k hk3 d₁ (fam.op k hk3 d₁)) :
    BaseValue S α σ (k + 1) (by omega) d₂ (fam.op (k + 1) (by omega) d₂) := by
  intro CP hCP
  -- The squaring relation at `k`.
  have hstep := fam.squaring_step k hk3 d₁ d₂ CP hCP
  refine hstep.trans ?_
  -- The induction hypothesis at the chosen cycle `d₁`.
  have hbase := ih CP hCP
  -- The degree identity of the base value `BaseValue` at `d₁`.
  have hB : 2 * (2 ^ k + 2 ^ (k - 1)) = 2 * 2 ^ k + (d₁.N - 1) := by
    have h1 : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← Nat.pow_succ]; congr 1; omega
    rw [d₁.hNk]
    have h2 : 2 ^ k + 1 - 1 = 2 ^ k := by omega
    rw [h2]
    omega
  -- The cup-power identity `y^{2^k + 2^{k-1}} ⌣ y^{2^k + 2^{k-1}} = y^{2^{k+1} + 2^k}`.
  have hexp : (2 ^ k + 2 ^ (k - 1)) + (2 ^ k + 2 ^ (k - 1))
      = 2 ^ (k + 1) + 2 ^ (k + 1 - 1) := by
    have h1 : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← Nat.pow_succ]; congr 1; omega
    have h3 : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
    have h4 : k + 1 - 1 = k := by omega
    rw [h4]
    omega
  rw [hbase]
  rw [cupProduct_cohomologyCast_left (h := hB)]
  rw [cohomologyCast_trans]
  rw [cupProduct_cohomologyCast_right (h := hB)]
  rw [cohomologyCast_trans]
  rw [cupPowEven_add CP.y (2 ^ k + 2 ^ (k - 1)) (2 ^ k + 2 ^ (k - 1))]
  rw [cohomologyCast_trans]
  exact cast_cupPowEven_congr CP.y hexp _ _

/-- Adams 1960, §4.5: the base value holds for every `k ≥ 3` and every standard cycle,
by induction on `k` starting from `fam.base_k3`. -/
private theorem baseValueAll {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (fam : AdamsSquaringFamily S α σ)
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) :
    ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k),
      BaseValue S α σ k hk d (fam.op k hk d) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
      intro hk d₂
      by_cases hk3 : 3 ≤ k
      · obtain ⟨d₁⟩ :=
          HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamCycle.stdCycleExists
            S hS α hα k hk3
        exact baseValueStep fam k hk3 d₂ d₁ (ih hk3 d₁)
      · have hk2 : k = 2 := by omega
        subst hk2
        exact fam.base_k3 d₂

/-- Adams 1960, §4.5 (Theorems 4.4.1 and 4.5.1): existence of a squaring family implies
`ExistenceStatement`. -/
theorem squaringInduction
    (h : AdamsSquaringFamilyStatement) :
    ExistenceStatement := by
  intro S α σ hS hα hσ k hk d
  obtain ⟨fam⟩ := h S α σ hS hα hσ
  exact ⟨fam.op k hk d, baseValueAll fam hS hα k hk d, fam.cartan k hk d⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.ExistenceSqInd.Basic
