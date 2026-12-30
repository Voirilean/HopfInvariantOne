import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqFamSplit

/-!
# Split contracts for `M10M_SQFAM_CANONICAL_EXIST`

Separates the two purely algebraic / cohomology-ring components of `CanonicalAdamsSquaringFamilyExists`
from the core topological construction of coset-additive secondary operations (Adams 1960, §§3.3–3.6,
3.9, 4.4–4.5):

1. `CPDomainAndIndetBot`: on every model of `ℂP^∞`, `y^{2^k t}` lies in `InDomain S d.J` and
   `indeterminacy S α d.z d.N d.hN (2 * (2^k * t)) = ⊥` for all `k ≥ 3`, `d : StdCycle S α k`,
   and `t ≥ 1`.
2. `CosetSecondaryOpLift`: every coset-additive `CosetSecondaryOp` lifts over `ZMod 2` to a
   strictly additive `SecondaryOp` agreeing with it modulo `indeterminacy` on `InDomain`.
3. `CosetAdamsSquaringFamilyExists`: existence of a canonical model `(S, α, σ)` carrying a
   `CosetAdamsSquaringFamily`.
-/

namespace HopfInvariantOne.Specs.SecOpsCanonicalModel

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux

/-- A coset-additive stable secondary cohomology operation (Adams 1960, §3.6, Axioms 1–5):
identical to `SecondaryOp`, except that additivity is only required modulo `indeterminacy`. -/
structure CosetSecondaryOp (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (z : ℕ →₀ SteenrodAlgebra) (N : ℕ)
    (hN : FreeHomogDeg z N) (J : ℕ) where
  val : ∀ {X : Type} [TopologicalSpace X] (m : ℕ),
      SingCohomology X m → SingCohomology X (m + (N - 1))
  additive_mod : ∀ {X : Type} [TopologicalSpace X] (m : ℕ) (u v : SingCohomology X m),
      InDomain S J m u → InDomain S J m v →
      val m (u + v) - (val m u + val m v) ∈ indeterminacy S α z N hN m
  natural : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (f : C(X, Y)) (m : ℕ) (u : SingCohomology Y m), InDomain S J m u →
      val m (cohomologyMap f m u) - cohomologyMap f (m + (N - 1)) (val m u) ∈
        indeterminacy S α z N hN m
  stable : ∀ {X : Type} [TopologicalSpace X] (m : ℕ) (hm : 1 ≤ m)
      (u : SingCohomology X m), InDomain S J m u →
      cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
          (σ.susp (m + (N - 1)) (by omega) (val m u)) -
        val (m + 1) (σ.susp m hm u) ∈ indeterminacy S α z N hN (m + 1)
  peterson_stein : ∀ {X : Type} [TopologicalSpace X] (A : Set X) (m : ℕ)
      (u : SingCohomology X m), InDomain S J m u →
      cohomologyMap (subtypeIncl A) m u = 0 →
      cohomologyMap (subtypeIncl A) (m + (N - 1)) (val m u) ∈
        indeterminacy S α z N hN m

/-- Base value on `ℂP^∞` for a `CosetSecondaryOp`. -/
def CosetBaseValue (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (k : ℕ) (_hk : 3 ≤ k)
    (d : StdCycle S α k) (op : CosetSecondaryOp S α σ d.z d.N d.hN d.J) : Prop :=
  ∀ (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
    op.val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) =
      cohomologyCast (by
        have h1 : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← Nat.pow_succ]; congr 1; omega
        rw [d.hNk]
        have h2 : 2 ^ k + 1 - 1 = 2 ^ k := by omega
        rw [h2]
        omega) (cupPowEven CP.y (2 ^ k + 2 ^ (k - 1)))

/-- Cartan-power formula on `ℂP^∞` for a `CosetSecondaryOp`. -/
def CosetCartanPow (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (k : ℕ) (_hk : 3 ≤ k)
    (d : StdCycle S α k) (op : CosetSecondaryOp S α σ d.z d.N d.hN d.J) : Prop :=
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

/-- Coset-additive analogue of `AdamsSquaringFamily`. -/
structure CosetAdamsSquaringFamily (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) : Type 1 where
  op : ∀ (k : ℕ) (_hk : 3 ≤ k) (d : StdCycle S α k),
      CosetSecondaryOp S α σ d.z d.N d.hN d.J
  cartan : ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k),
      CosetCartanPow S α σ k hk d (op k hk d)
  base_k3 : ∀ (d : StdCycle S α 3),
      CosetBaseValue S α σ 3 (le_refl 3) d (op 3 (le_refl 3) d)
  squaring_step : ∀ (k : ℕ) (hk : 3 ≤ k)
      (d₁ : StdCycle S α k) (d₂ : StdCycle S α (k + 1))
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      (op (k + 1) (by omega) d₂).val (2 * 2 ^ (k + 1)) (cupPowEven CP.y (2 ^ (k + 1))) =
        cohomologyCast
          (by
            have h1 : d₁.N - 1 = 2 ^ k := by rw [d₁.hNk]; simp
            have h2 : d₂.N - 1 = 2 ^ (k + 1) := by rw [d₂.hNk]; simp
            rw [h1, h2, Nat.pow_succ]
            ring)
          (cupProduct (2 * 2 ^ k + (d₁.N - 1)) (2 * 2 ^ k + (d₁.N - 1))
            ((op k hk d₁).val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)))
            ((op k hk d₁).val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))))

/-- Domain membership and vanishing indeterminacy on `ℂP^∞` at degrees `2 * (2^k * t)`. -/
def CPDomainAndIndetBot : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α →
    ∀ (k : ℕ) (_hk : 3 ≤ k) (d : StdCycle S α k)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      ∀ (t : ℕ), 1 ≤ t →
        InDomain S d.J (2 * (2 ^ k * t)) (cupPowEven CP.y (2 ^ k * t)) ∧
        indeterminacy S α d.z d.N d.hN (X := CP.space) (2 * (2 ^ k * t)) = ⊥

/-- Strict `ZMod 2`-linear lift of any coset-additive secondary operation. -/
def CosetSecondaryOpLift : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) (J : ℕ)
      (op₀ : CosetSecondaryOp S α σ z N hN J),
      ∃ op : SecondaryOp S α σ z N hN J,
        ∀ {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m),
          InDomain S J m u →
          op.val m u - op₀.val m u ∈ indeterminacy S α z N hN m

/-- Existence of a canonical model `(S, α, σ)` carrying a `CosetAdamsSquaringFamily`. -/
def CosetAdamsSquaringFamilyExists : Prop :=
  ∃ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S ∧ SteenrodActionProps S α ∧ SuspensionPropsV3 S σ ∧
    Nonempty (CosetAdamsSquaringFamily S α σ)

end HopfInvariantOne.Specs.SecOpsCanonicalModel
