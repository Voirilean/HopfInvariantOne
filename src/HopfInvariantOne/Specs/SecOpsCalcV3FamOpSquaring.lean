import HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux

/-!
# Squaring-family contract for card `M10M_SYS_VAL_FAMOP_EXIST` (Adams §§3.3–3.6, 3.9, 4.4–4.5)

This file factors `HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux.ExistenceStatement` into:

* `AdamsSquaringFamily` — a family of particular stable secondary operations `Φ_{0,k}` (`k ≥ 3`)
  on standard cycles `d : StdCycle S α k` carrying:
  1. the Theorem 3.9.4 Cartan-power formula `CartanPow` on `ℂP^∞`,
  2. the `k = 3` base value `BaseValue` on `ℂP^∞` (Adams Theorem 4.4.1 / §4.5), and
  3. the Adams §4.5 squaring relation `Φ_{0,k+1}(y^{2^{k+1}}) = (Φ_{0,k}(y^{2^k}))^2` on `ℂP^∞`.
* `AdamsSquaringFamilyStatement` — existence of `AdamsSquaringFamily S α σ`.
-/

namespace HopfInvariantOne.Specs.SecOpsCalcV3FamOpSquaring

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux

/-- Adams (1960), §§3.3–3.6, 3.9, 4.4–4.5: a family of particular stable secondary operations
`Φ_{0,k}` (`k ≥ 3`) on standard cycles carrying the Theorem 3.9.4 Cartan-power formula, the
`k = 3` base value on `ℂP^∞`, and the §4.5 squaring relation
`Φ_{0,k+1}(y^{2^{k+1}}) = (Φ_{0,k}(y^{2^k}))^2` on every model of `ℂP^∞`. -/
structure AdamsSquaringFamily (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) : Type 1 where
  op : ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k),
      SecondaryOp S α σ d.z d.N d.hN d.J
  cartan : ∀ (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k),
      CartanPow S α σ k hk d (op k hk d)
  base_k3 : ∀ (d : StdCycle S α 3),
      BaseValue S α σ 3 (le_refl 3) d (op 3 (le_refl 3) d)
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

/-- Adams (1960), §§3.3–3.6, 3.9, 4.4–4.5: existence of a standard-cycle secondary operation
family satisfying `CartanPow`, `k = 3` `BaseValue`, and the §4.5 squaring relation on `ℂP^∞`. -/
def AdamsSquaringFamilyStatement : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    Nonempty (AdamsSquaringFamily S α σ)

end HopfInvariantOne.Specs.SecOpsCalcV3FamOpSquaring
