import HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux

/-!
# Auxiliary contracts for the base case `k = 3` of Adams's Theorem 4.5.1

This file factors the base case `k = 3` of Adams (1960), §§3.3–3.6, 3.9, 4.2–4.5
(Theorems 3.6.1, 3.9.4, 4.4.1 and 4.5.1), namely the existence of a particular stable
secondary operation on a standard cycle of internal degree `N = 2^3 + 1 = 9` cut off at
`J = 3` with the Theorem 4.5.1 base value and the Cartan-power formula on `ℂP^∞`, into two
independent statements:

* `BaseExistsK3` — existence of a particular operation for some standard cycle together with
  `BaseValue` and `CartanPow` (Adams 1960, §§3.3–3.6, §3.9 and §4.5);
* `TransferK3` — independence of the choice of the standard cycle for `BaseValue` and
  `CartanPow` (Adams 1960, §4.2 p. 89, Theorems 3.6.2 and 3.7.2).

Their conjunction is exactly the target `baseValueExistsK3` of card
`M10M_SYS_VAL_FAMOP_EXIST_POW_K3`.
-/

namespace HopfInvariantOne.Specs.SecOpsCalcV3FamOpExistPowK3Aux

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpAux

/-- Adams 1960, §§3.3–3.6, §3.9, §4.5 (Theorems 3.6.1, 3.9.4, 4.4.1, 4.5.1), base case
`k = 3`: there exists a standard minimal cycle `d : StdCycle S α 3` of internal degree
`N = 2^3 + 1 = 9` cut off at `J = 3` which admits a particular stable secondary operation
`op : SecondaryOp S α σ d.z d.N d.hN d.J` satisfying the Theorem 4.5.1 base value and the
Cartan-power formula on every model of `ℂP^∞`. -/
def BaseExistsK3 : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∃ d : StdCycle S α 3,
      ∃ op : SecondaryOp S α σ d.z d.N d.hN d.J,
        BaseValue S α σ 3 (le_refl 3) d op ∧ CartanPow S α σ 3 (le_refl 3) d op

/-- Adams 1960, §4.2 p. 89 together with Theorems 3.6.2 and 3.7.2: independence of the
choice of the standard cycle `z_{0,3}` for the Theorem 4.5.1 base value and the
Cartan-power formula on `ℂP^∞`.  If one standard cycle `d₁ : StdCycle S α 3` carries a
particular operation satisfying `BaseValue` and `CartanPow`, then every standard cycle
`d₂ : StdCycle S α 3` carries such an operation. -/
def TransferK3 : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (d₁ d₂ : StdCycle S α 3),
      (∃ op₁ : SecondaryOp S α σ d₁.z d₁.N d₁.hN d₁.J,
        BaseValue S α σ 3 (le_refl 3) d₁ op₁ ∧ CartanPow S α σ 3 (le_refl 3) d₁ op₁) →
      ∃ op₂ : SecondaryOp S α σ d₂.z d₂.N d₂.hN d₂.J,
        BaseValue S α σ 3 (le_refl 3) d₂ op₂ ∧ CartanPow S α σ 3 (le_refl 3) d₂ op₂

end HopfInvariantOne.Specs.SecOpsCalcV3FamOpExistPowK3Aux
