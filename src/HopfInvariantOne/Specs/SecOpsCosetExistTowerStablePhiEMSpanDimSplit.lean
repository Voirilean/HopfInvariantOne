import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.ZMod.Basic
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanSplit

namespace HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-- One step of Cartan's generator-degree recursion for `H^*(K(ℤ₂, n); ℤ₂)`:
each generator of degree `d' ≥ 1` at stage `n` produces generators of degrees
`2^r * d' + 1` (`r ≥ 0`) at stage `n + 1`. -/
def cartanStep (g : ℕ → ℕ) (d : ℕ) : ℕ :=
  if d < 2 then 0
  else ∑ r ∈ Finset.range d, if 2 ^ r ∣ (d - 1) then g ((d - 1) / 2 ^ r) else 0

/-- Number of Cartan polynomial generators of `H^*(K(ℤ₂, n); ℤ₂)` in degree `d`. -/
def cartanGenCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, d => if d = 1 then 1 else 0
  | n + 2, d => cartanStep (cartanGenCount (n + 1)) d

/-- Monomials of total weighted degree `k` on the Cartan generators of `K(ℤ₂, n)`. -/
abbrev CartanMonomial (n k : ℕ) : Type :=
  { m : ((Σ d : ℕ, Fin (cartanGenCount n d)) →₀ ℕ) //
      m.sum (fun x e => e * x.1) = k }

/-- Child 1 (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EMSPAN_DIM_COMB`):
at the Serre threshold `(n, k) = (q + 1, 2 * q + 1)` (`1 ≤ q`), the Cartan monomials
are in bijection with `AdmissibleSeq q`. -/
def CartanThresholdMonomialEquiv : Prop :=
  ∀ q : ℕ, 1 ≤ q →
    Nonempty (CartanMonomial (q + 1) (2 * q + 1) ≃ AdmissibleSeq q)

/-- Child 2 (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EMSPAN_DIM_CARTAN`):
Cartan–Serre simplicial cohomology dimension upper bound for `emSimpSet n` (`1 ≤ n`) in all degrees `k`. -/
def EMSimpCartanDimBound : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
    ∃ f : SimpCohomology (emSimpSet n) k →ₗ[ZMod 2] (CartanMonomial n k → ZMod 2),
      Function.Injective f

end HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
