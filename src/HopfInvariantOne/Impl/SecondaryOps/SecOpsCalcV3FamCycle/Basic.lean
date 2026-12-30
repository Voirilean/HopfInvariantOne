import HopfInvariantOne.Specs.SecOpsCalcV3FamAux
import HopfInvariantOne.Impl.SteenrodMilnor.Main
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.Alg.Basic
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.Rel.Basic

/-!
# Adams §4.2: existence of the standard minimal cycle `z_{0,k}`

For every family `S` of Steenrod squares satisfying `SteenrodSquaresAxioms S`,
every compatible left action `α` satisfying `SteenrodActionProps S α`, and every
`k ≥ 3`, there exists a standard minimal cycle `d : StdCycle S α k` of internal
degree `N = 2^k + 1`, cutoff `J = k`, with top coefficient `z k = Sq^1`.

The proof reduces to mainline results:

* `Impl.SteenrodMilnor.Main.pairing_exists` provides a Milnor pairing `P`;
* `Impl.SecondaryOps.Chapter4V2.SecOps.Alg.algSyzygy` applied to `S, α, P, k`
  provides a syzygy datum `d : SyzygyData S α k` with `StandardCycles d`;
* `Impl.SecondaryOps.Chapter4V2.SecOps.Rel.relOf` gives `RelOf S α d`, hence
  `RelHolds` for every minimal cycle `d.Z p`;
* for the distinguished pair `p₀ = pair0k hk : PairIdx k` one has
  `pairDeg p₀ = 2^k + 1`, `p₀.1.2 = k` and `d.Z p₀ k = Sq^(2^0) = Sq^1` by
  `StandardCycles d`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamCycle

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.Chapter4V2SecOpsAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux

/-- Adams 1960, §4.2 (pp. 87–89) and §2.2: existence of a standard minimal cycle
`z_{0,k}` of internal degree `2^k + 1`, cut off at `J = k`, with top coefficient
`z k = Sq^1` (the cycle of the pair `(0, k)`), for every `k ≥ 3`. -/
theorem stdCycleExists (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (α : SteenrodAction S) (hα : SteenrodActionProps S α) (k : ℕ) (hk : 3 ≤ k) :
    Nonempty (StdCycle S α k) := by
  obtain ⟨P, hP⟩ := HopfInvariantOne.Impl.SteenrodMilnor.Main.pairing_exists
  obtain ⟨d, hstd, hnorm⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.Alg.algSyzygy S α P hP k hk
  have hrel : RelOf S α d :=
    HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.Rel.relOf S hS α hα d
  let p : PairIdx k := pair0k hk
  have hNk : pairDeg p = 2 ^ k + 1 := by
    simp only [pairDeg, p, pair0k, pow_zero]
    omega
  have hJk : p.1.2.val = k := rfl
  have hcut : ∀ r : ℕ, p.1.2.val < r → d.Z p r = 0 := d.hcut p
  have hstdp : d.Z p k = _root_.HopfInvariantOne.Specs.SteenrodAlgebra.sq 1 := by
    have h := hstd p
    simpa [p, pair0k] using h
  refine ⟨{
    z := d.Z p
    N := pairDeg p
    hN := d.hN p
    J := p.1.2.val
    hcut := hcut
    hz := d.hz p
    hrel := hrel p
    hNk := hNk
    hJk := hJk
    hstd := hstdp
  }⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamCycle
