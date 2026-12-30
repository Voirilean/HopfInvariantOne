import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqV2Split
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic

/-!
# Low-degree cohomology vanishing on `E₈` (`1 ≤ q ≤ 7`)

Proves `Step23PsiE8LowVanish`: the universal two-stage Postnikov space
`E₈ = HomotopyFiber (u₂.univ 8 _).kMap ...` is `7`-connected (both the base `K(ℤ₂, 8)`
and the fiber `Ω(∏_{r=0}^2 K(ℤ₂, 8 + 2^r))` are `7`-connected), and therefore satisfies
`Subsingleton (SingCohomology E₈ q)` for all `1 ≤ q ≤ 7`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.E8Low.Basic

open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqV2Split
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic

theorem step23PsiE8LowVanish : Step23PsiE8LowVanish := by
  intro S α σ _ _ _ ι d₂ u₂
  dsimp only
  intro q hq1 hq7
  let U := u₂.univ 8 (by omega)
  have hB : IsNConnected 7 (emSpace 8) := isNConnected_emSpace 8 (by omega)
  have hK : IsNConnected 8 (∀ r : Fin (d₂.J + 1), emSpace (8 + 2 ^ r.1)) := by
    refine isNConnected_pi (fun r => ?_)
    have hpow : 1 ≤ 2 ^ r.1 := Nat.one_le_two_pow
    exact isNConnected_mono (by omega) (isNConnected_emSpace (8 + 2 ^ r.1) (by omega))
  have hE8 : IsNConnected 7 (HomotopyFiber U.kMap (U.kMap (emBasepoint 8))) :=
    isNConnected_homotopyFiber (n := 8) (by omega) hB hK U.kMap (emBasepoint 8)
  exact connectedCohomologyVanishing 7 _ hE8 q hq1 hq7

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.E8Low.Basic
