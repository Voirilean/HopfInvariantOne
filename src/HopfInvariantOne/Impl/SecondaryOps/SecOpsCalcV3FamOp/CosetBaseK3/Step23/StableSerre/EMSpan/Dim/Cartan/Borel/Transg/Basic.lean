import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimTransgSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.BinPow.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimTransgSplit

private lemma cartanGenCount_zero (n : ℕ) : cartanGenCount n 0 = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ k => simp [cartanGenCount, cartanStep]

theorem emPathLoopSimpleTransgressive : EMPathLoopSimpleTransgressive := by
  intro n hn hF
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨ss, u, hu_poly, hu_transg⟩ :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Basic.emPathLoopTransgressivePoly
        (m + 1) hn hF
    obtain ⟨g, hg_simple, hg_pow⟩ :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.BinPow.Basic.polyToBinarySimpleSystem
        (cartanGenCount (m + 1)) (cartanGenCount_zero (m + 1)) u hu_poly
    refine ⟨ss, g, hg_simple, ?_⟩
    intro d i
    obtain ⟨r, d', hdeg, j, hgi⟩ := hg_pow d i
    subst hdeg
    rw [hgi]
    simpa [cohomologyCast] using hu_transg d' j r

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Basic
