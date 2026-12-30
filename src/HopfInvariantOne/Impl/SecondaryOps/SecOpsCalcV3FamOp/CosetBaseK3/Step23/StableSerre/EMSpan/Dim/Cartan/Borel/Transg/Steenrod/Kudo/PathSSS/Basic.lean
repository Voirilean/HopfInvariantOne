import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.FDGA.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.E2Page.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.RelTransg.Basic

/-!
# Assembly for `M10M_STEP23_EM16_KUDO_PATH_SSS`

Assembles `EMPathLoopSerreSSTransgressionChar` from the three independent sub-obligations:
- `FDGA.Basic.fdgaSerreSS` (`FDGASerreSSStatement`)
- `E2Page.Basic.emPathE2Page` (`EMPathE2PageStatement`)
- `RelTransg.Basic.emPathRelTransg` (`EMPathRelTransgStatement`)
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.Basic

open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimKudoPathSSSSplit

theorem emPathLoopSerreSSTransgressionChar : EMPathLoopSerreSSTransgressionChar := by
  intro n hn
  obtain ⟨A, w, hE2⟩ := E2Page.Basic.emPathE2Page n hn
  obtain ⟨ss, hSS⟩ := FDGA.Basic.fdgaSerreSS A (emSpace (n + 1)) (emSpace n) w
  obtain ⟨iF, hRel⟩ := RelTransg.Basic.emPathRelTransg n hn
  refine ⟨ss, GeomReal (emPathSimpSet n), inferInstance,
    geomRealMap (emPathProj n), emPathBasePt n, iF, ?_⟩
  intro q x
  exact (hSS q x).trans ((hE2 q x).trans (hRel q x))

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.Kudo.PathSSS.Basic
