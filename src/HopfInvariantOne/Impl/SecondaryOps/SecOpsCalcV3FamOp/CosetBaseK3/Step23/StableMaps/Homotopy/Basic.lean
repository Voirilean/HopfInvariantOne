import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableMapsSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Homotopy.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableMapsSplit

/-- Homotopy classification of maps `emSpace m → emSpace q` (`m, q ≥ 1`) by the pullback of
the fundamental class `ι_q`, obtained by restricting `emProdMapHomotopicOfCohom` along the
diagonal `x ↦ (x, x)`. -/
theorem emSpaceHomotopicOfCohomEq : EMSpaceHomotopicOfCohomEq := by
  intro ι m q hm hq g₁ g₂ hcohom
  have hprod_cohom :
      cohomologyMap (g₁.comp ContinuousMap.fst : C(emSpace m × emSpace m, emSpace q)) q (ι.ι q) =
        cohomologyMap (g₂.comp ContinuousMap.fst : C(emSpace m × emSpace m, emSpace q)) q (ι.ι q) := by
    rw [cohomologyMap_comp, cohomologyMap_comp, LinearMap.comp_apply, LinearMap.comp_apply, hcohom]
  obtain ⟨H⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.Basic.emProdMapHomotopicOfCohom
      ι m q hm hq (g₁.comp ContinuousMap.fst) (g₂.comp ContinuousMap.fst) hprod_cohom
  exact ⟨{
    toFun := fun p => H (p.1, (p.2, p.2))
    continuous_toFun := H.continuous.comp
      (continuous_fst.prod_mk (continuous_snd.prod_mk continuous_snd))
    map_zero_left := fun x => H.apply_zero (x, x)
    map_one_left := fun x => H.apply_one (x, x)
  }⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Homotopy.Basic
