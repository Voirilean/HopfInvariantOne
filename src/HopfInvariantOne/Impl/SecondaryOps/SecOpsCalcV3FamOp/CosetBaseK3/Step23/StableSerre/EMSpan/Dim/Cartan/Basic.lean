import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Base.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Basic

/-!
# Reduction of `M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_SERRE_EMSPAN_DIM_CARTAN`

Proves `EMSimpCartanDimBound16` by induction on `n = 1, ..., 16`:
- Base case `n = 1`: `IsCartanPolyRing 1` from the completed card
  `M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EMSPAN_DIM_CARTAN_BASE`.
- Inductive step `n → n + 1`: combine `EMPathLoopSerreSS` (Serre spectral sequence of the
  contractible path-loop fibration of `emSpace (n + 1)`) and `BorelTransgressionPolyStep`
  (Borel's transgression theorem).
- Specialize `IsCartanPolyRing 16` at degree `32` and compose with `geomRealCohomIso` to
  obtain the desired `ℤ₂`-linear injection
  `SimpCohomology (emSimpSet 16) 32 →ₗ[ZMod 2] (CartanMonomial 16 32 → ZMod 2)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit

private theorem isCartanPolyRing_all : ∀ n : ℕ, 1 ≤ n → IsCartanPolyRing n
  | 0, hn => by omega
  | 1, _ =>
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Base.Basic.emSpace1CartanPoly
  | n + 2, _ =>
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Basic.borelTransgressionPolyStep
      (n + 1) (by omega)
      (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.SSS.Basic.emPathLoopSerreSS
        (n + 1) (by omega))
      (isCartanPolyRing_all (n + 1) (by omega))

theorem emSimpCartanDimBound16 : EMSimpCartanDimBound16 := by
  obtain ⟨g, hg⟩ := isCartanPolyRing_all 16 (by omega)
  let e_eval : (CartanMonomial 16 32 →₀ ZMod 2) ≃ₗ[ZMod 2] SingCohomology (emSpace 16) 32 :=
    LinearEquiv.ofBijective (evalCartanPoly g 32) (hg 32)
  let e_geom : SingCohomology (emSpace 16) 32 ≃ₗ[ZMod 2] SimpCohomology (emSimpSet 16) 32 :=
    LinearEquiv.ofBijective (geomRealUnitCohom (emSimpSet 16) 32)
      (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
        (emSimpSet 16) 32)
  let coeLin : (CartanMonomial 16 32 →₀ ZMod 2) →ₗ[ZMod 2] (CartanMonomial 16 32 → ZMod 2) :=
    { toFun := DFunLike.coe
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcoe : Function.Injective coeLin := DFunLike.coe_injective
  refine ⟨coeLin.comp (e_eval.symm.toLinearMap.comp e_geom.symm.toLinearMap), ?_⟩
  exact hcoe.comp (e_eval.symm.injective.comp e_geom.symm.injective)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Basic
