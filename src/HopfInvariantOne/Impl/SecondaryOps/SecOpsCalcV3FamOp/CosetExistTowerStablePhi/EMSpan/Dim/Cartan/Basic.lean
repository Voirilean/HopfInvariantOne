import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Base.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Step.Basic

/-!
# Reduction for `M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EMSPAN_DIM_CARTAN`

Combines the base case `n = 1` (`Base.Basic.emSpace1CartanPoly`) and the Borel transgression
inductive step (`Step.Basic.emSpaceCartanPolyStep`) to obtain `IsCartanPolyRing n` for all
`n ≥ 1`, then transfers the resulting polynomial basis along `geomRealCohomIso` to produce
an injective `ℤ₂`-linear map `SimpCohomology (emSimpSet n) k →ₗ[ZMod 2] (CartanMonomial n k → ZMod 2)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit

private theorem isCartanPolyRing_all (n : ℕ) (hn : 1 ≤ n) : IsCartanPolyRing n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact Base.Basic.emSpace1CartanPoly
    | succ m' =>
      exact Step.Basic.emSpaceCartanPolyStep (m' + 1) (Nat.succ_pos m') (ih (Nat.succ_pos m'))

theorem emSimpCartanDimBound : EMSimpCartanDimBound := by
  intro n hn k
  obtain ⟨g, hbij⟩ := isCartanPolyRing_all n hn
  let e1 : SingCohomology (emSpace n) k ≃ₗ[ZMod 2] SimpCohomology (emSimpSet n) k :=
    LinearEquiv.ofBijective (geomRealUnitCohom (emSimpSet n) k)
      (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
        (emSimpSet n) k)
  let e2 : (CartanMonomial n k →₀ ZMod 2) ≃ₗ[ZMod 2] SingCohomology (emSpace n) k :=
    LinearEquiv.ofBijective (evalCartanPoly g k) (hbij k)
  let toFunLin : (CartanMonomial n k →₀ ZMod 2) →ₗ[ZMod 2] (CartanMonomial n k → ZMod 2) :=
    { toFun := fun c => (c : CartanMonomial n k → ZMod 2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨toFunLin.comp (e2.symm.toLinearMap.comp e1.symm.toLinearMap), ?_⟩
  intro x y hxy
  have h1 : e2.symm (e1.symm x) = e2.symm (e1.symm y) := by
    ext m
    exact congrFun hxy m
  exact e1.symm.injective (e2.symm.injective h1)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Basic
