import HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.DegModTwo.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Pin.FundNonzero

/-!
# Entry Point for `M10M_SQFAM_COSET_CARTAN_LIFT_PIN`

Proves `sphereNullhomotopicInEM : SphereNullhomotopicInEM` by combining
`FundNonzero.sphereNullhomotopicInEM_of_degModTwo` with the mainline mod-2 degree dichotomy
`DegModTwo.Basic.emSpacePiNDegModTwo`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Pin.Basic

open HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit

theorem sphereNullhomotopicInEM : SphereNullhomotopicInEM :=
  FundNonzero.sphereNullhomotopicInEM_of_degModTwo
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.DegModTwo.Basic.emSpacePiNDegModTwo

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Pin.Basic
