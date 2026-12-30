import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpFiberActionSplit
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Skel.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNull.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpFiberActionSplit

theorem emNullhomotopicOfZero : EMNullhomotopicOfZero := by
  intro ι m hm S f hf
  obtain ⟨f', hhom, hskel⟩ :=
    (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Skel.Basic.skelCompressAndExtendEM
      S m hm).1 f
  have hf' : cohomologyMap f' m (ι.ι m) = 0 := by
    have hEq : cohomologyMap f m = cohomologyMap f' m :=
      Nonempty.elim hhom fun H =>
        HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance H m
    rw [← hEq]
    exact hf
  have hskel' : ∀ (d : ℕ) (_hd : d < m) (σ : S.obj d) (t : StdSimplex d),
      f' (Quot.mk (GeomRealRel S) ⟨⟨d, σ⟩, t⟩) = emBasepoint m := by
    intro d hd σ t
    exact hskel _ ⟨d, by omega, σ, t, rfl⟩
  exact hhom.trans
    (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNull.Basic.emNullOfSkelTriv
      S m hm (ι.ι m) (ι.hι m) f' hskel' hf')

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic
