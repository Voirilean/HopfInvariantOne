import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiEMDeg4Split
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInj.Basic

/-!
# Serre–Freudenthal suspension injectivity for `K(ℤ₂, n)` in degree `n + 5` (`n ≥ 4`)

Proves `EMSpaceSuspDeg4Inj` by instantiating the mainline `EMSpaceFamily` on `emSpace`
together with `emSpaceSuspInj` (`q = n + 5 ≤ 2 * n + 1` for `n ≥ 4`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.SuspInj.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiEMDeg4Split

/-- Concrete `EMSpaceFamily` on `emSpace n = |emSimpSet n|`, assembled from the mainline
simplicial Eilenberg–MacLane model theorems. -/
private noncomputable def emSpaceModelFamily : EMSpaceFamily := by
  have h_iso :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
  have h_coho :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm
  have h_htpy :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic.emSpaceHomotopy
  have h_susp :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic.emSpaceSuspMap
  let ι_fn : ∀ n, SingCohomology (emSpace n) n :=
    fun n => (Equiv.ofBijective _ (h_iso (emSimpSet n) n)).symm (emFundSimpClass n)
  have h_ι : ∀ n, geomRealUnitCohom (emSimpSet n) n (ι_fn n) = emFundSimpClass n :=
    fun n => (Equiv.ofBijective _ (h_iso (emSimpSet n) n)).apply_symm_apply (emFundSimpClass n)
  exact {
    K := emSpace
    top := fun n => instTopologicalSpaceGeomReal (emSimpSet n)
    ι := ι_fn
    ι_ne_zero := fun n hn h0 => by
      have h1 : emFundSimpClass n = 0 := by
        rw [← h_ι n, h0, map_zero]
      exact (h_coho.1 n hn).1 h1
    h_n_span := fun n hn x => by
      rcases (h_coho.1 n hn).2 (geomRealUnitCohom (emSimpSet n) n x) with h0 | h1
      · left
        apply (h_iso (emSimpSet n) n).1
        rw [h0, map_zero]
      · right
        apply (h_iso (emSimpSet n) n).1
        rw [h1, h_ι n]
    rep := fun n hn {X} _ x => by
      obtain ⟨φ, hφ⟩ := h_coho.2 n hn x
      refine ⟨GeomReal (singSimpSet X), instTopologicalSpaceGeomReal (singSimpSet X),
        geomRealCounit X, geomRealMap φ, ?_, ?_⟩
      · intro q a b hab
        have ha := geomRealUnitCohom_counit X q a
        have hb := geomRealUnitCohom_counit X q b
        rw [← ha, ← hb, hab]
      · apply (h_iso (singSimpSet X) n).1
        rw [geomRealUnitCohom_counit, geomRealUnitCohom_natural, h_ι n, hφ]
    path_conn := h_htpy.1
    pi_vanish := h_htpy.2.1
    pi_n_iso := fun n hn => h_htpy.2.2 n hn (ι_fn n) (h_ι n)
    susp_map := fun n hn => h_susp n hn (ι_fn (n + 1)) (h_ι (n + 1))
  }

/-- Serre–Freudenthal suspension injectivity for `emSpace n` in degree `n + 5` (`n ≥ 4`). -/
theorem emSpaceSuspDeg4Inj : EMSpaceSuspDeg4Inj := by
  intro n hn
  obtain ⟨ε, hε⟩ := emSpaceModelFamily.susp_map n (by omega)
  exact ⟨ε,
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInj.Basic.emSpaceSuspInj
      emSpaceModelFamily n (by omega) ε hε (n + 5) (by omega)⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.SuspInj.Basic
