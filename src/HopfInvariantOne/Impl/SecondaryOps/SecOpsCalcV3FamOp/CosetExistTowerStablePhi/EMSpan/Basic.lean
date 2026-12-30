import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInj.Basic
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.Basic
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType

/-!
# Reduction of `StableEMSpan` to `StableEMActInjective` and `StableEMThresholdDimBound`

Proves `StableEMSpan` (`H^{m+q}(K(ℤ₂, m); ℤ₂) = A_q · ι_m` for `1 ≤ q`, `q + 2 ≤ m`) by:
1. Iterating Serre–Freudenthal suspension injectivity (`emSpaceSuspInj` + `suspCohomMap_bijective`)
   to build an injective `ℤ₂`-linear map `H^{m+q}(K(ℤ₂, m)) → H^{2q+1}(K(ℤ₂, q+1))`.
2. Composing with `StableEMThresholdDimBound` to obtain an injective linear map
   `inj : H^{m+q}(K(ℤ₂, m)) →ₗ[ℤ₂] A_q`.
3. Composing `inj` with the injective Steenrod action map `actLin : A_q →ₗ[ℤ₂] H^{m+q}(K(ℤ₂, m))`
   from `StableEMActInjective` to obtain an injective endomorphism of the finite-dimensional
   `ℤ₂`-vector space `A_q`, which is therefore surjective; injectivity of `inj` then yields
   surjectivity of `actLin`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanSplit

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

/-- One-step Serre–Freudenthal suspension descent from `emSpace (n + 1)` to `emSpace n` in
cohomological degree `n + 1 + q` (`1 ≤ q`, `q + 1 ≤ n`). -/
private lemma emSpaceStepInj (q n : ℕ) (hq : 1 ≤ q) (hn : q + 1 ≤ n) :
    ∃ f : SingCohomology (emSpace (n + 1)) (n + 1 + q) →ₗ[ZMod 2]
        SingCohomology (emSpace n) (n + q),
      Function.Injective f := by
  obtain ⟨ε, hε⟩ := emSpaceModelFamily.susp_map n (by omega)
  let ε' : C(Suspension (emSpace n), emSpace (n + 1)) := ε
  have hinj_ε : Function.Injective (cohomologyMap ε' (n + 1 + q)) :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInj.Basic.emSpaceSuspInj
      emSpaceModelFamily n (by omega) ε hε (n + 1 + q) (by omega)
  let eSusp : SingCohomology (emSpace n) (n + q) ≃ₗ[ZMod 2]
      SingCohomology (Suspension (emSpace n)) (n + q + 1) :=
    LinearEquiv.ofBijective
      (HopfInvariantOne.Impl.SteenrodSquares.Adem.suspCohomMap (X := emSpace n) (n + q))
      (HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.suspCohomMap_bijective (n + q) (by omega))
  let eCast : SingCohomology (Suspension (emSpace n)) (n + 1 + q) ≃ₗ[ZMod 2]
      SingCohomology (Suspension (emSpace n)) (n + q + 1) :=
    cohomologyCast (by omega)
  refine ⟨eSusp.symm.toLinearMap.comp (eCast.toLinearMap.comp (cohomologyMap ε' (n + 1 + q))), ?_⟩
  exact eSusp.symm.injective.comp (eCast.injective.comp hinj_ε)

/-- Iterated suspension descent from `emSpace (q + 1 + k)` to `emSpace (q + 1)`. -/
private lemma emSpaceDropInj (q : ℕ) (hq : 1 ≤ q) :
    ∀ k : ℕ,
      ∃ f : SingCohomology (emSpace (q + 1 + k)) (q + 1 + k + q) →ₗ[ZMod 2]
          SingCohomology (emSpace (q + 1)) (2 * q + 1),
        Function.Injective f
  | 0 =>
    ⟨(cohomologyCast (by omega : q + 1 + 0 + q = 2 * q + 1)).toLinearMap,
      (cohomologyCast _).injective⟩
  | k + 1 => by
    obtain ⟨fprev, hfprev⟩ := emSpaceDropInj q hq k
    obtain ⟨fstep, hfstep⟩ := emSpaceStepInj q (q + 1 + k) hq (by omega)
    exact ⟨fprev.comp fstep, hfprev.comp hfstep⟩

/-- The Steenrod action `a ↦ α.act q a m x` is `ℤ₂`-linear in `a ∈ A_q`. -/
private noncomputable def actLinearMap (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (hα : SteenrodActionProps S α) {X : Type} [TopologicalSpace X]
    (q m : ℕ) (x : SingCohomology X m) :
    ↥(steenrodDegreePiece q) →ₗ[ZMod 2] SingCohomology X (m + q) where
  toFun a := α.act q a m x
  map_add' a b := hα.act_add q a b m x
  map_smul' r a := by
    have h0 : α.act q 0 m x = 0 := by
      have h := hα.act_add q 0 0 m x
      rw [add_zero] at h
      exact add_left_eq_self.mp h.symm
    have hr : r = 0 ∨ r = 1 := by
      have hlt := r.val_lt
      rcases (by omega : r.val = 0 ∨ r.val = 1) with hz | ho
      · left; exact Fin.ext hz
      · right; exact Fin.ext ho
    rcases hr with rfl | rfl
    · simp [h0]
    · simp

theorem stableEMSpan : StableEMSpan := by
  intro S α hS hα ι q m hq hm b
  obtain ⟨k, rfl⟩ : ∃ k, m = q + 1 + k := ⟨m - (q + 1), by omega⟩
  obtain ⟨fdrop, hfdrop⟩ := emSpaceDropInj q hq k
  obtain ⟨fdim, hfdim⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Basic.stableEMThresholdDimBound
      q hq
  let inj : SingCohomology (emSpace (q + 1 + k)) (q + 1 + k + q) →ₗ[ZMod 2]
      ↥(steenrodDegreePiece q) := fdim.comp fdrop
  have hinj : Function.Injective inj := hfdim.comp hfdrop
  let actLin : ↥(steenrodDegreePiece q) →ₗ[ZMod 2]
      SingCohomology (emSpace (q + 1 + k)) (q + 1 + k + q) :=
    actLinearMap S α hα q (q + 1 + k) (ι.ι (q + 1 + k))
  have hact_inj : Function.Injective actLin :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.Basic.stableEMActInjective
      S α hS hα ι q (q + 1 + k) hq hm
  haveI : Module.Finite (ZMod 2) (steenrodDegreePiece q) :=
    HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType.steenrodDegreePiece_finite q
  have hcomp_surj : Function.Surjective (inj.comp actLin) :=
    LinearMap.injective_iff_surjective.mp (hinj.comp hact_inj)
  obtain ⟨a, ha⟩ := hcomp_surj (inj b)
  exact ⟨a, (hinj ha).symm⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Basic
