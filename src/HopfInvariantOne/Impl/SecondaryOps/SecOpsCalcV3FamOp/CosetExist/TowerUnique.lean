import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Specs.SecOpsCosetExistSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullPin.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Skel.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.LoopAdj

/-!
# Tower-based lift uniqueness modulo indeterminacy for `StableAdditiveTower`

Uses `T.add_exists`, `emNullhomotopicOfZero`, and `homotopyFiber_lift_nullhomotopic` to prove
uniqueness modulo indeterminacy for lifts into `T.univ m hm` in all degrees `m ≥ 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExist.TowerUnique

open scoped Classical
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetExistSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullPin.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Skel.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.LoopAdj

noncomputable section

private lemma add_self_eq_zero_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  rw [← one_smul (ZMod 2) x, ← add_smul]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11, zero_smul]

private lemma sub_eq_add_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  rw [sub_eq_add_neg]
  congr 1
  exact neg_eq_iff_add_eq_zero.mpr (add_self_eq_zero_zmod2 y)

private lemma emNullhomotopicOfZero (S : SimpSet) (q : ℕ) (hq : 1 ≤ q)
    (ι_q : SingCohomology (emSpace q) q)
    (hι : geomRealUnitCohom (emSimpSet q) q ι_q = emFundSimpClass q)
    (h : C(GeomReal S, emSpace q))
    (hh : cohomologyMap h q ι_q = 0) :
    ContinuousMap.Homotopic h (ContinuousMap.const (GeomReal S) (emBasepoint q)) := by
  obtain ⟨h₁, hh₁_hom, hh₁_sk⟩ := (skelCompressAndExtendEM S q hq).1 h
  have hh₁_cohom : cohomologyMap h₁ q ι_q = 0 := by
    rcases hh₁_hom with ⟨H⟩
    rw [← HopfInvariantOne.Impl.Cohomology.Main.homotopy_invariance H q, hh]
  obtain ⟨h₂, hh₂_hom, hh₂_sk⟩ :=
    killDimQObstructionEM sphereNullhomotopicInEM S q hq ι_q hι h₁ hh₁_sk hh₁_cohom
  have hh₂_null : ContinuousMap.Homotopic h₂ (ContinuousMap.const (GeomReal S) (emBasepoint q)) :=
    (skelCompressAndExtendEM S q hq).2 h₂ hh₂_sk
  exact (hh₁_hom.trans hh₂_hom).trans hh₂_null

theorem tower_lift_unique {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α)
    {ι : EMFundClasses} {k : ℕ} {d : StdCycle S α k}
    (T : StableAdditiveTower S α σ ι d) (m : ℕ) (hm : 1 ≤ m)
    {Y : Type} [TopologicalSpace Y]
    (g₁ g₂ : C(Y, HomotopyFiber (T.univ m hm).kMap ((T.univ m hm).kMap (emBasepoint m))))
    (hproj : cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) =
      cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m)) :
    cohomologyMap g₁ (m + (d.N - 1)) (T.univ m hm).φ -
      cohomologyMap g₂ (m + (d.N - 1)) (T.univ m hm).φ ∈
      indeterminacy S α d.z d.N d.hN m := by
  obtain ⟨g₃, hg₃_base, hg₃_phi⟩ := T.add_exists m hm g₁ g₂
  have hg₃_zero : cohomologyMap ((homotopyFiberProj _ _).comp g₃) m (ι.ι m) = 0 := by
    rw [hg₃_base, hproj, add_self_eq_zero_zmod2]
  let g₃' := g₃.comp (geomRealCounit Y)
  have hg₃'_base : cohomologyMap ((homotopyFiberProj _ _).comp g₃') m (ι.ι m) = 0 := by
    have hassoc : (homotopyFiberProj _ _).comp g₃' =
        ((homotopyFiberProj _ _).comp g₃).comp (geomRealCounit Y) := by ext _; rfl
    rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply, hg₃_zero, map_zero]
  have hnull : ContinuousMap.Homotopic ((homotopyFiberProj _ _).comp g₃')
      (ContinuousMap.const (GeomReal (singSimpSet Y)) (emBasepoint m)) :=
    emNullhomotopicOfZero (singSimpSet Y) m hm (ι.ι m) (ι.hι m) _ hg₃'_base
  obtain ⟨l, hl⟩ := homotopyFiber_lift_nullhomotopic (T.univ m hm).kMap (emBasepoint m) g₃' hnull
  have hg₃'_indet : cohomologyMap g₃' (m + (d.N - 1)) (T.univ m hm).φ ∈
      indeterminacy S α d.z d.N d.hN m := by
    rcases hl with ⟨H⟩
    rw [HopfInvariantOne.Impl.Cohomology.Main.homotopy_invariance H (m + (d.N - 1)),
      cohomologyMap_comp, LinearMap.comp_apply, (T.univ m hm).hφ_fiber, map_sum]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [cohomologyMap_coefActLow hα l]
    exact Submodule.subset_span ⟨r.1, by
      have hr := Nat.lt_succ_iff.mp r.2
      have hJk := d.hJk
      have hpow : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have hNk := d.hNk
      omega,
      cohomologyMap l (m + 2 ^ r.1 - 1)
        (loopClass S σ ι m d.J hm ((T.univ m hm).kMap (emBasepoint m)) r), rfl⟩
  have hg₃_indet : cohomologyMap g₃ (m + (d.N - 1)) (T.univ m hm).φ ∈
      indeterminacy S α d.z d.N d.hN m := by
    apply mem_indet_of_counit hα
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
    exact hg₃'_indet
  have hsum : cohomologyMap g₁ (m + (d.N - 1)) (T.univ m hm).φ +
      cohomologyMap g₂ (m + (d.N - 1)) (T.univ m hm).φ ∈
      indeterminacy S α d.z d.N d.hN m := by
    have hdiff := Submodule.sub_mem _ hg₃_indet hg₃_phi
    simpa only [sub_sub_cancel] using hdiff
  rwa [sub_eq_add_zmod2]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExist.TowerUnique
