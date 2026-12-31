import HopfInvariantOne.Specs.SecOpsSysValSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLift.CoordLift
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftSkel.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNull.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullPin.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.LoopAdj
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenTower

/-!
# CW-Approximation Lifting and Tower-Based Lift Uniqueness for Arbitrary Minimal Cycles

Generalizes `CosetExistLift.Basic.homotopyFiberLift` and `CosetExist.TowerUnique.tower_lift_unique`
to `prodSqMap sqMap m hm J` and `GenStableAdditiveTower`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenLift

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsSysValSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.HomotopyInvariance
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLift.CoordLift
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftSkel.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNull.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullPin.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenTower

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

/-- CW-approximation lifting into `HomotopyFiber (prodSqMap sqMap m hm J)` for any `u ∈ InDomain`. -/
theorem genHomotopyFiberLift {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    (ι : EMFundClasses)
    (sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r)))
    (hsqMap : ∀ (m : ℕ) (hm : 1 ≤ m) (r : ℕ),
      cohomologyMap (sqMap m hm r) (m + 2 ^ r) (ι.ι (m + 2 ^ r)) = S.sq (2 ^ r) m (ι.ι m))
    (J m : ℕ) (hm : 1 ≤ m) {X : Type} [TopologicalSpace X] (u : SingCohomology X m)
    (hu : InDomain S J m u) :
    ∃ g : C(GeomReal (singSimpSet X),
        HomotopyFiber (prodSqMap sqMap m hm J) ((prodSqMap sqMap m hm J) (emBasepoint m))),
      cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m) =
        cohomologyMap (geomRealCounit X) m u := by
  obtain ⟨φ, hφ⟩ := rep_on_cwApprox ι m hm u
  let f : C(GeomReal (singSimpSet X), emSpace m) := geomRealMap φ
  let kMap := prodSqMap sqMap m hm J
  have hnull : ∀ r : Fin (J + 1),
      ContinuousMap.Homotopic ((emProdProj m J r).comp (kMap.comp f))
        (ContinuousMap.const (GeomReal (singSimpSet X)) (emBasepoint (m + 2 ^ r.1))) := by
    intro r
    have hq : 1 ≤ m + 2 ^ r.1 := by have := Nat.two_pow_pos r.1; omega
    let hr := (emProdProj m J r).comp (kMap.comp f)
    have hzero : cohomologyMap hr (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) = 0 := by
      have hassoc : hr = (sqMap m hm r.1).comp f := by ext _; rfl
      rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply, hsqMap m hm r.1, ← hS.natural, hφ,
        hS.natural, hu r.1 (Nat.lt_succ_iff.mp r.2), map_zero]
    obtain ⟨h', hhom, hskel⟩ := emSkelCollapse (singSimpSet X) (m + 2 ^ r.1) hq hr
    obtain ⟨H⟩ := hhom
    have hzero' : cohomologyMap h' (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) = 0 := by
      have heq := congrArg (fun L => L (ι.ι (m + 2 ^ r.1)))
        (bundle.homotopy_invariance H (m + 2 ^ r.1))
      exact heq.symm.trans hzero
    exact ContinuousMap.Homotopic.trans ⟨H⟩
      (emNullOfSkelTriv (singSimpSet X) (m + 2 ^ r.1) hq (ι.ι (m + 2 ^ r.1))
        (ι.hι (m + 2 ^ r.1)) h' hskel hzero')
  have hrev : ∀ r : Fin (J + 1),
      ContinuousMap.Homotopic (ContinuousMap.const (GeomReal (singSimpSet X)) (kMap (emBasepoint m) r))
        ((emProdProj m J r).comp (kMap.comp f)) := by
    intro r
    haveI : PathConnectedSpace (emSpace (m + 2 ^ r.1)) :=
      emSpacePathConn (m + 2 ^ r.1) (by have := Nat.two_pow_pos r.1; omega)
    exact (const_homotopic_const (kMap (emBasepoint m) r) (emBasepoint (m + 2 ^ r.1))).trans
      (hnull r).symm
  let Hr : ∀ r : Fin (J + 1),
      ContinuousMap.Homotopy
        (ContinuousMap.const (GeomReal (singSimpSet X)) (kMap (emBasepoint m) r))
        ((emProdProj m J r).comp (kMap.comp f)) := fun r => Classical.choice (hrev r)
  let H : C(GeomReal (singSimpSet X) × unitInterval,
      ∀ r : Fin (J + 1), emSpace (m + 2 ^ r.1)) := {
    toFun := fun p r => Hr r (p.2, p.1)
    continuous_toFun := continuous_pi fun r =>
      (Hr r).continuous.comp (continuous_snd.prod_mk continuous_fst) }
  let pathOf := H.curry
  refine ⟨{
    toFun := fun y => ⟨(f y, pathOf y),
      funext fun r => (Hr r).map_zero_left y,
      funext fun r => (Hr r).map_one_left y⟩
    continuous_toFun := (f.continuous.prod_mk pathOf.continuous).subtype_mk _ }, ?_⟩
  have hproj : (homotopyFiberProj kMap (kMap (emBasepoint m))).comp
      { toFun := fun y => ⟨(f y, pathOf y),
          funext fun r => (Hr r).map_zero_left y,
          funext fun r => (Hr r).map_one_left y⟩
        continuous_toFun := (f.continuous.prod_mk pathOf.continuous).subtype_mk _ } = f := by
    ext _; rfl
  rw [hproj]; exact hφ

/-- Lift uniqueness modulo indeterminacy for `GenStableAdditiveTower` in all degrees `m ≥ 1`. -/
theorem genTowerLiftUnique {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) {ι : EMFundClasses}
    {sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r))}
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N} {J : ℕ}
    (T : GenStableAdditiveTower S α σ ι sqMap z N hN J) (m : ℕ) (hm : 1 ≤ m)
    {Y : Type} [TopologicalSpace Y]
    (g₁ g₂ : C(Y, HomotopyFiber (prodSqMap sqMap m hm J)
      ((prodSqMap sqMap m hm J) (emBasepoint m))))
    (hproj : cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) =
      cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m)) :
    cohomologyMap g₁ (m + (N - 1)) (T.univ m hm).φ -
      cohomologyMap g₂ (m + (N - 1)) (T.univ m hm).φ ∈
      indeterminacy S α z N hN m := by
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
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic.emNullhomotopicOfZero
      ι m hm (singSimpSet Y) _ hg₃'_base
  obtain ⟨l, hl⟩ := HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWExt.LoopAdj.homotopyFiber_lift_nullhomotopic (prodSqMap sqMap m hm J) (emBasepoint m) g₃' hnull
  have hg₃'_indet : cohomologyMap g₃' (m + (N - 1)) (T.univ m hm).φ ∈
      indeterminacy S α z N hN m := by
    rcases hl with ⟨H⟩
    rw [HopfInvariantOne.Impl.Cohomology.Main.homotopy_invariance H (m + (N - 1)),
      cohomologyMap_comp, LinearMap.comp_apply, (T.univ m hm).hφ_fiber, map_sum]
    refine Submodule.sum_mem _ fun r _ => ?_
    by_cases hr : 2 ^ r.1 ≤ N
    · rw [dif_pos hr, cohomologyMap_coefActLow hα l]
      exact Submodule.subset_span ⟨r.1, hr, _, rfl⟩
    · rw [dif_neg hr, map_zero]
      exact Submodule.zero_mem _
  have hg₃_indet : cohomologyMap g₃ (m + (N - 1)) (T.univ m hm).φ ∈
      indeterminacy S α z N hN m := by
    apply mem_indet_of_counit hα
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
    exact hg₃'_indet
  have hsum : cohomologyMap g₁ (m + (N - 1)) (T.univ m hm).φ +
      cohomologyMap g₂ (m + (N - 1)) (T.univ m hm).φ ∈
      indeterminacy S α z N hN m := by
    have hdiff := Submodule.sub_mem _ hg₃_indet hg₃_phi
    simpa only [sub_sub_cancel] using hdiff
  rwa [sub_eq_add_zmod2]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenLift
