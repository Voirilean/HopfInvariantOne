import Mathlib.Topology.CompactOpen
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Lift.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapSplit
open HopfInvariantOne.Specs.ConeRelAux

/-- Constant maps into a path-connected space are homotopic. -/
private lemma homotopic_const_of_pathConnected {Y Z : Type}
    [TopologicalSpace Y] [TopologicalSpace Z] [PathConnectedSpace Z] (z₀ z₁ : Z) :
    ContinuousMap.Homotopic (ContinuousMap.const Y z₀) (ContinuousMap.const Y z₁) := by
  let p : Path z₀ z₁ := PathConnectedSpace.somePath z₀ z₁
  exact ⟨{
    toFun := fun q => p q.1
    continuous_toFun := p.continuous.comp continuous_fst
    map_zero_left := fun _ => p.source
    map_one_left := fun _ => p.target
  }⟩

/-- CW-approximation lifting into `HomotopyFiber kMap (kMap (emBasepoint m))` for `k = 2`. -/
theorem kMapLiftExistsK2 : KMapLiftExistsK2 := by
  intro S α σ hS _hα _hσ ι d m hm kMap hkMap X _ u hu
  obtain ⟨φ, hφ⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm.2
      m hm u
  let f : C(GeomReal (singSimpSet X), emSpace m) := geomRealMap φ
  have hf : cohomologyMap f m (ι.ι m) = cohomologyMap (geomRealCounit X) m u := by
    apply (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
      (singSimpSet X) m).1
    rw [geomRealUnitCohom_natural, ι.hι m, hφ, geomRealUnitCohom_counit]
  have hcoord : ∀ r : Fin (d.J + 1),
      ContinuousMap.Homotopic
        (ContinuousMap.const (GeomReal (singSimpSet X)) (kMap (emBasepoint m) r))
        ((emProdProj m d.J r).comp (kMap.comp f)) := by
    intro r
    have hq : 1 ≤ m + 2 ^ r.1 := le_trans hm (Nat.le_add_right m (2 ^ r.1))
    have hzero :
        cohomologyMap ((emProdProj m d.J r).comp (kMap.comp f)) (m + 2 ^ r.1)
          (ι.ι (m + 2 ^ r.1)) = 0 := by
      have hassoc :
          (emProdProj m d.J r).comp (kMap.comp f) =
            ((emProdProj m d.J r).comp kMap).comp f := rfl
      rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply, hkMap r,
        ← hS.natural (2 ^ r.1) f m (ι.ι m), hf,
        hS.natural (2 ^ r.1) (geomRealCounit X) m u,
        hu r.1 (Nat.lt_succ_iff.mp r.2), map_zero]
    have hnull :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic.emNullhomotopicOfZero
        ι (m + 2 ^ r.1) hq (singSimpSet X) ((emProdProj m d.J r).comp (kMap.comp f)) hzero
    haveI : PathConnectedSpace (emSpace (m + 2 ^ r.1)) :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic.emSpaceHomotopy.1
        (m + 2 ^ r.1) hq
    exact (homotopic_const_of_pathConnected (kMap (emBasepoint m) r) (emBasepoint (m + 2 ^ r.1))).trans
      hnull.symm
  let H : ∀ r : Fin (d.J + 1),
      ContinuousMap.Homotopy
        (ContinuousMap.const (GeomReal (singSimpSet X)) (kMap (emBasepoint m) r))
        ((emProdProj m d.J r).comp (kMap.comp f)) :=
    fun r => Classical.choice (hcoord r)
  let Hprod : C(GeomReal (singSimpSet X) × unitInterval,
      ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1)) :=
    ⟨fun p r => (H r) (p.2, p.1),
      continuous_pi fun r => (H r).continuous.comp (continuous_snd.prod_mk continuous_fst)⟩
  let pathMap : C(GeomReal (singSimpSet X),
      C(unitInterval, ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1))) :=
    ContinuousMap.curry Hprod
  let g : C(GeomReal (singSimpSet X), HomotopyFiber kMap (kMap (emBasepoint m))) :=
    { toFun := fun y =>
        ⟨(f y, pathMap y),
          ⟨funext fun r => (H r).map_zero_left y, funext fun r => (H r).map_one_left y⟩⟩
      continuous_toFun := (f.continuous.prod_mk pathMap.continuous).subtype_mk _ }
  refine ⟨g, ?_⟩
  have hproj : (homotopyFiberProj kMap (kMap (emBasepoint m))).comp g = f := by
    ext y; rfl
  rw [hproj, hf]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Lift.Basic
