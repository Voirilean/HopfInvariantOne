import Mathlib.Topology.CompactOpen
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerKMapSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Add.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.Basic

/-!
# Geometric Two-Stage Postnikov Tower `KMapTowerPsi` for `Ψ`

Reduces `KMapTowerPsiExists` (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_EXIST_TOWER_KMAP`) to two flat,
independent sub-obligations:
1. `KMapBaseAddExistsPsi`: base-level H-space addition on `HomotopyFiber kMap (kMap x₀)`.
2. `KMapSuspTowerExistsPsi`: compatible suspension maps `suspE` and `suspF`.

Classifying maps `kMap m` realizing `(Sq^1, Sq^3, Sq^4)` on `ι.ι m` and CW-approximation lifting
`lift_exists` on `|Sing(X)|` are proved directly here from mainline EM representability and
`emNullhomotopicOfZero`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerKMapSplit
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Add.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.Basic

private def simpMapComp {S T U : SimpSet} (g : SimpMap T U) (f : SimpMap S T) : SimpMap S U where
  toFun n x := g.toFun n (f.toFun n x)
  naturality α x := by dsimp only; rw [f.naturality α x, g.naturality α (f.toFun _ x)]

private lemma simpCohomologyMap_comp {S T U : SimpSet} (g : SimpMap T U) (f : SimpMap S T)
    (q : ℕ) (x : SimpCohomology U q) :
    simpCohomologyMap (simpMapComp g f) q x =
      simpCohomologyMap f q (simpCohomologyMap g q x) := by
  cases q with
  | zero => apply Subtype.ext; ext s; rfl
  | succ q => refine Submodule.Quotient.induction_on _ x fun c => rfl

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

/-- Construct a classifying map `emSpace m → emSpace q` realizing any `x ∈ H^q(emSpace m; ℤ₂)`. -/
private lemma exists_emMap_realizing (ι : EMFundClasses) (m q : ℕ) (hq : 1 ≤ q)
    (x : SingCohomology (emSpace m) q) :
    ∃ f : C(emSpace m, emSpace q), cohomologyMap f q (ι.ι q) = x := by
  obtain ⟨φ, hφ⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm.2
      q hq x
  let ψ : SimpMap (emSimpSet m) (emSimpSet q) := simpMapComp φ (geomRealUnit (emSimpSet m))
  refine ⟨geomRealMap ψ, ?_⟩
  apply (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
    (emSimpSet m) q).1
  rw [geomRealUnitCohom_natural, ι.hι q, simpCohomologyMap_comp, hφ]
  rfl

/-- CW-approximation lifting into `HomotopyFiber kMap (kMap (emBasepoint m))` for `Ψ`. -/
private lemma lift_exists_psi
    (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (ι : EMFundClasses) (m : ℕ) (hm : 1 ≤ m)
    (kMap : C(emSpace m, ∀ i : Fin 3, emSpace (m + psiDeg i)))
    (hkMap : ∀ i : Fin 3,
      cohomologyMap ((emPsiProdProj m i).comp kMap) (m + psiDeg i) (ι.ι (m + psiDeg i)) =
        S.sq (psiDeg i) m (ι.ι m))
    {X : Type} [TopologicalSpace X] (u : SingCohomology X m) (hu : InDomainPsi S m u) :
    ∃ g : C(GeomReal (singSimpSet X),
        HomotopyFiber kMap (kMap (emBasepoint m))),
      cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m) =
        cohomologyMap (geomRealCounit X) m u := by
  obtain ⟨φ, hφ⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm.2
      m hm u
  let f : C(GeomReal (singSimpSet X), emSpace m) := geomRealMap φ
  have hf : cohomologyMap f m (ι.ι m) = cohomologyMap (geomRealCounit X) m u := by
    apply (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
      (singSimpSet X) m).1
    rw [geomRealUnitCohom_natural, ι.hι m, hφ, geomRealUnitCohom_counit]
  have hcoord : ∀ i : Fin 3,
      ContinuousMap.Homotopic
        (ContinuousMap.const (GeomReal (singSimpSet X)) (kMap (emBasepoint m) i))
        ((emPsiProdProj m i).comp (kMap.comp f)) := by
    intro i
    have hq : 1 ≤ m + psiDeg i := le_trans hm (Nat.le_add_right m (psiDeg i))
    have hzero :
        cohomologyMap ((emPsiProdProj m i).comp (kMap.comp f)) (m + psiDeg i)
          (ι.ι (m + psiDeg i)) = 0 := by
      have hassoc :
          (emPsiProdProj m i).comp (kMap.comp f) =
            ((emPsiProdProj m i).comp kMap).comp f := rfl
      rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply, hkMap i,
        ← hS.natural (psiDeg i) f m (ι.ι m), hf,
        hS.natural (psiDeg i) (geomRealCounit X) m u, hu i, map_zero]
    have hnull :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic.emNullhomotopicOfZero
        ι (m + psiDeg i) hq (singSimpSet X) ((emPsiProdProj m i).comp (kMap.comp f)) hzero
    haveI : PathConnectedSpace (emSpace (m + psiDeg i)) :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic.emSpaceHomotopy.1
        (m + psiDeg i) hq
    exact (homotopic_const_of_pathConnected (kMap (emBasepoint m) i)
      (emBasepoint (m + psiDeg i))).trans hnull.symm
  let H : ∀ i : Fin 3,
      ContinuousMap.Homotopy
        (ContinuousMap.const (GeomReal (singSimpSet X)) (kMap (emBasepoint m) i))
        ((emPsiProdProj m i).comp (kMap.comp f)) :=
    fun i => Classical.choice (hcoord i)
  let Hprod : C(GeomReal (singSimpSet X) × unitInterval,
      ∀ i : Fin 3, emSpace (m + psiDeg i)) :=
    ⟨fun p i => (H i) (p.2, p.1),
      continuous_pi fun i => (H i).continuous.comp (continuous_snd.prod_mk continuous_fst)⟩
  let pathMap : C(GeomReal (singSimpSet X),
      C(unitInterval, ∀ i : Fin 3, emSpace (m + psiDeg i))) :=
    ContinuousMap.curry Hprod
  let g : C(GeomReal (singSimpSet X), HomotopyFiber kMap (kMap (emBasepoint m))) :=
    { toFun := fun y =>
        ⟨(f y, pathMap y),
          ⟨funext fun i => (H i).map_zero_left y, funext fun i => (H i).map_one_left y⟩⟩
      continuous_toFun := (f.continuous.prod_mk pathMap.continuous).subtype_mk _ }
  refine ⟨g, ?_⟩
  have hproj : (homotopyFiberProj kMap (kMap (emBasepoint m))).comp g = f := by
    ext y; rfl
  rw [hproj, hf]

theorem kMapTowerPsiExists : KMapTowerPsiExists := by
  intro S σ hS hσ ι
  let kCoord : ∀ (m : ℕ) (_hm : 1 ≤ m) (i : Fin 3), C(emSpace m, emSpace (m + psiDeg i)) :=
    fun m hm i =>
      (exists_emMap_realizing ι m (m + psiDeg i) (le_trans hm (Nat.le_add_right m _))
        (S.sq (psiDeg i) m (ι.ι m))).choose
  have hkCoord : ∀ (m : ℕ) (hm : 1 ≤ m) (i : Fin 3),
      cohomologyMap (kCoord m hm i) (m + psiDeg i) (ι.ι (m + psiDeg i)) =
        S.sq (psiDeg i) m (ι.ι m) :=
    fun m hm i =>
      (exists_emMap_realizing ι m (m + psiDeg i) (le_trans hm (Nat.le_add_right m _))
        (S.sq (psiDeg i) m (ι.ι m))).choose_spec
  let kMap : ∀ (m : ℕ) (_hm : 1 ≤ m),
      C(emSpace m, ∀ i : Fin 3, emSpace (m + psiDeg i)) :=
    fun m hm => ⟨fun x i => kCoord m hm i x, continuous_pi fun i => (kCoord m hm i).continuous⟩
  have hkMap : ∀ (m : ℕ) (hm : 1 ≤ m) (i : Fin 3),
      cohomologyMap ((emPsiProdProj m i).comp (kMap m hm)) (m + psiDeg i) (ι.ι (m + psiDeg i)) =
        S.sq (psiDeg i) m (ι.ι m) := fun m hm i => hkCoord m hm i
  obtain ⟨suspE, suspF, hsuspE_proj, hsusp_comm, hsuspF_loop⟩ :=
    kMapSuspTowerExistsPsi S σ hS hσ ι kMap hkMap
  exact ⟨{
    kMap := kMap
    hkMap := hkMap
    lift_exists := fun m hm _ _ u hu => lift_exists_psi S hS ι m hm (kMap m hm) (hkMap m hm) u hu
    base_add_exists := fun m hm _ _ g₁ g₂ =>
      kMapBaseAddExistsPsi S σ hS hσ ι m hm (kMap m hm) (hkMap m hm) g₁ g₂
    suspE := suspE
    hsuspE_proj := hsuspE_proj
    suspF := suspF
    hsusp_comm := hsusp_comm
    hsuspF_loop := hsuspF_loop
  }⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Basic
