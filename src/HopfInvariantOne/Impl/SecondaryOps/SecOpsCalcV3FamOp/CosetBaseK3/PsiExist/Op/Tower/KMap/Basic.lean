import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Lift.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.Basic

/-!
# Reduction of `M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP`

Constructs the geometric classifying maps `kMap m hm : emSpace m → ∏_{r ≤ d.J} emSpace (m + 2^r)`
realizing `Sq^{2^r}(ι_m)` via `NormRep.rep_by_simpMap` and `geomRealCohomIso`, and assembles
`KMapTowerK2Exists` from the three flat independent children:
1. `KMapLiftExistsK2` (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP_LIFT`),
2. `KMapBaseAddExistsK2` (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP_ADD`),
3. `KMapSuspTowerExistsK2` (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP_SUSP`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Basic

open scoped Classical
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep

noncomputable section

private def simpMapComp {S T U : SimpSet} (ψ : SimpMap T U) (φ : SimpMap S T) : SimpMap S U where
  toFun n x := ψ.toFun n (φ.toFun n x)
  naturality α x := by dsimp only; rw [φ.naturality, ψ.naturality]

private lemma simpCohomologyMap_comp {S T U : SimpSet} (ψ : SimpMap T U) (φ : SimpMap S T)
    (q : ℕ) (x : SimpCohomology U q) :
    simpCohomologyMap (simpMapComp ψ φ) q x =
      simpCohomologyMap φ q (simpCohomologyMap ψ q x) := by
  cases q with
  | zero => apply Subtype.ext; ext s; rfl
  | succ q => refine Submodule.Quotient.induction_on _ x fun c => rfl

private lemma exists_kMap_coord (S : SteenrodSquareOperations) (ι : EMFundClasses)
    (m : ℕ) (hm : 1 ≤ m) (r : ℕ) :
    ∃ f : C(emSpace m, emSpace (m + 2 ^ r)),
      cohomologyMap f (m + 2 ^ r) (ι.ι (m + 2 ^ r)) = S.sq (2 ^ r) m (ι.ι m) := by
  have hq : 1 ≤ m + 2 ^ r := Nat.le_add_right_of_le hm
  obtain ⟨φ, hφ⟩ := rep_by_simpMap (m + 2 ^ r) hq (S.sq (2 ^ r) m (ι.ι m))
  let ψ : SimpMap (emSimpSet m) (emSimpSet (m + 2 ^ r)) :=
    simpMapComp φ (geomRealUnit (emSimpSet m))
  refine ⟨geomRealMap ψ, ?_⟩
  apply (geomRealCohomIso (emSimpSet m) (m + 2 ^ r)).1
  rw [geomRealUnitCohom_natural, ι.hι (m + 2 ^ r), simpCohomologyMap_comp, hφ]
  rfl

private def buildKMap (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (ι : EMFundClasses) (d : StdCycle S α 2) (m : ℕ) (hm : 1 ≤ m) :
    C(emSpace m, ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1)) where
  toFun x r := Classical.choose (exists_kMap_coord S ι m hm r.1) x
  continuous_toFun :=
    continuous_pi fun r => (Classical.choose (exists_kMap_coord S ι m hm r.1)).continuous

private lemma buildKMap_spec (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (ι : EMFundClasses) (d : StdCycle S α 2) (m : ℕ) (hm : 1 ≤ m) (r : Fin (d.J + 1)) :
    cohomologyMap ((emProdProj m d.J r).comp (buildKMap S α ι d m hm)) (m + 2 ^ r.1)
        (ι.ι (m + 2 ^ r.1)) =
      S.sq (2 ^ r.1) m (ι.ι m) := by
  have hcomp :
      (emProdProj m d.J r).comp (buildKMap S α ι d m hm) =
        Classical.choose (exists_kMap_coord S ι m hm r.1) := by
    ext x; rfl
  rw [hcomp]
  exact Classical.choose_spec (exists_kMap_coord S ι m hm r.1)

theorem kMapTowerK2Exists : KMapTowerK2Exists := by
  intro S α σ hS hα hσ ι d
  let kM : ∀ (m : ℕ) (_hm : 1 ≤ m),
      C(emSpace m, ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1)) :=
    fun m hm => buildKMap S α ι d m hm
  have hkM : ∀ (m : ℕ) (hm : 1 ≤ m) (r : Fin (d.J + 1)),
      cohomologyMap ((emProdProj m d.J r).comp (kM m hm)) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) =
        S.sq (2 ^ r.1) m (ι.ι m) :=
    fun m hm r => buildKMap_spec S α ι d m hm r
  obtain ⟨suspE, suspF, hsuspE_proj, hsusp_comm, hsuspF_loop⟩ :=
    Susp.Basic.kMapSuspTowerExistsK2 S α σ hS hα hσ ι d kM hkM
  exact ⟨{
    kMap := kM
    hkMap := hkM
    lift_exists := fun m hm _ _ u hu =>
      Lift.Basic.kMapLiftExistsK2 S α σ hS hα hσ ι d m hm (kM m hm) (hkM m hm) u hu
    base_add_exists := fun m hm _ _ g₁ g₂ =>
      Add.Basic.kMapBaseAddExistsK2 S α σ hS hα hσ ι d m hm (kM m hm) (hkM m hm) g₁ g₂
    suspE := suspE
    hsuspE_proj := hsuspE_proj
    suspF := suspF
    hsusp_comm := hsusp_comm
    hsuspF_loop := hsuspF_loop
  }⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Basic
