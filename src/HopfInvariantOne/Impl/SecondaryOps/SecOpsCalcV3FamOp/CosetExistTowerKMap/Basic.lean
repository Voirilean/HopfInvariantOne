import HopfInvariantOne.Specs.SecOpsCosetExistTowerSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerKMapSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerKMap.Add.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerKMap.Susp.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerKMap.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerKMapSplit

private def simpMapComp {S T U : SimpSet} (ψ : SimpMap T U) (φ : SimpMap S T) : SimpMap S U where
  toFun n x := ψ.toFun n (φ.toFun n x)
  naturality α x := by dsimp only; rw [φ.naturality, ψ.naturality]

private lemma simpCohomologyMap_comp {S T U : SimpSet} (ψ : SimpMap T U) (φ : SimpMap S T)
    (n : ℕ) (x : SimpCohomology U n) :
    simpCohomologyMap (simpMapComp ψ φ) n x = simpCohomologyMap φ n (simpCohomologyMap ψ n x) := by
  cases n with
  | zero => apply Subtype.ext; ext s; rfl
  | succ n => refine Submodule.Quotient.induction_on _ x fun c => rfl

private lemma emClassifyingMap_exists (ι : EMFundClasses) (m q : ℕ) (hq : 1 ≤ q)
    (x : SingCohomology (emSpace m) q) :
    ∃ f : C(emSpace m, emSpace q), cohomologyMap f q (ι.ι q) = x := by
  obtain ⟨φ, hφ⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm.2
      q hq x
  refine ⟨geomRealMap (simpMapComp φ (geomRealUnit (emSimpSet m))), ?_⟩
  apply (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
    (emSimpSet m) q).1
  rw [geomRealUnitCohom_natural, ι.hι q, simpCohomologyMap_comp, hφ]
  rfl

/-- Assembles `KMapTowerExists` from direct simplicial construction of `kMap` together with
the two flat sub-obligations `KMapBaseAddExists` and `KMapSuspTowerExists`. -/
theorem kMapTowerExists : KMapTowerExists := by
  intro S α σ hS hα hσ ι k hk d
  let coordMap : ∀ (m : ℕ) (hm : 1 ≤ m) (r : Fin (d.J + 1)),
      { f : C(emSpace m, emSpace (m + 2 ^ r.1)) //
        cohomologyMap f (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) = S.sq (2 ^ r.1) m (ι.ι m) } :=
    fun m hm r =>
      let hq : 1 ≤ m + 2 ^ r.1 := le_trans hm (Nat.le_add_right m (2 ^ r.1))
      let ex := emClassifyingMap_exists ι m (m + 2 ^ r.1) hq (S.sq (2 ^ r.1) m (ι.ι m))
      ⟨Classical.choose ex, Classical.choose_spec ex⟩
  let kMap : ∀ (m : ℕ) (_hm : 1 ≤ m),
      C(emSpace m, ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1)) :=
    fun m hm =>
      ⟨fun x r => (coordMap m hm r).1 x,
        continuous_pi fun r => (coordMap m hm r).1.continuous⟩
  have hkMap : ∀ (m : ℕ) (hm : 1 ≤ m) (r : Fin (d.J + 1)),
      cohomologyMap ((emProdProj m d.J r).comp (kMap m hm)) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) =
        S.sq (2 ^ r.1) m (ι.ι m) := by
    intro m hm r
    have hcomp : (emProdProj m d.J r).comp (kMap m hm) = (coordMap m hm r).1 := by
      ext x; rfl
    rw [hcomp]
    exact (coordMap m hm r).2
  have hadd :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerKMap.Add.Basic.kMapBaseAddExists
      S α σ hS hα hσ ι k hk d
  obtain ⟨suspE, suspF, hsuspE_proj, hsusp_comm, hsuspF_loop⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerKMap.Susp.Basic.kMapSuspTowerExists
      S α σ hS hα hσ ι k hk d kMap hkMap
  exact ⟨{
    kMap := kMap
    hkMap := hkMap
    base_add_exists := fun m hm {_} _ g₁ g₂ => hadd m hm (kMap m hm) (hkMap m hm) g₁ g₂
    suspE := suspE
    hsuspE_proj := hsuspE_proj
    suspF := suspF
    hsusp_comm := hsusp_comm
    hsuspF_loop := hsuspF_loop
  }⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerKMap.Basic
