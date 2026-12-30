import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapAddSplit
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.ProdHomeo

/-!
# H-Space Addition on Eilenberg-MacLane Spaces `emSpace q` (`q ≥ 1`)

Constructs the continuous H-space addition `emAdd q : C(emSpace q × emSpace q, emSpace q)`
as the composite of the Milnor product homeomorphism
`emSpace q × emSpace q ≃ₜ GeomReal (simpProd (emSimpSet q) (emSimpSet q))`
with the geometric realization of pointwise cocycle addition
`emAddSimp q : SimpMap (simpProd (emSimpSet q) (emSimpSet q)) (emSimpSet q)`.
Using `geomRealCohomIso`, we verify
`cohomologyMap (emAdd q) q (ι.ι q) = cohomologyMap fst q (ι.ι q) + cohomologyMap snd q (ι.ι q)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapAddSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.ProdHomeo

/-- Pointwise mod-2 addition of normalized `q`-cocycles on `Δ^m`. -/
def addEMCocycle {q m : ℕ} (c₁ c₂ : EMCocycle q m) : EMCocycle q m :=
  ⟨fun α => c₁.1 α + c₂.1 α,
   fun α hα => by simp [c₁.2.1 α hα, c₂.2.1 α hα],
   fun γ => by rw [Finset.sum_add_distrib, c₁.2.2 γ, c₂.2.2 γ, zero_add]⟩

/-- Simplicial addition map `emSimpSet q × emSimpSet q → emSimpSet q`. -/
def emAddSimp (q : ℕ) : SimpMap (simpProd (emSimpSet q) (emSimpSet q)) (emSimpSet q) where
  toFun _ p := addEMCocycle p.1 p.2
  naturality _ _ := rfl

/-- Continuous H-space addition `emSpace q × emSpace q → emSpace q`. -/
noncomputable def emAdd (q : ℕ) : C(emSpace q × emSpace q, emSpace q) :=
  (geomRealMap (emAddSimp q)).comp
    (geomRealProdToSimp (emSimpSet q) (fun d => instFiniteEMCocycle q d))

private lemma simpCohomologyMap_emAddSimp_fund (q : ℕ) :
    simpCohomologyMap (emAddSimp q) q (emFundSimpClass q) =
      simpCohomologyMap (simpProj1 (emSimpSet q) (emSimpSet q)) q (emFundSimpClass q) +
        simpCohomologyMap (simpProj2 (emSimpSet q) (emSimpSet q)) q (emFundSimpClass q) := by
  cases q with
  | zero =>
    apply Subtype.ext
    ext p
    rfl
  | succ k =>
    change Submodule.Quotient.mk _ =
      Submodule.Quotient.mk _ + Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_add]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    ext p
    rfl

theorem emSpaceHAddExists : EMSpaceHAddExists := by
  intro ι q _hq
  refine ⟨emAdd q, ?_⟩
  let S := emSimpSet q
  let hfin : ∀ d, Finite (S.obj d) := fun d => instFiniteEMCocycle q d
  let Φ : C(GeomReal (simpProd S S), emSpace q × emSpace q) := geomRealProdFromSimp S
  let Ψ : C(emSpace q × emSpace q, GeomReal (simpProd S S)) := geomRealProdToSimp S hfin
  have hΦΨ : Φ.comp Ψ = ContinuousMap.id (emSpace q × emSpace q) :=
    ContinuousMap.ext (geomRealProdFromSimp_toSimp S hfin)
  have hΨΦ : Ψ.comp Φ = ContinuousMap.id (GeomReal (simpProd S S)) :=
    ContinuousMap.ext (geomRealProdToSimp_fromSimp S hfin)
  have hΦ_inj : Function.Injective (cohomologyMap Φ q) := by
    intro x y hxy
    have hcomp : ∀ z : SingCohomology (emSpace q × emSpace q) q,
        cohomologyMap Ψ q (cohomologyMap Φ q z) = z := fun z => by
      have hc : (cohomologyMap Ψ q).comp (cohomologyMap Φ q) = cohomologyMap (Φ.comp Ψ) q :=
        (cohomologyMap_comp Φ Ψ q).symm
      have hz := congrArg (fun f => f z) hc
      simp only [LinearMap.comp_apply, hΦΨ] at hz
      rw [hz]
      cases q with
      | zero =>
        apply Subtype.ext; ext σ; rfl
      | succ k =>
        refine Submodule.Quotient.induction_on _ z fun c => ?_
        apply congrArg Submodule.Quotient.mk
        apply Subtype.ext; ext σ; rfl
    rw [← hcomp x, ← hcomp y, hxy]
  apply hΦ_inj
  apply (geomRealCohomIso (simpProd S S) q).1
  have hadd_comp : (emAdd q).comp Φ = geomRealMap (emAddSimp q) := by
    ext z
    change geomRealMap (emAddSimp q) (Ψ (Φ z)) = geomRealMap (emAddSimp q) z
    rw [show Ψ (Φ z) = z from geomRealProdToSimp_fromSimp S hfin z]
  have hfst_comp : ContinuousMap.fst.comp Φ = geomRealMap (simpProj1 S S) := rfl
  have hsnd_comp : ContinuousMap.snd.comp Φ = geomRealMap (simpProj2 S S) := rfl
  have hLHS :
      geomRealUnitCohom (simpProd S S) q
          (cohomologyMap Φ q (cohomologyMap (emAdd q) q (ι.ι q))) =
        simpCohomologyMap (emAddSimp q) q (emFundSimpClass q) := by
    have h1 : cohomologyMap Φ q (cohomologyMap (emAdd q) q (ι.ι q)) =
        cohomologyMap ((emAdd q).comp Φ) q (ι.ι q) := by
      rw [cohomologyMap_comp]; rfl
    rw [h1, hadd_comp, geomRealUnitCohom_natural, ι.hι q]
  have hRHS :
      geomRealUnitCohom (simpProd S S) q
          (cohomologyMap Φ q
            (cohomologyMap ContinuousMap.fst q (ι.ι q) +
              cohomologyMap ContinuousMap.snd q (ι.ι q))) =
        simpCohomologyMap (simpProj1 S S) q (emFundSimpClass q) +
          simpCohomologyMap (simpProj2 S S) q (emFundSimpClass q) := by
    rw [map_add, map_add]
    have h1 : cohomologyMap Φ q (cohomologyMap ContinuousMap.fst q (ι.ι q)) =
        cohomologyMap (ContinuousMap.fst.comp Φ) q (ι.ι q) := by
      rw [cohomologyMap_comp]; rfl
    have h2 : cohomologyMap Φ q (cohomologyMap ContinuousMap.snd q (ι.ι q)) =
        cohomologyMap (ContinuousMap.snd.comp Φ) q (ι.ι q) := by
      rw [cohomologyMap_comp]; rfl
    rw [h1, h2, hfst_comp, hsnd_comp,
      geomRealUnitCohom_natural, geomRealUnitCohom_natural, ι.hι q]
  rw [hLHS, hRHS]
  exact simpCohomologyMap_emAddSimp_fund q

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.Basic
