import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerKMapSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.FundClass
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.ProdHomeo
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.FundPrism
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund

/-!
# H-Space Algebra on `emSpace`, `suspEps` Pullback, and `suspFlip` Involution

Provides modular helper lemmas for `KMapSuspTowerExistsPsi`:
1. Pointwise mod-2 H-space identities for `emAdd q` (`emAdd_zero_left`, `emAdd_zero_right`,
   `emAdd_self`, `emAdd_comm`, `emAdd_cancel_right`) and its cohomology pullback.
2. Degree cast `emSpaceCast` on `emSpace` and its cohomology/basepoint compatibility.
3. Pullback of `ι_{p+1}` along `suspEps p` for an arbitrary `σ : SuspensionStructure S`.
4. Suspension-coordinate flip `suspFlip X : C(Suspension X, Suspension X)` and its trivial
   action on `H^{n+1}(Suspension X; ℤ₂)` via Yoneda / Eilenberg–MacLane representability.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.EMAlgebra

open CategoryTheory
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit hiding emBasepoint
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.FundClass hiding zeroEMCocycle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction hiding zeroEMCocycle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.ProdHomeo
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.FundPrism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund

/-! ### Basic cohomology functoriality -/
lemma cohomologyMap_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(Y, Z)) (g : C(X, Y)) (n : ℕ) (x : SingCohomology Z n) :
    cohomologyMap (f.comp g) n x = cohomologyMap g n (cohomologyMap f n x) := by
  cases n with
  | zero => apply Subtype.ext; ext σ; rfl
  | succ n => refine Submodule.Quotient.induction_on _ x fun _ => rfl

lemma cohomologyMap_id_apply {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    cohomologyMap (ContinuousMap.id X) n x = x := by
  cases n with
  | zero => apply Subtype.ext; ext σ; rfl
  | succ n => refine Submodule.Quotient.induction_on _ x fun _ => rfl

lemma cohomologyMap_cast_apply {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {m n : ℕ} (h : m = n) (x : SingCohomology Y m) :
    cohomologyMap f n (cohomologyCast h x) = cohomologyCast h (cohomologyMap f m x) := by
  subst h; rfl

lemma cohomologyCast_trans_apply {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

lemma cohomologyCast_rfl_apply {X : Type} [TopologicalSpace X] {n : ℕ} (x : SingCohomology X n) :
    cohomologyCast rfl x = x := rfl

lemma susp_cast {S : SteenrodSquareOperations} (σ : SuspensionStructure S)
    {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b) (ha : 1 ≤ a)
    (x : SingCohomology X a) :
    σ.susp b (h ▸ ha) (cohomologyCast h x) =
      cohomologyCast (congrArg (· + 1) h) (σ.susp a ha x) := by
  subst h; rfl

/-! ### H-space algebra on `emSpace q` -/

lemma emAdd_zero_left (q : ℕ) (x : emSpace q) :
    emAdd q (emBasepoint q, x) = x := by
  let S := emSimpSet q
  let hfin : ∀ d, Finite (S.obj d) := fun d => instFiniteEMCocycle q d
  refine Quot.inductionOn x fun ⟨⟨d, c⟩, t⟩ => ?_
  let z : GeomReal (simpProd S S) :=
    Quot.mk (GeomRealRel (simpProd S S)) ⟨⟨d, (zeroEMCocycle q d, c)⟩, t⟩
  have hfrom : geomRealProdFromSimp S z =
      (emBasepoint q, Quot.mk (GeomRealRel S) ⟨⟨d, c⟩, t⟩) := by
    apply Prod.ext
    · exact (geomRealUnit_zeroEMCocycle q d t).trans (emBasepoint_pin_eq q)
    · rfl
  change geomRealMap (emAddSimp q) (geomRealProdToSimp S hfin (emBasepoint q, _)) = _
  rw [← hfrom, geomRealProdToSimp_fromSimp S hfin z]
  change Quot.mk (GeomRealRel S) ⟨⟨d, addEMCocycle (zeroEMCocycle q d) c⟩, t⟩ = _
  have hadd : addEMCocycle (zeroEMCocycle q d) c = c := by
    apply Subtype.ext; funext α; exact zero_add (c.1 α)
  rw [hadd]

lemma emAdd_comm (q : ℕ) (x y : emSpace q) :
    emAdd q (x, y) = emAdd q (y, x) := by
  let S := emSimpSet q
  let hfin : ∀ d, Finite (S.obj d) := fun d => instFiniteEMCocycle q d
  let z : GeomReal (simpProd S S) := geomRealProdToSimp S hfin (x, y)
  obtain ⟨⟨⟨d, ⟨a, b⟩⟩, t⟩, hz⟩ := Quot.exists_rep z
  have hxy : (x, y) = (Quot.mk (GeomRealRel S) ⟨⟨d, a⟩, t⟩, Quot.mk (GeomRealRel S) ⟨⟨d, b⟩, t⟩) := by
    have h1 := (geomRealProdFromSimp_toSimp S hfin (x, y)).symm
    change (x, y) = geomRealProdFromSimp S z at h1
    rw [h1, ← hz]; rfl
  have hx : x = Quot.mk (GeomRealRel S) ⟨⟨d, a⟩, t⟩ := congrArg Prod.fst hxy
  have hy : y = Quot.mk (GeomRealRel S) ⟨⟨d, b⟩, t⟩ := congrArg Prod.snd hxy
  let z' : GeomReal (simpProd S S) :=
    Quot.mk (GeomRealRel (simpProd S S)) ⟨⟨d, (b, a)⟩, t⟩
  have hfrom' : geomRealProdFromSimp S z' = (y, x) := by
    apply Prod.ext
    · exact hy.symm
    · exact hx.symm
  change geomRealMap (emAddSimp q) z = geomRealMap (emAddSimp q) (geomRealProdToSimp S hfin (y, x))
  rw [← hfrom', geomRealProdToSimp_fromSimp S hfin z', ← hz]
  change Quot.mk (GeomRealRel S) ⟨⟨d, addEMCocycle a b⟩, t⟩ =
    Quot.mk (GeomRealRel S) ⟨⟨d, addEMCocycle b a⟩, t⟩
  have hswap : addEMCocycle a b = addEMCocycle b a := by
    apply Subtype.ext; funext α; exact add_comm (a.1 α) (b.1 α)
  rw [hswap]

lemma emAdd_zero_right (q : ℕ) (x : emSpace q) :
    emAdd q (x, emBasepoint q) = x := by
  rw [emAdd_comm, emAdd_zero_left]

lemma emAdd_self (q : ℕ) (x : emSpace q) :
    emAdd q (x, x) = emBasepoint q := by
  let S := emSimpSet q
  let hfin : ∀ d, Finite (S.obj d) := fun d => instFiniteEMCocycle q d
  refine Quot.inductionOn x fun ⟨⟨d, c⟩, t⟩ => ?_
  let z : GeomReal (simpProd S S) :=
    Quot.mk (GeomRealRel (simpProd S S)) ⟨⟨d, (c, c)⟩, t⟩
  have hfrom : geomRealProdFromSimp S z =
      (Quot.mk (GeomRealRel S) ⟨⟨d, c⟩, t⟩, Quot.mk (GeomRealRel S) ⟨⟨d, c⟩, t⟩) := rfl
  change geomRealMap (emAddSimp q) (geomRealProdToSimp S hfin _) = emBasepoint q
  rw [← hfrom, geomRealProdToSimp_fromSimp S hfin z]
  change Quot.mk (GeomRealRel S) ⟨⟨d, addEMCocycle c c⟩, t⟩ = emBasepoint q
  have hzero : addEMCocycle c c = zeroEMCocycle q d := by
    apply Subtype.ext; funext α; exact CharTwo.add_self_eq_zero (c.1 α)
  rw [hzero]
  exact (geomRealUnit_zeroEMCocycle q d t).trans (emBasepoint_pin_eq q)

lemma emAdd_cancel_right (q : ℕ) (x y : emSpace q) :
    emAdd q (emAdd q (x, y), y) = x := by
  let S := emSimpSet q
  let hfin : ∀ d, Finite (S.obj d) := fun d => instFiniteEMCocycle q d
  let z : GeomReal (simpProd S S) := geomRealProdToSimp S hfin (x, y)
  obtain ⟨⟨⟨d, ⟨a, b⟩⟩, t⟩, hz⟩ := Quot.exists_rep z
  have hxy : (x, y) = (Quot.mk (GeomRealRel S) ⟨⟨d, a⟩, t⟩, Quot.mk (GeomRealRel S) ⟨⟨d, b⟩, t⟩) := by
    have h1 := (geomRealProdFromSimp_toSimp S hfin (x, y)).symm
    change (x, y) = geomRealProdFromSimp S z at h1
    rw [h1, ← hz]; rfl
  have hx : x = Quot.mk (GeomRealRel S) ⟨⟨d, a⟩, t⟩ := congrArg Prod.fst hxy
  have hy : y = Quot.mk (GeomRealRel S) ⟨⟨d, b⟩, t⟩ := congrArg Prod.snd hxy
  have hxy_add : emAdd q (x, y) = Quot.mk (GeomRealRel S) ⟨⟨d, addEMCocycle a b⟩, t⟩ := by
    change geomRealMap (emAddSimp q) z = _
    rw [← hz]; rfl
  let z' : GeomReal (simpProd S S) :=
    Quot.mk (GeomRealRel (simpProd S S)) ⟨⟨d, (addEMCocycle a b, b)⟩, t⟩
  have hfrom' : geomRealProdFromSimp S z' = (emAdd q (x, y), y) := by
    apply Prod.ext
    · exact hxy_add.symm
    · exact hy.symm
  change geomRealMap (emAddSimp q) (geomRealProdToSimp S hfin (emAdd q (x, y), y)) = x
  rw [← hfrom', geomRealProdToSimp_fromSimp S hfin z', hx]
  change Quot.mk (GeomRealRel S) ⟨⟨d, addEMCocycle (addEMCocycle a b) b⟩, t⟩ = _
  have hcancel : addEMCocycle (addEMCocycle a b) b = a := by
    apply Subtype.ext; funext α
    change (a.1 α + b.1 α) + b.1 α = a.1 α
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hcancel]

lemma cohomologyMap_emAdd_prodMk {X : Type} [TopologicalSpace X] (ι : EMFundClasses)
    (q : ℕ) (hq : 1 ≤ q) (f g : C(X, emSpace q)) :
    cohomologyMap ((emAdd q).comp (f.prodMk g)) q (ι.ι q) =
      cohomologyMap f q (ι.ι q) + cohomologyMap g q (ι.ι q) := by
  have hadd : cohomologyMap (emAdd q) q (ι.ι q) =
      cohomologyMap ContinuousMap.fst q (ι.ι q) + cohomologyMap ContinuousMap.snd q (ι.ι q) := by
    let S := emSimpSet q
    let hfin : ∀ d, Finite (S.obj d) := fun d => instFiniteEMCocycle q d
    let Φ : C(GeomReal (simpProd S S), emSpace q × emSpace q) := geomRealProdFromSimp S
    let Ψ : C(emSpace q × emSpace q, GeomReal (simpProd S S)) := geomRealProdToSimp S hfin
    have hΦΨ : Φ.comp Ψ = ContinuousMap.id (emSpace q × emSpace q) :=
      ContinuousMap.ext (geomRealProdFromSimp_toSimp S hfin)
    have hΦ_inj : Function.Injective (cohomologyMap Φ q) := by
      intro x y hxy
      have hcomp : ∀ z : SingCohomology (emSpace q × emSpace q) q,
          cohomologyMap Ψ q (cohomologyMap Φ q z) = z := fun z => by
        rw [← cohomologyMap_comp_apply, hΦΨ, cohomologyMap_id_apply]
      rw [← hcomp x, ← hcomp y, hxy]
    apply hΦ_inj
    apply (geomRealCohomIso (simpProd S S) q).1
    have hadd_comp : (emAdd q).comp Φ = geomRealMap (emAddSimp q) := by
      ext z; change geomRealMap (emAddSimp q) (Ψ (Φ z)) = geomRealMap (emAddSimp q) z
      rw [show Ψ (Φ z) = z from geomRealProdToSimp_fromSimp S hfin z]
    have hLHS : geomRealUnitCohom (simpProd S S) q (cohomologyMap Φ q (cohomologyMap (emAdd q) q (ι.ι q))) =
        simpCohomologyMap (emAddSimp q) q (emFundSimpClass q) := by
      rw [← cohomologyMap_comp_apply, hadd_comp, geomRealUnitCohom_natural, ι.hι q]
    have hRHS : geomRealUnitCohom (simpProd S S) q
        (cohomologyMap Φ q (cohomologyMap ContinuousMap.fst q (ι.ι q) +
          cohomologyMap ContinuousMap.snd q (ι.ι q))) =
        simpCohomologyMap (simpProj1 S S) q (emFundSimpClass q) +
          simpCohomologyMap (simpProj2 S S) q (emFundSimpClass q) := by
      rw [map_add, map_add, ← cohomologyMap_comp_apply, ← cohomologyMap_comp_apply]
      change geomRealUnitCohom (simpProd S S) q (cohomologyMap (geomRealMap (simpProj1 S S)) q (ι.ι q)) +
          geomRealUnitCohom (simpProd S S) q (cohomologyMap (geomRealMap (simpProj2 S S)) q (ι.ι q)) = _
      rw [geomRealUnitCohom_natural, geomRealUnitCohom_natural, ι.hι q]
    rw [hLHS, hRHS]
    cases q with
    | zero => omega
    | succ k =>
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_add]
      apply congrArg Submodule.Quotient.mk; apply Subtype.ext; ext p; rfl
  rw [cohomologyMap_comp_apply, hadd, map_add, ← cohomologyMap_comp_apply, ← cohomologyMap_comp_apply]
  rfl

/-! ### Degree cast on `emSpace` -/

/-- Canonical continuous homeomorphism `emSpace a → emSpace b` along a degree equality `a = b`. -/
def emSpaceCast {a b : ℕ} (h : a = b) : C(emSpace a, emSpace b) := by
  subst h; exact ContinuousMap.id _

lemma emSpaceCast_basepoint {a b : ℕ} (h : a = b) :
    emSpaceCast h (emBasepoint a) = emBasepoint b := by
  subst h; rfl

lemma cohomologyMap_emSpaceCast (ι : EMFundClasses) {a b : ℕ} (h : a = b) :
    cohomologyMap (emSpaceCast h) b (ι.ι b) = cohomologyCast h (ι.ι a) := by
  subst h; exact cohomologyMap_id_apply a (ι.ι a)

/-! ### `suspEps` pullback for any `σ : SuspensionStructure S` -/

lemma emSpace_cohomology_eq_zero_or_fund (ι : EMFundClasses) (n : ℕ) (hn : 1 ≤ n)
    (x : SingCohomology (emSpace n) n) : x = 0 ∨ x = ι.ι n := by
  have hbij := geomRealCohomIso (emSimpSet n) n
  rcases (emFundSimpClass_spec n hn).2 (geomRealUnitCohom (emSimpSet n) n x) with h0 | h1
  · left; exact hbij.1 (by rw [h0, map_zero])
  · right; exact hbij.1 (by rw [h1, ι.hι n])

lemma emSpace_fund_ne_zero (ι : EMFundClasses) (n : ℕ) (hn : 1 ≤ n) :
    ι.ι n ≠ 0 := by
  intro h0
  have h1 := ι.hι n
  rw [h0, map_zero] at h1
  exact (emFundSimpClass_spec n hn).1 h1.symm

lemma suspEps_pullback_eq_susp (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (p : ℕ) (hp : 1 ≤ p) :
    cohomologyMap (suspEps p) (p + 1) (ι.ι (p + 1)) = σ.susp p hp (ι.ι p) := by
  have hne : cohomologyMap (suspEps p) (p + 1) (ι.ι (p + 1)) ≠ 0 := by
    rw [suspEps_pullback_eq_suspCohomMap ι p hp]
    intro h0
    have hinj := (HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.suspCohomMap_bijective
      (X := emSpace p) p hp).1
    have hι0 : ι.ι p = 0 := hinj (by rw [h0, map_zero])
    exact emSpace_fund_ne_zero ι p hp hι0
  set y : SingCohomology (emSpace p) p :=
    (σ.susp p hp).symm (cohomologyMap (suspEps p) (p + 1) (ι.ι (p + 1)))
  have hy : σ.susp p hp y = cohomologyMap (suspEps p) (p + 1) (ι.ι (p + 1)) :=
    (σ.susp p hp).apply_symm_apply _
  rcases emSpace_cohomology_eq_zero_or_fund ι p hp y with hy0 | hy1
  · exfalso; apply hne; rw [← hy, hy0, map_zero]
  · rw [← hy, hy1]

/-! ### Suspension coordinate flip `suspFlip` and its trivial mod-2 cohomology action -/

/-- Reversal of the suspension coordinate `[x, t] ↦ [x, 1 - t]`. -/
def suspFlip (X : Type) [TopologicalSpace X] : C(Suspension X, Suspension X) where
  toFun := Quot.lift
    (fun p : X × unitInterval => Quot.mk (SuspRel (X := X)) (p.1, unitInterval.symm p.2))
    (by
      intro a b h
      cases h with
      | zero x x' =>
        change Quot.mk SuspRel (x, unitInterval.symm 0) = Quot.mk SuspRel (x', unitInterval.symm 0)
        rw [unitInterval.symm_zero]
        exact Quot.sound (SuspRel.one x x')
      | one x x' =>
        change Quot.mk SuspRel (x, unitInterval.symm 1) = Quot.mk SuspRel (x', unitInterval.symm 1)
        rw [unitInterval.symm_one]
        exact Quot.sound (SuspRel.zero x x'))
  continuous_toFun :=
    continuous_quot_lift _
      (continuous_quot_mk.comp (continuous_fst.prod_mk (unitInterval.continuous_symm.comp continuous_snd)))

lemma suspFlip_comp_self (X : Type) [TopologicalSpace X] :
    (suspFlip X).comp (suspFlip X) = ContinuousMap.id (Suspension X) := by
  ext z
  refine Quot.inductionOn z fun ⟨x, t⟩ => ?_
  simp only [ContinuousMap.comp_apply, suspFlip, ContinuousMap.coe_mk, ContinuousMap.id_apply,
    unitInterval.symm_symm]

lemma suspFlip_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    (suspMap f).comp (suspFlip X) = (suspFlip Y).comp (suspMap f) := by
  ext z
  refine Quot.inductionOn z fun ⟨x, t⟩ => ?_
  simp only [ContinuousMap.comp_apply, suspFlip, suspMap, ContinuousMap.coe_mk]

private lemma counit_bijective (X : Type) [TopologicalSpace X] (q : ℕ) :
    Function.Bijective (cohomologyMap (geomRealCounit X) q) := by
  have hbi := geomRealCohomIso (singSimpSet X) q
  constructor
  · intro a b hab
    have h1 := geomRealUnitCohom_counit X q a
    have h2 := geomRealUnitCohom_counit X q b
    rw [hab] at h1
    exact h1.symm.trans h2
  · intro z
    refine ⟨geomRealUnitCohom (singSimpSet X) q z, ?_⟩
    apply hbi.1
    exact geomRealUnitCohom_counit X q _

lemma cohomologyMap_suspFlip_eq_id {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses)
    {X : Type} [TopologicalSpace X] (n : ℕ) (hn : 1 ≤ n) (x : SingCohomology X n) :
    cohomologyMap (suspFlip X) (n + 1) (σ.susp n hn x) = σ.susp n hn x := by
  -- Step 1: On `emSpace n`, `H^{n+1}(Σ emSpace n; ℤ₂) ≅ ℤ₂` and `suspFlip` is an involution.
  have hem : cohomologyMap (suspFlip (emSpace n)) (n + 1) (σ.susp n hn (ι.ι n)) =
      σ.susp n hn (ι.ι n) := by
    set v := σ.susp n hn (ι.ι n)
    have hv_ne : v ≠ 0 := by
      intro h0
      exact emSpace_fund_ne_zero ι n hn ((σ.susp n hn).injective (by rw [map_zero]; exact h0))
    set w := cohomologyMap (suspFlip (emSpace n)) (n + 1) v
    set y := (σ.susp n hn).symm w
    have hy : σ.susp n hn y = w := (σ.susp n hn).apply_symm_apply w
    rcases emSpace_cohomology_eq_zero_or_fund ι n hn y with hy0 | hy1
    · exfalso
      have hw0 : w = 0 := by rw [← hy, hy0, map_zero]
      have hinv : cohomologyMap (suspFlip (emSpace n)) (n + 1) w = v := by
        dsimp only [w]
        rw [← cohomologyMap_comp_apply, suspFlip_comp_self, cohomologyMap_id_apply]
      rw [hw0, map_zero] at hinv
      exact hv_ne hinv.symm
    · rw [← hy, hy1]
  -- Step 2: Pull back along the representing map `g : |Sing(X)| → emSpace n` and cancel `counit`.
  obtain ⟨φ, hφ⟩ := rep_by_simpMap n hn x
  let g : C(GeomReal (singSimpSet X), emSpace n) := geomRealMap φ
  have hg : cohomologyMap g n (ι.ι n) = cohomologyMap (geomRealCounit X) n x := by
    apply (geomRealCohomIso (singSimpSet X) n).1
    rw [geomRealUnitCohom_natural, ι.hι n, hφ, geomRealUnitCohom_counit]
  have hX' : cohomologyMap (suspFlip (GeomReal (singSimpSet X))) (n + 1)
      (σ.susp n hn (cohomologyMap (geomRealCounit X) n x)) =
      σ.susp n hn (cohomologyMap (geomRealCounit X) n x) := by
    rw [← hg, hσ.natural g n hn (ι.ι n), ← cohomologyMap_comp_apply, suspFlip_natural g,
      cohomologyMap_comp_apply, hem]
  have hq_inj : Function.Injective (cohomologyMap (suspMap (geomRealCounit X)) (n + 1)) := by
    intro a b hab
    have ha : a = σ.susp n hn ((σ.susp n hn).symm a) := ((σ.susp n hn).apply_symm_apply a).symm
    have hb : b = σ.susp n hn ((σ.susp n hn).symm b) := ((σ.susp n hn).apply_symm_apply b).symm
    rw [ha, hb] at hab ⊢
    rw [← hσ.natural (geomRealCounit X) n hn, ← hσ.natural (geomRealCounit X) n hn] at hab
    have h1 := (counit_bijective X n).1 ((σ.susp n hn).injective hab)
    rw [h1]
  apply hq_inj
  rw [← cohomologyMap_comp_apply, ← suspFlip_natural (geomRealCounit X), cohomologyMap_comp_apply,
    ← hσ.natural (geomRealCounit X) n hn x, hX']

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.EMAlgebra
