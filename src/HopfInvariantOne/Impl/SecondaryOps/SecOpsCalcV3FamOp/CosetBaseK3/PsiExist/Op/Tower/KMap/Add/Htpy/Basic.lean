import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapAddSplit
import HopfInvariantOne.Specs.SecOpsCosetCartanLiftObsSplit
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullPin.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Skel.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.RelNull.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.ProdHomeo
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.CellHEP
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.KillCocycle

/-!
# Cohomological Homotopy Uniqueness for Maps `emSpace m × emSpace m → emSpace q`

Proves `EMProdMapHomotopicOfCohom` (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP_ADD_HTPY`):
1. Assembles `KillDimQObstructionEM` from `geomRealCellHEP`, `killDimQCocycleWitness`, and
   `simplexRelNullOfSphereNull`.
2. Combines with `skelCompressAndExtendEM` and `sphereNullhomotopicInEM` to show any map
   `h : GeomReal S → emSpace q` (`q ≥ 1`) with `h^*(ι_q) = 0` is nullhomotopic to `emBasepoint q`.
3. Uses the H-space addition `emAdd q` (which satisfies `emAdd q (emBasepoint q, x) = x` and
   `emAdd q (emAdd q (x, y), y) = x`) and the Milnor product homeomorphism `geomRealProdHomeo`
   to deduce `ContinuousMap.Homotopic f₁ f₂` whenever `f₁^*(ι_q) = f₂^*(ι_q)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftObsSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit hiding emBasepoint
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapAddSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction hiding zeroEMCocycle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullPin.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Skel.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.RelNull.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.ProdHomeo
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.CellHEP
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.KillCocycle

private lemma emAdd_zero_left (q : ℕ) (x : emSpace q) :
    emAdd q (emBasepoint q, x) = x := by
  let S := emSimpSet q
  let hfin : ∀ d, Finite (S.obj d) := fun d => instFiniteEMCocycle q d
  refine Quot.inductionOn x fun ⟨⟨d, c⟩, t⟩ => ?_
  let z : GeomReal (simpProd S S) :=
    Quot.mk (GeomRealRel (simpProd S S)) ⟨⟨d, (zeroEMCocycle q d, c)⟩, t⟩
  have hfrom : geomRealProdFromSimp S z =
      (emBasepoint q, Quot.mk (GeomRealRel S) ⟨⟨d, c⟩, t⟩) := by
    apply Prod.ext
    · exact (geomRealUnit_zeroEMCocycle q d t).trans
        (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.FundPrism.emBasepoint_pin_eq q)
    · rfl
  change geomRealMap (emAddSimp q) (geomRealProdToSimp S hfin (emBasepoint q, _)) = _
  rw [← hfrom, geomRealProdToSimp_fromSimp S hfin z]
  change Quot.mk (GeomRealRel S) ⟨⟨d, addEMCocycle (zeroEMCocycle q d) c⟩, t⟩ = _
  have hadd : addEMCocycle (zeroEMCocycle q d) c = c := by
    apply Subtype.ext; funext α; exact zero_add (c.1 α)
  rw [hadd]

private lemma emAdd_cancel_right (q : ℕ) (x y : emSpace q) :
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

private theorem killDimQObstructionEM : KillDimQObstructionEM := by
  intro hpin S q hq ι_q hι h hh hh_cohom
  obtain ⟨g, hg0, hg1, hgb, hkill⟩ := killDimQCocycleWitness S q hq ι_q hι h hh hh_cohom
  obtain ⟨H₁, hH₁_0, hH₁_lt, hH₁_eq⟩ := geomRealCellHEP S (q - 1) (emBasepoint q) h
    (fun d hd x t => hh _ ⟨d, Nat.le_of_lt hd, x, t, rfl⟩)
    g
    (fun x hx t => (hg0 x hx t).trans (hh _ ⟨q - 1, le_refl _, x, t, rfl⟩).symm)
    hgb
  let h₁ : C(GeomReal S, emSpace q) :=
    H₁.comp (ContinuousMap.prodMk (ContinuousMap.const (GeomReal S) 1) (ContinuousMap.id (GeomReal S)))
  have hH₁_hom : ContinuousMap.Homotopic h h₁ :=
    ⟨{ toFun := fun p => H₁ p
       continuous_toFun := H₁.continuous
       map_zero_left := hH₁_0
       map_one_left := fun _ => rfl }⟩
  have hh₁_lt : ∀ (d : ℕ), d < q → ∀ (x : S.obj d) (t : StdSimplex d),
      h₁ (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = emBasepoint q := by
    intro d hd x t
    by_cases hlt : d < q - 1
    · exact hH₁_lt d hlt x t 1
    · have hdeq : d = q - 1 := by omega
      subst hdeq
      by_cases hdeg : IsDegenerate S x
      · rcases hdeg with ⟨m, α, z, hm, rfl⟩
        change H₁ (1, Quot.mk (GeomRealRel S) ⟨⟨q - 1, S.map α z⟩, t⟩) = emBasepoint q
        rw [Quot.sound (GeomRealRel.glue α z t)]
        exact hH₁_lt m hm z _ 1
      · change H₁ (1, Quot.mk (GeomRealRel S) ⟨⟨q - 1, x⟩, t⟩) = emBasepoint q
        rw [hH₁_eq x hdeg 1 t, hg1 x hdeg t]
  have hrel_exists : ∀ (x : S.obj q), ¬ IsDegenerate S x →
      ∃ Hx : C(unitInterval × StdSimplex q, emSpace q),
        (∀ t, Hx (0, t) = h₁ (Quot.mk (GeomRealRel S) ⟨⟨q, x⟩, t⟩)) ∧
        (∀ t, Hx (1, t) = emBasepoint q) ∧
        (∀ s t, (∃ i : Fin (q + 1), t.1 i = 0) → Hx (s, t) = emBasepoint q) := by
    intro x _hx
    let fx : C(StdSimplex q, emSpace q) := h₁.comp ((geomRealUnit S).toFun q x)
    apply simplexRelNullOfSphereNull hpin q hq ι_q hι fx
    · intro t ht
      rcases charMapInSkel_mapsTo_bdry S q x ht with ⟨m, hm, z, u, hzu⟩
      change h₁ (charMapInSkel S q x t).1 = emBasepoint q
      rw [hzu]
      exact hh₁_lt m hm z u
    · intro fS hfS
      exact hkill H₁ hH₁_0 hH₁_lt hH₁_eq x fS (fun t => ContinuousMap.congr_fun hfS t)
  let g₂ : ∀ (x : S.obj q), ¬ IsDegenerate S x → C(unitInterval × StdSimplex q, emSpace q) :=
    fun x hx => (hrel_exists x hx).choose
  obtain ⟨H₂, hH₂_0, hH₂_lt, hH₂_eq⟩ := geomRealCellHEP S q (emBasepoint q) h₁ hh₁_lt g₂
    (fun x hx t => (hrel_exists x hx).choose_spec.1 t)
    (fun x hx s t ht => (hrel_exists x hx).choose_spec.2.2 s t ht)
  let h₂ : C(GeomReal S, emSpace q) :=
    H₂.comp (ContinuousMap.prodMk (ContinuousMap.const (GeomReal S) 1) (ContinuousMap.id (GeomReal S)))
  have hH₂_hom : ContinuousMap.Homotopic h₁ h₂ :=
    ⟨{ toFun := fun p => H₂ p
       continuous_toFun := H₂.continuous
       map_zero_left := hH₂_0
       map_one_left := fun _ => rfl }⟩
  refine ⟨h₂, hH₁_hom.trans hH₂_hom, ?_⟩
  rintro _ ⟨d, hd, x, t, rfl⟩
  by_cases hlt : d < q
  · exact hH₂_lt d hlt x t 1
  · rcases (show q = d by omega) with rfl
    by_cases hdeg : IsDegenerate S x
    · rcases hdeg with ⟨m, α, z, hm, rfl⟩
      change H₂ (1, Quot.mk (GeomRealRel S) ⟨⟨q, S.map α z⟩, t⟩) = emBasepoint q
      rw [Quot.sound (GeomRealRel.glue α z t)]
      exact hH₂_lt m hm z _ 1
    · change H₂ (1, Quot.mk (GeomRealRel S) ⟨⟨q, x⟩, t⟩) = emBasepoint q
      rw [hH₂_eq x hdeg 1 t]
      exact (hrel_exists x hdeg).choose_spec.2.1 t

private theorem emNullhomotopicOfZero (S : SimpSet) (q : ℕ) (hq : 1 ≤ q)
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

/-- Main theorem for `M10M_SQFAM_COSET_BASE_K3_PSI_OP_TOWER_KMAP_ADD_HTPY`:
maps `emSpace m × emSpace m → emSpace q` (`m, q ≥ 1`) inducing the same pullback of `ι_q`
are homotopic. -/
theorem emProdMapHomotopicOfCohom : EMProdMapHomotopicOfCohom := by
  intro ι m q _hm hq f₁ f₂ hcohom
  let Sm := emSimpSet m
  let hfin : ∀ d, Finite (Sm.obj d) := fun d => instFiniteEMCocycle m d
  let Φ : C(GeomReal (simpProd Sm Sm), emSpace m × emSpace m) := geomRealProdFromSimp Sm
  let Ψ : C(emSpace m × emSpace m, GeomReal (simpProd Sm Sm)) := geomRealProdToSimp Sm hfin
  have hadd_cohom : cohomologyMap (emAdd q) q (ι.ι q) =
      cohomologyMap ContinuousMap.fst q (ι.ι q) + cohomologyMap ContinuousMap.snd q (ι.ι q) := by
    let Sq := emSimpSet q
    let hfinq : ∀ d, Finite (Sq.obj d) := fun d => instFiniteEMCocycle q d
    let Φq : C(GeomReal (simpProd Sq Sq), emSpace q × emSpace q) := geomRealProdFromSimp Sq
    let Ψq : C(emSpace q × emSpace q, GeomReal (simpProd Sq Sq)) := geomRealProdToSimp Sq hfinq
    have hΦΨ : Φq.comp Ψq = ContinuousMap.id (emSpace q × emSpace q) :=
      ContinuousMap.ext (geomRealProdFromSimp_toSimp Sq hfinq)
    have hΦ_inj : Function.Injective (cohomologyMap Φq q) := by
      intro x y hxy
      have hcomp : ∀ z : SingCohomology (emSpace q × emSpace q) q,
          cohomologyMap Ψq q (cohomologyMap Φq q z) = z := fun z => by
        have hc : (cohomologyMap Ψq q).comp (cohomologyMap Φq q) = cohomologyMap (Φq.comp Ψq) q :=
          (cohomologyMap_comp Φq Ψq q).symm
        have hz := congrArg (fun f => f z) hc
        simp only [LinearMap.comp_apply, hΦΨ] at hz
        rw [hz]
        cases q with
        | zero => apply Subtype.ext; ext σ; rfl
        | succ k =>
          refine Submodule.Quotient.induction_on _ z fun c => ?_
          apply congrArg Submodule.Quotient.mk; apply Subtype.ext; ext σ; rfl
      rw [← hcomp x, ← hcomp y, hxy]
    apply hΦ_inj
    apply (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
      (simpProd Sq Sq) q).1
    have hadd_comp : (emAdd q).comp Φq = geomRealMap (emAddSimp q) := by
      ext z
      change geomRealMap (emAddSimp q) (Ψq (Φq z)) = geomRealMap (emAddSimp q) z
      rw [show Ψq (Φq z) = z from geomRealProdToSimp_fromSimp Sq hfinq z]
    have hLHS : geomRealUnitCohom (simpProd Sq Sq) q
        (cohomologyMap Φq q (cohomologyMap (emAdd q) q (ι.ι q))) =
        simpCohomologyMap (emAddSimp q) q (emFundSimpClass q) := by
      have h1 : cohomologyMap Φq q (cohomologyMap (emAdd q) q (ι.ι q)) =
          cohomologyMap ((emAdd q).comp Φq) q (ι.ι q) := by
        rw [cohomologyMap_comp]; rfl
      rw [h1, hadd_comp, geomRealUnitCohom_natural, ι.hι q]
    have hRHS : geomRealUnitCohom (simpProd Sq Sq) q
        (cohomologyMap Φq q (cohomologyMap ContinuousMap.fst q (ι.ι q) +
          cohomologyMap ContinuousMap.snd q (ι.ι q))) =
        simpCohomologyMap (simpProj1 Sq Sq) q (emFundSimpClass q) +
          simpCohomologyMap (simpProj2 Sq Sq) q (emFundSimpClass q) := by
      rw [map_add, map_add]
      have h1 : cohomologyMap Φq q (cohomologyMap ContinuousMap.fst q (ι.ι q)) =
          cohomologyMap (ContinuousMap.fst.comp Φq) q (ι.ι q) := by rw [cohomologyMap_comp]; rfl
      have h2 : cohomologyMap Φq q (cohomologyMap ContinuousMap.snd q (ι.ι q)) =
          cohomologyMap (ContinuousMap.snd.comp Φq) q (ι.ι q) := by rw [cohomologyMap_comp]; rfl
      rw [h1, h2]
      change geomRealUnitCohom (simpProd Sq Sq) q
          (cohomologyMap (geomRealMap (simpProj1 Sq Sq)) q (ι.ι q)) +
        geomRealUnitCohom (simpProd Sq Sq) q
          (cohomologyMap (geomRealMap (simpProj2 Sq Sq)) q (ι.ι q)) = _
      rw [geomRealUnitCohom_natural, geomRealUnitCohom_natural, ι.hι q]
    rw [hLHS, hRHS]
    cases q with
    | zero => apply Subtype.ext; ext p; rfl
    | succ k =>
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_add]
      apply congrArg Submodule.Quotient.mk; apply Subtype.ext; ext p; rfl
  let diff : C(emSpace m × emSpace m, emSpace q) := (emAdd q).comp (f₁.prodMk f₂)
  let h : C(GeomReal (simpProd Sm Sm), emSpace q) := diff.comp Φ
  have hdiff_cohom : cohomologyMap diff q (ι.ι q) = 0 := by
    have hcomp : cohomologyMap diff q (ι.ι q) =
        cohomologyMap (f₁.prodMk f₂) q (cohomologyMap (emAdd q) q (ι.ι q)) := by
      rw [cohomologyMap_comp]; rfl
    rw [hcomp, hadd_cohom, map_add]
    have h1 : cohomologyMap (f₁.prodMk f₂) q (cohomologyMap ContinuousMap.fst q (ι.ι q)) =
        cohomologyMap f₁ q (ι.ι q) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
    have h2 : cohomologyMap (f₁.prodMk f₂) q (cohomologyMap ContinuousMap.snd q (ι.ι q)) =
        cohomologyMap f₂ q (ι.ι q) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
    rw [h1, h2, hcohom]
    have h2z : (2 : ZMod 2) = 0 := rfl
    calc cohomologyMap f₂ q (ι.ι q) + cohomologyMap f₂ q (ι.ι q)
        = (2 : ZMod 2) • cohomologyMap f₂ q (ι.ι q) := by rw [two_smul]
      _ = 0 := by rw [h2z, zero_smul]
  have hh_cohom : cohomologyMap h q (ι.ι q) = 0 := by
    have hcomp : cohomologyMap h q (ι.ι q) = cohomologyMap Φ q (cohomologyMap diff q (ι.ι q)) := by
      rw [cohomologyMap_comp]; rfl
    rw [hcomp, hdiff_cohom, map_zero]
  obtain ⟨H⟩ := emNullhomotopicOfZero (simpProd Sm Sm) q hq (ι.ι q) (ι.hι q) h hh_cohom
  refine ⟨{
    toFun := fun p => emAdd q (H (p.1, Ψ p.2), f₂ p.2)
    continuous_toFun := (emAdd q).continuous.comp
      ((H.continuous.comp (continuous_fst.prod_mk (Ψ.continuous.comp continuous_snd))).prod_mk
        (f₂.continuous.comp continuous_snd))
    map_zero_left := fun x => by
      change emAdd q (H (0, Ψ x), f₂ x) = f₁ x
      rw [H.apply_zero]
      change emAdd q (emAdd q (f₁ (Φ (Ψ x)), f₂ (Φ (Ψ x))), f₂ x) = f₁ x
      rw [show Φ (Ψ x) = x from geomRealProdFromSimp_toSimp Sm hfin x]
      exact emAdd_cancel_right q (f₁ x) (f₂ x)
    map_one_left := fun x => by
      change emAdd q (H (1, Ψ x), f₂ x) = f₂ x
      rw [H.apply_one]
      exact emAdd_zero_left q (f₂ x)
  }⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.Basic
