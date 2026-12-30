import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.ProdHomeo2
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.SimpCup
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic

/-!
# Continuous Cup Product Map `emCup : emSpace a × emSpace b → emSpace (a + b)`

Constructs `emCup a b` via the Alexander–Whitney cup product on normalized `EMCocycle`s and
proves `emCup_zero_left` and `cohomologyMap_emCup`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.EMCup

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProdHomeo
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.ProdHomeo2
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.SimpCup

noncomputable section

/-- Alexander–Whitney cup product of normalized mod-2 cocycles on `Δ^m`. -/
def cupEMCocycle {a b m : ℕ} (c₁ : EMCocycle a m) (c₂ : EMCocycle b m) :
    EMCocycle (a + b) m :=
  ⟨fun α => c₁.1 (frontSimplexHom a b ≫ α) * c₂.1 (backSimplexHom a b ≫ α),
   fun α hα => by
     dsimp only
     rcases not_inj_front_or_back α hα with h1 | h2
     · rw [c₁.2.1 _ h1, zero_mul]
     · rw [c₂.2.1 _ h2, mul_zero],
   fun γ => by
     have h := simpCoboundary_simpCup (S := stdSimpSet m) c₁.1 c₂.1 γ
     have hc1 : simpCoboundary (stdSimpSet m) a c₁.1 = 0 := by ext δ; exact c₁.2.2 δ
     have hc2 : simpCoboundary (stdSimpSet m) b c₂.1 = 0 := by ext δ; exact c₂.2.2 δ
     rw [hc1, hc2] at h
     simpa [simpCup, simpCoboundary, stdSimpSet] using h⟩

def emCupSimp (a b : ℕ) :
    SimpMap (simpProd (emSimpSet a) (emSimpSet b)) (emSimpSet (a + b)) where
  toFun _ p := cupEMCocycle p.1 p.2
  naturality _ _ := Subtype.ext (funext fun _ => by simp [cupEMCocycle, emSimpSet, simpProd, Category.assoc])

/-- Continuous cup-product classifying map `emSpace a × emSpace b → emSpace (a + b)`. -/
def emCup (a b : ℕ) : C(emSpace a × emSpace b, emSpace (a + b)) :=
  (geomRealMap (emCupSimp a b)).comp
    (geomRealProdToSimp2 (emSimpSet a) (emSimpSet b)
      (fun d => instFiniteEMCocycle a d) (fun d => instFiniteEMCocycle b d))

private lemma mk_zeroEMCocycle_eq_basepoint (n d : ℕ) (t : StdSimplex d) :
    Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨d, zeroEMCocycle n d⟩, t⟩ = emBasepoint n := by
  let π : SimplexCategory.mk d ⟶ SimplexCategory.mk 0 :=
    SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  have hmap : (emSimpSet n).map π (emZeroCocycle n) = zeroEMCocycle n d := by
    apply Subtype.ext; funext _; rfl
  rw [← hmap]
  refine (Quot.sound (GeomRealRel.glue (S := emSimpSet n) π (emZeroCocycle n) t)).trans ?_
  have hpt : SimplexCategory.toTop.map π t = stdSimplexZeroPt := by
    apply Subtype.ext; funext (i : Fin 1)
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have hsum : ∑ j : Fin 1, (SimplexCategory.toTop.map π t).1 j = 1 :=
      (SimplexCategory.toTop.map π t).2
    simp only [Fin.sum_univ_one] at hsum
    exact hsum
  rw [hpt]; rfl

lemma emCup_zero_left (a b : ℕ) (y : emSpace b) :
    emCup a b (emBasepoint a, y) = emBasepoint (a + b) := by
  let S₁ := emSimpSet a
  let S₂ := emSimpSet b
  let hfin₁ : ∀ d, Finite (S₁.obj d) := fun d => instFiniteEMCocycle a d
  let hfin₂ : ∀ d, Finite (S₂.obj d) := fun d => instFiniteEMCocycle b d
  refine Quot.inductionOn y fun ⟨⟨d, c⟩, t⟩ => ?_
  let z : GeomReal (simpProd S₁ S₂) :=
    Quot.mk (GeomRealRel (simpProd S₁ S₂)) ⟨⟨d, (zeroEMCocycle a d, c)⟩, t⟩
  have hfrom : geomRealProdFromSimp2 S₁ S₂ z =
      (emBasepoint a, Quot.mk (GeomRealRel S₂) ⟨⟨d, c⟩, t⟩) :=
    Prod.ext (mk_zeroEMCocycle_eq_basepoint a d t) rfl
  change geomRealMap (emCupSimp a b) (geomRealProdToSimp2 S₁ S₂ hfin₁ hfin₂ (emBasepoint a, _)) = _
  rw [← hfrom, geomRealProdToSimp2_fromSimp S₁ S₂ hfin₁ hfin₂ z]
  change Quot.mk (GeomRealRel (emSimpSet (a + b))) ⟨⟨d, cupEMCocycle (zeroEMCocycle a d) c⟩, t⟩ = _
  have hzero : cupEMCocycle (zeroEMCocycle a d) c = zeroEMCocycle (a + b) d := by
    apply Subtype.ext; funext α; exact zero_mul _
  rw [hzero]
  exact mk_zeroEMCocycle_eq_basepoint (a + b) d t

lemma cohomologyMap_emCup (ι : EMFundClasses) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    cohomologyMap (emCup a b) (a + b) (ι.ι (a + b)) =
      cupProduct a b (cohomologyMap ContinuousMap.fst a (ι.ι a))
        (cohomologyMap ContinuousMap.snd b (ι.ι b)) := by
  let S₁ := emSimpSet a
  let S₂ := emSimpSet b
  let hfin₁ : ∀ d, Finite (S₁.obj d) := fun d => instFiniteEMCocycle a d
  let hfin₂ : ∀ d, Finite (S₂.obj d) := fun d => instFiniteEMCocycle b d
  let Φ : C(GeomReal (simpProd S₁ S₂), emSpace a × emSpace b) := geomRealProdFromSimp2 S₁ S₂
  let Ψ : C(emSpace a × emSpace b, GeomReal (simpProd S₁ S₂)) := geomRealProdToSimp2 S₁ S₂ hfin₁ hfin₂
  have hΦΨ : Φ.comp Ψ = ContinuousMap.id (emSpace a × emSpace b) :=
    ContinuousMap.ext (geomRealProdFromSimp2_toSimp S₁ S₂ hfin₁ hfin₂)
  have hΦ_inj : Function.Injective (cohomologyMap Φ (a + b)) := by
    intro x y hxy
    have hcomp : ∀ z : SingCohomology (emSpace a × emSpace b) (a + b),
        cohomologyMap Ψ (a + b) (cohomologyMap Φ (a + b) z) = z := fun z => by
      have hz := congrArg (fun f => f z) (cohomologyMap_comp Φ Ψ (a + b)).symm
      simp only [LinearMap.comp_apply, hΦΨ, cohomologyMap_id, LinearMap.id_apply] at hz; exact hz
    rw [← hcomp x, ← hcomp y, hxy]
  apply hΦ_inj
  apply (geomRealCohomIso (simpProd S₁ S₂) (a + b)).1
  have hcup_comp : (emCup a b).comp Φ = geomRealMap (emCupSimp a b) := by
    ext z; change geomRealMap (emCupSimp a b) (Ψ (Φ z)) = geomRealMap (emCupSimp a b) z
    rw [geomRealProdToSimp2_fromSimp S₁ S₂ hfin₁ hfin₂ z]
  have hLHS :
      geomRealUnitCohom (simpProd S₁ S₂) (a + b)
          (cohomologyMap Φ (a + b) (cohomologyMap (emCup a b) (a + b) (ι.ι (a + b)))) =
        simpCohomologyMap (emCupSimp a b) (a + b) (emFundSimpClass (a + b)) := by
    have h1 : cohomologyMap Φ (a + b) (cohomologyMap (emCup a b) (a + b) (ι.ι (a + b))) =
        cohomologyMap ((emCup a b).comp Φ) (a + b) (ι.ι (a + b)) := by
      rw [cohomologyMap_comp]; rfl
    rw [h1, hcup_comp, geomRealUnitCohom_natural, ι.hι]
  rw [hLHS, cupProduct_natural]
  have hfst_pull : cohomologyMap Φ a (cohomologyMap ContinuousMap.fst a (ι.ι a)) =
      cohomologyMap (geomRealMap (simpProj1 S₁ S₂)) a (ι.ι a) := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
  have hsnd_pull : cohomologyMap Φ b (cohomologyMap ContinuousMap.snd b (ι.ι b)) =
      cohomologyMap (geomRealMap (simpProj2 S₁ S₂)) b (ι.ι b) := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
  rw [hfst_pull, hsnd_pull]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0) with ⟨a', ha'⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0) with ⟨b', hb'⟩
  subst ha'; subst hb'
  simp only [Nat.succ_eq_add_one] at *
  have h1 : geomRealUnitCohom S₁ (a' + 1) (ι.ι (a' + 1)) = emFundSimpClass (a' + 1) := ι.hι _
  have h2 : geomRealUnitCohom S₂ (b' + 1) (ι.ι (b' + 1)) = emFundSimpClass (b' + 1) := ι.hι _
  obtain ⟨c₁, hc₁⟩ := Submodule.Quotient.mk_surjective _ (ι.ι (a' + 1))
  obtain ⟨c₂, hc₂⟩ := Submodule.Quotient.mk_surjective _ (ι.ι (b' + 1))
  rw [← hc₁] at h1 ⊢
  rw [← hc₂] at h2 ⊢
  obtain ⟨β₁, hβ₁_raw⟩ := (Submodule.Quotient.eq _).mp h1
  obtain ⟨β₂, hβ₂_raw⟩ := (Submodule.Quotient.eq _).mp h2
  have hβ₁ : ∀ s : S₁.obj (a' + 1),
      c₁.1 ((geomRealUnit S₁).toFun (a' + 1) s) =
        (emFundSimpCocycle (a' + 1)).1 s + simpCoboundary S₁ a' β₁ s := fun s => by
    have hs := congrFun (congrArg Subtype.val hβ₁_raw) s
    change simpCoboundary S₁ a' β₁ s =
      c₁.1 ((geomRealUnit S₁).toFun (a' + 1) s) - (emFundSimpCocycle (a' + 1)).1 s at hs
    rw [hs]; ring
  have hβ₂ : ∀ s : S₂.obj (b' + 1),
      c₂.1 ((geomRealUnit S₂).toFun (b' + 1) s) =
        (emFundSimpCocycle (b' + 1)).1 s + simpCoboundary S₂ b' β₂ s := fun s => by
    have hs := congrFun (congrArg Subtype.val hβ₂_raw) s
    change simpCoboundary S₂ b' β₂ s =
      c₂.1 ((geomRealUnit S₂).toFun (b' + 1) s) - (emFundSimpCocycle (b' + 1)).1 s at hs
    rw [hs]; ring
  let S := simpProd S₁ S₂
  let τ₁ : SimpCochain S (a' + 1) := fun p => (emFundSimpCocycle (a' + 1)).1 p.1
  let τ₂ : SimpCochain S (b' + 1) := fun p => (emFundSimpCocycle (b' + 1)).1 p.2
  let d₁ : SimpCochain S a' := fun p => β₁ p.1
  let d₂ : SimpCochain S b' := fun p => β₂ p.2
  have hτ₁ : simpCoboundary S (a' + 1) τ₁ = 0 := by ext p; exact congrFun (emFundSimpCocycle (a' + 1)).2 p.1
  have hτ₂ : simpCoboundary S (b' + 1) τ₂ = 0 := by ext p; exact congrFun (emFundSimpCocycle (b' + 1)).2 p.2
  let w : SimpCochain S (a' + 1 + b') := fun s =>
    simpCup d₁ (τ₂ + simpCoboundary S b' d₂)
      (S.map (eqToHom (congrArg SimplexCategory.mk (by omega))) s) +
    simpCup τ₁ d₂ s
  symm
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  refine ⟨w, ?_⟩
  apply Subtype.ext; ext s
  have hcob_w : simpCoboundary S (a' + 1 + b') w s =
      simpCup (simpCoboundary S a' d₁) (τ₂ + simpCoboundary S b' d₂) s +
      simpCup τ₁ (simpCoboundary S b' d₂) s := by
    have h1 := simpCoboundary_simpCup d₁ (τ₂ + simpCoboundary S b' d₂)
      (S.map (eqToHom (congrArg SimplexCategory.mk (by simp only [Nat.add_eq]; omega))) s)
    have h2 := simpCoboundary_simpCup τ₁ d₂ s
    have hdd₂ : simpCoboundary S (b' + 1) (τ₂ + simpCoboundary S b' d₂) = 0 := by
      rw [map_add, hτ₂, zero_add]
      change ((simpCoboundary S (b' + 1)).comp (simpCoboundary S b')) d₂ = 0
      rw [simpCoboundary_comp_simpCoboundary]; rfl
    have h1_simp : simpCoboundary S (a' + (b' + 1)) (simpCup d₁ (τ₂ + simpCoboundary S b' d₂))
        (S.map (eqToHom (congrArg SimplexCategory.mk (by simp only [Nat.add_eq]; omega))) s) =
        simpCup (simpCoboundary S a' d₁) (τ₂ + simpCoboundary S b' d₂) s := by
      rw [h1, hdd₂]; simp [simpCup, ← S.map_comp, S.map_id]
    have h2_simp : simpCoboundary S (a' + 1 + b') (simpCup τ₁ d₂) s =
        simpCup τ₁ (simpCoboundary S b' d₂) s := by
      rw [h2, hτ₁]; simp [simpCup]
    have hw_split : simpCoboundary S (a' + 1 + b') w s =
        simpCoboundary S (a' + (b' + 1)) (simpCup d₁ (τ₂ + simpCoboundary S b' d₂))
          (S.map (eqToHom (congrArg SimplexCategory.mk (by simp only [Nat.add_eq]; omega))) s) +
        simpCoboundary S (a' + 1 + b') (simpCup τ₁ d₂) s := by
      simp only [w, simpCoboundary, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_equiv (finCongr (by omega)) (fun _ => by simp) fun i _ => ?_
      have heq_δ_gen : ∀ {n m : ℕ} (hnm : m = n) (j : Fin (n + 2)),
          eqToHom (congrArg SimplexCategory.mk hnm) ≫ SimplexCategory.δ j =
          SimplexCategory.δ (finCongr (by omega) j) ≫ eqToHom (congrArg SimplexCategory.mk (by omega : m + 1 = n + 1)) := by
        intro n m hnm j; subst hnm; simp
      have heq_δ := heq_δ_gen (by omega : a' + (b' + 1) = a' + 1 + b') i
      rw [← S.map_comp, ← S.map_comp, heq_δ]
    rw [hw_split, h1_simp, h2_simp]
  have hrhs_s :
      (c₁.1 ((geomRealMap (simpProj1 S₁ S₂)).comp
          (((geomRealUnit S).toFun (a' + 1 + (b' + 1)) s).comp (frontFaceMap (a' + 1) (b' + 1)))) *
       c₂.1 ((geomRealMap (simpProj2 S₁ S₂)).comp
          (((geomRealUnit S).toFun (a' + 1 + (b' + 1)) s).comp (backFaceMap (a' + 1) (b' + 1))))) =
      simpCup (τ₁ + simpCoboundary S a' d₁) (τ₂ + simpCoboundary S b' d₂) s := by
    have h1 : (geomRealMap (simpProj1 S₁ S₂)).comp
        (((geomRealUnit S).toFun (a' + 1 + (b' + 1)) s).comp (frontFaceMap (a' + 1) (b' + 1))) =
        (geomRealUnit S₁).toFun (a' + 1) (S.map (frontSimplexHom (a' + 1) (b' + 1)) s).1 := by
      ext t
      have hglue : Quot.mk (GeomRealRel S)
          ⟨⟨a' + 1 + (b' + 1), s⟩, frontFaceMap (a' + 1) (b' + 1) t⟩ =
          Quot.mk (GeomRealRel S) ⟨⟨a' + 1, S.map (frontSimplexHom (a' + 1) (b' + 1)) s⟩, t⟩ :=
        (Quot.sound (GeomRealRel.glue (S := S) (frontSimplexHom (a' + 1) (b' + 1)) s t)).symm
      exact congrArg (geomRealMap (simpProj1 S₁ S₂)) hglue
    have h2 : (geomRealMap (simpProj2 S₁ S₂)).comp
        (((geomRealUnit S).toFun (a' + 1 + (b' + 1)) s).comp (backFaceMap (a' + 1) (b' + 1))) =
        (geomRealUnit S₂).toFun (b' + 1) (S.map (backSimplexHom (a' + 1) (b' + 1)) s).2 := by
      ext t
      have hglue : Quot.mk (GeomRealRel S)
          ⟨⟨a' + 1 + (b' + 1), s⟩, backFaceMap (a' + 1) (b' + 1) t⟩ =
          Quot.mk (GeomRealRel S) ⟨⟨b' + 1, S.map (backSimplexHom (a' + 1) (b' + 1)) s⟩, t⟩ :=
        (Quot.sound (GeomRealRel.glue (S := S) (backSimplexHom (a' + 1) (b' + 1)) s t)).symm
      exact congrArg (geomRealMap (simpProj2 S₁ S₂)) hglue
    rw [h1, h2, hβ₁, hβ₂]; rfl
  change simpCoboundary S (a' + 1 + b') w s =
    (c₁.1 ((geomRealMap (simpProj1 S₁ S₂)).comp
        (((geomRealUnit S).toFun (a' + 1 + (b' + 1)) s).comp (frontFaceMap (a' + 1) (b' + 1)))) *
     c₂.1 ((geomRealMap (simpProj2 S₁ S₂)).comp
        (((geomRealUnit S).toFun (a' + 1 + (b' + 1)) s).comp (backFaceMap (a' + 1) (b' + 1))))) -
    simpCup τ₁ τ₂ s
  rw [hcob_w, hrhs_s]; simp only [simpCup, Pi.add_apply]
  have hchar : ∀ x y : ZMod 2, x - y = x + y := fun x y => by
    have := CharTwo.add_self_eq_zero y; linear_combination -this
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [hchar]; ring_nf; rw [h2]; ring

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.EMCup
