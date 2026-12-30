import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpFiberActionSplit
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMAdd.ProdHomeo

/-!
# Entry Point for `M10M_SQFAM_COSET_BASE_K3_PSI_OP_EM_ADD`

Constructs the continuous `ℤ/2` H-space addition `add : emSpace m × emSpace m → emSpace m`
(`m ≥ 1`) by transporting pointwise mod-2 addition of normalized cocycles along the canonical
homeomorphism `GeomReal (simpProd (emSimpSet m) (emSimpSet m)) ≃ₜ emSpace m × emSpace m`,
verifies left unit and involutive cancellation, and deduces primitivity of `ι_m` directly
from `geomRealCohomIso` and `geomRealUnitCohom_natural`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMAdd.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpFiberActionSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic

/-- Pointwise mod-2 addition of normalized `m`-cocycles on `Δ^q`. -/
private def addEMCocycle {m q : ℕ} (c₁ c₂ : EMCocycle m q) : EMCocycle m q :=
  ⟨fun α => c₁.1 α + c₂.1 α,
   fun α hα => by dsimp only; rw [c₁.2.1 α hα, c₂.2.1 α hα, add_zero],
   fun γ => by dsimp only; rw [Finset.sum_add_distrib, c₁.2.2 γ, c₂.2.2 γ, add_zero]⟩

/-- Simplicial mod-2 addition `emSimpSet m × emSimpSet m → emSimpSet m`. -/
private def emAddSimp (m : ℕ) :
    SimpMap (simpProd (emSimpSet m) (emSimpSet m)) (emSimpSet m) where
  toFun _ p := addEMCocycle p.1 p.2
  naturality _ _ := rfl

private lemma emBasepoint_eq_mk (m q : ℕ) (w : StdSimplex q) :
    emBasepoint m = Quot.mk (GeomRealRel (emSimpSet m)) ⟨⟨q, zeroEMCocycle m q⟩, w⟩ := by
  let c0 : SimplexCategory.mk q ⟶ SimplexCategory.mk 0 :=
    SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  have hw0 : SimplexCategory.toTop.map c0 w = stdSimplexZeroPt := by
    apply Subtype.ext; funext i
    have hi : i = (0 : Fin 1) := Fin.eq_zero i
    subst hi
    have hsum : ∑ j : Fin 1, (SimplexCategory.toTop.map c0 w).1 j = 1 :=
      (SimplexCategory.toTop.map c0 w).2
    rw [Fin.sum_univ_one] at hsum
    exact hsum
  change Quot.mk (GeomRealRel (emSimpSet m)) ⟨⟨0, emZeroCocycle m⟩, stdSimplexZeroPt⟩ = _
  rw [← hw0]
  have hzero : (emSimpSet m).map c0 (emZeroCocycle m) = zeroEMCocycle m q :=
    Subtype.ext (funext fun _ => rfl)
  rw [← hzero]
  exact (Quot.sound (GeomRealRel.glue (S := emSimpSet m) c0 (emZeroCocycle m) w)).symm

private lemma cohomologyMap_id_apply {X : Type} [TopologicalSpace X] (k : ℕ)
    (x : SingCohomology X k) :
    cohomologyMap (ContinuousMap.id X) k x = x := by
  cases k with
  | zero =>
    apply Subtype.ext; ext σ
    exact congrArg x.1 (ContinuousMap.ext fun _ => rfl)
  | succ k =>
    refine Submodule.Quotient.induction_on _ x fun c => ?_
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext; ext σ
    exact congrArg c.1 (ContinuousMap.ext fun _ => rfl)

private lemma cohomologyMap_homeo_injective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (k : ℕ) :
    Function.Injective (cohomologyMap (e : C(X, Y)) k) := by
  intro a b hab
  have h1 := congrArg (cohomologyMap (e.symm : C(Y, X)) k) hab
  have hcomp : ∀ u : SingCohomology Y k,
      cohomologyMap (e.symm : C(Y, X)) k (cohomologyMap (e : C(X, Y)) k u) = u := by
    intro u
    have h := congrArg (fun L => L u) (cohomologyMap_comp (e : C(X, Y)) (e.symm : C(Y, X)) k)
    dsimp only [LinearMap.comp_apply] at h
    rw [← h]
    have hid : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y := by
      ext y; exact e.apply_symm_apply y
    rw [hid, cohomologyMap_id_apply]
  rwa [hcomp a, hcomp b] at h1

private lemma simpCohomologyMap_emAddSimp (m : ℕ) (hm : 1 ≤ m) :
    simpCohomologyMap (emAddSimp m) m (emFundSimpClass m) =
      simpCohomologyMap (simpProj1 (emSimpSet m) (emSimpSet m)) m (emFundSimpClass m) +
      simpCohomologyMap (simpProj2 (emSimpSet m) (emSimpSet m)) m (emFundSimpClass m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rfl

/-- Continuous `ℤ/2` H-space addition on `emSpace m` (`m ≥ 1`). -/
noncomputable def emSpaceAdd (m : ℕ) : C(emSpace m × emSpace m, emSpace m) :=
  (geomRealMap (emAddSimp m)).comp
    (geomRealProdInv (emSimpSet m) (emSimpSet m)
      (instFiniteEMCocycle m) (instFiniteEMCocycle m))

theorem emSpaceGroupOp : EMSpaceGroupOp := by
  intro ι m hm
  let e : GeomReal (simpProd (emSimpSet m) (emSimpSet m)) ≃ₜ emSpace m × emSpace m :=
    geomRealProdHomeo (emSimpSet m) (emSimpSet m)
      (instFiniteEMCocycle m) (instFiniteEMCocycle m)
  let eC : C(GeomReal (simpProd (emSimpSet m) (emSimpSet m)), emSpace m × emSpace m) :=
    (e : C(GeomReal (simpProd (emSimpSet m) (emSimpSet m)), emSpace m × emSpace m))
  refine ⟨emSpaceAdd m, ?_, ?_, ?_⟩
  · intro x
    refine Quot.inductionOn x fun ⟨⟨q, c⟩, w⟩ => ?_
    let z : GeomReal (simpProd (emSimpSet m) (emSimpSet m)) :=
      Quot.mk (GeomRealRel (simpProd (emSimpSet m) (emSimpSet m)))
        ⟨⟨q, (zeroEMCocycle m q, c)⟩, w⟩
    have hz : (emBasepoint m, Quot.mk (GeomRealRel (emSimpSet m)) ⟨⟨q, c⟩, w⟩) = e z := by
      rw [Prod.ext_iff]
      exact ⟨emBasepoint_eq_mk m q w, rfl⟩
    change geomRealMap (emAddSimp m) (e.symm (emBasepoint m, _)) = _
    rw [hz, e.symm_apply_apply]
    change Quot.mk (GeomRealRel (emSimpSet m)) ⟨⟨q, addEMCocycle (zeroEMCocycle m q) c⟩, w⟩ = _
    have hadd : addEMCocycle (zeroEMCocycle m q) c = c :=
      Subtype.ext (funext fun α => zero_add _)
    rw [hadd]
  · intro x y
    let z := e.symm (x, y)
    have hxy : (x, y) = e z := (e.apply_symm_apply (x, y)).symm
    have hx : x = (e z).1 := congrArg Prod.fst hxy
    have hy : y = (e z).2 := congrArg Prod.snd hxy
    have hmain : ∀ u : GeomReal (simpProd (emSimpSet m) (emSimpSet m)),
        emSpaceAdd m (emSpaceAdd m (e u), (e u).2) = (e u).1 := by
      intro u
      refine Quot.inductionOn u fun ⟨⟨q, ⟨c₁, c₂⟩⟩, w⟩ => ?_
      have h1 : emSpaceAdd m (e (Quot.mk (GeomRealRel (simpProd (emSimpSet m) (emSimpSet m)))
          ⟨⟨q, (c₁, c₂)⟩, w⟩)) =
          Quot.mk (GeomRealRel (emSimpSet m)) ⟨⟨q, addEMCocycle c₁ c₂⟩, w⟩ := by
        change geomRealMap (emAddSimp m) (e.symm (e _)) = _
        rw [e.symm_apply_apply]; rfl
      rw [h1]
      let z' : GeomReal (simpProd (emSimpSet m) (emSimpSet m)) :=
        Quot.mk (GeomRealRel (simpProd (emSimpSet m) (emSimpSet m)))
          ⟨⟨q, (addEMCocycle c₁ c₂, c₂)⟩, w⟩
      have hz' : (Quot.mk (GeomRealRel (emSimpSet m)) ⟨⟨q, addEMCocycle c₁ c₂⟩, w⟩,
          (e (Quot.mk (GeomRealRel (simpProd (emSimpSet m) (emSimpSet m)))
            ⟨⟨q, (c₁, c₂)⟩, w⟩)).2) = e z' := rfl
      rw [hz']
      change geomRealMap (emAddSimp m) (e.symm (e z')) = _
      rw [e.symm_apply_apply]
      change Quot.mk (GeomRealRel (emSimpSet m))
        ⟨⟨q, addEMCocycle (addEMCocycle c₁ c₂) c₂⟩, w⟩ = _
      have hcancel : addEMCocycle (addEMCocycle c₁ c₂) c₂ = c₁ := by
        apply Subtype.ext; funext α
        change (c₁.1 α + c₂.1 α) + c₂.1 α = c₁.1 α
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [hcancel]; rfl
    rw [hxy, hy, hx]
    exact hmain z
  · apply cohomologyMap_homeo_injective e m
    rw [map_add]
    have hL : cohomologyMap eC m (cohomologyMap (emSpaceAdd m) m (ι.ι m)) =
        cohomologyMap (geomRealMap (emAddSimp m)) m (ι.ι m) := by
      have h := congrArg (fun L => L (ι.ι m)) (cohomologyMap_comp (emSpaceAdd m) eC m)
      dsimp only [LinearMap.comp_apply] at h
      rw [← h]
      have hcomp : (emSpaceAdd m).comp eC = geomRealMap (emAddSimp m) := by
        ext z
        change geomRealMap (emAddSimp m) (e.symm (e z)) = geomRealMap (emAddSimp m) z
        rw [e.symm_apply_apply]
      rw [hcomp]
    have hR1 : cohomologyMap eC m
        (cohomologyMap (ContinuousMap.fst : C(emSpace m × emSpace m, emSpace m)) m (ι.ι m)) =
        cohomologyMap (geomRealMap (simpProj1 (emSimpSet m) (emSimpSet m))) m (ι.ι m) := by
      have h := congrArg (fun L => L (ι.ι m))
        (cohomologyMap_comp (ContinuousMap.fst : C(emSpace m × emSpace m, emSpace m)) eC m)
      dsimp only [LinearMap.comp_apply] at h
      rw [← h]; rfl
    have hR2 : cohomologyMap eC m
        (cohomologyMap (ContinuousMap.snd : C(emSpace m × emSpace m, emSpace m)) m (ι.ι m)) =
        cohomologyMap (geomRealMap (simpProj2 (emSimpSet m) (emSimpSet m))) m (ι.ι m) := by
      have h := congrArg (fun L => L (ι.ι m))
        (cohomologyMap_comp (ContinuousMap.snd : C(emSpace m × emSpace m, emSpace m)) eC m)
      dsimp only [LinearMap.comp_apply] at h
      rw [← h]; rfl
    change cohomologyMap eC m (cohomologyMap (emSpaceAdd m) m (ι.ι m)) =
      cohomologyMap eC m (cohomologyMap ContinuousMap.fst m (ι.ι m)) +
      cohomologyMap eC m (cohomologyMap ContinuousMap.snd m (ι.ι m))
    rw [hL, hR1, hR2]
    apply (geomRealCohomIso (simpProd (emSimpSet m) (emSimpSet m)) m).1
    rw [map_add, geomRealUnitCohom_natural, geomRealUnitCohom_natural, geomRealUnitCohom_natural,
      ι.hι m]
    exact simpCohomologyMap_emAddSimp m hm

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMAdd.Basic
