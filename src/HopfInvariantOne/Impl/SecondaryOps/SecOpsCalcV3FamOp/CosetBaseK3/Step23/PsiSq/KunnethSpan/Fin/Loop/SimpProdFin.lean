import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMAdd.ProdHomeo
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.FiveLemma

/-!
# Finite Mod-2 Cohomology of Finite Products of Simplicial Realizations

Proves `finite_singCohomology_pi_emSpace`: for any finite nonempty family `g : Fin (J + 1) → ℕ`
and any degree `q : ℕ`, `SingCohomology (∀ r : Fin (J + 1), emSpace (g r)) q` is `Finite`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMAdd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision

noncomputable section

/-- Iterated simplicial product of a finite nonempty family of simplicial sets. -/
def finSimpProd : ∀ (J : ℕ), (Fin (J + 1) → SimpSet) → SimpSet
  | 0, F => F 0
  | J + 1, F => simpProd (F 0) (finSimpProd J (fun r => F r.succ))

lemma finSimpProd_finite : ∀ (J : ℕ) (F : Fin (J + 1) → SimpSet),
    (∀ r d, Finite ((F r).obj d)) → ∀ d, Finite ((finSimpProd J F).obj d)
  | 0, F, hfin, d => hfin 0 d
  | J + 1, F, hfin, d => by
    change Finite ((F 0).obj d × (finSimpProd J (fun r => F r.succ)).obj d)
    haveI : Finite ((F 0).obj d) := hfin 0 d
    haveI : Finite ((finSimpProd J (fun r => F r.succ)).obj d) :=
      finSimpProd_finite J (fun r => F r.succ) (fun r => hfin r.succ) d
    infer_instance

/-- Homeomorphism `X 0 × (∀ r : Fin n, X r.succ) ≃ₜ (∀ r : Fin (n + 1), X r)`. -/
def piFinSuccHomeo {n : ℕ} (X : Fin (n + 1) → Type) [∀ r, TopologicalSpace (X r)] :
    X 0 × (∀ r : Fin n, X r.succ) ≃ₜ (∀ r : Fin (n + 1), X r) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, fun r => x r.succ)
  left_inv p := by
    ext
    · rfl
    · simp
  right_inv x := by
    funext r
    refine Fin.cases ?_ ?_ r
    · rfl
    · intro i; rfl
  continuous_toFun := by
    refine continuous_pi fun r => ?_
    refine Fin.cases ?_ ?_ r
    · exact continuous_fst
    · intro i; exact (continuous_apply i).comp continuous_snd
  continuous_invFun :=
    (continuous_apply 0).prod_mk (continuous_pi fun i => continuous_apply i.succ)

/-- Homeomorphism `X 0 ≃ₜ (∀ r : Fin 1, X r)`. -/
def piFinOneHomeo (X : Fin 1 → Type) [∀ r, TopologicalSpace (X r)] :
    X 0 ≃ₜ (∀ r : Fin 1, X r) where
  toFun x r := by rw [Fin.eq_zero r]; exact x
  invFun f := f 0
  left_inv x := rfl
  right_inv f := by
    funext r
    have hr : r = 0 := Fin.eq_zero r
    subst hr
    rfl
  continuous_toFun := by
    refine continuous_pi fun r => ?_
    have hr : r = 0 := Fin.eq_zero r
    subst hr
    exact continuous_id
  continuous_invFun := continuous_apply 0

/-- Geometric realization of `finSimpProd J F` is homeomorphic to the product of realizations
when every `F r` has finite simplices in every degree. -/
def finGeomRealProdHomeo : ∀ (J : ℕ) (F : Fin (J + 1) → SimpSet)
    (_hfin : ∀ r d, Finite ((F r).obj d)),
    GeomReal (finSimpProd J F) ≃ₜ (∀ r : Fin (J + 1), GeomReal (F r))
  | 0, F, _ => piFinOneHomeo (fun r => GeomReal (F r))
  | J + 1, F, hfin =>
      let e₁ : GeomReal (finSimpProd (J + 1) F) ≃ₜ
          GeomReal (F 0) × GeomReal (finSimpProd J (fun r => F r.succ)) :=
        geomRealProdHomeo (F 0) (finSimpProd J (fun r => F r.succ))
          (hfin 0) (finSimpProd_finite J (fun r => F r.succ) (fun r => hfin r.succ))
      let e₂ : GeomReal (finSimpProd J (fun r => F r.succ)) ≃ₜ
          (∀ r : Fin (J + 1), GeomReal (F r.succ)) :=
        finGeomRealProdHomeo J (fun r => F r.succ) (fun r => hfin r.succ)
      (e₁.trans (Homeomorph.prodCongr (Homeomorph.refl _) e₂)).trans
        (piFinSuccHomeo (fun r => GeomReal (F r)))

/-- Simplicial cohomology of a degreewise-finite simplicial set is finite in every degree. -/
lemma finite_simpCohomology (S : SimpSet) (hfin : ∀ d, Finite (S.obj d)) (q : ℕ) :
    Finite (SimpCohomology S q) := by
  cases q with
  | zero =>
    haveI : Finite (S.obj 0) := hfin 0
    haveI : Finite (S.obj 0 → ZMod 2) := inferInstance
    change Finite (LinearMap.ker (simpCoboundary S 0))
    infer_instance
  | succ k =>
    haveI : Finite (S.obj (k + 1)) := hfin (k + 1)
    haveI : Finite (S.obj (k + 1) → ZMod 2) := inferInstance
    haveI : Finite (LinearMap.ker (simpCoboundary S (k + 1))) := inferInstance
    change Finite (LinearMap.ker (simpCoboundary S (k + 1)) ⧸
      LinearMap.range (simpCoboundaryToKer S k))
    exact Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)

/-- Singular mod-2 cohomology of `GeomReal S` is finite when `S` has finite simplices in every degree. -/
lemma finite_singCohomology_geomReal (S : SimpSet) (hfin : ∀ d, Finite (S.obj d)) (q : ℕ) :
    Finite (SingCohomology (GeomReal S) q) := by
  haveI : Finite (SimpCohomology S q) := finite_simpCohomology S hfin q
  exact Finite.of_equiv (SimpCohomology S q)
    (Equiv.ofBijective _ (geomRealCohomIso S q)).symm

/-- Singular mod-2 cohomology of any finite nonempty product of `emSpace (g r)` is finite. -/
theorem finite_singCohomology_pi_emSpace (J : ℕ) (g : Fin (J + 1) → ℕ) (q : ℕ) :
    Finite (SingCohomology (∀ r : Fin (J + 1), emSpace (g r)) q) := by
  let F : Fin (J + 1) → SimpSet := fun r => emSimpSet (g r)
  have hfin : ∀ r d, Finite ((F r).obj d) := fun r d => instFiniteEMCocycle (g r) d
  let e : GeomReal (finSimpProd J F) ≃ₜ (∀ r : Fin (J + 1), emSpace (g r)) :=
    finGeomRealProdHomeo J F hfin
  haveI : Finite (SingCohomology (GeomReal (finSimpProd J F)) q) :=
    finite_singCohomology_geomReal (finSimpProd J F) (finSimpProd_finite J F hfin) q
  have hbij : Function.Bijective (cohomologyMap e.toHomotopyEquiv.toFun q) :=
    bijective_cohomologyMap_of_homotopyEquiv e.toHomotopyEquiv q
  exact Finite.of_equiv (SingCohomology (GeomReal (finSimpProd J F)) q)
    (Equiv.ofBijective _ hbij).symm

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop
