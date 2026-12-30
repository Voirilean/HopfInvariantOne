import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.Abstract
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.DeltaIso
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.KDeltaCohom
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.DeltaReal

/-!
# Uniqueness of Stable Cohomology Operations Commuting with Suspension

Assembles the weak Eilenberg–MacLane model `K(ℤ₂, n)` from:
- `Abstract`: reduction of `SuspensionUnique` to `WeakEMModel n` for all `n ≥ 1`;
- `DeltaReal` & `KSpace`: fat realization of the singular Δ-set and cocycle classifying maps;
- `KDeltaCohom`: `H^n_Δ(K_Δ(ℤ₂, n); ℤ₂) = {0, ι_Δ}` with `ι_Δ ≠ 0`;
- `DeltaIso`: isomorphism `deltaSetRetractCohom D n : H^n(|D|; ℤ₂) ≃ₗ[ℤ₂] H^n_Δ(D; ℤ₂)`
  for every Δ-set `D` and `n ≥ 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

open HopfInvariantOne.Specs.SingularCohomology

private lemma cohomologyMap_comp_basic {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) :
    cohomologyMap (g.comp f) n = (cohomologyMap f n).comp (cohomologyMap g n) := by
  cases n with
  | zero => ext φ; apply Subtype.ext; rfl
  | succ m =>
    ext x
    induction x using Submodule.Quotient.induction_on with
    | H φ => rfl

private noncomputable def deltaRealToSing (X : Type) [TopologicalSpace X] :
    C(DeltaReal X, DeltaSetReal (singDeltaSet X)) where
  toFun := Quot.lift
    (fun p : DeltaRealPre X => Quot.mk (DeltaSetRel (singDeltaSet X)) p)
    (fun _ _ h => by
      cases h with
      | face q σ i t => exact Quot.sound (DeltaSetRel.face (D := singDeltaSet X) q σ i t))
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk

private noncomputable def singToDeltaReal (X : Type) [TopologicalSpace X] :
    C(DeltaSetReal (singDeltaSet X), DeltaReal X) where
  toFun := Quot.lift
    (fun p : DeltaSetPre (singDeltaSet X) => Quot.mk (DeltaRealRel X) p)
    (fun _ _ h => by
      cases h with
      | face q σ i t => exact Quot.sound (DeltaRealRel.face q σ i t))
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk

private noncomputable def singEval (X : Type) [TopologicalSpace X] :
    C(DeltaSetReal (singDeltaSet X), X) :=
  (deltaRealEval X).comp (singToDeltaReal X)

private lemma singEval_cohomologyMap_injective (X : Type) [TopologicalSpace X] (n : ℕ) :
    Function.Injective (cohomologyMap (singEval X) n) := by
  have hcomp : (singEval X).comp (deltaRealToSing X) = deltaRealEval X := by
    ext x
    refine Quot.inductionOn x fun p => ?_
    change deltaRealEval X (singToDeltaReal X (deltaRealToSing X (Quot.mk (DeltaRealRel X) p))) = _
    simp only [singToDeltaReal, deltaRealToSing, ContinuousMap.coe_mk]
  intro a b hab
  have h1 : cohomologyMap (deltaRealEval X) n a = cohomologyMap (deltaRealEval X) n b := by
    rw [← hcomp, cohomologyMap_comp_basic, LinearMap.comp_apply, LinearMap.comp_apply, hab]
  exact deltaRealEval_cohomologyMap_injective X n h1

/-- Explicit weak Eilenberg–MacLane model `|K_Δ(ℤ₂, n)|` for every `n ≥ 1`. -/
noncomputable def weakEMModel (n : ℕ) (hn : 1 ≤ n) : WeakEMModel n :=
  let eK : SingCohomology (DeltaSetReal (kDeltaSet n)) n ≃ₗ[ZMod 2] DeltaCohomology (kDeltaSet n) n :=
    LinearEquiv.ofBijective (deltaSetRetractCohom (kDeltaSet n) n)
      (deltaSetRetractCohom_bijective (kDeltaSet n) hn)
  let ι : SingCohomology (DeltaSetReal (kDeltaSet n)) n := eK.symm (kTautClass n hn)
  { space := DeltaSetReal (kDeltaSet n)
    top := inferInstance
    ι := ι
    ι_ne_zero := fun h0 => by
      have h1 : kTautClass n hn = 0 := by
        calc kTautClass n hn = eK ι := (eK.apply_symm_apply _).symm
          _ = eK 0 := by rw [h0]
          _ = 0 := map_zero eK
      exact kTautClass_ne_zero n hn h1
    cohom_span := fun y => by
      rcases kDeltaCohom_span n hn (eK y) with h0 | h1
      · left; exact eK.injective (h0.trans (map_zero eK).symm)
      · right; exact eK.injective (h1.trans (eK.apply_symm_apply _).symm)
    weak_rep := fun {X} _ x => by
      cases n with
      | zero => omega
      | succ m =>
        induction x using Submodule.Quotient.induction_on with
        | H φ =>
          refine ⟨DeltaSetReal (singDeltaSet X), inferInstance, singEval X,
            deltaSetRealMap (classifyDeltaHom φ.1 φ.2),
            singEval_cohomologyMap_injective X (m + 1), ?_⟩
          apply (deltaSetRetractCohom_bijective (singDeltaSet X) hn).1
          rw [deltaSetRetractCohom_natural]
          have heK : deltaSetRetractCohom (kDeltaSet (m + 1)) (m + 1) ι =
              kTautClass (m + 1) hn := eK.apply_symm_apply (kTautClass (m + 1) hn)
          rw [heK]
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
          congr 1
          apply Subtype.ext
          funext σ
          change φ.1 ((singEval X).comp (deltaSetLift (singDeltaSet X) (m + 1) σ)) =
            (classifySimplex φ.1 φ.2 (m + 1) σ).val (reflOrderEmb (m + 1))
          rw [classifySimplex_self_val]
          let σ' : SingSimplex X (m + 1) := σ
          exact congrArg φ.1 (ContinuousMap.ext fun t => by
            change deltaRealEval X (singToDeltaReal X (deltaSetLift (singDeltaSet X) (m + 1) σ' t)) = σ' t
            simp only [singToDeltaReal, deltaSetLift, deltaRealEval, ContinuousMap.coe_mk]) }

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.Basic

open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

theorem suspensionUnique :
    HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqSuspSplit.SuspensionUnique :=
  suspensionUnique_of_weakEMModel fun n hn => ⟨weakEMModel n hn⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.Basic
