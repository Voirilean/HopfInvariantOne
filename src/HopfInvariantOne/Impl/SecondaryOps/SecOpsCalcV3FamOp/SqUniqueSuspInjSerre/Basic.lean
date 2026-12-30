import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreFiber.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreCWCell.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerre.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Impl.Cohomology.SphereCoho

private lemma relCohomologyMap_eq_of_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : C(X, Y)} (hfg : f = g)
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (q : ℕ) :
    relCohomologyMap f hf q = relCohomologyMap g hg q := by
  subst hfg
  rfl

theorem pathFibrationTransgressionInj : PathFibrationTransgressionInj := by
  intro n hn B _ _ hconn b₀ b₁ q hq z₁ z₂ hz
  have hBconn : IsNConnected n B := ⟨inferInstance, hconn⟩
  have hsub : relCohomologyMap (pathEval B b₀) (pathEval_mapsTo B b₀ b₁) q (z₁ - z₂) = 0 := by
    rw [map_sub, hz, sub_self]
  by_contra hne
  have hz_ne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨X, hX, f, hf, hfz⟩ :=
    SqUniqueSuspInjSerreReduced.Basic.reducedCWDetection n hn hBconn b₁ q (z₁ - z₂) hz_ne
  have hfMap : Set.MapsTo f {X.base} {b₁} := fun _ hx => by
    rw [Set.mem_singleton_iff] at hx ⊢
    rw [hx, hf]
  have hcomp_eq :
      relCohomologyMap ((pathEval B b₀).comp (pullbackToPath b₀ f))
        ((pathEval_mapsTo B b₀ b₁).comp (pullbackToPath_mapsTo b₀ b₁ f X.base hf)) q (z₁ - z₂) =
      relCohomologyMap (f.comp (pullbackProj b₀ f))
        (hfMap.comp (pullbackProj_mapsTo b₀ f X.base)) q (z₁ - z₂) := by
    rw [relCohomologyMap_eq_of_eq (pathEval_comp_pullbackToPath b₀ f)]
  have hlhs :
      relCohomologyMap ((pathEval B b₀).comp (pullbackToPath b₀ f))
        ((pathEval_mapsTo B b₀ b₁).comp (pullbackToPath_mapsTo b₀ b₁ f X.base hf)) q (z₁ - z₂) = 0 := by
    rw [relCohomologyMap_comp (pathEval B b₀) (pathEval_mapsTo B b₀ b₁)
      (pullbackToPath b₀ f) (pullbackToPath_mapsTo b₀ b₁ f X.base hf),
      LinearMap.comp_apply, hsub, map_zero]
  have hrhs :
      relCohomologyMap (f.comp (pullbackProj b₀ f))
        (hfMap.comp (pullbackProj_mapsTo b₀ f X.base)) q (z₁ - z₂) =
      relCohomologyMap (pullbackProj b₀ f) (pullbackProj_mapsTo b₀ f X.base) q
        (relCohomologyMap f hfMap q (z₁ - z₂)) := by
    rw [relCohomologyMap_comp f hfMap (pullbackProj b₀ f) (pullbackProj_mapsTo b₀ f X.base),
      LinearMap.comp_apply]
  have hzero :
      relCohomologyMap (pullbackProj b₀ f) (pullbackProj_mapsTo b₀ f X.base) q
        (relCohomologyMap f hfMap q (z₁ - z₂)) =
      relCohomologyMap (pullbackProj b₀ f) (pullbackProj_mapsTo b₀ f X.base) q 0 := by
    rw [map_zero, ← hrhs, ← hcomp_eq, hlhs]
  have hinj :=
    SqUniqueSuspInjSerreCWCell.Basic.pullbackCWInj n hn b₀
      (fun b => SqUniqueSuspInjSerreFiber.Basic.pathFiberConnected n hn hBconn b₀ b)
      X hX f q hq
  exact hfz (hinj hzero)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerre.Basic
