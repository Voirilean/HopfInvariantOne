import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.Cohomology.TwoCell.LES
import HopfInvariantOne.Impl.Cohomology.TwoCell.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerre.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.Basic

/-!
# Serre–Freudenthal suspension injectivity for `EMSpaceFamily`

Reduces `EMSpaceSuspInj` to two independent subgoals via the strictly commuting pair square
`(Cone (M.K n), coneBase) → (PathSpace (M.K (n+1)) b₀, PathFiber) → (M.K (n+1), {b₁})`:
1. `pathFibrationTransgressionInj` (`M10M_SQFAM_SQ_UNIQUE_SUSP_INJ_SERRE`): injectivity of
   `pathEval^*` on `H^q(B, {b₁}; ℤ₂)` for `n`-connected `B` and `q ≤ 2n + 1`.
2. `coneToPathRelInj` (`M10M_SQFAM_SQ_UNIQUE_SUSP_INJ_ADJ`): injectivity of `coneToPath^*`
   on `H^q(PathSpace, PathFiber; ℤ₂)` for `q ≥ 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInj.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerre.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.Basic

private lemma subsingleton_singCohomology_singleton_succ {X : Type} [TopologicalSpace X]
    (x₀ : X) (k : ℕ) : Subsingleton (SingCohomology ({x₀} : Set X) (k + 1)) := by
  let e : ({x₀} : Set X) ≃ₜ PUnit.{1} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨x₀, rfl⟩
      left_inv := fun ⟨x, hx⟩ => Subtype.ext hx.symm
      right_inv := fun _ => rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  have hcomp : ∀ u : SingCohomology ({x₀} : Set X) (k + 1),
      cohomologyMap (e : C(({x₀} : Set X), PUnit.{1})) (k + 1)
        (cohomologyMap (e.symm : C(PUnit.{1}, ({x₀} : Set X))) (k + 1) u) = u := by
    intro u
    rw [← LinearMap.comp_apply,
        ← HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp]
    have hid : (e.symm : C(PUnit.{1}, ({x₀} : Set X))).comp (e : C(({x₀} : Set X), PUnit.{1})) =
        ContinuousMap.id _ := by
      ext ⟨x, hx⟩; exact hx.symm
    rw [hid, HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_id]; rfl
  haveI : Subsingleton (SingCohomology PUnit.{1} (k + 1)) :=
    subsingleton_singCohomology_punit_succ k
  constructor
  intro a b
  rw [← hcomp a, ← hcomp b]
  congr 1
  exact Subsingleton.elim _ _

private lemma relToAbsMap_singleton_bijective {X : Type} [TopologicalSpace X]
    (x₀ : X) (q : ℕ) (hq : 1 ≤ q) :
    Function.Bijective (relToAbsMap X {x₀} q) := by
  have hLES := HopfInvariantOne.Impl.Cohomology.PairLES.bundle
  cases q with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      haveI : Subsingleton (SingCohomology ({x₀} : Set X) 1) :=
        subsingleton_singCohomology_singleton_succ x₀ 0
      constructor
      · intro a b hab
        have hker : a - b ∈ LinearMap.ker (relToAbsMap X {x₀} 1) := by
          rw [LinearMap.mem_ker, map_sub, hab, sub_self]
        rw [← les_range_delta hLES X {x₀} 0] at hker
        rcases hker with ⟨c, hc⟩
        let retr : C(X, ({x₀} : Set X)) := ContinuousMap.const X ⟨x₀, rfl⟩
        have hret : retr.comp (subtypeIncl ({x₀} : Set X)) = ContinuousMap.id _ := by
          ext ⟨x, hx⟩; exact hx.symm
        have hmem : c ∈ LinearMap.range (cohomologyMap (subtypeIncl ({x₀} : Set X)) 0) := by
          refine ⟨cohomologyMap retr 0 c, ?_⟩
          rw [← LinearMap.comp_apply,
              ← HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp,
              hret, HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_id]
          rfl
        rw [les_range_incl hLES X {x₀} 0, LinearMap.mem_ker] at hmem
        rw [hmem] at hc
        exact sub_eq_zero.mp hc.symm
      · intro y
        have hker : y ∈ LinearMap.ker (cohomologyMap (subtypeIncl ({x₀} : Set X)) 1) := by
          rw [LinearMap.mem_ker]
          exact Subsingleton.elim _ _
        rw [← les_range_relToAbs hLES X {x₀} 1] at hker
        exact hker
    | succ k =>
      haveI : Subsingleton (SingCohomology ({x₀} : Set X) (k + 1)) :=
        subsingleton_singCohomology_singleton_succ x₀ k
      haveI : Subsingleton (SingCohomology ({x₀} : Set X) (k + 2)) :=
        subsingleton_singCohomology_singleton_succ x₀ (k + 1)
      exact relToAbs_bijective_of_adjacent_subsingleton hLES inferInstance inferInstance

private lemma relToAbsMap_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (q : ℕ)
    (z : RelSingCohomology Y B q) :
    cohomologyMap f q (relToAbsMap Y B q z) =
      relToAbsMap X A q (relCohomologyMap f hf q z) := by
  cases q with
  | zero =>
    apply Subtype.ext; rfl
  | succ m =>
    refine Quotient.inductionOn' z ?_
    intro φ
    rfl

private lemma relCohomologyMap_congr_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : C(X, Y)} (hfg : f = g)
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (q : ℕ) :
    relCohomologyMap f hf q = relCohomologyMap g hg q := by
  subst hfg; rfl

theorem emSpaceSuspInj : EMSpaceSuspInj := by
  intro M n hn ε hε q hq
  letI : TopologicalSpace (M.K n) := M.top n
  letI : TopologicalSpace (M.K (n + 1)) := M.top (n + 1)
  haveI : PathConnectedSpace (M.K n) := M.path_conn n hn
  haveI : PathConnectedSpace (M.K (n + 1)) := M.path_conn (n + 1) (by omega)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (M.K n))
  cases q with
  | zero =>
    intro a b hab
    have hsub : cohomologyMap ε 0 (a - b) = 0 := by rw [map_sub, hab, sub_self]
    let e0 := singCohomologyZeroEquivOfPathConnected (X := M.K (n + 1)) (ε (suspSouth x₀))
    apply sub_eq_zero.mp
    apply e0.injective
    rw [map_zero]
    have hval : (cohomologyMap ε 0 (a - b)).1 (ContinuousMap.const _ (suspSouth x₀)) = 0 := by
      rw [hsub]; rfl
    exact hval
  | succ m =>
    have hq_pos : 1 ≤ m + 1 := by omega
    let b₀ : M.K (n + 1) := ε (suspSouth x₀)
    let b₁ : M.K (n + 1) := ε (suspNorth x₀)
    have hε_mapsTo : Set.MapsTo ε {suspNorth x₀} {b₁} := by
      intro z hz; rcases hz with rfl; rfl
    have hbij_B := relToAbsMap_singleton_bijective b₁ (m + 1) hq_pos
    have hbij_S := relToAbsMap_singleton_bijective (suspNorth x₀) (m + 1) hq_pos
    intro a b hab
    obtain ⟨a', rfl⟩ := hbij_B.2 a
    obtain ⟨b', rfl⟩ := hbij_B.2 b
    have hrel_eq :
        relCohomologyMap ε hε_mapsTo (m + 1) a' =
          relCohomologyMap ε hε_mapsTo (m + 1) b' := by
      apply hbij_S.1
      rw [← relToAbsMap_natural, ← relToAbsMap_natural]
      exact hab
    have hcone_eq :
        relCohomologyMap (ε.comp (coneToSusp (M.K n)))
            (hε_mapsTo.comp (coneToSusp_mapsTo x₀)) (m + 1) a' =
          relCohomologyMap (ε.comp (coneToSusp (M.K n)))
            (hε_mapsTo.comp (coneToSusp_mapsTo x₀)) (m + 1) b' := by
      rw [HopfInvariantOne.Impl.Cohomology.SphereCoho.relCohomologyMap_comp
            ε hε_mapsTo (coneToSusp (M.K n)) (coneToSusp_mapsTo x₀) (m + 1)]
      simp only [LinearMap.comp_apply, hrel_eq]
    have hcomm :
        (pathEval (M.K (n + 1)) b₀).comp (coneToPath ε x₀) = ε.comp (coneToSusp (M.K n)) :=
      pathEval_comp_coneToPath ε x₀
    rw [← relCohomologyMap_congr_eq hcomm
        ((pathEval_mapsTo (M.K (n + 1)) b₀ b₁).comp (coneToPath_mapsTo ε x₀))
        (hε_mapsTo.comp (coneToSusp_mapsTo x₀)) (m + 1)] at hcone_eq
    rw [HopfInvariantOne.Impl.Cohomology.SphereCoho.relCohomologyMap_comp
          (pathEval (M.K (n + 1)) b₀) (pathEval_mapsTo (M.K (n + 1)) b₀ b₁)
          (coneToPath ε x₀) (coneToPath_mapsTo ε x₀) (m + 1)] at hcone_eq
    simp only [LinearMap.comp_apply] at hcone_eq
    have hadj := coneToPathRelInj M n hn x₀ ε hε (m + 1) hq_pos hcone_eq
    have hserre :
        Function.Injective
          (relCohomologyMap (pathEval (M.K (n + 1)) b₀)
            (pathEval_mapsTo (M.K (n + 1)) b₀ b₁) (m + 1)) :=
      pathFibrationTransgressionInj n hn
        (fun k _ hk f g => M.pi_vanish (n + 1) (by omega) k (by omega) f g)
        b₀ b₁ (m + 1) hq
    exact congrArg (relToAbsMap (M.K (n + 1)) {b₁} (m + 1)) (hserre hadj)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInj.Basic
