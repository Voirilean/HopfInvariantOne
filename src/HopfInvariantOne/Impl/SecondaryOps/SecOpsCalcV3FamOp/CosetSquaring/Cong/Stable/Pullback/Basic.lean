import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Pullback.PhiPullback

/-!
# Pullback and `2^{k+2}`-fold desuspension for `M10M_SQFAM_COSET_SQUARING_CONG_STABLE_PULLBACK`

Proves `CosetSquaringStablePullback`: constructs the CW-approximation lift
`g : |Sing(Σ^{2^{k+2}} ℂP^∞)| → E''` and identifies the three universal secondary-operation
pullbacks via `PhiPullback.pullback_three_phis`, defines the desuspended auxiliary classes `ψ j`,
pulls back the universal degree-`5·2^{k+1}` relation on `E''` along `g`, and `2^{k+2}`-fold
desuspends to `H^{3·2^{k+1}}(ℂP^∞; ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Pullback.Basic

open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.IterSusp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.CPDom
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Pullback.Lift
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Pullback.PhiPullback

noncomputable section

private lemma cancel_five_sub {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) (hf : Function.Injective f) {a b c d e : M}
    (h : f a - f b - f c - f e = f d) : a - b - c - d - e = 0 := by
  apply hf
  rw [map_zero, map_sub, map_sub, map_sub, map_sub]
  have h1 := sub_eq_zero.mpr h
  rw [sub_right_comm] at h1
  exact h1

set_option maxHeartbeats 400000 in
theorem cosetSquaringStablePullback : CosetSquaringStablePullback := by
  intro S α σ hS hα hσ ι k hk hk1 d₁ d₂ u₁ u₂ CP hCP alg k'' maps c hc ψ_univ hrel
  have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
  have hp2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; ring
  have hk_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hk1_pos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
  have h1N : d₁.N - 1 = 2 ^ k := by rw [d₁.hNk]; simp
  have h2N : d₂.N - 1 = 2 ^ (k + 1) := by rw [d₂.hNk]; simp
  obtain ⟨g, hg, hphi1, hphi2, hphi3⟩ :=
    pullback_three_phis hS hα hσ hk hk1 u₁ u₂ hCP k'' maps
  let s := 2 ^ (k + 2)
  let Xs := iterSusp s CP.space
  let pX := geomRealCounit Xs
  -- Define desuspended auxiliary classes ψ j on ℂP^∞
  let ψ : (j : Fin alg.numAux) → SingCohomology CP.space (2 * 2 ^ k + (alg.N j - 1)) := fun j =>
    (iterSuspEquiv S σ s (2 * 2 ^ k + (alg.N j - 1)) (by omega)).symm
      (cohomologyCast (by omega : 3 * 2 ^ (k + 1) + (alg.N j - 1) = (2 * 2 ^ k + (alg.N j - 1)) + s)
        ((counitEquiv Xs (3 * 2 ^ (k + 1) + (alg.N j - 1))).symm
          (cohomologyMap g (3 * 2 ^ (k + 1) + (alg.N j - 1)) (ψ_univ j))))
  have hψ : ∀ j : Fin alg.numAux,
      cohomologyMap g (3 * 2 ^ (k + 1) + (alg.N j - 1)) (ψ_univ j) =
        cohomologyMap pX (3 * 2 ^ (k + 1) + (alg.N j - 1))
          (cohomologyCast (by omega : (2 * 2 ^ k + (alg.N j - 1)) + s = 3 * 2 ^ (k + 1) + (alg.N j - 1))
            (iterSuspEquiv S σ s (2 * 2 ^ k + (alg.N j - 1)) (by omega) (ψ j))) := by
    intro j
    dsimp [ψ]
    rw [LinearEquiv.apply_symm_apply, cohomologyCast_comp]
    change _ = counitEquiv Xs (3 * 2 ^ (k + 1) + (alg.N j - 1)) _
    rw [show cohomologyCast (rfl : 3 * 2 ^ (k + 1) + (alg.N j - 1) = 3 * 2 ^ (k + 1) + (alg.N j - 1))
        ((counitEquiv Xs (3 * 2 ^ (k + 1) + (alg.N j - 1))).symm (cohomologyMap g _ (ψ_univ j))) =
        (counitEquiv Xs (3 * 2 ^ (k + 1) + (alg.N j - 1))).symm (cohomologyMap g _ (ψ_univ j)) by rfl]
    exact (LinearEquiv.apply_symm_apply _ _).symm
  -- Pull back hrel along g and desuspend 2^{k+2} times
  refine ⟨g, ψ, hg, hψ, ?_⟩
  suffices hzero :
      (u₂.op).val (2 * 2 ^ (k + 1))
          (cohomologyCast
            (by rw [Nat.pow_succ]; ring : 2 * 2 ^ k + 2 ^ (k + 1) = 2 * 2 ^ (k + 1))
            (S.sq (2 ^ (k + 1)) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)))) -
        cohomologyCast
          (by rw [h1N, h2N, Nat.pow_succ]; ring)
          (α.act (3 * 2 ^ k) ⟨alg.a0k, alg.ha0k⟩ (2 * 2 ^ k + (d₁.N - 1))
            ((u₁.op).val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)))) -
        cohomologyCast
          (by rw [h1N, h2N, Nat.pow_succ]; ring)
          (α.act (2 ^ k) ⟨alg.a0k', alg.ha0k'⟩ (2 * 2 ^ (k + 1) + (d₁.N - 1))
            ((u₁.op).val (2 * 2 ^ (k + 1)) (cupPowEven CP.y (2 ^ (k + 1))))) -
        cohomologyCast
          (by rw [h2N, Nat.pow_succ, Nat.pow_succ]; ring)
          (α.act (2 ^ (k + 2)) ⟨c, hc⟩ (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))) -
        (∑ j : Fin alg.numAux,
          cohomologyCast
            (by
              have h := algN_bounds k hk (alg.N j) (alg.hN_range j)
              omega :
              (2 * 2 ^ k + (alg.N j - 1)) + (2 ^ (k + 2) + 1 - alg.N j) =
                2 * 2 ^ (k + 1) + (d₂.N - 1))
            (α.act (2 ^ (k + 2) + 1 - alg.N j) ⟨alg.b j, alg.hb j⟩
              (2 * 2 ^ k + (alg.N j - 1)) (ψ j))) = 0 by
    rw [hzero]
    exact Submodule.zero_mem _
  rw [sq_two_pow_succ_cupPowEven hCP k]
  have hgrel := congrArg (cohomologyMap g (5 * 2 ^ (k + 1))) hrel
  simp only [map_sub, map_sum, cohomologyMap_cast, ← hα.act_natural] at hgrel
  have ht3 :
      cohomologyCast (by omega : 4 * 2 ^ (k + 1) + (d₂.N - 1) = 5 * 2 ^ (k + 1))
        (cohomologyMap g (4 * 2 ^ (k + 1) + (d₂.N - 1))
          (cohomologyMap maps.f₃ (4 * 2 ^ (k + 1) + (d₂.N - 1))
            (u₂.univ (4 * 2 ^ (k + 1)) (by omega)).φ)) =
      cohomologyMap pX (5 * 2 ^ (k + 1))
        (cohomologyCast (by omega : (2 * 2 ^ (k + 1) + (d₂.N - 1)) + s = 5 * 2 ^ (k + 1))
          (iterSuspEquiv S σ s (2 * 2 ^ (k + 1) + (d₂.N - 1)) (by omega)
            ((u₂.op).val (2 * 2 ^ (k + 1)) (cupPowEven CP.y (2 ^ (k + 1)))))) := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hphi3, cohomologyMap_cast,
      cohomologyCast_comp, ← cohomologyMap_cast]
  have ht1 := pullback_act_term hα hσ.props (by omega) (by omega)
    (by omega : (2 * 2 ^ k + (d₁.N - 1)) + s = 3 * 2 ^ (k + 1) + 2 ^ k)
    (by rw [h1N, h2N, Nat.pow_succ]; ring :
      (2 * 2 ^ k + (d₁.N - 1)) + 3 * 2 ^ k = 2 * 2 ^ (k + 1) + (d₂.N - 1))
    (by omega : (2 * 2 ^ (k + 1) + (d₂.N - 1)) + s = 5 * 2 ^ (k + 1))
    (by omega : (3 * 2 ^ (k + 1) + 2 ^ k) + 3 * 2 ^ k = 5 * 2 ^ (k + 1))
    ⟨alg.a0k, alg.ha0k⟩ ((u₁.op).val (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)))
    (cohomologyCast (by omega : 3 * 2 ^ (k + 1) + (d₁.N - 1) = 3 * 2 ^ (k + 1) + 2 ^ k)
      (cohomologyMap g (3 * 2 ^ (k + 1) + (d₁.N - 1))
        (cohomologyMap maps.f₁ (3 * 2 ^ (k + 1) + (d₁.N - 1))
          (u₁.univ (3 * 2 ^ (k + 1)) (by omega)).φ)))
    (by rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hphi1, cohomologyMap_cast,
      cohomologyCast_comp, ← cohomologyMap_cast])
  have ht2 := pullback_act_term hα hσ.props (by omega) (by omega)
    (by omega : (2 * 2 ^ (k + 1) + (d₁.N - 1)) + s = 4 * 2 ^ (k + 1) + 2 ^ k)
    (by rw [h1N, h2N, Nat.pow_succ]; ring :
      (2 * 2 ^ (k + 1) + (d₁.N - 1)) + 2 ^ k = 2 * 2 ^ (k + 1) + (d₂.N - 1))
    (by omega : (2 * 2 ^ (k + 1) + (d₂.N - 1)) + s = 5 * 2 ^ (k + 1))
    (by omega : (4 * 2 ^ (k + 1) + 2 ^ k) + 2 ^ k = 5 * 2 ^ (k + 1))
    ⟨alg.a0k', alg.ha0k'⟩ ((u₁.op).val (2 * 2 ^ (k + 1)) (cupPowEven CP.y (2 ^ (k + 1))))
    (cohomologyCast (by omega : 4 * 2 ^ (k + 1) + (d₁.N - 1) = 4 * 2 ^ (k + 1) + 2 ^ k)
      (cohomologyMap g (4 * 2 ^ (k + 1) + (d₁.N - 1))
        (cohomologyMap maps.f₂ (4 * 2 ^ (k + 1) + (d₁.N - 1))
          (u₁.univ (4 * 2 ^ (k + 1)) (by omega)).φ)))
    (by rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hphi2, cohomologyMap_cast,
      cohomologyCast_comp, ← cohomologyMap_cast])
  have htAux :
      (∑ j : Fin alg.numAux,
        cohomologyCast
          (by
            have h := algN_bounds k hk (alg.N j) (alg.hN_range j)
            omega :
            (3 * 2 ^ (k + 1) + (alg.N j - 1)) + (2 ^ (k + 2) + 1 - alg.N j) =
              5 * 2 ^ (k + 1))
          (α.act (2 ^ (k + 2) + 1 - alg.N j) ⟨alg.b j, alg.hb j⟩
            (3 * 2 ^ (k + 1) + (alg.N j - 1))
            (cohomologyMap g (3 * 2 ^ (k + 1) + (alg.N j - 1)) (ψ_univ j)))) =
      cohomologyMap pX (5 * 2 ^ (k + 1))
        (cohomologyCast (by omega : (2 * 2 ^ (k + 1) + (d₂.N - 1)) + s = 5 * 2 ^ (k + 1))
          (iterSuspEquiv S σ s (2 * 2 ^ (k + 1) + (d₂.N - 1)) (by omega)
            (∑ j : Fin alg.numAux,
              cohomologyCast
                (by
                  have h := algN_bounds k hk (alg.N j) (alg.hN_range j)
                  omega :
                  (2 * 2 ^ k + (alg.N j - 1)) + (2 ^ (k + 2) + 1 - alg.N j) =
                    2 * 2 ^ (k + 1) + (d₂.N - 1))
                (α.act (2 ^ (k + 2) + 1 - alg.N j) ⟨alg.b j, alg.hb j⟩
                  (2 * 2 ^ k + (alg.N j - 1)) (ψ j))))) := by
    simp only [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := algN_bounds k hk (alg.N j) (alg.hN_range j)
    exact pullback_act_term hα hσ.props (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      ⟨alg.b j, alg.hb j⟩ (ψ j) _ (hψ j)
  have htPrim := pullback_act_term hα hσ.props (by omega) (by omega)
    (by omega : 2 * 2 ^ k + s = 3 * 2 ^ (k + 1))
    (by rw [h2N, Nat.pow_succ, Nat.pow_succ]; ring :
      2 * 2 ^ k + 2 ^ (k + 2) = 2 * 2 ^ (k + 1) + (d₂.N - 1))
    (by omega : (2 * 2 ^ (k + 1) + (d₂.N - 1)) + s = 5 * 2 ^ (k + 1))
    (by omega : 3 * 2 ^ (k + 1) + 2 ^ (k + 2) = 5 * 2 ^ (k + 1))
    ⟨c, hc⟩ (cupPowEven CP.y (2 ^ k))
    (cohomologyMap g (3 * 2 ^ (k + 1))
      (cohomologyMap (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
        (3 * 2 ^ (k + 1)) (ι.ι (3 * 2 ^ (k + 1)))))
    (by rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hg])
  rw [ht3, ht1, ht2, htAux, htPrim] at hgrel
  let F : SingCohomology CP.space (2 * 2 ^ (k + 1) + (d₂.N - 1)) →+
      SingCohomology (GeomReal (singSimpSet Xs)) (5 * 2 ^ (k + 1)) :=
    ((cohomologyMap pX (5 * 2 ^ (k + 1))).toAddMonoidHom.comp
      (cohomologyCast (by omega : (2 * 2 ^ (k + 1) + (d₂.N - 1)) + s = 5 * 2 ^ (k + 1))).toLinearMap.toAddMonoidHom).comp
      (iterSuspEquiv S σ s (2 * 2 ^ (k + 1) + (d₂.N - 1)) (by omega)).toLinearMap.toAddMonoidHom
  have hFinj : Function.Injective F :=
    ((counit_cohomology_bijective Xs (5 * 2 ^ (k + 1))).1.comp
      (cohomologyCast (by omega : (2 * 2 ^ (k + 1) + (d₂.N - 1)) + s = 5 * 2 ^ (k + 1))).injective).comp
      (iterSuspEquiv S σ s (2 * 2 ^ (k + 1) + (d₂.N - 1)) (by omega)).injective
  exact cancel_five_sub F hFinj hgrel

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Pullback.Basic
