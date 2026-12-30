import HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.FiberCalc
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Maps.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Serre.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Pullback.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.Basic

/-!
# Reduction proof for `M10M_SQFAM_COSET_SQUARING_CONG_STABLE`

Assembles `CosetSquaringStableRelation` from its four flat, parallel children:
1. `Maps.Basic.cosetSquaringStableMaps` (`CosetSquaringStableMaps`)
2. `Serre.Basic.cosetSquaringStableSerre` (`CosetSquaringStableSerre`)
3. `Pullback.Basic.cosetSquaringStablePullback` (`CosetSquaringStablePullback`)
4. `AuxVanish.Basic.cosetSquaringStableAuxVanish` (`CosetSquaringStableAuxVanish`)
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit

theorem cosetSquaringStableRelation : CosetSquaringStableRelation := by
  intro S α σ hS hα hσ ι k hk d₁ d₂ u₁ u₂ alg
  have hk1 : 3 ≤ k + 1 := by omega
  obtain ⟨⟨k''⟩, hmaps_ex⟩ :=
    Maps.Basic.cosetSquaringStableMaps S α σ hS hα hσ ι k hk hk1
  obtain ⟨maps⟩ := hmaps_ex k'' alg.M d₁ d₂ u₁ u₂
  obtain ⟨hserre_lift, hserre_prim⟩ :=
    Serre.Basic.cosetSquaringStableSerre S α σ hS hα hσ ι k hk k''
  have haux_ex : ∀ j : Fin alg.numAux,
      ∃ ψ : SingCohomology
          (HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
          (3 * 2 ^ (k + 1) + (alg.N j - 1)),
        cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
          (3 * 2 ^ (k + 1) + (alg.N j - 1)) ψ =
          ∑ i : Fin (2 * (k + 1)),
            multiCoefAct S α k (3 * 2 ^ (k + 1)) (alg.N j)
              (by have := algN_bounds k hk (alg.N j) (alg.hN_range j); omega)
              (alg.w j) (alg.hw_deg j) i
              (multiLoopClass S σ ι k (3 * 2 ^ (k + 1))
                (by have := Nat.two_pow_pos (k + 1); omega)
                (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))) i) := fun j => by
    have hb := algN_bounds k hk (alg.N j) (alg.hN_range j)
    exact hserre_lift (alg.N j) hb.1 hb.2 (alg.w j) (alg.hw_deg j) (alg.hw_cyc j)
  choose ψ_univ hψ_fiber using haux_ex
  have hD_fiber :=
    FiberCalc.fiber_diff_eq_zero hα ι k hk hk1 d₁ d₂ u₁ u₂ alg k'' maps ψ_univ hψ_fiber
  obtain ⟨c, hc, hD_eq⟩ := hserre_prim _ hD_fiber
  refine ⟨c, hc, fun CP hCP => ?_⟩
  obtain ⟨g, ψ, hg_base, hψ_pull, hrel⟩ :=
    Pullback.Basic.cosetSquaringStablePullback S α σ hS hα hσ ι k hk hk1
      d₁ d₂ u₁ u₂ CP hCP alg k'' maps c hc ψ_univ hD_eq
  have haux_zero :
      (∑ j : Fin alg.numAux,
        cohomologyCast
          (by
            have h := algN_bounds k hk (alg.N j) (alg.hN_range j)
            have h2 : d₂.N - 1 = 2 ^ (k + 1) := by rw [d₂.hNk]; simp
            have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
            have hp2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; ring
            omega :
            (2 * 2 ^ k + (alg.N j - 1)) + (2 ^ (k + 2) + 1 - alg.N j) =
              2 * 2 ^ (k + 1) + (d₂.N - 1))
          (α.act (2 ^ (k + 2) + 1 - alg.N j) ⟨alg.b j, alg.hb j⟩
            (2 * 2 ^ k + (alg.N j - 1)) (ψ j))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := AuxVanish.Basic.cosetSquaringStableAuxVanish S α σ hS hα hσ ι k hk
      CP hCP k'' g hg_base (alg.N j) (alg.hN_range j) (alg.w j) (alg.hw_deg j) (alg.hw_cyc j)
      (alg.b j) (alg.hb j) (ψ_univ j) (hψ_fiber j) (ψ j) (hψ_pull j)
    rw [hj, map_zero]
  rw [haux_zero, sub_zero] at hrel
  exact hrel

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Basic
