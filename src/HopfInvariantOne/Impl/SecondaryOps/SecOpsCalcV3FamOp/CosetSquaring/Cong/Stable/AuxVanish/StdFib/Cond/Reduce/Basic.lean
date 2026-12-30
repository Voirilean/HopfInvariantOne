import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishStdFibCondSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Reduce.StageLift
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Reduce.StageMapLower
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Reduce.StageMapUpper
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Reduce.BaseDiff
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Pullback.Lift

/-!
# Proof of `M10M_SQFAM_COSET_SQ_AUXVANISH_STDFIB_REDUCE`

Reduces `AuxStdCycleVanish` (multi-stage fibration vanishing on `E''`) to
`∀ r ≥ 2, TwoStageStdCycleVanishAt r` given `AuxStableEMSpan`.

For `isUpper = false` we take `p = k - 1`, `s = 2^{k+2}` (so `4·2^p + s = 3·2^{k+1}`);
for `isUpper = true` we take `p = k`, `s = 2^{k+2}` (so `4·2^p + s = 4·2^{k+1}`).
In both cases:
1. `StageLift.build_twoStage_lift` produces `(k_z, φ_z)` over `K(ℤ₂, 4·2^p + s)`.
2. `StageMap.build_f_lower` / `build_f_upper` produces `f : E'' → E_z` matching the
   fiber restriction of `η_univ`.
3. `BaseDiff.base_diff_pullback_eq_zero` shows `g^*(η_univ - cast (f^* φ_z)) = 0`.
4. Applying `TwoStageStdCycleVanishAt r` to `g_z = f ∘ g` and `cast η` yields `η = 0`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Reduce.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishStdFibCondSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.IterSusp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.CPDom
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Reduce.StageLift
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Reduce.StageMapLower
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Reduce.StageMapUpper
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Reduce.BaseDiff
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Pullback.Lift

noncomputable section

private lemma cohomologyCast_eq_iff_zero {X : Type} [TopologicalSpace X] {a b : ℕ}
    (h : a = b) (x : SingCohomology X a) :
    cohomologyCast h x = 0 → x = 0 := by
  subst h; exact id

private lemma sq_cast_helper {S : SteenrodSquareOperations} {X : Type} [TopologicalSpace X]
    {a b : ℕ} (hab : a = b) (d : ℕ) (x : SingCohomology X a) :
    S.sq d b (cohomologyCast hab x) = cohomologyCast (congrArg (· + d) hab) (S.sq d a x) := by
  subst hab; rfl

/-- Main target theorem (`M10M_SQFAM_COSET_SQ_AUXVANISH_STDFIB_REDUCE`). -/
theorem auxStdFibReduceToTwoStage : AuxStdFibReduceToTwoStage := by
  intro hEMSpan hTwoStage S α σ hS hα hσ ι k hk CP hCP k'' g hg M r hr_lo hr_hi isUpper
    z hz_deg hz_supp hz_cyc η_univ hη_fiber η hη
  let m : ℕ := 3 * 2 ^ (k + 1)
  let s : ℕ := 2 ^ (k + 2)
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h2r_pos : 0 < 2 ^ r := Nat.two_pow_pos r
  have h2r_lt : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by omega) hr_hi
  have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
  have hp2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; ring
  cases isUpper
  · -- Lower case (`isUpper = false`): `p = k - 1`, `n = 4 * 2^(k-1) + s = 3 * 2^(k+1)`
    let p : ℕ := k - 1
    have hp_ge2 : 2 ≤ p := by dsimp [p]; omega
    have hrp : r ≤ p := by dsimp [p]; omega
    have hp_succ : p + 1 = k := by dsimp [p]; omega
    have h2p_eq : 2 * 2 ^ p = 2 ^ k := by
      have : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [Nat.pow_succ]; ring
      rw [hp_succ] at this; exact this.symm
    let n : ℕ := 4 * 2 ^ p + s
    have hn_eq : n = 3 * 2 ^ (k + 1) := by dsimp [n, s]; omega
    have hn_pos : 1 ≤ n := by omega
    obtain ⟨k_z, hk_z, φ_z, hφ_fiber⟩ :=
      build_twoStage_lift hS hα hσ ι n r hn_pos z hz_deg hz_cyc
    obtain ⟨f, hf_base, hf_fiber⟩ :=
      build_f_lower hα hσ ι k M k'' r hr_lo hr_hi z hz_deg n hn_eq k_z hk_z φ_z hφ_fiber
    let d : ℕ := auxStdDeg k r false - 1
    have hd_eq : d = 2 ^ r := by
      dsimp [d]; unfold auxStdDeg; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    have hdeg_f : n + (2 ^ r + 1 - 1) = 3 * 2 ^ (k + 1) + d := by dsimp [d]; omega
    let D : SingCohomology
        (HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
        (3 * 2 ^ (k + 1) + d) :=
      η_univ - cohomologyCast hdeg_f (cohomologyMap f (n + (2 ^ r + 1 - 1)) φ_z)
    have hD_fiber : cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
        (3 * 2 ^ (k + 1) + d) D = 0 := by
      dsimp only [D]
      rw [map_sub, cohomologyMap_cast, hη_fiber, hf_fiber, sub_self]
    have hD_pull : cohomologyMap g (3 * 2 ^ (k + 1) + d) D = 0 :=
      base_diff_pullback_eq_zero hEMSpan hS hα hσ ι k hk hCP k'' g hg d
        (by omega) (by omega) (by omega) D hD_fiber
    have hfg_eq : cohomologyCast hdeg_f (cohomologyMap (f.comp g) (n + (2 ^ r + 1 - 1)) φ_z) =
        cohomologyMap g (3 * 2 ^ (k + 1) + d) η_univ := by
      dsimp only [D] at hD_pull
      rw [map_sub, cohomologyMap_cast, ← LinearMap.comp_apply, ← cohomologyMap_comp] at hD_pull
      exact (sub_eq_zero.mp hD_pull).symm
    have hη_deg : 2 * 2 ^ k + d = 4 * 2 ^ p + 2 ^ r := by omega
    let η' : SingCohomology CP.space (4 * 2 ^ p + 2 ^ r) := cohomologyCast hη_deg η
    have hbase_gz :
        cohomologyMap ((homotopyFiberProj _ _).comp (f.comp g)) n (ι.ι n) =
          cohomologyMap (geomRealCounit (iterSusp s CP.space)) n
            (cohomologyCast
              (by rw [Nat.pow_succ]; ring : 2 * 2 ^ (p + 1) + s = n)
              (iterSuspEquiv S σ s (2 * 2 ^ (p + 1))
                (by have := Nat.two_pow_pos (p + 1); omega) (cupPowEven CP.y (2 ^ (p + 1))))) := by
      have hassoc : (homotopyFiberProj _ _).comp (f.comp g) =
          ((homotopyFiberProj _ _).comp f).comp g := by ext _; rfl
      rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply, hf_base, cohomologyMap_cast,
        ← LinearMap.comp_apply, ← cohomologyMap_comp, hg, ← cohomologyMap_cast, cohomologyCast_comp]
      congr 1
      have hcup : ∀ (q : ℕ) (hq : q = k) (h1 : 2 * 2 ^ k + s = n) (h2 : 2 * 2 ^ q + s = n),
          cohomologyCast h1 (iterSuspEquiv S σ s (2 * 2 ^ k) (by omega) (cupPowEven CP.y (2 ^ k))) =
          cohomologyCast h2 (iterSuspEquiv S σ s (2 * 2 ^ q) (by subst hq; omega)
            (cupPowEven CP.y (2 ^ q))) := by
        intro q hq h1 h2; subst hq; rfl
      exact hcup (p + 1) hp_succ _ _
    have hφ_gz :
        cohomologyMap (f.comp g) (n + (2 ^ r + 1 - 1)) φ_z =
          cohomologyMap (geomRealCounit (iterSusp s CP.space)) (n + (2 ^ r + 1 - 1))
            (cohomologyCast
              (by omega : 4 * 2 ^ p + 2 ^ r + s = n + (2 ^ r + 1 - 1))
              (iterSuspEquiv S σ s (4 * 2 ^ p + 2 ^ r) (by omega) η')) := by
      apply (cohomologyCast hdeg_f).injective
      rw [hfg_eq, hη, ← cohomologyMap_cast, cohomologyCast_comp]
      dsimp only [η']
      rw [iterSuspEquiv_cast σ s hη_deg (by omega), cohomologyCast_comp]
    have hη'_zero : η' = 0 :=
      hTwoStage r hr_lo S α σ hS hα hσ ι CP hCP p hp_ge2 hrp s z hz_deg hz_supp hz_cyc
        k_z hk_z φ_z hφ_fiber (f.comp g) hbase_gz η' hφ_gz
    exact cohomologyCast_eq_iff_zero hη_deg η hη'_zero
  · -- Upper case (`isUpper = true`): `p = k`, `n = 4 * 2^k + s = 4 * 2^(k+1)`
    let p : ℕ := k
    have hp_ge2 : 2 ≤ p := by dsimp [p]; omega
    have hrp : r ≤ p := by dsimp [p]; omega
    let n : ℕ := 4 * 2 ^ p + s
    have hn_eq : n = 4 * 2 ^ (k + 1) := by dsimp [n, p, s]; omega
    have hn_pos : 1 ≤ n := by omega
    obtain ⟨k_z, hk_z, φ_z, hφ_fiber⟩ :=
      build_twoStage_lift hS hα hσ ι n r hn_pos z hz_deg hz_cyc
    obtain ⟨f, hf_base, hf_fiber⟩ :=
      build_f_upper hS hα hσ ι k M k'' r hr_lo hr_hi z hz_deg n hn_eq k_z hk_z φ_z hφ_fiber
    let d : ℕ := auxStdDeg k r true - 1
    have hd_eq : d = 2 ^ (k + 1) + 2 ^ r := by
      dsimp [d]; unfold auxStdDeg; simp only [↓reduceIte]; omega
    have hdeg_f : n + (2 ^ r + 1 - 1) = 3 * 2 ^ (k + 1) + d := by dsimp [d]; omega
    let D : SingCohomology
        (HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1)))))
        (3 * 2 ^ (k + 1) + d) :=
      η_univ - cohomologyCast hdeg_f (cohomologyMap f (n + (2 ^ r + 1 - 1)) φ_z)
    have hD_fiber : cohomologyMap (homotopyFiberIncl k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))
        (3 * 2 ^ (k + 1) + d) D = 0 := by
      dsimp only [D]
      rw [map_sub, cohomologyMap_cast, hη_fiber, hf_fiber, sub_self]
    have hD_pull : cohomologyMap g (3 * 2 ^ (k + 1) + d) D = 0 :=
      base_diff_pullback_eq_zero hEMSpan hS hα hσ ι k hk hCP k'' g hg d
        (by omega) (by omega) (by omega) D hD_fiber
    have hfg_eq : cohomologyCast hdeg_f (cohomologyMap (f.comp g) (n + (2 ^ r + 1 - 1)) φ_z) =
        cohomologyMap g (3 * 2 ^ (k + 1) + d) η_univ := by
      dsimp only [D] at hD_pull
      rw [map_sub, cohomologyMap_cast, ← LinearMap.comp_apply, ← cohomologyMap_comp] at hD_pull
      exact (sub_eq_zero.mp hD_pull).symm
    have hη_deg : 2 * 2 ^ k + d = 4 * 2 ^ p + 2 ^ r := by dsimp [p]; omega
    let η' : SingCohomology CP.space (4 * 2 ^ p + 2 ^ r) := cohomologyCast hη_deg η
    have hbase_gz :
        cohomologyMap ((homotopyFiberProj _ _).comp (f.comp g)) n (ι.ι n) =
          cohomologyMap (geomRealCounit (iterSusp s CP.space)) n
            (cohomologyCast
              (by rw [Nat.pow_succ]; ring : 2 * 2 ^ (p + 1) + s = n)
              (iterSuspEquiv S σ s (2 * 2 ^ (p + 1))
                (by have := Nat.two_pow_pos (p + 1); omega) (cupPowEven CP.y (2 ^ (p + 1))))) := by
      have hassoc : (homotopyFiberProj _ _).comp (f.comp g) =
          ((homotopyFiberProj _ _).comp f).comp g := by ext _; rfl
      rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply, hf_base,
        ← LinearMap.comp_apply, ← cohomologyMap_comp, cohomologyMap_cast, ← hS.natural, hg,
        hS.natural, sq_cast_helper,
        ← iterSuspEquiv_sq hσ.props s (2 ^ (k + 1)) (2 * 2 ^ k) (by omega),
        ← cohomologyMap_cast, cohomologyCast_comp, cohomologyCast_comp,
        ← sq_two_pow_succ_cupPowEven hCP k,
        iterSuspEquiv_cast σ s (by rw [Nat.pow_succ]; ring : 2 * 2 ^ k + 2 ^ (k + 1) = 2 * 2 ^ (k + 1))
          (by omega),
        cohomologyCast_comp]
    have hφ_gz :
        cohomologyMap (f.comp g) (n + (2 ^ r + 1 - 1)) φ_z =
          cohomologyMap (geomRealCounit (iterSusp s CP.space)) (n + (2 ^ r + 1 - 1))
            (cohomologyCast
              (by omega : 4 * 2 ^ p + 2 ^ r + s = n + (2 ^ r + 1 - 1))
              (iterSuspEquiv S σ s (4 * 2 ^ p + 2 ^ r) (by omega) η')) := by
      apply (cohomologyCast hdeg_f).injective
      rw [hfg_eq, hη, ← cohomologyMap_cast, cohomologyCast_comp]
      dsimp only [η']
      rw [iterSuspEquiv_cast σ s hη_deg (by omega), cohomologyCast_comp]
    have hη'_zero : η' = 0 :=
      hTwoStage r hr_lo S α σ hS hα hσ ι CP hCP p hp_ge2 hrp s z hz_deg hz_supp hz_cyc
        k_z hk_z φ_z hφ_fiber (f.comp g) hbase_gz η' hφ_gz
    exact cohomologyCast_eq_iff_zero hη_deg η hη'_zero

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Reduce.Basic
