import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.CycleExtract
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.PrismChain
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.SkeletonKill

/-!
# Finite Reduced CW Detection for `n`-Connected Spaces

Proves `ReducedCWDetectionStatement`: every nonzero relative cohomology class
`z ∈ H^q(B, {b₁}; ℤ₂)` of an `n`-connected space `B` (`n ≥ 1`) is detected by a
pointed continuous map `f : (X, X.base) → (B, b₁)` from a finite reduced CW complex
`X` with cells only in dimensions `≥ n + 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced

theorem reducedCWDetection : ReducedCWDetectionStatement := by
  intro n _ B _ hB b₁ q z hz
  haveI : PathConnectedSpace B := hB.1
  cases q with
  | zero =>
    exact absurd (relCohomology_zero_eq_zero b₁ z) hz
  | succ m =>
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective (p := LinearMap.range (relCoboundaryToKer B {b₁} m)) z
    obtain ⟨S, hS, hφ⟩ :=
      exists_relMod2Cycle_eval_ne_zero {b₁} m φ
        (fun hmem => hz ((Submodule.Quotient.mk_eq_zero _).mpr hmem))
    let F := mkFaceClosedFamily S
    let st := buildSkeletonState n hB b₁ F (m + 1)
    have hFtop : F.simplices (m + 1) = S := mkFaceClosedFamily_top S
    refine ⟨st.X, st.hCW, st.f, st.hf, ?_⟩
    refine relCohomologyMap_ne_zero_of_cycle_homotopy b₁ st.X st.f st.hf m S hS
      (st.α (m + 1)) (st.α m)
      (fun s hs j => st.α_compat m le_rfl s (hFtop ▸ hs) j)
      (fun τ hτ => by
        rw [st.α_rel m (Nat.le_succ m) τ hτ]
        rintro _ ⟨t, rfl⟩
        exact Set.mem_singleton_iff.mpr rfl)
      (st.H (m + 1)) (st.H m)
      (fun s hs t => st.H0 (m + 1) le_rfl s (hFtop ▸ hs) t)
      (fun s hs t => st.H1 (m + 1) le_rfl s (hFtop ▸ hs) t)
      (fun s hs j r t => st.H_compat m le_rfl s (hFtop ▸ hs) j r t)
      (fun τ hτ r t => st.H_rel m (Nat.le_succ m) τ hτ r t)
      φ hφ

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.Basic
