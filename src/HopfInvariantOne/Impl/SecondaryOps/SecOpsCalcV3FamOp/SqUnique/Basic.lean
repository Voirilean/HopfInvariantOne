import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqSuspSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.Basic
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInj.Basic

/-!
# Steenrod–Epstein uniqueness of mod 2 Steenrod squares

Reduces `SteenrodSquaresUnique` to:
1. `emSpaceFamily_nonempty` (`M10M_SQFAM_SQ_UNIQUE_EM_EXIST`): existence of a family of mod 2
   Eilenberg–MacLane spaces `K(ℤ₂, n)` with CW-approximation representability and suspension maps.
2. `emSpaceSuspInj` (`M10M_SQFAM_SQ_UNIQUE_SUSP_INJ`): injectivity of the suspension-adjoint
   pullback `ε^* : H^q(K(ℤ₂, n+1); ℤ₂) → H^q(Σ K(ℤ₂, n); ℤ₂)` for `q ≤ 2n + 1`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUnique.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqSuspSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
open HopfInvariantOne.Impl.SteenrodSquares.Adem
open HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq
open HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInj.Basic

private lemma sq_eq_pointwise (M : EMSpaceFamily) (hInj : EMSpaceSuspInj)
    (S₁ S₂ : SteenrodSquareOperations)
    (h₁ : SteenrodSquaresAxioms S₁) (h₂ : SteenrodSquaresAxioms S₂) :
    ∀ (n k : ℕ) {X : Type} [TopologicalSpace X] (x : SingCohomology X n),
      S₁.sq k n x = S₂.sq k n x := by
  intro n
  induction n with
  | zero =>
    intro k X _ x
    cases k with
    | zero =>
      rw [h₁.sq_zero 0 x, h₂.sq_zero 0 x]
    | succ k =>
      rw [h₁.sq_instability (k + 1) x (by omega), h₂.sq_instability (k + 1) x (by omega)]
  | succ m ih =>
    cases m with
    | zero =>
      intro k X _ x
      by_cases hk0 : k = 0
      · subst hk0
        rw [h₁.sq_zero 1 x, h₂.sq_zero 1 x]
      · by_cases hk1 : k = 1
        · subst hk1
          rw [h₁.sq_degree_eq_cup 1 x, h₂.sq_degree_eq_cup 1 x]
        · rw [h₁.sq_instability k x (by omega), h₂.sq_instability k x (by omega)]
    | succ r =>
      set n := r + 1 with hn_def
      have hn : 1 ≤ n := by omega
      intro k X _ x
      by_cases hgt : n + 1 < k
      · rw [h₁.sq_instability k x hgt, h₂.sq_instability k x hgt]
      · by_cases heq : k = n + 1
        · subst heq
          rw [h₁.sq_degree_eq_cup (n + 1) x, h₂.sq_degree_eq_cup (n + 1) x]
        · have hle : k ≤ n := by omega
          letI := M.top n
          letI := M.top (n + 1)
          obtain ⟨Y, instY, p, f, hp_inj, hpf⟩ := M.rep (n + 1) (by omega) x
          apply hp_inj (n + 1 + k)
          rw [← h₁.natural k p (n + 1) x, ← h₂.natural k p (n + 1) x, hpf,
              h₁.natural k f (n + 1) (M.ι (n + 1)), h₂.natural k f (n + 1) (M.ι (n + 1))]
          congr 1
          obtain ⟨ε, hε_ne⟩ := M.susp_map n hn
          have hε_eq :
              cohomologyMap ε (n + 1) (M.ι (n + 1)) = suspCohomMap (X := M.K n) n (M.ι n) := by
            obtain ⟨u, hu⟩ := (suspCohomMap_bijective (X := M.K n) n hn).2
              (cohomologyMap ε (n + 1) (M.ι (n + 1)))
            rcases M.h_n_span n hn u with rfl | rfl
            · exfalso
              rw [map_zero] at hu
              exact hε_ne hu.symm
            · exact hu.symm
          apply hInj M n hn ε hε_ne (n + 1 + k) (by omega)
          rw [← h₁.natural k ε (n + 1) (M.ι (n + 1)), ← h₂.natural k ε (n + 1) (M.ι (n + 1)),
              hε_eq, ← suspCohomMap_sq S₁ h₁ k n hn (M.ι n),
              ← suspCohomMap_sq S₂ h₂ k n hn (M.ι n), ih k (M.ι n)]

theorem steenrodSquaresUnique : SteenrodSquaresUnique := by
  intro S₁ S₂ h₁ h₂
  obtain ⟨M⟩ := emSpaceFamily_nonempty
  cases S₁
  cases S₂
  congr 1
  funext k X instX n
  ext x
  exact sq_eq_pointwise M emSpaceSuspInj _ _ h₁ h₂ n k x

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUnique.Basic
