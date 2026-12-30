import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection.SkelFiltration

/-!
# Homotopy Section of `fatRealProj` for Finite-Dimensional Simplicial Sets

Proves `fatRealProj_isHtpyEquiv_of_bounded` by strong induction on skeletal dimension `N` using the
Brown–tom Dieck–Kamps gluing lemma (`gluing_isHtpyEquiv`) applied to the skeletal pushouts
`sk_{k+1} A = sk_k A ∪_{⨆ ∂Δ^{k+1}} (⨆ Δ^{k+1})`, and derives `fatRealSection`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitNonSingSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection

/-- For any simplicial set `A` with all simplices in dimension `> N` degenerate,
the projection `fatRealProj A : ‖A‖ → |A|` is a homotopy equivalence. -/
theorem fatRealProj_isHtpyEquiv_of_bounded (N : ℕ) :
    ∀ (A : SimpSet), (∀ d > N, ∀ x : A.obj d, IsDegenerate A x) →
      IsHtpyEquiv (fatRealProj A) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro A hA
    have hskel : ∀ k ≤ N, IsHtpyEquiv (fatRealProj (skelSimpSet A k)) := by
      intro k hk
      induction k with
      | zero => exact skel_zero_isHtpyEquiv A
      | succ k ihk =>
        have hkN : k < N := hk
        have hB : IsHtpyEquiv (fatRealProj (skelSimpSet A k)) := ihk (Nat.le_of_lt hkN)
        have hbdry : IsHtpyEquiv (fatRealProj (bdrySimpSet (k + 1))) :=
          ih k hkN (bdrySimpSet (k + 1)) (bdrySimpSet_deg_gt k)
        have hC : IsHtpyEquiv (fatRealProj
            (sigmaSimpSet (fun _ : NonDeg A (k + 1) => bdrySimpSet (k + 1)))) :=
          fatRealProj_sigma_isHtpyEquiv _ fun _ => hbdry
        have hD : IsHtpyEquiv (fatRealProj
            (sigmaSimpSet (fun _ : NonDeg A (k + 1) => stdSimpSet (k + 1)))) :=
          fatRealProj_sigma_isHtpyEquiv _ fun _ => fatRealProj_stdSimpSet_isHtpyEquiv (k + 1)
        have hpo := skel_simpPushout A k
        have hiF : HasHEP (fatRealMap (skelAttachIncl A k)) :=
          fatReal_hep_of_sub (skelAttachIncl A k) (fun n p₁ p₂ h => by
            rcases p₁ with ⟨y₁, f₁⟩; rcases p₂ with ⟨y₂, f₂⟩
            dsimp only [skelAttachIncl, sigmaSimpMap, bdryIncl] at h
            obtain ⟨hy, hf⟩ := Sigma.mk.inj_iff.mp h
            subst hy; exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq hf))))
        have hiG : HasHEP (geomRealMap (skelAttachIncl A k)) :=
          geomReal_hep_sigma (fun _ : NonDeg A (k + 1) => bdryIncl (k + 1))
            (fun _ => geomReal_hep_bdry (k + 1))
        exact gluing_isHtpyEquiv hpo.fatRealPushout hpo.geomRealPushout hiF hiG
          (fatRealProj _) (fatRealProj _) (fatRealProj _) (fatRealProj _)
          (fun c => by
            have := congrArg (fun f : C(_, _) => f c) (fatRealProj_natural (skelAttachMap A k))
            exact this)
          (fun c => by
            have := congrArg (fun f : C(_, _) => f c) (fatRealProj_natural (skelAttachIncl A k))
            exact this)
          (fun b => by
            have := congrArg (fun f : C(_, _) => f b) (fatRealProj_natural (skelSubIncl A k))
            exact this)
          (fun d => by
            have := congrArg (fun f : C(_, _) => f d) (fatRealProj_natural (skelCellMap A k))
            exact this)
          hB hC hD
    exact skel_top_isHtpyEquiv hA (hskel N le_rfl)

/-- Every finite simplicial set `A` admits a continuous homotopy section `s : |A| → ‖A‖`
of `fatRealProj A : ‖A‖ → |A|`. -/
theorem fatRealSection : FatRealSectionStatement := by
  intro A hAfin
  rcases hAfin.2 with ⟨N, hN⟩
  have hdeg : ∀ d > N, ∀ x : A.obj d, IsDegenerate A x := fun d hd x => by
    obtain ⟨m, hm, α, y, hy⟩ := hN d hd x
    exact ⟨m, α, y, hm, hy⟩
  obtain ⟨s, _, hsR⟩ := fatRealProj_isHtpyEquiv_of_bounded N A hdeg
  exact ⟨s, hsR⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.FatSection.Basic
