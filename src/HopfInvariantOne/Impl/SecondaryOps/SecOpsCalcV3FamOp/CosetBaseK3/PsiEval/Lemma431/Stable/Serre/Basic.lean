import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSerreSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.Lifts.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.Basic

/-!
# Reduction for `M10M_SQFAM_COSET_BASE_K3_PSI_L431_STABLE_SERRE`

Assembles `Lemma431StableSerre` from:
1. `Lemma431StableSerreLifts` (Serre lifts `θ₀, θ₁, θ₂` and `ker(incl*) ⊆ im(proj*)` in `H²⁴`),
2. `Lemma431StableSerreEMSpan` (`H²⁴(K(ℤ₂, 14); ℤ₂) = A₁₀ · ι₁₄`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.Basic

open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSerreSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.Lifts.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.Basic

theorem lemma431StableSerre : Lemma431StableSerre := by
  intro S α σ hS hα hσ ι ψ
  obtain ⟨hθ₀, hθ₁, hθ₂, hker⟩ := lemma431StableSerreLifts S σ hS hσ ι ψ
  refine ⟨hθ₀, hθ₁, hθ₂, fun D hD => ?_⟩
  obtain ⟨b, hb⟩ := hker D hD
  obtain ⟨c, hc, hbc⟩ := lemma431StableSerreEMSpan S α hS hα ι b
  exact ⟨c, hc, by rw [hb, hbc]⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.Basic
