import HopfInvariantOne.Specs.SecOpsAlgSpanNsqJetAux
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetStep.Poincare

/-!
# Induction step `J ↦ J + 1` for the jet lifting statement

Card `M10L_SECOPS_ALG_SPAN_P2D_NSQ_JET_STEP`: assuming `DualCalc`, `MonoCalc`, `NsqKosz`
and `NsqFrob`, we prove the induction step `J ↦ J + 1` for the unrestricted jet lifting
statement (J. F. Adams, *On the non-existence of elements of Hopf invariant one*,
Annals of Math. (2) **72** (1960), §4.2 pp. 87–89, Lemma 2.2.1, dual form).

The step is a direct consequence of the full jet exactness statement
`Poincare.jet_exactness`, which is proved in the companion file `Poincare.lean` by
transporting the divided-power contractions through the Milnor conjugation `χ`,
characterising the Frobenius filtration kernel `K_J` monomially, and solving the
resulting Poincaré system bit by bit.
-/

set_option linter.dupNamespace false

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetStep

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SecOpsAlgSpan

/-- **Card `M10L_SECOPS_ALG_SPAN_P2D_NSQ_JET_STEP`**: induction step `J ↦ J + 1` of the
unrestricted jet lifting statement.  We show the conclusion directly from the full jet
exactness theorem `Poincare.jet_exactness`; the induction hypothesis and the auxiliary
calculus bundles are kept as hypotheses to match the target statement. -/
theorem step (hc : HopfInvariantOne.Specs.SecOpsAlgSpan.DualCalc)
    (_h : HopfInvariantOne.Specs.SecOpsAlgSpan.MonoCalc)
    (_hk : HopfInvariantOne.Specs.SecOpsAlgSpan.NsqKosz)
    (_hf : HopfInvariantOne.Specs.SecOpsAlgSpan.NsqFrob) :
    ∀ (J : ℕ), 1 ≤ J →
      (∀ (d : ℕ) (q : HopfInvariantOne.Specs.SteenrodAlgebra.MilnorDual),
          q ∈ HopfInvariantOne.Specs.SteenrodAlgebra.milnorDegreePiece d →
          (∀ r : ℕ, r + 2 ≤ J → HopfInvariantOne.Specs.SecOpsAlgSpan.dualPartial r q = 0) →
          HopfInvariantOne.Specs.SecOpsAlgSpan.dualPartial J q = 0 →
          ∃ P : HopfInvariantOne.Specs.SteenrodAlgebra.MilnorDual,
            P ∈ HopfInvariantOne.Specs.SteenrodAlgebra.milnorDegreePiece (d + 2 ^ J) ∧
            (∀ k : ℕ, 1 ≤ k → k < 2 ^ J →
              HopfInvariantOne.Specs.SecOpsAlgSpan.dualContraction k P = 0) ∧
            HopfInvariantOne.Specs.SecOpsAlgSpan.dualPartial J P = q) →
      ∀ (d : ℕ) (q : HopfInvariantOne.Specs.SteenrodAlgebra.MilnorDual),
          q ∈ HopfInvariantOne.Specs.SteenrodAlgebra.milnorDegreePiece d →
          (∀ r : ℕ, r + 2 ≤ J + 1 →
            HopfInvariantOne.Specs.SecOpsAlgSpan.dualPartial r q = 0) →
          HopfInvariantOne.Specs.SecOpsAlgSpan.dualPartial (J + 1) q = 0 →
          ∃ P : HopfInvariantOne.Specs.SteenrodAlgebra.MilnorDual,
            P ∈ HopfInvariantOne.Specs.SteenrodAlgebra.milnorDegreePiece (d + 2 ^ (J + 1)) ∧
            (∀ k : ℕ, 1 ≤ k → k < 2 ^ (J + 1) →
              HopfInvariantOne.Specs.SecOpsAlgSpan.dualContraction k P = 0) ∧
            HopfInvariantOne.Specs.SecOpsAlgSpan.dualPartial (J + 1) P = q := by
  intro J hJ _ih d q hq_deg hq_low hq_top
  exact Poincare.jet_exactness hc (N := J + 1) (by omega) hq_deg hq_low hq_top

end HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetStep
