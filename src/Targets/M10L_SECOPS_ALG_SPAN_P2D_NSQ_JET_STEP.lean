import HopfInvariantOne.Specs.SecOpsAlgSpanNsqJetAux
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetStep.Basic

theorem verify_step (hc : HopfInvariantOne.Specs.SecOpsAlgSpan.DualCalc)
    (h : HopfInvariantOne.Specs.SecOpsAlgSpan.MonoCalc)
    (hk : HopfInvariantOne.Specs.SecOpsAlgSpan.NsqKosz)
    (hf : HopfInvariantOne.Specs.SecOpsAlgSpan.NsqFrob) :
    ∀ (J : ℕ), 1 ≤ J →
      (∀ (d : ℕ) (q : HopfInvariantOne.Specs.SteenrodAlgebra.MilnorDual), q ∈ HopfInvariantOne.Specs.SteenrodAlgebra.milnorDegreePiece d →
          (∀ r : ℕ, r + 2 ≤ J → HopfInvariantOne.Specs.SecOpsAlgSpan.dualPartial r q = 0) →
          HopfInvariantOne.Specs.SecOpsAlgSpan.dualPartial J q = 0 →
          ∃ P : HopfInvariantOne.Specs.SteenrodAlgebra.MilnorDual,
            P ∈ HopfInvariantOne.Specs.SteenrodAlgebra.milnorDegreePiece (d + 2 ^ J) ∧
            (∀ k : ℕ, 1 ≤ k → k < 2 ^ J → HopfInvariantOne.Specs.SecOpsAlgSpan.dualContraction k P = 0) ∧
            HopfInvariantOne.Specs.SecOpsAlgSpan.dualPartial J P = q) →
      ∀ (d : ℕ) (q : HopfInvariantOne.Specs.SteenrodAlgebra.MilnorDual), q ∈ HopfInvariantOne.Specs.SteenrodAlgebra.milnorDegreePiece d →
          (∀ r : ℕ, r + 2 ≤ J + 1 → HopfInvariantOne.Specs.SecOpsAlgSpan.dualPartial r q = 0) →
          HopfInvariantOne.Specs.SecOpsAlgSpan.dualPartial (J + 1) q = 0 →
          ∃ P : HopfInvariantOne.Specs.SteenrodAlgebra.MilnorDual,
            P ∈ HopfInvariantOne.Specs.SteenrodAlgebra.milnorDegreePiece (d + 2 ^ (J + 1)) ∧
            (∀ k : ℕ, 1 ≤ k → k < 2 ^ (J + 1) → HopfInvariantOne.Specs.SecOpsAlgSpan.dualContraction k P = 0) ∧
            HopfInvariantOne.Specs.SecOpsAlgSpan.dualPartial (J + 1) P = q :=
  HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetStep.step hc h hk hf
