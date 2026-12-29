import HopfInvariantOne.Specs.SecOpsAlgSpanNsqJetAux
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetBase.Basic

theorem verify_base (hc : HopfInvariantOne.Specs.SecOpsAlgSpan.DualCalc)
    (h : HopfInvariantOne.Specs.SecOpsAlgSpan.MonoCalc)
    (hk : HopfInvariantOne.Specs.SecOpsAlgSpan.NsqKosz)
    (hf : HopfInvariantOne.Specs.SecOpsAlgSpan.NsqFrob) :
    ∀ (d : ℕ) (q : HopfInvariantOne.Specs.SteenrodAlgebra.MilnorDual),
      q ∈ HopfInvariantOne.Specs.SteenrodAlgebra.milnorDegreePiece d →
      HopfInvariantOne.Specs.SecOpsAlgSpan.dualContraction 2 q = 0 →
      ∃ P : HopfInvariantOne.Specs.SteenrodAlgebra.MilnorDual,
        P ∈ HopfInvariantOne.Specs.SteenrodAlgebra.milnorDegreePiece (d + 2) ∧
        (∀ k : ℕ, 1 ≤ k → k < 2 → HopfInvariantOne.Specs.SecOpsAlgSpan.dualContraction k P = 0) ∧
        HopfInvariantOne.Specs.SecOpsAlgSpan.dualContraction 2 P = q :=
  HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetBase.base hc h hk hf
