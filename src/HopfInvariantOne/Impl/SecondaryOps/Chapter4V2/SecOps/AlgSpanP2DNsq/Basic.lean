import HopfInvariantOne.Specs.SecOpsAlgSpanDualCalc
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqMonoCalc.Basic
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJet.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgSpanP2DNsq

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SecOpsAlgSpan

/-- **Dual exactness for non-square cycles** (Adams 1960, §4.2, Lemma 2.2.1, dual form):
`DualSpanningExactnessOfNonSquare`, reduced to the jet form supplied by the child card
`M10L_SECOPS_ALG_SPAN_P2D_NSQ_JET` on top of the monomial calculus supplied by
`M10L_SECOPS_ALG_SPAN_P2D_NSQ_MONO`.

The reduction is the weakening `2^r < 2^J` for `r ≤ J - 1`: the jet lift `P` is annihilated
by every `∂^k` with `1 ≤ k < 2^J`, hence in particular by `∂^{2^r} = ∂_r` for all `r ≤ J-1`.
-/
theorem ofNonSquare (hc : DualCalc) : DualSpanningExactnessOfNonSquare := by
  intro J d hJ1 q hnsq hqd hlow hJ2
  obtain ⟨P, hPd, hPjet, hPmain⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJet.ofMonoCalc hc
      (HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqMonoCalc.ofDualCalc hc)
      J d hJ1 q hnsq hqd hlow hJ2
  refine ⟨P, hPd, ?_, hPmain⟩
  intro r hr
  exact hPjet (2 ^ r) Nat.one_le_two_pow
    (Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega : r < J))

end HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgSpanP2DNsq
