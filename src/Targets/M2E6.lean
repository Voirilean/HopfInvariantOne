import HopfInvariantOne.Specs.TripleIndex
import HopfInvariantOne.Impl.ExtCobar.Part3WeightMult

open HopfInvariantOne.Specs.TripleIndex

theorem verify_m2e6_weight_mult :
    ∀ s t u : TripleIdx, tripleWeight s = tripleWeight t →
      tripleWeight s = tripleWeight u → s = t ∨ s = u ∨ t = u :=
  HopfInvariantOne.Impl.ExtCobar.Part3WeightMult.theorem_weight_mult
