import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.TripleIndex
import Mathlib.LinearAlgebra.Dimension.Finrank
import HopfInvariantOne.Impl.ExtCobar.Part3Indep

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.TripleIndex

theorem verify_m2e4_indep :
    (∀ t : TripleIdx, tripleClass t ≠ 0) →
    (∀ s t : TripleIdx, s ≠ t → tripleWeight s = tripleWeight t →
      tripleClass s ≠ tripleClass t) →
    (∀ s t u : TripleIdx, tripleWeight s = tripleWeight t →
      tripleWeight s = tripleWeight u → s = t ∨ s = u ∨ t = u) →
    LinearIndependent (ZMod 2) tripleClass :=
  HopfInvariantOne.Impl.ExtCobar.Part3Indep.theorem_indep
