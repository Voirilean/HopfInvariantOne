import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.TripleIndex
import HopfInvariantOne.Impl.ExtCobar.Part3NonzeroCaseA
import HopfInvariantOne.Impl.ExtCobar.Part3NonzeroCaseB
import HopfInvariantOne.Impl.ExtCobar.Part3NonzeroCaseC

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.TripleIndex

namespace HopfInvariantOne.Impl.ExtCobar.Part3Nonzero

/-- Adams (1960), Theorem 2.5.1(3) and Lemma 2.5.1(i): every surviving triple
product `h_k h_j h_i` is nonzero in `H^3(A)`.

The proof is the exhaustive trichotomy on the gap `j - i` for an admissible
triple `(i, j, k)`: since `j >= i` and `j != i + 1`, either `j = i`,
`j = i + 2`, or `j >= i + 3`. -/
theorem theorem_nonzero : ∀ t : TripleIdx, tripleClass t ≠ 0 := by
  intro t
  have h := t.2
  simp only [AllowedTriple] at h
  obtain ⟨hij, hjk, hji, hkj, hA, hB⟩ := h
  by_cases h1 : t.1.2.1 = t.1.1
  · exact HopfInvariantOne.Impl.ExtCobar.Part3NonzeroCaseA.theorem_caseA t h1
  · by_cases h2 : t.1.2.1 = t.1.1 + 2
    · exact HopfInvariantOne.Impl.ExtCobar.Part3NonzeroCaseB.theorem_caseB t h2
    · have h3 : t.1.1 + 3 ≤ t.1.2.1 := by omega
      exact HopfInvariantOne.Impl.ExtCobar.Part3NonzeroCaseC.theorem_caseC t h3

end HopfInvariantOne.Impl.ExtCobar.Part3Nonzero
