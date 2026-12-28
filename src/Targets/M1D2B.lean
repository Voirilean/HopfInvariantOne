import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SteenrodMilnorFacts
import HopfInvariantOne.Specs.MilnorPairingMatrix
import HopfInvariantOne.Specs.MilnorSeqFacts
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.TriangularDiag

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.MilnorPairingMatrix
open HopfInvariantOne.Specs.MilnorSeqFacts

/-- Card `M1D2B` (Milnor 1958, Lemma 8 at `p = 2`): diagonal pairings
`P(ξ^R, Sq^{I(R)}) = 1`. -/
theorem verify_m1d2b_milnor_pairing_diag
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    (hFin : MilnorDegreeFinite)
    (hCorr : MilnorAdmissibleCorrespondence)
    (hSeq : MilnorAdmissibleSeqFacts) :
    ∀ r : ℕ+ →₀ ℕ,
      P (milnorMonomial r) (sqMonomial (milnorAdmissibleSeq r)) = 1 :=
  HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.TriangularDiag.milnor_pairing_diag
    P hP hFin hCorr hSeq
