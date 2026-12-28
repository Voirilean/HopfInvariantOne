import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SteenrodMilnorFacts
import HopfInvariantOne.Specs.MilnorPairingMatrix
import HopfInvariantOne.Specs.MilnorSeqFacts
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.TriangularBelow

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.MilnorPairingMatrix
open HopfInvariantOne.Specs.MilnorSeqFacts

/-- Card `M1D2C` (Milnor 1958, Lemma 8 at `p = 2`): pairings vanish
strictly below the diagonal in the right-lex order. -/
theorem verify_m1d2c_milnor_pairing_below
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    (hFin : MilnorDegreeFinite)
    (hCorr : MilnorAdmissibleCorrespondence)
    (hSeq : MilnorAdmissibleSeqFacts) :
    ∀ r s : ℕ+ →₀ ℕ,
      milnorExponentDeg r = milnorExponentDeg s →
      lexLtFromRight (milnorAdmissibleSeq s) (milnorAdmissibleSeq r) →
      P (milnorMonomial r) (sqMonomial (milnorAdmissibleSeq s)) = 0 :=
  HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.TriangularBelow.milnor_pairing_below
    P hP hFin hCorr hSeq
