import HopfInvariantOne.Specs.SteenrodMilnorFacts
import HopfInvariantOne.Specs.MilnorPairingMatrix
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.SeqFacts
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.TriangularDiag
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.TriangularBelow

/-!
# Triangular Milnor pairing matrix (`M1D2`)

Reduction of Milnor 1958, Lemma 8 at `p = 2` (Appendix 1) from the flat
children `M1D2A`–`M1D2C`.
-/

namespace HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.Triangular

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.MilnorPairingMatrix

theorem milnor_pairing_triangular
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    (hFin : MilnorDegreeFinite)
    (hCorr : MilnorAdmissibleCorrespondence) :
    MilnorPairingTriangular P where
  diag :=
    HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.TriangularDiag.milnor_pairing_diag
      P hP hFin hCorr
      HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.SeqFacts.milnor_admissible_seq_facts
  below :=
    HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.TriangularBelow.milnor_pairing_below
      P hP hFin hCorr
      HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.SeqFacts.milnor_admissible_seq_facts

end HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.Triangular
