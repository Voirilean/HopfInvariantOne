import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SteenrodMilnorFacts
import HopfInvariantOne.Specs.MilnorPairingMatrix
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.Triangular

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.MilnorPairingMatrix

/-- Card `M1D2` (Milnor 1958, Lemma 8 at `p = 2`): any pairing satisfying
`MilnorPairingProps` is triangular against the monomials `ξ^R` and the
admissible squares `Sq^{I(S)}`. -/
theorem verify_m1d2_milnor_pairing_triangular
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    (hFin : MilnorDegreeFinite)
    (hCorr : MilnorAdmissibleCorrespondence) :
    MilnorPairingTriangular P :=
  HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.Triangular.milnor_pairing_triangular
    P hP hFin hCorr
