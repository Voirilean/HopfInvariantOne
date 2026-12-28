import HopfInvariantOne.Specs.MilnorPairingMatrix
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType

open HopfInvariantOne.Specs.MilnorPairingMatrix

/-- Card `M1D1` (Adams 1960, §2.4; Milnor 1958, Theorem 2 at `p = 2`):
degree pieces of `A` and `A*` are finite-dimensional, and degree-`n` Milnor
monomials form a basis of `A*_n`. -/
theorem verify_m1d1_degree_finite :
    HopfInvariantOne.Specs.MilnorPairingMatrix.MilnorDegreeFinite :=
  HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType.milnor_degree_finite

/-- Card `M1D1` (Milnor 1958, Lemma 8 at `p = 2`): the correspondence
`R ↦ I(R)` between Milnor exponents and admissible sequences. -/
theorem verify_m1d1_admissible_correspondence :
    HopfInvariantOne.Specs.MilnorPairingMatrix.MilnorAdmissibleCorrespondence :=
  HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType.milnor_admissible_correspondence
