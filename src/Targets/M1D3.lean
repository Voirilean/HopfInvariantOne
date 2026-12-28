import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SteenrodMilnorFacts
import HopfInvariantOne.Specs.MilnorPairingMatrix
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.Perfect

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.MilnorPairingMatrix

/-- Card `M1D3` (Adams 1960, Theorem 2.4.1; Milnor 1958, Lemma 8): a
triangular Milnor pairing is perfect in each degree. -/
theorem verify_m1d3_milnor_pairing_bijective_of_triangular
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    (hFin : MilnorDegreeFinite)
    (hCorr : MilnorAdmissibleCorrespondence)
    (hTri : MilnorPairingTriangular P)
    (n : ℕ) :
    Function.Bijective (fun (p : milnorDegreePiece n) =>
      (P p.1).comp (steenrodDegreePiece n).subtype) :=
  HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.Perfect.milnor_pairing_bijective_of_triangular
    P hP hFin hCorr hTri n
