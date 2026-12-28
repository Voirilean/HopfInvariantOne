import HopfInvariantOne.Specs.SteenrodMilnorFacts
import HopfInvariantOne.Specs.MilnorPairingMatrix
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.Triangular
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.Perfect

/-!
# Perfectness of the Milnor pairing (`M1D`)

Reduction of Adams 1960, Theorem 2.4.1, from the flat children `M1D1`–`M1D3`,
following Milnor 1958, Lemma 8 and Appendix 1.
-/

namespace HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondegenerate

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.MilnorPairingMatrix

theorem milnor_pairing_bijective
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P) (n : ℕ) :
    Function.Bijective (fun (p : milnorDegreePiece n) =>
      (P p.1).comp (steenrodDegreePiece n).subtype) :=
  HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.Perfect.milnor_pairing_bijective_of_triangular
    P hP
    HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType.milnor_degree_finite
    HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType.milnor_admissible_correspondence
    (HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.Triangular.milnor_pairing_triangular
      P hP
      HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType.milnor_degree_finite
      HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.FiniteType.milnor_admissible_correspondence)
    n

end HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondegenerate
