import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SteenrodMilnorFacts
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondegenerate

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts

/-- Card `M1D` (Adams 1960, Theorem 2.4.1, p. 43): the Milnor pairing is perfect in each
degree, i.e. `A*_n ≅ Hom(A_n, ℤ₂)` via `p ↦ P p ∘ (steenrodDegreePiece n).subtype`. -/
theorem verify_m1d_milnor_pairing_bijective
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2) (hP : MilnorPairingProps P) (n : ℕ) :
    Function.Bijective (fun (p : milnorDegreePiece n) =>
      (P p.1).comp (steenrodDegreePiece n).subtype) :=
  HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondegenerate.milnor_pairing_bijective P hP n
