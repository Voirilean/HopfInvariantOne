import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SteenrodMilnorFacts
import HopfInvariantOne.Impl.SteenrodMilnor.AdmissibleBasis

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts

/-- Card `M1E` (Serre–Cartan basis theorem; Adams 1960, §1.2, pp. 21–22): the admissible
monomials `Sq^I` with `∑ I = n` are linearly independent in `A_n`. -/
theorem verify_m1e_admissible_linearIndependent
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2) (hP : MilnorPairingProps P)
    (hbijective : ∀ n : ℕ, Function.Bijective (fun (p : milnorDegreePiece n) =>
      (P p.1).comp (steenrodDegreePiece n).subtype))
    (hspan : ∀ n : ℕ,
      Submodule.span (ZMod 2)
      (Set.range (fun I : AdmissibleSeq n =>
        (⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩ : steenrodDegreePiece n))) = ⊤)
    (n : ℕ) :
    LinearIndependent (ZMod 2)
      (fun I : AdmissibleSeq n =>
        (⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩ : steenrodDegreePiece n)) :=
  HopfInvariantOne.Impl.SteenrodMilnor.AdmissibleBasis.steenrod_admissible_linearIndependent
    P hP hbijective hspan n
