import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Impl.SteenrodMilnor.AdmissibleSpan

open HopfInvariantOne.Specs.SteenrodAlgebra

/-- Card `M1B` (Serre–Cartan; Adams 1960, §1.2, pp. 21–22): the admissible monomials `Sq^I`
with `∑ I = n` span the degree piece `A_n`. -/
theorem verify_m1b_admissible_span (n : ℕ) :
    Submodule.span (ZMod 2)
      (Set.range (fun I : AdmissibleSeq n =>
        (⟨sqMonomial I.1, Submodule.subset_span ⟨I.1, I.2.2, rfl⟩⟩ : steenrodDegreePiece n))) = ⊤ :=
  HopfInvariantOne.Impl.SteenrodMilnor.AdmissibleSpan.steenrod_admissible_span n
