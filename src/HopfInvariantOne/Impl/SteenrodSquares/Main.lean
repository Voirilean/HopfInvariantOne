import HopfInvariantOne.Specs.SteenrodSquares
import HopfInvariantOne.Specs.SteenrodSquaresCupI
import HopfInvariantOne.Impl.SteenrodSquares.CupI.Main
import HopfInvariantOne.Impl.SteenrodSquares.Coboundary.Main
import HopfInvariantOne.Impl.SteenrodSquares.Basic.Main
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Main
import HopfInvariantOne.Impl.SteenrodSquares.Adem.Main
import HopfInvariantOne.Impl.SteenrodSquares.AdemNotPowTwo.Main

/-!
# Assembly of milestone `M4`

This module is the *reduction layer* of the flat proof-carrying split of the
milestone card `M4` (*Steenrod squares on mod 2 singular cohomology and Adem's
theorem for `n ≠ 2^r`*, Adams 1960, §1.2, §3.5). It assembles the milestone
from the six independently proved `PROOF` child cards:

| child card | provides |
| --- | --- |
| `M4A1` | `CupIBasicBundle` (`⌣₀ = cupCochain`, naturality, `φ ⌣_n φ = φ`, vanishing for `i > p+q`) |
| `M4A2` | `CupICoboundaryBundle` (Steenrod coboundary formula and cocycle property) |
| `M4B` | `∃ S, SteenrodBasicAxioms S ∧ SqAgreesWithCupI hc S` |
| `M4C` | `SteenrodCartanAxiom S` for any `S` agreeing with the cup-`i` construction |
| `M4D` | `SteenrodAdemAxiom S` for any `S` agreeing with the cup-`i` construction |
| `M4E` | `AdemNotPowTwo S` for any `S` satisfying the Steenrod square axioms |

No new mathematics happens here: the four blocks are combined into the record
`SteenrodSquaresAxioms` by `SteenrodSquaresAxioms.mk'` and then into
`SteenrodSquaresStatement`.
-/

open HopfInvariantOne.Specs.SteenrodSquares

namespace HopfInvariantOne.Impl.SteenrodSquares.Main

/-- The basic cochain-level properties of `cupI`, proved by child card `M4A1`. -/
private theorem cupIBasic : CupIBasicBundle :=
  HopfInvariantOne.Impl.SteenrodSquares.CupI.cupIBasicBundle

/-- The Steenrod coboundary formula for `cupI`, proved by child card `M4A2`. -/
private theorem cupICob : CupICoboundaryBundle :=
  HopfInvariantOne.Impl.SteenrodSquares.Coboundary.cupICoboundaryBundle

/-- Steenrod squares are the cup-`i` squares, proved by child card `M4B`. -/
private theorem cupISquares :
    ∃ S : SteenrodSquareOperations,
      SteenrodBasicAxioms S ∧ SqAgreesWithCupI cupICob S :=
  HopfInvariantOne.Impl.SteenrodSquares.Basic.basic_steenrodSquares cupIBasic cupICob

/-- The Cartan formula, proved by child card `M4C`. -/
private theorem cartanFormula (S : SteenrodSquareOperations)
    (hS : SqAgreesWithCupI cupICob S) : SteenrodCartanAxiom S :=
  HopfInvariantOne.Impl.SteenrodSquares.Cartan.cartan_formula cupIBasic cupICob S hS

/-- The Adem relations, proved by child card `M4D`. -/
private theorem ademRelations (S : SteenrodSquareOperations)
    (hS : SqAgreesWithCupI cupICob S) : SteenrodAdemAxiom S :=
  HopfInvariantOne.Impl.SteenrodSquares.Adem.adem_relations cupIBasic cupICob S hS

/-- Adem's vanishing theorem for `n ≠ 2^r`, proved by child card `M4E`. -/
private theorem ademNotPowTwo (S : SteenrodSquareOperations)
    (hS : SteenrodSquaresAxioms S) : AdemNotPowTwo S :=
  HopfInvariantOne.Impl.SteenrodSquares.AdemNotPowTwo.adem_notPowTwo S hS

/-- Milestone `M4`: existence of the mod 2 Steenrod squares on singular cohomology
with all standard axioms, together with Adem's vanishing theorem for indices `n`
that are not a power of `2` (Adams 1960, §1.2, §3.5). -/
theorem steenrodSquaresStatement : SteenrodSquaresStatement := by
  obtain ⟨S, hbasic, hS⟩ := cupISquares
  have hax : SteenrodSquaresAxioms S :=
    SteenrodSquaresAxioms.mk' hbasic (cartanFormula S hS) (ademRelations S hS)
  exact ⟨S, hax, ademNotPowTwo S hax⟩

end HopfInvariantOne.Impl.SteenrodSquares.Main
