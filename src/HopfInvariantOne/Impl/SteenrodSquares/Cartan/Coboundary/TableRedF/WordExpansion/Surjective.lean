import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReduction
import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReductionSurj
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjStructure
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjBlock
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjWord
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjCut
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjFaces

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Surjective

open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReductionSurj

theorem tableRedCutQuadruple_surjective (p q K : ℕ) (hK : K ≤ p + q)
    (hpos : 0 < p + q + K) :
    ∀ Q : CartanQuadrupleData (p + q + K + 1),
      tableRedQuadrupleValid p q K Q →
      ∃ d : TableRedCutData p q K, tableRedCutQuadruple p q K d = Q := by
  intro Q hQ
  have hA : SurjStructure p q K Q :=
    SurjStructurePart.surj_structure p q K hK hpos Q hQ
  have hB : SurjBlock p q K Q :=
    SurjBlockPart.surj_block p q K hK hpos Q hQ hA
  have hC : SurjWord p q K Q :=
    SurjWordPart.surj_word p q K hK hpos Q hQ hA hB
  have hD : CutValidClaim p q K Q :=
    SurjCutPart.surj_cut_valid p q K hK hpos Q hQ hA hB hC
  have hE : FacesClaim p q K Q :=
    SurjFacesPart.surj_faces p q K hK hpos Q hQ hA hB hC
  refine ⟨⟨wordIdx p q K Q, ⟨tableCutCand p q K Q, hD⟩⟩, ?_⟩
  obtain ⟨h0, h1, h2, h3, hU, hV⟩ := hE
  simp only [tableRedCutQuadruple, h0, h1, h2, h3, hU, hV, hA.union_A0B0, hA.union_A1B1]

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Surjective
