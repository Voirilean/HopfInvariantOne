import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSpanSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_KUNNETH_SPAN_FIN`

Decomposes `Step23E8FiniteCohom` into two flat, independent proof obligations:
1. `LoopEMProdFiniteCohom`: finiteness of `H^q(Ω(∏_{r : Fin (J + 1)} emSpace (f r)); ℤ₂)`
   when `f r ≥ 2`.
2. `HofibSimpFiniteCohom`: finiteness of `H^q(HomotopyFiber kMap b₀; ℤ₂)` for `q ≤ N`
   when `S` has finite `k`-simplices in every degree and `Ω(K, b₀)` has finite mod-2
   singular cohomology in degrees `≤ N`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSpanFinSplit

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_KUNNETH_SPAN_FIN_LOOP`):
the based loop space of any finite nonempty product of `emSpace (f r)` (`f r ≥ 2`)
has finite mod-2 singular cohomology in every degree. -/
def LoopEMProdFiniteCohom : Prop :=
  ∀ (J : ℕ) (f : Fin (J + 1) → ℕ), (∀ r, 2 ≤ f r) →
    ∀ (b₀ : ∀ r : Fin (J + 1), emSpace (f r)) (q : ℕ),
      Finite (SingCohomology (LoopSpace (∀ r : Fin (J + 1), emSpace (f r)) b₀) q)

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_KUNNETH_SPAN_FIN_FIBER`):
if `S` is a simplicial set with finite `k`-simplices in every degree `k` and
`kMap : GeomReal S → K` maps into a path-connected space `K` whose based loop space
has finite mod-2 singular cohomology in all degrees `≤ N`, then `HomotopyFiber kMap b₀`
has finite mod-2 singular cohomology in all degrees `≤ N`. -/
def HofibSimpFiniteCohom : Prop :=
  ∀ (S : SimpSet), (∀ k : ℕ, Finite (S.obj k)) →
    ∀ {K : Type} [TopologicalSpace K] [PathConnectedSpace K]
      (kMap : C(GeomReal S, K)) (b₀ : K) (N : ℕ),
      (∀ q ≤ N, Finite (SingCohomology (LoopSpace K b₀) q)) →
      ∀ q ≤ N, Finite (SingCohomology (HomotopyFiber kMap b₀) q)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSpanFinSplit
