import HopfInvariantOne.Specs.SteenrodSquaresCupI

/-!
# The cochain-level Cartan defect for Steenrod cup-`i` products

For mod 2 singular cocycles `α` of degree `p` and `β` of degree `q`, and an
integer `K` with `K ≤ p + q`, this file defines the cochain-level Cartan defect
`cartanDefect p q K α β` in degree `p + q + K`:

* the cup-`i` square of `α ⌣₀ β` with `i = p + q - K`,
  `(α ⌣₀ β) ⌣_i (α ⌣₀ β)`, and
* the sum over `a + b = K` of `(α ⌣_{p-a} α) ⌣₀ (β ⌣_{q-b} β)`,

written in terms of the explicit subset formula `cupI` of
`HopfInvariantOne.Specs.SteenrodSquaresCupI` (Steenrod 1947, p. 293;
Medina-Mardones, arXiv:1810.06505, §9.1).

The statement `CartanCoboundaryStatement` asserts that this cocycle is a
coboundary whenever `0 < p + q + K`; it is the cochain-level Cartan relation of
A. M. Medina-Mardones, *An effective proof of the Cartan formula: the even
prime*, J. Pure Appl. Algebra 224 (2020), arXiv:1907.12113, Theorem 10,
transcribed to Steenrod's original cup-`i` formula.
-/

namespace HopfInvariantOne.Specs.SteenrodSquares

open HopfInvariantOne.Specs.SingularCohomology

/-- The cochain-level Cartan defect in degree `p + q + K` attached to mod 2
cocycles `α` (degree `p`) and `β` (degree `q`), for `K ≤ p + q`. -/
noncomputable def cartanDefect {X : Type} [TopologicalSpace X]
    (p q K : ℕ) (hK : K ≤ p + q)
    (α : LinearMap.ker (coboundary X p)) (β : LinearMap.ker (coboundary X q)) :
    SingCochain X (p + q + K) :=
  cochainCast (cupISqDeg hK)
      (cupI (p + q - K) (p + q) (p + q)
        (cupI 0 p q α.1 β.1) (cupI 0 p q α.1 β.1)) +
  ∑ a ∈ Finset.range (K + 1),
    if haK : a ≤ K then
      if ha : a ≤ p ∧ K - a ≤ q then
        cochainCast (by omega : (p + a) + (q + (K - a)) = p + q + K)
          (cupCochain (p + a) (q + (K - a))
            (cochainCast (cupISqDeg ha.1) (cupI (p - a) p p α.1 α.1))
            (cochainCast (cupISqDeg ha.2) (cupI (q - (K - a)) q q β.1 β.1)))
      else 0
    else 0

/-- Cochain-level Cartan coboundaries for Steenrod's cup-`i` products
(Medina-Mardones, arXiv:1907.12113, Theorem 10): for positive total degree
`p + q + K`, the Cartan defect is a coboundary in one lower degree. -/
def CartanCoboundaryStatement : Prop :=
  ∀ (hb : CupIBasicBundle) (hc : CupICoboundaryBundle)
    (p q K : ℕ) (hK : K ≤ p + q) (hpos : 0 < p + q + K)
    {X : Type} [TopologicalSpace X]
    (α : LinearMap.ker (coboundary X p)) (β : LinearMap.ker (coboundary X q)),
    ∃ D : SingCochain X (p + q + K - 1),
      cochainCast (by omega : (p + q + K - 1) + 1 = p + q + K)
        (coboundary X (p + q + K - 1) D) = cartanDefect p q K hK α β

end HopfInvariantOne.Specs.SteenrodSquares
