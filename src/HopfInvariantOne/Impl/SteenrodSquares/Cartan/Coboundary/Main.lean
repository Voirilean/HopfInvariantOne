import HopfInvariantOne.Specs.SteenrodSquaresCartan
import HopfInvariantOne.Specs.SteenrodSquaresCartanComb
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.CombCore
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.Translation

/-!
# Cochain-level Cartan coboundaries for Steenrod's cup-`i` products

This module assembles `CartanCoboundaryStatement` from the two flat children:

* `CombCore.comb_cartan_witness` — the purely combinatorial core: the
  combinatorial Cartan defect on the vertex set `Fin (p + q + K + 1)` admits a
  local witness function of the cocycle data on a single `(p+q+K-1)`-simplex
  (Medina-Mardones, arXiv:1907.12113, Theorem 10 / Appendix A);
* `Translation.comb_to_coboundary` — the analytic translation from the
  combinatorial model to singular cochains.
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary

theorem cartan_defect_coboundary :
    HopfInvariantOne.Specs.SteenrodSquares.CartanCoboundaryStatement :=
  comb_to_coboundary comb_cartan_witness

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary
