import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LastVertexHomotopy

/-!
# Barycentric Subdivision of Non-Singular Finite Simplicial Sets into Finite Simplicial Complexes

Assembles `sdComplex`, `barycentricMap`, `lastVertexMap`, and `lastVertexHomotopy` to prove
`NonSingFinSimpSetSubdivComplex`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.Basic

open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSd2ComplexSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.PosetComplex
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.BarycentricMap
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.LastVertexHomotopy

theorem nonSingFinSimpSetSubdivComplex : NonSingFinSimpSetSubdivComplex :=
  fun B hBfin hBns =>
    ⟨sdComplex B hBfin,
     barycentricMap B hBfin hBns,
     lastVertexMap B hBfin hBns,
     ⟨lastVertexHomotopy B hBfin hBns⟩⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.Basic
