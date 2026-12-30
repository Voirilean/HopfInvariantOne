import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSd2ComplexSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingReplace.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.NonSingToComplex.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.Basic

open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSd2ComplexSplit

private def simpMapComp {S T U : SimpSet} (g : SimpMap T U) (f : SimpMap S T) : SimpMap S U where
  toFun n x := g.toFun n (f.toFun n x)
  naturality α x := by
    dsimp only
    rw [f.naturality, g.naturality]

private theorem geomRealMap_comp {S T U : SimpSet} (g : SimpMap T U) (f : SimpMap S T) :
    geomRealMap (simpMapComp g f) = (geomRealMap g).comp (geomRealMap f) := by
  ext x
  refine Quot.inductionOn x fun p => ?_
  simp [geomRealMap, simpMapComp]

theorem finiteSimpSetSubdivComplex : FiniteSimpSetSubdivComplex := by
  intro A hAfin
  rcases NonSingReplace.Basic.finiteSimpSetNonSingReplace A hAfin with
    ⟨B, hBfin, hBns, b₁, d₁, ⟨H₁⟩⟩
  rcases NonSingToComplex.Basic.nonSingFinSimpSetSubdivComplex B hBfin hBns with
    ⟨K, b₂, d₂, ⟨H₂⟩⟩
  refine ⟨K, b₂.comp b₁, simpMapComp d₁ d₂, ⟨?_⟩⟩
  let Hmid : ((geomRealMap (simpMapComp d₁ d₂)).comp (b₂.comp b₁)).Homotopy
      ((geomRealMap d₁).comp b₁) :=
    { toFun := fun p => geomRealMap d₁ (H₂ (p.1, b₁ p.2))
      continuous_toFun :=
        (geomRealMap d₁).continuous.comp
          (H₂.continuous.comp (continuous_fst.prod_mk (b₁.continuous.comp continuous_snd)))
      map_zero_left := fun x => by
        dsimp only
        rw [H₂.apply_zero, geomRealMap_comp]
        rfl
      map_one_left := fun x => by
        dsimp only
        rw [H₂.apply_one]
        rfl }
  exact Hmid.trans H₁

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.Sd2Complex.Basic
