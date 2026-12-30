import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit

/-!
# Split contracts for `M10M_BROWDER_COUNIT_SD2_COMPLEX`

Factors `FiniteSimpSetSubdivComplex` through finite non-singular simplicial sets:
1. `FiniteSimpSetNonSingReplace` (`M10M_BROWDER_COUNIT_SD2_NONSING_REPLACE`)
2. `NonSingFinSimpSetSubdivComplex` (`M10M_BROWDER_COUNIT_SD2_NONSING_TO_COMPLEX`)
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSd2ComplexSplit

open CategoryTheory
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit

/-- The vertex map `[0] → [n]` selecting the `i`-th vertex. -/
def simpVertexHom {n : ℕ} (i : Fin (n + 1)) :
    SimplexCategory.mk 0 ⟶ SimplexCategory.mk n :=
  SimplexCategory.Hom.mk ⟨fun _ => i, fun _ _ _ => le_refl i⟩

/-- A simplicial set `B` is non-singular if every non-degenerate `n`-simplex has `n + 1`
pairwise distinct vertices. -/
def IsNonSingularSimpSet (B : SimpSet) : Prop :=
  ∀ {n : ℕ} (x : B.obj n), ¬ IsDegenerateSimp B x →
    Function.Injective (fun i : Fin (n + 1) => B.map (simpVertexHom i) x)

/-- Child 1 (`M10M_BROWDER_COUNIT_SD2_NONSING_REPLACE`): every finite simplicial set `A`
homotopy-retracts from a finite non-singular simplicial set `B` via a simplicial map `d : B → A`. -/
def FiniteSimpSetNonSingReplace : Prop :=
  ∀ (A : SimpSet), IsFiniteSimpSet A →
    ∃ (B : SimpSet) (_ : IsFiniteSimpSet B) (_ : IsNonSingularSimpSet B)
      (b : C(GeomReal A, GeomReal B))
      (d : SimpMap B A),
      Nonempty (((geomRealMap d).comp b).Homotopy (ContinuousMap.id (GeomReal A)))

/-- Child 2 (`M10M_BROWDER_COUNIT_SD2_NONSING_TO_COMPLEX`): every finite non-singular simplicial
set `B` homotopy-retracts from a finite ordered abstract simplicial complex `K` via a simplicial
map `d : K → B`. -/
def NonSingFinSimpSetSubdivComplex : Prop :=
  ∀ (B : SimpSet), IsFiniteSimpSet B → IsNonSingularSimpSet B →
    ∃ (K : FinSimpComplex)
      (b : C(GeomReal B, GeomReal (complexSimpSet K)))
      (d : SimpMap (complexSimpSet K) B),
      Nonempty (((geomRealMap d).comp b).Homotopy (ContinuousMap.id (GeomReal B)))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSd2ComplexSplit
