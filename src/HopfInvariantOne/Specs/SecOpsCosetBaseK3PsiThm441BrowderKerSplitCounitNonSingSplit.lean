import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSd2ComplexSplit

/-!
# Split contracts for `M10M_BROWDER_COUNIT_SD2_NONSING_REPLACE`

Decomposes `FiniteSimpSetNonSingReplace` through the fat geometric realization `FatReal A` (`‖A‖`)
and the fat barycentric subdivision `fatBarySimpSet A` (`N(Δ_+ ↓ A)`):
1. `FatBarySubdivStatement` (`M10M_BROWDER_NONSING_FAT_BARY`):
   barycentric subdivision map `e : ‖A‖ → |N(Δ_+ ↓ A)|` with `|d_A| ∘ e ≃ p_A`.
2. `FatRealSectionStatement` (`M10M_BROWDER_NONSING_FAT_SECTION`):
   homotopy right inverse `s : |A| → ‖A‖` to `p_A : ‖A‖ → |A|` for finite `A`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitNonSingSplit

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSd2ComplexSplit

/-- Gluing relation for the fat geometric realization `‖A‖` (gluing only along injective
simplicial operators). -/
inductive FatRealRel (A : SimpSet) :
    (Σ p : (Σ n : ℕ, A.obj n), StdSimplex p.1) →
    (Σ p : (Σ n : ℕ, A.obj n), StdSimplex p.1) → Prop
  | glue {m n : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
      (hα : Function.Injective α.toOrderHom)
      (x : A.obj n) (t : StdSimplex m) :
      FatRealRel A ⟨⟨m, A.map α x⟩, t⟩ ⟨⟨n, x⟩, SimplexCategory.toTop.map α t⟩

/-- The fat geometric realization `‖A‖` of a simplicial set `A`. -/
def FatReal (A : SimpSet) : Type := Quot (FatRealRel A)

instance instTopologicalSpaceFatReal (A : SimpSet) : TopologicalSpace (FatReal A) :=
  inferInstanceAs (TopologicalSpace (Quot (FatRealRel A)))

/-- Canonical projection `p_A : ‖A‖ → |A|` from the fat realization to the thin realization. -/
def fatRealProj (A : SimpSet) : C(FatReal A, GeomReal A) where
  toFun := Quot.lift (fun p => Quot.mk (GeomRealRel A) p) (by
    intro a b hab
    cases hab with
    | glue α _ x t => exact Quot.sound (GeomRealRel.glue α x t))
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk

/-- An `n`-simplex of the fat barycentric subdivision `N(Δ_+ ↓ A)`: a composable chain of
injective simplicial operators compatible with simplices of `A`. -/
structure FatBarySimplex (A : SimpSet) (n : ℕ) : Type where
  dims : Fin (n + 1) → ℕ
  simplices : ∀ i : Fin (n + 1), A.obj (dims i)
  morph : ∀ {i j : Fin (n + 1)}, i ≤ j →
    (SimplexCategory.mk (dims i) ⟶ SimplexCategory.mk (dims j))
  morph_inj : ∀ {i j : Fin (n + 1)} (h : i ≤ j), Function.Injective (morph h).toOrderHom
  morph_id : ∀ (i : Fin (n + 1)), morph (le_refl i) = 𝟙 (SimplexCategory.mk (dims i))
  morph_comp : ∀ {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k),
    morph hij ≫ morph hjk = morph (hij.trans hjk)
  compat : ∀ {i j : Fin (n + 1)} (h : i ≤ j), A.map (morph h) (simplices j) = simplices i

/-- The fat barycentric subdivision simplicial set `N(Δ_+ ↓ A)`. -/
def fatBarySimpSet (A : SimpSet) : SimpSet where
  obj n := FatBarySimplex A n
  map {m n} α x :=
    { dims := fun i => x.dims (α.toOrderHom i)
      simplices := fun i => x.simplices (α.toOrderHom i)
      morph := fun h => x.morph (α.toOrderHom.monotone h)
      morph_inj := fun h => x.morph_inj (α.toOrderHom.monotone h)
      morph_id := fun i => x.morph_id (α.toOrderHom i)
      morph_comp := fun hij hjk => x.morph_comp (α.toOrderHom.monotone hij) (α.toOrderHom.monotone hjk)
      compat := fun h => x.compat (α.toOrderHom.monotone h) }
  map_id x := by cases x; rfl
  map_comp α β x := by cases x; rfl

/-- The simplicial operator `[n] → [x.dims (Fin.last n)]` sending vertex `i` to the last vertex
of `x.dims i` mapped into `x.dims (Fin.last n)`. -/
def fatBaryLastVertexHom {A : SimpSet} {n : ℕ} (x : FatBarySimplex A n) :
    SimplexCategory.mk n ⟶ SimplexCategory.mk (x.dims (Fin.last n)) :=
  SimplexCategory.Hom.mk
    ⟨fun i => (x.morph (Fin.le_last i)).toOrderHom (Fin.last (x.dims i)), by
      intro i j hij
      dsimp only
      have hcomp := x.morph_comp hij (Fin.le_last j)
      have h1 : (x.morph (Fin.le_last i)).toOrderHom (Fin.last (x.dims i)) =
          (x.morph (Fin.le_last j)).toOrderHom
            ((x.morph hij).toOrderHom (Fin.last (x.dims i))) := by
        rw [← hcomp]
        rfl
      rw [h1]
      exact (x.morph (Fin.le_last j)).toOrderHom.monotone (Fin.le_last _)⟩

/-- The canonical last-vertex simplicial map `d_A : N(Δ_+ ↓ A) → A`. -/
def fatBaryLastVertex (A : SimpSet) : SimpMap (fatBarySimpSet A) A where
  toFun n x := A.map (fatBaryLastVertexHom x) (x.simplices (Fin.last n))
  naturality {m n} α x := by
    dsimp only [fatBarySimpSet]
    set jLast : Fin (n + 1) := α.toOrderHom (Fin.last m)
    have hcompat : A.map (x.morph (Fin.le_last jLast)) (x.simplices (Fin.last n)) =
        x.simplices jLast := x.compat (Fin.le_last jLast)
    rw [← hcompat, ← A.map_comp, ← A.map_comp]
    congr 1
    ext i
    have hcomp := x.morph_comp (α.toOrderHom.monotone (Fin.le_last i)) (Fin.le_last jLast)
    change ((x.morph (Fin.le_last jLast)).toOrderHom
      ((x.morph (α.toOrderHom.monotone (Fin.le_last i))).toOrderHom
        (Fin.last (x.dims (α.toOrderHom i))))).1 =
      ((x.morph (Fin.le_last (α.toOrderHom i))).toOrderHom
        (Fin.last (x.dims (α.toOrderHom i)))).1
    rw [← hcomp]
    rfl

/-- Child 1 (`M10M_BROWDER_NONSING_FAT_BARY`): barycentric subdivision map
`e : ‖A‖ → |N(Δ_+ ↓ A)|` whose composition with `|d_A|` is homotopic to `p_A : ‖A‖ → |A|`. -/
def FatBarySubdivStatement : Prop :=
  ∀ (A : SimpSet),
    ∃ (e : C(FatReal A, GeomReal (fatBarySimpSet A))),
      Nonempty (((geomRealMap (fatBaryLastVertex A)).comp e).Homotopy (fatRealProj A))

/-- Child 2 (`M10M_BROWDER_NONSING_FAT_SECTION`): for any finite simplicial set `A`,
the projection `p_A : ‖A‖ → |A|` admits a homotopy section `s : |A| → ‖A‖`. -/
def FatRealSectionStatement : Prop :=
  ∀ (A : SimpSet), IsFiniteSimpSet A →
    ∃ (s : C(GeomReal A, FatReal A)),
      Nonempty (((fatRealProj A).comp s).Homotopy (ContinuousMap.id (GeomReal A)))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitNonSingSplit
