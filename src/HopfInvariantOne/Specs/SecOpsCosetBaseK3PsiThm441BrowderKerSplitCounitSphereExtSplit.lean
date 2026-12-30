import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSplit

/-!
# Split contracts for `M10M_BROWDER_KER_SPLIT_COUNIT_SPHERE_EXT`

Decomposes `CounitSphereExtend` (Milnor's relative sphere extension property for
`geomRealCounit B : |Sing(B)| → B`) into three independent obligations:
1. `CompactFactorsThroughFiniteSimpSet` (`M10M_BROWDER_COUNIT_FIN_SUBCOMPLEX`)
2. `FiniteSimpSetSubdivComplex` (`M10M_BROWDER_COUNIT_SD2_COMPLEX`)
3. `SimplicialApproxSphere` (`M10M_BROWDER_COUNIT_SIMP_APPROX`)
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-- A `d`-simplex of a simplicial set `S` is degenerate if it is pulled back along a morphism
`[d] → [m]` with `m < d`. -/
def IsDegenerateSimp (S : SimpSet) {d : ℕ} (x : S.obj d) : Prop :=
  ∃ (m : ℕ), m < d ∧ ∃ (α : SimplexCategory.mk d ⟶ SimplexCategory.mk m) (y : S.obj m),
    S.map α y = x

/-- A simplicial set `S` is finite if it has finitely many simplices in each dimension and all
simplices above some dimension `N` are degenerate. -/
def IsFiniteSimpSet (S : SimpSet) : Prop :=
  (∀ d : ℕ, Finite (S.obj d)) ∧ ∃ N : ℕ, ∀ d > N, ∀ x : S.obj d, IsDegenerateSimp S x

/-- A finite ordered abstract simplicial complex. -/
structure FinSimpComplex : Type 1 where
  V : Type
  [fintypeV : Fintype V]
  [linOrderV : LinearOrder V]
  isSimplex : Finset V → Prop
  isSimplex_mono : ∀ {s t : Finset V}, s ⊆ t → isSimplex t → isSimplex s

attribute [instance] FinSimpComplex.fintypeV FinSimpComplex.linOrderV

/-- The simplicial set associated to a finite ordered abstract simplicial complex `K`:
`n`-simplices are order-preserving maps `Fin (n + 1) →o K.V` whose image is a simplex of `K`. -/
def complexSimpSet (K : FinSimpComplex) : SimpSet where
  obj n := { f : Fin (n + 1) →o K.V // K.isSimplex (Finset.image f Finset.univ) }
  map {m n} α f :=
    ⟨f.1.comp α.toOrderHom, K.isSimplex_mono (by
      intro v hv
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv ⊢
      rcases hv with ⟨i, rfl⟩
      exact ⟨α.toOrderHom i, rfl⟩) f.2⟩
  map_id f := by
    apply Subtype.ext
    ext i
    rfl
  map_comp α β f := by
    apply Subtype.ext
    ext i
    rfl

/-- Child 1 (`M10M_BROWDER_COUNIT_FIN_SUBCOMPLEX`): any continuous map from a compact space `X`
into `|S|` factors through `|A| → |S|` for some finite simplicial set `A`. -/
def CompactFactorsThroughFiniteSimpSet : Prop :=
  ∀ {S : SimpSet} {X : Type} [TopologicalSpace X] [CompactSpace X]
    (g : C(X, GeomReal S)),
    ∃ (A : SimpSet) (_ : IsFiniteSimpSet A) (ι : SimpMap A S) (gA : C(X, GeomReal A)),
      (geomRealMap ι).comp gA = g

/-- Child 2 (`M10M_BROWDER_COUNIT_SD2_COMPLEX`): every finite simplicial set `A` admits a finite
ordered abstract simplicial complex `K`, a continuous map `b : |A| → |K|`, and a simplicial map
`d : K → A` such that `|d| ∘ b` is homotopic to `id_{|A|}`. -/
def FiniteSimpSetSubdivComplex : Prop :=
  ∀ (A : SimpSet), IsFiniteSimpSet A →
    ∃ (K : FinSimpComplex)
      (b : C(GeomReal A, GeomReal (complexSimpSet K)))
      (d : SimpMap (complexSimpSet K) A),
      Nonempty (((geomRealMap d).comp b).Homotopy (ContinuousMap.id (GeomReal A)))

/-- Child 3 (`M10M_BROWDER_COUNIT_SIMP_APPROX`): any continuous map `f : S^j → |K|` into the
realization of a finite ordered simplicial complex `K` is homotopic to `|ψ| ∘ eL` for a
simplicial map `ψ : L → K` on a triangulation `(T, L)` of `(D^{j+1}, S^j)`. -/
def SimplicialApproxSphere : Prop :=
  ∀ (j : ℕ) (K : FinSimpComplex)
    (f : C(Sphere j, GeomReal (complexSimpSet K))),
    ∃ (T L : SimpSet) (ι : SimpMap L T)
      (e : ClosedBall (j + 1) ≃ₜ GeomReal T)
      (eL : Sphere j ≃ₜ GeomReal L),
      (∀ x : Sphere j, e (sphereToClosedBall j x) = geomRealMap ι (eL x)) ∧
      ∃ (ψ : SimpMap L (complexSimpSet K)),
        Nonempty (f.Homotopy ((geomRealMap ψ).comp (eL : C(Sphere j, GeomReal L))))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit
