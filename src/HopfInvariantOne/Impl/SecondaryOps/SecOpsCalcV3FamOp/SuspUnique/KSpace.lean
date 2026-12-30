import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.DeltaReal

/-!
# Simplicial cocycle model `KSpace n` for `K(ℤ₂, n)` and explicit classifying maps

Defines the Δ-set of mod 2 simplicial `n`-cocycles `KSimplex n q` on `Δ^q`, its geometric
realization `KSpace n`, and the explicit classifying map
`classifyMap φ hφ : C(DeltaReal X, KSpace n)` for any singular `n`-cocycle `φ` on any space `X`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology

/-- Simplicial mod 2 `n`-cocycles on the standard `q`-simplex `Δ^q` (indexed by strictly
increasing maps `Fin (n + 1) ↪o Fin (q + 1)`). -/
structure KSimplex (n q : ℕ) where
  val : (Fin (n + 1) ↪o Fin (q + 1)) → ZMod 2
  cocycle : ∀ τ : Fin (n + 2) ↪o Fin (q + 1),
    ∑ i : Fin (n + 2), val ((Fin.succAboveOrderEmb i).trans τ) = 0

@[ext]
lemma KSimplex.ext {n q : ℕ} {c₁ c₂ : KSimplex n q} (h : c₁.val = c₂.val) : c₁ = c₂ := by
  cases c₁; cases c₂; congr

/-- The `j`-th face map `KSimplex n (q + 1) → KSimplex n q`. -/
def kFace (n q : ℕ) (j : Fin (q + 2)) (c : KSimplex n (q + 1)) : KSimplex n q where
  val α := c.val (α.trans (Fin.succAboveOrderEmb j))
  cocycle τ := by
    have h := c.cocycle (τ.trans (Fin.succAboveOrderEmb j))
    convert h using 1

/-- Pre-quotient space `Σ q, DiscreteIdx (KSimplex n q) × StdSimplex q`. -/
abbrev KSpacePre (n : ℕ) : Type :=
  Σ (q : ℕ), DiscreteIdx (KSimplex n q) × StdSimplex q

/-- Elementary face gluing relation on `KSpacePre n`. -/
inductive KSpaceRel (n : ℕ) : KSpacePre n → KSpacePre n → Prop
  | face (q : ℕ) (c : KSimplex n (q + 1)) (j : Fin (q + 2)) (t : StdSimplex q) :
      KSpaceRel n
        ⟨q, ⟨kFace n q j c⟩, t⟩
        ⟨q + 1, ⟨c⟩, faceMap j t⟩

/-- Geometric realization of the Δ-set `KSimplex n`. -/
def KSpace (n : ℕ) : Type :=
  Quot (KSpaceRel n)

instance instTopologicalSpaceKSpace (n : ℕ) : TopologicalSpace (KSpace n) :=
  inferInstanceAs (TopologicalSpace (Quot (KSpaceRel n)))

/-- Canonical `q`-simplex `Δ^q → KSpace n` indexed by `c : KSimplex n q`. -/
noncomputable def kLift (n q : ℕ) (c : KSimplex n q) : SingSimplex (KSpace n) q where
  toFun t := Quot.mk (KSpaceRel n) ⟨q, ⟨c⟩, t⟩
  continuous_toFun :=
    continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_const.prod_mk continuous_id))

lemma kLift_comp_faceMap (n q : ℕ) (c : KSimplex n (q + 1)) (j : Fin (q + 2)) :
    (kLift n (q + 1) c).comp (faceMap j) = kLift n q (kFace n q j c) := by
  ext t
  exact (Quot.sound (KSpaceRel.face q c j t)).symm

/-- Continuous map `Δ^p → Δ^q` induced by an order embedding `Fin (p + 1) ↪o Fin (q + 1)`. -/
noncomputable def embSimplexMap {p q : ℕ} (α : Fin (p + 1) ↪o Fin (q + 1)) :
    C(StdSimplex p, StdSimplex q) :=
  SimplexCategory.toTop.map (SimplexCategory.mkHom (OrderEmbedding.toOrderHom α))

lemma embSimplexMap_trans {p q r : ℕ} (α : Fin (p + 1) ↪o Fin (q + 1))
    (β : Fin (q + 1) ↪o Fin (r + 1)) :
    embSimplexMap (α.trans β) = (embSimplexMap β).comp (embSimplexMap α) := by
  change SimplexCategory.toTop.map (SimplexCategory.mkHom (OrderEmbedding.toOrderHom (α.trans β))) =
    SimplexCategory.toTop.map (SimplexCategory.mkHom (OrderEmbedding.toOrderHom α)) ≫
      SimplexCategory.toTop.map (SimplexCategory.mkHom (OrderEmbedding.toOrderHom β))
  rw [← Functor.map_comp]
  rfl

lemma embSimplexMap_succAbove {q : ℕ} (j : Fin (q + 2)) :
    embSimplexMap (Fin.succAboveOrderEmb j) = faceMap j :=
  rfl

/-- Identity order embedding `Fin (n + 1) ↪o Fin (n + 1)`. -/
def reflOrderEmb (n : ℕ) : Fin (n + 1) ↪o Fin (n + 1) :=
  RelEmbedding.refl (· ≤ ·)

lemma embSimplexMap_refl (n : ℕ) :
    embSimplexMap (reflOrderEmb n) = ContinuousMap.id (StdSimplex n) := by
  change SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk n)) = ContinuousMap.id (StdSimplex n)
  rw [SimplexCategory.toTop.map_id]
  rfl

/-- Pull back a singular `n`-cocycle `φ` on `X` along a `q`-simplex `σ : Δ^q → X` to obtain a
simplicial `n`-cocycle on `Δ^q`. -/
noncomputable def classifySimplex {X : Type} [TopologicalSpace X] {n : ℕ}
    (φ : SingCochain X n) (hφ : coboundary X n φ = 0) (q : ℕ) (σ : SingSimplex X q) :
    KSimplex n q where
  val α := φ (σ.comp (embSimplexMap α))
  cocycle τ := by
    have h0 := congrFun hφ (σ.comp (embSimplexMap τ))
    change ∑ i : Fin (n + 2), φ ((σ.comp (embSimplexMap τ)).comp (faceMap i)) = 0 at h0
    convert h0 using 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only
    rw [embSimplexMap_trans, embSimplexMap_succAbove, ContinuousMap.comp_assoc]

lemma classifySimplex_face {X : Type} [TopologicalSpace X] {n : ℕ}
    (φ : SingCochain X n) (hφ : coboundary X n φ = 0) (q : ℕ)
    (σ : SingSimplex X (q + 1)) (j : Fin (q + 2)) :
    kFace n q j (classifySimplex φ hφ (q + 1) σ) =
      classifySimplex φ hφ q (σ.comp (faceMap j)) := by
  ext α
  change φ (σ.comp (embSimplexMap (α.trans (Fin.succAboveOrderEmb j)))) =
    φ ((σ.comp (faceMap j)).comp (embSimplexMap α))
  rw [embSimplexMap_trans, embSimplexMap_succAbove, ContinuousMap.comp_assoc]

/-- Explicit continuous classifying map `DeltaReal X → KSpace n` for any singular `n`-cocycle
`φ` on `X`. -/
noncomputable def classifyMap {X : Type} [TopologicalSpace X] {n : ℕ}
    (φ : SingCochain X n) (hφ : coboundary X n φ = 0) :
    C(DeltaReal X, KSpace n) where
  toFun := Quot.lift
    (fun p : DeltaRealPre X =>
      Quot.mk (KSpaceRel n) ⟨p.1, ⟨classifySimplex φ hφ p.1 p.2.1.val⟩, p.2.2⟩)
    (by
      intro a b h
      cases h with
      | face q σ i t =>
        dsimp only
        rw [← classifySimplex_face φ hφ q σ i]
        exact Quot.sound (KSpaceRel.face q (classifySimplex φ hφ (q + 1) σ) i t))
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    refine continuous_sigma (fun q => ?_)
    refine continuous_quot_mk.comp (continuous_sigmaMk.comp ?_)
    have h1 : Continuous (fun d : DiscreteIdx (SingSimplex X q) =>
        DiscreteIdx.mk (classifySimplex φ hφ q d.val)) := continuous_of_discreteTopology
    exact (h1.comp continuous_fst).prod_mk continuous_snd

lemma classifyMap_comp_lift {X : Type} [TopologicalSpace X] {n : ℕ}
    (φ : SingCochain X n) (hφ : coboundary X n φ = 0) (q : ℕ) (σ : SingSimplex X q) :
    (classifyMap φ hφ).comp (deltaRealLift X q σ) =
      kLift n q (classifySimplex φ hφ q σ) := by
  ext t
  rfl

lemma classifySimplex_self_val {X : Type} [TopologicalSpace X] {n : ℕ}
    (φ : SingCochain X n) (hφ : coboundary X n φ = 0) (σ : SingSimplex X n) :
    (classifySimplex φ hφ n σ).val (reflOrderEmb n) = φ σ := by
  change φ (σ.comp (embSimplexMap (reflOrderEmb n))) = φ σ
  rw [embSimplexMap_refl]
  rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique
