import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProdHomeo
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealT2
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.Main

/-!
# Skeleta, Fiberwise Mod-2 Action, and Closed Embedding of the Fiber

Proves:
- `skSet S M`, compactness of finite skeleta for levelwise finite simplicial sets,
- generalized Tube Lemma `isQuotientMap_prod_map_id`,
- interior-point uniqueness `eq_of_mk_eq_interior`,
- global mod-2 addition `pathAddFun n : GeomReal (pathEM n) → GeomReal (pathEM n) → GeomReal (pathEM n)`
  which is continuous on `skSet (pathEM n) L × GeomReal (pathEM n)`,
- `isClosedEmbedding_fiberIncl` and `mem_range_fiberIncl_iff`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.SimplexFactor
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.NormalForm
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProdHomeo
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexRad
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealT2

/-- The `M`-skeleton of `GeomReal S` (definitionally equal to `Compact.Main.sk S M`). -/
def skSet (S : SimpSet) (M : ℕ) : Set (GeomReal S) :=
  { y | ∃ (d : ℕ) (_ : d ≤ M) (x : S.obj d) (t : StdSimplex d),
    Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩ = y }

lemma geomReal_compact_subset_skSet (S : SimpSet) (K : Set (GeomReal S)) (hK : IsCompact K) :
    ∃ M : ℕ, K ⊆ skSet S M :=
  geomRealCompactSkel S K hK

lemma mem_skSet_iff (S : SimpSet) (M : ℕ) (y : GeomReal S) :
    y ∈ skSet S M ↔ (normMap S y).dim ≤ M := by
  constructor
  · rintro ⟨d, hd, x, t, rfl⟩; exact le_trans (normMap_dim_le_of_mk S d x t) hd
  · intro hle; exact ⟨(normMap S y).dim, hle, (normMap S y).simplex, (normMap S y).pt, mk_normMap S y⟩

lemma skSet_mono {S : SimpSet} {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) : skSet S M₁ ⊆ skSet S M₂ := by
  intro y hy; rw [mem_skSet_iff] at hy ⊢; exact le_trans hy h

/-- Disjoint union of all cells of dimension `≤ M`. -/
abbrev SkPre (S : SimpSet) (M : ℕ) : Type :=
  Σ p : (Σ d : Fin (M + 1), S.obj d.1), StdSimplex p.1.1

/-- Quotient surjection from `SkPre S M` onto `skSet S M`. -/
def skQuot (S : SimpSet) (M : ℕ) : SkPre S M → skSet S M :=
  fun q => ⟨Quot.mk (GeomRealRel S) ⟨⟨q.1.1.1, q.1.2⟩, q.2⟩,
    ⟨q.1.1.1, Nat.le_of_lt_succ q.1.1.2, q.1.2, q.2, rfl⟩⟩

lemma continuous_skQuot (S : SimpSet) (M : ℕ) : Continuous (skQuot S M) :=
  Continuous.subtype_mk
    (continuous_sigma fun p => ((geomRealUnit S).toFun p.1.1 p.2 : C(StdSimplex p.1.1, GeomReal S)).continuous) _

lemma surjective_skQuot (S : SimpSet) (M : ℕ) : Function.Surjective (skQuot S M) := by
  rintro ⟨y, d, hd, x, t, rfl⟩
  exact ⟨⟨⟨⟨d, Nat.lt_succ_of_le hd⟩, x⟩, t⟩, rfl⟩

lemma finite_simplexHom_high (a b : ℕ) : Finite (SimplexCategory.mk a ⟶ SimplexCategory.mk b) :=
  Finite.of_injective (fun α : SimplexCategory.mk a ⟶ SimplexCategory.mk b =>
    (α.toOrderHom : Fin (a + 1) → Fin (b + 1))) (by
    intro α β h
    apply SimplexCategory.Hom.ext; ext i
    exact congrArg Fin.val (congrFun h i))

instance instFiniteEMCochain (n m : ℕ) : Finite (EMCochain n m) := by
  haveI := finite_simplexHom_high n m
  unfold EMCochain; infer_instance

instance instFiniteEMCocycle (n m : ℕ) : Finite (EMCocycle n m) := by
  haveI := finite_simplexHom_high n m
  unfold EMCocycle; infer_instance

lemma compactSpace_skPre (S : SimpSet) (hfin : ∀ d, Finite (S.obj d)) (M : ℕ) :
    CompactSpace (SkPre S M) := by
  haveI : ∀ d : Fin (M + 1), Finite (S.obj d.1) := fun d => hfin d.1
  haveI : Finite (Σ d : Fin (M + 1), S.obj d.1) := inferInstance
  constructor
  have hcov : (Set.univ : Set (SkPre S M)) =
      ⋃ p : (Σ d : Fin (M + 1), S.obj d.1), Sigma.mk p '' (Set.univ : Set (StdSimplex p.1.1)) := by
    ext ⟨p, t⟩; simp
  rw [hcov]
  exact isCompact_iUnion fun p => isCompact_univ.image continuous_sigmaMk

lemma compactSpace_skSet (S : SimpSet) (hfin : ∀ d, Finite (S.obj d)) (M : ℕ) :
    CompactSpace (skSet S M) := by
  haveI := compactSpace_skPre S hfin M
  constructor
  rw [← (surjective_skQuot S M).range_eq, ← Set.image_univ]
  exact isCompact_univ.image (continuous_skQuot S M)

lemma isClosed_skSet (S : SimpSet) (hfin : ∀ d, Finite (S.obj d)) (M : ℕ) :
    IsClosed (skSet S M) := by
  haveI := compactSpace_skSet S hfin M
  have hcomp : IsCompact (skSet S M) := by
    have : skSet S M = Subtype.val '' (Set.univ : Set (skSet S M)) := by simp
    rw [this]; exact isCompact_univ.image continuous_subtype_val
  exact hcomp.isClosed

/-- Generalized Tube Lemma: if `q : X → Y` is a continuous surjection from a compact space to a
Hausdorff space, then `Prod.map q id : X × Z → Y × Z` is a closed quotient map for any space `Z`. -/
lemma isQuotientMap_prod_map_id {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [T2Space Y]
    (q : X → Y) (hq : Continuous q) (hsurj : Function.Surjective q) :
    Topology.IsQuotientMap (Prod.map q (id : Z → Z)) := by
  have hclosed : IsClosedMap (Prod.map q (id : Z → Z)) := by
    intro C hC
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨y, z⟩ hyz
    have hfib_comp : IsCompact (q ⁻¹' {y}) := (isClosed_singleton.preimage hq).isCompact
    have hsub : (q ⁻¹' {y}) ×ˢ ({z} : Set Z) ⊆ Cᶜ := by
      rintro ⟨x, z'⟩ ⟨hx, hz'⟩ hmem
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hz'
      rcases hz' with rfl
      exact hyz ⟨(x, z'), hmem, Prod.ext hx rfl⟩
    obtain ⟨U, V, hU, hV, hfibU, hzV, hUV⟩ :=
      generalized_tube_lemma hfib_comp isCompact_singleton hC.isOpen_compl hsub
    let U' : Set Y := (q '' Uᶜ)ᶜ
    have hU'_open : IsOpen U' := ((hU.isClosed_compl.isCompact.image hq).isClosed).isOpen_compl
    have hyU' : y ∈ U' := by
      rintro ⟨x, hxU, hqx⟩; exact hxU (hfibU hqx)
    have hsub_nhds : U' ×ˢ V ⊆ ((Prod.map q id) '' C)ᶜ := by
      rintro ⟨y', z'⟩ ⟨hy', hz'⟩ ⟨⟨x, z''⟩, hxC, hEq⟩
      have hqx : q x = y' := congrArg Prod.fst hEq
      have hz'' : z'' = z' := congrArg Prod.snd hEq
      subst hz''
      have hxU : x ∈ U := by by_contra hx; exact hy' ⟨x, hx, hqx⟩
      exact hUV ⟨hxU, hz'⟩ hxC
    exact Filter.mem_of_superset ((hU'_open.prod hV).mem_nhds ⟨hyU', hzV rfl⟩) hsub_nhds
  exact hclosed.isQuotientMap (hq.prodMap continuous_id) (hsurj.prodMap Function.surjective_id)

lemma continuous_sigma_prod {α : Type*} {β : α → Type*} {Z W : Type*}
    [∀ a, TopologicalSpace (β a)] [TopologicalSpace Z] [TopologicalSpace W]
    {f : (Σ a, β a) × Z → W}
    (hf : ∀ a, Continuous (fun p : β a × Z => f (⟨a, p.1⟩, p.2))) :
    Continuous f := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro ⟨⟨a, b⟩, z⟩ hmem
  let W_a : Set (β a × Z) := (fun p : β a × Z => f (⟨a, p.1⟩, p.2)) ⁻¹' U
  have hWa_open : IsOpen W_a := hU.preimage (hf a)
  obtain ⟨u, v, hu, hv, hbu, hzv, huv⟩ := isOpen_prod_iff.mp hWa_open b z hmem
  have hU1_open : IsOpen (Sigma.mk a '' u) := by
    rw [isOpen_sigma_iff]; intro a'
    by_cases h : a' = a
    · subst h; convert hu; ext x; simp
    · convert isOpen_empty; ext x; simp [Ne.symm h]
  refine Filter.mem_of_superset ((hU1_open.prod hv).mem_nhds ⟨⟨b, hbu, rfl⟩, hzv⟩) ?_
  rintro ⟨p, z'⟩ ⟨⟨b', hb', hEq⟩, hz'⟩
  dsimp only at hEq hz'
  rcases hEq with rfl
  exact huv (show (b', z') ∈ u ×ˢ v from ⟨hb', hz'⟩)

private lemma toTopMap_id {q : ℕ} (w : StdSimplex q) :
    SimplexCategory.toTop.map (𝟙 (SimplexCategory.mk q)) w = w := by
  rw [SimplexCategory.toTop.map_id]; rfl

private lemma stdSimplex0_eq (t : StdSimplex 0) : t = stdSimplex0Pt := by
  apply Subtype.ext; funext i; fin_cases i
  have h : ∑ j : Fin 1, t.1 j = 1 := t.2
  rw [Fin.sum_univ_one] at h; exact h

/-- Two monotone surjections sending an interior point of `Δ^q` to the same point of `Δ^r`
must be equal. -/
lemma surj_eq_of_toTopMap_interior_eq {q r : ℕ}
    (σ₁ σ₂ : SimplexCategory.mk q ⟶ SimplexCategory.mk r)
    (w : StdSimplex q) (hw : ∀ j, 0 < w.1 j)
    (heq : SimplexCategory.toTop.map σ₁ w = SimplexCategory.toTop.map σ₂ w) :
    σ₁ = σ₂ := by
  have hseg : ∀ (a : Fin (r + 1)) (j : Fin (q + 1)),
      σ₁.toOrderHom j ≤ a ↔ σ₂.toOrderHom j ≤ a := by
    intro a
    have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin (q + 1) => σ₁.toOrderHom j ≤ a), w.1 j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (q + 1) => σ₂.toOrderHom j ≤ a), w.1 j := by
      have h1 : ∀ σ : SimplexCategory.mk q ⟶ SimplexCategory.mk r,
          ∑ j ∈ Finset.univ.filter (fun j : Fin (q + 1) => σ.toOrderHom j ≤ a), w.1 j =
          ∑ b ∈ Finset.univ.filter (fun b : Fin (r + 1) => b ≤ a),
            (SimplexCategory.toTop.map σ w).1 b := by
        intro σ
        simp_rw [Prism.toTopMap_apply]
        rw [← Finset.sum_biUnion]
        · congr 1; ext j; simp
        · intro b₁ _ b₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro j hj1 hj2
          exact hne ((Finset.mem_filter.mp hj1).2.symm.trans (Finset.mem_filter.mp hj2).2)
      rw [h1 σ₁, h1 σ₂, heq]
    let S₁ := Finset.univ.filter (fun j : Fin (q + 1) => σ₁.toOrderHom j ≤ a)
    let S₂ := Finset.univ.filter (fun j : Fin (q + 1) => σ₂.toOrderHom j ≤ a)
    have hsub_or : S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := by
      by_cases h : S₁ ⊆ S₂
      · exact Or.inl h
      · right
        obtain ⟨j₀, hj₀1, hj₀2⟩ := Finset.not_subset.mp h
        intro j hj2
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀1 hj₀2 hj2 ⊢
        have hlt : j < j₀ := by
          by_contra hge; push_neg at hge
          exact hj₀2 (le_trans (σ₂.toOrderHom.monotone hge) hj2)
        exact le_trans (σ₁.toOrderHom.monotone (le_of_lt hlt)) hj₀1
    have hSeq : S₁ = S₂ := by
      rcases hsub_or with h | h
      · by_contra hne
        obtain ⟨j, hj2, hj1⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩)
        have hlt : ∑ i ∈ S₁, w.1 i < ∑ i ∈ S₂, w.1 i :=
          Finset.sum_lt_sum_of_subset h hj2 hj1 (hw j) (fun _ _ _ => zero_le _)
        exact ne_of_lt hlt hsum
      · by_contra hne
        obtain ⟨j, hj1, hj2⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨h, Ne.symm hne⟩)
        have hlt : ∑ i ∈ S₂, w.1 i < ∑ i ∈ S₁, w.1 i :=
          Finset.sum_lt_sum_of_subset h hj1 hj2 (hw j) (fun _ _ _ => zero_le _)
        exact ne_of_lt hlt hsum.symm
    intro j
    have := Finset.ext_iff.mp hSeq j
    simpa [S₁, S₂] using this
  apply SimplexCategory.Hom.ext; ext j
  exact le_antisymm
    ((hseg (σ₂.toOrderHom j) j).mpr le_rfl)
    ((hseg (σ₁.toOrderHom j) j).mp le_rfl)

/-- Interior-point uniqueness: if `[x₁, w] = [x₂, w]` in `GeomReal S` for an interior point `w`,
then `x₁ = x₂`. -/
lemma eq_of_mk_eq_interior {S : SimpSet} {q : ℕ} {x₁ x₂ : S.obj q} {w : StdSimplex q}
    (hw : ∀ j, 0 < w.1 j)
    (heq : Quot.mk (GeomRealRel S) ⟨⟨q, x₁⟩, w⟩ = Quot.mk (GeomRealRel S) ⟨⟨q, x₂⟩, w⟩) :
    x₁ = x₂ := by
  obtain ⟨r₁, σ₁, y₁, hσ₁_surj, hy₁_nd, hx₁⟩ := nondeg_decomp S x₁
  obtain ⟨r₂, σ₂, y₂, hσ₂_surj, hy₂_nd, hx₂⟩ := nondeg_decomp S x₂
  have hpos : ∀ (r : ℕ) (σ : SimplexCategory.mk q ⟶ SimplexCategory.mk r),
      Function.Surjective σ.toOrderHom → ∀ a : Fin (r + 1), 0 < (SimplexCategory.toTop.map σ w).1 a := by
    intro r σ hsurj a
    obtain ⟨j, hj⟩ := hsurj a
    rw [Prism.toTopMap_apply]
    exact lt_of_lt_of_le (hw j) (Finset.single_le_sum (fun _ _ => zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
  let p₁ : NDPoint S := ⟨r₁, y₁, hy₁_nd, SimplexCategory.toTop.map σ₁ w, hpos r₁ σ₁ hσ₁_surj⟩
  let p₂ : NDPoint S := ⟨r₂, y₂, hy₂_nd, SimplexCategory.toTop.map σ₂ w, hpos r₂ σ₂ hσ₂_surj⟩
  have hrep₁ : IsNDRep S ⟨⟨q, x₁⟩, w⟩ p₁ :=
    ⟨q, 𝟙 _, w, σ₁, fun _ _ h => h, hw, toTopMap_id w, hσ₁_surj, by rw [S.map_id]; exact hx₁.symm, rfl⟩
  have hrep₂ : IsNDRep S ⟨⟨q, x₂⟩, w⟩ p₂ :=
    ⟨q, 𝟙 _, w, σ₂, fun _ _ h => h, hw, toTopMap_id w, hσ₂_surj, by rw [S.map_id]; exact hx₂.symm, rfl⟩
  have hnorm1 : normMap S (Quot.mk (GeomRealRel S) ⟨⟨q, x₁⟩, w⟩) = p₁ :=
    isNDRep_unique (Classical.choose_spec (exists_isNDRep S ⟨⟨q, x₁⟩, w⟩)) hrep₁
  have hnorm2 : normMap S (Quot.mk (GeomRealRel S) ⟨⟨q, x₂⟩, w⟩) = p₂ :=
    isNDRep_unique (Classical.choose_spec (exists_isNDRep S ⟨⟨q, x₂⟩, w⟩)) hrep₂
  have hp : p₁ = p₂ := hnorm1.symm.trans ((congrArg (normMap S) heq).trans hnorm2)
  injection hp with hr hy ht
  subst hr
  have hyeq : y₁ = y₂ := eq_of_heq hy
  have hteq : SimplexCategory.toTop.map σ₁ w = SimplexCategory.toTop.map σ₂ w := eq_of_heq ht
  have hσeq : σ₁ = σ₂ := surj_eq_of_toTopMap_interior_eq σ₁ σ₂ w hw hteq
  rw [← hx₁, ← hx₂, hσeq, hyeq]

/-- Simplicial map `Δ^{k'} → Δ^k` induced by `α : mk k' ⟶ mk k`. -/
private def stdSimpMap {k' k : ℕ} (α : SimplexCategory.mk k' ⟶ SimplexCategory.mk k) :
    SimpMap (stdSimpSet k') (stdSimpSet k) where
  toFun _ β := β ≫ α
  naturality _ _ := Category.assoc _ _ _

/-- Identity simplicial map. -/
private def simpMapId (S : SimpSet) : SimpMap S S where
  toFun _ x := x
  naturality _ _ := rfl

/-- Naturality of `geomRealSimpProd` in `α : mk k' ⟶ mk k`. -/
lemma geomRealSimpProd_natural {k' k : ℕ} (S : SimpSet)
    (α : SimplexCategory.mk k' ⟶ SimplexCategory.mk k) (t' : StdSimplex k') (e : GeomReal S) :
    geomRealMap (simpProdMap (simpMapId S) (stdSimpMap α))
      (geomRealSimpProd k' S (t', e)) =
    geomRealSimpProd k S (SimplexCategory.toTop.map α t', e) := by
  apply (geomRealSimpProdHomeo k S).symm.injective
  rw [Prod.ext_iff]
  constructor
  · change stdSimpReal k (geomRealMap (simpProj2 S (stdSimpSet k))
      (geomRealMap (simpProdMap (simpMapId S) (stdSimpMap α)) (geomRealSimpProd k' S (t', e)))) =
      stdSimpReal k (geomRealMap (simpProj2 S (stdSimpSet k))
        (geomRealSimpProd k S (SimplexCategory.toTop.map α t', e)))
    rw [geomRealSimpProd_proj2]
    have hcomp : simpMapComp (simpProj2 S (stdSimpSet k)) (simpProdMap (simpMapId S) (stdSimpMap α)) =
        simpMapComp (stdSimpMap α) (simpProj2 S (stdSimpSet k')) := rfl
    rw [geomRealMap_comp, hcomp, ← geomRealMap_comp]
    have hnat : ∀ z : GeomReal (stdSimpSet k'),
        stdSimpReal k (geomRealMap (stdSimpMap α) z) =
        SimplexCategory.toTop.map α (stdSimpReal k' z) := fun z =>
      Quot.inductionOn z fun ⟨⟨m, β⟩, u⟩ => by
        dsimp only [stdSimpReal, geomRealMap, stdSimpMap, ContinuousMap.coe_mk]
        rw [SimplexCategory.toTop.map_comp]; rfl
    rw [hnat, geomRealSimpProd_proj2]
  · change geomRealMap (simpProj1 S (stdSimpSet k))
      (geomRealMap (simpProdMap (simpMapId S) (stdSimpMap α)) (geomRealSimpProd k' S (t', e))) =
      geomRealMap (simpProj1 S (stdSimpSet k))
        (geomRealSimpProd k S (SimplexCategory.toTop.map α t', e))
    rw [geomRealSimpProd_proj1, geomRealMap_comp]
    exact geomRealSimpProd_proj1 k' S t' e

/-- Simplicial left-addition map `pathEM n × Δ^k → pathEM n` parameterized by `b : (pathEM n).obj k`. -/
private def pathAddLeftSimp (n k : ℕ) (b : (pathEM n).obj k) :
    SimpMap (simpProd (pathEM n) (stdSimpSet k)) (pathEM n) where
  toFun _ p := addEMCochain ((pathEM n).map p.2 b) p.1
  naturality _ _ := rfl

/-- Global fiberwise mod-2 addition on `GeomReal (pathEM n)`. -/
noncomputable def pathAddFun (n : ℕ) : GeomReal (pathEM n) → GeomReal (pathEM n) → GeomReal (pathEM n) :=
  fun e₁ e₂ =>
    Quot.lift (fun p : (Σ q : (Σ d : ℕ, (pathEM n).obj d), StdSimplex q.1) =>
      geomRealMap (pathAddLeftSimp n p.1.1 p.1.2) (geomRealSimpProd p.1.1 (pathEM n) (p.2, e₂))) (by
      intro a b hrel
      cases hrel with
      | glue α x u =>
        dsimp only
        rw [← geomRealSimpProd_natural (pathEM n) α u e₂, geomRealMap_comp]
        rfl) e₁

lemma pathAddFun_mk_same (n q : ℕ) (a₁ a₂ : EMCochain n q) (w : StdSimplex q) :
    pathAddFun n (Quot.mk (GeomRealRel (pathEM n)) ⟨⟨q, a₁⟩, w⟩)
      (Quot.mk (GeomRealRel (pathEM n)) ⟨⟨q, a₂⟩, w⟩) =
    Quot.mk (GeomRealRel (pathEM n)) ⟨⟨q, addEMCochain a₁ a₂⟩, w⟩ := by
  have hprod : geomRealSimpProd q (pathEM n) (w, Quot.mk (GeomRealRel (pathEM n)) ⟨⟨q, a₂⟩, w⟩) =
      Quot.mk (GeomRealRel (simpProd (pathEM n) (stdSimpSet q))) ⟨⟨q, (a₂, 𝟙 (SimplexCategory.mk q))⟩, w⟩ := by
    apply (geomRealSimpProdHomeo q (pathEM n)).symm.injective
    rw [Prod.ext_iff]
    constructor
    · change stdSimpReal q (geomRealMap (simpProj2 (pathEM n) (stdSimpSet q)) _) =
        stdSimpReal q (geomRealMap (simpProj2 (pathEM n) (stdSimpSet q)) _)
      rw [geomRealSimpProd_proj2]
      dsimp only [stdSimpReal, geomRealMap, simpProj2, ContinuousMap.coe_mk]
      exact (toTopMap_id w).symm
    · change geomRealMap (simpProj1 (pathEM n) (stdSimpSet q)) _ =
        geomRealMap (simpProj1 (pathEM n) (stdSimpSet q)) _
      rw [geomRealSimpProd_proj1]; rfl
  change geomRealMap (pathAddLeftSimp n q a₁) (geomRealSimpProd q (pathEM n) (w, _)) = _
  rw [hprod]
  change Quot.mk (GeomRealRel (pathEM n)) ⟨⟨q, addEMCochain ((pathEM n).map (𝟙 _) a₁) a₂⟩, w⟩ = _
  rw [(pathEM n).map_id]

/-- Any two points of `GeomReal (pathEM n)` can be represented over a common interior simplex point. -/
lemma exists_common_interior_rep (n : ℕ) (e₁ e₂ : GeomReal (pathEM n)) :
    ∃ (q : ℕ) (a₁ a₂ : EMCochain n q) (w : StdSimplex q),
      (∀ j, 0 < w.1 j) ∧
      e₁ = Quot.mk (GeomRealRel (pathEM n)) ⟨⟨q, a₁⟩, w⟩ ∧
      e₂ = Quot.mk (GeomRealRel (pathEM n)) ⟨⟨q, a₂⟩, w⟩ := by
  refine Quot.inductionOn e₁ fun ⟨⟨d₁, b₁⟩, t₁⟩ => ?_
  let z := geomRealSimpProd d₁ (pathEM n) (t₁, e₂)
  obtain ⟨⟨⟨q, ⟨c, β⟩⟩, u⟩, hz⟩ := Quot.exists_rep z
  obtain ⟨r, ι, w, _, hw_pos, hu⟩ := support_decomp u
  refine ⟨r, (pathEM n).map (ι ≫ β) b₁, (pathEM n).map ι c, w, hw_pos, ?_, ?_⟩
  · have ht₁ : t₁ = SimplexCategory.toTop.map β u := by
      have h2 : stdSimpReal d₁ (geomRealMap (simpProj2 (pathEM n) (stdSimpSet d₁)) z) = t₁ :=
        geomRealSimpProd_proj2 d₁ (pathEM n) t₁ e₂
      rw [← hz] at h2
      dsimp only [stdSimpReal, geomRealMap, simpProj2, ContinuousMap.coe_mk] at h2
      exact h2.symm
    rw [ht₁, ← hu]
    change Quot.mk (GeomRealRel (pathEM n)) ⟨⟨d₁, b₁⟩, (SimplexCategory.toTop.map ι ≫ SimplexCategory.toTop.map β) w⟩ = _
    rw [← SimplexCategory.toTop.map_comp]
    exact (Quot.sound (GeomRealRel.glue (S := pathEM n) (ι ≫ β) b₁ w)).symm
  · have he₂ : e₂ = Quot.mk (GeomRealRel (pathEM n)) ⟨⟨q, c⟩, u⟩ := by
      have h1 : geomRealMap (simpProj1 (pathEM n) (stdSimpSet d₁)) z = e₂ :=
        geomRealSimpProd_proj1 d₁ (pathEM n) t₁ e₂
      rw [← hz] at h1; exact h1.symm
    rw [he₂, ← hu]
    exact (Quot.sound (GeomRealRel.glue (S := pathEM n) ι c w)).symm

private lemma pathBasePt_eq_mk (n q : ℕ) (w : StdSimplex q) :
    pathBasePt n = Quot.mk (GeomRealRel (pathEM n)) ⟨⟨q, zeroEMCochain n q⟩, w⟩ := by
  let c0 : SimplexCategory.mk q ⟶ SimplexCategory.mk 0 :=
    SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  have hw0 : SimplexCategory.toTop.map c0 w = stdSimplex0Pt := stdSimplex0_eq _
  change Quot.mk (GeomRealRel (pathEM n)) ⟨⟨0, zeroEMCochain n 0⟩, stdSimplex0Pt⟩ = _
  rw [← hw0]
  exact (Quot.sound (GeomRealRel.glue (S := pathEM n) c0 (zeroEMCochain n 0) w)).symm

lemma pathAddFun_self (n : ℕ) (e : GeomReal (pathEM n)) :
    pathAddFun n e e = pathBasePt n := by
  refine Quot.inductionOn e fun ⟨⟨q, a⟩, w⟩ => ?_
  rw [pathAddFun_mk_same]
  have h0 : addEMCochain a a = zeroEMCochain n q :=
    Subtype.ext (funext fun α => CharTwo.add_self_eq_zero _)
  rw [h0, pathBasePt_eq_mk n q w]

lemma pathAddFun_zero_left (n : ℕ) (e : GeomReal (pathEM n)) :
    pathAddFun n (pathBasePt n) e = e := by
  refine Quot.inductionOn e fun ⟨⟨q, a⟩, w⟩ => ?_
  rw [pathBasePt_eq_mk n q w, pathAddFun_mk_same]
  have h0 : addEMCochain (zeroEMCochain n q) a = a :=
    Subtype.ext (funext fun α => zero_add _)
  rw [h0]

lemma pathAddFun_comm (n : ℕ) (e₁ e₂ : GeomReal (pathEM n)) :
    pathAddFun n e₁ e₂ = pathAddFun n e₂ e₁ := by
  obtain ⟨q, a₁, a₂, w, _, rfl, rfl⟩ := exists_common_interior_rep n e₁ e₂
  rw [pathAddFun_mk_same, pathAddFun_mk_same]
  have h : addEMCochain a₁ a₂ = addEMCochain a₂ a₁ :=
    Subtype.ext (funext fun α => add_comm _ _)
  rw [h]

lemma pathAddFun_assoc (n : ℕ) (e₁ e₂ e₃ : GeomReal (pathEM n)) :
    pathAddFun n (pathAddFun n e₁ e₂) e₃ = pathAddFun n e₁ (pathAddFun n e₂ e₃) := by
  obtain ⟨q, a₁, a₂, w, _, rfl, rfl⟩ := exists_common_interior_rep n e₁ e₂
  let z := geomRealSimpProd q (pathEM n) (w, e₃)
  obtain ⟨⟨⟨r, ⟨a₃, β⟩⟩, u⟩, hz⟩ := Quot.exists_rep z
  have hw : w = SimplexCategory.toTop.map β u := by
    have h2 : stdSimpReal q (geomRealMap (simpProj2 (pathEM n) (stdSimpSet q)) z) = w :=
      geomRealSimpProd_proj2 q (pathEM n) w e₃
    rw [← hz] at h2
    dsimp only [stdSimpReal, geomRealMap, simpProj2, ContinuousMap.coe_mk] at h2
    exact h2.symm
  have he₃ : e₃ = Quot.mk (GeomRealRel (pathEM n)) ⟨⟨r, a₃⟩, u⟩ := by
    have h1 : geomRealMap (simpProj1 (pathEM n) (stdSimpSet q)) z = e₃ :=
      geomRealSimpProd_proj1 q (pathEM n) w e₃
    rw [← hz] at h1; exact h1.symm
  have h1 : Quot.mk (GeomRealRel (pathEM n)) ⟨⟨q, a₁⟩, w⟩ =
      Quot.mk (GeomRealRel (pathEM n)) ⟨⟨r, (pathEM n).map β a₁⟩, u⟩ := by
    rw [hw]; exact (Quot.sound (GeomRealRel.glue (S := pathEM n) β a₁ u)).symm
  have h2 : Quot.mk (GeomRealRel (pathEM n)) ⟨⟨q, a₂⟩, w⟩ =
      Quot.mk (GeomRealRel (pathEM n)) ⟨⟨r, (pathEM n).map β a₂⟩, u⟩ := by
    rw [hw]; exact (Quot.sound (GeomRealRel.glue (S := pathEM n) β a₂ u)).symm
  rw [h1, h2, he₃, pathAddFun_mk_same, pathAddFun_mk_same, pathAddFun_mk_same, pathAddFun_mk_same]
  have h : addEMCochain (addEMCochain ((pathEM n).map β a₁) ((pathEM n).map β a₂)) a₃ =
      addEMCochain ((pathEM n).map β a₁) (addEMCochain ((pathEM n).map β a₂) a₃) :=
    Subtype.ext (funext fun α => add_assoc _ _ _)
  rw [h]

lemma pathAddFun_cancel_left (n : ℕ) (e₁ e₂ : GeomReal (pathEM n)) :
    pathAddFun n e₁ (pathAddFun n e₁ e₂) = e₂ := by
  rw [← pathAddFun_assoc, pathAddFun_self, pathAddFun_zero_left]

/-- Continuous restriction of `pathAddFun n` to `skSet (pathEM n) L × GeomReal (pathEM n)`. -/
noncomputable def pathAddSk (n L : ℕ) :
    C(skSet (pathEM n) L × GeomReal (pathEM n), GeomReal (pathEM n)) where
  toFun p := pathAddFun n p.1.1 p.2
  continuous_toFun := by
    haveI := compactSpace_skPre (pathEM n) (fun d => instFiniteEMCochain n d) L
    have hq := isQuotientMap_prod_map_id (Z := GeomReal (pathEM n))
      (skQuot (pathEM n) L) (continuous_skQuot (pathEM n) L) (surjective_skQuot (pathEM n) L)
    rw [hq.continuous_iff]
    refine continuous_sigma_prod fun p => ?_
    exact (geomRealMap (pathAddLeftSimp n p.1.1 p.2)).continuous.comp
      (geomRealSimpProd p.1.1 (pathEM n)).continuous

/-- Zero `k`-cocycle on `Δ^q`. -/
def zeroEMCocycle (k q : ℕ) : EMCocycle k q :=
  ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩

/-- Basepoint of `emSpace k`. -/
def emBasePt (k : ℕ) : emSpace k :=
  Quot.mk (GeomRealRel (emSimpSet k)) ⟨⟨0, zeroEMCocycle k 0⟩, stdSimplex0Pt⟩

private lemma emBasePt_eq_mk (k q : ℕ) (w : StdSimplex q) :
    emBasePt k = Quot.mk (GeomRealRel (emSimpSet k)) ⟨⟨q, zeroEMCocycle k q⟩, w⟩ := by
  let c0 : SimplexCategory.mk q ⟶ SimplexCategory.mk 0 :=
    SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  have hw0 : SimplexCategory.toTop.map c0 w = stdSimplex0Pt := stdSimplex0_eq _
  change Quot.mk (GeomRealRel (emSimpSet k)) ⟨⟨0, zeroEMCocycle k 0⟩, stdSimplex0Pt⟩ = _
  rw [← hw0]
  exact (Quot.sound (GeomRealRel.glue (S := emSimpSet k) c0 (zeroEMCocycle k 0) w)).symm

lemma pathProj_pathAddFun_eq_of_eq (n : ℕ) (e₁ e₂ : GeomReal (pathEM n))
    (h : geomRealMap (pathProj n) e₁ = geomRealMap (pathProj n) e₂) :
    geomRealMap (pathProj n) (pathAddFun n e₁ e₂) = emBasePt (n + 1) := by
  obtain ⟨q, a₁, a₂, w, hw, rfl, rfl⟩ := exists_common_interior_rep n e₁ e₂
  rw [pathAddFun_mk_same]
  have hd : (pathProj n).toFun q a₁ = (pathProj n).toFun q a₂ :=
    eq_of_mk_eq_interior hw h
  have hsum : (pathProj n).toFun q (addEMCochain a₁ a₂) = zeroEMCocycle (n + 1) q := by
    apply Subtype.ext; funext γ
    have hlin : ((pathProj n).toFun q (addEMCochain a₁ a₂)).1 γ =
        ((pathProj n).toFun q a₁).1 γ + ((pathProj n).toFun q a₂).1 γ := by
      change ∑ i : Fin (n + 2), (a₁.1 (SimplexCategory.δ i ≫ γ) + a₂.1 (SimplexCategory.δ i ≫ γ)) = _
      exact Finset.sum_add_distrib
    rw [hlin, hd]; exact CharTwo.add_self_eq_zero _
  change Quot.mk (GeomRealRel (emSimpSet (n + 1))) ⟨⟨q, (pathProj n).toFun q (addEMCochain a₁ a₂)⟩, w⟩ = _
  rw [hsum, ← emBasePt_eq_mk (n + 1) q w]

lemma pathProj_pathAddFun_fiber (n : ℕ) (e₁ e₂ : GeomReal (pathEM n))
    (h1 : geomRealMap (pathProj n) e₁ = emBasePt (n + 1)) :
    geomRealMap (pathProj n) (pathAddFun n e₁ e₂) = geomRealMap (pathProj n) e₂ := by
  obtain ⟨q, a₁, a₂, w, hw, rfl, rfl⟩ := exists_common_interior_rep n e₁ e₂
  rw [pathAddFun_mk_same]
  have hd1 : (pathProj n).toFun q a₁ = zeroEMCocycle (n + 1) q :=
    eq_of_mk_eq_interior hw (h1.trans (emBasePt_eq_mk (n + 1) q w))
  have hsum : (pathProj n).toFun q (addEMCochain a₁ a₂) = (pathProj n).toFun q a₂ := by
    apply Subtype.ext; funext γ
    have hlin : ((pathProj n).toFun q (addEMCochain a₁ a₂)).1 γ =
        ((pathProj n).toFun q a₁).1 γ + ((pathProj n).toFun q a₂).1 γ := by
      change ∑ i : Fin (n + 2), (a₁.1 (SimplexCategory.δ i ≫ γ) + a₂.1 (SimplexCategory.δ i ≫ γ)) = _
      exact Finset.sum_add_distrib
    rw [hlin, hd1]; exact zero_add _
  change Quot.mk (GeomRealRel (emSimpSet (n + 1))) ⟨⟨q, (pathProj n).toFun q (addEMCochain a₁ a₂)⟩, w⟩ = _
  rw [hsum]; rfl

lemma mem_range_fiberIncl_iff (n : ℕ) (e : GeomReal (pathEM n)) :
    e ∈ Set.range (geomRealMap (fiberIncl n)) ↔ geomRealMap (pathProj n) e = emBasePt (n + 1) := by
  constructor
  · rintro ⟨y, rfl⟩
    refine Quot.inductionOn y fun ⟨⟨q, c⟩, w⟩ => ?_
    have hd : (pathProj n).toFun q ((fiberIncl n).toFun q c) = zeroEMCocycle (n + 1) q :=
      Subtype.ext (funext fun γ => c.2.2 γ)
    dsimp only [geomRealMap, ContinuousMap.coe_mk]
    rw [hd, ← emBasePt_eq_mk (n + 1) q w]
  · intro h
    refine Quot.inductionOn e (fun ⟨⟨q, a⟩, u⟩ h => ?_) h
    obtain ⟨r, ι, w, _, hw, hu⟩ := support_decomp u
    have heq : Quot.mk (GeomRealRel (pathEM n)) ⟨⟨q, a⟩, u⟩ =
        Quot.mk (GeomRealRel (pathEM n)) ⟨⟨r, (pathEM n).map ι a⟩, w⟩ := by
      rw [← hu]; exact (Quot.sound (GeomRealRel.glue ι a w)).symm
    rw [heq] at h ⊢
    have hd : (pathProj n).toFun r ((pathEM n).map ι a) = zeroEMCocycle (n + 1) r :=
      eq_of_mk_eq_interior hw (h.trans (emBasePt_eq_mk (n + 1) r w))
    let c : EMCocycle n r := ⟨((pathEM n).map ι a).1, ((pathEM n).map ι a).2,
      fun γ => congrFun (congrArg Subtype.val hd) γ⟩
    exact ⟨Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨r, c⟩, w⟩, rfl⟩

lemma fiberIncl_nondeg (n m : ℕ) (c : EMCocycle n m) (hnd : ¬ IsDegenerate (emSimpSet n) c) :
    ¬ IsDegenerate (pathEM n) ((fiberIncl n).toFun m c) := by
  rintro ⟨d, α, b, hdm, hα⟩
  obtain ⟨r, σ, ι, hrle, hσ_surj, _, hfac⟩ := epi_mono_factor α
  have hcomp : (pathEM n).map σ ((pathEM n).map ι b) = (fiberIncl n).toFun m c := by
    rw [← (pathEM n).map_comp, hfac, hα]
  obtain ⟨s, hs, _⟩ := exists_section_through σ hσ_surj 0
  have hdb : (pathProj n).toFun r ((pathEM n).map ι b) = zeroEMCocycle (n + 1) r := by
    have h1 : (emSimpSet (n + 1)).map σ ((pathProj n).toFun r ((pathEM n).map ι b)) =
        (pathProj n).toFun m ((fiberIncl n).toFun m c) := by
      rw [← hcomp]; exact ((pathProj n).naturality σ _).symm
    have h2 := congrArg ((emSimpSet (n + 1)).map s) h1
    rw [← (emSimpSet (n + 1)).map_comp, hs, (emSimpSet (n + 1)).map_id] at h2
    rw [h2]; apply Subtype.ext; funext γ; exact c.2.2 (γ ≫ s)
  let c' : EMCocycle n r := ⟨((pathEM n).map ι b).1, ((pathEM n).map ι b).2,
    fun γ => congrFun (congrArg Subtype.val hdb) γ⟩
  exact hnd ⟨r, σ, c', lt_of_le_of_lt hrle hdm,
    Subtype.ext (congrArg (Subtype.val : EMCochain n m → _) hcomp)⟩

private lemma normMap_fiberIncl (n : ℕ) (y : GeomReal (emSimpSet n)) :
    normMap (pathEM n) (geomRealMap (fiberIncl n) y) =
    ⟨(normMap (emSimpSet n) y).dim,
     (fiberIncl n).toFun (normMap (emSimpSet n) y).dim (normMap (emSimpSet n) y).simplex,
     fiberIncl_nondeg n _ _ (normMap (emSimpSet n) y).nondeg,
     (normMap (emSimpSet n) y).pt,
     (normMap (emSimpSet n) y).pos⟩ := by
  let p := normMap (emSimpSet n) y
  have hy : Quot.mk (GeomRealRel (emSimpSet n)) ⟨⟨p.dim, p.simplex⟩, p.pt⟩ = y := mk_normMap _ y
  let q : NDPoint (pathEM n) :=
    ⟨p.dim, (fiberIncl n).toFun p.dim p.simplex, fiberIncl_nondeg n p.dim p.simplex p.nondeg, p.pt, p.pos⟩
  have hrep : IsNDRep (pathEM n) ⟨⟨p.dim, (fiberIncl n).toFun p.dim p.simplex⟩, p.pt⟩ q :=
    ⟨p.dim, 𝟙 _, p.pt, 𝟙 _, fun _ _ h => h, p.pos, toTopMap_id p.pt, fun i => ⟨i, rfl⟩,
      rfl, toTopMap_id p.pt⟩
  conv_lhs => rw [← hy]
  dsimp only [geomRealMap, ContinuousMap.coe_mk]
  exact isNDRep_unique (Classical.choose_spec (exists_isNDRep _ _)) hrep

lemma isClosedEmbedding_fiberIncl (n : ℕ) :
    Topology.IsClosedEmbedding (geomRealMap (fiberIncl n)) := by
  have hinj : Function.Injective (geomRealMap (fiberIncl n)) := by
    intro y₁ y₂ h
    have hq := (normMap_fiberIncl n y₁).symm.trans ((congrArg (normMap (pathEM n)) h).trans (normMap_fiberIncl n y₂))
    have hy₁ := mk_normMap (emSimpSet n) y₁
    have hy₂ := mk_normMap (emSimpSet n) y₂
    rw [← hy₁, ← hy₂]
    generalize normMap (emSimpSet n) y₁ = p₁ at hq ⊢
    generalize normMap (emSimpSet n) y₂ = p₂ at hq ⊢
    cases p₁ with | mk d₁ s₁ nd₁ t₁ pos₁ =>
    cases p₂ with | mk d₂ s₂ nd₂ t₂ pos₂ =>
    injection hq with hdim hsimp hpt
    subst hdim
    have hsimp' : (fiberIncl n).toFun d₁ s₁ = (fiberIncl n).toFun d₁ s₂ := eq_of_heq hsimp
    have hseq : s₁ = s₂ := Subtype.ext (congrArg (Subtype.val : EMCochain n d₁ → _) hsimp')
    have hteq : t₁ = t₂ := eq_of_heq hpt
    dsimp only
    rw [hseq, hteq]
  have hclosed : IsClosedMap (geomRealMap (fiberIncl n)) := by
    intro C hC
    rw [isClosed_coinduced, isClosed_sigma_iff]
    rintro ⟨m, b⟩
    let cell (t : StdSimplex m) : GeomReal (pathEM n) := Quot.mk (GeomRealRel (pathEM n)) ⟨⟨m, b⟩, t⟩
    change IsClosed (cell ⁻¹' (geomRealMap (fiberIncl n) '' C))
    have hEq : cell ⁻¹' (geomRealMap (fiberIncl n) '' C) =
        cell ⁻¹' (geomRealMap (fiberIncl n) '' (C ∩ skSet (emSimpSet n) m)) := by
      ext t; simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff]
      constructor
      · rintro ⟨y, hyC, hyEq⟩
        refine ⟨y, ⟨hyC, ?_⟩, hyEq⟩
        rw [mem_skSet_iff]
        have hle := normMap_dim_le_of_mk (pathEM n) m b t
        change (normMap (pathEM n) (cell t)).dim ≤ m at hle
        rw [← hyEq, normMap_fiberIncl] at hle; exact hle
      · rintro ⟨y, ⟨hyC, _⟩, hyEq⟩; exact ⟨y, hyC, hyEq⟩
    rw [hEq]
    haveI := compactSpace_skSet (emSimpSet n) (fun d => instFiniteEMCocycle n d) m
    have hsk_comp : IsCompact (skSet (emSimpSet n) m) := by
      have : skSet (emSimpSet n) m = Subtype.val '' (Set.univ : Set (skSet (emSimpSet n) m)) := by simp
      rw [this]; exact isCompact_univ.image continuous_subtype_val
    have himg_closed : IsClosed (geomRealMap (fiberIncl n) '' (C ∩ skSet (emSimpSet n) m)) :=
      ((hsk_comp.inter_left hC).image (geomRealMap (fiberIncl n)).continuous).isClosed
    exact himg_closed.preimage ((geomRealUnit (pathEM n)).toFun m b : C(StdSimplex m, GeomReal (pathEM n))).continuous
  exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (geomRealMap (fiberIncl n)).continuous hinj hclosed

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
