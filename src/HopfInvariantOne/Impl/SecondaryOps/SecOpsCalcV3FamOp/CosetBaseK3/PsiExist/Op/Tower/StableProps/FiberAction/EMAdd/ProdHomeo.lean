import Mathlib.Topology.Separation.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction

/-!
# Geometric Realization of Products of Levelwise Finite Simplicial Sets

Proves that for any two simplicial sets `S, T` with `∀ d, Finite (S.obj d)` and
`∀ d, Finite (T.obj d)`, the canonical map
`GeomReal (simpProd S T) → GeomReal S × GeomReal T`
is a homeomorphism (`geomRealProdHomeo`).

The proof establishes the Milnor–Dowker weak product topology property for the sequential
compact-Hausdorff filtrations `skSet S M` and `skSet T M` using the generalized Tube Lemma
and normality of compact Hausdorff spaces, then constructs the continuous inverse from
`geomRealSimpProd` and `isQuotientMap_prod_map_id`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMAdd

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.NormalForm
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProdHomeo
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealT2
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction

/-- A subset of `GeomReal S` is open if its restriction to every finite skeleton `skSet S M`
is open in the subspace topology. -/
lemma isOpen_geomReal_of_skSet (S : SimpSet) (U : Set (GeomReal S))
    (hU : ∀ M : ℕ, IsOpen ((Subtype.val : skSet S M → GeomReal S) ⁻¹' U)) :
    IsOpen U := by
  rw [isOpen_coinduced, isOpen_sigma_iff]
  rintro ⟨d, x⟩
  let cellSk : C(StdSimplex d, skSet S d) :=
    { toFun := fun t => ⟨Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩, ⟨d, le_rfl, x, t, rfl⟩⟩
      continuous_toFun := Continuous.subtype_mk
        ((geomRealUnit S).toFun d x : C(StdSimplex d, GeomReal S)).continuous _ }
  exact (hU d).preimage cellSk.continuous

private structure ProdNbhdState (S T : SimpSet) (W : Set (GeomReal S × GeomReal T))
    (x₀ : GeomReal S) (y₀ : GeomReal T) (k : ℕ) where
  U : Set (GeomReal S)
  V : Set (GeomReal T)
  hU_sub : U ⊆ skSet S k
  hV_sub : V ⊆ skSet T k
  hU_open : IsOpen ((Subtype.val : skSet S k → GeomReal S) ⁻¹' U)
  hV_open : IsOpen ((Subtype.val : skSet T k → GeomReal T) ⁻¹' V)
  hx₀ : x₀ ∈ U
  hy₀ : y₀ ∈ V
  hclos : closure U ×ˢ closure V ⊆ W

private lemma closure_val_image {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClosed A)
    (U : Set A) :
    closure ((Subtype.val : A → X) '' U) = (Subtype.val : A → X) '' closure U :=
  hA.isClosedEmbedding_subtypeVal.closure_image_eq U

private lemma prodNbhd_base (S T : SimpSet)
    (hS : ∀ d, Finite (S.obj d)) (hT : ∀ d, Finite (T.obj d))
    (W : Set (GeomReal S × GeomReal T))
    (hW : ∀ M : ℕ, IsOpen ((Prod.map (Subtype.val : skSet S M → GeomReal S)
      (Subtype.val : skSet T M → GeomReal T)) ⁻¹' W))
    (x₀ : GeomReal S) (y₀ : GeomReal T) (hxy : (x₀, y₀) ∈ W)
    (L₀ : ℕ) (hx₀ : x₀ ∈ skSet S L₀) (hy₀ : y₀ ∈ skSet T L₀) :
    Nonempty (ProdNbhdState S T W x₀ y₀ L₀) := by
  haveI : CompactSpace (skSet S L₀) := compactSpace_skSet S hS L₀
  haveI : CompactSpace (skSet T L₀) := compactSpace_skSet T hT L₀
  have hmem : ((⟨x₀, hx₀⟩ : skSet S L₀), (⟨y₀, hy₀⟩ : skSet T L₀)) ∈
      (Prod.map (Subtype.val : skSet S L₀ → GeomReal S)
        (Subtype.val : skSet T L₀ → GeomReal T)) ⁻¹' W := hxy
  obtain ⟨A₀, B₀, hA₀, hB₀, hxA₀, hyB₀, hAB⟩ :=
    isOpen_prod_iff.mp (hW L₀) ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ hmem
  obtain ⟨U₀, hU₀_open, hxU₀, hU₀_clos⟩ :=
    normal_exists_closure_subset isClosed_singleton hA₀ (Set.singleton_subset_iff.mpr hxA₀)
  obtain ⟨V₀, hV₀_open, hyV₀, hV₀_clos⟩ :=
    normal_exists_closure_subset isClosed_singleton hB₀ (Set.singleton_subset_iff.mpr hyB₀)
  refine ⟨⟨Subtype.val '' U₀, Subtype.val '' V₀,
    Subtype.coe_image_subset _ _, Subtype.coe_image_subset _ _, ?_, ?_,
    ⟨⟨x₀, hx₀⟩, hxU₀ rfl, rfl⟩, ⟨⟨y₀, hy₀⟩, hyV₀ rfl, rfl⟩, ?_⟩⟩
  · simpa [Set.preimage_image_eq _ Subtype.val_injective] using hU₀_open
  · simpa [Set.preimage_image_eq _ Subtype.val_injective] using hV₀_open
  · rw [closure_val_image (isClosed_skSet S hS L₀), closure_val_image (isClosed_skSet T hT L₀)]
    rintro ⟨x, y⟩ ⟨⟨⟨x', hx'⟩, hxU, rfl⟩, ⟨⟨y', hy'⟩, hyV, rfl⟩⟩
    exact hAB (Set.mk_mem_prod (hU₀_clos hxU) (hV₀_clos hyV))

private lemma prodNbhd_step (S T : SimpSet)
    (hS : ∀ d, Finite (S.obj d)) (hT : ∀ d, Finite (T.obj d))
    (W : Set (GeomReal S × GeomReal T))
    (hW : ∀ M : ℕ, IsOpen ((Prod.map (Subtype.val : skSet S M → GeomReal S)
      (Subtype.val : skSet T M → GeomReal T)) ⁻¹' W))
    (x₀ : GeomReal S) (y₀ : GeomReal T) (k : ℕ)
    (st : ProdNbhdState S T W x₀ y₀ k) :
    ∃ st' : ProdNbhdState S T W x₀ y₀ (k + 1), st.U ⊆ st'.U ∧ st.V ⊆ st'.V := by
  haveI : CompactSpace (skSet S (k + 1)) := compactSpace_skSet S hS (k + 1)
  haveI : CompactSpace (skSet T (k + 1)) := compactSpace_skSet T hT (k + 1)
  let K : Set (skSet S (k + 1)) := (Subtype.val : skSet S (k + 1) → GeomReal S) ⁻¹' closure st.U
  let L : Set (skSet T (k + 1)) := (Subtype.val : skSet T (k + 1) → GeomReal T) ⁻¹' closure st.V
  have hK_closed : IsClosed K := isClosed_closure.preimage continuous_subtype_val
  have hL_closed : IsClosed L := isClosed_closure.preimage continuous_subtype_val
  have hKL_sub : K ×ˢ L ⊆
      (Prod.map (Subtype.val : skSet S (k + 1) → GeomReal S)
        (Subtype.val : skSet T (k + 1) → GeomReal T)) ⁻¹' W := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact st.hclos ⟨ha, hb⟩
  obtain ⟨A, B, hA, hB, hKA, hLB, hAB⟩ :=
    generalized_tube_lemma hK_closed.isCompact hL_closed.isCompact (hW (k + 1)) hKL_sub
  obtain ⟨U', hU'_open, hKU', hU'_clos⟩ := normal_exists_closure_subset hK_closed hA hKA
  obtain ⟨V', hV'_open, hLV', hV'_clos⟩ := normal_exists_closure_subset hL_closed hB hLB
  have hU_sub' : st.U ⊆ Subtype.val '' U' := by
    intro x hx
    have hx_sk : x ∈ skSet S (k + 1) := skSet_mono (Nat.le_succ k) (st.hU_sub hx)
    exact ⟨⟨x, hx_sk⟩, hKU' (subset_closure hx), rfl⟩
  have hV_sub' : st.V ⊆ Subtype.val '' V' := by
    intro y hy
    have hy_sk : y ∈ skSet T (k + 1) := skSet_mono (Nat.le_succ k) (st.hV_sub hy)
    exact ⟨⟨y, hy_sk⟩, hLV' (subset_closure hy), rfl⟩
  refine ⟨⟨Subtype.val '' U', Subtype.val '' V',
    Subtype.coe_image_subset _ _, Subtype.coe_image_subset _ _, ?_, ?_,
    hU_sub' st.hx₀, hV_sub' st.hy₀, ?_⟩, hU_sub', hV_sub'⟩
  · simpa [Set.preimage_image_eq _ Subtype.val_injective] using hU'_open
  · simpa [Set.preimage_image_eq _ Subtype.val_injective] using hV'_open
  · rw [closure_val_image (isClosed_skSet S hS (k + 1)),
        closure_val_image (isClosed_skSet T hT (k + 1))]
    rintro ⟨x, y⟩ ⟨⟨⟨x', hx'⟩, hxU, rfl⟩, ⟨⟨y', hy'⟩, hyV, rfl⟩⟩
    exact hAB (Set.mk_mem_prod (hU'_clos hxU) (hV'_clos hyV))

/-- Product weak-topology theorem (Milnor–Dowker): for levelwise finite simplicial sets `S, T`,
a subset `W ⊆ |S| × |T|` is open in the product topology if its restriction to every
`skSet S M × skSet T M` is open. -/
lemma isOpen_prod_geomReal_of_skSet (S T : SimpSet)
    (hS : ∀ d, Finite (S.obj d)) (hT : ∀ d, Finite (T.obj d))
    (W : Set (GeomReal S × GeomReal T))
    (hW : ∀ M : ℕ, IsOpen ((Prod.map (Subtype.val : skSet S M → GeomReal S)
      (Subtype.val : skSet T M → GeomReal T)) ⁻¹' W)) :
    IsOpen W := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x₀, y₀⟩ hxy
  let L₀ : ℕ := max (normMap S x₀).dim (normMap T y₀).dim
  have hx₀ : x₀ ∈ skSet S L₀ := (mem_skSet_iff S L₀ x₀).mpr (le_max_left _ _)
  have hy₀ : y₀ ∈ skSet T L₀ := (mem_skSet_iff T L₀ y₀).mpr (le_max_right _ _)
  let base : ProdNbhdState S T W x₀ y₀ L₀ :=
    Classical.choice (prodNbhd_base S T hS hT W hW x₀ y₀ hxy L₀ hx₀ hy₀)
  let seq : ∀ n : ℕ, ProdNbhdState S T W x₀ y₀ (L₀ + n) :=
    Nat.rec base fun n st => Classical.choose (prodNbhd_step S T hS hT W hW x₀ y₀ (L₀ + n) st)
  have hstep : ∀ n : ℕ, (seq n).U ⊆ (seq (n + 1)).U ∧ (seq n).V ⊆ (seq (n + 1)).V :=
    fun n => Classical.choose_spec (prodNbhd_step S T hS hT W hW x₀ y₀ (L₀ + n) (seq n))
  have hU_mono : ∀ {a b : ℕ}, a ≤ b → (seq a).U ⊆ (seq b).U := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hstep _).1
  have hV_mono : ∀ {a b : ℕ}, a ≤ b → (seq a).V ⊆ (seq b).V := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hstep _).2
  let U : Set (GeomReal S) := ⋃ n : ℕ, (seq n).U
  let V : Set (GeomReal T) := ⋃ n : ℕ, (seq n).V
  have hU_open : IsOpen U := by
    refine isOpen_geomReal_of_skSet S U fun M => ?_
    have heq : (Subtype.val : skSet S M → GeomReal S) ⁻¹' U =
        ⋃ n : ℕ, (Subtype.val : skSet S M → GeomReal S) ⁻¹' (seq (M + n)).U := by
      ext ⟨x, hx⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, U]
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n, hU_mono (Nat.le_add_left n M) hn⟩
      · rintro ⟨n, hn⟩
        exact ⟨M + n, hn⟩
    rw [heq]
    refine isOpen_iUnion fun n => ?_
    let incl : C(skSet S M, skSet S (L₀ + (M + n))) :=
      { toFun := fun p => ⟨p.1, skSet_mono (by omega) p.2⟩
        continuous_toFun := Continuous.subtype_mk continuous_subtype_val _ }
    exact (seq (M + n)).hU_open.preimage incl.continuous
  have hV_open : IsOpen V := by
    refine isOpen_geomReal_of_skSet T V fun M => ?_
    have heq : (Subtype.val : skSet T M → GeomReal T) ⁻¹' V =
        ⋃ n : ℕ, (Subtype.val : skSet T M → GeomReal T) ⁻¹' (seq (M + n)).V := by
      ext ⟨y, hy⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, V]
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n, hV_mono (Nat.le_add_left n M) hn⟩
      · rintro ⟨n, hn⟩
        exact ⟨M + n, hn⟩
    rw [heq]
    refine isOpen_iUnion fun n => ?_
    let incl : C(skSet T M, skSet T (L₀ + (M + n))) :=
      { toFun := fun p => ⟨p.1, skSet_mono (by omega) p.2⟩
        continuous_toFun := Continuous.subtype_mk continuous_subtype_val _ }
    exact (seq (M + n)).hV_open.preimage incl.continuous
  have hUV_sub : U ×ˢ V ⊆ W := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rcases Set.mem_iUnion.mp hx with ⟨a, ha⟩
    rcases Set.mem_iUnion.mp hy with ⟨b, hb⟩
    let c := max a b
    exact (seq c).hclos ⟨subset_closure (hU_mono (le_max_left a b) ha),
      subset_closure (hV_mono (le_max_right a b) hb)⟩
  exact Filter.mem_of_superset
    ((hU_open.prod hV_open).mem_nhds ⟨Set.mem_iUnion.mpr ⟨0, (seq 0).hx₀⟩,
      Set.mem_iUnion.mpr ⟨0, (seq 0).hy₀⟩⟩)
    hUV_sub

/-- Continuity criterion on `GeomReal S × GeomReal T` for levelwise finite `S, T`. -/
lemma continuous_prod_geomReal_of_skSet {Z : Type*} [TopologicalSpace Z]
    (S T : SimpSet) (hS : ∀ d, Finite (S.obj d)) (hT : ∀ d, Finite (T.obj d))
    (f : GeomReal S × GeomReal T → Z)
    (hf : ∀ M : ℕ, Continuous (fun p : skSet S M × skSet T M => f (p.1.1, p.2.1))) :
    Continuous f := by
  rw [continuous_def]
  intro U hU
  exact isOpen_prod_geomReal_of_skSet S T hS hT (f ⁻¹' U) fun M => (hf M).isOpen_preimage U hU

/-- Simplicial map `T × Δ^k → S × T` determined by a `k`-simplex `b : S.obj k`. -/
private def prodLeftSimp (S T : SimpSet) (k : ℕ) (b : S.obj k) :
    SimpMap (simpProd T (stdSimpSet k)) (simpProd S T) where
  toFun _ p := (S.map p.2 b, p.1)
  naturality α p := Prod.ext (S.map_comp α p.2 b) rfl

/-- Simplicial map `Δ^k → S` representing a `k`-simplex `b : S.obj k`. -/
private def simplexToSimpMap (S : SimpSet) (k : ℕ) (b : S.obj k) :
    SimpMap (stdSimpSet k) S where
  toFun _ β := S.map β b
  naturality α β := S.map_comp α β b

/-- Canonical continuous forward map `|S × T| → |S| × |T|`. -/
def geomRealProdFwd (S T : SimpSet) : C(GeomReal (simpProd S T), GeomReal S × GeomReal T) where
  toFun z := (geomRealMap (simpProj1 S T) z, geomRealMap (simpProj2 S T) z)
  continuous_toFun :=
    (geomRealMap (simpProj1 S T)).continuous.prod_mk (geomRealMap (simpProj2 S T)).continuous

private lemma simpMap_ext {A B : SimpSet} {φ ψ : SimpMap A B}
    (h : ∀ d x, φ.toFun d x = ψ.toFun d x) : φ = ψ := by
  cases φ; cases ψ
  have hf : _ = _ := funext fun d => funext (h d)
  subst hf; rfl

/-- Underlying inverse function `|S| × |T| → |S × T|`. -/
noncomputable def geomRealProdInvFun (S T : SimpSet) :
    GeomReal S × GeomReal T → GeomReal (simpProd S T) :=
  fun q =>
    Quot.lift (fun p : (Σ r : (Σ d : ℕ, S.obj d), StdSimplex r.1) =>
      geomRealMap (prodLeftSimp S T p.1.1 p.1.2) (geomRealSimpProd p.1.1 T (p.2, q.2)))
      (by
        intro a b hrel
        cases hrel with
        | glue α x u =>
          dsimp only
          rw [← geomRealSimpProd_natural T α u q.2, geomRealMap_comp]
          exact congrArg (fun φ => geomRealMap φ _)
            (simpMap_ext fun _ p => Prod.ext (S.map_comp p.2 α x).symm rfl)) q.1

private lemma continuous_geomRealProdInvFun_sk (S T : SimpSet)
    (hS : ∀ d, Finite (S.obj d)) (M : ℕ) :
    Continuous (fun p : skSet S M × GeomReal T => geomRealProdInvFun S T (p.1.1, p.2)) := by
  haveI := compactSpace_skPre S hS M
  have hq := isQuotientMap_prod_map_id (Z := GeomReal T)
    (skQuot S M) (continuous_skQuot S M) (surjective_skQuot S M)
  rw [hq.continuous_iff]
  refine continuous_sigma_prod fun p => ?_
  exact (geomRealMap (prodLeftSimp S T p.1.1 p.2)).continuous.comp
    (geomRealSimpProd p.1.1 T).continuous

/-- Continuous inverse map `|S| × |T| → |S × T|` for levelwise finite `S, T`. -/
noncomputable def geomRealProdInv (S T : SimpSet)
    (hS : ∀ d, Finite (S.obj d)) (hT : ∀ d, Finite (T.obj d)) :
    C(GeomReal S × GeomReal T, GeomReal (simpProd S T)) where
  toFun := geomRealProdInvFun S T
  continuous_toFun :=
    continuous_prod_geomReal_of_skSet S T hS hT (geomRealProdInvFun S T) fun M =>
      (continuous_geomRealProdInvFun_sk S T hS M).comp
        (continuous_fst.prod_mk (continuous_subtype_val.comp continuous_snd))

lemma geomRealProdInv_fwd (S T : SimpSet) (z : GeomReal (simpProd S T)) :
    geomRealProdInvFun S T (geomRealProdFwd S T z) = z := by
  refine Quot.inductionOn z fun ⟨⟨q, ⟨a₁, a₂⟩⟩, w⟩ => ?_
  have hprod : geomRealSimpProd q T (w, Quot.mk (GeomRealRel T) ⟨⟨q, a₂⟩, w⟩) =
      Quot.mk (GeomRealRel (simpProd T (stdSimpSet q))) ⟨⟨q, (a₂, 𝟙 (SimplexCategory.mk q))⟩, w⟩ := by
    apply (geomRealSimpProdHomeo q T).symm.injective
    rw [Prod.ext_iff]
    constructor
    · change stdSimpReal q (geomRealMap (simpProj2 T (stdSimpSet q)) _) =
        stdSimpReal q (geomRealMap (simpProj2 T (stdSimpSet q)) _)
      rw [geomRealSimpProd_proj2]
      dsimp only [stdSimpReal, geomRealMap, simpProj2, ContinuousMap.coe_mk]
      rw [CategoryTheory.Functor.map_id]; rfl
    · change geomRealMap (simpProj1 T (stdSimpSet q)) _ =
        geomRealMap (simpProj1 T (stdSimpSet q)) _
      rw [geomRealSimpProd_proj1]; rfl
  have hf : geomRealProdFwd S T (Quot.mk (GeomRealRel (simpProd S T)) ⟨⟨q, (a₁, a₂)⟩, w⟩) =
      (Quot.mk (GeomRealRel S) ⟨⟨q, a₁⟩, w⟩, Quot.mk (GeomRealRel T) ⟨⟨q, a₂⟩, w⟩) := rfl
  rw [hf]
  change geomRealMap (prodLeftSimp S T q a₁)
    (geomRealSimpProd q T (w, Quot.mk (GeomRealRel T) ⟨⟨q, a₂⟩, w⟩)) = _
  rw [hprod]
  change Quot.mk (GeomRealRel (simpProd S T)) ⟨⟨q, (S.map (𝟙 _) a₁, a₂)⟩, w⟩ = _
  rw [S.map_id]

lemma geomRealProdFwd_inv (S T : SimpSet) (q : GeomReal S × GeomReal T) :
    geomRealProdFwd S T (geomRealProdInvFun S T q) = q := by
  rcases q with ⟨e₁, e₂⟩
  refine Quot.inductionOn e₁ fun ⟨⟨k, b⟩, t⟩ => ?_
  rw [Prod.ext_iff]
  constructor
  · change geomRealMap (simpProj1 S T)
      (geomRealMap (prodLeftSimp S T k b) (geomRealSimpProd k T (t, e₂))) =
      Quot.mk (GeomRealRel S) ⟨⟨k, b⟩, t⟩
    rw [geomRealMap_comp]
    have hcomp : simpMapComp (simpProj1 S T) (prodLeftSimp S T k b) =
        simpMapComp (simplexToSimpMap S k b) (simpProj2 T (stdSimpSet k)) := rfl
    rw [hcomp, ← geomRealMap_comp]
    have heval : ∀ u : GeomReal (stdSimpSet k),
        geomRealMap (simplexToSimpMap S k b) u =
        Quot.mk (GeomRealRel S) ⟨⟨k, b⟩, stdSimpReal k u⟩ := fun u =>
      Quot.inductionOn u fun ⟨⟨m, β⟩, w⟩ => Quot.sound (GeomRealRel.glue β b w)
    rw [heval, geomRealSimpProd_proj2]
  · change geomRealMap (simpProj2 S T)
      (geomRealMap (prodLeftSimp S T k b) (geomRealSimpProd k T (t, e₂))) = e₂
    rw [geomRealMap_comp]
    exact geomRealSimpProd_proj1 k T t e₂

/-- Canonical homeomorphism `|S × T| ≃ₜ |S| × |T|` for levelwise finite simplicial sets `S, T`. -/
noncomputable def geomRealProdHomeo (S T : SimpSet)
    (hS : ∀ d, Finite (S.obj d)) (hT : ∀ d, Finite (T.obj d)) :
    GeomReal (simpProd S T) ≃ₜ GeomReal S × GeomReal T where
  toFun := geomRealProdFwd S T
  invFun := geomRealProdInv S T hS hT
  left_inv := geomRealProdInv_fwd S T
  right_inv := geomRealProdFwd_inv S T
  continuous_toFun := (geomRealProdFwd S T).continuous
  continuous_invFun := (geomRealProdInv S T hS hT).continuous

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMAdd
