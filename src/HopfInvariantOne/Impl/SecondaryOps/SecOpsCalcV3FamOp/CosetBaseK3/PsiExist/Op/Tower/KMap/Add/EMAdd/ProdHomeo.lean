import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction

/-!
# Milnor Product Homeomorphism for Levelwise-Finite Simplicial Sets

For any simplicial set `S` with `Finite (S.obj d)` for all `d : ℕ` (such as `emSimpSet q`),
proves that the canonical projection map
`geomRealProdFromSimp S : GeomReal (simpProd S S) → GeomReal S × GeomReal S`
is a homeomorphism (`geomRealProdHomeo S : GeomReal S × GeomReal S ≃ₜ GeomReal (simpProd S S)`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.ProdHomeo

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.NormalForm
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProdHomeo
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealT2
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction

/-- `GeomReal S` carries the weak topology from its finite skeleta `skSet S L`. -/
lemma isOpen_of_skSet (S : SimpSet) (U : Set (GeomReal S))
    (hU : ∀ L : ℕ, IsOpen ((Subtype.val : skSet S L → GeomReal S) ⁻¹' U)) :
    IsOpen U := by
  change IsOpen (Quot.mk (GeomRealRel S) ⁻¹' U)
  rw [isOpen_sigma_iff]
  intro ⟨d, x⟩
  let g : StdSimplex d → skSet S d :=
    fun t => skQuot S d ⟨⟨⟨d, Nat.lt_succ_self d⟩, x⟩, t⟩
  have hg : Continuous g :=
    (continuous_skQuot S d).comp continuous_sigmaMk
  exact (hU d).preimage hg

private structure ThickenStep (S : SimpSet) (U : Set (GeomReal S × GeomReal S)) (L : ℕ) where
  A : Set (GeomReal S)
  B : Set (GeomReal S)
  C : Set (GeomReal S)
  D : Set (GeomReal S)
  hAC : A ⊆ C
  hBD : B ⊆ D
  hC_sk : C ⊆ skSet S L
  hD_sk : D ⊆ skSet S L
  hC_comp : IsCompact C
  hD_comp : IsCompact D
  hCD_U : C ×ˢ D ⊆ U
  hA_open : IsOpen ((Subtype.val : skSet S L → GeomReal S) ⁻¹' A)
  hB_open : IsOpen ((Subtype.val : skSet S L → GeomReal S) ⁻¹' B)

private lemma thicken_step (S : SimpSet) (hfin : ∀ d, Finite (S.obj d))
    (U : Set (GeomReal S × GeomReal S))
    (hU : ∀ L : ℕ, IsOpen ((fun p : skSet S L × skSet S L => (p.1.1, p.2.1)) ⁻¹' U))
    (L : ℕ) (C D : Set (GeomReal S))
    (hC_sk : C ⊆ skSet S L) (hD_sk : D ⊆ skSet S L)
    (hC_comp : IsCompact C) (hD_comp : IsCompact D) (hCD_U : C ×ˢ D ⊆ U) :
    ∃ st : ThickenStep S U L, C ⊆ st.A ∧ D ⊆ st.B := by
  haveI : CompactSpace (skSet S L) := compactSpace_skSet S hfin L
  let C' : Set (skSet S L) := Subtype.val ⁻¹' C
  let D' : Set (skSet S L) := Subtype.val ⁻¹' D
  have hC'_closed : IsClosed C' := hC_comp.isClosed.preimage continuous_subtype_val
  have hD'_closed : IsClosed D' := hD_comp.isClosed.preimage continuous_subtype_val
  have hsub : C' ×ˢ D' ⊆ (fun p : skSet S L × skSet S L => (p.1.1, p.2.1)) ⁻¹' U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact hCD_U ⟨hx, hy⟩
  obtain ⟨V, W, hV, hW, hC'V, hD'W, hVW⟩ :=
    generalized_tube_lemma hC'_closed.isCompact hD'_closed.isCompact (hU L) hsub
  obtain ⟨A', hA'_open, hC'A', hA'clV⟩ := normal_exists_closure_subset hC'_closed hV hC'V
  obtain ⟨B', hB'_open, hD'B', hB'clW⟩ := normal_exists_closure_subset hD'_closed hW hD'W
  refine ⟨{
    A := Subtype.val '' A'
    B := Subtype.val '' B'
    C := Subtype.val '' closure A'
    D := Subtype.val '' closure B'
    hAC := Set.image_mono subset_closure
    hBD := Set.image_mono subset_closure
    hC_sk := by rintro _ ⟨x, _, rfl⟩; exact x.2
    hD_sk := by rintro _ ⟨y, _, rfl⟩; exact y.2
    hC_comp := isClosed_closure.isCompact.image continuous_subtype_val
    hD_comp := isClosed_closure.isCompact.image continuous_subtype_val
    hCD_U := by
      rintro ⟨_, _⟩ ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
      exact hVW (Set.mk_mem_prod (hA'clV hx) (hB'clW hy))
    hA_open := by
      rw [Set.preimage_image_eq _ Subtype.val_injective]
      exact hA'_open
    hB_open := by
      rw [Set.preimage_image_eq _ Subtype.val_injective]
      exact hB'_open
  }, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨x, hC_sk hx⟩, hC'A' hx, rfl⟩
  · intro y hy
    exact ⟨⟨y, hD_sk hy⟩, hD'B' hy, rfl⟩

/-- Whitehead/Milnor theorem: for a levelwise-finite simplicial set `S`, a subset of
`GeomReal S × GeomReal S` is open iff its trace on every finite skeleton product
`skSet S L × skSet S L` is open. -/
lemma isOpen_prod_of_skSet (S : SimpSet) (hfin : ∀ d, Finite (S.obj d))
    (U : Set (GeomReal S × GeomReal S))
    (hU : ∀ L : ℕ, IsOpen ((fun p : skSet S L × skSet S L => (p.1.1, p.2.1)) ⁻¹' U)) :
    IsOpen U := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x₀, y₀⟩ hxy
  let L₀ : ℕ := max (normMap S x₀).dim (normMap S y₀).dim
  have hx₀_sk : x₀ ∈ skSet S L₀ := (mem_skSet_iff S L₀ x₀).mpr (le_max_left _ _)
  have hy₀_sk : y₀ ∈ skSet S L₀ := (mem_skSet_iff S L₀ y₀).mpr (le_max_right _ _)
  have h0_exists := thicken_step S hfin U hU L₀ {x₀} {y₀}
    (Set.singleton_subset_iff.mpr hx₀_sk) (Set.singleton_subset_iff.mpr hy₀_sk)
    isCompact_singleton isCompact_singleton (by rintro ⟨x, y⟩ ⟨rfl, rfl⟩; exact hxy)
  let build : ∀ n : ℕ, ThickenStep S U (L₀ + n) :=
    Nat.rec h0_exists.choose fun n prev =>
      (thicken_step S hfin U hU (L₀ + (n + 1)) prev.C prev.D
        (prev.hC_sk.trans (skSet_mono (Nat.le_succ _)))
        (prev.hD_sk.trans (skSet_mono (Nat.le_succ _)))
        prev.hC_comp prev.hD_comp prev.hCD_U).choose
  have hstep_A : ∀ n : ℕ, (build n).C ⊆ (build (n + 1)).A := fun n =>
    (thicken_step S hfin U hU (L₀ + (n + 1)) (build n).C (build n).D
      ((build n).hC_sk.trans (skSet_mono (Nat.le_succ _)))
      ((build n).hD_sk.trans (skSet_mono (Nat.le_succ _)))
      (build n).hC_comp (build n).hD_comp (build n).hCD_U).choose_spec.1
  have hstep_B : ∀ n : ℕ, (build n).D ⊆ (build (n + 1)).B := fun n =>
    (thicken_step S hfin U hU (L₀ + (n + 1)) (build n).C (build n).D
      ((build n).hC_sk.trans (skSet_mono (Nat.le_succ _)))
      ((build n).hD_sk.trans (skSet_mono (Nat.le_succ _)))
      (build n).hC_comp (build n).hD_comp (build n).hCD_U).choose_spec.2
  have hA_mono : ∀ {m n : ℕ}, m ≤ n → (build m).A ⊆ (build n).A := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact ih.trans ((build k).hAC.trans (hstep_A k))
  have hB_mono : ∀ {m n : ℕ}, m ≤ n → (build m).B ⊆ (build n).B := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact ih.trans ((build k).hBD.trans (hstep_B k))
  let A : Set (GeomReal S) := ⋃ n : ℕ, (build n).A
  let B : Set (GeomReal S) := ⋃ n : ℕ, (build n).B
  have hA_open : IsOpen A := by
    apply isOpen_of_skSet
    intro M
    have hEq : (Subtype.val : skSet S M → GeomReal S) ⁻¹' A =
        ⋃ n : ℕ, (Subtype.val : skSet S M → GeomReal S) ⁻¹' (build (n + M)).A := by
      ext z
      simp only [A, Set.mem_preimage, Set.mem_iUnion]
      exact ⟨fun ⟨n, hn⟩ => ⟨n, hA_mono (Nat.le_add_right n M) hn⟩, fun ⟨n, hn⟩ => ⟨n + M, hn⟩⟩
    rw [hEq]
    refine isOpen_iUnion fun n => ?_
    let incl : skSet S M → skSet S (L₀ + (n + M)) :=
      fun z => ⟨z.1, skSet_mono (by omega) z.2⟩
    have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
    exact (build (n + M)).hA_open.preimage hincl
  have hB_open : IsOpen B := by
    apply isOpen_of_skSet
    intro M
    have hEq : (Subtype.val : skSet S M → GeomReal S) ⁻¹' B =
        ⋃ n : ℕ, (Subtype.val : skSet S M → GeomReal S) ⁻¹' (build (n + M)).B := by
      ext z
      simp only [B, Set.mem_preimage, Set.mem_iUnion]
      exact ⟨fun ⟨n, hn⟩ => ⟨n, hB_mono (Nat.le_add_right n M) hn⟩, fun ⟨n, hn⟩ => ⟨n + M, hn⟩⟩
    rw [hEq]
    refine isOpen_iUnion fun n => ?_
    let incl : skSet S M → skSet S (L₀ + (n + M)) :=
      fun z => ⟨z.1, skSet_mono (by omega) z.2⟩
    have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
    exact (build (n + M)).hB_open.preimage hincl
  have hx₀A : x₀ ∈ A := Set.mem_iUnion.mpr ⟨0, h0_exists.choose_spec.1 rfl⟩
  have hy₀B : y₀ ∈ B := Set.mem_iUnion.mpr ⟨0, h0_exists.choose_spec.2 rfl⟩
  have hAB_U : A ×ˢ B ⊆ U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hyn⟩ := Set.mem_iUnion.mp hy
    let k := max m n
    exact (build k).hCD_U
      ⟨(build k).hAC (hA_mono (le_max_left m n) hxm),
       (build k).hBD (hB_mono (le_max_right m n) hyn)⟩
  exact Filter.mem_of_superset ((hA_open.prod hB_open).mem_nhds ⟨hx₀A, hy₀B⟩) hAB_U

private lemma simpMap_ext {S T : SimpSet} {f g : SimpMap S T}
    (h : ∀ m x, f.toFun m x = g.toFun m x) : f = g := by
  rcases f with ⟨f, hf⟩
  rcases g with ⟨g, hg⟩
  congr 1
  funext m x
  exact h m x

/-- Simplicial inclusion `S × Δ^k → S × S` parameterized by a `k`-simplex `a : S.obj k`. -/
private def simpLeftIncl (S : SimpSet) (k : ℕ) (a : S.obj k) :
    SimpMap (simpProd S (stdSimpSet k)) (simpProd S S) where
  toFun _ p := (S.map p.2 a, p.1)
  naturality f p := Prod.ext (S.map_comp f p.2 a) rfl

/-- Canonical continuous map `|S × S| → |S| × |S|`. -/
noncomputable def geomRealProdFromSimp (S : SimpSet) :
    C(GeomReal (simpProd S S), GeomReal S × GeomReal S) where
  toFun z := (geomRealMap (simpProj1 S S) z, geomRealMap (simpProj2 S S) z)
  continuous_toFun :=
    (geomRealMap (simpProj1 S S)).continuous.prod_mk (geomRealMap (simpProj2 S S)).continuous

/-- Set-theoretic inverse `|S| × |S| → |S × S|`. -/
noncomputable def geomRealProdToSimpFun (S : SimpSet) :
    GeomReal S → GeomReal S → GeomReal (simpProd S S) :=
  fun x y =>
    Quot.lift (fun p : (Σ d : (Σ m : ℕ, S.obj m), StdSimplex d.1) =>
      geomRealMap (simpLeftIncl S p.1.1 p.1.2) (geomRealSimpProd p.1.1 S (p.2, y))) (by
      intro a b hrel
      cases hrel with
      | glue α s u =>
        dsimp only
        rw [← geomRealSimpProd_natural S α u y, geomRealMap_comp]
        refine congrFun (congrArg DFunLike.coe (congrArg geomRealMap ?_)) _
        apply simpMap_ext
        intro m ⟨c, β⟩
        exact Prod.ext (by change S.map β (S.map α s) = S.map (β ≫ α) s; rw [S.map_comp]) rfl) x

/-- Continuous inverse `|S| × |S| → |S × S|` for levelwise-finite simplicial sets. -/
noncomputable def geomRealProdToSimp (S : SimpSet) (hfin : ∀ d, Finite (S.obj d)) :
    C(GeomReal S × GeomReal S, GeomReal (simpProd S S)) where
  toFun p := geomRealProdToSimpFun S p.1 p.2
  continuous_toFun := by
    rw [continuous_def]
    intro U hU
    apply isOpen_prod_of_skSet S hfin
    intro L
    have hcont_sk : Continuous (fun p : skSet S L × GeomReal S =>
        geomRealProdToSimpFun S p.1.1 p.2) := by
      haveI := compactSpace_skPre S hfin L
      have hq := isQuotientMap_prod_map_id (Z := GeomReal S)
        (skQuot S L) (continuous_skQuot S L) (surjective_skQuot S L)
      rw [hq.continuous_iff]
      refine continuous_sigma_prod fun p => ?_
      exact (geomRealMap (simpLeftIncl S p.1.1 p.2)).continuous.comp
        (geomRealSimpProd p.1.1 S).continuous
    have hcont_sk2 : Continuous (fun p : skSet S L × skSet S L =>
        geomRealProdToSimpFun S p.1.1 p.2.1) :=
      hcont_sk.comp (continuous_fst.prod_mk (continuous_subtype_val.comp continuous_snd))
    exact hU.preimage hcont_sk2

lemma geomRealProdToSimp_fromSimp (S : SimpSet) (hfin : ∀ d, Finite (S.obj d))
    (z : GeomReal (simpProd S S)) :
    geomRealProdToSimp S hfin (geomRealProdFromSimp S z) = z := by
  refine Quot.inductionOn z fun ⟨⟨q, ⟨a, b⟩⟩, w⟩ => ?_
  have hprod : geomRealSimpProd q S (w, Quot.mk (GeomRealRel S) ⟨⟨q, b⟩, w⟩) =
      Quot.mk (GeomRealRel (simpProd S (stdSimpSet q))) ⟨⟨q, (b, 𝟙 (SimplexCategory.mk q))⟩, w⟩ := by
    apply (geomRealSimpProdHomeo q S).symm.injective
    rw [Prod.ext_iff]
    constructor
    · change stdSimpReal q (geomRealMap (simpProj2 S (stdSimpSet q)) _) =
        stdSimpReal q (geomRealMap (simpProj2 S (stdSimpSet q)) _)
      rw [geomRealSimpProd_proj2]
      dsimp only [stdSimpReal, geomRealMap, simpProj2, ContinuousMap.coe_mk]
      exact (congrFun (congrArg DFunLike.coe (SimplexCategory.toTop.map_id (SimplexCategory.mk q))) w).symm
    · change geomRealMap (simpProj1 S (stdSimpSet q)) _ =
        geomRealMap (simpProj1 S (stdSimpSet q)) _
      rw [geomRealSimpProd_proj1]; rfl
  dsimp only [geomRealProdToSimp, geomRealProdFromSimp, geomRealProdToSimpFun,
    geomRealMap, simpProj1, simpProj2, ContinuousMap.coe_mk]
  change geomRealMap (simpLeftIncl S q a)
      (geomRealSimpProd q S (w, Quot.mk (GeomRealRel S) ⟨⟨q, b⟩, w⟩)) = _
  rw [hprod]
  dsimp only [geomRealMap, simpLeftIncl, ContinuousMap.coe_mk]
  rw [S.map_id]

lemma geomRealProdFromSimp_toSimp (S : SimpSet) (hfin : ∀ d, Finite (S.obj d))
    (p : GeomReal S × GeomReal S) :
    geomRealProdFromSimp S (geomRealProdToSimp S hfin p) = p := by
  rcases p with ⟨x, y⟩
  refine Quot.inductionOn x fun ⟨⟨d, a⟩, w⟩ => ?_
  let z := geomRealSimpProd d S (w, y)
  obtain ⟨⟨⟨r, ⟨c, β⟩⟩, u⟩, hz⟩ := Quot.exists_rep z
  have hw : w = SimplexCategory.toTop.map β u := by
    have h2 : stdSimpReal d (geomRealMap (simpProj2 S (stdSimpSet d)) z) = w :=
      geomRealSimpProd_proj2 d S w y
    rw [← hz] at h2
    dsimp only [stdSimpReal, geomRealMap, simpProj2, ContinuousMap.coe_mk] at h2
    exact h2.symm
  have hy : y = Quot.mk (GeomRealRel S) ⟨⟨r, c⟩, u⟩ := by
    have h1 : geomRealMap (simpProj1 S (stdSimpSet d)) z = y :=
      geomRealSimpProd_proj1 d S w y
    rw [← hz] at h1
    exact h1.symm
  apply Prod.ext
  · change geomRealMap (simpProj1 S S) (geomRealMap (simpLeftIncl S d a) z) = _
    rw [← hz]
    dsimp only [geomRealMap, simpProj1, simpLeftIncl, ContinuousMap.coe_mk]
    rw [hw]
    exact Quot.sound (GeomRealRel.glue (S := S) β a u)
  · change geomRealMap (simpProj2 S S) (geomRealMap (simpLeftIncl S d a) z) = y
    rw [← hz, hy]
    dsimp only [geomRealMap, simpProj2, simpLeftIncl, ContinuousMap.coe_mk]

/-- Milnor product homeomorphism `|S| × |S| ≃ₜ |S × S|` for levelwise-finite simplicial sets. -/
noncomputable def geomRealProdHomeo (S : SimpSet) (hfin : ∀ d, Finite (S.obj d)) :
    GeomReal S × GeomReal S ≃ₜ GeomReal (simpProd S S) where
  toFun := geomRealProdToSimp S hfin
  invFun := geomRealProdFromSimp S
  left_inv := geomRealProdFromSimp_toSimp S hfin
  right_inv := geomRealProdToSimp_fromSimp S hfin
  continuous_toFun := (geomRealProdToSimp S hfin).continuous
  continuous_invFun := (geomRealProdFromSimp S).continuous

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.ProdHomeo
