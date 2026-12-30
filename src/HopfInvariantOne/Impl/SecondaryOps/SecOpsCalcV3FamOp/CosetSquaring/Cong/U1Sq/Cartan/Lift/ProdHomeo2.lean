import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.ProdHomeo

/-!
# Milnor Product Homeomorphism for Two Levelwise-Finite Simplicial Sets

Generalizes `geomRealProdToSimp` and `geomRealProdFromSimp` from `(S, S)` to `(S₁, S₂)`
for any two levelwise-finite simplicial sets `S₁, S₂`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.ProdHomeo2

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Compact.NormalForm
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProdHomeo
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealT2
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.ProdHomeo

noncomputable section

private structure ThickenStep2 (S₁ S₂ : SimpSet)
    (U : Set (GeomReal S₁ × GeomReal S₂)) (L : ℕ) where
  A : Set (GeomReal S₁)
  B : Set (GeomReal S₂)
  C : Set (GeomReal S₁)
  D : Set (GeomReal S₂)
  hAC : A ⊆ C
  hBD : B ⊆ D
  hC_sk : C ⊆ skSet S₁ L
  hD_sk : D ⊆ skSet S₂ L
  hC_comp : IsCompact C
  hD_comp : IsCompact D
  hCD_U : C ×ˢ D ⊆ U
  hA_open : IsOpen ((Subtype.val : skSet S₁ L → GeomReal S₁) ⁻¹' A)
  hB_open : IsOpen ((Subtype.val : skSet S₂ L → GeomReal S₂) ⁻¹' B)

private lemma thicken_step2 (S₁ S₂ : SimpSet)
    (hfin₁ : ∀ d, Finite (S₁.obj d)) (hfin₂ : ∀ d, Finite (S₂.obj d))
    (U : Set (GeomReal S₁ × GeomReal S₂))
    (hU : ∀ L : ℕ, IsOpen ((fun p : skSet S₁ L × skSet S₂ L => (p.1.1, p.2.1)) ⁻¹' U))
    (L : ℕ) (C : Set (GeomReal S₁)) (D : Set (GeomReal S₂))
    (hC_sk : C ⊆ skSet S₁ L) (hD_sk : D ⊆ skSet S₂ L)
    (hC_comp : IsCompact C) (hD_comp : IsCompact D) (hCD_U : C ×ˢ D ⊆ U) :
    ∃ st : ThickenStep2 S₁ S₂ U L, C ⊆ st.A ∧ D ⊆ st.B := by
  haveI : CompactSpace (skSet S₁ L) := compactSpace_skSet S₁ hfin₁ L
  haveI : CompactSpace (skSet S₂ L) := compactSpace_skSet S₂ hfin₂ L
  let C' : Set (skSet S₁ L) := Subtype.val ⁻¹' C
  let D' : Set (skSet S₂ L) := Subtype.val ⁻¹' D
  have hC'_closed : IsClosed C' := hC_comp.isClosed.preimage continuous_subtype_val
  have hD'_closed : IsClosed D' := hD_comp.isClosed.preimage continuous_subtype_val
  have hsub : C' ×ˢ D' ⊆ (fun p : skSet S₁ L × skSet S₂ L => (p.1.1, p.2.1)) ⁻¹' U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩; exact hCD_U ⟨hx, hy⟩
  obtain ⟨V, W, hV, hW, hC'V, hD'W, hVW⟩ :=
    generalized_tube_lemma hC'_closed.isCompact hD'_closed.isCompact (hU L) hsub
  obtain ⟨A', hA'_open, hC'A', hA'clV⟩ := normal_exists_closure_subset hC'_closed hV hC'V
  obtain ⟨B', hB'_open, hD'B', hB'clW⟩ := normal_exists_closure_subset hD'_closed hW hD'W
  refine ⟨{
    A := Subtype.val '' A', B := Subtype.val '' B'
    C := Subtype.val '' closure A', D := Subtype.val '' closure B'
    hAC := Set.image_mono subset_closure, hBD := Set.image_mono subset_closure
    hC_sk := by rintro _ ⟨x, _, rfl⟩; exact x.2
    hD_sk := by rintro _ ⟨y, _, rfl⟩; exact y.2
    hC_comp := isClosed_closure.isCompact.image continuous_subtype_val
    hD_comp := isClosed_closure.isCompact.image continuous_subtype_val
    hCD_U := by
      rintro ⟨_, _⟩ ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
      exact hVW (Set.mk_mem_prod (hA'clV hx) (hB'clW hy))
    hA_open := by rw [Set.preimage_image_eq _ Subtype.val_injective]; exact hA'_open
    hB_open := by rw [Set.preimage_image_eq _ Subtype.val_injective]; exact hB'_open
  }, ?_, ?_⟩
  · intro x hx; exact ⟨⟨x, hC_sk hx⟩, hC'A' hx, rfl⟩
  · intro y hy; exact ⟨⟨y, hD_sk hy⟩, hD'B' hy, rfl⟩

private lemma isOpen_prod_of_skSet2 (S₁ S₂ : SimpSet)
    (hfin₁ : ∀ d, Finite (S₁.obj d)) (hfin₂ : ∀ d, Finite (S₂.obj d))
    (U : Set (GeomReal S₁ × GeomReal S₂))
    (hU : ∀ L : ℕ, IsOpen ((fun p : skSet S₁ L × skSet S₂ L => (p.1.1, p.2.1)) ⁻¹' U)) :
    IsOpen U := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x₀, y₀⟩ hxy
  let L₀ : ℕ := max (normMap S₁ x₀).dim (normMap S₂ y₀).dim
  have hx₀_sk : x₀ ∈ skSet S₁ L₀ := (mem_skSet_iff S₁ L₀ x₀).mpr (le_max_left _ _)
  have hy₀_sk : y₀ ∈ skSet S₂ L₀ := (mem_skSet_iff S₂ L₀ y₀).mpr (le_max_right _ _)
  have h0 := thicken_step2 S₁ S₂ hfin₁ hfin₂ U hU L₀ {x₀} {y₀}
    (Set.singleton_subset_iff.mpr hx₀_sk) (Set.singleton_subset_iff.mpr hy₀_sk)
    isCompact_singleton isCompact_singleton (by rintro ⟨x, y⟩ ⟨rfl, rfl⟩; exact hxy)
  let build : ∀ n : ℕ, ThickenStep2 S₁ S₂ U (L₀ + n) :=
    Nat.rec h0.choose fun n prev =>
      (thicken_step2 S₁ S₂ hfin₁ hfin₂ U hU (L₀ + (n + 1)) prev.C prev.D
        (prev.hC_sk.trans (skSet_mono (Nat.le_succ _)))
        (prev.hD_sk.trans (skSet_mono (Nat.le_succ _)))
        prev.hC_comp prev.hD_comp prev.hCD_U).choose
  have hstep_A : ∀ n : ℕ, (build n).C ⊆ (build (n + 1)).A := fun n =>
    (thicken_step2 S₁ S₂ hfin₁ hfin₂ U hU (L₀ + (n + 1)) (build n).C (build n).D
      ((build n).hC_sk.trans (skSet_mono (Nat.le_succ _)))
      ((build n).hD_sk.trans (skSet_mono (Nat.le_succ _)))
      (build n).hC_comp (build n).hD_comp (build n).hCD_U).choose_spec.1
  have hstep_B : ∀ n : ℕ, (build n).D ⊆ (build (n + 1)).B := fun n =>
    (thicken_step2 S₁ S₂ hfin₁ hfin₂ U hU (L₀ + (n + 1)) (build n).C (build n).D
      ((build n).hC_sk.trans (skSet_mono (Nat.le_succ _)))
      ((build n).hD_sk.trans (skSet_mono (Nat.le_succ _)))
      (build n).hC_comp (build n).hD_comp (build n).hCD_U).choose_spec.2
  have hA_mono : ∀ {m n : ℕ}, m ≤ n → (build m).A ⊆ (build n).A := by
    intro m n hmn; induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact ih.trans ((build k).hAC.trans (hstep_A k))
  have hB_mono : ∀ {m n : ℕ}, m ≤ n → (build m).B ⊆ (build n).B := by
    intro m n hmn; induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact ih.trans ((build k).hBD.trans (hstep_B k))
  let A : Set (GeomReal S₁) := ⋃ n : ℕ, (build n).A
  let B : Set (GeomReal S₂) := ⋃ n : ℕ, (build n).B
  have hA_open : IsOpen A := by
    apply isOpen_of_skSet; intro M
    have hEq : (Subtype.val : skSet S₁ M → GeomReal S₁) ⁻¹' A =
        ⋃ n : ℕ, (Subtype.val : skSet S₁ M → GeomReal S₁) ⁻¹' (build (n + M)).A := by
      ext z; simp only [A, Set.mem_preimage, Set.mem_iUnion]
      exact ⟨fun ⟨n, hn⟩ => ⟨n, hA_mono (Nat.le_add_right n M) hn⟩, fun ⟨n, hn⟩ => ⟨n + M, hn⟩⟩
    rw [hEq]; refine isOpen_iUnion fun n => ?_
    exact (build (n + M)).hA_open.preimage
      (continuous_subtype_val.subtype_mk (fun z : skSet S₁ M => skSet_mono (by omega) z.2))
  have hB_open : IsOpen B := by
    apply isOpen_of_skSet; intro M
    have hEq : (Subtype.val : skSet S₂ M → GeomReal S₂) ⁻¹' B =
        ⋃ n : ℕ, (Subtype.val : skSet S₂ M → GeomReal S₂) ⁻¹' (build (n + M)).B := by
      ext z; simp only [B, Set.mem_preimage, Set.mem_iUnion]
      exact ⟨fun ⟨n, hn⟩ => ⟨n, hB_mono (Nat.le_add_right n M) hn⟩, fun ⟨n, hn⟩ => ⟨n + M, hn⟩⟩
    rw [hEq]; refine isOpen_iUnion fun n => ?_
    exact (build (n + M)).hB_open.preimage
      (continuous_subtype_val.subtype_mk (fun z : skSet S₂ M => skSet_mono (by omega) z.2))
  have hx₀A : x₀ ∈ A := Set.mem_iUnion.mpr ⟨0, h0.choose_spec.1 rfl⟩
  have hy₀B : y₀ ∈ B := Set.mem_iUnion.mpr ⟨0, h0.choose_spec.2 rfl⟩
  have hAB_U : A ×ˢ B ⊆ U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hyn⟩ := Set.mem_iUnion.mp hy
    let k := max m n
    exact (build k).hCD_U
      ⟨(build k).hAC (hA_mono (le_max_left m n) hxm),
       (build k).hBD (hB_mono (le_max_right m n) hyn)⟩
  exact Filter.mem_of_superset ((hA_open.prod hB_open).mem_nhds ⟨hx₀A, hy₀B⟩) hAB_U

private def simpLeftIncl2 (S₁ S₂ : SimpSet) (k : ℕ) (a : S₁.obj k) :
    SimpMap (simpProd S₂ (stdSimpSet k)) (simpProd S₁ S₂) where
  toFun _ p := (S₁.map p.2 a, p.1)
  naturality f p := Prod.ext (S₁.map_comp f p.2 a) rfl

def geomRealProdFromSimp2 (S₁ S₂ : SimpSet) :
    C(GeomReal (simpProd S₁ S₂), GeomReal S₁ × GeomReal S₂) where
  toFun z := (geomRealMap (simpProj1 S₁ S₂) z, geomRealMap (simpProj2 S₁ S₂) z)
  continuous_toFun :=
    (geomRealMap (simpProj1 S₁ S₂)).continuous.prod_mk (geomRealMap (simpProj2 S₁ S₂)).continuous

private def geomRealProdToSimpFun2 (S₁ S₂ : SimpSet) :
    GeomReal S₁ → GeomReal S₂ → GeomReal (simpProd S₁ S₂) :=
  fun x y =>
    Quot.lift (fun p : (Σ d : (Σ m : ℕ, S₁.obj m), StdSimplex d.1) =>
      geomRealMap (simpLeftIncl2 S₁ S₂ p.1.1 p.1.2) (geomRealSimpProd p.1.1 S₂ (p.2, y))) (by
      intro a b hrel
      cases hrel with
      | glue α s u =>
        dsimp only
        rw [← geomRealSimpProd_natural S₂ α u y, geomRealMap_comp]
        refine congrFun (congrArg DFunLike.coe (congrArg geomRealMap ?_)) _
        have hsimp_ext : ∀ {A B : SimpSet} {f g : SimpMap A B}, f.toFun = g.toFun → f = g := by
          rintro A B ⟨f, _⟩ ⟨g, _⟩ rfl; rfl
        apply hsimp_ext; funext m ⟨c, β⟩
        exact Prod.ext (by change S₁.map β (S₁.map α s) = S₁.map (β ≫ α) s; rw [S₁.map_comp]) rfl) x

def geomRealProdToSimp2 (S₁ S₂ : SimpSet)
    (hfin₁ : ∀ d, Finite (S₁.obj d)) (hfin₂ : ∀ d, Finite (S₂.obj d)) :
    C(GeomReal S₁ × GeomReal S₂, GeomReal (simpProd S₁ S₂)) where
  toFun p := geomRealProdToSimpFun2 S₁ S₂ p.1 p.2
  continuous_toFun := by
    rw [continuous_def]; intro U hU
    apply isOpen_prod_of_skSet2 S₁ S₂ hfin₁ hfin₂; intro L
    have hcont_sk : Continuous (fun p : skSet S₁ L × GeomReal S₂ =>
        geomRealProdToSimpFun2 S₁ S₂ p.1.1 p.2) := by
      haveI := compactSpace_skPre S₁ hfin₁ L
      have hq := isQuotientMap_prod_map_id (Z := GeomReal S₂)
        (skQuot S₁ L) (continuous_skQuot S₁ L) (surjective_skQuot S₁ L)
      rw [hq.continuous_iff]
      refine continuous_sigma_prod fun p => ?_
      exact (geomRealMap (simpLeftIncl2 S₁ S₂ p.1.1 p.2)).continuous.comp
        (geomRealSimpProd p.1.1 S₂).continuous
    exact hU.preimage (hcont_sk.comp (continuous_fst.prod_mk (continuous_subtype_val.comp continuous_snd)))

lemma geomRealProdToSimp2_fromSimp (S₁ S₂ : SimpSet)
    (hfin₁ : ∀ d, Finite (S₁.obj d)) (hfin₂ : ∀ d, Finite (S₂.obj d))
    (z : GeomReal (simpProd S₁ S₂)) :
    geomRealProdToSimp2 S₁ S₂ hfin₁ hfin₂ (geomRealProdFromSimp2 S₁ S₂ z) = z := by
  refine Quot.inductionOn z fun ⟨⟨q, ⟨a, b⟩⟩, w⟩ => ?_
  have hprod : geomRealSimpProd q S₂ (w, Quot.mk (GeomRealRel S₂) ⟨⟨q, b⟩, w⟩) =
      Quot.mk (GeomRealRel (simpProd S₂ (stdSimpSet q))) ⟨⟨q, (b, 𝟙 (SimplexCategory.mk q))⟩, w⟩ := by
    apply (geomRealSimpProdHomeo q S₂).symm.injective
    rw [Prod.ext_iff]; constructor
    · change stdSimpReal q (geomRealMap (simpProj2 S₂ (stdSimpSet q)) _) =
        stdSimpReal q (geomRealMap (simpProj2 S₂ (stdSimpSet q)) _)
      rw [geomRealSimpProd_proj2]
      dsimp only [stdSimpReal, geomRealMap, simpProj2, ContinuousMap.coe_mk]
      exact (congrFun (congrArg DFunLike.coe (SimplexCategory.toTop.map_id (SimplexCategory.mk q))) w).symm
    · change geomRealMap (simpProj1 S₂ (stdSimpSet q)) _ = _
      rw [geomRealSimpProd_proj1]; rfl
  dsimp only [geomRealProdToSimp2, geomRealProdFromSimp2, geomRealProdToSimpFun2,
    geomRealMap, simpProj1, simpProj2, ContinuousMap.coe_mk]
  change geomRealMap (simpLeftIncl2 S₁ S₂ q a)
      (geomRealSimpProd q S₂ (w, Quot.mk (GeomRealRel S₂) ⟨⟨q, b⟩, w⟩)) = _
  rw [hprod]
  dsimp only [geomRealMap, simpLeftIncl2, ContinuousMap.coe_mk]
  rw [S₁.map_id]

lemma geomRealProdFromSimp2_toSimp (S₁ S₂ : SimpSet)
    (hfin₁ : ∀ d, Finite (S₁.obj d)) (hfin₂ : ∀ d, Finite (S₂.obj d))
    (p : GeomReal S₁ × GeomReal S₂) :
    geomRealProdFromSimp2 S₁ S₂ (geomRealProdToSimp2 S₁ S₂ hfin₁ hfin₂ p) = p := by
  rcases p with ⟨x, y⟩
  refine Quot.inductionOn x fun ⟨⟨d, a⟩, w⟩ => ?_
  let z := geomRealSimpProd d S₂ (w, y)
  obtain ⟨⟨⟨r, ⟨c, β⟩⟩, u⟩, hz⟩ := Quot.exists_rep z
  have hw : w = SimplexCategory.toTop.map β u := by
    have h2 : stdSimpReal d (geomRealMap (simpProj2 S₂ (stdSimpSet d)) z) = w :=
      geomRealSimpProd_proj2 d S₂ w y
    rw [← hz] at h2
    dsimp only [stdSimpReal, geomRealMap, simpProj2, ContinuousMap.coe_mk] at h2
    exact h2.symm
  have hy : y = Quot.mk (GeomRealRel S₂) ⟨⟨r, c⟩, u⟩ := by
    have h1 : geomRealMap (simpProj1 S₂ (stdSimpSet d)) z = y :=
      geomRealSimpProd_proj1 d S₂ w y
    rw [← hz] at h1; exact h1.symm
  apply Prod.ext
  · change geomRealMap (simpProj1 S₁ S₂) (geomRealMap (simpLeftIncl2 S₁ S₂ d a) z) = _
    rw [← hz]; dsimp only [geomRealMap, simpProj1, simpLeftIncl2, ContinuousMap.coe_mk]
    rw [hw]; exact Quot.sound (GeomRealRel.glue (S := S₁) β a u)
  · change geomRealMap (simpProj2 S₁ S₂) (geomRealMap (simpLeftIncl2 S₁ S₂ d a) z) = y
    rw [← hz, hy]; dsimp only [geomRealMap, simpProj2, simpLeftIncl2, ContinuousMap.coe_mk]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Lift.ProdHomeo2
