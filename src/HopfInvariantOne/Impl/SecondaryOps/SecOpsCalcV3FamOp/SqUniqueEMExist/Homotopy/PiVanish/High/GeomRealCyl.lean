import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PrismNat

/-!
# Geometric Realization Cylinder Map `geomRealCyl` and Simplicial Homotopies

Constructs `geomRealCyl S : C(unitInterval × GeomReal S, GeomReal (simpProd S stdSimpSet1))`
and proves `geomRealHomotopyOfSimp`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealCyl

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PrismCyl
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PrismNat

/-- Whitehead's lemma: if `f : unitInterval × Quot r → Y` becomes continuous after precomposing
with `id × Quot.mk r`, then `f` is continuous. -/
private lemma continuous_of_id_prod_quot {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    {r : E → E → Prop} (f : unitInterval × Quot r → Y)
    (hf : Continuous (fun p : unitInterval × E => f (p.1, Quot.mk r p.2))) :
    Continuous f := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨s, x⟩ hsx
  obtain ⟨e, rfl⟩ := Quot.exists_rep x
  have hcont_s : Continuous (fun t : unitInterval => f (t, Quot.mk r e)) :=
    hf.comp (continuous_id.prod_mk continuous_const)
  obtain ⟨K, hK_comp, hK_int, hK_sub⟩ := exists_compact_subset (hU.preimage hcont_s) hsx
  let W : Set (Quot r) := {x' | ∀ t ∈ K, f (t, x') ∈ U}
  have hW_open : IsOpen W := by
    rw [isOpen_coinduced, isOpen_iff_forall_mem_open]
    intro e' he'
    have hprod_sub : K ×ˢ ({e'} : Set E) ⊆
        (fun p : unitInterval × E => f (p.1, Quot.mk r p.2)) ⁻¹' U := by
      rintro ⟨t, e''⟩ ⟨ht, he''⟩
      dsimp only at ht he''
      rw [Set.mem_singleton_iff.mp he'']
      exact he' t ht
    obtain ⟨V, O, _, hO_open, hK_V, he'_O, hVO_sub⟩ :=
      generalized_tube_lemma hK_comp isCompact_singleton (hU.preimage hf) hprod_sub
    refine ⟨O, ?_, hO_open, he'_O rfl⟩
    intro e'' he'' t ht
    exact hVO_sub (Set.mk_mem_prod (hK_V ht) he'')
  refine ⟨interior K ×ˢ W, ?_, isOpen_interior.prod hW_open, ?_⟩
  · rintro ⟨t, x'⟩ ⟨ht, hx'⟩
    exact hx' t (interior_subset ht)
  · exact ⟨hK_int, fun t ht => hK_sub ht⟩

lemma cellCylRaw_zero (S : SimpSet) {p : ℕ} (x : S.obj p) (t : StdSimplex p) :
    cellCylRaw S x (0, t) =
      geomRealMap (cylIncl1 S) (Quot.mk (GeomRealRel S) ⟨⟨p, x⟩, t⟩) := by
  have hlo : cumSum t (0 : Fin (p + 1)).castSucc ≤ ((0 : unitInterval) : ℝ) := by
    change cumSum t 0 ≤ 0; rw [cumSum_zero]
  have hhi : ((0 : unitInterval) : ℝ) ≤ cumSum t (0 : Fin (p + 1)).succ := by
    change 0 ≤ cumSum t (0 : Fin (p + 1)).succ; rw [cumSum_succ]
    change 0 ≤ cumSum t 0 + (t.1 (0 : Fin (p + 1)) : ℝ); rw [cumSum_zero, zero_add]; exact NNReal.coe_nonneg _
  rw [cellCylRaw_eq_prismPiece S x (0, t) 0 hlo hhi]
  have hcoord : (⟨prismCoord (0 : Fin (p + 1)) 0 t, prismCoord_sum 0 0 t hlo hhi⟩ : StdSimplex (p + 1)) =
      SimplexCategory.toTop.map (SimplexCategory.δ 0) t := by
    apply Subtype.ext; funext (j : Fin (p + 2)); apply NNReal.coe_injective
    change (prismCoord (0 : Fin (p + 1)) 0 t j : ℝ) = _
    rw [toTopMap_delta_coe]; unfold prismCoord
    by_cases hj0 : j = (0 : Fin (p + 2))
    · subst hj0; rw [if_pos rfl, dif_neg (by simp), dif_pos (by simp)]
      change (Real.toNNReal (0 - cumSum t 0) : ℝ) = 0; simp [cumSum_zero]
    · have h1 : ¬ j.1 < (0 : Fin (p + 1)).1 := by simp
      have h2 : j.1 ≠ (0 : Fin (p + 1)).1 := fun h => hj0 (Fin.ext h)
      have hlt : ¬ j.1 < (0 : Fin (p + 2)).1 := by simp
      rw [if_neg hj0, dif_neg hlt, dif_neg h1, dif_neg h2]
      by_cases h3 : j.1 = (0 : Fin (p + 1)).1 + 1
      · rw [dif_pos h3]
        have hs : cumSum t (0 : Fin (p + 1)).succ - 0 = (t.1 (0 : Fin (p + 1)) : ℝ) := by
          rw [cumSum_succ]; change cumSum t 0 + _ - 0 = _; rw [cumSum_zero]; ring
        rw [hs, Real.coe_toNNReal _ (NNReal.coe_nonneg _)]
        exact congrArg (fun idx : Fin (p + 1) => (t.1 idx : ℝ)) (Fin.ext (show 0 = j.1 - 1 by simp at h3; omega))
      · rw [dif_neg h3]
  have hmap : (simpProd S stdSimpSet1).map (SimplexCategory.δ 0)
      (S.map (SimplexCategory.σ 0) x, shufI p 0) = (x, const1Hom p) := by
    apply Prod.ext
    · change S.map (SimplexCategory.δ 0) (S.map (SimplexCategory.σ 0) x) = x
      rw [← S.map_comp]
      change S.map (SimplexCategory.δ (0 : Fin (p + 1)).castSucc ≫ SimplexCategory.σ 0) x = x
      rw [SimplexCategory.δ_comp_σ_self, S.map_id]
    · apply SimplexCategory.Hom.ext; ext i
      change ((if ((0 : Fin (p + 2)).succAbove i).1 ≤ 0 then (0 : Fin 2) else 1) : Fin 2).1 = (1 : Fin 2).1
      have : ((0 : Fin (p + 2)).succAbove i).1 = i.1 + 1 := rfl
      rw [this, if_neg (by omega)]
  unfold prismPiece
  change Quot.mk (GeomRealRel (simpProd S stdSimpSet1))
      ⟨⟨p + 1, (S.map (SimplexCategory.σ 0) x, shufI p 0)⟩,
       ⟨prismCoord (0 : Fin (p + 1)) 0 t, prismCoord_sum 0 0 t hlo hhi⟩⟩ = _
  rw [hcoord]
  refine (Quot.sound (GeomRealRel.glue (S := simpProd S stdSimpSet1) (SimplexCategory.δ 0)
    (S.map (SimplexCategory.σ 0) x, shufI p 0) t)).symm.trans ?_
  rw [hmap]; rfl

lemma cellCylRaw_one (S : SimpSet) {p : ℕ} (x : S.obj p) (t : StdSimplex p) :
    cellCylRaw S x (1, t) =
      geomRealMap (cylIncl0 S) (Quot.mk (GeomRealRel S) ⟨⟨p, x⟩, t⟩) := by
  have hlo : cumSum t (Fin.last p).castSucc ≤ ((1 : unitInterval) : ℝ) := by
    change cumSum t (Fin.last p).castSucc ≤ 1
    rw [← cumSum_last t]; exact cumSum_mono t (Fin.le_last _)
  have hhi : ((1 : unitInterval) : ℝ) ≤ cumSum t (Fin.last p).succ := by
    change 1 ≤ cumSum t (Fin.last (p + 1)); rw [cumSum_last]
  rw [cellCylRaw_eq_prismPiece S x (1, t) (Fin.last p) hlo hhi]
  have hcoord : (⟨prismCoord (Fin.last p) 1 t, prismCoord_sum (Fin.last p) 1 t hlo hhi⟩ : StdSimplex (p + 1)) =
      SimplexCategory.toTop.map (SimplexCategory.δ (Fin.last (p + 1))) t := by
    apply Subtype.ext; funext (j : Fin (p + 2)); apply NNReal.coe_injective
    change (prismCoord (Fin.last p) 1 t j : ℝ) = _
    rw [toTopMap_delta_coe]; unfold prismCoord
    by_cases hjl : j = Fin.last (p + 1)
    · subst hjl
      rw [if_pos rfl, dif_neg (by simp), dif_neg (by simp), dif_pos (by simp)]
      change (Real.toNNReal (cumSum t (Fin.last (p + 1)) - 1) : ℝ) = 0; simp [cumSum_last]
    · have hjlt : j.1 < (Fin.last (p + 1)).1 := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h => hjl (Fin.ext h))
      rw [if_neg hjl, dif_pos hjlt]
      by_cases h1 : j.1 < (Fin.last p).1
      · rw [dif_pos h1]
      · have h2 : j.1 = (Fin.last p).1 := by simp at h1 hjlt ⊢; omega
        rw [dif_neg h1, dif_pos h2]
        have hs : 1 - cumSum t (Fin.last p).castSucc = (t.1 (Fin.last p) : ℝ) := by
          have := cumSum_succ t (Fin.last p)
          have hl : cumSum t (Fin.last p).succ = 1 := cumSum_last t
          linarith
        rw [hs, Real.coe_toNNReal _ (NNReal.coe_nonneg _)]
        exact congrArg (fun idx : Fin (p + 1) => (t.1 idx : ℝ)) (Fin.ext (show p = j.1 by simp at h2; omega))
  have hmap : (simpProd S stdSimpSet1).map (SimplexCategory.δ (Fin.last (p + 1)))
      (S.map (SimplexCategory.σ (Fin.last p)) x, shufI p (Fin.last p)) = (x, const0Hom p) := by
    apply Prod.ext
    · change S.map (SimplexCategory.δ (Fin.last (p + 1))) (S.map (SimplexCategory.σ (Fin.last p)) x) = x
      rw [← S.map_comp]
      change S.map (SimplexCategory.δ (Fin.last p).succ ≫ SimplexCategory.σ (Fin.last p)) x = x
      rw [SimplexCategory.δ_comp_σ_succ, S.map_id]
    · apply SimplexCategory.Hom.ext; ext (i : Fin (p + 1))
      change ((if ((Fin.last (p + 1)).succAbove i).1 ≤ p then (0 : Fin 2) else 1) : Fin 2).1 = (0 : Fin 2).1
      have hsucc : ((Fin.last (p + 1)).succAbove i).1 = i.1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last i)]; rfl
      rw [hsucc, if_pos (Nat.le_of_lt_succ i.2)]
  unfold prismPiece
  change Quot.mk (GeomRealRel (simpProd S stdSimpSet1))
      ⟨⟨p + 1, (S.map (SimplexCategory.σ (Fin.last p)) x, shufI p (Fin.last p))⟩,
       ⟨prismCoord (Fin.last p) 1 t, prismCoord_sum (Fin.last p) 1 t hlo hhi⟩⟩ = _
  rw [hcoord]
  refine (Quot.sound (GeomRealRel.glue (S := simpProd S stdSimpSet1) (SimplexCategory.δ (Fin.last (p + 1)))
    (S.map (SimplexCategory.σ (Fin.last p)) x, shufI p (Fin.last p)) t)).symm.trans ?_
  rw [hmap]; rfl

/-- The continuous cylinder map `I × |S| → |S × Δ¹|` with `0 ↦ i₀` and `1 ↦ i₁`. -/
noncomputable def geomRealCyl (S : SimpSet) :
    C(unitInterval × GeomReal S, GeomReal (simpProd S stdSimpSet1)) where
  toFun q :=
    Quot.lift (fun p : (Σ k : (Σ n : ℕ, S.obj n), StdSimplex k.1) =>
        cellCylRaw S p.1.2 (unitInterval.symm q.1, p.2))
      (by
        intro a b hab
        cases hab with
        | glue α x t => exact cellCylRaw_natural S α x (unitInterval.symm q.1) t)
      q.2
  continuous_toFun := by
    refine continuous_of_id_prod_quot _ ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨s, ⟨k, t⟩⟩
    let mk_k : StdSimplex k.1 → Σ k' : (Σ n : ℕ, S.obj n), StdSimplex k'.1 :=
      @Sigma.mk (Σ n : ℕ, S.obj n) (fun k' => StdSimplex k'.1) k
    have hopen : IsOpen ((Set.univ : Set unitInterval) ×ˢ (mk_k '' (Set.univ : Set (StdSimplex k.1)))) :=
      isOpen_univ.prod ((@isOpenMap_sigmaMk (Σ n : ℕ, S.obj n) (fun k' => StdSimplex k'.1) _ k)
        Set.univ isOpen_univ)
    have hcont_k : Continuous (fun q : unitInterval × StdSimplex k.1 =>
        cellCylRaw S k.2 (unitInterval.symm q.1, q.2)) :=
      (continuous_cellCylRaw S k.2).comp
        ((unitInterval.continuous_symm.comp continuous_fst).prod_mk continuous_snd)
    have hmem : (s, (⟨k, t⟩ : Σ k' : (Σ n : ℕ, S.obj n), StdSimplex k'.1)) ∈
        Set.univ ×ˢ (mk_k '' Set.univ) := ⟨trivial, ⟨t, trivial, rfl⟩⟩
    have hcont_on : ContinuousOn (fun p : unitInterval × (Σ k' : (Σ n : ℕ, S.obj n), StdSimplex k'.1) =>
        cellCylRaw S p.2.1.2 (unitInterval.symm p.1, p.2.2))
        (Set.univ ×ˢ (mk_k '' Set.univ)) := by
      let emb : unitInterval × StdSimplex k.1 → unitInterval × (Σ k' : (Σ n : ℕ, S.obj n), StdSimplex k'.1) :=
        fun q => (q.1, ⟨k, q.2⟩)
      have hemb_open : IsOpenMap emb := IsOpenMap.prodMap IsOpenMap.id isOpenMap_sigmaMk
      rw [continuousOn_iff_continuous_restrict, continuous_def]
      intro V hV
      have hpre_open : IsOpen (emb ⁻¹' ((fun p : unitInterval × (Σ k' : (Σ n : ℕ, S.obj n), StdSimplex k'.1) =>
          cellCylRaw S p.2.1.2 (unitInterval.symm p.1, p.2.2)) ⁻¹' V)) :=
        hV.preimage hcont_k
      have himg_open : IsOpen (emb '' (emb ⁻¹' ((fun p : unitInterval × (Σ k' : (Σ n : ℕ, S.obj n), StdSimplex k'.1) =>
          cellCylRaw S p.2.1.2 (unitInterval.symm p.1, p.2.2)) ⁻¹' V))) :=
        hemb_open _ hpre_open
      rw [isOpen_induced_iff]
      refine ⟨_, himg_open, ?_⟩
      ext ⟨⟨s', ⟨k', t'⟩⟩, hmem'⟩
      rcases hmem'.2 with ⟨t'', _, heq⟩
      cases heq
      simp only [Set.mem_preimage, Set.mem_image, Set.restrict_apply]
      constructor
      · rintro ⟨⟨s₀, t₀⟩, hV0, heq0⟩
        cases heq0; exact hV0
      · intro hV'
        exact ⟨(s', t''), hV', rfl⟩
    exact hcont_on.continuousAt (hopen.mem_nhds hmem)

lemma geomRealCyl_zero (S : SimpSet) (y : GeomReal S) :
    geomRealCyl S (0, y) = geomRealMap (cylIncl0 S) y := by
  refine Quot.inductionOn y fun p => ?_
  change cellCylRaw S p.1.2 (unitInterval.symm 0, p.2) = _
  rw [unitInterval.symm_zero]
  exact cellCylRaw_one S p.1.2 p.2

lemma geomRealCyl_one (S : SimpSet) (y : GeomReal S) :
    geomRealCyl S (1, y) = geomRealMap (cylIncl1 S) y := by
  refine Quot.inductionOn y fun p => ?_
  change cellCylRaw S p.1.2 (unitInterval.symm 1, p.2) = _
  rw [unitInterval.symm_one]
  exact cellCylRaw_zero S p.1.2 p.2

/-- A simplicial homotopy `S × Δ¹ → T` induces a topological homotopy `|H ∘ i₀| ≃ |H ∘ i₁|`. -/
noncomputable def geomRealHomotopyOfSimp {S T : SimpSet}
    (H : SimpMap (simpProd S stdSimpSet1) T) :
    ContinuousMap.Homotopy
      (geomRealMap (simpMapComp H (cylIncl0 S)))
      (geomRealMap (simpMapComp H (cylIncl1 S))) where
  toFun q := geomRealMap H (geomRealCyl S q)
  continuous_toFun := (geomRealMap H).continuous.comp (geomRealCyl S).continuous
  map_zero_left y := by
    change geomRealMap H (geomRealCyl S (0, y)) = _
    rw [geomRealCyl_zero]
    refine Quot.inductionOn y fun p => ?_
    simp only [geomRealMap, ContinuousMap.coe_mk, simpMapComp, cylIncl0]
  map_one_left y := by
    change geomRealMap H (geomRealCyl S (1, y)) = _
    rw [geomRealCyl_one]
    refine Quot.inductionOn y fun p => ?_
    simp only [geomRealMap, ContinuousMap.coe_mk, simpMapComp, cylIncl1]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealCyl
