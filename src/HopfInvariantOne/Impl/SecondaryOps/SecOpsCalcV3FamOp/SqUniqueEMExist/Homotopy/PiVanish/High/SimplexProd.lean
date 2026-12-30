import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle

/-!
# Simplicial Product Map `StdSimplex k × |S| → |S × Δ^k|`

Constructs `stdSimpSet k`, `stdSimpReal k`, product projections, `prismCoord_sigma`,
the left-inverse and projection identities for `geomRealCyl`, the step retraction
`stepRetract k : Δ^k × Δ¹ → Δ^{k+1}`, and the inductive map `geomRealSimpProd k S`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProd

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PrismCyl
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.GeomRealCyl
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle

/-- The standard `k`-simplex as a simplicial set `Δ^k`. -/
def stdSimpSet (k : ℕ) : SimpSet where
  obj q := SimplexCategory.mk q ⟶ SimplexCategory.mk k
  map α β := α ≫ β
  map_id _ := Category.id_comp _
  map_comp _ _ _ := Category.assoc _ _ _

/-- Continuous realization map `|Δ^k| → StdSimplex k`. -/
noncomputable def stdSimpReal (k : ℕ) : C(GeomReal (stdSimpSet k), StdSimplex k) where
  toFun := Quot.lift (fun p => SimplexCategory.toTop.map p.1.2 p.2) (by
    intro a b hab
    cases hab with
    | glue α β t =>
      change SimplexCategory.toTop.map (α ≫ β) t =
        SimplexCategory.toTop.map β (SimplexCategory.toTop.map α t)
      rw [SimplexCategory.toTop.map_comp]; rfl)
  continuous_toFun := continuous_quot_lift _ (continuous_sigma fun p =>
    (SimplexCategory.toTop.map p.2).continuous)

/-- First projection `S × T → S`. -/
def simpProj1 (S T : SimpSet) : SimpMap (simpProd S T) S where
  toFun _ p := p.1
  naturality _ _ := rfl

/-- Second projection `S × T → T`. -/
def simpProj2 (S T : SimpSet) : SimpMap (simpProd S T) T where
  toFun _ p := p.2
  naturality _ _ := rfl

/-- Product of two simplicial maps. -/
def simpProdMap {S₁ T₁ S₂ T₂ : SimpSet} (f : SimpMap S₁ S₂) (g : SimpMap T₁ T₂) :
    SimpMap (simpProd S₁ T₁) (simpProd S₂ T₂) where
  toFun n p := (f.toFun n p.1, g.toFun n p.2)
  naturality α p := Prod.ext (f.naturality α p.1) (g.naturality α p.2)

/-- Associativity isomorphism `(S × T) × U → S × (T × U)`. -/
def simpProdAssoc (S T U : SimpSet) :
    SimpMap (simpProd (simpProd S T) U) (simpProd S (simpProd T U)) where
  toFun _ p := (p.1.1, (p.1.2, p.2))
  naturality _ _ := rfl

lemma geomRealMap_comp {S T U : SimpSet} (g : SimpMap T U) (f : SimpMap S T) (y : GeomReal S) :
    geomRealMap g (geomRealMap f y) = geomRealMap (simpMapComp g f) y := by
  refine Quot.inductionOn y fun p => ?_
  simp only [geomRealMap, ContinuousMap.coe_mk, simpMapComp]

lemma stdSimplex1_sum (v : StdSimplex 1) :
    (v.1 (0 : Fin 2) : ℝ) + (v.1 (1 : Fin 2) : ℝ) = 1 := by
  have h : ∑ i : Fin 2, (v.1 i : ℝ) = 1 := by
    have hv := congrArg NNReal.toReal v.2
    rw [NNReal.coe_sum] at hv
    exact hv
  simpa [Fin.sum_univ_two] using h

/-- Applying degeneracy `σ k` to `prismCoord k s t` recovers `t`. -/
lemma prismCoord_sigma {q : ℕ} (k : Fin (q + 1)) (s : ℝ) (t : StdSimplex q)
    (hlo : cumSum t k.castSucc ≤ s) (hhi : s ≤ cumSum t k.succ) :
    SimplexCategory.toTop.map (SimplexCategory.σ k)
      ⟨prismCoord k s t, prismCoord_sum k s t hlo hhi⟩ = t := by
  apply Subtype.ext; funext i'; apply NNReal.coe_injective
  let i : Fin (q + 1) := i'
  change ((SimplexCategory.toTop.map (SimplexCategory.σ k)
    ⟨prismCoord k s t, prismCoord_sum k s t hlo hhi⟩).1 i : ℝ) = (t.1 i : ℝ)
  rw [toTopMap_apply_coe]
  by_cases hik : i.1 < k.1
  · have hfilt : Finset.univ.filter (fun j : Fin (q + 2) =>
        (SimplexCategory.σ k).toOrderHom j = i) = {i.castSucc} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        have hv := congrArg Fin.val h; change (k.predAbove j).1 = i.1 at hv
        by_cases hjk : j.1 ≤ k.1
        · have h1 : (k.predAbove j).1 = j.1 := by
            rw [Fin.predAbove_of_le_castSucc _ _ (show j ≤ k.castSucc from hjk)]; rfl
          exact Fin.ext (by change j.1 = i.1; omega)
        · have h1 : (k.predAbove j).1 = j.1 - 1 := by
            rw [Fin.predAbove_of_castSucc_lt _ _ (show k.castSucc < j by
              change k.1 < j.1; omega)]; rfl
          omega
      · rintro rfl; apply Fin.ext; change (k.predAbove i.castSucc).1 = i.1
        rw [Fin.predAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (le_of_lt hik))]; rfl
    rw [hfilt, Finset.sum_singleton]
    change (prismCoord k s t i.castSucc : ℝ) = _
    unfold prismCoord; rw [dif_pos (by simpa using hik)]
    exact congrArg (fun idx : Fin (q + 1) => (t.1 idx : ℝ)) (Fin.ext rfl)
  · by_cases hieq : i = k
    · subst hieq
      have hfilt : Finset.univ.filter (fun j : Fin (q + 2) =>
          (SimplexCategory.σ i).toOrderHom j = i) = {i.castSucc, i.succ} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro h
          have hv := congrArg Fin.val h; change (i.predAbove j).1 = i.1 at hv
          by_cases hjk : j.1 ≤ i.1
          · have h1 : (i.predAbove j).1 = j.1 := by
              rw [Fin.predAbove_of_le_castSucc _ _ (show j ≤ i.castSucc from hjk)]; rfl
            left; exact Fin.ext (by change j.1 = i.1; omega)
          · have h1 : (i.predAbove j).1 = j.1 - 1 := by
              rw [Fin.predAbove_of_castSucc_lt _ _ (show i.castSucc < j by
                change i.1 < j.1; omega)]; rfl
            right; exact Fin.ext (by change j.1 = i.1 + 1; omega)
        · rintro (rfl | rfl)
          · apply Fin.ext; change (i.predAbove i.castSucc).1 = i.1
            rw [Fin.predAbove_of_le_castSucc _ _ le_rfl]; rfl
          · apply Fin.ext; change (i.predAbove i.succ).1 = i.1
            rw [Fin.predAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ i)]; simp
      rw [hfilt, Finset.sum_pair (Fin.ne_of_lt (Fin.castSucc_lt_succ i))]
      change (prismCoord i s t i.castSucc : ℝ) + (prismCoord i s t i.succ : ℝ) = _
      unfold prismCoord
      rw [dif_neg (by simp), dif_pos (by simp), dif_neg (by simp), dif_neg (by simp),
          dif_pos (by simp), Real.coe_toNNReal _ (sub_nonneg.mpr hlo),
          Real.coe_toNNReal _ (sub_nonneg.mpr hhi)]
      have := cumSum_succ t i; linarith
    · have higt : k.1 < i.1 := lt_of_le_of_ne (not_lt.mp hik) (fun h => hieq (Fin.ext h.symm))
      have hfilt : Finset.univ.filter (fun j : Fin (q + 2) =>
          (SimplexCategory.σ k).toOrderHom j = i) = {i.succ} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          have hv := congrArg Fin.val h; change (k.predAbove j).1 = i.1 at hv
          by_cases hjk : j.1 ≤ k.1
          · have h1 : (k.predAbove j).1 = j.1 := by
              rw [Fin.predAbove_of_le_castSucc _ _ (show j ≤ k.castSucc from hjk)]; rfl
            omega
          · have h1 : (k.predAbove j).1 = j.1 - 1 := by
              rw [Fin.predAbove_of_castSucc_lt _ _ (show k.castSucc < j by
                change k.1 < j.1; omega)]; rfl
            exact Fin.ext (by change j.1 = i.1 + 1; omega)
        · rintro rfl; apply Fin.ext; change (k.predAbove i.succ).1 = i.1
          rw [Fin.predAbove_of_castSucc_lt _ _ (show k.castSucc < i.succ by
            change k.1 < i.1 + 1; omega)]; simp
      rw [hfilt, Finset.sum_singleton]
      change (prismCoord k s t i.succ : ℝ) = _
      unfold prismCoord
      rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega)]
      exact congrArg (fun idx : Fin (q + 1) => (t.1 idx : ℝ)) (Fin.ext (by simp))

/-- First projection of `geomRealCyl S (s, y)` is `y`. -/
lemma geomRealCyl_proj1 (S : SimpSet) (s : unitInterval) (y : GeomReal S) :
    geomRealMap (simpProj1 S stdSimpSet1) (geomRealCyl S (s, y)) = y := by
  refine Quot.inductionOn y fun p => ?_
  change geomRealMap (simpProj1 S stdSimpSet1) (cellCylRaw S p.1.2 (unitInterval.symm s, p.2)) = _
  obtain ⟨k, hlo, hhi⟩ := exists_prism_index ((unitInterval.symm s : unitInterval) : ℝ)
    (unitInterval.symm s).2.1 (unitInterval.symm s).2.2 p.2
  rw [cellCylRaw_eq_prismPiece S p.1.2 (unitInterval.symm s, p.2) k hlo hhi]
  unfold prismPiece
  change Quot.mk (GeomRealRel S)
    ⟨⟨p.1.1 + 1, S.map (SimplexCategory.σ k) p.1.2⟩,
     ⟨prismCoord k ((unitInterval.symm s : unitInterval) : ℝ) p.2,
      prismCoord_sum k _ p.2 hlo hhi⟩⟩ = Quot.mk (GeomRealRel S) p
  exact (Quot.sound (GeomRealRel.glue (S := S) (SimplexCategory.σ k) p.1.2 _)).trans
    (by rw [prismCoord_sigma k _ p.2 hlo hhi])

/-- Left inverse of `geomRealCyl`: reconstructing `⟨⟨q, (x, β)⟩, w⟩` from its projections. -/
lemma geomRealCyl_left_inv (S : SimpSet) {q : ℕ} (x : S.obj q) (β : stdSimpSet1.obj q)
    (w : StdSimplex q) :
    geomRealCyl S (⟨((SimplexCategory.toTop.map β w).1 (1 : Fin 2) : ℝ),
      ⟨NNReal.coe_nonneg _, by
        have hsum := stdSimplex1_sum (SimplexCategory.toTop.map β w)
        linarith [NNReal.coe_nonneg ((SimplexCategory.toTop.map β w).1 (0 : Fin 2))]⟩⟩,
      Quot.mk (GeomRealRel S) ⟨⟨q, x⟩, w⟩) =
    Quot.mk (GeomRealRel (simpProd S stdSimpSet1)) ⟨⟨q, (x, β)⟩, w⟩ := by
  let s : unitInterval := ⟨((SimplexCategory.toTop.map β w).1 (1 : Fin 2) : ℝ),
    ⟨NNReal.coe_nonneg _, by
      have hsum := stdSimplex1_sum (SimplexCategory.toTop.map β w)
      linarith [NNReal.coe_nonneg ((SimplexCategory.toTop.map β w).1 (0 : Fin 2))]⟩⟩
  change geomRealCyl S (s, Quot.mk (GeomRealRel S) ⟨⟨q, x⟩, w⟩) = _
  by_cases h0 : ∃ i : Fin (q + 1), β.toOrderHom i = (0 : Fin 2)
  · let S0 : Finset (Fin (q + 1)) := Finset.univ.filter (fun i => β.toOrderHom i = (0 : Fin 2))
    have hS0 : S0.Nonempty := by
      rcases h0 with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let k : Fin (q + 1) := S0.max' hS0
    have hk0 : β.toOrderHom k = (0 : Fin 2) := (Finset.mem_filter.mp (Finset.max'_mem S0 hS0)).2
    have hiff : ∀ i : Fin (q + 1), β.toOrderHom i = (0 : Fin 2) ↔ i.1 ≤ k.1 := by
      intro i; constructor
      · intro hi
        exact Finset.le_max' S0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      · intro hle
        exact Fin.le_zero_iff.mp (hk0 ▸ β.toOrderHom.monotone hle)
    have hsymm : ((unitInterval.symm s : unitInterval) : ℝ) = cumSum w k.succ := by
      have hsum := stdSimplex1_sum (SimplexCategory.toTop.map β w)
      have h1 : ((unitInterval.symm s : unitInterval) : ℝ) =
          ((SimplexCategory.toTop.map β w).1 (0 : Fin 2) : ℝ) := by
        change 1 - ((SimplexCategory.toTop.map β w).1 (1 : Fin 2) : ℝ) = _; linarith
      rw [h1, toTopMap_apply_coe]; unfold cumSum
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcond : (β.toOrderHom i = (0 : Fin 2)) ↔ (i.1 < k.succ.1) := by
        rw [hiff i]; simp only [Fin.val_succ]; omega
      by_cases hi : i.1 < k.succ.1
      · rw [if_pos (hcond.mpr hi), if_pos hi]
      · rw [if_neg (mt hcond.mp hi), if_neg hi]
    have hlo : cumSum w k.castSucc ≤ ((unitInterval.symm s : unitInterval) : ℝ) := by
      rw [hsymm]; exact cumSum_mono w (Fin.castSucc_le_succ k)
    have hhi : ((unitInterval.symm s : unitInterval) : ℝ) ≤ cumSum w k.succ := by rw [hsymm]
    change cellCylRaw S x (unitInterval.symm s, w) = _
    rw [cellCylRaw_eq_prismPiece S x (unitInterval.symm s, w) k hlo hhi]
    have hcoord : (⟨prismCoord k ((unitInterval.symm s : unitInterval) : ℝ) w,
        prismCoord_sum k _ w hlo hhi⟩ : StdSimplex (q + 1)) =
        SimplexCategory.toTop.map (SimplexCategory.δ k.succ) w := by
      apply Subtype.ext; funext j; apply NNReal.coe_injective
      change (prismCoord k ((unitInterval.symm s : unitInterval) : ℝ) w j : ℝ) = _
      rw [toTopMap_delta_coe, hsymm]; unfold prismCoord
      by_cases hjk : j = k.succ
      · subst hjk
        rw [if_pos rfl, dif_neg (by simp), dif_neg (by simp), dif_pos (by simp), sub_self]
        simp
      · rw [if_neg hjk]
        by_cases hj1 : j.1 < k.1
        · rw [dif_pos hj1, dif_pos (by simp; omega)]
        · by_cases hj2 : j.1 = k.1
          · rw [dif_neg hj1, dif_pos hj2, dif_pos (by simp; omega)]
            have hs : cumSum w k.succ - cumSum w k.castSucc = (w.1 k : ℝ) := by
              have := cumSum_succ w k; linarith
            rw [hs, Real.coe_toNNReal _ (NNReal.coe_nonneg _)]
            exact congrArg (fun idx : Fin (q + 1) => (w.1 idx : ℝ)) (Fin.ext hj2.symm)
          · have hj3 : k.1 + 1 < j.1 := by
              have hne : j.1 ≠ k.1 + 1 := fun h => hjk (Fin.ext h)
              omega
            rw [dif_neg hj1, dif_neg hj2, dif_neg (by omega), dif_neg (by simp only [Fin.val_succ]; omega)]
    have hmap : (simpProd S stdSimpSet1).map (SimplexCategory.δ k.succ)
        (S.map (SimplexCategory.σ k) x, shufI q k) = (x, β) := by
      apply Prod.ext
      · change S.map (SimplexCategory.δ k.succ) (S.map (SimplexCategory.σ k) x) = x
        rw [← S.map_comp, SimplexCategory.δ_comp_σ_succ, S.map_id]
      · apply SimplexCategory.Hom.ext; ext i
        change (if (k.succ.succAbove i).1 ≤ k.1 then (0 : Fin 2) else 1).1 = (β.toOrderHom i).1
        by_cases hi : i.1 ≤ k.1
        · have hlt : i.castSucc < k.succ := by show i.1 < k.1 + 1; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
          change (if i.1 ≤ k.1 then (0 : Fin 2) else 1).1 = _
          rw [if_pos hi, (hiff i).mpr hi]
        · have hge : k.succ ≤ i.castSucc := by show k.1 + 1 ≤ i.1; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hge]
          change (if i.1 + 1 ≤ k.1 then (0 : Fin 2) else 1).1 = _
          rw [if_neg (by omega)]
          have hne0 : β.toOrderHom i ≠ (0 : Fin 2) := fun h => hi ((hiff i).mp h)
          have hlt2 : (β.toOrderHom i).1 < 2 := (β.toOrderHom i).2
          have hne0' : (β.toOrderHom i).1 ≠ 0 := fun h => hne0 (Fin.ext h)
          change 1 = (β.toOrderHom i).1; omega
    unfold prismPiece
    change Quot.mk (GeomRealRel (simpProd S stdSimpSet1))
      ⟨⟨q + 1, (S.map (SimplexCategory.σ k) x, shufI q k)⟩,
       ⟨prismCoord k ((unitInterval.symm s : unitInterval) : ℝ) w,
        prismCoord_sum k _ w hlo hhi⟩⟩ = _
    rw [hcoord]
    refine (Quot.sound (GeomRealRel.glue (S := simpProd S stdSimpSet1) (SimplexCategory.δ k.succ)
      (S.map (SimplexCategory.σ k) x, shufI q k) w)).symm.trans ?_
    rw [hmap]
  · have hβ : β = const1Hom q := by
      apply SimplexCategory.Hom.ext; ext i
      have hlt : (β.toOrderHom i).1 < 2 := (β.toOrderHom i).2
      have hne0 : (β.toOrderHom i).1 ≠ 0 := fun h => h0 ⟨i, Fin.ext h⟩
      change (β.toOrderHom i).1 = 1; omega
    have hs1 : s = 1 := by
      apply Subtype.ext; change ((SimplexCategory.toTop.map β w).1 (1 : Fin 2) : ℝ) = 1
      rw [toTopMap_apply_coe, hβ]
      have hfilt : Finset.univ.filter (fun i : Fin (q + 1) =>
          (const1Hom q).toOrderHom i = (1 : Fin 2)) = Finset.univ := by
        ext i; simp [const1Hom]
      rw [hfilt]; have hw := congrArg NNReal.toReal w.2; rw [NNReal.coe_sum] at hw; exact hw
    rw [hs1, geomRealCyl_one, hβ]; rfl

/-- Step retraction `Δ^k × Δ¹ → Δ^{k+1}` given by vertex sum `(β, u) ↦ β + u`. -/
def stepRetract (k : ℕ) : SimpMap (simpProd (stdSimpSet k) stdSimpSet1) (stdSimpSet (k + 1)) where
  toFun _ p := SimplexCategory.mkHom
    ⟨fun i => ⟨(p.1.toOrderHom i).1 + (p.2.toOrderHom i).1,
        by have h1 := (p.1.toOrderHom i).2; have h2 := (p.2.toOrderHom i).2
           change _ < k + 1 at h1; change _ < 2 at h2; omega⟩,
     fun a b hab => by
       have h1 : (p.1.toOrderHom a).1 ≤ (p.1.toOrderHom b).1 := p.1.toOrderHom.monotone hab
       have h2 : (p.2.toOrderHom a).1 ≤ (p.2.toOrderHom b).1 := p.2.toOrderHom.monotone hab
       show (p.1.toOrderHom a).1 + (p.2.toOrderHom a).1 ≤ (p.1.toOrderHom b).1 + (p.2.toOrderHom b).1
       omega⟩
  naturality _ _ := by apply SimplexCategory.Hom.ext; ext i; rfl

/-- Continuous map `StdSimplex k × |S| → |S × Δ^k|` defined inductively via `geomRealCyl`. -/
noncomputable def geomRealSimpProd : ∀ (k : ℕ) (S : SimpSet),
    C(StdSimplex k × GeomReal S, GeomReal (simpProd S (stdSimpSet k)))
  | 0, S =>
      { toFun := fun q => geomRealMap
          ⟨fun _ x => (x, SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩),
           fun _ _ => rfl⟩ q.2
        continuous_toFun := (geomRealMap _).continuous.comp continuous_snd }
  | k + 1, S =>
      let merge : C(StdSimplex (k + 1), StdSimplex k) :=
        SimplexCategory.toTop.map (SimplexCategory.σ (Fin.last k))
      let lastCoord : C(StdSimplex (k + 1), unitInterval) :=
        { toFun := fun t => ⟨(t.1 (Fin.last (k + 1)) : ℝ),
            ⟨NNReal.coe_nonneg _, by
              have hle : (t.1 (Fin.last (k + 1)) : ℝ) ≤ ∑ i : Fin (k + 2), (t.1 i : ℝ) :=
                Finset.single_le_sum (fun i _ => NNReal.coe_nonneg (t.1 i)) (Finset.mem_univ _)
              have hsum : ∑ i : Fin (k + 2), (t.1 i : ℝ) = 1 := by
                simpa [NNReal.coe_sum] using congrArg NNReal.toReal t.2
              linarith⟩⟩
          continuous_toFun :=
            (NNReal.continuous_coe.comp ((continuous_apply (Fin.last (k + 1))).comp
              continuous_subtype_val)).subtype_mk _ }
      let phi : SimpMap (simpProd (simpProd S (stdSimpSet k)) stdSimpSet1)
          (simpProd S (stdSimpSet (k + 1))) :=
        simpMapComp (simpProdMap ⟨fun _ x => x, fun _ _ => rfl⟩ (stepRetract k))
          (simpProdAssoc S (stdSimpSet k) stdSimpSet1)
      { toFun := fun q => geomRealMap phi
          (geomRealCyl (simpProd S (stdSimpSet k))
            (lastCoord q.1, geomRealSimpProd k S (merge q.1, q.2)))
        continuous_toFun := (geomRealMap phi).continuous.comp
          ((geomRealCyl _).continuous.comp
            ((lastCoord.continuous.comp continuous_fst).prod_mk
              ((geomRealSimpProd k S).continuous.comp
                ((merge.continuous.comp continuous_fst).prod_mk continuous_snd)))) }

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProd
