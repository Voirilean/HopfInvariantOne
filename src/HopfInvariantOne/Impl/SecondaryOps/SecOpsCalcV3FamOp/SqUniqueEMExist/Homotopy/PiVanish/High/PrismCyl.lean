import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism

/-!
# Cell Cylinder Map `cellCylRaw` and Continuity on `I × Δᵖ`

Assembles the prism pieces from `Prism.lean` into the continuous cell cylinder map
`cellCylRaw S x : unitInterval × StdSimplex p → GeomReal (simpProd S stdSimpSet1)`
and proves basic `prismLift` simplicial identities for naturality.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PrismCyl

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism

/-- Every `s ∈ [0, 1]` lies in `[cumSum t k.castSucc, cumSum t k.succ]` for some `k : Fin (p + 1)`. -/
lemma exists_prism_index {p : ℕ} (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (t : StdSimplex p) :
    ∃ k : Fin (p + 1), cumSum t k.castSucc ≤ s ∧ s ≤ cumSum t k.succ := by
  have haux : ∀ m : ℕ, (hm : m ≤ p + 1) → s ≤ cumSum t ⟨m, by omega⟩ →
      ∃ k : Fin (p + 1), cumSum t k.castSucc ≤ s ∧ s ≤ cumSum t k.succ := by
    intro m
    induction m with
    | zero =>
      intro _ hle
      have h0 : s = 0 := le_antisymm (by simpa [cumSum_zero] using hle) hs0
      refine ⟨0, by change cumSum t 0 ≤ s; rw [cumSum_zero, h0], ?_⟩
      rw [h0, cumSum_succ]
      change 0 ≤ cumSum t 0 + (t.1 (0 : Fin (p + 1)) : ℝ)
      rw [cumSum_zero, zero_add]; exact NNReal.coe_nonneg _
    | succ m ih =>
      intro hm hle
      by_cases hprev : s ≤ cumSum t ⟨m, by omega⟩
      · exact ih (by omega) hprev
      · refine ⟨⟨m, by omega⟩, le_of_not_ge hprev, hle⟩
  exact haux (p + 1) le_rfl (by change s ≤ cumSum t (Fin.last (p + 1)); rw [cumSum_last]; exact hs1)

/-- Overlap agreement of `prismPiece` for any two indices `k₁, k₂` containing `s`. -/
lemma prismPiece_eq_of_mem (S : SimpSet) {p : ℕ} (x : S.obj p) (s : ℝ) (t : StdSimplex p)
    {k₁ k₂ : Fin (p + 1)}
    (h1lo : cumSum t k₁.castSucc ≤ s) (h1hi : s ≤ cumSum t k₁.succ)
    (h2lo : cumSum t k₂.castSucc ≤ s) (h2hi : s ≤ cumSum t k₂.succ) :
    prismPiece S x k₁ s t h1lo h1hi = prismPiece S x k₂ s t h2lo h2hi := by
  suffices hle : ∀ (d : ℕ) (a b : Fin (p + 1)), b.1 = a.1 + d →
      (ha1 : cumSum t a.castSucc ≤ s) → (ha2 : s ≤ cumSum t a.succ) →
      (hb1 : cumSum t b.castSucc ≤ s) → (hb2 : s ≤ cumSum t b.succ) →
      prismPiece S x a s t ha1 ha2 = prismPiece S x b s t hb1 hb2 by
    by_cases h : k₁.1 ≤ k₂.1
    · exact hle (k₂.1 - k₁.1) k₁ k₂ (by omega) h1lo h1hi h2lo h2hi
    · exact (hle (k₁.1 - k₂.1) k₂ k₁ (by omega) h2lo h2hi h1lo h1hi).symm
  intro d
  induction d with
  | zero =>
    intro a b hab ha1 ha2 hb1 hb2
    have : a = b := Fin.ext (by omega)
    subst this; rfl
  | succ d ih =>
    intro a b hab ha1 ha2 hb1 hb2
    let k : Fin p := ⟨a.1, by omega⟩
    have ha_eq : a = k.castSucc := Fin.ext rfl
    have hs_eq : s = cumSum t k.castSucc.succ := by
      have h1 : s ≤ cumSum t k.castSucc.succ := by simpa [ha_eq] using ha2
      have h2 : cumSum t k.castSucc.succ ≤ cumSum t b.castSucc :=
        cumSum_mono t (by show k.1 + 1 ≤ b.1; simp [k]; omega)
      exact le_antisymm h1 (le_trans h2 hb1)
    have hlo_k : cumSum t k.castSucc.castSucc ≤ s := by simpa [ha_eq] using ha1
    have hhi_k : s ≤ cumSum t k.castSucc.succ := by simpa [ha_eq] using ha2
    have hlo_ks : cumSum t k.succ.castSucc ≤ s := by rw [hs_eq]; rfl
    have hhi_ks : s ≤ cumSum t k.succ.succ := by
      rw [hs_eq]; exact cumSum_mono t (Fin.le_of_lt (Fin.castSucc_lt_succ k.succ))
    have hstep : prismPiece S x k.castSucc s t hlo_k hhi_k =
        prismPiece S x k.succ s t hlo_ks hhi_ks := by
      generalize_proofs p1 p2 p3 p4
      subst hs_eq
      exact prismPiece_adj_eq S x k t
    have htail := ih k.succ b (by simp [k]; omega) hlo_ks hhi_ks hb1 hb2
    have hrew : ∀ (b' : Fin (p + 1)) (heq : b' = k.castSucc) (h1 h2),
        prismPiece S x b' s t h1 h2 = prismPiece S x k.castSucc s t (heq ▸ h1) (heq ▸ h2) := by
      rintro _ rfl _ _; rfl
    exact (hrew a ha_eq ha1 ha2).trans (hstep.trans htail)

/-- The unoriented cell cylinder map on `I × Δᵖ` (with `s = 0` at `1` and `s = 1` at `0`). -/
noncomputable def cellCylRaw (S : SimpSet) {p : ℕ} (x : S.obj p) (q : unitInterval × StdSimplex p) :
    GeomReal (simpProd S stdSimpSet1) :=
  let h := exists_prism_index (q.1 : ℝ) q.1.2.1 q.1.2.2 q.2
  prismPiece S x h.choose (q.1 : ℝ) q.2 h.choose_spec.1 h.choose_spec.2

lemma cellCylRaw_eq_prismPiece (S : SimpSet) {p : ℕ} (x : S.obj p)
    (q : unitInterval × StdSimplex p) (k : Fin (p + 1))
    (hlo : cumSum q.2 k.castSucc ≤ (q.1 : ℝ)) (hhi : (q.1 : ℝ) ≤ cumSum q.2 k.succ) :
    cellCylRaw S x q = prismPiece S x k (q.1 : ℝ) q.2 hlo hhi := by
  unfold cellCylRaw
  exact prismPiece_eq_of_mem S x (q.1 : ℝ) q.2 _ _ hlo hhi

lemma continuous_cellCylRaw (S : SimpSet) {p : ℕ} (x : S.obj p) :
    Continuous (cellCylRaw S x) := by
  rw [continuous_iff_isClosed]
  intro C hC
  let R : Fin (p + 1) → Set (unitInterval × StdSimplex p) := fun k =>
    { q | cumSum q.2 k.castSucc ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ cumSum q.2 k.succ }
  have hR_closed : ∀ k : Fin (p + 1), IsClosed (R k) := fun k =>
    (isClosed_le ((continuous_cumSum k.castSucc).comp continuous_snd)
      (continuous_subtype_val.comp continuous_fst)).inter
    (isClosed_le (continuous_subtype_val.comp continuous_fst)
      ((continuous_cumSum k.succ).comp continuous_snd))
  have hcover : (Set.univ : Set (unitInterval × StdSimplex p)) = ⋃ k : Fin (p + 1), R k := by
    ext q; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    exact exists_prism_index (q.1 : ℝ) q.1.2.1 q.1.2.2 q.2
  have hpre : cellCylRaw S x ⁻¹' C = ⋃ k : Fin (p + 1), R k ∩ (cellCylRaw S x ⁻¹' C) := by
    rw [← Set.iUnion_inter, ← hcover, Set.univ_inter]
  rw [hpre]
  refine isClosed_iUnion_of_finite fun k => ?_
  let gk : R k → GeomReal (simpProd S stdSimpSet1) := fun q =>
    prismPiece S x k (q.1.1 : ℝ) q.1.2 q.2.1 q.2.2
  have hgk_cont : Continuous gk := by
    let idx : (Σ n : ℕ, (simpProd S stdSimpSet1).obj n) :=
      ⟨p + 1, (S.map (SimplexCategory.σ k) x, shufI p k)⟩
    have hpair : Continuous (fun q : R k => ((q.1.1 : ℝ), q.1.2)) :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prod_mk
        (continuous_snd.comp continuous_subtype_val)
    have hsimp : Continuous (fun q : R k =>
        (⟨prismCoord k (q.1.1 : ℝ) q.1.2, prismCoord_sum k (q.1.1 : ℝ) q.1.2 q.2.1 q.2.2⟩ :
          StdSimplex (p + 1))) :=
      Continuous.subtype_mk (continuous_pi fun j => (continuous_prismCoord k j).comp hpair) _
    exact continuous_quot_mk.comp
      ((continuous_sigmaMk (σ := fun i : (Σ n : ℕ, (simpProd S stdSimpSet1).obj n) => StdSimplex i.1)
        (i := idx)).comp hsimp)
  have hclosed_sub : IsClosed (gk ⁻¹' C) := hC.preimage hgk_cont
  have heq : R k ∩ (cellCylRaw S x ⁻¹' C) = Subtype.val '' (gk ⁻¹' C) := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists]
    constructor
    · rintro ⟨hqR, hqC⟩
      refine ⟨q, hqR, ?_, rfl⟩
      simpa [gk, cellCylRaw_eq_prismPiece S x q k hqR.1 hqR.2] using hqC
    · rintro ⟨q', hq'R, hq'C, rfl⟩
      refine ⟨hq'R, ?_⟩
      simpa [gk, cellCylRaw_eq_prismPiece S x q' k hq'R.1 hq'R.2] using hq'C
  rw [heq]
  exact (hR_closed k).isClosedEmbedding_subtypeVal.isClosedMap _ hclosed_sub

/-- Lift of `α : [q] ⟶ [p]` to `[q+1] ⟶ [p+1]` splitting at index `k : Fin (q+1)`. -/
def prismLift {q p : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk p) (k : Fin (q + 1)) :
    SimplexCategory.mk (q + 1) ⟶ SimplexCategory.mk (p + 1) :=
  SimplexCategory.mkHom
    ⟨fun j : Fin (q + 2) =>
      if h : j.1 ≤ k.1 then (α.toOrderHom (⟨j.1, by omega⟩ : Fin (q + 1))).castSucc
      else (α.toOrderHom (⟨j.1 - 1, by omega⟩ : Fin (q + 1))).succ, by
      intro a b hab
      by_cases ha : a.1 ≤ k.1
      · by_cases hb : b.1 ≤ k.1
        · simp only [ha, hb, dite_true]
          exact Fin.castSucc_le_castSucc_iff.mpr
            (α.toOrderHom.monotone (show (⟨a.1, by omega⟩ : Fin (q + 1)) ≤ ⟨b.1, by omega⟩ from hab))
        · simp only [ha, hb, dite_true, dite_false]
          have h1 : α.toOrderHom (⟨a.1, by omega⟩ : Fin (q + 1)) ≤
              α.toOrderHom (⟨b.1 - 1, by omega⟩ : Fin (q + 1)) :=
            α.toOrderHom.monotone (show (⟨a.1, by omega⟩ : Fin (q + 1)) ≤ ⟨b.1 - 1, by omega⟩ by
              show a.1 ≤ b.1 - 1; omega)
          exact le_trans (Fin.castSucc_le_castSucc_iff.mpr h1) (Fin.le_of_lt (Fin.castSucc_lt_succ _))
      · have hb : ¬ b.1 ≤ k.1 := fun hb => ha (le_trans hab hb)
        simp only [ha, hb, dite_false]
        exact Fin.succ_le_succ_iff.mpr
          (α.toOrderHom.monotone (show (⟨a.1 - 1, by omega⟩ : Fin (q + 1)) ≤ ⟨b.1 - 1, by omega⟩ by
            show a.1 - 1 ≤ b.1 - 1; omega))⟩

lemma prismLift_comp_sigma {q p : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk p)
    (k : Fin (q + 1)) :
    prismLift α k ≫ SimplexCategory.σ (α.toOrderHom k) = SimplexCategory.σ k ≫ α := by
  apply SimplexCategory.Hom.ext; ext j
  show ((SimplexCategory.σ (α.toOrderHom k)).toOrderHom ((prismLift α k).toOrderHom j)).1 =
    (α.toOrderHom ((SimplexCategory.σ k).toOrderHom j)).1
  have hjlt : j.1 < q + 2 := j.2
  by_cases hj : j.1 ≤ k.1
  · let i : Fin (q + 1) := ⟨j.1, by omega⟩
    have hL : (prismLift α k).toOrderHom j = (α.toOrderHom i).castSucc := by
      simp [prismLift, hj, i]
    have hR : (SimplexCategory.σ k).toOrderHom j = i := by
      apply Fin.ext; change (k.predAbove j).1 = j.1
      rw [Fin.predAbove_of_le_castSucc _ _ (by show j.1 ≤ k.1; exact hj)]; rfl
    rw [hL, hR]
    change ((α.toOrderHom k).predAbove (α.toOrderHom i).castSucc).1 = _
    rw [Fin.predAbove_of_le_castSucc _ _
      (Fin.castSucc_le_castSucc_iff.mpr (α.toOrderHom.monotone (show i ≤ k from hj)))]
    rfl
  · let i : Fin (q + 1) := ⟨j.1 - 1, by omega⟩
    have hL : (prismLift α k).toOrderHom j = (α.toOrderHom i).succ := by
      simp [prismLift, hj, i]
    have hR : (SimplexCategory.σ k).toOrderHom j = i := by
      apply Fin.ext; change (k.predAbove j).1 = j.1 - 1
      rw [Fin.predAbove_of_castSucc_lt _ _ (by show k.1 < j.1; omega)]; simp
    rw [hL, hR]
    change ((α.toOrderHom k).predAbove (α.toOrderHom i).succ).1 = _
    have hlt : (α.toOrderHom k).castSucc < (α.toOrderHom i).succ :=
      lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.mpr (α.toOrderHom.monotone (show k ≤ i by show k.1 ≤ j.1 - 1; omega)))
        (Fin.castSucc_lt_succ _)
    rw [Fin.predAbove_of_castSucc_lt _ _ hlt]; rfl

lemma prismLift_comp_shufI {q p : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk p)
    (k : Fin (q + 1)) :
    prismLift α k ≫ shufI p (α.toOrderHom k) = shufI q k := by
  apply SimplexCategory.Hom.ext; ext j
  change ((if ((prismLift α k).toOrderHom j).1 ≤ (α.toOrderHom k).1 then (0 : Fin 2) else 1) : Fin 2).1 =
    ((if j.1 ≤ k.1 then (0 : Fin 2) else 1) : Fin 2).1
  have hjlt : j.1 < q + 2 := j.2
  by_cases hj : j.1 ≤ k.1
  · let i : Fin (q + 1) := ⟨j.1, by omega⟩
    have hL : ((prismLift α k).toOrderHom j).1 = (α.toOrderHom i).1 := by
      simp [prismLift, hj, i]
    have hle : (α.toOrderHom i).1 ≤ (α.toOrderHom k).1 := α.toOrderHom.monotone (show i ≤ k from hj)
    rw [hL, if_pos hle, if_pos hj]
  · let i : Fin (q + 1) := ⟨j.1 - 1, by omega⟩
    have hL : ((prismLift α k).toOrderHom j).1 = (α.toOrderHom i).1 + 1 := by
      simp [prismLift, hj, i]
    have hge : (α.toOrderHom k).1 ≤ (α.toOrderHom i).1 :=
      α.toOrderHom.monotone (show k ≤ i by show k.1 ≤ j.1 - 1; omega)
    rw [hL, if_neg (by omega), if_neg hj]

lemma cumSum_toTopMap {q p : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk p)
    (t : StdSimplex q) (r : Fin (p + 2)) :
    cumSum (SimplexCategory.toTop.map α t) r =
      ∑ i : Fin (q + 1), if (α.toOrderHom i).1 < r.1 then (t.1 i : ℝ) else 0 := by
  unfold cumSum
  simp_rw [toTopMap_apply_coe]
  have h1 : ∀ j : Fin (p + 1),
      (if j.1 < r.1 then ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 1) => α.toOrderHom i = j), (t.1 i : ℝ) else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 1) => α.toOrderHom i = j),
        if (α.toOrderHom i).1 < r.1 then (t.1 i : ℝ) else 0 := by
    intro j
    by_cases hj : j.1 < r.1
    · rw [if_pos hj]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hi, if_pos hj]
    · rw [if_neg hj]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hi, if_neg hj]
  simp_rw [h1]
  exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (f := fun i : Fin (q + 1) => if (α.toOrderHom i).1 < r.1 then (t.1 i : ℝ) else 0)
    (g := fun i : Fin (q + 1) => (α.toOrderHom i : Fin (p + 1))) (fun _ _ => Finset.mem_univ _)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PrismCyl
