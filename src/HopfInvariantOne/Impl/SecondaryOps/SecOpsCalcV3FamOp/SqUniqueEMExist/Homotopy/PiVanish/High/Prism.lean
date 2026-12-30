import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Simplicial Cylinder and Prism Pieces on `I × Δᵖ`

Defines `simpProd`, `stdSimpSet1`, the `(p + 1)`-simplex prism coordinates `prismCoord`,
the piece maps `prismPiece` on closed regions `R_k = {F_k ≤ s ≤ F_{k+1}}`, and proves
adjacent agreement `prismPiece_adj_eq` along shared faces.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-- Product of two simplicial sets. -/
def simpProd (S T : SimpSet) : SimpSet where
  obj m := S.obj m × T.obj m
  map f x := (S.map f x.1, T.map f x.2)
  map_id x := Prod.ext (S.map_id x.1) (T.map_id x.2)
  map_comp f g x := Prod.ext (S.map_comp f g x.1) (T.map_comp f g x.2)

/-- The standard 1-simplex simplicial set `Δ¹`. -/
def stdSimpSet1 : SimpSet where
  obj m := SimplexCategory.mk m ⟶ SimplexCategory.mk 1
  map f u := f ≫ u
  map_id u := Category.id_comp u
  map_comp f g u := Category.assoc f g u

/-- The constant morphism `[m] → [1]` at `0`. -/
def const0Hom (m : ℕ) : SimplexCategory.mk m ⟶ SimplexCategory.mk 1 :=
  SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

/-- The constant morphism `[m] → [1]` at `1`. -/
def const1Hom (m : ℕ) : SimplexCategory.mk m ⟶ SimplexCategory.mk 1 :=
  SimplexCategory.mkHom ⟨fun _ => 1, fun _ _ _ => le_rfl⟩

/-- Inclusion `i₀ : S → S × Δ¹` at vertex `0`. -/
def cylIncl0 (S : SimpSet) : SimpMap S (simpProd S stdSimpSet1) where
  toFun m x := (x, const0Hom m)
  naturality α _ := by
    apply Prod.ext rfl
    apply SimplexCategory.Hom.ext; ext i; rfl

/-- Inclusion `i₁ : S → S × Δ¹` at vertex `1`. -/
def cylIncl1 (S : SimpSet) : SimpMap S (simpProd S stdSimpSet1) where
  toFun m x := (x, const1Hom m)
  naturality α _ := by
    apply Prod.ext rfl
    apply SimplexCategory.Hom.ext; ext i; rfl

/-- Composition of simplicial maps. -/
def simpMapComp {S T U : SimpSet} (g : SimpMap T U) (f : SimpMap S T) : SimpMap S U where
  toFun m x := g.toFun m (f.toFun m x)
  naturality α x := by dsimp only; rw [f.naturality, g.naturality]

/-- The `k`-th shuffle map `[p+1] → [1]` sending `j ≤ k` to `0` and `j > k` to `1`. -/
def shufI (p : ℕ) (k : Fin (p + 1)) : SimplexCategory.mk (p + 1) ⟶ SimplexCategory.mk 1 :=
  SimplexCategory.mkHom
    ⟨fun j => if j.1 ≤ k.1 then 0 else 1, by
      intro a b hab
      change (if a.1 ≤ k.1 then (0 : Fin 2) else 1) ≤ (if b.1 ≤ k.1 then 0 else 1)
      by_cases ha : a.1 ≤ k.1
      · by_cases hb : b.1 ≤ k.1 <;> simp [ha, hb]
      · have hb : ¬ b.1 ≤ k.1 := fun hb => ha (le_trans hab hb)
        simp [ha, hb]⟩

/-- Coordinate formula for `SimplexCategory.toTop.map f t`. -/
lemma toTopMap_apply {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (t : StdSimplex m) (j : Fin (n + 1)) :
    (SimplexCategory.toTop.map f t).1 j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => f.toOrderHom i = j), t.1 i := by
  change (SimplexCategory.toTopMap f t).1 j = _
  simp [SimplexCategory.toTopMap, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  convert rfl

lemma toTopMap_apply_coe {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (t : StdSimplex m) (j : Fin (n + 1)) :
    ((SimplexCategory.toTop.map f t).1 j : ℝ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => f.toOrderHom i = j), (t.1 i : ℝ) := by
  rw [toTopMap_apply]; push_cast; rfl

/-- Coordinate formula for face inclusion `SimplexCategory.toTop.map (δ r) t`. -/
lemma toTopMap_delta_coe {p : ℕ} (r : Fin (p + 2)) (t : StdSimplex p) (j : Fin (p + 2)) :
    ((SimplexCategory.toTop.map (SimplexCategory.δ r) t).1 j : ℝ) =
      if j = r then 0
      else if hlt : j.1 < r.1 then (t.1 (⟨j.1, by omega⟩ : Fin (p + 1)) : ℝ)
      else (t.1 (⟨j.1 - 1, by omega⟩ : Fin (p + 1)) : ℝ) := by
  rw [toTopMap_apply_coe]
  by_cases hjeq : j = r
  · subst hjeq; simp only [ite_true]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact absurd hi (Fin.succAbove_ne j i)
  · simp only [hjeq, ite_false]
    by_cases hlt : j.1 < r.1
    · simp only [hlt, dif_pos]
      let i₀ : Fin (p + 1) := ⟨j.1, by omega⟩
      have hi₀ : (SimplexCategory.δ r).toOrderHom i₀ = j := by
        apply Fin.ext; change (r.succAbove i₀).1 = j.1
        rw [Fin.succAbove_of_castSucc_lt _ _ (by show i₀.1 < r.1; exact hlt)]; rfl
      rw [Finset.sum_eq_single i₀]
      · intro i hi hne; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact absurd (Fin.succAbove_right_injective (hi.trans hi₀.symm)) hne
      · intro hmem; exfalso; apply hmem
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
    · rw [dif_neg hlt]
      have hjne : j.1 ≠ r.1 := fun h => hjeq (Fin.ext h)
      let i₀ : Fin (p + 1) := ⟨j.1 - 1, by omega⟩
      have hi₀ : (SimplexCategory.δ r).toOrderHom i₀ = j := by
        apply Fin.ext; change (r.succAbove i₀).1 = j.1
        have hle : r ≤ i₀.castSucc := by show r.1 ≤ j.1 - 1; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hle]
        show (j.1 - 1) + 1 = j.1; omega
      rw [Finset.sum_eq_single i₀]
      · intro i hi hne; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact absurd (Fin.succAbove_right_injective (hi.trans hi₀.symm)) hne
      · intro hmem; exfalso; apply hmem
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩

/-- Cumulative barycentric sums `F(t, j) = ∑_{i < j} t_i`. -/
noncomputable def cumSum {p : ℕ} (t : StdSimplex p) (j : Fin (p + 2)) : ℝ :=
  ∑ i : Fin (p + 1), if i.1 < j.1 then (t.1 i : ℝ) else 0

lemma cumSum_zero {p : ℕ} (t : StdSimplex p) : cumSum t 0 = 0 := by
  simp [cumSum]

lemma cumSum_last {p : ℕ} (t : StdSimplex p) : cumSum t (Fin.last (p + 1)) = 1 := by
  unfold cumSum
  have h1 : ∀ i : Fin (p + 1), i.1 < (Fin.last (p + 1)).1 := fun i => i.2
  simp_rw [h1, ite_true]
  have hsum : ∑ i : Fin (p + 1), t.1 i = 1 := t.2
  exact_mod_cast hsum

lemma cumSum_succ {p : ℕ} (t : StdSimplex p) (k : Fin (p + 1)) :
    cumSum t k.succ = cumSum t k.castSucc + (t.1 k : ℝ) := by
  unfold cumSum
  have htk : (t.1 k : ℝ) = ∑ i : Fin (p + 1), if i = k then (t.1 i : ℝ) else 0 := by simp
  rw [htk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hlt : i.1 < k.1
  · have h1 : i.1 < k.succ.1 := by simp [Fin.succ]; omega
    have h2 : i ≠ k := fun h => by subst h; omega
    have h3 : i.1 < k.castSucc.1 := hlt
    rw [if_pos h1, if_pos h3, if_neg h2, add_zero]
  · by_cases heq : i = k
    · subst heq
      have h1 : i.1 < i.succ.1 := by simp [Fin.succ]
      have h3 : ¬ i.1 < i.castSucc.1 := by simp
      rw [if_pos h1, if_neg h3, if_pos rfl, zero_add]
    · have h1 : ¬ i.1 < k.succ.1 := by
        intro h; apply heq; apply Fin.ext; simp [Fin.succ] at h; omega
      have h3 : ¬ i.1 < k.castSucc.1 := hlt
      rw [if_neg h1, if_neg h3, if_neg heq, add_zero]

lemma cumSum_mono {p : ℕ} (t : StdSimplex p) : Monotone (cumSum t) := by
  intro a b hab
  unfold cumSum
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 (lt_of_lt_of_le h1 hab)
  · exact NNReal.coe_nonneg _
  · exact le_rfl

lemma continuous_cumSum {p : ℕ} (j : Fin (p + 2)) :
    Continuous (fun t : StdSimplex p => cumSum t j) := by
  unfold cumSum
  refine continuous_finset_sum _ fun i _ => ?_
  by_cases h : i.1 < j.1
  · simp only [h, ite_true]
    exact NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)
  · simp only [h, ite_false]
    exact continuous_const

/-- Clamped barycentric coordinates on the `k`-th prism simplex of `I × Δ^p`. -/
noncomputable def prismCoord {p : ℕ} (k : Fin (p + 1)) (s : ℝ) (t : StdSimplex p)
    (j : Fin (p + 2)) : NNReal :=
  if h1 : j.1 < k.1 then t.1 (⟨j.1, by omega⟩ : Fin (p + 1))
  else if h2 : j.1 = k.1 then Real.toNNReal (s - cumSum t k.castSucc)
  else if h3 : j.1 = k.1 + 1 then Real.toNNReal (cumSum t k.succ - s)
  else t.1 (⟨j.1 - 1, by omega⟩ : Fin (p + 1))

lemma continuous_prismCoord {p : ℕ} (k : Fin (p + 1)) (j : Fin (p + 2)) :
    Continuous (fun q : ℝ × StdSimplex p => prismCoord k q.1 q.2 j) := by
  unfold prismCoord
  split_ifs
  · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
  · exact continuous_real_toNNReal.comp
      (continuous_fst.sub ((continuous_cumSum k.castSucc).comp continuous_snd))
  · exact continuous_real_toNNReal.comp
      (((continuous_cumSum k.succ).comp continuous_snd).sub continuous_fst)
  · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)

lemma prismCoord_sum {p : ℕ} (k : Fin (p + 1)) (s : ℝ) (t : StdSimplex p)
    (hlo : cumSum t k.castSucc ≤ s) (hhi : s ≤ cumSum t k.succ) :
    ∑ j : Fin (p + 2), prismCoord k s t j = 1 := by
  apply NNReal.coe_injective
  push_cast
  have hsum : (∑ i : Fin (p + 1), (t.1 i : ℝ)) = 1 := by exact_mod_cast t.2
  rw [← hsum, Fin.sum_univ_succAbove _ k.succ]
  have hlast : (prismCoord k s t k.succ : ℝ) = cumSum t k.succ - s := by
    unfold prismCoord
    have h1 : ¬ k.succ.1 < k.1 := by simp
    have h2 : ¬ k.succ.1 = k.1 := by simp
    have h3 : k.succ.1 = k.1 + 1 := by simp
    rw [dif_neg h1, dif_neg h2, dif_pos h3, Real.coe_toNNReal _ (sub_nonneg.mpr hhi)]
  rw [hlast]
  have hk_term : ∑ i : Fin (p + 1), (prismCoord k s t (k.succ.succAbove i) : ℝ) =
      (∑ i : Fin (p + 1), (t.1 i : ℝ)) - (t.1 k : ℝ) + (s - cumSum t k.castSucc) := by
    have hsplit : ∀ f : Fin (p + 1) → ℝ,
        ∑ i : Fin (p + 1), f i = f k + ∑ i ∈ Finset.univ.erase k, f i :=
      fun f => (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
    rw [hsplit (fun i => (prismCoord k s t (k.succ.succAbove i) : ℝ)),
        hsplit (fun i => (t.1 i : ℝ))]
    have hk1 : (prismCoord k s t (k.succ.succAbove k) : ℝ) = s - cumSum t k.castSucc := by
      have hsuccAbove : k.succ.succAbove k = k.castSucc :=
        Fin.succAbove_of_castSucc_lt k.succ k (Fin.castSucc_lt_succ k)
      rw [hsuccAbove]; unfold prismCoord
      have h1 : ¬ k.castSucc.1 < k.1 := by simp
      have h2 : k.castSucc.1 = k.1 := by simp
      rw [dif_neg h1, dif_pos h2, Real.coe_toNNReal _ (sub_nonneg.mpr hlo)]
    rw [hk1]
    have hrest : ∑ i ∈ Finset.univ.erase k, (prismCoord k s t (k.succ.succAbove i) : ℝ) =
        ∑ i ∈ Finset.univ.erase k, (t.1 i : ℝ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ k := Finset.ne_of_mem_erase hi
      by_cases hlt : i < k
      · have hs : k.succ.succAbove i = i.castSucc :=
          Fin.succAbove_of_castSucc_lt k.succ i
            (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hlt) (Fin.castSucc_lt_succ k))
        rw [hs]; unfold prismCoord
        have h1 : i.castSucc.1 < k.1 := hlt
        rw [dif_pos h1]; rfl
      · have hgt : k < i := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        have hs : k.succ.succAbove i = i.succ :=
          Fin.succAbove_of_le_castSucc k.succ i (Fin.succ_le_castSucc_iff.mpr hgt)
        rw [hs]; unfold prismCoord
        have h1 : ¬ i.succ.1 < k.1 := by simp; omega
        have h2 : ¬ i.succ.1 = k.1 := by simp; omega
        have h3 : ¬ i.succ.1 = k.1 + 1 := by simp; omega
        rw [dif_neg h1, dif_neg h2, dif_neg h3]; rfl
    rw [hrest]; ring
  rw [hk_term, cumSum_succ]; ring

/-- The `k`-th prism piece map on the closed subset `R_k = {F k ≤ s ≤ F (k+1)}`. -/
noncomputable def prismPiece (S : SimpSet) {p : ℕ} (x : S.obj p) (k : Fin (p + 1))
    (s : ℝ) (t : StdSimplex p) (hlo : cumSum t k.castSucc ≤ s) (hhi : s ≤ cumSum t k.succ) :
    GeomReal (simpProd S stdSimpSet1) :=
  Quot.mk (GeomRealRel (simpProd S stdSimpSet1))
    ⟨⟨p + 1, (S.map (SimplexCategory.σ k) x, shufI p k)⟩,
     ⟨prismCoord k s t, prismCoord_sum k s t hlo hhi⟩⟩

lemma prismPiece_adj_eq (S : SimpSet) {p : ℕ} (x : S.obj p) (k : Fin p)
    (t : StdSimplex p) :
    let s := cumSum t k.castSucc.succ
    prismPiece S x k.castSucc s t
      (cumSum_mono t (Fin.le_of_lt (Fin.castSucc_lt_succ k.castSucc))) le_rfl =
    prismPiece S x k.succ s t le_rfl
      (cumSum_mono t (Fin.le_of_lt (Fin.castSucc_lt_succ k.succ))) := by
  intro s
  have hface_left :
      (⟨prismCoord k.castSucc s t,
        prismCoord_sum k.castSucc s t
          (cumSum_mono t (Fin.le_of_lt (Fin.castSucc_lt_succ k.castSucc))) le_rfl⟩ : StdSimplex (p + 1)) =
      SimplexCategory.toTop.map (SimplexCategory.δ k.succ.castSucc) t := by
    apply Subtype.ext; funext j; apply NNReal.coe_injective
    change (prismCoord k.castSucc s t j : ℝ) = _
    rw [toTopMap_delta_coe]; unfold prismCoord
    by_cases h1 : j.1 < k.castSucc.1
    · have hjne : j ≠ k.succ.castSucc := fun h => by subst h; simp at h1
      have hjlt : j.1 < k.succ.castSucc.1 := by simp at h1 ⊢; omega
      rw [dif_pos h1, if_neg hjne, dif_pos hjlt]
    · by_cases h2 : j.1 = k.castSucc.1
      · have hjne : j ≠ k.succ.castSucc := fun h => by subst h; simp at h2
        have hjlt : j.1 < k.succ.castSucc.1 := by simp at h2 ⊢; omega
        rw [dif_neg h1, dif_pos h2, if_neg hjne, dif_pos hjlt]
        have hs : s - cumSum t k.castSucc.castSucc = (t.1 k.castSucc : ℝ) := by
          dsimp only [s]; rw [cumSum_succ]; ring
        rw [hs, Real.coe_toNNReal _ (NNReal.coe_nonneg _)]
        exact congrArg (fun idx : Fin (p + 1) => (t.1 idx : ℝ)) (Fin.ext h2.symm)
      · by_cases h3 : j.1 = k.castSucc.1 + 1
        · have hjeq : j = k.succ.castSucc := Fin.ext (by simp [h3])
          rw [dif_neg h1, dif_neg h2, dif_pos h3, if_pos hjeq]
          simp [s]
        · have hjne : j ≠ k.succ.castSucc := fun h => by subst h; apply h3; simp
          have hjlt : ¬ j.1 < k.succ.castSucc.1 := by simp at h1 h2 h3 ⊢; omega
          rw [dif_neg h1, dif_neg h2, dif_neg h3, if_neg hjne, dif_neg hjlt]
  have hface_right :
      (⟨prismCoord k.succ s t,
        prismCoord_sum k.succ s t le_rfl
          (cumSum_mono t (Fin.le_of_lt (Fin.castSucc_lt_succ k.succ)))⟩ : StdSimplex (p + 1)) =
      SimplexCategory.toTop.map (SimplexCategory.δ k.succ.castSucc) t := by
    apply Subtype.ext; funext j; apply NNReal.coe_injective
    change (prismCoord k.succ s t j : ℝ) = _
    rw [toTopMap_delta_coe]; unfold prismCoord
    by_cases h1 : j.1 < k.succ.1
    · have hjne : j ≠ k.succ.castSucc := fun h => by subst h; simp at h1
      have hjlt : j.1 < k.succ.castSucc.1 := h1
      rw [dif_pos h1, if_neg hjne, dif_pos hjlt]
    · by_cases h2 : j.1 = k.succ.1
      · have hjeq : j = k.succ.castSucc := Fin.ext (by simp [h2])
        have hks : k.castSucc.succ = k.succ.castSucc := rfl
        rw [dif_neg h1, dif_pos h2, if_pos hjeq]
        simp [s, hks]
      · by_cases h3 : j.1 = k.succ.1 + 1
        · have hjne : j ≠ k.succ.castSucc := fun h => by subst h; simp at h3
          have hjlt : ¬ j.1 < k.succ.castSucc.1 := h1
          rw [dif_neg h1, dif_neg h2, dif_pos h3, if_neg hjne, dif_neg hjlt]
          have hks : k.castSucc.succ = k.succ.castSucc := rfl
          have hs : cumSum t k.succ.succ - s = (t.1 k.succ : ℝ) := by
            dsimp only [s]; rw [hks, cumSum_succ]; ring
          rw [hs, Real.coe_toNNReal _ (NNReal.coe_nonneg _)]
          exact congrArg (fun idx : Fin (p + 1) => (t.1 idx : ℝ)) (Fin.ext (by simp [h3]))
        · have hjne : j ≠ k.succ.castSucc := fun h => by subst h; apply h2; simp
          have hjlt : ¬ j.1 < k.succ.castSucc.1 := h1
          rw [dif_neg h1, dif_neg h2, dif_neg h3, if_neg hjne, dif_neg hjlt]
  have hd_left : (simpProd S stdSimpSet1).map (SimplexCategory.δ k.succ.castSucc)
      (S.map (SimplexCategory.σ k.castSucc) x, shufI p k.castSucc) =
      (x, SimplexCategory.δ k.succ.castSucc ≫ shufI p k.castSucc) := by
    apply Prod.ext
    · change S.map (SimplexCategory.δ k.succ.castSucc) (S.map (SimplexCategory.σ k.castSucc) x) = x
      rw [← S.map_comp]
      change S.map (SimplexCategory.δ k.castSucc.succ ≫ SimplexCategory.σ k.castSucc) x = x
      rw [SimplexCategory.δ_comp_σ_succ, S.map_id]
    · rfl
  have hd_right : (simpProd S stdSimpSet1).map (SimplexCategory.δ k.succ.castSucc)
      (S.map (SimplexCategory.σ k.succ) x, shufI p k.succ) =
      (x, SimplexCategory.δ k.succ.castSucc ≫ shufI p k.succ) := by
    apply Prod.ext
    · change S.map (SimplexCategory.δ k.succ.castSucc) (S.map (SimplexCategory.σ k.succ) x) = x
      rw [← S.map_comp, SimplexCategory.δ_comp_σ_self, S.map_id]
    · rfl
  have hshuf : SimplexCategory.δ k.succ.castSucc ≫ shufI p k.castSucc =
      SimplexCategory.δ k.succ.castSucc ≫ shufI p k.succ := by
    apply SimplexCategory.Hom.ext; ext i
    change ((if (k.succ.castSucc.succAbove i).1 ≤ k.castSucc.1 then (0 : Fin 2) else 1) : Fin 2).1 =
      ((if (k.succ.castSucc.succAbove i).1 ≤ k.succ.1 then (0 : Fin 2) else 1) : Fin 2).1
    by_cases hi : i.1 ≤ k.1
    · have hs : (k.succ.castSucc.succAbove i).1 = i.1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by show i.1 < k.succ.1; simp; omega)]; rfl
      rw [hs, if_pos (show i.1 ≤ k.castSucc.1 from hi), if_pos (show i.1 ≤ k.succ.1 by simp; omega)]
    · have hs : (k.succ.castSucc.succAbove i).1 = i.1 + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by show k.succ.1 ≤ i.1; simp; omega)]; rfl
      rw [hs, if_neg (show ¬ i.1 + 1 ≤ k.castSucc.1 by simp; omega),
        if_neg (show ¬ i.1 + 1 ≤ k.succ.1 by simp; omega)]
  unfold prismPiece
  rw [hface_left, hface_right]
  have g1 := Quot.sound (GeomRealRel.glue (S := simpProd S stdSimpSet1)
    (SimplexCategory.δ k.succ.castSucc) (S.map (SimplexCategory.σ k.castSucc) x, shufI p k.castSucc) t)
  have g2 := Quot.sound (GeomRealRel.glue (S := simpProd S stdSimpSet1)
    (SimplexCategory.δ k.succ.castSucc) (S.map (SimplexCategory.σ k.succ) x, shufI p k.succ) t)
  rw [hd_left] at g1
  rw [hd_right, ← hshuf] at g2
  exact g1.symm.trans g2

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
