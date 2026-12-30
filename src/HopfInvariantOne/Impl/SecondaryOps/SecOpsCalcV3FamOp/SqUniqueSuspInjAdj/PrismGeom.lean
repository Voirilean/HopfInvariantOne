import Mathlib.Topology.UnitInterval
import HopfInvariantOne.Specs.SingularCohomology

/-!
# Prism Simplex Maps and Simplicial Identities

Provides the standard prism triangulation maps `prismMap k : Δ^{n+1} → I × Δ^n`
and their face-map composition identities for use in relative chain homotopies.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology

noncomputable section

def degenMap {n : ℕ} (k : Fin (n + 1)) : C(StdSimplex (n + 1), StdSimplex n) :=
  SimplexCategory.toTop.map (SimplexCategory.σ k)

def prismTimeFun {n : ℕ} (k : Fin (n + 1)) (t : StdSimplex (n + 1)) : unitInterval :=
  ⟨∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => k.1 < j.1), (t.1 j : ℝ), by
    constructor
    · exact Finset.sum_nonneg (fun j _ => NNReal.coe_nonneg (t.1 j))
    · have hle :
          (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => k.1 < j.1), (t.1 j : ℝ)) ≤
          ∑ j : Fin (n + 2), (t.1 j : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg (fun j => NNReal.coe_nonneg (t.1 j))
      have hsum : (∑ j : Fin (n + 2), (t.1 j : ℝ)) = 1 := by exact_mod_cast t.2
      linarith⟩

def prismTime {n : ℕ} (k : Fin (n + 1)) : C(StdSimplex (n + 1), unitInterval) where
  toFun := prismTimeFun k
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_finset_sum _ (fun j _ => ?_)
    exact NNReal.continuous_coe.comp ((continuous_apply j).comp continuous_subtype_val)

def prismMap {n : ℕ} (k : Fin (n + 1)) : C(StdSimplex (n + 1), unitInterval × StdSimplex n) :=
  ContinuousMap.prodMk (prismTime k) (degenMap k)

private lemma toTopMap_apply_val {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (t : StdSimplex m) (j : Fin (n + 1)) :
    ((SimplexCategory.toTop.map f t).1 j : ℝ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => f.toOrderHom i = j), (t.1 i : ℝ) := by
  have h : (SimplexCategory.toTop.map f t).1 j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => f.toOrderHom i = j), t.1 i := by
    change (SimplexCategory.toTopMap f t).1 j = _
    simp [SimplexCategory.toTopMap, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    convert rfl
  rw [h]
  push_cast
  rfl

private lemma faceMap_coord_sum {n : ℕ} (i : Fin (n + 2)) (P : Fin (n + 2) → Prop) [DecidablePred P]
    (t : StdSimplex n) :
    (∑ j ∈ Finset.univ.filter P, ((faceMap i t).1 j : ℝ)) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => P (i.succAbove a)), (t.1 a : ℝ) := by
  have h1 : ∀ j : Fin (n + 2),
      ((faceMap i t).1 j : ℝ) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => i.succAbove a = j), (t.1 a : ℝ) :=
    fun j => toTopMap_apply_val (SimplexCategory.δ i) t j
  simp_rw [h1]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hjP, h⟩ => h ▸ hjP, fun hPa => ⟨i.succAbove a, hPa, rfl⟩⟩
  · intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [Finset.mem_filter] at ha₁ ha₂
    exact hne (ha₁.2.symm.trans ha₂.2)

private lemma succAbove_val_eq {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 1)) :
    (i.succAbove a : ℕ) = if a.1 < i.1 then a.1 else a.1 + 1 := by
  by_cases h : a.1 < i.1
  · rw [Fin.succAbove_of_castSucc_lt i a h, if_pos h]; rfl
  · rw [Fin.succAbove_of_le_castSucc i a (Nat.le_of_not_lt h), if_neg h]; rfl

lemma prismTime_comp_face_lt {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)} (hik : i.1 < k.1) :
    (prismTime k).comp (faceMap i) =
      prismTime (k.pred (by intro h0; rw [h0] at hik; simp at hik)) := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.1 < j.1), ((faceMap i t).1 j : ℝ)) =
    ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 2) => (k.pred _).1 < a.1), (t.1 a : ℝ)
  rw [faceMap_coord_sum]
  congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, succAbove_val_eq, Fin.coe_pred]
  split_ifs <;> omega

lemma prismTime_comp_face_gt {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)} (hki : k.1 + 1 < i.1) :
    (prismTime k).comp (faceMap i) = prismTime (n := n) ⟨k.1, by omega⟩ := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.1 < j.1), ((faceMap i t).1 j : ℝ)) =
    ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 2) => k.1 < a.1), (t.1 a : ℝ)
  rw [faceMap_coord_sum]
  congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, succAbove_val_eq]
  split_ifs <;> omega

lemma prismTime_comp_face_eq_succ {n : ℕ} (k : Fin (n + 1)) :
    (prismTime k.castSucc).comp (faceMap k.succ.castSucc) =
      (prismTime k.succ).comp (faceMap k.succ.castSucc) := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.castSucc.1 < j.1),
      ((faceMap k.succ.castSucc t).1 j : ℝ)) =
    ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.succ.1 < j.1),
      ((faceMap k.succ.castSucc t).1 j : ℝ)
  rw [faceMap_coord_sum, faceMap_coord_sum]
  congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, succAbove_val_eq,
    Fin.coe_castSucc, Fin.val_succ]
  split_ifs <;> omega

lemma prismTime_comp_face_zero (n : ℕ) :
    (prismTime (0 : Fin (n + 1))).comp (faceMap (0 : Fin (n + 2))) =
      ContinuousMap.const (StdSimplex n) (1 : unitInterval) := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => 0 < j.1), ((faceMap 0 t).1 j : ℝ)) = 1
  rw [faceMap_coord_sum]
  have hall : Finset.univ.filter (fun a : Fin (n + 1) => 0 < ((0 : Fin (n + 2)).succAbove a).1) =
      Finset.univ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, succAbove_val_eq,
      Fin.val_zero]
    split_ifs <;> omega
  rw [hall]
  exact_mod_cast t.2

lemma prismTime_comp_face_last (n : ℕ) :
    (prismTime (Fin.last n)).comp (faceMap (Fin.last (n + 1))) =
      ContinuousMap.const (StdSimplex n) (0 : unitInterval) := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => n < j.1),
      ((faceMap (Fin.last (n + 1)) t).1 j : ℝ)) = 0
  rw [faceMap_coord_sum]
  have hempty :
      Finset.univ.filter (fun a : Fin (n + 1) => n < ((Fin.last (n + 1)).succAbove a).1) = ∅ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false,
      succAbove_val_eq, Fin.val_last]
    have ha : a.1 < n + 1 := a.isLt
    split_ifs
    omega
  rw [hempty, Finset.sum_empty]

lemma degenMap_comp_face_lt {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)} (hik : i.1 < k.1) :
    (degenMap k).comp (faceMap i) =
      (faceMap ⟨i.1, by omega⟩).comp
        (degenMap (k.pred (by intro h0; rw [h0] at hik; simp at hik))) := by
  have hk0 : k ≠ 0 := by intro h0; rw [h0] at hik; simp at hik
  let k' : Fin (n + 1) := k.pred hk0
  let i' : Fin (n + 2) := ⟨i.1, by omega⟩
  have hi_eq : i = i'.castSucc := by ext; rfl
  have hk_eq : k = k'.succ := (Fin.succ_pred k hk0).symm
  have hle : i' ≤ k'.castSucc := by
    show i'.1 ≤ k'.1
    simp only [i', k', Fin.coe_pred]; omega
  have hrel : SimplexCategory.δ i'.castSucc ≫ SimplexCategory.σ k'.succ =
      SimplexCategory.σ k' ≫ SimplexCategory.δ i' :=
    SimplexCategory.δ_comp_σ_of_le hle
  change SimplexCategory.toTop.map (SimplexCategory.δ i) ≫
      SimplexCategory.toTop.map (SimplexCategory.σ k) =
    SimplexCategory.toTop.map (SimplexCategory.σ k') ≫
      SimplexCategory.toTop.map (SimplexCategory.δ i')
  rw [hi_eq, hk_eq, ← Functor.map_comp, ← Functor.map_comp, hrel]

lemma degenMap_comp_face_gt {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)} (hki : k.1 + 1 < i.1) :
    (degenMap k).comp (faceMap i) =
      (faceMap (i.pred (by intro h0; rw [h0] at hki; simp at hki))).comp
        (degenMap ⟨k.1, by omega⟩) := by
  have hi0 : i ≠ 0 := by intro h0; rw [h0] at hki; simp at hki
  let i' : Fin (n + 2) := i.pred hi0
  let k' : Fin (n + 1) := ⟨k.1, by omega⟩
  have hi_eq : i = i'.succ := (Fin.succ_pred i hi0).symm
  have hk_eq : k = k'.castSucc := by ext; rfl
  have hlt : k'.castSucc < i' := by
    show k'.1 < i'.1
    simp only [i', k', Fin.coe_pred]; omega
  have hrel : SimplexCategory.δ i'.succ ≫ SimplexCategory.σ k'.castSucc =
      SimplexCategory.σ k' ≫ SimplexCategory.δ i' :=
    SimplexCategory.δ_comp_σ_of_gt hlt
  change SimplexCategory.toTop.map (SimplexCategory.δ i) ≫
      SimplexCategory.toTop.map (SimplexCategory.σ k) =
    SimplexCategory.toTop.map (SimplexCategory.σ k') ≫
      SimplexCategory.toTop.map (SimplexCategory.δ i')
  rw [hi_eq, hk_eq, ← Functor.map_comp, ← Functor.map_comp, hrel]

lemma degenMap_comp_face_self {n : ℕ} (k : Fin (n + 1)) :
    (degenMap k).comp (faceMap k.castSucc) = ContinuousMap.id (StdSimplex n) := by
  change SimplexCategory.toTop.map (SimplexCategory.δ k.castSucc) ≫
      SimplexCategory.toTop.map (SimplexCategory.σ k) = 𝟙 _
  rw [← Functor.map_comp, SimplexCategory.δ_comp_σ_self]
  exact SimplexCategory.toTop.map_id _

lemma degenMap_comp_face_succ {n : ℕ} (k : Fin (n + 1)) :
    (degenMap k).comp (faceMap k.succ) = ContinuousMap.id (StdSimplex n) := by
  change SimplexCategory.toTop.map (SimplexCategory.δ k.succ) ≫
      SimplexCategory.toTop.map (SimplexCategory.σ k) = 𝟙 _
  rw [← Functor.map_comp, SimplexCategory.δ_comp_σ_succ]
  exact SimplexCategory.toTop.map_id _

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
