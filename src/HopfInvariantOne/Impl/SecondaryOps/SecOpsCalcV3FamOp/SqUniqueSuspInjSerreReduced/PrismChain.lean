import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.CycleExtract

/-!
# Prism Chain Homotopy on Relative Mod-2 Cycles

Given a finite relative mod-2 cycle `S` in `(B, {b₁})` of degree `m + 1`, a pointed map
`f : (X, x₀) → (B, b₁)`, and face-compatible homotopies `H_σ : I × Δ^{m+1} → B` from `σ` to
`f ∘ α_σ` that are stationary at `b₁` on `{b₁}`-faces, we prove:
1. For every relative `(m+1)`-cocycle `φ`, `∑ σ ∈ S, φ (f ∘ α_σ) = ∑ σ ∈ S, φ σ`.
2. Consequently, if `∑ σ ∈ S, φ σ ≠ 0`, then `f* [φ] ≠ 0` in `RelSingCohomology X {x₀} (m + 1)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced

open Classical CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux

/-! ### Prism simplex maps `Δ^{k+1} → I × Δ^k` -/

private noncomputable def degenMap' {n : ℕ} (k : Fin (n + 1)) :
    C(StdSimplex (n + 1), StdSimplex n) :=
  SimplexCategory.toTop.map (SimplexCategory.σ k)

private noncomputable def prismTime' {n : ℕ} (k : Fin (n + 1)) :
    C(StdSimplex (n + 1), unitInterval) where
  toFun t := ⟨∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => k.1 < j.1), (t.1 j : ℝ), by
    constructor
    · exact Finset.sum_nonneg (fun j _ => NNReal.coe_nonneg (t.1 j))
    · have hle : (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => k.1 < j.1), (t.1 j : ℝ)) ≤
          ∑ j : Fin (n + 2), (t.1 j : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg (fun j => NNReal.coe_nonneg (t.1 j))
      have hsum : (∑ j : Fin (n + 2), (t.1 j : ℝ)) = 1 := by exact_mod_cast t.2
      linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_finset_sum _ (fun j _ => ?_)
    exact NNReal.continuous_coe.comp ((continuous_apply j).comp continuous_subtype_val)

private noncomputable def prismMap' {n : ℕ} (k : Fin (n + 1)) :
    C(StdSimplex (n + 1), unitInterval × StdSimplex n) :=
  ContinuousMap.prodMk (prismTime' k) (degenMap' k)

private lemma faceMap_coord_sum' {n : ℕ} (i : Fin (n + 2)) (P : Fin (n + 2) → Prop)
    [DecidablePred P] (t : StdSimplex n) :
    (∑ j ∈ Finset.univ.filter P, ((faceMap i t).1 j : ℝ)) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => P (i.succAbove a)), (t.1 a : ℝ) := by
  have h : ∀ j : Fin (n + 2), ((faceMap i t).1 j : ℝ) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => i.succAbove a = j), (t.1 a : ℝ) := by
    intro j
    have h0 : (faceMap i t).1 j =
        ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => i.succAbove a = j), t.1 a := by
      change (SimplexCategory.toTopMap (SimplexCategory.δ i) t).1 j = _
      simp only [SimplexCategory.toTopMap, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h2 h1 h3
      · rfl
      · exact absurd h2 h1
      · exact absurd h3 h2
      · rfl
    exact_mod_cast h0
  have h1 : ∀ j : Fin (n + 2),
      (∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => i.succAbove a = j), (t.1 a : ℝ)) =
      ∑ a : Fin (n + 1), if i.succAbove a = j then (t.1 a : ℝ) else 0 := fun j =>
    Finset.sum_filter _ _
  simp_rw [h, h1]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma succAbove_val_eq' {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 1)) :
    (i.succAbove a : ℕ) = if a.1 < i.1 then a.1 else a.1 + 1 := by
  by_cases h : a.1 < i.1
  · rw [Fin.succAbove_of_castSucc_lt i a h, if_pos h]; rfl
  · rw [Fin.succAbove_of_le_castSucc i a (Nat.le_of_not_lt h), if_neg h]; rfl

private lemma prismTime'_face_zero (n : ℕ) :
    (prismTime' (0 : Fin (n + 1))).comp (faceMap (0 : Fin (n + 2))) =
      ContinuousMap.const (StdSimplex n) (1 : unitInterval) := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => 0 < j.1), ((faceMap 0 t).1 j : ℝ)) = 1
  rw [faceMap_coord_sum']
  have hall : Finset.univ.filter (fun a : Fin (n + 1) => 0 < ((0 : Fin (n + 2)).succAbove a).1) =
      Finset.univ := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, succAbove_val_eq',
      Fin.val_zero]; split_ifs <;> omega
  rw [hall]; exact_mod_cast t.2

private lemma prismTime'_face_last (n : ℕ) :
    (prismTime' (Fin.last n)).comp (faceMap (Fin.last (n + 1))) =
      ContinuousMap.const (StdSimplex n) (0 : unitInterval) := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => n < j.1),
      ((faceMap (Fin.last (n + 1)) t).1 j : ℝ)) = 0
  rw [faceMap_coord_sum']
  have hempty :
      Finset.univ.filter (fun a : Fin (n + 1) => n < ((Fin.last (n + 1)).succAbove a).1) = ∅ := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false,
      succAbove_val_eq', Fin.val_last]; have ha := a.isLt; split_ifs <;> omega
  rw [hempty, Finset.sum_empty]

private lemma prismTime'_face_eq_succ {n : ℕ} (k : Fin (n + 1)) :
    (prismTime' k.castSucc).comp (faceMap k.succ.castSucc) =
      (prismTime' k.succ).comp (faceMap k.succ.castSucc) := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.castSucc.1 < j.1),
      ((faceMap k.succ.castSucc t).1 j : ℝ)) =
    ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.succ.1 < j.1),
      ((faceMap k.succ.castSucc t).1 j : ℝ)
  rw [faceMap_coord_sum', faceMap_coord_sum']; congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, succAbove_val_eq',
    Fin.coe_castSucc, Fin.val_succ]; split_ifs <;> omega

private lemma prismTime'_face_lt {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)} (hik : i.1 < k.1) :
    (prismTime' k).comp (faceMap i) =
      prismTime' (k.pred (by intro h0; rw [h0] at hik; simp at hik)) := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.1 < j.1), ((faceMap i t).1 j : ℝ)) =
    ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 2) => (k.pred _).1 < a.1), (t.1 a : ℝ)
  rw [faceMap_coord_sum']; congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, succAbove_val_eq', Fin.coe_pred]
  split_ifs <;> omega

private lemma prismTime'_face_gt {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)} (hki : k.1 + 1 < i.1) :
    (prismTime' k).comp (faceMap i) = prismTime' ⟨k.1, by omega⟩ := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.1 < j.1), ((faceMap i t).1 j : ℝ)) =
    ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 2) => k.1 < a.1), (t.1 a : ℝ)
  rw [faceMap_coord_sum']; congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, succAbove_val_eq']
  split_ifs <;> omega

private lemma degenMap'_face_self {n : ℕ} (k : Fin (n + 1)) :
    (degenMap' k).comp (faceMap k.castSucc) = ContinuousMap.id (StdSimplex n) := by
  change SimplexCategory.toTop.map (SimplexCategory.δ k.castSucc) ≫
      SimplexCategory.toTop.map (SimplexCategory.σ k) = 𝟙 _
  rw [← Functor.map_comp, SimplexCategory.δ_comp_σ_self]; exact SimplexCategory.toTop.map_id _

private lemma degenMap'_face_succ {n : ℕ} (k : Fin (n + 1)) :
    (degenMap' k).comp (faceMap k.succ) = ContinuousMap.id (StdSimplex n) := by
  change SimplexCategory.toTop.map (SimplexCategory.δ k.succ) ≫
      SimplexCategory.toTop.map (SimplexCategory.σ k) = 𝟙 _
  rw [← Functor.map_comp, SimplexCategory.δ_comp_σ_succ]; exact SimplexCategory.toTop.map_id _

private lemma degenMap'_face_lt {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)} (hik : i.1 < k.1) :
    (degenMap' k).comp (faceMap i) =
      (faceMap ⟨i.1, by omega⟩).comp
        (degenMap' (k.pred (by intro h0; rw [h0] at hik; simp at hik))) := by
  have hk0 : k ≠ 0 := by intro h0; rw [h0] at hik; simp at hik
  let k' : Fin (n + 1) := k.pred hk0
  let i' : Fin (n + 2) := ⟨i.1, by omega⟩
  have hi_eq : i = i'.castSucc := by ext; rfl
  have hk_eq : k = k'.succ := (Fin.succ_pred k hk0).symm
  have hle : i' ≤ k'.castSucc := by show i'.1 ≤ k'.1; simp only [i', k', Fin.coe_pred]; omega
  change SimplexCategory.toTop.map (SimplexCategory.δ i) ≫
      SimplexCategory.toTop.map (SimplexCategory.σ k) =
    SimplexCategory.toTop.map (SimplexCategory.σ k') ≫
      SimplexCategory.toTop.map (SimplexCategory.δ i')
  rw [hi_eq, hk_eq, ← Functor.map_comp, ← Functor.map_comp, SimplexCategory.δ_comp_σ_of_le hle]

private lemma degenMap'_face_gt {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)} (hki : k.1 + 1 < i.1) :
    (degenMap' k).comp (faceMap i) =
      (faceMap (i.pred (by intro h0; rw [h0] at hki; simp at hki))).comp
        (degenMap' ⟨k.1, by omega⟩) := by
  have hi0 : i ≠ 0 := by intro h0; rw [h0] at hki; simp at hki
  let i' : Fin (n + 2) := i.pred hi0
  let k' : Fin (n + 1) := ⟨k.1, by omega⟩
  have hi_eq : i = i'.succ := (Fin.succ_pred i hi0).symm
  have hk_eq : k = k'.castSucc := by ext; rfl
  have hlt : k'.castSucc < i' := by show k'.1 < i'.1; simp only [i', k', Fin.coe_pred]; omega
  change SimplexCategory.toTop.map (SimplexCategory.δ i) ≫
      SimplexCategory.toTop.map (SimplexCategory.σ k) =
    SimplexCategory.toTop.map (SimplexCategory.σ k') ≫
      SimplexCategory.toTop.map (SimplexCategory.δ i')
  rw [hi_eq, hk_eq, ← Functor.map_comp, ← Functor.map_comp, SimplexCategory.δ_comp_σ_of_gt hlt]

/-! ### Mod-2 prism identity for a single simplex homotopy `H : I × Δ^{m+1} → B` -/

private lemma prism_cocycle_single {B : Type} [TopologicalSpace B] (m : ℕ)
    (φ : SingCochain B (m + 1)) (hφ : coboundary B (m + 1) φ = 0)
    (H : C(unitInterval × StdSimplex (m + 1), B))
    (H_face : Fin (m + 2) → C(unitInterval × StdSimplex m, B))
    (hface : ∀ (j : Fin (m + 2)) (s : unitInterval) (t : StdSimplex m),
      H (s, faceMap j t) = H_face j (s, t)) :
    φ (H.comp (ContinuousMap.prodMk (ContinuousMap.const _ 1) (ContinuousMap.id _))) +
    φ (H.comp (ContinuousMap.prodMk (ContinuousMap.const _ 0) (ContinuousMap.id _))) =
      ∑ j : Fin (m + 2), ∑ l : Fin (m + 1), φ ((H_face j).comp (prismMap' l)) := by
  let P : Fin (m + 2) → Fin (m + 3) → ZMod 2 :=
    fun k i => φ ((H.comp (prismMap' k)).comp (faceMap i))
  have hsum_zero : ∑ k : Fin (m + 2), ∑ i : Fin (m + 3), P k i = 0 := by
    apply Finset.sum_eq_zero; intro k _
    exact congrFun hφ (H.comp (prismMap' k))
  -- Split each inner sum into `i = k.castSucc`, `i = k.succ`, and `i ∉ {k.castSucc, k.succ}`.
  have hsplit : ∀ k : Fin (m + 2),
      ∑ i : Fin (m + 3), P k i =
        P k k.castSucc + P k k.succ +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 3) => i.1 < k.1), P k i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 3) => k.1 + 1 < i.1), P k i) := by
    intro k
    have hpart : ∀ i : Fin (m + 3),
        P k i = (if i = k.castSucc then P k i else 0) +
          (if i = k.succ then P k i else 0) +
          (if i.1 < k.1 then P k i else 0) +
          (if k.1 + 1 < i.1 then P k i else 0) := by
      intro i
      by_cases h1 : i = k.castSucc
      · subst h1; simp [Fin.ext_iff]
      · by_cases h2 : i = k.succ
        · subst h2; simp [Fin.ext_iff]
        · by_cases h3 : i.1 < k.1
          · have h4 : ¬ (k.1 + 1 < i.1) := by omega
            simp [h1, h2, h3, h4]
          · have h4 : k.1 + 1 < i.1 := by
              have hne1 : i.1 ≠ k.1 := fun h => h1 (Fin.ext h)
              have hne2 : i.1 ≠ k.1 + 1 := fun h => h2 (Fin.ext h)
              omega
            simp [h1, h2, h3, h4]
    rw [Finset.sum_congr rfl (fun i _ => hpart i)]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_filter]
  simp_rw [hsplit, Finset.sum_add_distrib] at hsum_zero
  -- Telescoping diagonal sum in `ZMod 2`:
  have hdiag : (∑ k : Fin (m + 2), P k k.castSucc) + (∑ k : Fin (m + 2), P k k.succ) =
      P 0 0 + P (Fin.last (m + 1)) (Fin.last (m + 2)) := by
    have hpair : ∀ k : Fin (m + 1), P k.succ k.succ.castSucc = P k.castSucc k.castSucc.succ := by
      intro k
      dsimp [P]; congr 1; ext t
      have ht := congrFun (congrArg DFunLike.coe (prismTime'_face_eq_succ k)) t
      have hd1 := congrFun (congrArg DFunLike.coe (degenMap'_face_self k.succ)) t
      have hd2 := congrFun (congrArg DFunLike.coe (degenMap'_face_succ k.castSucc)) t
      simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply] at ht hd1 hd2
      change H (prismTime' k.succ (faceMap k.succ.castSucc t),
          degenMap' k.succ (faceMap k.succ.castSucc t)) =
        H (prismTime' k.castSucc (faceMap k.castSucc.succ t),
          degenMap' k.castSucc (faceMap k.castSucc.succ t))
      have heq_f : k.castSucc.succ = k.succ.castSucc := by ext; simp
      rw [heq_f, ← ht, hd1, ← heq_f, hd2]
    have hcancel : (∑ k : Fin (m + 1), P k.succ k.succ.castSucc) +
        (∑ k : Fin (m + 1), P k.castSucc k.castSucc.succ) = 0 := by
      simp_rw [hpair]; exact CharTwo.add_self_eq_zero _
    have hlast : (Fin.last (m + 1)).succ = Fin.last (m + 2) := by ext; simp
    have hzero : (0 : Fin (m + 2)).castSucc = (0 : Fin (m + 3)) := by ext; simp
    have h1 : (∑ k : Fin (m + 2), P k k.castSucc) =
        P 0 0 + ∑ k : Fin (m + 1), P k.succ k.succ.castSucc := by
      rw [Fin.sum_univ_succ, hzero]
    have h2 : (∑ k : Fin (m + 2), P k k.succ) =
        (∑ k : Fin (m + 1), P k.castSucc k.castSucc.succ) +
        P (Fin.last (m + 1)) (Fin.last (m + 2)) := by
      rw [Fin.sum_univ_castSucc, hlast]
    rw [h1, h2]
    calc P 0 0 + ∑ k : Fin (m + 1), P k.succ k.succ.castSucc +
          ((∑ k : Fin (m + 1), P k.castSucc k.castSucc.succ) + P (Fin.last (m + 1)) (Fin.last (m + 2)))
        = P 0 0 + P (Fin.last (m + 1)) (Fin.last (m + 2)) +
          ((∑ k : Fin (m + 1), P k.succ k.succ.castSucc) +
            ∑ k : Fin (m + 1), P k.castSucc k.castSucc.succ) := by ring
      _ = P 0 0 + P (Fin.last (m + 1)) (Fin.last (m + 2)) := by rw [hcancel, add_zero]
  -- Top and bottom terms:
  have htop : P 0 0 =
      φ (H.comp (ContinuousMap.prodMk (ContinuousMap.const _ 1) (ContinuousMap.id _))) := by
    dsimp [P]; congr 1; ext t
    have ht := congrFun (congrArg DFunLike.coe (prismTime'_face_zero (m + 1))) t
    have hd := congrFun (congrArg DFunLike.coe (degenMap'_face_self (0 : Fin (m + 2)))) t
    simp only [ContinuousMap.comp_apply, ContinuousMap.const_apply, ContinuousMap.id_apply] at ht hd
    change H (prismTime' 0 (faceMap 0 t), degenMap' 0 (faceMap 0 t)) = H (1, t)
    have h0eq : (0 : Fin (m + 3)) = (0 : Fin (m + 2)).castSucc := by ext; rfl
    rw [h0eq, hd, ← h0eq, ht]
  have hbot : P (Fin.last (m + 1)) (Fin.last (m + 2)) =
      φ (H.comp (ContinuousMap.prodMk (ContinuousMap.const _ 0) (ContinuousMap.id _))) := by
    dsimp [P]; congr 1; ext t
    have ht := congrFun (congrArg DFunLike.coe (prismTime'_face_last (m + 1))) t
    have hd := congrFun (congrArg DFunLike.coe (degenMap'_face_succ (Fin.last (m + 1)))) t
    simp only [ContinuousMap.comp_apply, ContinuousMap.const_apply, ContinuousMap.id_apply] at ht hd
    change H (prismTime' (Fin.last (m + 1)) (faceMap (Fin.last (m + 2)) t),
        degenMap' (Fin.last (m + 1)) (faceMap (Fin.last (m + 2)) t)) = H (0, t)
    have hleq : Fin.last (m + 2) = (Fin.last (m + 1)).succ := by ext; simp
    rw [hleq, hd, ← hleq, ht]
  -- Side terms: reindex `(k, i)` with `i < k` or `k + 1 < i` into `(j, l) ∈ Fin (m + 2) × Fin (m + 1)`.
  have hside :
      (∑ k : Fin (m + 2), ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 3) => i.1 < k.1), P k i) +
      (∑ k : Fin (m + 2), ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 3) => k.1 + 1 < i.1), P k i) =
      ∑ j : Fin (m + 2), ∑ l : Fin (m + 1), φ ((H_face j).comp (prismMap' l)) := by
    have hlt_eq :
        (∑ k : Fin (m + 2), ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 3) => i.1 < k.1), P k i) =
        ∑ l : Fin (m + 1), ∑ j : Fin (m + 2),
          if j.1 ≤ l.1 then φ ((H_face j).comp (prismMap' l)) else 0 := by
      simp_rw [Finset.sum_filter]
      rw [Fin.sum_univ_succ]
      have h0 : (∑ i : Fin (m + 3), if i.1 < (0 : Fin (m + 2)).1 then P 0 i else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _; simp
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Fin.sum_univ_castSucc]
      have hlast : (if (Fin.last (m + 2)).1 < l.succ.1 then P l.succ (Fin.last (m + 2)) else 0) = 0 := by
        have : ¬ ((Fin.last (m + 2)).1 < l.succ.1) := by simp only [Fin.val_last, Fin.val_succ]; omega
        rw [if_neg this]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjl : j.1 ≤ l.1
      · have hik : j.castSucc.1 < l.succ.1 := by simp only [Fin.coe_castSucc, Fin.val_succ]; omega
        rw [if_pos hik, if_pos hjl]
        dsimp [P]; congr 1; ext t
        have ht := congrFun (congrArg DFunLike.coe (prismTime'_face_lt hik)) t
        have hd := congrFun (congrArg DFunLike.coe (degenMap'_face_lt hik)) t
        simp only [ContinuousMap.comp_apply] at ht hd
        change H (prismTime' l.succ (faceMap j.castSucc t), degenMap' l.succ (faceMap j.castSucc t)) =
          H_face j (prismTime' l t, degenMap' l t)
        have hlpred : l.succ.pred (Fin.succ_ne_zero l) = l := Fin.pred_succ l
        have hj' : (⟨j.castSucc.1, by omega⟩ : Fin (m + 2)) = j := Fin.ext rfl
        rw [ht, hd, hlpred, hj']
        exact hface j (prismTime' l t) (degenMap' l t)
      · have hik : ¬ (j.castSucc.1 < l.succ.1) := by simp only [Fin.coe_castSucc, Fin.val_succ]; omega
        rw [if_neg hik, if_neg hjl]
    have hgt_eq :
        (∑ k : Fin (m + 2), ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 3) => k.1 + 1 < i.1), P k i) =
        ∑ l : Fin (m + 1), ∑ j : Fin (m + 2),
          if ¬ (j.1 ≤ l.1) then φ ((H_face j).comp (prismMap' l)) else 0 := by
      simp_rw [Finset.sum_filter]
      rw [Fin.sum_univ_castSucc]
      have hlast : (∑ i : Fin (m + 3), if (Fin.last (m + 1)).1 + 1 < i.1 then P (Fin.last (m + 1)) i else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        have : ¬ ((Fin.last (m + 1)).1 + 1 < i.1) := by simp only [Fin.val_last]; omega
        rw [if_neg this]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Fin.sum_univ_succ]
      have h0 : (if l.castSucc.1 + 1 < (0 : Fin (m + 3)).1 then P l.castSucc 0 else 0) = 0 := by simp
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjl : j.1 ≤ l.1
      · have hki : ¬ (l.castSucc.1 + 1 < j.succ.1) := by simp only [Fin.coe_castSucc, Fin.val_succ]; omega
        rw [if_neg hki, if_neg (not_not.mpr hjl)]
      · have hki : l.castSucc.1 + 1 < j.succ.1 := by simp only [Fin.coe_castSucc, Fin.val_succ]; omega
        rw [if_pos hki, if_pos hjl]
        dsimp [P]; congr 1; ext t
        have ht := congrFun (congrArg DFunLike.coe (prismTime'_face_gt hki)) t
        have hd := congrFun (congrArg DFunLike.coe (degenMap'_face_gt hki)) t
        simp only [ContinuousMap.comp_apply] at ht hd
        change H (prismTime' l.castSucc (faceMap j.succ t), degenMap' l.castSucc (faceMap j.succ t)) =
          H_face j (prismTime' l t, degenMap' l t)
        have hjpred : j.succ.pred (Fin.succ_ne_zero j) = j := Fin.pred_succ j
        have hl' : (⟨l.castSucc.1, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
        rw [ht, hd, hjpred, hl']
        exact hface j (prismTime' l t) (degenMap' l t)
    rw [hlt_eq, hgt_eq, ← Finset.sum_add_distrib]
    have hcomb : (∑ l : Fin (m + 1),
        ((∑ j : Fin (m + 2), if j.1 ≤ l.1 then φ ((H_face j).comp (prismMap' l)) else 0) +
         ∑ j : Fin (m + 2), if ¬ (j.1 ≤ l.1) then φ ((H_face j).comp (prismMap' l)) else 0)) =
        ∑ l : Fin (m + 1), ∑ j : Fin (m + 2), φ ((H_face j).comp (prismMap' l)) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjl : j.1 ≤ l.1 <;> simp [hjl]
    rw [hcomb, Finset.sum_comm]
  rw [hdiag, htop, hbot, add_assoc, hside] at hsum_zero
  have hchar2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  exact hchar2 _ _ hsum_zero

/-! ### Cycle invariance and non-vanishing of `f* [φ]` -/

theorem relCohomologyMap_ne_zero_of_cycle_homotopy {B : Type} [TopologicalSpace B] (b₁ : B)
    (X : PointedSpace) (f : C(X.space, B)) (hf : f X.base = b₁) (m : ℕ)
    (S : Finset (SingSimplex B (m + 1))) (hS : IsRelMod2Cycle {b₁} S)
    (α : SingSimplex B (m + 1) → SingSimplex X.space (m + 1))
    (α_face : SingSimplex B m → SingSimplex X.space m)
    (hα_compat : ∀ σ ∈ S, ∀ j : Fin (m + 2), (α σ).comp (faceMap j) = α_face (σ.comp (faceMap j)))
    (hα_rel : ∀ τ : SingSimplex B m, Set.range τ ⊆ {b₁} → Set.range (α_face τ) ⊆ {X.base})
    (H : SingSimplex B (m + 1) → C(unitInterval × StdSimplex (m + 1), B))
    (H_face : SingSimplex B m → C(unitInterval × StdSimplex m, B))
    (hH0 : ∀ σ ∈ S, ∀ t, H σ (0, t) = σ t)
    (hH1 : ∀ σ ∈ S, ∀ t, H σ (1, t) = f (α σ t))
    (hH_compat : ∀ σ ∈ S, ∀ (j : Fin (m + 2)) (s : unitInterval) (t : StdSimplex m),
      H σ (s, faceMap j t) = H_face (σ.comp (faceMap j)) (s, t))
    (hH_rel : ∀ τ : SingSimplex B m, Set.range τ ⊆ {b₁} → ∀ s t, H_face τ (s, t) = b₁)
    (φ : LinearMap.ker (relCoboundary B {b₁} (m + 1)))
    (hφ : (∑ σ ∈ S, φ.1.1 σ) ≠ 0) :
    relCohomologyMap f (fun _ hx => by rw [Set.mem_singleton_iff] at hx ⊢; rw [hx, hf])
      (m + 1) (Submodule.Quotient.mk φ) ≠ 0 := by
  have hsum_face_zero : ∀ (F : SingSimplex B m → ZMod 2),
      (∀ τ : SingSimplex B m, Set.range τ ⊆ {b₁} → F τ = 0) →
      (∑ σ ∈ S, ∑ j : Fin (m + 2), F (σ.comp (faceMap j))) = 0 := by
    intro F hF
    let T : Finset (SingSimplex B m) :=
      (S ×ˢ (Finset.univ : Finset (Fin (m + 2)))).image (fun p => p.1.comp (faceMap p.2))
    have hgroup : (∑ σ ∈ S, ∑ j : Fin (m + 2), F (σ.comp (faceMap j))) =
        ∑ τ ∈ T, (∑ σ ∈ S, ∑ j : Fin (m + 2), if σ.comp (faceMap j) = τ then (1 : ZMod 2) else 0) * F τ := by
      have h1 : (∑ σ ∈ S, ∑ j : Fin (m + 2), F (σ.comp (faceMap j))) =
          ∑ σ ∈ S, ∑ j : Fin (m + 2), ∑ τ ∈ T,
            (if σ.comp (faceMap j) = τ then (1 : ZMod 2) else 0) * F τ := by
        refine Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl fun j _ => ?_
        have hmem : σ.comp (faceMap j) ∈ T :=
          Finset.mem_image.mpr ⟨(σ, j), Finset.mem_product.mpr ⟨hσ, Finset.mem_univ j⟩, rfl⟩
        rw [Finset.sum_eq_single (σ.comp (faceMap j))]
        · simp
        · intro τ _ hne; simp [Ne.symm hne]
        · intro hnm; exact absurd hmem hnm
      rw [h1]
      trans (∑ σ ∈ S, ∑ τ ∈ T, ∑ j : Fin (m + 2),
          (if σ.comp (faceMap j) = τ then (1 : ZMod 2) else 0) * F τ)
      · refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_mul]
    rw [hgroup]
    apply Finset.sum_eq_zero; intro τ _
    by_cases hτ : Set.range τ ⊆ {b₁}
    · rw [hF τ hτ, mul_zero]
    · rw [hS τ hτ, zero_mul]
  have hcob_zero : coboundary B (m + 1) φ.1.1 = 0 := congrArg Subtype.val φ.2
  have heval_eq : (∑ σ ∈ S, φ.1.1 (f.comp (α σ))) = ∑ σ ∈ S, φ.1.1 σ := by
    have hdiff : (∑ σ ∈ S, (φ.1.1 (f.comp (α σ)) + φ.1.1 σ)) = 0 := by
      have hterm : ∀ σ ∈ S,
          φ.1.1 (f.comp (α σ)) + φ.1.1 σ =
            ∑ j : Fin (m + 2), ∑ l : Fin (m + 1),
              φ.1.1 ((H_face (σ.comp (faceMap j))).comp (prismMap' l)) := by
        intro σ hσ
        have hsingle := prism_cocycle_single m φ.1.1 hcob_zero (H σ)
          (fun j => H_face (σ.comp (faceMap j))) (hH_compat σ hσ)
        have h1 : (H σ).comp (ContinuousMap.prodMk (ContinuousMap.const _ 1) (ContinuousMap.id _)) =
            f.comp (α σ) := by ext t; exact hH1 σ hσ t
        have h0 : (H σ).comp (ContinuousMap.prodMk (ContinuousMap.const _ 0) (ContinuousMap.id _)) =
            σ := by ext t; exact hH0 σ hσ t
        rw [h1, h0] at hsingle
        exact hsingle
      rw [Finset.sum_congr rfl hterm]
      exact hsum_face_zero
        (fun τ => ∑ l : Fin (m + 1), φ.1.1 ((H_face τ).comp (prismMap' l)))
        (fun τ hτ => by
          apply Finset.sum_eq_zero; intro l _
          apply φ.1.2
          rintro _ ⟨t, rfl⟩
          exact Set.mem_singleton_iff.mpr (hH_rel τ hτ _ _))
    rw [Finset.sum_add_distrib] at hdiff
    have hchar2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact hchar2 _ _ hdiff
  intro hzero
  rw [show relCohomologyMap f (fun _ hx => by rw [Set.mem_singleton_iff] at hx ⊢; rw [hx, hf])
      (m + 1) (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk ⟨⟨cochainPullback f (m + 1) φ.1.1, _⟩, _⟩ from rfl,
    Submodule.Quotient.mk_eq_zero] at hzero
  obtain ⟨ψ, hψ⟩ := hzero
  have hpulle : ∀ σ : SingSimplex X.space (m + 1),
      φ.1.1 (f.comp σ) = ∑ j : Fin (m + 2), ψ.1 (σ.comp (faceMap j)) := by
    intro σ
    have h := congrFun (congrArg (fun x => x.1.1) hψ) σ
    exact h.symm
  have hsum0 : (∑ σ ∈ S, φ.1.1 (f.comp (α σ))) = 0 := by
    have hrew : (∑ σ ∈ S, φ.1.1 (f.comp (α σ))) =
        ∑ σ ∈ S, ∑ j : Fin (m + 2), ψ.1 (α_face (σ.comp (faceMap j))) := by
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [hpulle (α σ)]
      refine Finset.sum_congr rfl fun j _ => by rw [hα_compat σ hσ j]
    rw [hrew]
    exact hsum_face_zero (fun τ => ψ.1 (α_face τ)) (fun τ hτ => ψ.2 (α_face τ) (hα_rel τ hτ))
  rw [heval_eq] at hsum0
  exact hφ hsum0

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced
