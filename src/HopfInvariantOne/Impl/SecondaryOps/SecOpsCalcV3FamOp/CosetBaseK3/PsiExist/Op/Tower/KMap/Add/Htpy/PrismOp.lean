import Mathlib.Topology.UnitInterval
import HopfInvariantOne.Specs.SingularCohomology

/-!
# Singular Prism Homotopy Operator (Public Export)

Exposes the standard mod-2 singular prism homotopy operator `prismOp` and its cochain homotopy
identity `prism_homotopy_succ` for use in killing the `q`-dimensional obstruction cocycle.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.PrismOp

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology

noncomputable def degenMap {n : ℕ} (k : Fin (n + 1)) :
    C(StdSimplex (n + 1), StdSimplex n) :=
  SimplexCategory.toTop.map (SimplexCategory.σ k)

noncomputable def prismTimeFun {n : ℕ} (k : Fin (n + 1)) (t : StdSimplex (n + 1)) :
    unitInterval :=
  ⟨∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => k.1 < j.1), (t.1 j : ℝ), by
    constructor
    · exact Finset.sum_nonneg (fun j _ => NNReal.coe_nonneg (t.1 j))
    · have hle :
          (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => k.1 < j.1), (t.1 j : ℝ)) ≤
          ∑ j : Fin (n + 2), (t.1 j : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg (fun j => NNReal.coe_nonneg (t.1 j))
      have hsum : (∑ j : Fin (n + 2), (t.1 j : ℝ)) = 1 := by exact_mod_cast t.2
      linarith⟩

noncomputable def prismTime {n : ℕ} (k : Fin (n + 1)) :
    C(StdSimplex (n + 1), unitInterval) where
  toFun := prismTimeFun k
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_finset_sum _ (fun j _ => ?_)
    exact NNReal.continuous_coe.comp ((continuous_apply j).comp continuous_subtype_val)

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
  rw [h]; push_cast; rfl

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
  · congr 1; ext a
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

private lemma prismTime_comp_face_lt {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)}
    (hik : i.1 < k.1) :
    (prismTime k).comp (faceMap i) =
      prismTime (k.pred (by intro h0; rw [h0] at hik; simp at hik)) := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.1 < j.1), ((faceMap i t).1 j : ℝ)) =
    ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 2) => (k.pred _).1 < a.1), (t.1 a : ℝ)
  rw [faceMap_coord_sum]; congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, succAbove_val_eq, Fin.coe_pred]
  split_ifs <;> omega

private lemma prismTime_comp_face_gt {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)}
    (hki : k.1 + 1 < i.1) :
    (prismTime k).comp (faceMap i) = prismTime ⟨k.1, by omega⟩ := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.1 < j.1), ((faceMap i t).1 j : ℝ)) =
    ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 2) => k.1 < a.1), (t.1 a : ℝ)
  rw [faceMap_coord_sum]; congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, succAbove_val_eq]
  split_ifs <;> omega

private lemma prismTime_comp_face_eq_succ {n : ℕ} (k : Fin (n + 1)) :
    (prismTime k.castSucc).comp (faceMap k.succ.castSucc) =
      (prismTime k.succ).comp (faceMap k.succ.castSucc) := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.castSucc.1 < j.1),
      ((faceMap k.succ.castSucc t).1 j : ℝ)) =
    ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.succ.1 < j.1),
      ((faceMap k.succ.castSucc t).1 j : ℝ)
  rw [faceMap_coord_sum, faceMap_coord_sum]; congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, succAbove_val_eq,
    Fin.coe_castSucc, Fin.val_succ]
  split_ifs <;> omega

private lemma prismTime_comp_face_zero (n : ℕ) :
    (prismTime (0 : Fin (n + 1))).comp (faceMap (0 : Fin (n + 2))) =
      ContinuousMap.const (StdSimplex n) (1 : unitInterval) := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => 0 < j.1), ((faceMap 0 t).1 j : ℝ)) = 1
  rw [faceMap_coord_sum]
  have hall : Finset.univ.filter (fun a : Fin (n + 1) => 0 < ((0 : Fin (n + 2)).succAbove a).1) =
      Finset.univ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, succAbove_val_eq, Fin.val_zero]
    split_ifs <;> omega
  rw [hall]; exact_mod_cast t.2

private lemma prismTime_comp_face_last (n : ℕ) :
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
    split_ifs; omega
  rw [hempty, Finset.sum_empty]

private lemma degenMap_comp_face_lt {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)}
    (hik : i.1 < k.1) :
    (degenMap k).comp (faceMap i) =
      (faceMap ⟨i.1, by omega⟩).comp
        (degenMap (k.pred (by intro h0; rw [h0] at hik; simp at hik))) := by
  have hk0 : k ≠ 0 := by intro h0; rw [h0] at hik; simp at hik
  let k' : Fin (n + 1) := k.pred hk0
  let i' : Fin (n + 2) := ⟨i.1, by omega⟩
  have hi_eq : i = i'.castSucc := by ext; rfl
  have hk_eq : k = k'.succ := (Fin.succ_pred k hk0).symm
  have hle : i' ≤ k'.castSucc := by show i'.1 ≤ k'.1; simp only [i', k', Fin.coe_pred]; omega
  change SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ SimplexCategory.toTop.map (SimplexCategory.σ k) =
    SimplexCategory.toTop.map (SimplexCategory.σ k') ≫ SimplexCategory.toTop.map (SimplexCategory.δ i')
  rw [hi_eq, hk_eq, ← Functor.map_comp, ← Functor.map_comp, SimplexCategory.δ_comp_σ_of_le hle]

private lemma degenMap_comp_face_gt {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)}
    (hki : k.1 + 1 < i.1) :
    (degenMap k).comp (faceMap i) =
      (faceMap (i.pred (by intro h0; rw [h0] at hki; simp at hki))).comp
        (degenMap ⟨k.1, by omega⟩) := by
  have hi0 : i ≠ 0 := by intro h0; rw [h0] at hki; simp at hki
  let i' : Fin (n + 2) := i.pred hi0
  let k' : Fin (n + 1) := ⟨k.1, by omega⟩
  have hi_eq : i = i'.succ := (Fin.succ_pred i hi0).symm
  have hk_eq : k = k'.castSucc := by ext; rfl
  have hlt : k'.castSucc < i' := by show k'.1 < i'.1; simp only [i', k', Fin.coe_pred]; omega
  change SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ SimplexCategory.toTop.map (SimplexCategory.σ k) =
    SimplexCategory.toTop.map (SimplexCategory.σ k') ≫ SimplexCategory.toTop.map (SimplexCategory.δ i')
  rw [hi_eq, hk_eq, ← Functor.map_comp, ← Functor.map_comp, SimplexCategory.δ_comp_σ_of_gt hlt]

private lemma degenMap_comp_face_self {n : ℕ} (k : Fin (n + 1)) :
    (degenMap k).comp (faceMap k.castSucc) = ContinuousMap.id (StdSimplex n) := by
  change SimplexCategory.toTop.map (SimplexCategory.δ k.castSucc) ≫
      SimplexCategory.toTop.map (SimplexCategory.σ k) = 𝟙 _
  rw [← Functor.map_comp, SimplexCategory.δ_comp_σ_self]; exact SimplexCategory.toTop.map_id _

private lemma degenMap_comp_face_succ {n : ℕ} (k : Fin (n + 1)) :
    (degenMap k).comp (faceMap k.succ) = ContinuousMap.id (StdSimplex n) := by
  change SimplexCategory.toTop.map (SimplexCategory.δ k.succ) ≫
      SimplexCategory.toTop.map (SimplexCategory.σ k) = 𝟙 _
  rw [← Functor.map_comp, SimplexCategory.δ_comp_σ_succ]; exact SimplexCategory.toTop.map_id _

noncomputable def prismSimplex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(unitInterval × X, Y)) {n : ℕ} (σ : SingSimplex X n) (k : Fin (n + 1)) :
    SingSimplex Y (n + 1) :=
  H.comp (ContinuousMap.prodMk (prismTime k) (σ.comp (degenMap k)))

noncomputable def prismOp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(unitInterval × X, Y)) (n : ℕ) :
    SingCochain Y (n + 1) →ₗ[ZMod 2] SingCochain X n where
  toFun φ σ := ∑ k : Fin (n + 1), φ (prismSimplex H σ k)
  map_add' φ ψ := by ext σ; simp [Finset.sum_add_distrib]
  map_smul' r φ := by ext σ; simp [Finset.mul_sum]

private lemma prismSimplex_comp_face_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(unitInterval × X, Y)) {n : ℕ} (σ : SingSimplex X n) :
    (prismSimplex H σ (0 : Fin (n + 1))).comp (faceMap (0 : Fin (n + 2))) =
      (H.comp (ContinuousMap.prodMk (ContinuousMap.const X 1) (ContinuousMap.id X))).comp σ := by
  ext t
  have ht : prismTime (0 : Fin (n + 1)) (faceMap (0 : Fin (n + 2)) t) = 1 :=
    ContinuousMap.congr_fun (prismTime_comp_face_zero n) t
  have hd : degenMap (0 : Fin (n + 1)) (faceMap (0 : Fin (n + 2)) t) = t :=
    ContinuousMap.congr_fun (degenMap_comp_face_self 0) t
  change H (prismTime 0 (faceMap 0 t), σ (degenMap 0 (faceMap 0 t))) = H (1, σ t)
  rw [ht, hd]

private lemma prismSimplex_comp_face_last {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(unitInterval × X, Y)) {n : ℕ} (σ : SingSimplex X n) :
    (prismSimplex H σ (Fin.last n)).comp (faceMap (Fin.last (n + 1))) =
      (H.comp (ContinuousMap.prodMk (ContinuousMap.const X 0) (ContinuousMap.id X))).comp σ := by
  ext t
  have ht : prismTime (Fin.last n) (faceMap (Fin.last (n + 1)) t) = 0 :=
    ContinuousMap.congr_fun (prismTime_comp_face_last n) t
  have hd : degenMap (Fin.last n) (faceMap (Fin.last (n + 1)) t) = t := by
    simpa [Fin.succ_last] using ContinuousMap.congr_fun (degenMap_comp_face_succ (Fin.last n)) t
  change H (prismTime (Fin.last n) (faceMap (Fin.last (n + 1)) t),
    σ (degenMap (Fin.last n) (faceMap (Fin.last (n + 1)) t))) = H (0, σ t)
  rw [ht, hd]

theorem prism_homotopy_succ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(unitInterval × X, Y)) (n : ℕ) (φ : SingCochain Y (n + 1)) :
    let h0 : C(X, Y) := H.comp (ContinuousMap.prodMk (ContinuousMap.const X 0) (ContinuousMap.id X))
    let h1 : C(X, Y) := H.comp (ContinuousMap.prodMk (ContinuousMap.const X 1) (ContinuousMap.id X))
    coboundary X n (prismOp H n φ) + prismOp H (n + 1) (coboundary Y (n + 1) φ) =
      cochainPullback h1 (n + 1) φ + cochainPullback h0 (n + 1) φ := by
  intro h0 h1
  ext σ
  let F : Fin (n + 2) × Fin (n + 3) → ZMod 2 := fun p => φ ((prismSimplex H σ p.1).comp (faceMap p.2))
  have hPδ : prismOp H (n + 1) (coboundary Y (n + 1) φ) σ = ∑ p : Fin (n + 2) × Fin (n + 3), F p := by
    change ∑ k : Fin (n + 2), ∑ i : Fin (n + 3), F (k, i) = _; rw [Fintype.sum_prod_type]
  have hδP : coboundary X n (prismOp H n φ) σ =
      ∑ q : Fin (n + 2) × Fin (n + 1), φ (prismSimplex H (σ.comp (faceMap q.1)) q.2) := by
    change ∑ i : Fin (n + 2), ∑ k : Fin (n + 1), φ (prismSimplex H (σ.comp (faceMap i)) k) = _
    rw [Fintype.sum_prod_type]
  let Off := Finset.univ.filter (fun p : Fin (n + 2) × Fin (n + 3) => p.2.1 < p.1.1 ∨ p.1.1 + 1 < p.2.1)
  let Diag := Finset.univ.filter (fun p : Fin (n + 2) × Fin (n + 3) => ¬ (p.2.1 < p.1.1 ∨ p.1.1 + 1 < p.2.1))
  have hsplit : (∑ p : Fin (n + 2) × Fin (n + 3), F p) = (∑ p ∈ Off, F p) + (∑ p ∈ Diag, F p) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin (n + 2) × Fin (n + 3) => p.2.1 < p.1.1 ∨ p.1.1 + 1 < p.2.1)]
  have hOff_eq : (∑ p ∈ Off, F p) =
      ∑ q : Fin (n + 2) × Fin (n + 1), φ (prismSimplex H (σ.comp (faceMap q.1)) q.2) := by
    refine Finset.sum_bij
      (fun p hp => if h : p.2.1 < p.1.1 then
          (⟨p.2.1, by omega⟩, p.1.pred (by intro h0; rw [h0] at h; simp at h))
        else
          (p.2.pred (by have hgt := (Finset.mem_filter.mp hp).2.resolve_left h; intro h0; rw [h0] at hgt; simp at hgt),
           ⟨p.1.1, by have hgt := (Finset.mem_filter.mp hp).2.resolve_left h; omega⟩))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      have hor₁ := (Finset.mem_filter.mp hp₁).2; have hor₂ := (Finset.mem_filter.mp hp₂).2
      by_cases h₁ : p₁.2.1 < p₁.1.1 <;> by_cases h₂ : p₂.2.1 < p₂.1.1
      · simp only [dif_pos h₁, dif_pos h₂, Prod.mk.injEq] at heq
        rcases heq with ⟨ha, hb⟩; ext
        · have hb' : p₁.1.1 - 1 = p₂.1.1 - 1 := by simpa [Fin.coe_pred] using congrArg Fin.val hb
          omega
        · simpa using congrArg Fin.val ha
      · have hgt₂ := hor₂.resolve_left h₂; simp only [dif_pos h₁, dif_neg h₂, Prod.mk.injEq] at heq
        rcases heq with ⟨ha, hb⟩
        have ha' : p₁.2.1 = p₂.2.1 - 1 := by simpa [Fin.coe_pred] using congrArg Fin.val ha
        have hb' : p₁.1.1 - 1 = p₂.1.1 := by simpa [Fin.coe_pred] using congrArg Fin.val hb
        omega
      · have hgt₁ := hor₁.resolve_left h₁; simp only [dif_neg h₁, dif_pos h₂, Prod.mk.injEq] at heq
        rcases heq with ⟨ha, hb⟩
        have ha' : p₁.2.1 - 1 = p₂.2.1 := by simpa [Fin.coe_pred] using congrArg Fin.val ha
        have hb' : p₁.1.1 = p₂.1.1 - 1 := by simpa [Fin.coe_pred] using congrArg Fin.val hb
        omega
      · have hgt₁ := hor₁.resolve_left h₁; have hgt₂ := hor₂.resolve_left h₂
        simp only [dif_neg h₁, dif_neg h₂, Prod.mk.injEq] at heq
        rcases heq with ⟨ha, hb⟩; ext
        · simpa using congrArg Fin.val hb
        · have ha' : p₁.2.1 - 1 = p₂.2.1 - 1 := by simpa [Fin.coe_pred] using congrArg Fin.val ha
          omega
    · intro q _
      by_cases hq : q.1.1 ≤ q.2.1
      · refine ⟨(q.2.succ, q.1.castSucc),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by simp only [Fin.coe_castSucc, Fin.val_succ]; omega)⟩, ?_⟩
        dsimp only
        rw [dif_pos (by simp only [Fin.coe_castSucc, Fin.val_succ]; omega)]; ext <;> simp
      · refine ⟨(q.2.castSucc, q.1.succ),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by simp only [Fin.coe_castSucc, Fin.val_succ]; omega)⟩, ?_⟩
        dsimp only
        rw [dif_neg (by simp only [Fin.coe_castSucc, Fin.val_succ]; omega)]; ext <;> simp
    · intro p hp
      have hor := (Finset.mem_filter.mp hp).2
      by_cases h : p.2.1 < p.1.1
      · simp only [dif_pos h]; dsimp only [F]; congr 1; ext t
        have ht : prismTime p.1 (faceMap p.2 t) = prismTime (p.1.pred (by intro h0; rw [h0] at h; simp at h)) t :=
          ContinuousMap.congr_fun (prismTime_comp_face_lt h) t
        have hd : degenMap p.1 (faceMap p.2 t) = faceMap ⟨p.2.1, by omega⟩ (degenMap (p.1.pred (by intro h0; rw [h0] at h; simp at h)) t) :=
          ContinuousMap.congr_fun (degenMap_comp_face_lt h) t
        change H (prismTime p.1 (faceMap p.2 t), σ (degenMap p.1 (faceMap p.2 t))) =
          H (prismTime _ t, σ (faceMap ⟨p.2.1, by omega⟩ (degenMap _ t)))
        rw [ht, hd]
      · have hgt := hor.resolve_left h; simp only [dif_neg h]; dsimp only [F]; congr 1; ext t
        have ht : prismTime p.1 (faceMap p.2 t) = prismTime ⟨p.1.1, by omega⟩ t :=
          ContinuousMap.congr_fun (prismTime_comp_face_gt hgt) t
        have hd : degenMap p.1 (faceMap p.2 t) = faceMap (p.2.pred (by intro h0; rw [h0] at hgt; simp at hgt)) (degenMap ⟨p.1.1, by omega⟩ t) :=
          ContinuousMap.congr_fun (degenMap_comp_face_gt hgt) t
        change H (prismTime p.1 (faceMap p.2 t), σ (degenMap p.1 (faceMap p.2 t))) =
          H (prismTime ⟨p.1.1, by omega⟩ t, σ (faceMap (p.2.pred _) (degenMap ⟨p.1.1, by omega⟩ t)))
        rw [ht, hd]
  have hDiag_eq : (∑ p ∈ Diag, F p) = φ (h1.comp σ) + φ (h0.comp σ) := by
    have hDiag_split : (∑ p ∈ Diag, F p) =
        (∑ k : Fin (n + 2), F (k, k.castSucc)) + (∑ k : Fin (n + 2), F (k, k.succ)) := by
      let D₁ := Finset.univ.filter (fun p : Fin (n + 2) × Fin (n + 3) => p.2.1 = p.1.1)
      let D₂ := Finset.univ.filter (fun p : Fin (n + 2) × Fin (n + 3) => p.2.1 = p.1.1 + 1)
      have hU : Diag = D₁ ∪ D₂ := by
        ext p; simp only [Diag, D₁, D₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hdisj : Disjoint D₁ D₂ := by
        rw [Finset.disjoint_left]; intro p hp1 hp2; rw [Finset.mem_filter] at hp1 hp2; omega
      rw [hU, Finset.sum_union hdisj]; congr 1
      · refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h1 => by
            dsimp only at h1
            have h1' := (Finset.mem_filter.mp hp₁).2; have h2' := (Finset.mem_filter.mp hp₂).2
            ext
            · exact congrArg Fin.val h1
            · have hv := congrArg Fin.val h1; omega)
          (fun k _ => ⟨(k, k.castSucc), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          (fun p hp => by congr 1; ext; rfl; exact (Finset.mem_filter.mp hp).2)
      · refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h1 => by
            dsimp only at h1
            have h1' := (Finset.mem_filter.mp hp₁).2; have h2' := (Finset.mem_filter.mp hp₂).2
            ext
            · exact congrArg Fin.val h1
            · have hv := congrArg Fin.val h1; omega)
          (fun k _ => ⟨(k, k.succ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          (fun p hp => by congr 1; ext; rfl; exact (Finset.mem_filter.mp hp).2)
    rw [hDiag_split, Fin.sum_univ_succ (f := fun k : Fin (n + 2) => F (k, k.castSucc)),
        Fin.sum_univ_castSucc (f := fun k : Fin (n + 2) => F (k, k.succ))]
    have h0_eq : F (0, (0 : Fin (n + 2)).castSucc) = φ (h1.comp σ) := by
      dsimp only [F]; rw [show (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) from rfl,
        prismSimplex_comp_face_zero H σ]
    have hlast_eq : F (Fin.last (n + 1), (Fin.last (n + 1)).succ) = φ (h0.comp σ) := by
      dsimp only [F]; rw [Fin.succ_last, prismSimplex_comp_face_last H σ]
    have hpair : ∀ k : Fin (n + 1), F (k.succ, k.succ.castSucc) = F (k.castSucc, k.castSucc.succ) := by
      intro k; dsimp only [F]; congr 1; ext t
      have hface_eq : k.castSucc.succ = k.succ.castSucc := by ext; simp
      rw [hface_eq]
      have ht : prismTime k.castSucc (faceMap k.succ.castSucc t) = prismTime k.succ (faceMap k.succ.castSucc t) :=
        ContinuousMap.congr_fun (prismTime_comp_face_eq_succ k) t
      have hd1 : degenMap k.succ (faceMap k.succ.castSucc t) = t :=
        ContinuousMap.congr_fun (degenMap_comp_face_self k.succ) t
      have hd2 : degenMap k.castSucc (faceMap k.succ.castSucc t) = t := by
        rw [← hface_eq]; exact ContinuousMap.congr_fun (degenMap_comp_face_succ k.castSucc) t
      change H (prismTime k.succ (faceMap k.succ.castSucc t), σ (degenMap k.succ (faceMap k.succ.castSucc t))) =
        H (prismTime k.castSucc (faceMap k.succ.castSucc t), σ (degenMap k.castSucc (faceMap k.succ.castSucc t)))
      rw [← ht, hd1, hd2]
    rw [h0_eq, hlast_eq]; simp_rw [hpair]
    let S : ZMod 2 := ∑ k : Fin (n + 1), F (k.castSucc, k.castSucc.succ)
    calc (φ (h1.comp σ) + S) + (S + φ (h0.comp σ))
        = φ (h1.comp σ) + (S + S) + φ (h0.comp σ) := by abel
      _ = φ (h1.comp σ) + φ (h0.comp σ) := by rw [CharTwo.add_self_eq_zero S, add_zero]
  change coboundary X n (prismOp H n φ) σ + prismOp H (n + 1) (coboundary Y (n + 1) φ) σ =
    φ (h1.comp σ) + φ (h0.comp σ)
  rw [hPδ, hsplit, hOff_eq, hDiag_eq, hδP]
  let A : ZMod 2 := ∑ q : Fin (n + 2) × Fin (n + 1), φ (prismSimplex H (σ.comp (faceMap q.1)) q.2)
  calc A + (A + (φ (h1.comp σ) + φ (h0.comp σ)))
      = (A + A) + (φ (h1.comp σ) + φ (h0.comp σ)) := by abel
    _ = φ (h1.comp σ) + φ (h0.comp σ) := by rw [CharTwo.add_self_eq_zero A, zero_add]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.PrismOp
