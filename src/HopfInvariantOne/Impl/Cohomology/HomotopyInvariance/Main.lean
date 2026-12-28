import HopfInvariantOne.Specs.CohomologyBundles

/-!
# Homotopy Invariance of Mod 2 Singular Cohomology (`M3A`)

Proves `HomotopyInvarianceBundle` (Eilenberg–Steenrod property 1; Adams 1960, §1.1, p. 20):
for any continuous homotopy `H : ContinuousMap.Homotopy f g` between `f, g : C(X, Y)` and
every `n : ℕ`, `cohomologyMap f n = cohomologyMap g n`.

## Proof Outline
1. For each `n : ℕ` and `k : Fin (n + 1)`, define the `k`-th prism simplex map
   `prismMap k : C(StdSimplex (n + 1), unitInterval × StdSimplex n)` with time coordinate
   `prismTime k t = ∑_{j > k} t_j` and simplex coordinate `SimplexCategory.toTop.map (σ k) t`.
2. Define the dual prism operator `prismOp H n : SingCochain Y (n + 1) →ₗ[ZMod 2] SingCochain X n`
   by `(prismOp H n φ) σ = ∑ k : Fin (n + 1), φ (H ∘ (id × σ) ∘ prismMap k)`.
3. Verify the mod-2 cochain homotopy identities:
   - `n = 0`: `prismOp H 0 (coboundary Y 0 φ) = cochainPullback g 0 φ + cochainPullback f 0 φ`.
   - `n + 1`: `coboundary X n (prismOp H n φ) + prismOp H (n + 1) (coboundary Y (n + 1) φ) =
               cochainPullback g (n + 1) φ + cochainPullback f (n + 1) φ`.
4. Descend to `SingCohomology` (kernel in degree `0`, quotient in degree `n + 1`).
-/

namespace HopfInvariantOne.Impl.Cohomology.HomotopyInvariance

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles

/-! ### Prism simplex maps `Δ^{n+1} → I × Δ^n` -/

private noncomputable def degenMap {n : ℕ} (k : Fin (n + 1)) :
    C(StdSimplex (n + 1), StdSimplex n) :=
  SimplexCategory.toTop.map (SimplexCategory.σ k)

private noncomputable def prismTimeFun {n : ℕ} (k : Fin (n + 1)) (t : StdSimplex (n + 1)) :
    unitInterval :=
  ⟨∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => k.1 < j.1), (t.1 j : ℝ), by
    constructor
    · exact Finset.sum_nonneg (fun j _ => NNReal.coe_nonneg (t.1 j))
    · have hle :
          (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => k.1 < j.1), (t.1 j : ℝ)) ≤
          ∑ j : Fin (n + 2), (t.1 j : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg (fun j => NNReal.coe_nonneg (t.1 j))
      have hsum : (∑ j : Fin (n + 2), (t.1 j : ℝ)) = 1 := by
        exact_mod_cast t.2
      linarith⟩

private noncomputable def prismTime {n : ℕ} (k : Fin (n + 1)) :
    C(StdSimplex (n + 1), unitInterval) where
  toFun := prismTimeFun k
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_finset_sum _ (fun j _ => ?_)
    exact NNReal.continuous_coe.comp ((continuous_apply j).comp continuous_subtype_val)

private noncomputable def prismMap {n : ℕ} (k : Fin (n + 1)) :
    C(StdSimplex (n + 1), unitInterval × StdSimplex n) :=
  ContinuousMap.prodMk (prismTime k) (degenMap k)

/-! ### Simplicial identities for `prismTime` and `degenMap` -/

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
        ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) => i.succAbove a = j), (t.1 a : ℝ) := by
    intro j
    exact toTopMap_apply_val (SimplexCategory.δ i) t j
  simp_rw [h1]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hjP, rfl⟩; exact hjP
    · intro hPa; exact ⟨i.succAbove a, hPa, rfl⟩
  · intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [Finset.mem_filter] at ha₁ ha₂
    exact hne (ha₁.2.symm.trans ha₂.2)

private lemma succAbove_val_eq {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 1)) :
    (i.succAbove a : ℕ) = if a.1 < i.1 then a.1 else a.1 + 1 := by
  by_cases h : a.1 < i.1
  · have hlt : a.castSucc < i := h
    rw [Fin.succAbove_of_castSucc_lt i a hlt, if_pos h]
    rfl
  · have hle : i ≤ a.castSucc := Nat.le_of_not_lt h
    rw [Fin.succAbove_of_le_castSucc i a hle, if_neg h]
    rfl

private lemma prismTime_comp_face_lt {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)}
    (hik : i.1 < k.1) :
    (prismTime k).comp (faceMap i) =
      prismTime (k.pred (by intro h0; rw [h0] at hik; simp at hik)) := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.1 < j.1), ((faceMap i t).1 j : ℝ)) =
    ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 2) => (k.pred _).1 < a.1), (t.1 a : ℝ)
  rw [faceMap_coord_sum]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, succAbove_val_eq, Fin.coe_pred]
  split_ifs <;> omega

private lemma prismTime_comp_face_gt {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)}
    (hki : k.1 + 1 < i.1) :
    (prismTime k).comp (faceMap i) = prismTime ⟨k.1, by omega⟩ := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.1 < j.1), ((faceMap i t).1 j : ℝ)) =
    ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 2) => k.1 < a.1), (t.1 a : ℝ)
  rw [faceMap_coord_sum]
  congr 1
  ext a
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
  rw [faceMap_coord_sum, faceMap_coord_sum]
  congr 1
  ext a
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
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, succAbove_val_eq,
      Fin.val_zero]
    split_ifs <;> omega
  rw [hall]
  exact_mod_cast t.2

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
    split_ifs
    omega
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
  have hle : i' ≤ k'.castSucc := by
    show i'.1 ≤ k'.1
    simp only [i', k', Fin.coe_pred]
    omega
  have hrel : SimplexCategory.δ i'.castSucc ≫ SimplexCategory.σ k'.succ =
      SimplexCategory.σ k' ≫ SimplexCategory.δ i' :=
    SimplexCategory.δ_comp_σ_of_le hle
  change SimplexCategory.toTop.map (SimplexCategory.δ i) ≫
      SimplexCategory.toTop.map (SimplexCategory.σ k) =
    SimplexCategory.toTop.map (SimplexCategory.σ k') ≫
      SimplexCategory.toTop.map (SimplexCategory.δ i')
  rw [hi_eq, hk_eq, ← Functor.map_comp, ← Functor.map_comp, hrel]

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
  have hlt : k'.castSucc < i' := by
    show k'.1 < i'.1
    simp only [i', k', Fin.coe_pred]
    omega
  have hrel : SimplexCategory.δ i'.succ ≫ SimplexCategory.σ k'.castSucc =
      SimplexCategory.σ k' ≫ SimplexCategory.δ i' :=
    SimplexCategory.δ_comp_σ_of_gt hlt
  change SimplexCategory.toTop.map (SimplexCategory.δ i) ≫
      SimplexCategory.toTop.map (SimplexCategory.σ k) =
    SimplexCategory.toTop.map (SimplexCategory.σ k') ≫
      SimplexCategory.toTop.map (SimplexCategory.δ i')
  rw [hi_eq, hk_eq, ← Functor.map_comp, ← Functor.map_comp, hrel]

private lemma degenMap_comp_face_self {n : ℕ} (k : Fin (n + 1)) :
    (degenMap k).comp (faceMap k.castSucc) = ContinuousMap.id (StdSimplex n) := by
  change SimplexCategory.toTop.map (SimplexCategory.δ k.castSucc) ≫
      SimplexCategory.toTop.map (SimplexCategory.σ k) = 𝟙 _
  rw [← Functor.map_comp, SimplexCategory.δ_comp_σ_self]
  exact SimplexCategory.toTop.map_id _

private lemma degenMap_comp_face_succ {n : ℕ} (k : Fin (n + 1)) :
    (degenMap k).comp (faceMap k.succ) = ContinuousMap.id (StdSimplex n) := by
  change SimplexCategory.toTop.map (SimplexCategory.δ k.succ) ≫
      SimplexCategory.toTop.map (SimplexCategory.σ k) = 𝟙 _
  rw [← Functor.map_comp, SimplexCategory.δ_comp_σ_succ]
  exact SimplexCategory.toTop.map_id _

/-! ### Dual prism operator and cochain homotopy identity -/

private noncomputable def prismSimplex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) {n : ℕ}
    (σ : SingSimplex X n) (k : Fin (n + 1)) : SingSimplex Y (n + 1) :=
  H.toContinuousMap.comp (ContinuousMap.prodMk (prismTime k) (σ.comp (degenMap k)))

private noncomputable def prismOp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) (n : ℕ) :
    SingCochain Y (n + 1) →ₗ[ZMod 2] SingCochain X n where
  toFun φ σ := ∑ k : Fin (n + 1), φ (prismSimplex H σ k)
  map_add' φ ψ := by ext σ; simp [Finset.sum_add_distrib]
  map_smul' r φ := by ext σ; simp [Finset.mul_sum]

private lemma prismSimplex_comp_face_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) {n : ℕ} (σ : SingSimplex X n) :
    (prismSimplex H σ (0 : Fin (n + 1))).comp (faceMap (0 : Fin (n + 2))) = g.comp σ := by
  ext t
  have ht : prismTime (0 : Fin (n + 1)) (faceMap (0 : Fin (n + 2)) t) = 1 :=
    congrArg (fun m : C(StdSimplex n, unitInterval) => m t) (prismTime_comp_face_zero n)
  have hd : degenMap (0 : Fin (n + 1)) (faceMap (0 : Fin (n + 2)) t) = t := by
    have h := congrArg (fun m : C(StdSimplex n, StdSimplex n) => m t)
      (degenMap_comp_face_self (0 : Fin (n + 1)))
    simpa using h
  change H (prismTime 0 (faceMap 0 t), σ (degenMap 0 (faceMap 0 t))) = g (σ t)
  rw [ht, hd]
  exact H.apply_one (σ t)

private lemma prismSimplex_comp_face_last {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) {n : ℕ} (σ : SingSimplex X n) :
    (prismSimplex H σ (Fin.last n)).comp (faceMap (Fin.last (n + 1))) = f.comp σ := by
  ext t
  have ht : prismTime (Fin.last n) (faceMap (Fin.last (n + 1)) t) = 0 :=
    congrArg (fun m : C(StdSimplex n, unitInterval) => m t) (prismTime_comp_face_last n)
  have hd : degenMap (Fin.last n) (faceMap (Fin.last (n + 1)) t) = t := by
    have h := congrArg (fun m : C(StdSimplex n, StdSimplex n) => m t)
      (degenMap_comp_face_succ (Fin.last n))
    simpa [Fin.succ_last] using h
  change H (prismTime (Fin.last n) (faceMap (Fin.last (n + 1)) t),
    σ (degenMap (Fin.last n) (faceMap (Fin.last (n + 1)) t))) = f (σ t)
  rw [ht, hd]
  exact H.apply_zero (σ t)

private lemma prism_homotopy_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) (φ : SingCochain Y 0) :
    prismOp H 0 (coboundary Y 0 φ) = cochainPullback g 0 φ + cochainPullback f 0 φ := by
  ext σ
  change ∑ k : Fin 1, ∑ i : Fin 2, φ ((prismSimplex H σ k).comp (faceMap i)) =
    φ (g.comp σ) + φ (f.comp σ)
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  have h0 : (prismSimplex H σ (0 : Fin 1)).comp (faceMap (0 : Fin 2)) = g.comp σ :=
    prismSimplex_comp_face_zero H σ
  have h1 : (prismSimplex H σ (0 : Fin 1)).comp (faceMap (1 : Fin 2)) = f.comp σ :=
    prismSimplex_comp_face_last H σ
  rw [h0, h1]

private lemma prism_homotopy_succ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) (n : ℕ) (φ : SingCochain Y (n + 1)) :
    coboundary X n (prismOp H n φ) + prismOp H (n + 1) (coboundary Y (n + 1) φ) =
      cochainPullback g (n + 1) φ + cochainPullback f (n + 1) φ := by
  ext σ
  let F : Fin (n + 2) × Fin (n + 3) → ZMod 2 := fun p =>
    φ ((prismSimplex H σ p.1).comp (faceMap p.2))
  have hPδ : prismOp H (n + 1) (coboundary Y (n + 1) φ) σ = ∑ p : Fin (n + 2) × Fin (n + 3), F p := by
    change ∑ k : Fin (n + 2), ∑ i : Fin (n + 3), F (k, i) = _
    rw [Fintype.sum_prod_type]
  have hδP : coboundary X n (prismOp H n φ) σ =
      ∑ q : Fin (n + 2) × Fin (n + 1), φ (prismSimplex H (σ.comp (faceMap q.1)) q.2) := by
    change ∑ i : Fin (n + 2), ∑ k : Fin (n + 1), φ (prismSimplex H (σ.comp (faceMap i)) k) = _
    rw [Fintype.sum_prod_type]
  -- Partition `Fin (n + 2) × Fin (n + 3)` into off-diagonal (`i < k` or `k + 1 < i`) and diagonal (`i = k` or `i = k + 1`)
  let Off : Finset (Fin (n + 2) × Fin (n + 3)) :=
    Finset.univ.filter (fun p => p.2.1 < p.1.1 ∨ p.1.1 + 1 < p.2.1)
  let Diag : Finset (Fin (n + 2) × Fin (n + 3)) :=
    Finset.univ.filter (fun p => ¬ (p.2.1 < p.1.1 ∨ p.1.1 + 1 < p.2.1))
  have hsplit : (∑ p : Fin (n + 2) × Fin (n + 3), F p) = (∑ p ∈ Off, F p) + (∑ p ∈ Diag, F p) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin (n + 2) × Fin (n + 3) => p.2.1 < p.1.1 ∨ p.1.1 + 1 < p.2.1)]
  -- Step 1: `∑ p ∈ Off, F p = coboundary X n (prismOp H n φ) σ`
  have hOff_eq : (∑ p ∈ Off, F p) =
      ∑ q : Fin (n + 2) × Fin (n + 1), φ (prismSimplex H (σ.comp (faceMap q.1)) q.2) := by
    refine Finset.sum_bij
      (fun p hp =>
        if h : p.2.1 < p.1.1 then
          (⟨p.2.1, by omega⟩, p.1.pred (by intro h0; rw [h0] at h; simp at h))
        else
          (p.2.pred (by
            have hor := (Finset.mem_filter.mp hp).2
            have hgt : p.1.1 + 1 < p.2.1 := hor.resolve_left h
            intro h0; rw [h0] at hgt; simp at hgt),
           ⟨p.1.1, by
            have hor := (Finset.mem_filter.mp hp).2
            have hgt : p.1.1 + 1 < p.2.1 := hor.resolve_left h
            omega⟩))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      have hor₁ := (Finset.mem_filter.mp hp₁).2
      have hor₂ := (Finset.mem_filter.mp hp₂).2
      by_cases h₁ : p₁.2.1 < p₁.1.1 <;> by_cases h₂ : p₂.2.1 < p₂.1.1
      · simp only [dif_pos h₁, dif_pos h₂, Prod.mk.injEq] at heq
        rcases heq with ⟨ha, hb⟩
        ext
        · have hb' : p₁.1.1 - 1 = p₂.1.1 - 1 := by simpa [Fin.coe_pred] using congrArg Fin.val hb
          omega
        · simpa using congrArg Fin.val ha
      · have hgt₂ : p₂.1.1 + 1 < p₂.2.1 := hor₂.resolve_left h₂
        simp only [dif_pos h₁, dif_neg h₂, Prod.mk.injEq] at heq
        rcases heq with ⟨ha, hb⟩
        have ha' : p₁.2.1 = p₂.2.1 - 1 := by simpa [Fin.coe_pred] using congrArg Fin.val ha
        have hb' : p₁.1.1 - 1 = p₂.1.1 := by simpa [Fin.coe_pred] using congrArg Fin.val hb
        omega
      · have hgt₁ : p₁.1.1 + 1 < p₁.2.1 := hor₁.resolve_left h₁
        simp only [dif_neg h₁, dif_pos h₂, Prod.mk.injEq] at heq
        rcases heq with ⟨ha, hb⟩
        have ha' : p₁.2.1 - 1 = p₂.2.1 := by simpa [Fin.coe_pred] using congrArg Fin.val ha
        have hb' : p₁.1.1 = p₂.1.1 - 1 := by simpa [Fin.coe_pred] using congrArg Fin.val hb
        omega
      · have hgt₁ : p₁.1.1 + 1 < p₁.2.1 := hor₁.resolve_left h₁
        have hgt₂ : p₂.1.1 + 1 < p₂.2.1 := hor₂.resolve_left h₂
        simp only [dif_neg h₁, dif_neg h₂, Prod.mk.injEq] at heq
        rcases heq with ⟨ha, hb⟩
        ext
        · simpa using congrArg Fin.val hb
        · have ha' : p₁.2.1 - 1 = p₂.2.1 - 1 := by simpa [Fin.coe_pred] using congrArg Fin.val ha
          omega
    · intro q _
      by_cases hq : q.1.1 ≤ q.2.1
      · refine ⟨(q.2.succ, q.1.castSucc), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩
          simp only [Fin.coe_castSucc, Fin.val_succ]; omega
        · have hlt : (q.1.castSucc : Fin (n + 3)).1 < q.2.succ.1 := by
            simp only [Fin.coe_castSucc, Fin.val_succ]; omega
          simp only [dif_pos hlt]
          ext <;> simp
      · refine ⟨(q.2.castSucc, q.1.succ), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩
          simp only [Fin.coe_castSucc, Fin.val_succ]; omega
        · have hnot : ¬ (q.1.succ : Fin (n + 3)).1 < q.2.castSucc.1 := by
            simp only [Fin.coe_castSucc, Fin.val_succ]; omega
          simp only [dif_neg hnot]
          ext <;> simp
    · intro p hp
      have hor := (Finset.mem_filter.mp hp).2
      by_cases h : p.2.1 < p.1.1
      · simp only [dif_pos h]
        dsimp only [F]
        congr 1
        ext t
        have ht : prismTime p.1 (faceMap p.2 t) =
            prismTime (p.1.pred (by intro h0; rw [h0] at h; simp at h)) t :=
          congrArg (fun m : C(StdSimplex (n + 1), unitInterval) => m t)
            (prismTime_comp_face_lt h)
        have hd : degenMap p.1 (faceMap p.2 t) =
            faceMap ⟨p.2.1, by omega⟩
              (degenMap (p.1.pred (by intro h0; rw [h0] at h; simp at h)) t) :=
          congrArg (fun m : C(StdSimplex (n + 1), StdSimplex (n + 1)) => m t)
            (degenMap_comp_face_lt h)
        change H (prismTime p.1 (faceMap p.2 t), σ (degenMap p.1 (faceMap p.2 t))) =
          H (prismTime _ t, σ (faceMap ⟨p.2.1, by omega⟩ (degenMap _ t)))
        rw [ht, hd]
      · have hgt : p.1.1 + 1 < p.2.1 := hor.resolve_left h
        simp only [dif_neg h]
        dsimp only [F]
        congr 1
        ext t
        have ht : prismTime p.1 (faceMap p.2 t) = prismTime ⟨p.1.1, by omega⟩ t :=
          congrArg (fun m : C(StdSimplex (n + 1), unitInterval) => m t)
            (prismTime_comp_face_gt hgt)
        have hd : degenMap p.1 (faceMap p.2 t) =
            faceMap (p.2.pred (by intro h0; rw [h0] at hgt; simp at hgt))
              (degenMap ⟨p.1.1, by omega⟩ t) :=
          congrArg (fun m : C(StdSimplex (n + 1), StdSimplex (n + 1)) => m t)
            (degenMap_comp_face_gt hgt)
        change H (prismTime p.1 (faceMap p.2 t), σ (degenMap p.1 (faceMap p.2 t))) =
          H (prismTime ⟨p.1.1, by omega⟩ t, σ (faceMap (p.2.pred _) (degenMap ⟨p.1.1, by omega⟩ t)))
        rw [ht, hd]
  -- Step 2: `∑ p ∈ Diag, F p = φ (g.comp σ) + φ (f.comp σ)` (telescoping in `ZMod 2`)
  have hDiag_eq : (∑ p ∈ Diag, F p) = φ (g.comp σ) + φ (f.comp σ) := by
    have hDiag_split :
        (∑ p ∈ Diag, F p) =
        (∑ k : Fin (n + 2), F (k, k.castSucc)) + (∑ k : Fin (n + 2), F (k, k.succ)) := by
      let D₁ : Finset (Fin (n + 2) × Fin (n + 3)) :=
        Finset.univ.filter (fun p => p.2.1 = p.1.1)
      let D₂ : Finset (Fin (n + 2) × Fin (n + 3)) :=
        Finset.univ.filter (fun p => p.2.1 = p.1.1 + 1)
      have hU : Diag = D₁ ∪ D₂ := by
        ext p
        simp only [Diag, D₁, D₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hdisj : Disjoint D₁ D₂ := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rw [Finset.mem_filter] at hp1 hp2
        omega
      rw [hU, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ h1
          dsimp only at h1
          have h1' := (Finset.mem_filter.mp hp₁).2
          have h2' := (Finset.mem_filter.mp hp₂).2
          ext
          · exact congrArg Fin.val h1
          · have hv := congrArg Fin.val h1; omega
        · intro k _
          refine ⟨(k, k.castSucc), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro p hp
          have hp' := (Finset.mem_filter.mp hp).2
          congr 1; ext; rfl; exact hp'
      · refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ h1
          dsimp only at h1
          have h1' := (Finset.mem_filter.mp hp₁).2
          have h2' := (Finset.mem_filter.mp hp₂).2
          ext
          · exact congrArg Fin.val h1
          · have hv := congrArg Fin.val h1; omega
        · intro k _
          refine ⟨(k, k.succ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro p hp
          have hp' := (Finset.mem_filter.mp hp).2
          congr 1; ext; rfl; exact hp'
    rw [hDiag_split]
    rw [Fin.sum_univ_succ (f := fun k : Fin (n + 2) => F (k, k.castSucc))]
    rw [Fin.sum_univ_castSucc (f := fun k : Fin (n + 2) => F (k, k.succ))]
    have h0 : F (0, (0 : Fin (n + 2)).castSucc) = φ (g.comp σ) := by
      dsimp only [F]
      rw [show (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) from rfl,
        prismSimplex_comp_face_zero H σ]
    have hlast : F (Fin.last (n + 1), (Fin.last (n + 1)).succ) = φ (f.comp σ) := by
      dsimp only [F]
      rw [Fin.succ_last, prismSimplex_comp_face_last H σ]
    have hpair : ∀ k : Fin (n + 1), F (k.succ, k.succ.castSucc) = F (k.castSucc, k.castSucc.succ) := by
      intro k
      dsimp only [F]
      congr 1
      ext t
      have hface_eq : k.castSucc.succ = k.succ.castSucc := by ext; simp
      rw [hface_eq]
      have ht : prismTime k.castSucc (faceMap k.succ.castSucc t) =
          prismTime k.succ (faceMap k.succ.castSucc t) :=
        congrArg (fun m : C(StdSimplex (n + 1), unitInterval) => m t)
          (prismTime_comp_face_eq_succ k)
      have hd1 : degenMap k.succ (faceMap k.succ.castSucc t) = t := by
        simpa using congrArg (fun m : C(StdSimplex (n + 1), StdSimplex (n + 1)) => m t)
          (degenMap_comp_face_self k.succ)
      have hd2 : degenMap k.castSucc (faceMap k.succ.castSucc t) = t := by
        rw [← hface_eq]
        simpa using congrArg (fun m : C(StdSimplex (n + 1), StdSimplex (n + 1)) => m t)
          (degenMap_comp_face_succ k.castSucc)
      change H (prismTime k.succ (faceMap k.succ.castSucc t),
          σ (degenMap k.succ (faceMap k.succ.castSucc t))) =
        H (prismTime k.castSucc (faceMap k.succ.castSucc t),
          σ (degenMap k.castSucc (faceMap k.succ.castSucc t)))
      rw [← ht, hd1, hd2]
    rw [h0, hlast]
    simp_rw [hpair]
    let S : ZMod 2 := ∑ k : Fin (n + 1), F (k.castSucc, k.castSucc.succ)
    have hSS : S + S = 0 := CharTwo.add_self_eq_zero S
    calc (φ (g.comp σ) + S) + (S + φ (f.comp σ))
        = φ (g.comp σ) + (S + S) + φ (f.comp σ) := by abel
      _ = φ (g.comp σ) + φ (f.comp σ) := by rw [hSS, add_zero]
  -- Combine Step 1 and Step 2
  change coboundary X n (prismOp H n φ) σ + prismOp H (n + 1) (coboundary Y (n + 1) φ) σ =
    φ (g.comp σ) + φ (f.comp σ)
  rw [hPδ, hsplit, hOff_eq, hDiag_eq, hδP]
  let A : ZMod 2 := ∑ q : Fin (n + 2) × Fin (n + 1), φ (prismSimplex H (σ.comp (faceMap q.1)) q.2)
  have hAA : A + A = 0 := CharTwo.add_self_eq_zero A
  calc A + (A + (φ (g.comp σ) + φ (f.comp σ)))
      = (A + A) + (φ (g.comp σ) + φ (f.comp σ)) := by abel
    _ = φ (g.comp σ) + φ (f.comp σ) := by rw [hAA, zero_add]

/-! ### Descent to `SingCohomology` and main bundle -/

private lemma eq_of_add_eq_zero_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] {x y : M}
    (h : x + y = 0) : x = y := by
  have hyy : y + y = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    have : (2 : ZMod 2) • y = 0 := by rw [h2, zero_smul]
    rwa [two_smul] at this
  calc x = x + (y + y) := by rw [hyy, add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

/-- Homotopy invariance bundle (ES property 1) for mod 2 singular cohomology. -/
theorem bundle : HomotopyInvarianceBundle where
  homotopy_invariance := by
    intro X Y _ _ f g H n
    cases n with
    | zero =>
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      have hrel := prism_homotopy_zero H x.1
      rw [x.2, map_zero] at hrel
      exact (eq_of_add_eq_zero_zmod2 hrel.symm).symm
    | succ n =>
      apply Submodule.linearMap_qext
      apply LinearMap.ext
      intro x
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [Submodule.Quotient.eq]
      have hrel := prism_homotopy_succ H n x.1
      rw [x.2, map_zero, add_zero] at hrel
      refine ⟨prismOp H n x.1, Subtype.ext ?_⟩
      change coboundary X n (prismOp H n x.1) =
        cochainPullback f (n + 1) x.1 - cochainPullback g (n + 1) x.1
      rw [hrel]
      ext σ
      change (cochainPullback g (n + 1) x.1 σ) + (cochainPullback f (n + 1) x.1 σ) =
        (cochainPullback f (n + 1) x.1 σ) - (cochainPullback g (n + 1) x.1 σ)
      have hsub : ∀ a b : ZMod 2, b + a = a - b := by decide
      exact hsub _ _

end HopfInvariantOne.Impl.Cohomology.HomotopyInvariance
