import Mathlib.Topology.CompactOpen
import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced.CycleExtract

/-!
# Explicit Homotopy Lifting for `HomotopyFiber` and General-Pair Prism Cycle Identity

Provides:
1. Explicit Hurewicz-fibration homotopy lifting `liftHomotopy` and top-face simplex lift
   `liftTopSimplex` for `HomotopyFiber k b₀ → B` with exact `s = 0`, `s = 1`, face-compatibility,
   and fiber-preservation properties.
2. The mod-2 prism cocycle invariance theorem `prism_cycle_eval_eq` for a general pair `(E, F)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact

open Classical CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreReduced

/-! ### Clamping to `[0, 1]` and explicit path-fibration homotopy lifting -/

/-- Clamp a real number into `unitInterval = [0, 1]`. -/
def clamp01 (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma continuous_clamp01 : Continuous clamp01 :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

lemma clamp01_of_mem (u : unitInterval) : clamp01 (u : ℝ) = u := by
  apply Subtype.ext
  change max 0 (min 1 (u : ℝ)) = (u : ℝ)
  rw [min_eq_right u.2.2, max_eq_right u.2.1]

lemma clamp01_zero : clamp01 0 = 0 := by
  apply Subtype.ext
  change max (0 : ℝ) (min 1 0) = 0
  norm_num

lemma clamp01_one : clamp01 1 = 1 := by
  apply Subtype.ext
  change max (0 : ℝ) (min 1 1) = 1
  norm_num

/-- Induced map `HomotopyFiber (k ∘ f) b₀ → HomotopyFiber k b₀` covering `f : W → B`. -/
def liftFiberMap {W B K : Type} [TopologicalSpace W] [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (f : C(W, B)) (b₀ : K) :
    C(HomotopyFiber (k.comp f) b₀, HomotopyFiber k b₀) where
  toFun p := ⟨(f p.1.1, p.1.2), p.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prod_mk
      (continuous_snd.comp continuous_subtype_val)

/-- Curried lifted path family `(s, t) ↦ γ̃(s, t) ∈ C(I, K)` obtained by concatenating the path of
`σ t` with the `k`-image of the base homotopy `H(·, t)` on `[0, s]`, reparametrized so that at
`s = 0` it equals `(σ t).1.2` literally. -/
noncomputable def liftHomotopyPath {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (b₀ : K) {j : ℕ}
    (σ : SingSimplex (HomotopyFiber k b₀) j)
    (H : C(unitInterval × StdSimplex j, B))
    (hH0 : ∀ t, H (0, t) = (σ t).1.1) :
    C(unitInterval × StdSimplex j, C(unitInterval, K)) :=
  ContinuousMap.curry
    { toFun := fun p =>
        let s : unitInterval := p.1.1
        let t : StdSimplex j := p.1.2
        let u : unitInterval := p.2
        let a : ℝ := (1 + (s : ℝ)) * (u : ℝ)
        if a ≤ 1 then (σ t).1.2 (clamp01 a)
        else k (H (clamp01 (a - 1), t))
      continuous_toFun := by
        have ha : Continuous (fun p : (unitInterval × StdSimplex j) × unitInterval =>
            (1 + (p.1.1 : ℝ)) * (p.2 : ℝ)) :=
          (continuous_const.add (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
            (continuous_subtype_val.comp continuous_snd)
        have h1 : Continuous (fun p : (unitInterval × StdSimplex j) × unitInterval =>
            (σ p.1.2).1.2 (clamp01 ((1 + (p.1.1 : ℝ)) * (p.2 : ℝ)))) :=
          ContinuousEval.continuous_eval.comp
            (((continuous_snd.comp (continuous_subtype_val.comp
              (σ.continuous.comp (continuous_snd.comp continuous_fst))))).prod_mk
              (continuous_clamp01.comp ha))
        have h2 : Continuous (fun p : (unitInterval × StdSimplex j) × unitInterval =>
            k (H (clamp01 ((1 + (p.1.1 : ℝ)) * (p.2 : ℝ) - 1), p.1.2))) :=
          k.continuous.comp (H.continuous.comp
            ((continuous_clamp01.comp (ha.sub continuous_const)).prod_mk
              (continuous_snd.comp continuous_fst)))
        refine Continuous.if_le h1 h2 ha continuous_const ?_
        intro p hp
        simp only [hp, sub_self, clamp01_one, clamp01_zero]
        rw [(σ p.1.2).2.2, hH0 p.1.2] }

private lemma liftHomotopyPath_eval_zero {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (b₀ : K) {j : ℕ}
    (σ : SingSimplex (HomotopyFiber k b₀) j)
    (H : C(unitInterval × StdSimplex j, B))
    (hH0 : ∀ t, H (0, t) = (σ t).1.1) (st : unitInterval × StdSimplex j) :
    liftHomotopyPath k b₀ σ H hH0 st 0 = b₀ := by
  change (if (1 + (st.1 : ℝ)) * (0 : ℝ) ≤ 1 then
      (σ st.2).1.2 (clamp01 ((1 + (st.1 : ℝ)) * (0 : ℝ)))
    else k (H (clamp01 ((1 + (st.1 : ℝ)) * (0 : ℝ) - 1), st.2))) = b₀
  have hle : (1 + (st.1 : ℝ)) * (0 : ℝ) ≤ 1 := by norm_num
  rw [if_pos hle, mul_zero, clamp01_zero]
  exact (σ st.2).2.1

private lemma liftHomotopyPath_eval_one {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (b₀ : K) {j : ℕ}
    (σ : SingSimplex (HomotopyFiber k b₀) j)
    (H : C(unitInterval × StdSimplex j, B))
    (hH0 : ∀ t, H (0, t) = (σ t).1.1) (st : unitInterval × StdSimplex j) :
    liftHomotopyPath k b₀ σ H hH0 st 1 = k (H st) := by
  change (if (1 + (st.1 : ℝ)) * (1 : ℝ) ≤ 1 then
      (σ st.2).1.2 (clamp01 ((1 + (st.1 : ℝ)) * (1 : ℝ)))
    else k (H (clamp01 ((1 + (st.1 : ℝ)) * (1 : ℝ) - 1), st.2))) = k (H st)
  by_cases hle : (1 + (st.1 : ℝ)) * (1 : ℝ) ≤ 1
  · have hs0 : (st.1 : ℝ) = 0 := by linarith [st.1.2.1]
    have hs0' : st.1 = 0 := Subtype.ext hs0
    rw [if_pos hle, hs0]
    have h1 : clamp01 ((1 + (0 : ℝ)) * 1) = 1 := by norm_num [clamp01_one]
    rw [h1, (σ st.2).2.2, ← hH0 st.2, ← hs0']
  · rw [if_neg hle]
    have hsub : (1 + (st.1 : ℝ)) * (1 : ℝ) - 1 = (st.1 : ℝ) := by ring
    rw [hsub, clamp01_of_mem st.1]

/-- Explicit Hurewicz homotopy lift `H̃ : I × Δ^j → HomotopyFiber k b₀` of a base homotopy
`H : I × Δ^j → B` starting at `p ∘ σ`. -/
noncomputable def liftHomotopy {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (b₀ : K) {j : ℕ}
    (σ : SingSimplex (HomotopyFiber k b₀) j)
    (H : C(unitInterval × StdSimplex j, B))
    (hH0 : ∀ t, H (0, t) = (σ t).1.1) :
    C(unitInterval × StdSimplex j, HomotopyFiber k b₀) where
  toFun st :=
    ⟨(H st, liftHomotopyPath k b₀ σ H hH0 st),
      ⟨liftHomotopyPath_eval_zero k b₀ σ H hH0 st,
       liftHomotopyPath_eval_one k b₀ σ H hH0 st⟩⟩
  continuous_toFun :=
    (H.continuous.prod_mk (liftHomotopyPath k b₀ σ H hH0).continuous).subtype_mk
      (fun st => ⟨liftHomotopyPath_eval_zero k b₀ σ H hH0 st,
        liftHomotopyPath_eval_one k b₀ σ H hH0 st⟩)

lemma liftHomotopy_zero {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (b₀ : K) {j : ℕ}
    (σ : SingSimplex (HomotopyFiber k b₀) j)
    (H : C(unitInterval × StdSimplex j, B))
    (hH0 : ∀ t, H (0, t) = (σ t).1.1) (t : StdSimplex j) :
    liftHomotopy k b₀ σ H hH0 (0, t) = σ t := by
  apply Subtype.ext
  apply Prod.ext
  · exact hH0 t
  · ext u
    change (if (1 + (0 : ℝ)) * (u : ℝ) ≤ 1 then
        (σ t).1.2 (clamp01 ((1 + (0 : ℝ)) * (u : ℝ)))
      else k (H (clamp01 ((1 + (0 : ℝ)) * (u : ℝ) - 1), t))) = (σ t).1.2 u
    have hle : (1 + (0 : ℝ)) * (u : ℝ) ≤ 1 := by linarith [u.2.2]
    rw [if_pos hle]
    have hu : (1 + (0 : ℝ)) * (u : ℝ) = (u : ℝ) := by ring
    rw [hu, clamp01_of_mem u]

/-- Top-face lifted simplex `α̃(σ) : Δ^j → HomotopyFiber (k ∘ f) b₀` corresponding to `s = 1`. -/
noncomputable def liftTopSimplex {W B K : Type}
    [TopologicalSpace W] [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (f : C(W, B)) (b₀ : K) {j : ℕ}
    (σ : SingSimplex (HomotopyFiber k b₀) j)
    (α : SingSimplex W j)
    (H : C(unitInterval × StdSimplex j, B))
    (hH0 : ∀ t, H (0, t) = (σ t).1.1)
    (hH1 : ∀ t, H (1, t) = f (α t)) :
    SingSimplex (HomotopyFiber (k.comp f) b₀) j where
  toFun t :=
    ⟨(α t, liftHomotopyPath k b₀ σ H hH0 (1, t)),
      ⟨liftHomotopyPath_eval_zero k b₀ σ H hH0 (1, t), by
        change liftHomotopyPath k b₀ σ H hH0 (1, t) 1 = k (f (α t))
        rw [← hH1 t]
        exact liftHomotopyPath_eval_one k b₀ σ H hH0 (1, t)⟩⟩
  continuous_toFun :=
    (α.continuous.prod_mk
      ((liftHomotopyPath k b₀ σ H hH0).continuous.comp
        (continuous_const.prod_mk continuous_id))).subtype_mk
      (fun t => ⟨liftHomotopyPath_eval_zero k b₀ σ H hH0 (1, t), by
        change liftHomotopyPath k b₀ σ H hH0 (1, t) 1 = k (f (α t))
        rw [← hH1 t]
        exact liftHomotopyPath_eval_one k b₀ σ H hH0 (1, t)⟩)

lemma liftHomotopy_one {W B K : Type}
    [TopologicalSpace W] [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (f : C(W, B)) (b₀ : K) {j : ℕ}
    (σ : SingSimplex (HomotopyFiber k b₀) j)
    (α : SingSimplex W j)
    (H : C(unitInterval × StdSimplex j, B))
    (hH0 : ∀ t, H (0, t) = (σ t).1.1)
    (hH1 : ∀ t, H (1, t) = f (α t)) (t : StdSimplex j) :
    liftHomotopy k b₀ σ H hH0 (1, t) =
      liftFiberMap k f b₀ (liftTopSimplex k f b₀ σ α H hH0 hH1 t) := by
  apply Subtype.ext
  apply Prod.ext
  · exact hH1 t
  · rfl

lemma liftHomotopy_face {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (b₀ : K) {j : ℕ}
    (σ : SingSimplex (HomotopyFiber k b₀) (j + 1))
    (H : C(unitInterval × StdSimplex (j + 1), B))
    (H_face : C(unitInterval × StdSimplex j, B))
    (i : Fin (j + 2))
    (hH0 : ∀ t, H (0, t) = (σ t).1.1)
    (hH0_face : ∀ t, H_face (0, t) = (σ (faceMap i t)).1.1)
    (hcompat : ∀ (s : unitInterval) (t : StdSimplex j),
      H (s, faceMap i t) = H_face (s, t))
    (s : unitInterval) (t : StdSimplex j) :
    liftHomotopy k b₀ σ H hH0 (s, faceMap i t) =
      liftHomotopy k b₀ (σ.comp (faceMap i)) H_face hH0_face (s, t) := by
  apply Subtype.ext
  apply Prod.ext
  · exact hcompat s t
  · ext u
    change (if (1 + (s : ℝ)) * (u : ℝ) ≤ 1 then
        (σ (faceMap i t)).1.2 (clamp01 ((1 + (s : ℝ)) * (u : ℝ)))
      else k (H (clamp01 ((1 + (s : ℝ)) * (u : ℝ) - 1), faceMap i t))) =
      (if (1 + (s : ℝ)) * (u : ℝ) ≤ 1 then
        (σ (faceMap i t)).1.2 (clamp01 ((1 + (s : ℝ)) * (u : ℝ)))
      else k (H_face (clamp01 ((1 + (s : ℝ)) * (u : ℝ) - 1), t)))
    split_ifs
    · rfl
    · rw [hcompat]

lemma liftTopSimplex_face {W B K : Type}
    [TopologicalSpace W] [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (f : C(W, B)) (b₀ : K) {j : ℕ}
    (σ : SingSimplex (HomotopyFiber k b₀) (j + 1))
    (α : SingSimplex W (j + 1))
    (α_face : SingSimplex W j)
    (H : C(unitInterval × StdSimplex (j + 1), B))
    (H_face : C(unitInterval × StdSimplex j, B))
    (i : Fin (j + 2))
    (hH0 : ∀ t, H (0, t) = (σ t).1.1)
    (hH1 : ∀ t, H (1, t) = f (α t))
    (hH0_face : ∀ t, H_face (0, t) = (σ (faceMap i t)).1.1)
    (hH1_face : ∀ t, H_face (1, t) = f (α_face t))
    (hα_compat : α.comp (faceMap i) = α_face)
    (hH_compat : ∀ (s : unitInterval) (t : StdSimplex j),
      H (s, faceMap i t) = H_face (s, t)) :
    (liftTopSimplex k f b₀ σ α H hH0 hH1).comp (faceMap i) =
      liftTopSimplex k f b₀ (σ.comp (faceMap i)) α_face H_face hH0_face hH1_face := by
  ext t
  apply Subtype.ext
  apply Prod.ext
  · change α (faceMap i t) = α_face t
    exact congrFun (congrArg DFunLike.coe hα_compat) t
  · change liftHomotopyPath k b₀ σ H hH0 (1, faceMap i t) =
      liftHomotopyPath k b₀ (σ.comp (faceMap i)) H_face hH0_face (1, t)
    have h := congrArg (fun p => p.1.2)
      (liftHomotopy_face k b₀ σ H H_face i hH0 hH0_face hH_compat 1 t)
    exact h

/-! ### Mod-2 prism cocycle identity for a general pair `(E, F)` -/

private noncomputable def degenMapP {n : ℕ} (k : Fin (n + 1)) :
    C(StdSimplex (n + 1), StdSimplex n) :=
  SimplexCategory.toTop.map (SimplexCategory.σ k)

private noncomputable def prismTimeP {n : ℕ} (k : Fin (n + 1)) :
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

private noncomputable def prismMapP {n : ℕ} (k : Fin (n + 1)) :
    C(StdSimplex (n + 1), unitInterval × StdSimplex n) :=
  ContinuousMap.prodMk (prismTimeP k) (degenMapP k)

private lemma faceMap_coord_sumP {n : ℕ} (i : Fin (n + 2)) (P : Fin (n + 2) → Prop)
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

private lemma succAbove_val_eqP {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 1)) :
    (i.succAbove a : ℕ) = if a.1 < i.1 then a.1 else a.1 + 1 := by
  by_cases h : a.1 < i.1
  · rw [Fin.succAbove_of_castSucc_lt i a h, if_pos h]; rfl
  · rw [Fin.succAbove_of_le_castSucc i a (Nat.le_of_not_lt h), if_neg h]; rfl

private lemma prismTimeP_face_zero (n : ℕ) :
    (prismTimeP (0 : Fin (n + 1))).comp (faceMap (0 : Fin (n + 2))) =
      ContinuousMap.const (StdSimplex n) (1 : unitInterval) := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => 0 < j.1), ((faceMap 0 t).1 j : ℝ)) = 1
  rw [faceMap_coord_sumP]
  have hall : Finset.univ.filter (fun a : Fin (n + 1) => 0 < ((0 : Fin (n + 2)).succAbove a).1) =
      Finset.univ := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, succAbove_val_eqP,
      Fin.val_zero]; split_ifs; all_goals omega
  rw [hall]; exact_mod_cast t.2

private lemma prismTimeP_face_last (n : ℕ) :
    (prismTimeP (Fin.last n)).comp (faceMap (Fin.last (n + 1))) =
      ContinuousMap.const (StdSimplex n) (0 : unitInterval) := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => n < j.1),
      ((faceMap (Fin.last (n + 1)) t).1 j : ℝ)) = 0
  rw [faceMap_coord_sumP]
  have hempty :
      Finset.univ.filter (fun a : Fin (n + 1) => n < ((Fin.last (n + 1)).succAbove a).1) = ∅ := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false,
      succAbove_val_eqP, Fin.val_last]; have ha := a.isLt; split_ifs <;> omega
  rw [hempty, Finset.sum_empty]

private lemma prismTimeP_face_eq_succ {n : ℕ} (k : Fin (n + 1)) :
    (prismTimeP k.castSucc).comp (faceMap k.succ.castSucc) =
      (prismTimeP k.succ).comp (faceMap k.succ.castSucc) := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.castSucc.1 < j.1),
      ((faceMap k.succ.castSucc t).1 j : ℝ)) =
    ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.succ.1 < j.1),
      ((faceMap k.succ.castSucc t).1 j : ℝ)
  rw [faceMap_coord_sumP, faceMap_coord_sumP]; congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, succAbove_val_eqP,
    Fin.coe_castSucc, Fin.val_succ]; split_ifs <;> omega

private lemma prismTimeP_face_lt {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)} (hik : i.1 < k.1) :
    (prismTimeP k).comp (faceMap i) =
      prismTimeP (k.pred (by intro h0; rw [h0] at hik; simp at hik)) := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.1 < j.1), ((faceMap i t).1 j : ℝ)) =
    ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 2) => (k.pred _).1 < a.1), (t.1 a : ℝ)
  rw [faceMap_coord_sumP]; congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, succAbove_val_eqP, Fin.coe_pred]
  split_ifs <;> omega

private lemma prismTimeP_face_gt {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)} (hki : k.1 + 1 < i.1) :
    (prismTimeP k).comp (faceMap i) = prismTimeP ⟨k.1, by omega⟩ := by
  ext t
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) => k.1 < j.1), ((faceMap i t).1 j : ℝ)) =
    ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 2) => k.1 < a.1), (t.1 a : ℝ)
  rw [faceMap_coord_sumP]; congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, succAbove_val_eqP]
  split_ifs <;> omega

private lemma degenMapP_face_self {n : ℕ} (k : Fin (n + 1)) :
    (degenMapP k).comp (faceMap k.castSucc) = ContinuousMap.id (StdSimplex n) := by
  change SimplexCategory.toTop.map (SimplexCategory.δ k.castSucc) ≫
      SimplexCategory.toTop.map (SimplexCategory.σ k) = 𝟙 _
  rw [← Functor.map_comp, SimplexCategory.δ_comp_σ_self]; exact SimplexCategory.toTop.map_id _

private lemma degenMapP_face_succ {n : ℕ} (k : Fin (n + 1)) :
    (degenMapP k).comp (faceMap k.succ) = ContinuousMap.id (StdSimplex n) := by
  change SimplexCategory.toTop.map (SimplexCategory.δ k.succ) ≫
      SimplexCategory.toTop.map (SimplexCategory.σ k) = 𝟙 _
  rw [← Functor.map_comp, SimplexCategory.δ_comp_σ_succ]; exact SimplexCategory.toTop.map_id _

private lemma degenMapP_face_lt {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)} (hik : i.1 < k.1) :
    (degenMapP k).comp (faceMap i) =
      (faceMap ⟨i.1, by omega⟩).comp
        (degenMapP (k.pred (by intro h0; rw [h0] at hik; simp at hik))) := by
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

private lemma degenMapP_face_gt {n : ℕ} {i : Fin (n + 3)} {k : Fin (n + 2)} (hki : k.1 + 1 < i.1) :
    (degenMapP k).comp (faceMap i) =
      (faceMap (i.pred (by intro h0; rw [h0] at hki; simp at hki))).comp
        (degenMapP ⟨k.1, by omega⟩) := by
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

private lemma prism_cocycle_singleP {E : Type} [TopologicalSpace E] (r : ℕ)
    (φ : SingCochain E (r + 1)) (hφ : coboundary E (r + 1) φ = 0)
    (H : C(unitInterval × StdSimplex (r + 1), E))
    (H_face : Fin (r + 2) → C(unitInterval × StdSimplex r, E))
    (hface : ∀ (j : Fin (r + 2)) (s : unitInterval) (t : StdSimplex r),
      H (s, faceMap j t) = H_face j (s, t)) :
    φ (H.comp (ContinuousMap.prodMk (ContinuousMap.const _ 1) (ContinuousMap.id _))) +
    φ (H.comp (ContinuousMap.prodMk (ContinuousMap.const _ 0) (ContinuousMap.id _))) =
      ∑ j : Fin (r + 2), ∑ l : Fin (r + 1), φ ((H_face j).comp (prismMapP l)) := by
  let P : Fin (r + 2) → Fin (r + 3) → ZMod 2 :=
    fun k i => φ ((H.comp (prismMapP k)).comp (faceMap i))
  have hsum_zero : ∑ k : Fin (r + 2), ∑ i : Fin (r + 3), P k i = 0 := by
    apply Finset.sum_eq_zero; intro k _
    exact congrFun hφ (H.comp (prismMapP k))
  have hsplit : ∀ k : Fin (r + 2),
      ∑ i : Fin (r + 3), P k i =
        P k k.castSucc + P k k.succ +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (r + 3) => i.1 < k.1), P k i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (r + 3) => k.1 + 1 < i.1), P k i) := by
    intro k
    have hpart : ∀ i : Fin (r + 3),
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
  have hdiag : (∑ k : Fin (r + 2), P k k.castSucc) + (∑ k : Fin (r + 2), P k k.succ) =
      P 0 0 + P (Fin.last (r + 1)) (Fin.last (r + 2)) := by
    have hpair : ∀ k : Fin (r + 1), P k.succ k.succ.castSucc = P k.castSucc k.castSucc.succ := by
      intro k
      dsimp [P]; congr 1; ext t
      have ht := congrFun (congrArg DFunLike.coe (prismTimeP_face_eq_succ k)) t
      have hd1 := congrFun (congrArg DFunLike.coe (degenMapP_face_self k.succ)) t
      have hd2 := congrFun (congrArg DFunLike.coe (degenMapP_face_succ k.castSucc)) t
      simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply] at ht hd1 hd2
      change H (prismTimeP k.succ (faceMap k.succ.castSucc t),
          degenMapP k.succ (faceMap k.succ.castSucc t)) =
        H (prismTimeP k.castSucc (faceMap k.castSucc.succ t),
          degenMapP k.castSucc (faceMap k.castSucc.succ t))
      have heq_f : k.castSucc.succ = k.succ.castSucc := by ext; simp
      rw [heq_f, ← ht, hd1, ← heq_f, hd2]
    have hcancel : (∑ k : Fin (r + 1), P k.succ k.succ.castSucc) +
        (∑ k : Fin (r + 1), P k.castSucc k.castSucc.succ) = 0 := by
      simp_rw [hpair]; exact CharTwo.add_self_eq_zero _
    have hlast : (Fin.last (r + 1)).succ = Fin.last (r + 2) := by ext; simp
    have hzero : (0 : Fin (r + 2)).castSucc = (0 : Fin (r + 3)) := by ext; simp
    have h1 : (∑ k : Fin (r + 2), P k k.castSucc) =
        P 0 0 + ∑ k : Fin (r + 1), P k.succ k.succ.castSucc := by
      rw [Fin.sum_univ_succ, hzero]
    have h2 : (∑ k : Fin (r + 2), P k k.succ) =
        (∑ k : Fin (r + 1), P k.castSucc k.castSucc.succ) +
        P (Fin.last (r + 1)) (Fin.last (r + 2)) := by
      rw [Fin.sum_univ_castSucc, hlast]
    rw [h1, h2]
    calc P 0 0 + ∑ k : Fin (r + 1), P k.succ k.succ.castSucc +
          ((∑ k : Fin (r + 1), P k.castSucc k.castSucc.succ) + P (Fin.last (r + 1)) (Fin.last (r + 2)))
        = P 0 0 + P (Fin.last (r + 1)) (Fin.last (r + 2)) +
          ((∑ k : Fin (r + 1), P k.succ k.succ.castSucc) +
            ∑ k : Fin (r + 1), P k.castSucc k.castSucc.succ) := by ring
      _ = P 0 0 + P (Fin.last (r + 1)) (Fin.last (r + 2)) := by rw [hcancel, add_zero]
  have htop : P 0 0 =
      φ (H.comp (ContinuousMap.prodMk (ContinuousMap.const _ 1) (ContinuousMap.id _))) := by
    dsimp [P]; congr 1; ext t
    have ht := congrFun (congrArg DFunLike.coe (prismTimeP_face_zero (r + 1))) t
    have hd := congrFun (congrArg DFunLike.coe (degenMapP_face_self (0 : Fin (r + 2)))) t
    simp only [ContinuousMap.comp_apply, ContinuousMap.const_apply, ContinuousMap.id_apply] at ht hd
    change H (prismTimeP 0 (faceMap 0 t), degenMapP 0 (faceMap 0 t)) = H (1, t)
    have h0eq : (0 : Fin (r + 3)) = (0 : Fin (r + 2)).castSucc := by ext; rfl
    rw [h0eq, hd, ← h0eq, ht]
  have hbot : P (Fin.last (r + 1)) (Fin.last (r + 2)) =
      φ (H.comp (ContinuousMap.prodMk (ContinuousMap.const _ 0) (ContinuousMap.id _))) := by
    dsimp [P]; congr 1; ext t
    have ht := congrFun (congrArg DFunLike.coe (prismTimeP_face_last (r + 1))) t
    have hd := congrFun (congrArg DFunLike.coe (degenMapP_face_succ (Fin.last (r + 1)))) t
    simp only [ContinuousMap.comp_apply, ContinuousMap.const_apply, ContinuousMap.id_apply] at ht hd
    change H (prismTimeP (Fin.last (r + 1)) (faceMap (Fin.last (r + 2)) t),
        degenMapP (Fin.last (r + 1)) (faceMap (Fin.last (r + 2)) t)) = H (0, t)
    have hleq : Fin.last (r + 2) = (Fin.last (r + 1)).succ := by ext; simp
    rw [hleq, hd, ← hleq, ht]
  have hside :
      (∑ k : Fin (r + 2), ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 3) => i.1 < k.1), P k i) +
      (∑ k : Fin (r + 2), ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 3) => k.1 + 1 < i.1), P k i) =
      ∑ j : Fin (r + 2), ∑ l : Fin (r + 1), φ ((H_face j).comp (prismMapP l)) := by
    have hlt_eq :
        (∑ k : Fin (r + 2), ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 3) => i.1 < k.1), P k i) =
        ∑ l : Fin (r + 1), ∑ j : Fin (r + 2),
          if j.1 ≤ l.1 then φ ((H_face j).comp (prismMapP l)) else 0 := by
      simp_rw [Finset.sum_filter]
      rw [Fin.sum_univ_succ]
      have h0 : (∑ i : Fin (r + 3), if i.1 < (0 : Fin (r + 2)).1 then P 0 i else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _; simp
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Fin.sum_univ_castSucc]
      have hlast : (if (Fin.last (r + 2)).1 < l.succ.1 then P l.succ (Fin.last (r + 2)) else 0) = 0 := by
        have : ¬ ((Fin.last (r + 2)).1 < l.succ.1) := by simp only [Fin.val_last, Fin.val_succ]; omega
        rw [if_neg this]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjl : j.1 ≤ l.1
      · have hik : j.castSucc.1 < l.succ.1 := by simp only [Fin.coe_castSucc, Fin.val_succ]; omega
        rw [if_pos hik, if_pos hjl]
        dsimp [P]; congr 1; ext t
        have ht := congrFun (congrArg DFunLike.coe (prismTimeP_face_lt hik)) t
        have hd := congrFun (congrArg DFunLike.coe (degenMapP_face_lt hik)) t
        simp only [ContinuousMap.comp_apply] at ht hd
        change H (prismTimeP l.succ (faceMap j.castSucc t), degenMapP l.succ (faceMap j.castSucc t)) =
          H_face j (prismTimeP l t, degenMapP l t)
        have hlpred : l.succ.pred (Fin.succ_ne_zero l) = l := Fin.pred_succ l
        have hj' : (⟨j.castSucc.1, by omega⟩ : Fin (r + 2)) = j := Fin.ext rfl
        rw [ht, hd, hlpred, hj']
        exact hface j (prismTimeP l t) (degenMapP l t)
      · have hik : ¬ (j.castSucc.1 < l.succ.1) := by simp only [Fin.coe_castSucc, Fin.val_succ]; omega
        rw [if_neg hik, if_neg hjl]
    have hgt_eq :
        (∑ k : Fin (r + 2), ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 3) => k.1 + 1 < i.1), P k i) =
        ∑ l : Fin (r + 1), ∑ j : Fin (r + 2),
          if ¬ (j.1 ≤ l.1) then φ ((H_face j).comp (prismMapP l)) else 0 := by
      simp_rw [Finset.sum_filter]
      rw [Fin.sum_univ_castSucc]
      have hlast : (∑ i : Fin (r + 3), if (Fin.last (r + 1)).1 + 1 < i.1 then P (Fin.last (r + 1)) i else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        have : ¬ ((Fin.last (r + 1)).1 + 1 < i.1) := by simp only [Fin.val_last]; omega
        rw [if_neg this]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Fin.sum_univ_succ]
      have h0 : (if l.castSucc.1 + 1 < (0 : Fin (r + 3)).1 then P l.castSucc 0 else 0) = 0 := by simp
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjl : j.1 ≤ l.1
      · have hki : ¬ (l.castSucc.1 + 1 < j.succ.1) := by simp only [Fin.coe_castSucc, Fin.val_succ]; omega
        rw [if_neg hki, if_neg (not_not.mpr hjl)]
      · have hki : l.castSucc.1 + 1 < j.succ.1 := by simp only [Fin.coe_castSucc, Fin.val_succ]; omega
        rw [if_pos hki, if_pos hjl]
        dsimp [P]; congr 1; ext t
        have ht := congrFun (congrArg DFunLike.coe (prismTimeP_face_gt hki)) t
        have hd := congrFun (congrArg DFunLike.coe (degenMapP_face_gt hki)) t
        simp only [ContinuousMap.comp_apply] at ht hd
        change H (prismTimeP l.castSucc (faceMap j.succ t), degenMapP l.castSucc (faceMap j.succ t)) =
          H_face j (prismTimeP l t, degenMapP l t)
        have hjpred : j.succ.pred (Fin.succ_ne_zero j) = j := Fin.pred_succ j
        have hl' : (⟨l.castSucc.1, by omega⟩ : Fin (r + 1)) = l := Fin.ext rfl
        rw [ht, hd, hjpred, hl']
        exact hface j (prismTimeP l t) (degenMapP l t)
    rw [hlt_eq, hgt_eq, ← Finset.sum_add_distrib]
    have hcomb : (∑ l : Fin (r + 1),
        ((∑ j : Fin (r + 2), if j.1 ≤ l.1 then φ ((H_face j).comp (prismMapP l)) else 0) +
         ∑ j : Fin (r + 2), if ¬ (j.1 ≤ l.1) then φ ((H_face j).comp (prismMapP l)) else 0)) =
        ∑ l : Fin (r + 1), ∑ j : Fin (r + 2), φ ((H_face j).comp (prismMapP l)) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjl : j.1 ≤ l.1 <;> simp [hjl]
    rw [hcomb, Finset.sum_comm]
  rw [hdiag, htop, hbot, add_assoc, hside] at hsum_zero
  have hchar2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  exact hchar2 _ _ hsum_zero

/-- Any face-functional vanishing on `F`-simplices sums to `0` over the boundary faces of a
relative mod-2 cycle `S` in `(E, F)`. -/
lemma sum_faces_eq_zero_of_isRelMod2Cycle {E : Type} [TopologicalSpace E] (F : Set E) {r : ℕ}
    (S : Finset (SingSimplex E (r + 1))) (hS : IsRelMod2Cycle F S)
    (G : SingSimplex E r → ZMod 2)
    (hG : ∀ τ : SingSimplex E r, Set.range τ ⊆ F → G τ = 0) :
    (∑ σ ∈ S, ∑ j : Fin (r + 2), G (σ.comp (faceMap j))) = 0 := by
  let T : Finset (SingSimplex E r) :=
    (S ×ˢ (Finset.univ : Finset (Fin (r + 2)))).image (fun p => p.1.comp (faceMap p.2))
  have hgroup : (∑ σ ∈ S, ∑ j : Fin (r + 2), G (σ.comp (faceMap j))) =
      ∑ τ ∈ T, (∑ σ ∈ S, ∑ j : Fin (r + 2), if σ.comp (faceMap j) = τ then (1 : ZMod 2) else 0) * G τ := by
    have h1 : (∑ σ ∈ S, ∑ j : Fin (r + 2), G (σ.comp (faceMap j))) =
        ∑ σ ∈ S, ∑ j : Fin (r + 2), ∑ τ ∈ T,
          (if σ.comp (faceMap j) = τ then (1 : ZMod 2) else 0) * G τ := by
      refine Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl fun j _ => ?_
      have hmem : σ.comp (faceMap j) ∈ T :=
        Finset.mem_image.mpr ⟨(σ, j), Finset.mem_product.mpr ⟨hσ, Finset.mem_univ j⟩, rfl⟩
      rw [Finset.sum_eq_single (σ.comp (faceMap j))]
      · simp
      · intro τ _ hne; simp [Ne.symm hne]
      · intro hnm; exact absurd hmem hnm
    rw [h1]
    trans (∑ σ ∈ S, ∑ τ ∈ T, ∑ j : Fin (r + 2),
        (if σ.comp (faceMap j) = τ then (1 : ZMod 2) else 0) * G τ)
    · refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_mul]
  rw [hgroup]
  apply Finset.sum_eq_zero; intro τ _
  by_cases hτ : Set.range τ ⊆ F
  · rw [hG τ hτ, mul_zero]
  · rw [hS τ hτ, zero_mul]

/-- Mod-2 prism cocycle invariance for a general pair `(E, F)`: if `S` is a relative mod-2 cycle
in `(E, F)` and `H_σ : I × Δ^{r+1} → E` are face-compatible homotopies from `σ` to `g ∘ α_σ`
whose `F`-face homotopies remain inside `F`, then every relative cocycle `φ` on `(E, F)` has
the same sum on `g ∘ α_σ` as on `σ`. -/
theorem prism_cycle_eval_eq {E E' : Type} [TopologicalSpace E] [TopologicalSpace E']
    (F : Set E) (g : C(E', E)) (r : ℕ)
    (S : Finset (SingSimplex E (r + 1))) (hS : IsRelMod2Cycle F S)
    (α : SingSimplex E (r + 1) → SingSimplex E' (r + 1))
    (H : SingSimplex E (r + 1) → C(unitInterval × StdSimplex (r + 1), E))
    (H_face : SingSimplex E r → C(unitInterval × StdSimplex r, E))
    (hH0 : ∀ σ ∈ S, ∀ t, H σ (0, t) = σ t)
    (hH1 : ∀ σ ∈ S, ∀ t, H σ (1, t) = g (α σ t))
    (hH_compat : ∀ σ ∈ S, ∀ (j : Fin (r + 2)) (s : unitInterval) (t : StdSimplex r),
      H σ (s, faceMap j t) = H_face (σ.comp (faceMap j)) (s, t))
    (hH_rel : ∀ τ : SingSimplex E r, Set.range τ ⊆ F → ∀ s t, H_face τ (s, t) ∈ F)
    (φ : LinearMap.ker (relCoboundary E F (r + 1))) :
    (∑ σ ∈ S, φ.1.1 (g.comp (α σ))) = ∑ σ ∈ S, φ.1.1 σ := by
  have hcob_zero : coboundary E (r + 1) φ.1.1 = 0 := congrArg Subtype.val φ.2
  have hdiff : (∑ σ ∈ S, (φ.1.1 (g.comp (α σ)) + φ.1.1 σ)) = 0 := by
    have hterm : ∀ σ ∈ S,
        φ.1.1 (g.comp (α σ)) + φ.1.1 σ =
          ∑ j : Fin (r + 2), ∑ l : Fin (r + 1),
            φ.1.1 ((H_face (σ.comp (faceMap j))).comp (prismMapP l)) := by
      intro σ hσ
      have hsingle := prism_cocycle_singleP r φ.1.1 hcob_zero (H σ)
        (fun j => H_face (σ.comp (faceMap j))) (hH_compat σ hσ)
      have h1 : (H σ).comp (ContinuousMap.prodMk (ContinuousMap.const _ 1) (ContinuousMap.id _)) =
          g.comp (α σ) := by ext t; exact hH1 σ hσ t
      have h0 : (H σ).comp (ContinuousMap.prodMk (ContinuousMap.const _ 0) (ContinuousMap.id _)) =
          σ := by ext t; exact hH0 σ hσ t
      rw [h1, h0] at hsingle
      exact hsingle
    rw [Finset.sum_congr rfl hterm]
    exact sum_faces_eq_zero_of_isRelMod2Cycle F S hS
      (fun τ => ∑ l : Fin (r + 1), φ.1.1 ((H_face τ).comp (prismMapP l)))
      (fun τ hτ => by
        apply Finset.sum_eq_zero; intro l _
        apply φ.1.2
        rintro _ ⟨t, rfl⟩
        exact hH_rel τ hτ _ _)
  rw [Finset.sum_add_distrib] at hdiff
  have hchar2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  exact hchar2 _ _ hdiff

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact
