import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
import HopfInvariantOne.Impl.Cohomology.Excision.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.CharP.Two

/-!
# Eilenberg–Zilber Shuffle Product and Cup-Product Pairing

Defines `(p, q)`-shuffles, the bilinear Eilenberg–Zilber shuffle map
`ezShuffle p q : SingChain X p →ₗ SingChain Y q →ₗ SingChain (X × Y) (p + q)`,
and evaluates normalized Alexander–Whitney cross-products `fst^* φ ⌣ snd^* ψ` on
`ezShuffle p q c d`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Impl.Cohomology.Excision

attribute [local instance] Classical.propDecidable

/-! ### Shuffle indices and simplex projections -/

/-- Number of steps `< m` in `π` with label `c`. -/
def shIdx {N : ℕ} (π : Fin N → Bool) (c : Bool) (m : Fin (N + 1)) : ℕ :=
  (Finset.univ.filter (fun k : Fin N => k.1 < m.1 ∧ π k = c)).card

/-- `π : Fin (p + q) → Bool` is a `(p, q)`-shuffle if it has exactly `p` `false` steps. -/
def IsShuf (p q : ℕ) (π : Fin (p + q) → Bool) : Prop :=
  (Finset.univ.filter (fun k : Fin (p + q) => π k = false)).card = p

lemma shIdx_le_total {N : ℕ} (π : Fin N → Bool) (c : Bool) (m : Fin (N + 1)) :
    shIdx π c m ≤ (Finset.univ.filter (fun k : Fin N => π k = c)).card :=
  Finset.card_le_card (fun _ hk => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.2)

lemma shIdx_mono {N : ℕ} (π : Fin N → Bool) (c : Bool) {m₁ m₂ : Fin (N + 1)} (h : m₁ ≤ m₂) :
    shIdx π c m₁ ≤ shIdx π c m₂ :=
  Finset.card_le_card (fun _ hk => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨lt_of_lt_of_le hk.1 h, hk.2⟩)

lemma shIdx_zero {N : ℕ} (π : Fin N → Bool) (c : Bool) : shIdx π c 0 = 0 := by
  simp [shIdx]

lemma shIdx_last {N : ℕ} (π : Fin N → Bool) (c : Bool) :
    shIdx π c (Fin.last N) = (Finset.univ.filter (fun k : Fin N => π k = c)).card := by
  simp [shIdx]

lemma shIdx_succ {N : ℕ} (π : Fin N → Bool) (c : Bool) (k : Fin N) :
    shIdx π c k.succ = shIdx π c k.castSucc + if π k = c then 1 else 0 := by
  unfold shIdx
  by_cases hc : π k = c
  · rw [if_pos hc]
    have hset : Finset.univ.filter (fun j : Fin N => j.1 < k.succ.1 ∧ π j = c) =
        insert k (Finset.univ.filter (fun j : Fin N => j.1 < k.castSucc.1 ∧ π j = c)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.coe_castSucc]
      constructor
      · intro ⟨hj, hπ⟩
        by_cases hjk : j.1 = k.1
        · left; exact Fin.ext hjk
        · right; exact ⟨by omega, hπ⟩
      · rintro (rfl | ⟨hj, hπ⟩)
        · exact ⟨Nat.lt_succ_self _, hc⟩
        · exact ⟨by omega, hπ⟩
    rw [hset, Finset.card_insert_of_not_mem]
    simp
  · rw [if_neg hc, add_zero]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.coe_castSucc]
    constructor
    · intro ⟨hj, hπ⟩
      refine ⟨?_, hπ⟩
      have hne : j ≠ k := fun h => hc (h ▸ hπ)
      have : j.1 ≠ k.1 := fun h => hne (Fin.ext h)
      omega
    · intro ⟨hj, hπ⟩; exact ⟨by omega, hπ⟩

lemma isShuf_true_card {p q : ℕ} {π : Fin (p + q) → Bool} (hπ : IsShuf p q π) :
    (Finset.univ.filter (fun k : Fin (p + q) => π k = true)).card = q := by
  have hpart := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Fin (p + q)))) (p := fun k => π k = false)
  have hneg : Finset.univ.filter (fun k : Fin (p + q) => ¬ π k = false) =
      Finset.univ.filter (fun k : Fin (p + q) => π k = true) := by
    ext k; simp
  rw [hneg, hπ, Finset.card_univ, Fintype.card_fin] at hpart
  omega

/-- First simplex projection `[p + q] → [p]` of a `(p, q)`-shuffle `π`. -/
def proj0 {p q : ℕ} (π : Fin (p + q) → Bool) (hπ : IsShuf p q π) :
    SimplexCategory.mk (p + q) ⟶ SimplexCategory.mk p :=
  SimplexCategory.mkHom
    ⟨fun m => ⟨shIdx π false m, by have := shIdx_le_total π false m; rw [hπ] at this; omega⟩,
     fun _ _ h => shIdx_mono π false h⟩

/-- Second simplex projection `[p + q] → [q]` of a `(p, q)`-shuffle `π`. -/
def proj1 {p q : ℕ} (π : Fin (p + q) → Bool) (hπ : IsShuf p q π) :
    SimplexCategory.mk (p + q) ⟶ SimplexCategory.mk q :=
  SimplexCategory.mkHom
    ⟨fun m => ⟨shIdx π true m, by
        have := shIdx_le_total π true m; rw [isShuf_true_card hπ] at this; omega⟩,
     fun _ _ h => shIdx_mono π true h⟩

/-- The singular `(p + q)`-simplex in `X × Y` associated to `(σ, τ, π)`. -/
noncomputable def shufSimplex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q : ℕ} (σ : SingSimplex X p) (τ : SingSimplex Y q)
    (π : Fin (p + q) → Bool) (hπ : IsShuf p q π) : SingSimplex (X × Y) (p + q) :=
  (σ.comp (SimplexCategory.toTop.map (proj0 π hπ))).prodMk
    (τ.comp (SimplexCategory.toTop.map (proj1 π hπ)))

/-- All `(p, q)`-shuffles as a subtype. -/
abbrev Shuf (p q : ℕ) := { π : Fin (p + q) → Bool // IsShuf p q π }

/-- Eilenberg–Zilber shuffle product on singular simplices. -/
noncomputable def ezSimplex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (σ : SingSimplex X p) (τ : SingSimplex Y q) : SingChain (X × Y) (p + q) :=
  ∑ π : Shuf p q, Finsupp.single (shufSimplex σ τ π.1 π.2) (1 : ZMod 2)

/-- Bilinear Eilenberg–Zilber shuffle product on mod 2 singular chains. -/
noncomputable def ezShuffle {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) : SingChain X p →ₗ[ZMod 2] SingChain Y q →ₗ[ZMod 2] SingChain (X × Y) (p + q) :=
  Finsupp.linearCombination (ZMod 2) (fun σ =>
    Finsupp.linearCombination (ZMod 2) (fun τ => ezSimplex p q σ τ))

@[simp]
lemma ezShuffle_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (σ : SingSimplex X p) (τ : SingSimplex Y q) :
    ezShuffle p q (Finsupp.single σ 1) (Finsupp.single τ 1) = ezSimplex p q σ τ := by
  simp [ezShuffle]

/-! ### Cochain–chain pairing -/

/-- Canonical evaluation pairing `C^n(X; ℤ₂) × C_n(X; ℤ₂) → ℤ₂`. -/
noncomputable def evalChain {X : Type} [TopologicalSpace X] {n : ℕ}
    (φ : SingCochain X n) : SingChain X n →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) φ

@[simp]
lemma evalChain_single {X : Type} [TopologicalSpace X] {n : ℕ}
    (φ : SingCochain X n) (σ : SingSimplex X n) (r : ZMod 2) :
    evalChain φ (Finsupp.single σ r) = r * φ σ := by
  simp [evalChain]

lemma evalChain_add_left {X : Type} [TopologicalSpace X] {n : ℕ}
    (φ ψ : SingCochain X n) (c : SingChain X n) :
    evalChain (φ + ψ) c = evalChain φ c + evalChain ψ c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂]; ring
  | hsingle σ r => simp [mul_add]

lemma evalChain_coboundary {X : Type} [TopologicalSpace X] {n : ℕ}
    (φ : SingCochain X n) (c : SingChain X (n + 1)) :
    evalChain (coboundary X n φ) c = evalChain φ (boundary X n c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, map_smul]
      congr 1
      simp [boundary_single, map_sum, coboundary]

/-! ### Evaluation of normalized cross-products on `ezShuffle` -/

/-- The canonical `(p, q)`-shuffle (`false` for `< p`, `true` for `≥ p`). -/
def canonShuf (p q : ℕ) : Shuf p q :=
  ⟨fun k => decide (p ≤ k.1), by
    unfold IsShuf
    have hset : Finset.univ.filter (fun k : Fin (p + q) => decide (p ≤ k.1) = false) =
        Finset.univ.filter (fun k : Fin (p + q) => k.1 < p) := by
      ext k; simp
    rw [hset]
    trans (Finset.univ : Finset (Fin p)).card
    · refine Finset.card_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin p)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.2], Fin.ext rfl⟩
    · simp⟩

private lemma shIdx_canon_false (p q : ℕ) (m : Fin (p + 1)) :
    shIdx (canonShuf p q).1 false ⟨m.1, by omega⟩ = m.1 := by
  unfold shIdx canonShuf
  have hset : Finset.univ.filter (fun k : Fin (p + q) => k.1 < m.1 ∧ decide (p ≤ k.1) = false) =
      Finset.univ.filter (fun k : Fin (p + q) => k.1 < m.1) := by
    ext k; simp; omega
  rw [hset]
  trans (Finset.univ : Finset (Fin m.1)).card
  · refine Finset.card_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.2], Fin.ext rfl⟩
  · simp

private lemma shIdx_canon_true (p q : ℕ) (m : Fin (q + 1)) :
    shIdx (canonShuf p q).1 true ⟨p + m.1, by omega⟩ = m.1 := by
  unfold shIdx canonShuf
  have hset : Finset.univ.filter (fun k : Fin (p + q) => k.1 < p + m.1 ∧ decide (p ≤ k.1) = true) =
      Finset.univ.filter (fun k : Fin (p + q) => p ≤ k.1 ∧ k.1 < p + m.1) := by
    ext k; simp [and_comm]
  rw [hset]
  trans (Finset.univ : Finset (Fin m.1)).card
  · refine Finset.card_bij (fun k hk => ⟨k.1 - p, by have := (Finset.mem_filter.mp hk).2; omega⟩)
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 := (Finset.mem_filter.mp hk₁).2
      have h2 := (Finset.mem_filter.mp hk₂).2
      have hv := congrArg Fin.val h; simp at hv; exact Fin.ext (by omega)
    · intro j _
      exact ⟨⟨p + j.1, by omega⟩, by simp [j.2], Fin.ext (by simp)⟩
  · simp

private lemma isDegenerate_of_front_ne_canon {X : Type} [TopologicalSpace X] {p q : ℕ}
    (σ : SingSimplex X p) (π : Shuf p q) (hne : π ≠ canonShuf p q) :
    IsDegenerate (singSimpSet X)
      (σ.comp (SimplexCategory.toTop.map (frontSimplexHom p q ≫ proj0 π.1 π.2))) := by
  have hlt : shIdx π.1 false ⟨p, by omega⟩ < p := by
    by_contra hge
    push_neg at hge
    have hle : shIdx π.1 false ⟨p, by omega⟩ ≤ p := by
      have := shIdx_le_total π.1 false ⟨p, by omega⟩; rw [π.2] at this; exact this
    have heq : shIdx π.1 false ⟨p, by omega⟩ = p := le_antisymm hle hge
    have hfalse_lt : ∀ k : Fin (p + q), k.1 < p → π.1 k = false := by
      have hsub : Finset.univ.filter (fun k : Fin (p + q) => k.1 < p ∧ π.1 k = false) ⊆
          Finset.univ.filter (fun k : Fin (p + q) => k.1 < p) := fun _ hk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.1
      have hcard_lt : (Finset.univ.filter (fun k : Fin (p + q) => k.1 < p)).card = p := by
        trans (Finset.univ : Finset (Fin p)).card
        · refine Finset.card_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.2], Fin.ext rfl⟩
        · simp
      have heqset := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_lt]; exact heq.ge)
      intro k hk
      have : k ∈ Finset.univ.filter (fun k : Fin (p + q) => k.1 < p ∧ π.1 k = false) := by
        rw [heqset]; simp [hk]
      exact (Finset.mem_filter.mp this).2.2
    have htrue_ge : ∀ k : Fin (p + q), p ≤ k.1 → π.1 k = true := by
      have hsub : Finset.univ.filter (fun k : Fin (p + q) => k.1 < p ∧ π.1 k = false) ⊆
          Finset.univ.filter (fun k : Fin (p + q) => π.1 k = false) := fun _ hk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.2
      have heqset := Finset.eq_of_subset_of_card_le hsub (by rw [π.2]; exact heq.ge)
      intro k hk
      cases hpk : π.1 k with
      | true => rfl
      | false =>
        have : k ∈ Finset.univ.filter (fun k : Fin (p + q) => k.1 < p ∧ π.1 k = false) := by
          rw [heqset]; simp [hpk]
        have := (Finset.mem_filter.mp this).2.1; omega
    apply hne; apply Subtype.ext; funext k
    by_cases hk : p ≤ k.1
    · simp [canonShuf, hk, htrue_ge k hk]
    · simp [canonShuf, hk, hfalse_lt k (by omega)]
  let d := shIdx π.1 false ⟨p, by omega⟩
  let α : SimplexCategory.mk p ⟶ SimplexCategory.mk d :=
    SimplexCategory.mkHom
      ⟨fun i => ⟨shIdx π.1 false ⟨i.1, by omega⟩, by
          have := shIdx_mono π.1 false (show (⟨i.1, by omega⟩ : Fin (p + q + 1)) ≤ ⟨p, by omega⟩
            from Fin.le_def.mpr (by simp; omega))
          omega⟩,
       fun _ _ h => shIdx_mono π.1 false (Fin.le_def.mpr (by simpa using h))⟩
  let ι : SimplexCategory.mk d ⟶ SimplexCategory.mk p :=
    SimplexCategory.mkHom ⟨fun i => ⟨i.1, by omega⟩, fun _ _ h => h⟩
  refine ⟨d, α, (singSimpSet X).map ι σ, hlt, ?_⟩
  rw [← (singSimpSet X).map_comp]
  have hcomp : α ≫ ι = frontSimplexHom p q ≫ proj0 π.1 π.2 := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; apply Fin.ext; rfl
  rw [hcomp]; rfl

theorem evalChain_cup_ezShuffle_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q : ℕ} (φ : NormSimpCochain (singSimpSet X) p) (ψ : NormSimpCochain (singSimpSet Y) q)
    (c : SingChain X p) (d : SingChain Y q) :
    evalChain (cupCochain p q (cochainPullback ContinuousMap.fst p φ.1)
        (cochainPullback ContinuousMap.snd q ψ.1)) (ezShuffle p q c d) =
      evalChain φ.1 c * evalChain ψ.1 d := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂, add_mul]
  | hsingle σ r =>
    induction d using Finsupp.induction_linear with
    | h0 => simp
    | hadd d₁ d₂ h₁ h₂ => simp [h₁, h₂, mul_add]
    | hsingle τ s =>
      have hr : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      have hs : Finsupp.single τ s = s • Finsupp.single τ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      simp only [hr, hs, map_smul, LinearMap.smul_apply, ezShuffle_single]
      suffices h1 :
          evalChain (cupCochain p q (cochainPullback ContinuousMap.fst p φ.1)
              (cochainPullback ContinuousMap.snd q ψ.1)) (ezSimplex p q σ τ) = φ.1 σ * ψ.1 τ by
        simp [h1]; ring
      unfold ezSimplex
      rw [map_sum]
      rw [Finset.sum_eq_single (canonShuf p q)]
      · simp only [evalChain_single, one_mul, cupCochain, cochainPullback, LinearMap.coe_mk,
          AddHom.coe_mk, shufSimplex]
        have h0 : ContinuousMap.fst.comp
            (((σ.comp (SimplexCategory.toTop.map (proj0 (canonShuf p q).1 (canonShuf p q).2))).prodMk
              (τ.comp (SimplexCategory.toTop.map (proj1 (canonShuf p q).1 (canonShuf p q).2)))).comp
              (frontFaceMap p q)) = σ := by
          have hid : frontSimplexHom p q ≫ proj0 (canonShuf p q).1 (canonShuf p q).2 =
              𝟙 (SimplexCategory.mk p) := by
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; apply Fin.ext
            exact shIdx_canon_false p q i
          ext t
          change σ ((SimplexCategory.toTop.map (proj0 (canonShuf p q).1 (canonShuf p q).2))
            ((SimplexCategory.toTop.map (frontSimplexHom p q)) t)) = σ t
          have hcomp : (SimplexCategory.toTop.map (proj0 (canonShuf p q).1 (canonShuf p q).2))
              ((SimplexCategory.toTop.map (frontSimplexHom p q)) t) =
              (SimplexCategory.toTop.map (frontSimplexHom p q ≫
                proj0 (canonShuf p q).1 (canonShuf p q).2)) t := by
            rw [SimplexCategory.toTop.map_comp]; rfl
          rw [hcomp, hid, SimplexCategory.toTop.map_id]; rfl
        have h1 : ContinuousMap.snd.comp
            (((σ.comp (SimplexCategory.toTop.map (proj0 (canonShuf p q).1 (canonShuf p q).2))).prodMk
              (τ.comp (SimplexCategory.toTop.map (proj1 (canonShuf p q).1 (canonShuf p q).2)))).comp
              (backFaceMap p q)) = τ := by
          have hid : backSimplexHom p q ≫ proj1 (canonShuf p q).1 (canonShuf p q).2 =
              𝟙 (SimplexCategory.mk q) := by
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; apply Fin.ext
            exact shIdx_canon_true p q i
          ext t
          change τ ((SimplexCategory.toTop.map (proj1 (canonShuf p q).1 (canonShuf p q).2))
            ((SimplexCategory.toTop.map (backSimplexHom p q)) t)) = τ t
          have hcomp : (SimplexCategory.toTop.map (proj1 (canonShuf p q).1 (canonShuf p q).2))
              ((SimplexCategory.toTop.map (backSimplexHom p q)) t) =
              (SimplexCategory.toTop.map (backSimplexHom p q ≫
                proj1 (canonShuf p q).1 (canonShuf p q).2)) t := by
            rw [SimplexCategory.toTop.map_comp]; rfl
          rw [hcomp, hid, SimplexCategory.toTop.map_id]; rfl
        rw [h0, h1]
      · intro π _ hne
        simp only [evalChain_single, one_mul, cupCochain, cochainPullback, LinearMap.coe_mk,
          AddHom.coe_mk, shufSimplex]
        have hf : ContinuousMap.fst.comp
            (((σ.comp (SimplexCategory.toTop.map (proj0 π.1 π.2))).prodMk
              (τ.comp (SimplexCategory.toTop.map (proj1 π.1 π.2)))).comp
              (frontFaceMap p q)) =
            σ.comp (SimplexCategory.toTop.map (frontSimplexHom p q ≫ proj0 π.1 π.2)) := by
          ext t
          change σ ((SimplexCategory.toTop.map (proj0 π.1 π.2))
            ((SimplexCategory.toTop.map (frontSimplexHom p q)) t)) =
            σ ((SimplexCategory.toTop.map (frontSimplexHom p q ≫ proj0 π.1 π.2)) t)
          rw [SimplexCategory.toTop.map_comp]; rfl
        rw [hf, φ.2 _ (isDegenerate_of_front_ne_canon σ π hne), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h

theorem evalChain_cup_ezShuffle_zero_of_lt {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q p₁ q₁ : ℕ} (hsum : p₁ + q₁ = p + q) (hlt : q < q₁)
    (φ₁ : SingCochain X p₁) (ψ₁ : NormSimpCochain (singSimpSet Y) q₁)
    (c : SingChain X p) (d : SingChain Y q) :
    evalChain (cochainCast hsum (cupCochain p₁ q₁ (cochainPullback ContinuousMap.fst p₁ φ₁)
        (cochainPullback ContinuousMap.snd q₁ ψ₁.1))) (ezShuffle p q c d) = 0 := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | hsingle σ r =>
    induction d using Finsupp.induction_linear with
    | h0 => simp
    | hadd d₁ d₂ h₁ h₂ => simp [h₁, h₂]
    | hsingle τ s =>
      have hr : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      have hs : Finsupp.single τ s = s • Finsupp.single τ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      simp only [hr, hs, map_smul, LinearMap.smul_apply, ezShuffle_single]
      suffices h1 : evalChain (cochainCast hsum (cupCochain p₁ q₁
          (cochainPullback ContinuousMap.fst p₁ φ₁) (cochainPullback ContinuousMap.snd q₁ ψ₁.1)))
          (ezSimplex p q σ τ) = 0 by simp [h1]
      unfold ezSimplex
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro π _
      simp only [evalChain_single, one_mul, cochainCast_apply, cupCochain, cochainPullback,
        LinearMap.coe_mk, AddHom.coe_mk, shufSimplex]
      let α : SimplexCategory.mk q₁ ⟶ SimplexCategory.mk q :=
        backSimplexHom p₁ q₁ ≫ eqToHom (congrArg SimplexCategory.mk hsum) ≫ proj1 π.1 π.2
      have hdeg : IsDegenerate (singSimpSet Y) ((singSimpSet Y).map α τ) :=
        ⟨q, α, τ, hlt, rfl⟩
      have hback : ContinuousMap.snd.comp
          ((((σ.comp (SimplexCategory.toTop.map (proj0 π.1 π.2))).prodMk
            (τ.comp (SimplexCategory.toTop.map (proj1 π.1 π.2)))).comp
            (SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hsum)))).comp
            (backFaceMap p₁ q₁)) = (singSimpSet Y).map α τ := by
        ext t
        change τ ((SimplexCategory.toTop.map (proj1 π.1 π.2))
          ((SimplexCategory.toTop.map (eqToHom (congrArg SimplexCategory.mk hsum)))
            ((SimplexCategory.toTop.map (backSimplexHom p₁ q₁)) t))) =
          τ ((SimplexCategory.toTop.map α) t)
        simp only [α, SimplexCategory.toTop.map_comp]; rfl
      rw [hback, ψ₁.2 _ hdeg, mul_zero]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1
