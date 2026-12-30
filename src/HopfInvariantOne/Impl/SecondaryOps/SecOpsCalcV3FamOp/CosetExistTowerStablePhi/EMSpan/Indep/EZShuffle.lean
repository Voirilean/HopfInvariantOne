import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.CyclePairing

/-!
# Mod 2 Eilenberg–Zilber Shuffle Map

Defines `(p, q)`-shuffles, their simplicial projections `shufHomX` and `shufHomY`,
and the mod 2 Eilenberg–Zilber shuffle map `ezShuffle p q : C_p(X; ℤ₂) →ₗ C_q(Y; ℤ₂) →ₗ C_{p+q}(X × Y; ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZShuffle

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.CyclePairing

/-- A `(p, q)`-shuffle is a boolean word of length `p + q` with `p` entries equal to `false`
(horizontal steps) and `q` entries equal to `true` (vertical steps). -/
abbrev Shuffle (p q : ℕ) : Type :=
  { π : Fin (p + q) → Bool // (Finset.univ.filter (fun i => π i = false)).card = p }

/-- Number of steps of color `c` strictly before vertex `t`. -/
def shufCount {n : ℕ} (π : Fin n → Bool) (c : Bool) (t : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => i.1 < t.1 ∧ π i = c)).card

lemma shufCount_mono {n : ℕ} (π : Fin n → Bool) (c : Bool) {s t : Fin (n + 1)} (hst : s ≤ t) :
    shufCount π c s ≤ shufCount π c t := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨lt_of_lt_of_le hi.1 hst, hi.2⟩

lemma shufCount_le_card {n : ℕ} (π : Fin n → Bool) (c : Bool) (t : Fin (n + 1)) :
    shufCount π c t ≤ (Finset.univ.filter (fun i : Fin n => π i = c)).card := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.2

lemma shufCount_false_add_true {n : ℕ} (π : Fin n → Bool) (t : Fin (n + 1)) :
    shufCount π false t + shufCount π true t = t.1 := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin n => i.1 < t.1 ∧ π i = false))
      (Finset.univ.filter (fun i : Fin n => i.1 < t.1 ∧ π i = true)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    rw [h1.2] at h2
    exact Bool.false_ne_true h2.2
  rw [shufCount, shufCount, ← Finset.card_union_of_disjoint hdisj]
  have hunion :
      (Finset.univ.filter (fun i : Fin n => i.1 < t.1 ∧ π i = false)) ∪
      (Finset.univ.filter (fun i : Fin n => i.1 < t.1 ∧ π i = true)) =
      Finset.univ.filter (fun i : Fin n => i.1 < t.1) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases π i <;> simp
  rw [hunion]
  have hbij : (Finset.univ.filter (fun i : Fin n => i.1 < t.1)).card = (Finset.range t.1).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      simp [hk]
  rw [hbij, Finset.card_range]

lemma card_true_of_shuffle {p q : ℕ} (π : Shuffle p q) :
    (Finset.univ.filter (fun i : Fin (p + q) => π.1 i = true)).card = q := by
  have h := shufCount_false_add_true π.1 (Fin.last (p + q))
  have hf : shufCount π.1 false (Fin.last (p + q)) = p := by
    have h1 : shufCount π.1 false (Fin.last (p + q)) =
        (Finset.univ.filter (fun i : Fin (p + q) => π.1 i = false)).card := by
      unfold shufCount; congr 1; ext i; simp [i.2]
    exact h1.trans π.2
  have ht : shufCount π.1 true (Fin.last (p + q)) =
      (Finset.univ.filter (fun i : Fin (p + q) => π.1 i = true)).card := by
    unfold shufCount; congr 1; ext i; simp [i.2]
  rw [hf, ht] at h
  simp only [Fin.val_last] at h
  omega

lemma shufCount_succ {n : ℕ} (π : Fin n → Bool) (c : Bool) (i : Fin n) :
    shufCount π c i.succ = shufCount π c i.castSucc + (if π i = c then 1 else 0) := by
  by_cases h : π i = c
  · simp only [h, ↓reduceIte, shufCount]
    have hset :
        Finset.univ.filter (fun j : Fin n => j.1 < i.succ.1 ∧ π j = c) =
        insert i (Finset.univ.filter (fun j : Fin n => j.1 < i.castSucc.1 ∧ π j = c)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.coe_castSucc]
      constructor
      · intro ⟨hjl, hjc⟩
        by_cases hji : j = i
        · left; exact hji
        · right; exact ⟨by have : j.1 ≠ i.1 := fun heq => hji (Fin.ext heq); omega, hjc⟩
      · rintro (rfl | ⟨hjl, hjc⟩)
        · exact ⟨Nat.lt_succ_self _, h⟩
        · exact ⟨Nat.lt_succ_of_lt hjl, hjc⟩
    rw [hset, Finset.card_insert_of_not_mem]
    simp
  · simp only [h, ↓reduceIte, add_zero, shufCount]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.coe_castSucc]
    constructor
    · intro ⟨hjl, hjc⟩
      have hne : j ≠ i := fun hji => h (hji ▸ hjc)
      have hne' : j.1 ≠ i.1 := fun heq => hne (Fin.ext heq)
      exact ⟨by omega, hjc⟩
    · intro ⟨hjl, hjc⟩
      exact ⟨Nat.lt_succ_of_lt hjl, hjc⟩

/-- Simplicial projection `[p + q] → [p]` associated to a `(p, q)`-shuffle. -/
def shufHomX {p q : ℕ} (π : Shuffle p q) : SimplexCategory.mk (p + q) ⟶ SimplexCategory.mk p :=
  SimplexCategory.mkHom
    ⟨fun t => ⟨shufCount π.1 false t,
        Nat.lt_succ_of_le (le_trans (shufCount_le_card π.1 false t) (le_of_eq π.2))⟩,
     fun _ _ h => shufCount_mono π.1 false h⟩

/-- Simplicial projection `[p + q] → [q]` associated to a `(p, q)`-shuffle. -/
def shufHomY {p q : ℕ} (π : Shuffle p q) : SimplexCategory.mk (p + q) ⟶ SimplexCategory.mk q :=
  SimplexCategory.mkHom
    ⟨fun t => ⟨shufCount π.1 true t,
        Nat.lt_succ_of_le (le_trans (shufCount_le_card π.1 true t) (le_of_eq (card_true_of_shuffle π)))⟩,
     fun _ _ h => shufCount_mono π.1 true h⟩

/-- The `(p + q)`-simplex `(σ ∘ shufHomX π, τ ∘ shufHomY π)` in `X × Y`. -/
noncomputable def shufSimplex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q : ℕ} (π : Shuffle p q) (σ : SingSimplex X p) (τ : SingSimplex Y q) :
    SingSimplex (X × Y) (p + q) :=
  (σ.comp (SimplexCategory.toTop.map (shufHomX π))).prodMk
    (τ.comp (SimplexCategory.toTop.map (shufHomY π)))

/-- Mod 2 Eilenberg–Zilber shuffle map `C_p(X) ⊗ C_q(Y) → C_{p+q}(X × Y)`. -/
noncomputable def ezShuffle {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) : SingChain X p →ₗ[ZMod 2] SingChain Y q →ₗ[ZMod 2] SingChain (X × Y) (p + q) :=
  Finsupp.lsum (ZMod 2) fun σ =>
    { toFun := fun r => r • Finsupp.lsum (ZMod 2) fun τ =>
        LinearMap.smulRight (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)
          (∑ π : Shuffle p q, Finsupp.single (shufSimplex π σ τ) (1 : ZMod 2))
      map_add' := fun r₁ r₂ => by simp [add_smul]
      map_smul' := fun s r => by simp [mul_smul] }

lemma ezShuffle_single_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (σ : SingSimplex X p) (τ : SingSimplex Y q) :
    ezShuffle p q (Finsupp.single σ 1) (Finsupp.single τ 1) =
      ∑ π : Shuffle p q, Finsupp.single (shufSimplex π σ τ) (1 : ZMod 2) := by
  simp [ezShuffle]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZShuffle
