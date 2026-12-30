import HopfInvariantOne.Impl.SteenrodSquares.Adem.ShuffleMaps
import HopfInvariantOne.Impl.Cohomology.Excision.Defs

/-!
# Combinatorics of 2-Way Shuffles for the Eilenberg–Zilber Map

Defines `shuffleProj1`, `shuffleProj2`, `shuffleSimplex`, `ezShuffle`, adjacent swaps `swapAdj`,
step deletion/insertion `delStep`/`insStep`, and face/swap predicates with index formulas.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.ShuffleComb

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.Excision
open HopfInvariantOne.Impl.SteenrodSquares.Adem

/-- Monotonicity of `shuffle2Idx`. -/
lemma shuffle2Idx_mono {n : ℕ} (π : Fin n → Bool) (c : Bool) {m₁ m₂ : Fin (n + 1)}
    (h : m₁ ≤ m₂) : shuffle2Idx π c m₁ ≤ shuffle2Idx π c m₂ := by
  unfold shuffle2Idx
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact ⟨lt_of_lt_of_le hk.1 h, hk.2⟩

/-- First projection `[p + q] ⟶ [p]` associated to a `(p, q)`-shuffle `π`. -/
def shuffleProj1 (p q : ℕ) (π : Fin (p + q) → Bool) (hπ : IsShuffle2 p q π) :
    SimplexCategory.mk (p + q) ⟶ SimplexCategory.mk p :=
  SimplexCategory.mkHom
    ⟨fun m => ⟨shuffle2Idx π false m, by
        have hle := shuffle2Idx_le π false m
        rw [hπ.1] at hle; omega⟩,
     fun _ _ h => shuffle2Idx_mono π false h⟩

/-- Second projection `[p + q] ⟶ [q]` associated to a `(p, q)`-shuffle `π`. -/
def shuffleProj2 (p q : ℕ) (π : Fin (p + q) → Bool) (hπ : IsShuffle2 p q π) :
    SimplexCategory.mk (p + q) ⟶ SimplexCategory.mk q :=
  SimplexCategory.mkHom
    ⟨fun m => ⟨shuffle2Idx π true m, by
        have hle := shuffle2Idx_le π true m
        rw [hπ.2] at hle; omega⟩,
     fun _ _ h => shuffle2Idx_mono π true h⟩

/-- The `(p + q)`-simplex in `X × Y` associated to `(σ, τ)` and a `(p, q)`-shuffle `π`. -/
noncomputable def shuffleSimplex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (σ : SingSimplex X p) (τ : SingSimplex Y q)
    (π : Fin (p + q) → Bool) (hπ : IsShuffle2 p q π) : SingSimplex (X × Y) (p + q) :=
  ContinuousMap.prodMk
    (σ.comp (SimplexCategory.toTop.map (shuffleProj1 p q π hπ)))
    (τ.comp (SimplexCategory.toTop.map (shuffleProj2 p q π hπ)))

/-- Bilinear Eilenberg–Zilber shuffle product on mod 2 singular chains. -/
noncomputable def ezShuffle {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (p q : ℕ) :
    SingChain X p →ₗ[ZMod 2] SingChain Y q →ₗ[ZMod 2] SingChain (X × Y) (p + q) :=
  Finsupp.linearCombination (ZMod 2) (fun σ : SingSimplex X p =>
    Finsupp.linearCombination (ZMod 2) (fun τ : SingSimplex Y q =>
      ∑ π : { π : Fin (p + q) → Bool // IsShuffle2 p q π },
        Finsupp.single (shuffleSimplex p q σ τ π.1 π.2) (1 : ZMod 2)))

@[simp]
lemma ezShuffle_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (p q : ℕ)
    (σ : SingSimplex X p) (τ : SingSimplex Y q) :
    ezShuffle p q (Finsupp.single σ 1) (Finsupp.single τ 1) =
      ∑ π : { π : Fin (p + q) → Bool // IsShuffle2 p q π },
        Finsupp.single (shuffleSimplex p q σ τ π.1 π.2) (1 : ZMod 2) := by
  simp [ezShuffle]

/-- Swap adjacent entries `k` and `k + 1` in a Boolean sequence of length `N`. -/
def swapAdj {N : ℕ} (π : Fin N → Bool) (k : ℕ) (hk : k + 1 < N) : Fin N → Bool :=
  fun j =>
    if j.1 = k then π ⟨k + 1, hk⟩
    else if j.1 = k + 1 then π ⟨k, by omega⟩
    else π j

lemma swapAdj_invol {N : ℕ} (π : Fin N → Bool) (k : ℕ) (hk : k + 1 < N) :
    swapAdj (swapAdj π k hk) k hk = π := by
  funext j
  unfold swapAdj
  by_cases h1 : j.1 = k
  · simp [h1]
    exact congrArg π (Fin.ext h1.symm)
  · by_cases h2 : j.1 = k + 1
    · have hne : k + 1 ≠ k := by omega
      simp [h1, h2, hne]
      exact congrArg π (Fin.ext h2.symm)
    · simp [h1, h2]

lemma swapAdj_isShuffle2 {p q : ℕ} {π : Fin (p + q) → Bool} (hπ : IsShuffle2 p q π)
    (k : ℕ) (hk : k + 1 < p + q) : IsShuffle2 p q (swapAdj π k hk) := by
  let e : Equiv.Perm (Fin (p + q)) := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩
  have hcomp : ∀ j : Fin (p + q), swapAdj π k hk j = π (e j) := by
    intro j
    simp only [e, swapAdj]
    by_cases h1 : j = ⟨k, by omega⟩
    · subst h1; simp
    · by_cases h2 : j = ⟨k + 1, hk⟩
      · subst h2; simp [Fin.ext_iff]
      · have h1' : j.1 ≠ k := fun h => h1 (Fin.ext h)
        have h2' : j.1 ≠ k + 1 := fun h => h2 (Fin.ext h)
        rw [if_neg h1', if_neg h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hcard_eq : ∀ c : Bool,
      (Finset.univ.filter (fun j : Fin (p + q) => swapAdj π k hk j = c)).card =
      (Finset.univ.filter (fun j : Fin (p + q) => π j = c)).card := by
    intro c
    refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
    · intro j hj; simpa [hcomp] using hj
    · intro j₁ _ j₂ _ h; exact e.injective h
    · intro j hj; refine ⟨e.symm j, ?_, by simp⟩; simpa [hcomp] using hj
  exact ⟨(hcard_eq false).trans hπ.1, (hcard_eq true).trans hπ.2⟩

lemma shuffle2Idx_swapAdj_ne {N : ℕ} (π : Fin N → Bool) (k : ℕ) (hk : k + 1 < N)
    (c : Bool) (m : Fin (N + 1)) (hm : m.1 ≠ k + 1) :
    shuffle2Idx (swapAdj π k hk) c m = shuffle2Idx π c m := by
  unfold shuffle2Idx
  let a : Fin N := ⟨k, by omega⟩
  let b : Fin N := ⟨k + 1, hk⟩
  let e : Equiv.Perm (Fin N) := Equiv.swap a b
  have hcomp : ∀ j : Fin N, swapAdj π k hk j = π (e j) := by
    intro j
    simp only [e, swapAdj]
    by_cases h1 : j = a
    · rw [h1]; simp [a, b]
    · by_cases h2 : j = b
      · rw [h2]; simp [a, b, Fin.ext_iff]
      · have h1' : j.1 ≠ k := fun h => h1 (Fin.ext h)
        have h2' : j.1 ≠ k + 1 := fun h => h2 (Fin.ext h)
        rw [if_neg h1', if_neg h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
  have he_lt : ∀ j : Fin N, j.1 < m.1 → (e j).1 < m.1 := by
    intro j hj
    by_cases h1 : j = a
    · rw [h1]; simp only [e, Equiv.swap_apply_left]; rw [h1] at hj; dsimp [a, b] at hj ⊢; omega
    · by_cases h2 : j = b
      · rw [h2]; simp only [e, Equiv.swap_apply_right]; rw [h2] at hj; dsimp [a, b] at hj ⊢; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hj
  refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨he_lt j hj.1, by rw [← hcomp j]; exact hj.2⟩
  · intro j₁ _ j₂ _ h; exact e.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨e.symm j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcomp, Equiv.apply_symm_apply]
    have hsym : e.symm j = e j := by simp [e]
    rw [hsym]
    exact ⟨he_lt j hj.1, hj.2⟩

/-- Delete entry `pos` from a length-`(M + 1)` Boolean sequence. -/
def delStep {M : ℕ} (π : Fin (M + 1) → Bool) (pos : Fin (M + 1)) : Fin M → Bool :=
  fun j => π (pos.succAbove j)

/-- Insert color `c` at position `pos` into a length-`M` Boolean sequence. -/
def insStep {M : ℕ} (π' : Fin M → Bool) (pos : Fin (M + 1)) (c : Bool) : Fin (M + 1) → Bool :=
  fun j =>
    if h : j = pos then c
    else π' (if hlt : j.1 < pos.1 then ⟨j.1, by omega⟩ else ⟨j.1 - 1, by omega⟩)

lemma delStep_insStep {M : ℕ} (π' : Fin M → Bool) (pos : Fin (M + 1)) (c : Bool) :
    delStep (insStep π' pos c) pos = π' := by
  funext j
  simp only [delStep, insStep]
  have hne : pos.succAbove j ≠ pos := Fin.succAbove_ne pos j
  rw [dif_neg hne]
  by_cases hlt : j.1 < pos.1
  · have hval : (pos.succAbove j).1 = j.1 := by
      rw [Fin.succAbove_of_castSucc_lt pos j hlt]; rfl
    have hlt' : (pos.succAbove j).1 < pos.1 := by omega
    rw [dif_pos hlt']
    exact congrArg π' (Fin.ext hval)
  · have hge : pos ≤ j.castSucc := Nat.le_of_not_lt hlt
    have hval : (pos.succAbove j).1 = j.1 + 1 := by
      rw [Fin.succAbove_of_le_castSucc pos j hge]; simp
    have hnotlt : ¬ (pos.succAbove j).1 < pos.1 := by omega
    rw [dif_neg hnotlt]
    exact congrArg π' (Fin.ext (by simp [hval]))

lemma insStep_delStep {M : ℕ} (π : Fin (M + 1) → Bool) (pos : Fin (M + 1)) :
    insStep (delStep π pos) pos (π pos) = π := by
  funext j
  simp only [insStep, delStep]
  by_cases h : j = pos
  · rw [dif_pos h, h]
  · rw [dif_neg h]
    by_cases hlt : j.1 < pos.1
    · rw [dif_pos hlt]
      congr 1
      have h' : (⟨j.1, by omega⟩ : Fin M).castSucc < pos := hlt
      rw [Fin.succAbove_of_castSucc_lt pos _ h']
      exact Fin.ext rfl
    · rw [dif_neg hlt]
      congr 1
      have hne : j.1 ≠ pos.1 := fun heq => h (Fin.ext heq)
      have h' : pos ≤ (⟨j.1 - 1, by omega⟩ : Fin M).castSucc := by
        show pos.1 ≤ j.1 - 1; omega
      rw [Fin.succAbove_of_le_castSucc pos _ h']
      exact Fin.ext (by simp; omega)

lemma card_filter_delStep {M : ℕ} (π : Fin (M + 1) → Bool) (pos : Fin (M + 1)) (c : Bool) :
    (Finset.univ.filter (fun j : Fin M => delStep π pos j = c)).card +
      (if π pos = c then 1 else 0) =
    (Finset.univ.filter (fun j : Fin (M + 1) => π j = c)).card := by
  have hbij : (Finset.univ.filter (fun j : Fin M => delStep π pos j = c)).card =
      ((Finset.univ.filter (fun j : Fin (M + 1) => π j = c)).erase pos).card := by
    refine Finset.card_bij (fun j _ => pos.succAbove j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, delStep] at hj
      exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne pos j, by simp [hj]⟩
    · intro j₁ _ j₂ _ h; exact Fin.succAbove_right_injective h
    · intro j hj
      rcases Finset.mem_erase.mp hj with ⟨hne, hmem⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨k, by simp [delStep, hmem], rfl⟩
  rw [hbij]
  by_cases hc : π pos = c
  · rw [if_pos hc, Finset.card_erase_add_one (by simp [hc])]
  · rw [if_neg hc, add_zero, Finset.erase_eq_of_not_mem (by simp [hc])]

/-- Position of the deleted step for a face index `i : Fin (M + 2)`. -/
def faceDelPos {M : ℕ} (i : Fin (M + 2)) : Fin (M + 1) :=
  if h : i.1 = M + 1 then Fin.last M else ⟨i.1, by omega⟩

/-- Predicate selecting interior/boundary faces of color `c` in `(π, i)`. -/
def IsFacePair {M : ℕ} (c : Bool) (π : Fin (M + 1) → Bool) (i : Fin (M + 2)) : Prop :=
  (i.1 = 0 ∧ π ⟨0, by omega⟩ = c) ∨
  (i.1 = M + 1 ∧ π (Fin.last M) = c) ∨
  (∃ (h0 : 0 < i.1) (hl : i.1 < M + 1),
    π ⟨i.1 - 1, by omega⟩ = c ∧ π ⟨i.1, hl⟩ = c)

instance {M : ℕ} (c : Bool) (π : Fin (M + 1) → Bool) (i : Fin (M + 2)) :
    Decidable (IsFacePair c π i) := by
  unfold IsFacePair; infer_instance

/-- Predicate selecting interior adjacent-swap faces in `(π, i)`. -/
def IsSwapPair {M : ℕ} (π : Fin (M + 1) → Bool) (i : Fin (M + 2)) : Prop :=
  ∃ (h0 : 0 < i.1) (hl : i.1 < M + 1), π ⟨i.1 - 1, by omega⟩ ≠ π ⟨i.1, hl⟩

instance {M : ℕ} (π : Fin (M + 1) → Bool) (i : Fin (M + 2)) :
    Decidable (IsSwapPair π i) := by
  unfold IsSwapPair; infer_instance

lemma facePair_pos_eq {M : ℕ} {c : Bool} {π : Fin (M + 1) → Bool} {i : Fin (M + 2)}
    (h : IsFacePair c π i) : π (faceDelPos i) = c := by
  rcases h with ⟨h0, hc⟩ | ⟨hl, hc⟩ | ⟨_, hl, _, hc⟩
  · simp only [faceDelPos, show i.1 ≠ M + 1 by omega, ↓reduceDIte]
    convert hc using 2; exact Fin.ext h0
  · simp only [faceDelPos, hl, ↓reduceDIte]; exact hc
  · simp only [faceDelPos, show i.1 ≠ M + 1 by omega, ↓reduceDIte]; exact hc

lemma shuffle2Idx_delStep_other {M : ℕ} {c c' : Bool} (hne : c' ≠ c)
    {π : Fin (M + 1) → Bool} {i : Fin (M + 2)} (hface : IsFacePair c π i) (m : Fin (M + 1)) :
    shuffle2Idx (delStep π (faceDelPos i)) c' m = shuffle2Idx π c' (i.succAbove m) := by
  have hpos : π (faceDelPos i) = c := facePair_pos_eq hface
  unfold shuffle2Idx
  refine Finset.card_bij (fun k _ => (faceDelPos i).succAbove k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, delStep] at hk ⊢
    refine ⟨?_, hk.2⟩
    by_cases hlast : i.1 = M + 1
    · have hi : i = Fin.last (M + 1) := Fin.ext hlast
      have hfp : faceDelPos i = Fin.last M := by simp [faceDelPos, hlast]
      rw [hfp, hi, Fin.succAbove_last, Fin.succAbove_last]; exact hk.1
    · have hfp : (faceDelPos i).1 = i.1 := by simp [faceDelPos, hlast]
      by_cases hkm : k.1 < i.1
      · have h1 : k.castSucc < faceDelPos i := by show k.1 < (faceDelPos i).1; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ h1]
        by_cases hmi : m.1 < i.1
        · rw [Fin.succAbove_of_castSucc_lt i m hmi]; exact hk.1
        · rw [Fin.succAbove_of_le_castSucc i m (Nat.le_of_not_lt hmi)]; simp; omega
      · have h1 : faceDelPos i ≤ k.castSucc := by show (faceDelPos i).1 ≤ k.1; omega
        rw [Fin.succAbove_of_le_castSucc _ _ h1]
        have hmi : i ≤ m.castSucc := by show i.1 ≤ m.1; omega
        rw [Fin.succAbove_of_le_castSucc i m hmi]; simp; omega
  · intro k₁ _ k₂ _ h; exact Fin.succAbove_right_injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjne : j ≠ faceDelPos i := by
      intro heq; subst heq; rw [hpos] at hj; exact hne hj.2.symm
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hjne
    refine ⟨k, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, delStep]
    refine ⟨?_, hj.2⟩
    by_cases hlast : i.1 = M + 1
    · have hi : i = Fin.last (M + 1) := Fin.ext hlast
      have hfp : faceDelPos i = Fin.last M := by simp [faceDelPos, hlast]
      rw [hfp, hi, Fin.succAbove_last, Fin.succAbove_last] at hj
      exact hj.1
    · have hfp : (faceDelPos i).1 = i.1 := by simp [faceDelPos, hlast]
      by_cases hki : k.1 < i.1
      · have h1 : k.castSucc < faceDelPos i := by show k.1 < (faceDelPos i).1; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ h1] at hj
        by_cases hmi : m.1 < i.1
        · rw [Fin.succAbove_of_castSucc_lt i m hmi] at hj; exact hj.1
        · omega
      · have h1 : faceDelPos i ≤ k.castSucc := by show (faceDelPos i).1 ≤ k.1; omega
        rw [Fin.succAbove_of_le_castSucc _ _ h1] at hj
        by_cases hmi : m.1 < i.1
        · rw [Fin.succAbove_of_castSucc_lt i m hmi] at hj; simp at hj; omega
        · rw [Fin.succAbove_of_le_castSucc i m (Nat.le_of_not_lt hmi)] at hj; simp at hj; omega

lemma shuffle2Idx_delStep_same {M : ℕ} {c : Bool}
    {π : Fin (M + 1) → Bool} {i : Fin (M + 2)} (hface : IsFacePair c π i) (m : Fin (M + 1)) :
    (if shuffle2Idx (delStep π (faceDelPos i)) c m < shuffle2Idx π c i
     then shuffle2Idx (delStep π (faceDelPos i)) c m
     else shuffle2Idx (delStep π (faceDelPos i)) c m + 1) =
    shuffle2Idx π c (i.succAbove m) := by
  have hpos : π (faceDelPos i) = c := facePair_pos_eq hface
  by_cases hmi : m.1 < i.1
  · have hsucc : i.succAbove m = m.castSucc := Fin.succAbove_of_castSucc_lt i m hmi
    have hfp_ge : m.1 ≤ (faceDelPos i).1 := by
      simp only [faceDelPos]; split_ifs <;> simp <;> omega
    have heq : shuffle2Idx (delStep π (faceDelPos i)) c m = shuffle2Idx π c m.castSucc := by
      unfold shuffle2Idx
      refine Finset.card_bij (fun k _ => (faceDelPos i).succAbove k) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, delStep] at hk ⊢
        have hlt : k.castSucc < faceDelPos i := by show k.1 < (faceDelPos i).1; omega
        have hsa : (faceDelPos i).succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt _ _ hlt
        rw [hsa] at hk ⊢
        exact ⟨hk.1, hk.2⟩
      · intro k₁ _ k₂ _ h; exact Fin.succAbove_right_injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_castSucc] at hj
        have hlt : j.1 < (faceDelPos i).1 := by omega
        have hjne : j ≠ faceDelPos i := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hjne
        have hklt : k.castSucc < faceDelPos i := by
          by_contra hge
          have h1 : faceDelPos i ≤ k.castSucc := le_of_not_lt hge
          have h1' : (faceDelPos i).1 ≤ k.1 := h1
          rw [Fin.succAbove_of_le_castSucc _ _ h1] at hlt
          simp only [Fin.val_succ] at hlt
          omega
        have hsa : (faceDelPos i).succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt _ _ hklt
        rw [hsa] at hj
        refine ⟨k, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, delStep, hsa]
        exact ⟨hj.1, hj.2⟩
    have hlt_a : shuffle2Idx π c m.castSucc < shuffle2Idx π c i := by
      rcases hface with ⟨h0, _⟩ | ⟨hl, hc⟩ | ⟨h0, hl, hc, _⟩
      · omega
      · have hle : shuffle2Idx π c m.castSucc ≤ shuffle2Idx π c (Fin.last M).castSucc :=
          shuffle2Idx_mono π c (by show m.1 ≤ M; omega)
        have hstep := shuffle2Idx_succ_eq π (Fin.last M)
        rw [hc] at hstep
        have hi_eq : i = (Fin.last M).succ := Fin.ext (by simp [hl])
        rw [hi_eq, hstep]; omega
      · have hle : shuffle2Idx π c m.castSucc ≤ shuffle2Idx π c (⟨i.1 - 1, by omega⟩ : Fin (M + 1)).castSucc :=
          shuffle2Idx_mono π c (by show m.1 ≤ i.1 - 1; omega)
        have hstep := shuffle2Idx_succ_eq π ⟨i.1 - 1, by omega⟩
        rw [hc] at hstep
        have hi_eq : i = (⟨i.1 - 1, by omega⟩ : Fin (M + 1)).succ := Fin.ext (by simp; omega)
        rw [hi_eq, hstep]; omega
    rw [hsucc, heq, if_pos hlt_a]
  · have hnotlast : i.1 ≠ M + 1 := by omega
    have hfp : faceDelPos i = ⟨i.1, by omega⟩ := by simp [faceDelPos, hnotlast]
    have hsucc : i.succAbove m = m.succ := Fin.succAbove_of_le_castSucc i m (Nat.le_of_not_lt hmi)
    have hcard : shuffle2Idx (delStep π (faceDelPos i)) c m + 1 = shuffle2Idx π c m.succ := by
      unfold shuffle2Idx
      have hmem : faceDelPos i ∈ Finset.univ.filter (fun k : Fin (M + 1) => k.1 < m.succ.1 ∧ π k = c) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, hpos, and_true]
        rw [hfp]; simp; omega
      rw [← Finset.card_erase_add_one hmem]
      congr 1
      refine Finset.card_bij (fun k _ => (faceDelPos i).succAbove k) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, delStep] at hk
        refine Finset.mem_erase.mpr ⟨Fin.succAbove_ne _ _, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, hk.2, and_true]
        by_cases hki : k.1 < i.1
        · have h1 : k.castSucc < faceDelPos i := by rw [hfp]; exact hki
          rw [Fin.succAbove_of_castSucc_lt _ _ h1]; simp; omega
        · have h1 : faceDelPos i ≤ k.castSucc := by rw [hfp]; exact Nat.le_of_not_lt hki
          rw [Fin.succAbove_of_le_castSucc _ _ h1]; simp; omega
      · intro k₁ _ k₂ _ h; exact Fin.succAbove_right_injective h
      · intro j hj
        rcases Finset.mem_erase.mp hj with ⟨hne, hmem'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hmem'
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
        refine ⟨k, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, delStep, hmem'.2, and_true]
        by_cases hki : k.1 < i.1
        · omega
        · have h1 : faceDelPos i ≤ k.castSucc := by rw [hfp]; exact Nat.le_of_not_lt hki
          rw [Fin.succAbove_of_le_castSucc _ _ h1] at hmem'; simp at hmem'; omega
    have hge_a : shuffle2Idx π c i ≤ shuffle2Idx (delStep π (faceDelPos i)) c m := by
      have hstep := shuffle2Idx_succ_eq π (faceDelPos i)
      rw [hpos] at hstep
      have hle : shuffle2Idx π c (faceDelPos i).succ ≤ shuffle2Idx π c m.succ :=
        shuffle2Idx_mono π c (by show (faceDelPos i).1 + 1 ≤ m.1 + 1; rw [hfp]; simp; omega)
      have hi_eq : (faceDelPos i).castSucc = i := Fin.ext (by rw [hfp]; rfl)
      rw [hi_eq] at hstep
      omega
    rw [hsucc, if_neg (Nat.not_lt.mpr hge_a), hcard]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.ShuffleComb
