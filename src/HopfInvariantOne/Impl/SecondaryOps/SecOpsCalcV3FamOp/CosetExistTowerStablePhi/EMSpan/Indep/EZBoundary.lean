import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZPairing

/-!
# Boundary Formula for `ezShuffle` and Cohomological Cross-Product Pairing

Proves that `ezShuffle p q` sends singular cycles to singular cycles (via the mod 2 Eilenberg–Zilber
Leibniz rule: interior corners cancel by involution, while horizontal and vertical faces biject to
boundary shuffles) and deduces the exact cohomological pairing formula against `crossProd`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZBoundary

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.CyclePairing
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZShuffle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZPairing

lemma singChain_add_self {X : Type} [TopologicalSpace X] {n : ℕ} (c : SingChain X n) :
    c + c = 0 := by
  ext σ; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply]
  exact CharTwo.add_self_eq_zero (c σ)

/-- Predicate that vertex `i` of a word `π` of length `L` is an interior corner. -/
def isCorner {L : ℕ} (π : Fin L → Bool) (i : Fin (L + 1)) : Prop :=
  ∃ (h0 : 0 < i.1) (hL : i.1 < L), π ⟨i.1 - 1, by omega⟩ ≠ π ⟨i.1, hL⟩

/-- Predicate that vertex `i` of a word `π` of length `L ≥ 1` touches only `c`-steps. -/
def isPureColor {L : ℕ} (hL : 0 < L) (c : Bool) (π : Fin L → Bool) (i : Fin (L + 1)) : Prop :=
  (i.1 = 0 ∧ π ⟨0, hL⟩ = c) ∨
  (i.1 = L ∧ π ⟨L - 1, by omega⟩ = c) ∨
  (∃ (h0 : 0 < i.1) (hi : i.1 < L), π ⟨i.1 - 1, by omega⟩ = c ∧ π ⟨i.1, hi⟩ = c)

instance {L : ℕ} (π : Fin L → Bool) (i : Fin (L + 1)) : Decidable (isCorner π i) := by
  unfold isCorner; infer_instance

instance {L : ℕ} (hL : 0 < L) (c : Bool) (π : Fin L → Bool) (i : Fin (L + 1)) :
    Decidable (isPureColor hL c π i) := by
  unfold isPureColor; infer_instance

/-- Index transposition swapping `i - 1` and `i` in `Fin L`. -/
def swapIdx {L : ℕ} (i : Fin (L + 1)) (h0 : 0 < i.1) (hL : i.1 < L) (j : Fin L) : Fin L :=
  if j.1 = i.1 - 1 then ⟨i.1, hL⟩
  else if j.1 = i.1 then ⟨i.1 - 1, by omega⟩
  else j

lemma swapIdx_invol {L : ℕ} (i : Fin (L + 1)) (h0 : 0 < i.1) (hL : i.1 < L) (j : Fin L) :
    swapIdx i h0 hL (swapIdx i h0 hL j) = j := by
  apply Fin.ext
  unfold swapIdx
  by_cases h1 : j.1 = i.1 - 1
  · have hne : ¬ (i.1 = i.1 - 1) := by omega
    simp [h1, hne]
  · by_cases h2 : j.1 = i.1
    · have hne : ¬ (i.1 = i.1 - 1) := by omega
      simp [h1, h2, hne]
    · simp [h1, h2]

/-- Swap entries `i - 1` and `i` of a word `π` at an interior vertex `0 < i < L`. -/
def swapWord {L : ℕ} (π : Fin L → Bool) (i : Fin (L + 1)) (h0 : 0 < i.1) (hL : i.1 < L) :
    Fin L → Bool :=
  fun j => π (swapIdx i h0 hL j)

lemma swapWord_invol {L : ℕ} (π : Fin L → Bool) (i : Fin (L + 1))
    (h0 : 0 < i.1) (hL : i.1 < L) :
    swapWord (swapWord π i h0 hL) i h0 hL = π := by
  ext j
  simp [swapWord, swapIdx_invol]

lemma swapWord_card_false {L : ℕ} (π : Fin L → Bool) (i : Fin (L + 1))
    (h0 : 0 < i.1) (hL : i.1 < L) :
    (Finset.univ.filter (fun j : Fin L => swapWord π i h0 hL j = false)).card =
    (Finset.univ.filter (fun j : Fin L => π j = false)).card := by
  refine Finset.card_bij (fun j _ => swapIdx i h0 hL j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapWord] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h
    have := congrArg (swapIdx i h0 hL) h
    simpa [swapIdx_invol] using this
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨swapIdx i h0 hL k, ?_, swapIdx_invol i h0 hL k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapWord, swapIdx_invol]
    exact hk

lemma shufCount_swapWord_succAbove {L : ℕ} (π : Fin L → Bool) (c : Bool)
    (i : Fin (L + 1)) (h0 : 0 < i.1) (hL : i.1 < L) (t : Fin L) :
    shufCount (swapWord π i h0 hL) c (i.succAbove t) = shufCount π c (i.succAbove t) := by
  unfold shufCount
  by_cases hti : t.1 < i.1
  · have hs : (i.succAbove t).1 = t.1 := by
      simp [Fin.succAbove, Fin.lt_iff_val_lt_val, hti]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs, swapWord]
    constructor <;> intro ⟨hjl, hjc⟩ <;> refine ⟨hjl, ?_⟩
    · have hfix : swapIdx i h0 hL j = j := by
        unfold swapIdx; simp [show j.1 ≠ i.1 - 1 by omega, show j.1 ≠ i.1 by omega]
      rwa [hfix] at hjc
    · have hfix : swapIdx i h0 hL j = j := by
        unfold swapIdx; simp [show j.1 ≠ i.1 - 1 by omega, show j.1 ≠ i.1 by omega]
      rwa [hfix]
  · have hs : (i.succAbove t).1 = t.1 + 1 := by
      simp [Fin.succAbove, Fin.lt_iff_val_lt_val, hti]
    have hlt_swap : ∀ j : Fin L, j.1 < t.1 + 1 → (swapIdx i h0 hL j).1 < t.1 + 1 := by
      intro j hj
      unfold swapIdx
      split_ifs with h1 h2
      · dsimp only; omega
      · dsimp only; omega
      · exact hj
    refine Finset.card_bij (fun j _ => swapIdx i h0 hL j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs, swapWord] at hj ⊢
      exact ⟨hlt_swap j hj.1, hj.2⟩
    · intro j₁ _ j₂ _ h
      have := congrArg (swapIdx i h0 hL) h
      simpa [swapIdx_invol] using this
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs] at hk
      refine ⟨swapIdx i h0 hL k, ?_, swapIdx_invol i h0 hL k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs, swapWord, swapIdx_invol]
      exact ⟨hlt_swap k hk.1, hk.2⟩

/-- Delete step `idx` from a word `π : Fin (n + 1) → Bool`. -/
def delStep {n : ℕ} (π : Fin (n + 1) → Bool) (idx : Fin (n + 1)) : Fin n → Bool :=
  fun j => π (idx.succAbove j)

lemma delStep_card_eq {n : ℕ} (π : Fin (n + 1) → Bool) (idx : Fin (n + 1)) (c : Bool)
    (hidx : π idx = c) :
    (Finset.univ.filter (fun j : Fin n => delStep π idx j = c)).card + 1 =
    (Finset.univ.filter (fun j : Fin (n + 1) => π j = c)).card := by
  have hmem : idx ∈ Finset.univ.filter (fun j : Fin (n + 1) => π j = c) := by simp [hidx]
  rw [← Finset.card_erase_add_one hmem]
  congr 1
  refine Finset.card_bij (fun j _ => idx.succAbove j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, delStep] at hj
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne idx j, by simp [hj]⟩
  · intro j₁ _ j₂ _ h; exact Fin.succAbove_right_injective h
  · intro k hk
    rw [Finset.mem_erase] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk.1
    exact ⟨j, by simp [delStep, hk.2], rfl⟩

lemma shufCount_delStep_other {n : ℕ} (π : Fin (n + 1) → Bool) (c c' : Bool)
    (hne : c ≠ c') (i : Fin (n + 2)) (idx : Fin (n + 1))
    (hidx : π idx = c) (hpos : idx.1 = if i.1 = n + 1 then n else i.1) (t : Fin (n + 1)) :
    shufCount π c' (i.succAbove t) = shufCount (delStep π idx) c' t := by
  unfold shufCount
  symm
  refine Finset.card_bij (fun j _ => idx.succAbove j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, delStep] at hj ⊢
    refine ⟨?_, hj.2⟩
    by_cases hti : t.1 < i.1
    · have hs : (i.succAbove t).1 = t.1 := by simp [Fin.succAbove, Fin.lt_iff_val_lt_val, hti]
      have hji : j.1 < idx.1 := by split_ifs at hpos <;> omega
      have hjs : (idx.succAbove j).1 = j.1 := by simp [Fin.succAbove, Fin.lt_iff_val_lt_val, hji]
      omega
    · have hs : (i.succAbove t).1 = t.1 + 1 := by simp [Fin.succAbove, Fin.lt_iff_val_lt_val, hti]
      have : (idx.succAbove j).1 ≤ j.1 + 1 := by
        simp only [Fin.succAbove]; split_ifs <;> simp <;> omega
      omega
  · intro j₁ _ j₂ _ h; exact Fin.succAbove_right_injective h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hkne : k ≠ idx := fun h => hne (hidx ▸ (h ▸ hk.2))
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkne
    refine ⟨j, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, delStep]
    refine ⟨?_, hk.2⟩
    by_cases hti : t.1 < i.1
    · have hs : (i.succAbove t).1 = t.1 := by simp [Fin.succAbove, Fin.lt_iff_val_lt_val, hti]
      have hle : j.1 ≤ (idx.succAbove j).1 := by
        simp only [Fin.succAbove]; split_ifs <;> simp <;> omega
      omega
    · have hs : (i.succAbove t).1 = t.1 + 1 := by simp [Fin.succAbove, Fin.lt_iff_val_lt_val, hti]
      have hidx_eq : idx.1 = i.1 := by split_ifs at hpos <;> omega
      by_cases hji : j.1 < idx.1
      · omega
      · have hjs : (idx.succAbove j).1 = j.1 + 1 := by
          simp [Fin.succAbove, Fin.lt_iff_val_lt_val, hji]
        omega

lemma shufCount_delStep_same {n : ℕ} (π : Fin (n + 1) → Bool) (c : Bool)
    (i : Fin (n + 2)) (idx : Fin (n + 1)) (hidx : π idx = c)
    (hpos : idx.1 = if i.1 = n + 1 then n else i.1)
    (hpure : isPureColor (Nat.succ_pos n) c π i) (t : Fin (n + 1)) :
    shufCount π c (i.succAbove t) =
      (if shufCount (delStep π idx) c t < shufCount π c i
       then shufCount (delStep π idx) c t
       else shufCount (delStep π idx) c t + 1) := by
  by_cases hti : t.1 < i.1
  · have hs : (i.succAbove t).1 = t.1 := by simp [Fin.succAbove, Fin.lt_iff_val_lt_val, hti]
    have heq : shufCount π c (i.succAbove t) = shufCount (delStep π idx) c t := by
      unfold shufCount; symm
      refine Finset.card_bij (fun j _ => idx.succAbove j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, delStep] at hj ⊢
        have hji : j.1 < idx.1 := by split_ifs at hpos <;> omega
        have hjs : (idx.succAbove j).1 = j.1 := by simp [Fin.succAbove, Fin.lt_iff_val_lt_val, hji]
        exact ⟨by omega, hj.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.succAbove_right_injective h
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hki : k.1 < idx.1 := by split_ifs at hpos <;> omega
        have hkne : k ≠ idx := fun h => by subst h; omega
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkne
        refine ⟨j, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, delStep]
        have hle : j.1 ≤ (idx.succAbove j).1 := by
          simp only [Fin.succAbove]; split_ifs <;> simp <;> omega
        exact ⟨by omega, hk.2⟩
    have hlt : shufCount (delStep π idx) c t < shufCount π c i := by
      rw [← heq]
      have hprev : 0 < i.1 := by omega
      have hpi : π ⟨i.1 - 1, by omega⟩ = c := by
        rcases hpure with ⟨h0, _⟩ | ⟨hL, hc⟩ | ⟨_, _, hc, _⟩
        · omega
        · convert hc using 2; apply Fin.ext; dsimp only; omega
        · exact hc
      have hsub : Finset.univ.filter (fun j : Fin (n + 1) => j.1 < (i.succAbove t).1 ∧ π j = c) ⊂
          Finset.univ.filter (fun j : Fin (n + 1) => j.1 < i.1 ∧ π j = c) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨⟨i.1 - 1, by omega⟩, by simp [hpi]; omega, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs, not_and]
          intro hlt; omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs] at hj ⊢
          exact ⟨by omega, hj.2⟩
      exact Finset.card_lt_card hsub
    simp [heq, hlt]
  · have hs : (i.succAbove t).1 = t.1 + 1 := by simp [Fin.succAbove, Fin.lt_iff_val_lt_val, hti]
    have hidx_eq : idx.1 = i.1 := by split_ifs at hpos <;> omega
    have heq : shufCount π c (i.succAbove t) = shufCount (delStep π idx) c t + 1 := by
      unfold shufCount
      have hmem : idx ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.1 < (i.succAbove t).1 ∧ π j = c) := by
        simp [hs, hidx_eq, hidx]; omega
      rw [← Finset.card_erase_add_one hmem]
      congr 1; symm
      refine Finset.card_bij (fun j _ => idx.succAbove j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, delStep] at hj
        refine Finset.mem_erase.mpr ⟨Fin.succAbove_ne idx j, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs]
        have : (idx.succAbove j).1 ≤ j.1 + 1 := by
          simp only [Fin.succAbove]; split_ifs <;> simp <;> omega
        exact ⟨by omega, hj.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.succAbove_right_injective h
      · intro k hk
        rw [Finset.mem_erase] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs] at hk
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk.1
        refine ⟨j, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, delStep]
        refine ⟨?_, hk.2.2⟩
        by_cases hji : j.1 < idx.1
        · omega
        · have hjs : (idx.succAbove j).1 = j.1 + 1 := by
            simp [Fin.succAbove, Fin.lt_iff_val_lt_val, hji]
          omega
    have hge : shufCount π c i ≤ shufCount (delStep π idx) c t := by
      have hle : shufCount π c i + 1 ≤ shufCount π c (i.succAbove t) := by
        have h1 := shufCount_succ π c idx
        have hidx_cast : idx.castSucc = i := Fin.ext hidx_eq
        have hidx_succ_le : idx.succ ≤ i.succAbove t := by
          change idx.1 + 1 ≤ (i.succAbove t).1; omega
        have h2 := shufCount_mono π c hidx_succ_le
        rw [hidx_cast, hidx] at h1
        simp only [↓reduceIte] at h1
        omega
      omega
    simp [heq, Nat.not_lt.mpr hge]

/-- Unique position of the `k`-th occurrence of color `c` in a word `π` having `m` occurrences of `c`. -/
lemma exists_unique_nth_color {n m : ℕ} (π : Fin n → Bool) (c : Bool)
    (hm : (Finset.univ.filter (fun j : Fin n => π j = c)).card = m) (k : ℕ) (hk : k < m) :
    ∃! j : Fin n, π j = c ∧ shufCount π c j.castSucc = k := by
  have hS : (Finset.univ.filter (fun j : Fin n => π j = c)).card = m := hm
  let f : Fin n → ℕ := fun j => shufCount π c j.castSucc
  have h_inj : ∀ j₁ j₂ : Fin n, π j₁ = c → π j₂ = c → f j₁ = f j₂ → j₁ = j₂ := by
    intro j₁ j₂ h₁ h₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have h1 : shufCount π c j₁.succ ≤ shufCount π c j₂.castSucc :=
        shufCount_mono π c (show j₁.succ ≤ j₂.castSucc by change j₁.1 + 1 ≤ j₂.1; omega)
      have h2 := shufCount_succ π c j₁
      rw [h₁] at h2; simp only [↓reduceIte] at h2
      dsimp only [f] at heq; omega
    · have h1 : shufCount π c j₂.succ ≤ shufCount π c j₁.castSucc :=
        shufCount_mono π c (show j₂.succ ≤ j₁.castSucc by change j₂.1 + 1 ≤ j₁.1; omega)
      have h2 := shufCount_succ π c j₂
      rw [h₂] at h2; simp only [↓reduceIte] at h2
      dsimp only [f] at heq; omega
  have h_lt : ∀ j : Fin n, π j = c → f j < m := by
    intro j hj
    have h1 := shufCount_succ π c j
    rw [hj] at h1; simp only [↓reduceIte] at h1
    have h2 := shufCount_le_card π c j.succ
    dsimp only [f]; omega
  have himg : Finset.image f (Finset.univ.filter (fun j : Fin n => π j = c)) = Finset.range m := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr (h_lt j hj)
    · rw [Finset.card_range, Finset.card_image_of_injOn]
      · exact hS.ge
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact h_inj j₁ j₂ hj₁ hj₂ heq
  have hkmem : k ∈ Finset.image f (Finset.univ.filter (fun j : Fin n => π j = c)) := by
    rw [himg]; exact Finset.mem_range.mpr hk
  rw [Finset.mem_image] at hkmem
  obtain ⟨j, hj, hfj⟩ := hkmem
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨j, ⟨hj, hfj⟩, fun j' ⟨hj', hfj'⟩ => h_inj j' j hj' hj (hfj'.trans hfj.symm)⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZBoundary
