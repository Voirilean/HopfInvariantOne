import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleEval

/-!
# Interior swap combinatorics for shuffles

Defines `isSwap` and `swapAt` on `(p, q)`-shuffles, proves `swapAt` is a fixed-point-free
involution on interior corners preserving `IsShuffle2` and all `shuffle2Idx` values away from `i`,
and provides elementary `shuffle2Idx` step lemmas.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleSwap

open HopfInvariantOne.Impl.SteenrodSquares.Adem
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleEval

/-- Interior corner predicate: `0 < i < n` and `π (i - 1) ≠ π i`. -/
def isSwap {n : ℕ} (π : Fin n → Bool) (i : Fin (n + 1)) : Bool :=
  if h : 0 < i.1 ∧ i.1 < n then
    decide (π ⟨i.1 - 1, by omega⟩ ≠ π ⟨i.1, h.2⟩)
  else false

/-- Swap `π` at positions `i - 1` and `i` (used when `isSwap π i = true`). -/
def swapAt {n : ℕ} (π : Fin n → Bool) (i : Fin (n + 1)) : Fin n → Bool :=
  if h : 0 < i.1 ∧ i.1 < n then
    π ∘ Equiv.swap ⟨i.1 - 1, by omega⟩ ⟨i.1, h.2⟩
  else π

lemma swapAt_invol {n : ℕ} (π : Fin n → Bool) (i : Fin (n + 1)) :
    swapAt (swapAt π i) i = π := by
  unfold swapAt
  split_ifs with h
  · funext k; simp
  · rfl

lemma swapAt_ne {n : ℕ} (π : Fin n → Bool) (i : Fin (n + 1)) (hs : isSwap π i = true) :
    swapAt π i ≠ π := by
  unfold isSwap at hs
  split_ifs at hs with h
  rw [decide_eq_true_eq] at hs
  intro heq
  have hk := congrFun heq ⟨i.1 - 1, by omega⟩
  simp [swapAt, h] at hk
  exact hs hk.symm

lemma isSwap_swapAt {n : ℕ} (π : Fin n → Bool) (i : Fin (n + 1)) :
    isSwap (swapAt π i) i = isSwap π i := by
  unfold isSwap swapAt
  split_ifs with h
  · simp [ne_comm]
  · rfl

lemma swapAt_isShuffle2 {p q : ℕ} (π : Fin (p + q) → Bool) (hπ : IsShuffle2 p q π)
    (i : Fin (p + q + 1)) : IsShuffle2 p q (swapAt π i) := by
  have hcard : ∀ c : Bool,
      (Finset.univ.filter fun k : Fin (p + q) => swapAt π i k = c).card =
      (Finset.univ.filter fun k : Fin (p + q) => π k = c).card := by
    intro c
    unfold swapAt
    split_ifs with h
    · let e : Fin (p + q) ≃ Fin (p + q) := Equiv.swap ⟨i.1 - 1, by omega⟩ ⟨i.1, h.2⟩
      refine Finset.card_bij (fun k _ => e k) ?_ ?_ ?_
      · intro k hk; simpa [e] using hk
      · intro a _ b _ hab; exact e.injective hab
      · intro b hb; exact ⟨e b, by simpa [e] using hb, by simp [e]⟩
    · rfl
  exact ⟨(hcard false).trans hπ.1, (hcard true).trans hπ.2⟩

lemma swapAt_shuffle2Idx_ne {n : ℕ} (π : Fin n → Bool) (i : Fin (n + 1)) (c : Bool)
    (u : Fin (n + 1)) (hu : u ≠ i) :
    shuffle2Idx (swapAt π i) c u = shuffle2Idx π c u := by
  unfold swapAt
  split_ifs with h
  · unfold shuffle2Idx
    let e : Fin n ≃ Fin n := Equiv.swap ⟨i.1 - 1, by omega⟩ ⟨i.1, h.2⟩
    have hne : u.1 ≠ i.1 := fun hh => hu (Fin.ext hh)
    have hlt_iff : ∀ k : Fin n, (e k).1 < u.1 ↔ k.1 < u.1 := by
      intro k
      by_cases h1 : k = ⟨i.1 - 1, by omega⟩
      · subst h1; simp [e, Equiv.swap_apply_left]; omega
      · by_cases h2 : k = ⟨i.1, h.2⟩
        · subst h2; simp [e, Equiv.swap_apply_right]; omega
        · simp [e, Equiv.swap_apply_of_ne_of_ne h1 h2]
    refine Finset.card_bij (fun k _ => e k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
      exact ⟨(hlt_iff k).mpr hk.1, hk.2⟩
    · intro a _ b _ hab; exact e.injective hab
    · intro b hb
      refine ⟨e b, ?_, by simp [e]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hb ⊢
      exact ⟨(hlt_iff (e b)).mp (by simpa [e] using hb.1), by simpa [e] using hb.2⟩
  · rfl

lemma shuffle2Idx_step {m : ℕ} (π : Fin m → Bool) (c : Bool) (k : Fin m) :
    shuffle2Idx π c k.succ = shuffle2Idx π c k.castSucc + if π k = c then 1 else 0 := by
  by_cases h : π k = c
  · subst h; rw [if_pos rfl]; exact shuffle2Idx_succ_eq π k
  · rw [if_neg h, shuffle2Idx_succ_ne π c k h, add_zero]

lemma shuffle2Idx_val_succ {m : ℕ} (π : Fin m → Bool) (c : Bool) (p : ℕ) (hp0 : 0 < p) (hpm : p ≤ m) :
    shuffle2Idx π c ⟨p, by omega⟩ =
      shuffle2Idx π c ⟨p - 1, by omega⟩ + if π ⟨p - 1, by omega⟩ = c then 1 else 0 := by
  have hs := shuffle2Idx_step π c ⟨p - 1, by omega⟩
  have heq : (⟨p - 1, by omega⟩ : Fin m).succ = ⟨p, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_succ, Fin.val_mk]; omega)
  rwa [heq] at hs

lemma shuffle2Idx_eq_of_lt_le {m : ℕ} (π' : Fin m → Bool) (c : Bool) (p j : ℕ)
    (hp0 : 0 < p) (hpm : p ≤ m)
    (hlt : shuffle2Idx π' c ⟨p - 1, by omega⟩ < j)
    (hge : ¬ shuffle2Idx π' c ⟨p, by omega⟩ < j) :
    π' ⟨p - 1, by omega⟩ = c ∧ shuffle2Idx π' c ⟨p, by omega⟩ = j := by
  have hstep := shuffle2Idx_val_succ π' c p hp0 hpm
  by_cases hpc : π' ⟨p - 1, by omega⟩ = c
  · rw [if_pos hpc] at hstep; exact ⟨hpc, by omega⟩
  · rw [if_neg hpc, add_zero] at hstep; omega

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleSwap
