import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleSwap

/-!
# Boundary face deletion/insertion bijection for shuffles

Defines `faceColor`, `deleteAt`, `insertAt`, and `insertPos` on `(p, q)`-shuffles, proves
they form inverse bijections on non-swap faces of a given color `c`, and establishes the
simplicial face coordinate identity `shuffle_face_coords`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleFace

open HopfInvariantOne.Impl.SteenrodSquares.Adem
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleEval
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleSwap

/-- Color of a non-swap face `(π, i)`. -/
def faceColor {m : ℕ} (π : Fin (m + 1) → Bool) (i : Fin (m + 2)) : Bool :=
  if h : i.1 < m + 1 then π ⟨i.1, h⟩ else π (Fin.last m)

/-- Delete position `i` (or `m` when `i = m + 1`) from `π : Fin (m + 1) → Bool`. -/
def deleteAt {m : ℕ} (π : Fin (m + 1) → Bool) (i : Fin (m + 2)) : Fin m → Bool :=
  fun k => if k.1 < i.1 then π ⟨k.1, by omega⟩ else π ⟨k.1 + 1, by omega⟩

/-- Insert `c` into `π' : Fin m → Bool` at position `pos : Fin (m + 2)`. -/
def insertAt {m : ℕ} (c : Bool) (π' : Fin m → Bool) (pos : Fin (m + 2)) : Fin (m + 1) → Bool :=
  fun k =>
    if h1 : k.1 < pos.1 then
      if h2 : k.1 < m then π' ⟨k.1, h2⟩ else c
    else if h2 : k.1 = pos.1 then c
    else π' ⟨k.1 - 1, by omega⟩

lemma insertAt_lt {m : ℕ} (c : Bool) (π' : Fin m → Bool) (pos : Fin (m + 2))
    (k : Fin (m + 1)) (h1 : k.1 < pos.1) (h2 : k.1 < m) :
    insertAt c π' pos k = π' ⟨k.1, h2⟩ := by
  unfold insertAt; rw [dif_pos h1, dif_pos h2]

lemma insertAt_eq {m : ℕ} (c : Bool) (π' : Fin m → Bool) (pos : Fin (m + 2))
    (k : Fin (m + 1)) (h : k.1 = pos.1) :
    insertAt c π' pos k = c := by
  unfold insertAt; rw [dif_neg (by omega), dif_pos h]

lemma deleteAt_insertAt {m : ℕ} (c : Bool) (π' : Fin m → Bool) (pos : Fin (m + 2)) :
    deleteAt (insertAt c π' pos) pos = π' := by
  funext k
  unfold deleteAt insertAt
  by_cases h : k.1 < pos.1
  · simp [h, k.2]
  · have h1 : ¬ k.1 + 1 < pos.1 := by omega
    have h2 : ¬ k.1 + 1 = pos.1 := by omega
    simp [h, h1, h2]

lemma insertAt_deleteAt {m : ℕ} (c : Bool) (π : Fin (m + 1) → Bool) (i : Fin (m + 2))
    (hc : faceColor π i = c) : insertAt c (deleteAt π i) i = π := by
  funext k
  unfold insertAt deleteAt
  by_cases h1 : k.1 < i.1
  · by_cases h2 : k.1 < m
    · simp [h1, h2]
    · have hk : k = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      have hi : ¬ i.1 < m + 1 := by omega
      simp only [dif_pos h1, dif_neg h2]
      rw [← hc, faceColor, dif_neg hi, hk]
  · by_cases h2 : k.1 = i.1
    · have hi : i.1 < m + 1 := by omega
      have hk : k = ⟨i.1, hi⟩ := Fin.ext h2
      simp only [dif_neg h1, dif_pos h2]
      rw [← hc, faceColor, dif_pos hi, hk]
    · have h3 : ¬ k.1 - 1 < i.1 := by omega
      simp only [dif_neg h1, dif_neg h2, if_neg h3]
      congr 1; apply Fin.ext; simp; omega

lemma deleteAt_shuffle2Idx_lt {m : ℕ} (π : Fin (m + 1) → Bool) (i : Fin (m + 2))
    (c : Bool) (u : Fin (m + 1)) (hu : u.1 < i.1) :
    shuffle2Idx (deleteAt π i) c u = shuffle2Idx π c ⟨u.1, by omega⟩ := by
  unfold shuffle2Idx
  refine Finset.card_bij (fun k _ => (⟨k.1, by omega⟩ : Fin (m + 1))) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hk.1, by simpa [deleteAt, (by omega : k.1 < i.1)] using hk.2⟩
  · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨⟨b.1, by omega⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hb.1, by simpa [deleteAt, (by omega : b.1 < i.1)] using hb.2⟩

lemma deleteAt_shuffle2Idx_ge {m : ℕ} (π : Fin (m + 1) → Bool) (i : Fin (m + 2))
    (c : Bool) (u : Fin (m + 1)) (hu : i.1 ≤ u.1) :
    shuffle2Idx π c ⟨u.1 + 1, by omega⟩ =
      shuffle2Idx (deleteAt π i) c u + (if π ⟨i.1, by omega⟩ = c then 1 else 0) := by
  have hi : i.1 < m + 1 := by omega
  let S := Finset.univ.filter (fun k : Fin (m + 1) => k.1 < u.1 + 1 ∧ π k = c)
  let S' := S.erase ⟨i.1, hi⟩
  have hS' : S'.card = shuffle2Idx (deleteAt π i) c u := by
    unfold shuffle2Idx
    refine Finset.card_bij
      (fun k hk =>
        have hne : k.1 ≠ i.1 := fun hh => (Finset.mem_erase.mp hk).1 (Fin.ext hh)
        if hlt : k.1 < i.1 then ⟨k.1, by omega⟩ else ⟨k.1 - 1, by omega⟩)
      ?_ ?_ ?_
    · intro k hk
      simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hne : k.1 ≠ i.1 := fun hh => hk.1 (Fin.ext hh)
      dsimp only
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hlt
      · exact ⟨by simp only [Fin.val_mk]; omega, by simpa [deleteAt, hlt] using hk.2.2⟩
      · have hge : ¬ k.1 - 1 < i.1 := by omega
        exact ⟨by simp only [Fin.val_mk]; omega,
               by simpa [deleteAt, hge, (by omega : k.1 - 1 + 1 = k.1)] using hk.2.2⟩
    · intro a ha b hb hab
      dsimp only at hab
      have ha' : a.1 ≠ i.1 := fun hh => (Finset.mem_erase.mp ha).1 (Fin.ext hh)
      have hb' : b.1 ≠ i.1 := fun hh => (Finset.mem_erase.mp hb).1 (Fin.ext hh)
      split_ifs at hab with h1 h2
      · exact Fin.ext (by simpa using congrArg Fin.val hab)
      · have := congrArg Fin.val hab; simp at this; omega
      · have := congrArg Fin.val hab; simp at this; omega
      · have := congrArg Fin.val hab; simp at this; exact Fin.ext (by omega)
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      by_cases hlt : b.1 < i.1
      · refine ⟨⟨b.1, by omega⟩, ?_, by simp [hlt]⟩
        simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hh => by have := congrArg Fin.val hh; simp at this; omega,
               by omega, by simpa [deleteAt, hlt] using hb.2⟩
      · refine ⟨⟨b.1 + 1, by omega⟩, ?_, ?_⟩
        · simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hh => by have := congrArg Fin.val hh; simp at this; omega,
                 by omega, by simpa [deleteAt, hlt] using hb.2⟩
        · have : ¬ b.1 + 1 < i.1 := by omega
          simp [this]
  change S.card = _
  rw [← hS']
  by_cases hmem : π ⟨i.1, hi⟩ = c
  · have hm : (⟨i.1, hi⟩ : Fin (m + 1)) ∈ S := by simp [S, hmem]; omega
    rw [if_pos hmem]; dsimp only [S']
    rw [Finset.card_erase_of_mem hm]
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨_, hm⟩
    omega
  · have hm : (⟨i.1, hi⟩ : Fin (m + 1)) ∉ S := by simp [S, hmem]
    rw [if_neg hmem, add_zero]; dsimp only [S']
    rw [Finset.erase_eq_of_not_mem hm]

lemma deleteAt_card {m : ℕ} (π : Fin (m + 1) → Bool) (i : Fin (m + 2)) (c : Bool) :
    (Finset.univ.filter fun k : Fin (m + 1) => π k = c).card =
      (Finset.univ.filter fun k : Fin m => deleteAt π i k = c).card +
        (if faceColor π i = c then 1 else 0) := by
  by_cases hi : i.1 < m + 1
  · have h := deleteAt_shuffle2Idx_ge π i c (Fin.last m) (by simp [Fin.last]; omega)
    have hL : (⟨(Fin.last m).1 + 1, by simp [Fin.last]⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
      Fin.ext (by simp [Fin.last])
    rw [hL, shuffle2Idx_last, shuffle2Idx_last] at h
    simpa [faceColor, hi] using h
  · have h1 : (Finset.univ.filter fun k : Fin m => deleteAt π i k = c).card =
        shuffle2Idx π c (Fin.last m).castSucc := by
      rw [← shuffle2Idx_last (deleteAt π i) c,
          deleteAt_shuffle2Idx_lt π i c (Fin.last m) (by simp [Fin.last]; omega)]
      rfl
    have hstep := shuffle2Idx_step π c (Fin.last m)
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp [Fin.last])
    rw [hlast, shuffle2Idx_last] at hstep
    rw [h1, hstep, faceColor, dif_neg hi]

private lemma mem_iff_lt_card_of_downward {N : ℕ} (S : Finset (Fin N))
    (hdown : ∀ u v : Fin N, u ≤ v → v ∈ S → u ∈ S) (u : Fin N) :
    u ∈ S ↔ u.1 < S.card := by
  constructor
  · intro hu
    have hsub : Finset.univ.filter (fun v : Fin N => v.1 ≤ u.1) ⊆ S := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact hdown v u hv hu
    have hcard : (Finset.univ.filter (fun v : Fin N => v.1 ≤ u.1)).card = u.1 + 1 := by
      have h : (Finset.univ.filter (fun v : Fin N => v.1 ≤ u.1)).card = (Finset.range (u.1 + 1)).card := by
        refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
        · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          dsimp only; exact Finset.mem_range.mpr (by omega)
        · intro a _ b _ hab; exact Fin.ext hab
        · intro b hb; rw [Finset.mem_range] at hb
          exact ⟨⟨b, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_mk]; omega, rfl⟩
      rw [h, Finset.card_range]
    have := Finset.card_le_card hsub; omega
  · intro hlt
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter (fun v : Fin N => v.1 < u.1) := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge; exact hnot (hdown u v (by omega) hv)
    have hcard : (Finset.univ.filter (fun v : Fin N => v.1 < u.1)).card = u.1 := by
      have h : (Finset.univ.filter (fun v : Fin N => v.1 < u.1)).card = (Finset.range u.1).card := by
        refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
        · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          dsimp only; exact Finset.mem_range.mpr hv
        · intro a _ b _ hab; exact Fin.ext hab
        · intro b hb; rw [Finset.mem_range] at hb
          exact ⟨⟨b, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_mk]; exact hb, rfl⟩
      rw [h, Finset.card_range]
    have := Finset.card_le_card hsub; omega

/-- Insertion position for the inverse face bijection. -/
def insertPos {m r : ℕ} (c : Bool) (π' : Fin m → Bool) (j : Fin (r + 2)) : Fin (m + 2) :=
  ⟨(Finset.univ.filter fun u : Fin (m + 1) => shuffle2Idx π' c u < j.1).card,
   Nat.lt_succ_of_le (by
     simpa [Fintype.card_fin] using
       Finset.card_le_univ (Finset.univ.filter fun u : Fin (m + 1) => shuffle2Idx π' c u < j.1))⟩

lemma insertPos_iff {m r : ℕ} (c : Bool) (π' : Fin m → Bool) (j : Fin (r + 2))
    (u : Fin (m + 1)) : shuffle2Idx π' c u < j.1 ↔ u.1 < (insertPos c π' j).1 := by
  have h := mem_iff_lt_card_of_downward
    (Finset.univ.filter fun v : Fin (m + 1) => shuffle2Idx π' c v < j.1)
    (fun a b hab hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact lt_of_le_of_lt (shuffle2Idx_mono π' c hab) hb) u
  simpa [insertPos] using h

lemma insertPos_eq_of_face {m r : ℕ} (c : Bool) (π : Fin (m + 1) → Bool) (i : Fin (m + 2))
    (hns : isSwap π i = false) (hfc : faceColor π i = c)
    (hj : shuffle2Idx π c i < r + 2) :
    insertPos c (deleteAt π i) ⟨shuffle2Idx π c i, hj⟩ = i := by
  apply Fin.ext
  have hiff : ∀ u : Fin (m + 1),
      u.1 < (insertPos c (deleteAt π i) ⟨shuffle2Idx π c i, hj⟩).1 ↔ u.1 < i.1 := by
    intro u
    rw [← insertPos_iff]; dsimp only
    constructor
    · intro hlt
      by_contra hge
      have h1 := deleteAt_shuffle2Idx_ge π i c u (by omega)
      have hi : i.1 < m + 1 := by omega
      have h3 : π ⟨i.1, hi⟩ = c := by simpa [faceColor, hi] using hfc
      have h4 := shuffle2Idx_step π c ⟨i.1, hi⟩
      rw [if_pos h3] at h4
      have h5 := shuffle2Idx_mono π c
        (show (⟨i.1, hi⟩ : Fin (m + 1)).succ ≤ ⟨u.1 + 1, by omega⟩ by
          change i.1 + 1 ≤ u.1 + 1; omega)
      have hcast : (⟨i.1, hi⟩ : Fin (m + 1)).castSucc = i := Fin.ext rfl
      rw [hcast] at h4; rw [h1, if_pos h3] at h5; omega
    · intro hlt
      rw [deleteAt_shuffle2Idx_lt π i c u hlt]
      have hprev : π ⟨i.1 - 1, by omega⟩ = c := by
        by_cases hi : i.1 < m + 1
        · unfold isSwap at hns
          rw [dif_pos ⟨by omega, hi⟩, decide_eq_false_iff_not, not_ne_iff] at hns
          rw [hns]; simpa [faceColor, hi] using hfc
        · have hk : (⟨i.1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m :=
            Fin.ext (by simp [Fin.last]; omega)
          rw [hk]; simpa [faceColor, hi] using hfc
      have hstep := shuffle2Idx_step π c ⟨i.1 - 1, by omega⟩
      rw [if_pos hprev] at hstep
      have hsucc : (⟨i.1 - 1, by omega⟩ : Fin (m + 1)).succ = i := Fin.ext (by simp; omega)
      rw [hsucc] at hstep
      have hle := shuffle2Idx_mono π c
        (show (⟨u.1, by omega⟩ : Fin (m + 2)) ≤ (⟨i.1 - 1, by omega⟩ : Fin (m + 1)).castSucc by
          change u.1 ≤ i.1 - 1; omega)
      omega
  by_contra hne
  have := hiff ⟨min (insertPos c (deleteAt π i) ⟨shuffle2Idx π c i, hj⟩).1 i.1, by omega⟩
  simp at this; omega

lemma insertAt_faceColor {m : ℕ} (c : Bool) (π' : Fin m → Bool) (pos : Fin (m + 2)) :
    faceColor (insertAt c π' pos) pos = c := by
  unfold faceColor
  by_cases h : pos.1 < m + 1
  · rw [dif_pos h]; exact insertAt_eq c π' pos ⟨pos.1, h⟩ rfl
  · rw [dif_neg h]; unfold insertAt
    rw [dif_pos (by simp only [Fin.val_last]; omega), dif_neg (by simp only [Fin.val_last]; omega)]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleFace
