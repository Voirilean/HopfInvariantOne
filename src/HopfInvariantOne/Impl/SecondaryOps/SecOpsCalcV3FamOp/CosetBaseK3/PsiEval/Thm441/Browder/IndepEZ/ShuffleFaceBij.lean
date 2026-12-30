import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleFace

/-!
# Shuffle face bijection properties and coordinate identity

Completes the inverse bijection properties (`insertAt_props`) and the face coordinate identity
`shuffle_face_coords` needed for the mod 2 Eilenberg–Zilber Leibniz rule.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleFaceBij

open HopfInvariantOne.Impl.SteenrodSquares.Adem
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleEval
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleSwap
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleFace

lemma insertAt_isSwap {m r : ℕ} (c : Bool) (π' : Fin m → Bool) (j : Fin (r + 2))
    (pos : Fin (m + 2)) (hiff : ∀ u : Fin (m + 1), shuffle2Idx π' c u < j.1 ↔ u.1 < pos.1) :
    isSwap (insertAt c π' pos) pos = false := by
  unfold isSwap
  split_ifs with h
  · rw [decide_eq_false_iff_not, not_ne_iff]
    have hlt : shuffle2Idx π' c ⟨pos.1 - 1, by omega⟩ < j.1 :=
      (hiff ⟨pos.1 - 1, by omega⟩).mpr (by simp only [Fin.val_mk]; omega)
    have hge : ¬ shuffle2Idx π' c ⟨pos.1, by omega⟩ < j.1 := fun h0 =>
      lt_irrefl pos.1 ((hiff ⟨pos.1, by omega⟩).mp h0)
    have hprev : π' ⟨pos.1 - 1, by omega⟩ = c :=
      (shuffle2Idx_eq_of_lt_le π' c pos.1 j.1 h.1 (by omega) hlt hge).1
    have hL := insertAt_lt c π' pos ⟨pos.1 - 1, by omega⟩ (by simp only [Fin.val_mk]; omega)
      (by simp only [Fin.val_mk]; omega)
    have hR := insertAt_eq c π' pos ⟨pos.1, h.2⟩ rfl
    exact hL.trans (hprev.trans hR.symm)
  · rfl

private lemma shuffle2Idx_at_inserted {m : ℕ} (c : Bool) (π : Fin (m + 1) → Bool)
    (pos : Fin (m + 2)) (hpm : pos.1 < m + 1) (hpc : π ⟨pos.1, hpm⟩ = c) :
    shuffle2Idx π c pos = shuffle2Idx (deleteAt π pos) c ⟨pos.1, hpm⟩ := by
  have h2 := deleteAt_shuffle2Idx_ge π pos c ⟨pos.1, hpm⟩ (le_refl _)
  have hstep := shuffle2Idx_step π c ⟨pos.1, hpm⟩
  have hcast : (⟨pos.1, hpm⟩ : Fin (m + 1)).castSucc = pos := Fin.ext rfl
  have hsucc : (⟨pos.1, hpm⟩ : Fin (m + 1)).succ = ⟨pos.1 + 1, by omega⟩ := Fin.ext rfl
  rw [hcast, hsucc, if_pos hpc] at hstep
  rw [hstep, if_pos hpc] at h2
  exact Nat.add_right_cancel h2

lemma insertAt_shuffle2Idx {m r : ℕ} (c : Bool) (π' : Fin m → Bool)
    (hr : (Finset.univ.filter fun k : Fin m => π' k = c).card = r) (j : Fin (r + 2))
    (pos : Fin (m + 2)) (hiff : ∀ u : Fin (m + 1), shuffle2Idx π' c u < j.1 ↔ u.1 < pos.1) :
    shuffle2Idx (insertAt c π' pos) c pos = j.1 := by
  by_cases h0 : pos.1 = 0
  · have hp : pos = 0 := Fin.ext h0
    have hge : ¬ shuffle2Idx π' c 0 < j.1 := fun hh => by
      have h' := (hiff 0).mp hh; omega
    rw [shuffle2Idx_zero] at hge
    rw [hp, shuffle2Idx_zero]; omega
  · by_cases htop : pos.1 = m + 1
    · have hlt : shuffle2Idx π' c (Fin.last m) < j.1 :=
        (hiff (Fin.last m)).mpr (by simp only [Fin.val_last]; omega)
      rw [shuffle2Idx_last, hr] at hlt
      have hp : pos = Fin.last (m + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
      have hcard := deleteAt_card (insertAt c π' pos) pos c
      rw [deleteAt_insertAt, hr, insertAt_faceColor, if_pos rfl] at hcard
      rw [hp, shuffle2Idx_last, ← hp, hcard]
      omega
    · have hlt : shuffle2Idx π' c ⟨pos.1 - 1, by omega⟩ < j.1 :=
        (hiff ⟨pos.1 - 1, by omega⟩).mpr (by simp only [Fin.val_mk]; omega)
      have hge : ¬ shuffle2Idx π' c ⟨pos.1, by omega⟩ < j.1 := fun hh =>
        lt_irrefl pos.1 ((hiff ⟨pos.1, by omega⟩).mp hh)
      have heq : shuffle2Idx π' c ⟨pos.1, by omega⟩ = j.1 :=
        (shuffle2Idx_eq_of_lt_le π' c pos.1 j.1 (by omega) (by omega) hlt hge).2
      have h3 := shuffle2Idx_at_inserted c (insertAt c π' pos) pos (by omega)
        (insertAt_eq c π' pos ⟨pos.1, by omega⟩ rfl)
      exact h3.trans ((congrArg (fun f => shuffle2Idx f c ⟨pos.1, by omega⟩)
        (deleteAt_insertAt c π' pos)).trans heq)

lemma insertAt_props {m r : ℕ} (c : Bool) (π' : Fin m → Bool)
    (hr : (Finset.univ.filter fun k : Fin m => π' k = c).card = r) (j : Fin (r + 2)) :
    let pos := insertPos c π' j
    let π := insertAt c π' pos
    isSwap π pos = false ∧ faceColor π pos = c ∧ shuffle2Idx π c pos = j.1 :=
  ⟨insertAt_isSwap c π' j _ (insertPos_iff c π' j),
   insertAt_faceColor c π' _,
   insertAt_shuffle2Idx c π' hr j _ (insertPos_iff c π' j)⟩

/-- Key face identity: for a non-swap face `(π, i)` of color `c`, deleting vertex `i` gives
`δ j` on the `c`-projection and the identity on the `(!c)`-projection. -/
lemma shuffle_face_coords {m r : ℕ} (c : Bool) (π : Fin (m + 1) → Bool) (i : Fin (m + 2))
    (hns : isSwap π i = false) (hfc : faceColor π i = c)
    (hj : shuffle2Idx π c i < r + 2) (u : Fin (m + 1))
    (hdel_le : shuffle2Idx (deleteAt π i) c u < r + 1) :
    shuffle2Idx π c (Fin.succAbove i u) =
      (Fin.succAbove (⟨shuffle2Idx π c i, hj⟩ : Fin (r + 2))
        ⟨shuffle2Idx (deleteAt π i) c u, hdel_le⟩).1 ∧
    shuffle2Idx π (!c) (Fin.succAbove i u) = shuffle2Idx (deleteAt π i) (!c) u := by
  by_cases hlt : u.1 < i.1
  · have hsucc : Fin.succAbove i u = ⟨u.1, by omega⟩ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (show u.castSucc < i from hlt)]; rfl
    rw [hsucc]
    refine ⟨?_, (deleteAt_shuffle2Idx_lt π i (!c) u hlt).symm⟩
    have hlt_j : shuffle2Idx (deleteAt π i) c u < shuffle2Idx π c i := by
      have hpos := insertPos_eq_of_face c π i hns hfc hj
      exact (insertPos_iff c (deleteAt π i) ⟨shuffle2Idx π c i, hj⟩ u).mpr (by rw [hpos]; exact hlt)
    rw [Fin.succAbove_of_castSucc_lt _ _
      (show (⟨shuffle2Idx (deleteAt π i) c u, hdel_le⟩ : Fin (r + 1)).castSucc <
        ⟨shuffle2Idx π c i, hj⟩ from hlt_j)]
    exact (deleteAt_shuffle2Idx_lt π i c u hlt).symm
  · have hge : i.1 ≤ u.1 := by omega
    have hsucc : Fin.succAbove i u = ⟨u.1 + 1, by omega⟩ := by
      rw [Fin.succAbove_of_le_castSucc _ _ (show i ≤ u.castSucc from hge)]; rfl
    have hpc : π ⟨i.1, by omega⟩ = c := by simpa [faceColor, (by omega : i.1 < m + 1)] using hfc
    rw [hsucc]
    constructor
    · have hge_j : shuffle2Idx π c i ≤ shuffle2Idx (deleteAt π i) c u := by
        have hpos := insertPos_eq_of_face c π i hns hfc hj
        by_contra h0
        have hlt0 : shuffle2Idx (deleteAt π i) c u < (⟨shuffle2Idx π c i, hj⟩ : Fin (r + 2)).1 := by
          simp; omega
        have := (insertPos_iff c (deleteAt π i) ⟨shuffle2Idx π c i, hj⟩ u).mp hlt0
        rw [hpos] at this; omega
      rw [Fin.succAbove_of_le_castSucc _ _
        (show (⟨shuffle2Idx π c i, hj⟩ : Fin (r + 2)) ≤
          (⟨shuffle2Idx (deleteAt π i) c u, hdel_le⟩ : Fin (r + 1)).castSucc from hge_j)]
      simpa [hpc] using deleteAt_shuffle2Idx_ge π i c u hge
    · have hneq : π ⟨i.1, by omega⟩ ≠ !c := by rw [hpc]; cases c <;> decide
      simpa [hneq] using deleteAt_shuffle2Idx_ge π i (!c) u hge

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleFaceBij
