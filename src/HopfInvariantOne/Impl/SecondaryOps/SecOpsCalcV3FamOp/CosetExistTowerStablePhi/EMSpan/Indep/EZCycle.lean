import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZBoundary

/-!
# Pure-Color Boundary Bijection for Shuffles

Proves `pureColor_sum_bij`: for words of length `n + 1` with `m + 1` entries of color `c`,
pure-`c` boundary faces biject onto pairs `(w', k)` of a word of length `n` with `m` entries of
color `c` and a face index `k : Fin (m + 2)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZCycle

open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZShuffle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZBoundary

/-- Insert color `c` at position `idx` of a word `w : Fin n → Bool`. -/
def insStep {n : ℕ} (w : Fin n → Bool) (idx : Fin (n + 1)) (c : Bool) : Fin (n + 1) → Bool :=
  fun j =>
    if h1 : j.1 < idx.1 then w ⟨j.1, by omega⟩
    else if h2 : j.1 = idx.1 then c
    else w ⟨j.1 - 1, by omega⟩

lemma delStep_insStep {n : ℕ} (w : Fin n → Bool) (idx : Fin (n + 1)) (c : Bool) :
    delStep (insStep w idx c) idx = w := by
  ext j
  unfold delStep insStep
  by_cases hlt : j.1 < idx.1
  · have hs : (idx.succAbove j).1 = j.1 := by simp [Fin.succAbove, Fin.lt_iff_val_lt_val, hlt]
    rw [dif_pos (by omega)]
    congr 1; exact Fin.ext hs
  · have hs : (idx.succAbove j).1 = j.1 + 1 := by simp [Fin.succAbove, Fin.lt_iff_val_lt_val, hlt]
    rw [dif_neg (by omega), dif_neg (by omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)

lemma insStep_at_idx {n : ℕ} (w : Fin n → Bool) (idx : Fin (n + 1)) (c : Bool) :
    insStep w idx c idx = c := by
  unfold insStep
  rw [dif_neg (lt_irrefl _), dif_pos rfl]

lemma insStep_card_eq {n : ℕ} (w : Fin n → Bool) (idx : Fin (n + 1)) (c : Bool) :
    (Finset.univ.filter (fun j : Fin (n + 1) => insStep w idx c j = c)).card =
    (Finset.univ.filter (fun j : Fin n => w j = c)).card + 1 := by
  have h := delStep_card_eq (insStep w idx c) idx c (insStep_at_idx w idx c)
  rw [delStep_insStep] at h
  exact h.symm

lemma insStep_shufCount_at_idx {n : ℕ} (w : Fin n → Bool) (idx : Fin (n + 1)) (c : Bool) :
    shufCount (insStep w idx c) c idx.castSucc = shufCount w c idx := by
  unfold shufCount; symm
  refine Finset.card_bij (fun j _ => idx.succAbove j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hs : (idx.succAbove j).1 = j.1 := by
      simp [Fin.succAbove, Fin.lt_iff_val_lt_val, hj.1]
    have hdel : insStep w idx c (idx.succAbove j) = w j := congrFun (delStep_insStep w idx c) j
    exact ⟨by simp [hs, hj.1], hdel.trans hj.2⟩
  · intro j₁ _ j₂ _ h; exact Fin.succAbove_right_injective h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_castSucc] at hk
    have hkne : k ≠ idx := fun h => by subst h; omega
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkne
    refine ⟨j, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hle : j.1 ≤ (idx.succAbove j).1 := by
      simp only [Fin.succAbove]; split_ifs <;> simp <;> omega
    have hdel : insStep w idx c (idx.succAbove j) = w j := congrFun (delStep_insStep w idx c) j
    exact ⟨by omega, hdel.symm.trans hk.2⟩

abbrev ColorWord (n m : ℕ) (c : Bool) : Type :=
  { w : Fin n → Bool // (Finset.univ.filter (fun j => w j = c)).card = m }

def pureDelIdx {n : ℕ} (i : Fin (n + 2)) : Fin (n + 1) :=
  ⟨if i.1 = n + 1 then n else i.1, by split_ifs <;> omega⟩

lemma pureDelIdx_color {n : ℕ} {c : Bool} (w : Fin (n + 1) → Bool) (i : Fin (n + 2))
    (hp : isPureColor (Nat.succ_pos n) c w i) :
    w (pureDelIdx i) = c := by
  rcases hp with ⟨h0, hc⟩ | ⟨hL, hc⟩ | ⟨_, hi, _, hc⟩
  · have : pureDelIdx i = ⟨0, Nat.succ_pos n⟩ := Fin.ext (by simp [pureDelIdx, h0])
    rw [this]; exact hc
  · have : pureDelIdx i = ⟨n.succ - 1, by omega⟩ := Fin.ext (by simp [pureDelIdx, hL])
    rw [this]; exact hc
  · have : pureDelIdx i = ⟨i.1, hi⟩ := Fin.ext (by simp [pureDelIdx, show i.1 ≠ n + 1 by omega])
    rw [this]; exact hc

lemma pureColor_zero_iff {n m : ℕ} {c : Bool} (w : ColorWord (n + 1) (m + 1) c) (i : Fin (n + 2))
    (hp : isPureColor (Nat.succ_pos n) c w.1 i) :
    shufCount w.1 c i = 0 ↔ i.1 = 0 := by
  constructor
  · intro hz
    by_contra hne
    have hprev : w.1 ⟨i.1 - 1, by omega⟩ = c := by
      rcases hp with ⟨h0, _⟩ | ⟨hL, hc⟩ | ⟨_, _, hc, _⟩
      · omega
      · have : (⟨i.1 - 1, by omega⟩ : Fin (n + 1)) = ⟨n.succ - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [this]; exact hc
      · exact hc
    have hmem : (⟨i.1 - 1, by omega⟩ : Fin (n + 1)) ∈
        Finset.univ.filter (fun j : Fin (n + 1) => j.1 < i.1 ∧ w.1 j = c) := by
      simp [hprev]; omega
    have hpos : 0 < shufCount w.1 c i := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  · intro h0; unfold shufCount; simp [h0]

lemma pureColor_top_iff {n m : ℕ} {c : Bool} (w : ColorWord (n + 1) (m + 1) c) (i : Fin (n + 2))
    (hp : isPureColor (Nat.succ_pos n) c w.1 i) :
    shufCount w.1 c i = m + 1 ↔ i.1 = n + 1 := by
  constructor
  · intro hm
    by_contra hne
    have hi_lt : i.1 < n + 1 := by omega
    have hcur : w.1 ⟨i.1, hi_lt⟩ = c := by
      rcases hp with ⟨h0, hc⟩ | ⟨hL, _⟩ | ⟨_, _, _, hc⟩
      · have : (⟨i.1, hi_lt⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ := Fin.ext (by dsimp only; omega)
        rw [this]; exact hc
      · omega
      · exact hc
    have hsucc := shufCount_succ w.1 c ⟨i.1, hi_lt⟩
    have hle := shufCount_le_card w.1 c (⟨i.1, hi_lt⟩ : Fin (n + 1)).succ
    rw [hcur] at hsucc; simp only [↓reduceIte] at hsucc
    have hcast : (⟨i.1, hi_lt⟩ : Fin (n + 1)).castSucc = i := Fin.ext rfl
    rw [hcast] at hsucc
    have hw2 := w.2
    omega
  · intro hL
    have h1 : shufCount w.1 c i = (Finset.univ.filter (fun j : Fin (n + 1) => w.1 j = c)).card := by
      unfold shufCount; congr 1; ext j; simp [hL, j.2]
    exact h1.trans w.2

lemma pureColor_prev_prop {n : ℕ} {c : Bool} (w : Fin (n + 1) → Bool) (i : Fin (n + 2))
    (hp : isPureColor (Nat.succ_pos n) c w i) (h0i : 0 < i.1) (hLi : i.1 < n + 1) :
    delStep w (pureDelIdx i) ⟨i.1 - 1, by omega⟩ = c ∧
    shufCount (delStep w (pureDelIdx i)) c (⟨i.1 - 1, by omega⟩ : Fin n).castSucc =
      shufCount w c i - 1 := by
  have hidx_eq : (pureDelIdx i).1 = i.1 := by simp [pureDelIdx, show i.1 ≠ n + 1 by omega]
  have hprev_c : w ⟨i.1 - 1, by omega⟩ = c := by
    rcases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hc, _⟩
    · omega
    · omega
    · exact hc
  let p0 : Fin n := ⟨i.1 - 1, by omega⟩
  let q0 : Fin (n + 1) := ⟨i.1 - 1, by omega⟩
  have hlt1 : p0.castSucc < pureDelIdx i := by
    rw [Fin.lt_iff_val_lt_val]; simp only [Fin.coe_castSucc, hidx_eq, p0]; omega
  have hsucc_eq : (pureDelIdx i).succAbove p0 = q0 := by
    rw [Fin.succAbove_of_castSucc_lt (pureDelIdx i) p0 hlt1]; exact Fin.ext rfl
  refine ⟨by change w ((pureDelIdx i).succAbove p0) = c; rw [hsucc_eq]; exact hprev_c, ?_⟩
  let t : Fin (n + 1) := p0.castSucc
  have hsame := shufCount_delStep_same w c i (pureDelIdx i)
    (pureDelIdx_color w i hp) rfl hp t
  have hlt2 : t.castSucc < i := by
    rw [Fin.lt_iff_val_lt_val]; simp only [Fin.coe_castSucc, t, p0]; omega
  have hi_t : i.succAbove t = q0.castSucc := by
    rw [Fin.succAbove_of_castSucc_lt i t hlt2]; exact Fin.ext rfl
  have hstep := shufCount_succ w c q0
  have hsucc_i : q0.succ = i := Fin.ext (by simp only [Fin.val_succ, q0]; omega)
  rw [hsucc_i, if_pos hprev_c] at hstep
  rw [hi_t] at hsame
  by_cases hlt : shufCount (delStep w (pureDelIdx i)) c t < shufCount w c i
  · rw [if_pos hlt] at hsame
    change shufCount (delStep w (pureDelIdx i)) c t = shufCount w c i - 1
    rw [← hsame, hstep, Nat.add_sub_cancel]
  · rw [if_neg hlt] at hsame
    have : shufCount w c q0.castSucc < shufCount w c i := by rw [hstep]; exact Nat.lt_succ_self _
    exact absurd (by rw [hsame] at this; exact Nat.lt_of_succ_lt this) hlt

/-- Forward map of the pure-`c` boundary bijection. -/
def pureColorFwd {n m : ℕ} (c : Bool) (w : ColorWord (n + 1) (m + 1) c) (i : Fin (n + 2))
    (hp : isPureColor (Nat.succ_pos n) c w.1 i) :
    ColorWord n m c × Fin (m + 2) :=
  (⟨delStep w.1 (pureDelIdx i), by
      have := delStep_card_eq w.1 (pureDelIdx i) c (pureDelIdx_color w.1 i hp)
      rw [w.2] at this; omega⟩,
   ⟨shufCount w.1 c i, Nat.lt_succ_of_le (le_trans (shufCount_le_card w.1 c i) (le_of_eq w.2))⟩)

lemma pureColorFwd_inj {n m : ℕ} (c : Bool)
    {w₁ w₂ : ColorWord (n + 1) (m + 1) c} {i₁ i₂ : Fin (n + 2)}
    (hp₁ : isPureColor (Nat.succ_pos n) c w₁.1 i₁)
    (hp₂ : isPureColor (Nat.succ_pos n) c w₂.1 i₂)
    (heq : pureColorFwd c w₁ i₁ hp₁ = pureColorFwd c w₂ i₂ hp₂) :
    (w₁, i₁) = (w₂, i₂) := by
  have hdel : delStep w₁.1 (pureDelIdx i₁) = delStep w₂.1 (pureDelIdx i₂) :=
    congrArg (fun p => p.1.1) heq
  have hk : shufCount w₁.1 c i₁ = shufCount w₂.1 c i₂ := congrArg (fun p => p.2.1) heq
  have hi_eq : i₁ = i₂ := by
    by_cases h0 : shufCount w₁.1 c i₁ = 0
    · exact Fin.ext (((pureColor_zero_iff w₁ i₁ hp₁).mp h0).trans
        ((pureColor_zero_iff w₂ i₂ hp₂).mp (hk ▸ h0)).symm)
    · by_cases hM : shufCount w₁.1 c i₁ = m + 1
      · exact Fin.ext (((pureColor_top_iff w₁ i₁ hp₁).mp hM).trans
          ((pureColor_top_iff w₂ i₂ hp₂).mp (hk ▸ hM)).symm)
      · have hi1_0 : 0 < i₁.1 := by
          by_contra h; exact h0 ((pureColor_zero_iff w₁ i₁ hp₁).mpr (by omega))
        have hi1_L : i₁.1 < n + 1 := by
          by_contra h; exact hM ((pureColor_top_iff w₁ i₁ hp₁).mpr (by omega))
        have hi2_0 : 0 < i₂.1 := by
          by_contra h; exact h0 (hk.trans ((pureColor_zero_iff w₂ i₂ hp₂).mpr (by omega)))
        have hi2_L : i₂.1 < n + 1 := by
          by_contra h; exact hM (hk.trans ((pureColor_top_iff w₂ i₂ hp₂).mpr (by omega)))
        have hp1' := pureColor_prev_prop w₁.1 i₁ hp₁ hi1_0 hi1_L
        have hp2' := pureColor_prev_prop w₂.1 i₂ hp₂ hi2_0 hi2_L
        rw [← hdel] at hp2'
        have hw'_card : (Finset.univ.filter (fun j : Fin n => delStep w₁.1 (pureDelIdx i₁) j = c)).card = m :=
          (pureColorFwd c w₁ i₁ hp₁).1.2
        have hlt_m : shufCount w₁.1 c i₁ - 1 < m := by
          have := shufCount_le_card w₁.1 c i₁; have hw := w₁.2; omega
        obtain ⟨u, _, hu⟩ := exists_unique_nth_color _ c hw'_card (shufCount w₁.1 c i₁ - 1) hlt_m
        have heq1 : (⟨i₁.1 - 1, by omega⟩ : Fin n) = u := hu _ hp1'
        have heq2 : (⟨i₂.1 - 1, by omega⟩ : Fin n) = u := hu _ ⟨hp2'.1, by rw [hp2'.2, ← hk]⟩
        have hval : i₁.1 - 1 = i₂.1 - 1 := congrArg Fin.val (heq1.trans heq2.symm)
        exact Fin.ext (by omega)
  subst hi_eq
  congr 1; apply Subtype.ext; ext j
  by_cases hj : j = pureDelIdx i₁
  · subst hj; exact (pureDelIdx_color w₁.1 i₁ hp₁).trans (pureDelIdx_color w₂.1 i₁ hp₂).symm
  · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun hdel t

lemma pureColorFwd_surj {n m : ℕ} (c : Bool) (w' : ColorWord n m c) (k : Fin (m + 2)) :
    ∃ (w : ColorWord (n + 1) (m + 1) c) (i : Fin (n + 2))
      (hp : isPureColor (Nat.succ_pos n) c w.1 i),
      pureColorFwd c w i hp = (w', k) := by
  by_cases h0 : k.1 = 0
  · let idx : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
    let w : ColorWord (n + 1) (m + 1) c := ⟨insStep w'.1 idx c, by rw [insStep_card_eq, w'.2]⟩
    let i : Fin (n + 2) := ⟨0, Nat.succ_pos _⟩
    have hp : isPureColor (Nat.succ_pos n) c w.1 i := Or.inl ⟨rfl, insStep_at_idx w'.1 idx c⟩
    refine ⟨w, i, hp, Prod.ext (Subtype.ext ?_) (Fin.ext ?_)⟩
    · have hidx : pureDelIdx i = idx := Fin.ext rfl
      dsimp only [pureColorFwd]; rw [hidx]; exact delStep_insStep w'.1 idx c
    · dsimp only [pureColorFwd]; unfold shufCount; simp [i, h0]
  · by_cases hM : k.1 = m + 1
    · let idx : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      let w : ColorWord (n + 1) (m + 1) c := ⟨insStep w'.1 idx c, by rw [insStep_card_eq, w'.2]⟩
      let i : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self _⟩
      have hp : isPureColor (Nat.succ_pos n) c w.1 i := Or.inr (Or.inl ⟨rfl, insStep_at_idx w'.1 idx c⟩)
      refine ⟨w, i, hp, Prod.ext (Subtype.ext ?_) (Fin.ext ?_)⟩
      · have hidx : pureDelIdx i = idx := Fin.ext (by simp [pureDelIdx, i, idx])
        dsimp only [pureColorFwd]; rw [hidx]; exact delStep_insStep w'.1 idx c
      · dsimp only [pureColorFwd]
        have h1 : shufCount w.1 c i = (Finset.univ.filter (fun j : Fin (n + 1) => w.1 j = c)).card := by
          unfold shufCount; congr 1; ext j; simp [i, j.2]
        rw [h1, w.2, hM]
    · have hk_lt : k.1 - 1 < m := by omega
      obtain ⟨pos, ⟨hpos_c, hpos_cnt⟩, _⟩ := exists_unique_nth_color w'.1 c w'.2 (k.1 - 1) hk_lt
      let idx : Fin (n + 1) := pos.succ
      let w : ColorWord (n + 1) (m + 1) c := ⟨insStep w'.1 idx c, by rw [insStep_card_eq, w'.2]⟩
      let i : Fin (n + 2) := idx.castSucc
      have hprev_eq : w.1 ⟨i.1 - 1, by omega⟩ = c := by
        have hs : idx.succAbove pos = ⟨i.1 - 1, by omega⟩ := by
          apply Fin.ext; simp [Fin.succAbove, Fin.lt_iff_val_lt_val, idx, i]
        have hdel : w.1 (idx.succAbove pos) = w'.1 pos := congrFun (delStep_insStep w'.1 idx c) pos
        rw [← hs]; exact hdel.trans hpos_c
      have hcur_eq : w.1 ⟨i.1, by simp [i, idx]⟩ = c := by
        have heq : (⟨i.1, by simp [i, idx]⟩ : Fin (n + 1)) = idx := Fin.ext rfl
        rw [heq]; exact insStep_at_idx w'.1 idx c
      have hp : isPureColor (Nat.succ_pos n) c w.1 i :=
        Or.inr (Or.inr ⟨by simp [i, idx], by simp [i, idx], hprev_eq, hcur_eq⟩)
      refine ⟨w, i, hp, Prod.ext (Subtype.ext ?_) (Fin.ext ?_)⟩
      · have hidx : pureDelIdx i = idx := Fin.ext (by simp [pureDelIdx, i, idx]; omega)
        dsimp only [pureColorFwd]; rw [hidx]; exact delStep_insStep w'.1 idx c
      · dsimp only [pureColorFwd]
        rw [insStep_shufCount_at_idx]
        have hstep := shufCount_succ w'.1 c pos
        rw [hpos_c, hpos_cnt] at hstep; simp only [↓reduceIte] at hstep
        change shufCount w'.1 c pos.succ = k.1
        omega

/-- General bijection for pure-`c` boundary faces of words of length `n + 1` with `m + 1` entries
equal to `c`. -/
lemma pureColor_sum_bij {α : Type} [AddCommMonoid α] {n m : ℕ} (c : Bool)
    (F : ColorWord (n + 1) (m + 1) c → Fin (n + 2) → α)
    (G : ColorWord n m c → Fin (m + 2) → α)
    (hFG : ∀ (w : ColorWord (n + 1) (m + 1) c) (i : Fin (n + 2))
             (hp : isPureColor (Nat.succ_pos n) c w.1 i),
             let y := pureColorFwd c w i hp
             F w i = G y.1 y.2) :
    ∑ x ∈ Finset.univ.filter (fun x : ColorWord (n + 1) (m + 1) c × Fin (n + 2) =>
        isPureColor (Nat.succ_pos n) c x.1.1 x.2), F x.1 x.2 =
    ∑ y : ColorWord n m c × Fin (m + 2), G y.1 y.2 := by
  refine Finset.sum_bij
    (fun x hx => pureColorFwd c x.1 x.2 (Finset.mem_filter.mp hx).2)
    (fun _ _ => Finset.mem_univ _)
    (fun x₁ h₁ x₂ h₂ heq => pureColorFwd_inj c (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 heq)
    (fun ⟨w', k⟩ _ => by
      obtain ⟨w, i, hp, h⟩ := pureColorFwd_surj c w' k
      exact ⟨(w, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, h⟩)
    (fun x hx => hFG x.1 x.2 (Finset.mem_filter.mp hx).2)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZCycle
