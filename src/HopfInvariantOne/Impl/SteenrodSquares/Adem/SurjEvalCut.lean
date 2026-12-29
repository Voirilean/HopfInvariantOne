import HopfInvariantOne.Impl.SteenrodSquares.Adem.SurjEvalCut1

/-!
# Evaluation of the Surjection Operad on Simplicial Cochains (Reverse Cut Map)

Part 5 of `SurjEval`:
- `blockOfIdx`, `blockOfIdx_bounds`, `ValidCompCut`
- `cutToTripleU`, `cutToTripleV`, `cutToTripleW`, `cutToTriple`, `triple_valid`
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Adem

open scoped BigOperators
open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares

attribute [local instance] Classical.propDecidable

/-! ### Part 5: Reverse map `(fA, fB, cut) → ValidCutTriple` and `triple_valid` -/

/-- The unique block `k` containing index `i < s + 1`, given monotone `f : Fin m → Fin (s + 2)`. -/
noncomputable def blockOfIdx {m s : ℕ} (f : Fin m → Fin (s + 2)) (i : Fin (s + 1)) : Fin (m + 1) :=
  ⟨(Finset.univ.filter fun c : Fin m => (f c).1 ≤ i.1).card, by
    have := Finset.card_le_univ (Finset.univ.filter fun c : Fin m => (f c).1 ≤ i.1)
    rw [Fintype.card_fin] at this; omega⟩

lemma blockOfIdx_bounds {m s : ℕ} {f : Fin m → Fin (s + 2)} (hf : Monotone f) (i : Fin (s + 1)) :
    splitLo f (blockOfIdx f i) ≤ i.1 ∧ i.1 < splitHi f (blockOfIdx f i) := by
  let S := Finset.univ.filter fun c : Fin m => (f c).1 ≤ i.1
  have hmem_iff : ∀ c : Fin m, c.1 < S.card ↔ (f c).1 ≤ i.1 := by
    intro c
    constructor
    · intro hlt
      by_contra hnot
      push_neg at hnot
      have hsub : S ⊆ Finset.univ.filter (fun x : Fin m => x.1 < c.1) := by
        intro x hx
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        by_contra hge
        have : (f c).1 ≤ (f x).1 := hf (by show c.1 ≤ x.1; omega)
        omega
      have hcard : (Finset.univ.filter fun x : Fin m => x.1 < c.1).card = c.1 := by
        trans (Finset.range c.1).card
        · refine Finset.card_bij (fun x _ => x.1)
            (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun y hy => ⟨⟨y, by have := Finset.mem_range.mp hy; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hy⟩, rfl⟩)
        · exact Finset.card_range c.1
      have := (Finset.card_le_card hsub).trans_eq hcard
      omega
    · intro hle
      have hsub : Finset.univ.filter (fun x : Fin m => x.1 ≤ c.1) ⊆ S := by
        intro x hx
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have h1 : (f x).1 ≤ (f c).1 := hf hx
        omega
      have hcard : (Finset.univ.filter fun x : Fin m => x.1 ≤ c.1).card = c.1 + 1 := by
        trans (Finset.range (c.1 + 1)).card
        · refine Finset.card_bij (fun x _ => x.1)
            (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2))
            (fun _ _ _ _ h => Fin.ext h)
            (fun y hy => ⟨⟨y, by have := Finset.mem_range.mp hy; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)⟩, rfl⟩)
        · exact Finset.card_range (c.1 + 1)
      have := Finset.card_le_card hsub
      omega
  have hScard : (blockOfIdx f i).1 = S.card := rfl
  constructor
  · unfold splitLo
    split_ifs with h0
    · exact Nat.zero_le _
    · have := (hmem_iff ⟨(blockOfIdx f i).1 - 1, by omega⟩).mp (by dsimp; omega)
      exact this
  · unfold splitHi
    split_ifs with hm
    · have := i.2; omega
    · by_contra hle
      push_neg at hle
      have := (hmem_iff ⟨(blockOfIdx f i).1, by omega⟩).mpr hle
      dsimp at this; omega

/-- The cut condition on `(fA, fB, cut)` for `compWord r s t fA fB` (with fixed length `r + s + t + 4`). -/
def ValidCompCut (r s t m : ℕ)
    (fA : Fin ((r + 1) / 2) → Fin (s + 2))
    (fB : Fin (r / 2) → Fin (t + 2))
    (cut : Fin (r + s + t + 5) → Fin (m + 1)) : Prop :=
  Monotone fA ∧ Monotone fB ∧ Monotone cut ∧
  cut ⟨0, Nat.succ_pos _⟩ = 0 ∧
  cut ⟨r + s + t + 4, Nat.lt_succ_self _⟩ = Fin.last m ∧
  (∀ (hlen : (compWord r s t fA fB).length = r + s + t + 4)
     (j j' : Fin (compWord r s t fA fB).length),
     j ≠ j' →
     (compWord r s t fA fB).get j = (compWord r s t fA fB).get j' →
     Disjoint (cutInterval (fun k => cut ⟨k.1, by omega⟩) j)
              (cutInterval (fun k => cut ⟨k.1, by omega⟩) j'))

lemma blockStart_le_total (r s t : ℕ)
    {fA : Fin ((r + 1) / 2) → Fin (s + 2)} (hfA : Monotone fA)
    {fB : Fin (r / 2) → Fin (t + 2)} (hfB : Monotone fB)
    (k : ℕ) (_hk : k ≤ r + 2) :
    blockStart r s t fA fB k ≤ r + s + t + 4 := by
  rw [← blockStart_total r s t hfA hfB]
  unfold blockStart
  apply Finset.sum_le_sum_of_subset
  intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega

/-- `u`-component extracted from a `ValidCompCut`. -/
def cutToTripleU {r s t m : ℕ}
    {fA : Fin ((r + 1) / 2) → Fin (s + 2)}
    {fB : Fin (r / 2) → Fin (t + 2)}
    {cut : Fin (r + s + t + 5) → Fin (m + 1)}
    (h : ValidCompCut r s t m fA fB cut) : Fin (r + 1) → Fin (m + 1) :=
  fun i => cut ⟨blockStart r s t fA fB (i.1 + 1), by
    have := blockStart_le_total r s t h.1 h.2.1 (i.1 + 1) (by omega); omega⟩

/-- `v`-component extracted from a `ValidCompCut`. -/
noncomputable def cutToTripleV {r s t m : ℕ}
    {fA : Fin ((r + 1) / 2) → Fin (s + 2)}
    {fB : Fin (r / 2) → Fin (t + 2)}
    {cut : Fin (r + s + t + 5) → Fin (m + 1)}
    (h : ValidCompCut r s t m fA fB cut) : Fin (s + 1) → Fin (m + 1) :=
  fun i =>
    let k := blockOfIdx fA i
    cut ⟨blockStart r s t fA fB (2 * k.1) + (i.1 - splitLo fA k + 1), by
      have hb := blockOfIdx_bounds h.1 i
      have hsucc := blockStart_succ r s t fA fB ⟨2 * k.1, by have := k.2; omega⟩
      have hlen_b : blockLen r s t fA fB ⟨2 * k.1, by have := k.2; omega⟩ =
          splitHi fA k - splitLo fA k + 1 := by
        dsimp [blockLen]; rw [dif_pos (by omega)]
        have hk_eq : (⟨2 * k.1 / 2, by have := k.2; omega⟩ : Fin ((r + 1) / 2 + 1)) = k :=
          Fin.ext (by dsimp; omega)
        rw [hk_eq]
      have hle := blockStart_le_total r s t h.1 h.2.1 (2 * k.1 + 1) (by have := k.2; omega)
      dsimp [k] at hb hsucc hlen_b hle ⊢; omega⟩

/-- `w`-component extracted from a `ValidCompCut`. -/
noncomputable def cutToTripleW {r s t m : ℕ}
    {fA : Fin ((r + 1) / 2) → Fin (s + 2)}
    {fB : Fin (r / 2) → Fin (t + 2)}
    {cut : Fin (r + s + t + 5) → Fin (m + 1)}
    (h : ValidCompCut r s t m fA fB cut) : Fin (t + 1) → Fin (m + 1) :=
  fun j =>
    let k := blockOfIdx fB j
    cut ⟨blockStart r s t fA fB (2 * k.1 + 1) + (j.1 - splitLo fB k + 1), by
      have hb := blockOfIdx_bounds h.2.1 j
      have hsucc := blockStart_succ r s t fA fB ⟨2 * k.1 + 1, by have := k.2; omega⟩
      have hlen_b : blockLen r s t fA fB ⟨2 * k.1 + 1, by have := k.2; omega⟩ =
          splitHi fB k - splitLo fB k + 1 := by
        dsimp [blockLen]; rw [dif_neg (by omega)]
        have hk_eq : (⟨(2 * k.1 + 1) / 2, by have := k.2; omega⟩ : Fin (r / 2 + 1)) = k :=
          Fin.ext (by dsimp; omega)
        rw [hk_eq]
      have hle := blockStart_le_total r s t h.1 h.2.1 (2 * k.1 + 1 + 1) (by have := k.2; omega)
      dsimp [k] at hb hsucc hlen_b hle ⊢; omega⟩

private lemma cutToTripleU_strictMono {r s t m : ℕ}
    {fA : Fin ((r + 1) / 2) → Fin (s + 2)}
    {fB : Fin (r / 2) → Fin (t + 2)}
    {cut : Fin (r + s + t + 5) → Fin (m + 1)}
    (h : ValidCompCut r s t m fA fB cut) : StrictMono (cutToTripleU h) := by
  have hfA := h.1
  have hfB := h.2.1
  have hmono := h.2.2.1
  have hlen := compWord_length r s t hfA hfB
  have hdisj := h.2.2.2.2.2 hlen
  have hst_le := blockStart_le_total r s t hfA hfB
  suffices ∀ (i : ℕ) (hi : i + 1 < r + 1), cutToTripleU h ⟨i, by omega⟩ < cutToTripleU h ⟨i + 1, hi⟩ by
    intro a b hab
    have hgen : ∀ (d : ℕ) (a : ℕ) (ha : a + d + 1 < r + 1),
        cutToTripleU h ⟨a, by omega⟩ < cutToTripleU h ⟨a + d + 1, ha⟩ := by
      intro d
      induction d with
      | zero => intro a ha; exact this a ha
      | succ d ih => intro a ha; exact (ih a (by omega)).trans (this (a + d + 1) ha)
    have := hgen (b.1 - a.1 - 1) a.1 (by have := b.2; omega)
    have heq : (⟨a.1 + (b.1 - a.1 - 1) + 1, by have := b.2; omega⟩ : Fin (r + 1)) = b := by
      apply Fin.ext; dsimp; omega
    simpa [heq] using this
  intro i hi
  let b1 : Fin (r + 2) := ⟨i, by omega⟩
  let b2 : Fin (r + 2) := ⟨i + 2, by omega⟩
  let d1 := blockLen r s t fA fB b1 - 1
  have hd1 : d1 < blockLen r s t fA fB b1 := by dsimp [d1, blockLen]; split_ifs <;> omega
  have hd2 : 0 < blockLen r s t fA fB b2 := by dsimp [blockLen]; split_ifs <;> omega
  have hpos1 : blockStart r s t fA fB b1.1 + d1 < (compWord r s t fA fB).length := by
    rw [hlen]; have := blockStart_succ r s t fA fB b1; have := hst_le (b1.1 + 1) (by omega); omega
  have hpos2 : blockStart r s t fA fB b2.1 + 0 < (compWord r s t fA fB).length := by
    rw [hlen]; have := blockStart_succ r s t fA fB b2; have := hst_le (b2.1 + 1) (by omega); omega
  let j1 : Fin (compWord r s t fA fB).length := ⟨blockStart r s t fA fB b1.1 + d1, hpos1⟩
  let j2 : Fin (compWord r s t fA fB).length := ⟨blockStart r s t fA fB b2.1 + 0, hpos2⟩
  have hne : j1 ≠ j2 := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [j1, j2, b1, b2, d1] at hval
    have hsucc1 := blockStart_succ r s t fA fB b1
    have hsucc2 := blockStart_succ r s t fA fB ⟨i + 1, by omega⟩
    dsimp [b1] at hsucc1 hsucc2
    have hlen_mid : 0 < blockLen r s t fA fB ⟨i + 1, by omega⟩ := by
      dsimp [blockLen]; split_ifs <;> omega
    have heq2 : i + 1 + 1 = i + 2 := rfl
    rw [heq2] at hsucc2
    linarith [hval, hsucc1, hsucc2, hlen_mid, hd1]
  have hsame : (compWord r s t fA fB).get j1 = (compWord r s t fA fB).get j2 := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    have hg1 := compWord_getElem r s t hfA hfB b1 d1 hd1 hpos1
    have hg2 := compWord_getElem r s t hfA hfB b2 0 hd2 hpos2
    refine hg1.trans (Eq.trans ?_ hg2.symm)
    by_cases he : i % 2 = 0
    · have he2 : (i + 2) % 2 = 0 := by omega
      dsimp only [b1, b2]
      simp only [he, he2, ↓reduceDIte, add_zero]
      have heq_idx : splitLo fA ⟨i / 2, by omega⟩ + d1 = splitLo fA ⟨(i + 2) / 2, by omega⟩ := by
        dsimp [d1, blockLen, b1]; simp only [he, ↓reduceDIte]
        have hle := splitLo_le_splitHi (Nat.succ_pos _) hfA ⟨i / 2, by omega⟩
        have hhi_eq : splitHi fA ⟨i / 2, by omega⟩ = splitLo fA ⟨(i + 2) / 2, by omega⟩ := by
          unfold splitHi splitLo
          have h1 : i / 2 ≠ (r + 1) / 2 := by omega
          have h2 : (i + 2) / 2 ≠ 0 := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact congrArg (fun x => (fA x).1) (Fin.ext (by dsimp only; omega))
        omega
      exact congrArg (fun n => if n % 2 = 0 then f0 else f1) heq_idx
    · have he2 : ¬ (i + 2) % 2 = 0 := by omega
      dsimp only [b1, b2]
      simp only [he, he2, ↓reduceDIte, add_zero]
      have heq_idx : splitLo fB ⟨i / 2, by omega⟩ + d1 = splitLo fB ⟨(i + 2) / 2, by omega⟩ := by
        dsimp [d1, blockLen, b1]; simp only [he, ↓reduceDIte]
        have hle := splitLo_le_splitHi (Nat.succ_pos _) hfB ⟨i / 2, by omega⟩
        have hhi_eq : splitHi fB ⟨i / 2, by omega⟩ = splitLo fB ⟨(i + 2) / 2, by omega⟩ := by
          unfold splitHi splitLo
          have h1 : i / 2 ≠ r / 2 := by omega
          have h2 : (i + 2) / 2 ≠ 0 := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact congrArg (fun x => (fB x).1) (Fin.ext (by dsimp only; omega))
        omega
      exact congrArg (fun n => if n % 2 = 0 then f2 else f3) heq_idx
  have hd := hdisj j1 j2 hne hsame
  have hsucc1 : j1.succ.1 = blockStart r s t fA fB (i + 1) := by
    have hs := blockStart_succ r s t fA fB b1
    have hlen1 : 0 < blockLen r s t fA fB b1 := by dsimp [blockLen]; split_ifs <;> omega
    dsimp [j1, d1, b1] at hs hlen1 ⊢; omega
  have hcast2 : j2.castSucc.1 = blockStart r s t fA fB (i + 2) := rfl
  by_contra hge
  push_neg at hge
  have hle_u : cutToTripleU h ⟨i, by omega⟩ ≤ cutToTripleU h ⟨i + 1, hi⟩ := hmono (by
    show blockStart r s t fA fB (i + 1) ≤ blockStart r s t fA fB (i + 2)
    have hs : blockStart r s t fA fB (i + 2) =
        blockStart r s t fA fB (i + 1) + blockLen r s t fA fB ⟨i + 1, by omega⟩ :=
      blockStart_succ r s t fA fB ⟨i + 1, by omega⟩
    omega)
  have heq_u : cutToTripleU h ⟨i, by omega⟩ = cutToTripleU h ⟨i + 1, hi⟩ := le_antisymm hle_u hge
  have hmem1 : cutToTripleU h ⟨i, by omega⟩ ∈ cutInterval (fun k => cut ⟨k.1, by omega⟩) j1 := by
    simp only [cutInterval, Finset.mem_filter, Finset.mem_univ, true_and]
    have hright : cut ⟨j1.succ.1, by omega⟩ = cutToTripleU h ⟨i, by omega⟩ := by
      dsimp [cutToTripleU]; congr 1; exact Fin.ext hsucc1
    exact ⟨(hmono (Nat.le_succ _)).trans_eq hright, le_of_eq hright.symm⟩
  have hmem2 : cutToTripleU h ⟨i, by omega⟩ ∈ cutInterval (fun k => cut ⟨k.1, by omega⟩) j2 := by
    simp only [cutInterval, Finset.mem_filter, Finset.mem_univ, true_and]
    have hleft : cut ⟨j2.castSucc.1, by omega⟩ = cutToTripleU h ⟨i, by omega⟩ :=
      (congrArg cut (Fin.ext hcast2)).trans heq_u.symm
    exact ⟨le_of_eq hleft, hleft.symm.trans_le (hmono (Nat.le_succ _))⟩
  exact Finset.disjoint_left.mp hd hmem1 hmem2

private lemma cutToTripleV_strictMono {r s t m : ℕ}
    {fA : Fin ((r + 1) / 2) → Fin (s + 2)}
    {fB : Fin (r / 2) → Fin (t + 2)}
    {cut : Fin (r + s + t + 5) → Fin (m + 1)}
    (h : ValidCompCut r s t m fA fB cut) : StrictMono (cutToTripleV h) := by
  have hfA := h.1
  have hfB := h.2.1
  have hmono := h.2.2.1
  have hlen := compWord_length r s t hfA hfB
  have hdisj := h.2.2.2.2.2 hlen
  have hst_le := blockStart_le_total r s t hfA hfB
  have hu_strict := cutToTripleU_strictMono h
  suffices ∀ (i : ℕ) (hi : i + 1 < s + 1), cutToTripleV h ⟨i, by omega⟩ < cutToTripleV h ⟨i + 1, hi⟩ by
    intro a b hab
    have hgen : ∀ (d : ℕ) (a : ℕ) (ha : a + d + 1 < s + 1),
        cutToTripleV h ⟨a, by omega⟩ < cutToTripleV h ⟨a + d + 1, ha⟩ := by
      intro d
      induction d with
      | zero => intro a ha; exact this a ha
      | succ d ih => intro a ha; exact (ih a (by omega)).trans (this (a + d + 1) ha)
    have := hgen (b.1 - a.1 - 1) a.1 (by have := b.2; omega)
    have heq : (⟨a.1 + (b.1 - a.1 - 1) + 1, by have := b.2; omega⟩ : Fin (s + 1)) = b := by
      apply Fin.ext; dsimp; omega
    simpa [heq] using this
  intro i hi
  let k1 := blockOfIdx fA ⟨i, by omega⟩
  let k2 := blockOfIdx fA ⟨i + 1, hi⟩
  have hb1 : splitLo fA k1 ≤ i ∧ i < splitHi fA k1 := blockOfIdx_bounds hfA ⟨i, by omega⟩
  have hb2 : splitLo fA k2 ≤ i + 1 ∧ i + 1 < splitHi fA k2 := blockOfIdx_bounds hfA ⟨i + 1, hi⟩
  by_cases hk : k1 = k2
  · let b : Fin (r + 2) := ⟨2 * k1.1, by omega⟩
    let d1 := i - splitLo fA k1
    have hlen_b : blockLen r s t fA fB b = splitHi fA k1 - splitLo fA k1 + 1 := by
      dsimp [blockLen, b]; rw [dif_pos (by omega)]
      have hk_eq : (⟨2 * k1.1 / 2, by omega⟩ : Fin ((r + 1) / 2 + 1)) = k1 := Fin.ext (by dsimp; omega)
      rw [hk_eq]
    have hd1 : d1 < blockLen r s t fA fB b := by omega
    have hd2 : d1 + 2 < blockLen r s t fA fB b := by rw [← hk] at hb2; omega
    have hpos1 : blockStart r s t fA fB b.1 + d1 < (compWord r s t fA fB).length := by
      rw [hlen]; have := blockStart_succ r s t fA fB b; have := hst_le (b.1 + 1) (by omega); omega
    have hpos2 : blockStart r s t fA fB b.1 + (d1 + 2) < (compWord r s t fA fB).length := by
      rw [hlen]; have := blockStart_succ r s t fA fB b; have := hst_le (b.1 + 1) (by omega); omega
    let j1 : Fin (compWord r s t fA fB).length := ⟨blockStart r s t fA fB b.1 + d1, hpos1⟩
    let j2 : Fin (compWord r s t fA fB).length := ⟨blockStart r s t fA fB b.1 + (d1 + 2), hpos2⟩
    have hne : j1 ≠ j2 := by intro h; have := congrArg Fin.val h; dsimp [j1, j2] at this; omega
    have hsame : (compWord r s t fA fB).get j1 = (compWord r s t fA fB).get j2 := by
      rw [List.get_eq_getElem, List.get_eq_getElem]
      have hg1 := compWord_getElem r s t hfA hfB b d1 hd1 hpos1
      have hg2 := compWord_getElem r s t hfA hfB b (d1 + 2) hd2 hpos2
      refine hg1.trans (Eq.trans ?_ hg2.symm)
      have he : b.1 % 2 = 0 := by dsimp [b]; omega
      rw [dif_pos he, dif_pos he]
      exact congrArg (fun k => if k = 0 then f0 else f1) (by omega)
    have hd := hdisj j1 j2 hne hsame
    have h1_eq : cut ⟨j1.succ.1, by omega⟩ = cutToTripleV h ⟨i, by omega⟩ :=
      congrArg cut (Fin.ext (by show blockStart r s t fA fB b.1 + d1 + 1 = blockStart r s t fA fB (2 * k1.1) + (i - splitLo fA k1 + 1); dsimp [b, d1]; omega))
    have h2_eq : cut ⟨j2.castSucc.1, by omega⟩ = cutToTripleV h ⟨i + 1, hi⟩ := by
      dsimp [cutToTripleV, j2, b, d1]; congr 1; apply Fin.ext; dsimp
      change blockStart r s t fA fB (2 * k1.1) + (i - splitLo fA k1 + 2) =
        blockStart r s t fA fB (2 * k2.1) + (i + 1 - splitLo fA k2 + 1)
      rw [← hk]; omega
    by_contra hge
    push_neg at hge
    have hle_v : cutToTripleV h ⟨i, by omega⟩ ≤ cutToTripleV h ⟨i + 1, hi⟩ :=
      h1_eq.symm.trans_le ((hmono (by show j1.1 + 1 ≤ j2.1; dsimp [j1, j2]; omega)).trans_eq h2_eq)
    have heq_v : cutToTripleV h ⟨i, by omega⟩ = cutToTripleV h ⟨i + 1, hi⟩ := le_antisymm hle_v hge
    have hmem1 : cutToTripleV h ⟨i, by omega⟩ ∈ cutInterval (fun k => cut ⟨k.1, by omega⟩) j1 := by
      simp only [cutInterval, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hmono (Nat.le_succ _)).trans_eq h1_eq, le_of_eq h1_eq.symm⟩
    have hmem2 : cutToTripleV h ⟨i, by omega⟩ ∈ cutInterval (fun k => cut ⟨k.1, by omega⟩) j2 := by
      simp only [cutInterval, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨le_of_eq (h2_eq.trans heq_v.symm), (h2_eq.trans heq_v.symm).symm.trans_le (hmono (Nat.le_succ _))⟩
    exact Finset.disjoint_left.mp hd hmem1 hmem2
  · have hk_lt : k1.1 < k2.1 := by
      have hle : k1.1 ≤ k2.1 := by
        dsimp only [k1, k2, blockOfIdx]
        exact Finset.card_le_card fun c hc => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; omega
      have : k1.1 ≠ k2.1 := fun h => hk (Fin.ext h)
      omega
    have hv1_le : cutToTripleV h ⟨i, by omega⟩ ≤ cutToTripleU h ⟨2 * k1.1, by omega⟩ := hmono (by
      show blockStart r s t fA fB (2 * k1.1) + (i - splitLo fA k1 + 1) ≤
        blockStart r s t fA fB (2 * k1.1 + 1)
      rw [blockStart_succ r s t fA fB ⟨2 * k1.1, by omega⟩]
      dsimp [blockLen]; rw [dif_pos (by omega)]
      have hk_eq : (⟨2 * k1.1 / 2, by omega⟩ : Fin ((r + 1) / 2 + 1)) = k1 := Fin.ext (by dsimp; omega)
      rw [hk_eq]; omega)
    have hu_lt : cutToTripleU h ⟨2 * k1.1, by omega⟩ < cutToTripleU h ⟨2 * k2.1 - 1, by omega⟩ :=
      hu_strict (by show 2 * k1.1 < 2 * k2.1 - 1; omega)
    have hu_le : cutToTripleU h ⟨2 * k2.1 - 1, by omega⟩ ≤ cutToTripleV h ⟨i + 1, hi⟩ := hmono (by
      show blockStart r s t fA fB (2 * k2.1 - 1 + 1) ≤
        blockStart r s t fA fB (2 * k2.1) + (i + 1 - splitLo fA k2 + 1)
      rw [show 2 * k2.1 - 1 + 1 = 2 * k2.1 by omega]; omega)
    exact lt_of_le_of_lt hv1_le (lt_of_lt_of_le hu_lt hu_le)

private lemma cutToTripleW_strictMono {r s t m : ℕ}
    {fA : Fin ((r + 1) / 2) → Fin (s + 2)}
    {fB : Fin (r / 2) → Fin (t + 2)}
    {cut : Fin (r + s + t + 5) → Fin (m + 1)}
    (h : ValidCompCut r s t m fA fB cut) : StrictMono (cutToTripleW h) := by
  have hfA := h.1
  have hfB := h.2.1
  have hmono := h.2.2.1
  have hlen := compWord_length r s t hfA hfB
  have hdisj := h.2.2.2.2.2 hlen
  have hst_le := blockStart_le_total r s t hfA hfB
  have hu_strict := cutToTripleU_strictMono h
  suffices ∀ (j : ℕ) (hj : j + 1 < t + 1), cutToTripleW h ⟨j, by omega⟩ < cutToTripleW h ⟨j + 1, hj⟩ by
    intro a b hab
    have hgen : ∀ (d : ℕ) (a : ℕ) (ha : a + d + 1 < t + 1),
        cutToTripleW h ⟨a, by omega⟩ < cutToTripleW h ⟨a + d + 1, ha⟩ := by
      intro d
      induction d with
      | zero => intro a ha; exact this a ha
      | succ d ih => intro a ha; exact (ih a (by omega)).trans (this (a + d + 1) ha)
    have := hgen (b.1 - a.1 - 1) a.1 (by have := b.2; omega)
    have heq : (⟨a.1 + (b.1 - a.1 - 1) + 1, by have := b.2; omega⟩ : Fin (t + 1)) = b := by
      apply Fin.ext; dsimp; omega
    simpa [heq] using this
  intro j hj
  let k1 := blockOfIdx fB ⟨j, by omega⟩
  let k2 := blockOfIdx fB ⟨j + 1, hj⟩
  have hb1 : splitLo fB k1 ≤ j ∧ j < splitHi fB k1 := blockOfIdx_bounds hfB ⟨j, by omega⟩
  have hb2 : splitLo fB k2 ≤ j + 1 ∧ j + 1 < splitHi fB k2 := blockOfIdx_bounds hfB ⟨j + 1, hj⟩
  by_cases hk : k1 = k2
  · let b : Fin (r + 2) := ⟨2 * k1.1 + 1, by omega⟩
    let d1 := j - splitLo fB k1
    have hlen_b : blockLen r s t fA fB b = splitHi fB k1 - splitLo fB k1 + 1 := by
      dsimp [blockLen, b]; rw [dif_neg (by omega)]
      have hk_eq : (⟨(2 * k1.1 + 1) / 2, by omega⟩ : Fin (r / 2 + 1)) = k1 := Fin.ext (by dsimp; omega)
      rw [hk_eq]
    have hd1 : d1 < blockLen r s t fA fB b := by omega
    have hd2 : d1 + 2 < blockLen r s t fA fB b := by rw [← hk] at hb2; omega
    have hpos1 : blockStart r s t fA fB b.1 + d1 < (compWord r s t fA fB).length := by
      rw [hlen]; have := blockStart_succ r s t fA fB b; have := hst_le (b.1 + 1) (by omega); omega
    have hpos2 : blockStart r s t fA fB b.1 + (d1 + 2) < (compWord r s t fA fB).length := by
      rw [hlen]; have := blockStart_succ r s t fA fB b; have := hst_le (b.1 + 1) (by omega); omega
    let j1 : Fin (compWord r s t fA fB).length := ⟨blockStart r s t fA fB b.1 + d1, hpos1⟩
    let j2 : Fin (compWord r s t fA fB).length := ⟨blockStart r s t fA fB b.1 + (d1 + 2), hpos2⟩
    have hne : j1 ≠ j2 := by intro h; have := congrArg Fin.val h; dsimp [j1, j2] at this; omega
    have hsame : (compWord r s t fA fB).get j1 = (compWord r s t fA fB).get j2 := by
      rw [List.get_eq_getElem, List.get_eq_getElem]
      have hg1 := compWord_getElem r s t hfA hfB b d1 hd1 hpos1
      have hg2 := compWord_getElem r s t hfA hfB b (d1 + 2) hd2 hpos2
      refine hg1.trans (Eq.trans ?_ hg2.symm)
      have ho : b.1 % 2 ≠ 0 := by dsimp [b]; omega
      rw [dif_neg ho, dif_neg ho]
      exact congrArg (fun k => if k = 0 then f2 else f3) (by omega)
    have hd := hdisj j1 j2 hne hsame
    have h1_eq : cut ⟨j1.succ.1, by omega⟩ = cutToTripleW h ⟨j, by omega⟩ :=
      congrArg cut (Fin.ext (by show blockStart r s t fA fB b.1 + d1 + 1 = blockStart r s t fA fB (2 * k1.1 + 1) + (j - splitLo fB k1 + 1); dsimp [b, d1]; omega))
    have h2_eq : cut ⟨j2.castSucc.1, by omega⟩ = cutToTripleW h ⟨j + 1, hj⟩ := by
      dsimp [cutToTripleW, j2, b, d1]; congr 1; apply Fin.ext; dsimp
      change blockStart r s t fA fB (2 * k1.1 + 1) + (j - splitLo fB k1 + 2) =
        blockStart r s t fA fB (2 * k2.1 + 1) + (j + 1 - splitLo fB k2 + 1)
      rw [← hk]; omega
    by_contra hge
    push_neg at hge
    have hle_w : cutToTripleW h ⟨j, by omega⟩ ≤ cutToTripleW h ⟨j + 1, hj⟩ :=
      h1_eq.symm.trans_le ((hmono (by show j1.1 + 1 ≤ j2.1; dsimp [j1, j2]; omega)).trans_eq h2_eq)
    have heq_w : cutToTripleW h ⟨j, by omega⟩ = cutToTripleW h ⟨j + 1, hj⟩ := le_antisymm hle_w hge
    have hmem1 : cutToTripleW h ⟨j, by omega⟩ ∈ cutInterval (fun k => cut ⟨k.1, by omega⟩) j1 := by
      simp only [cutInterval, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hmono (Nat.le_succ _)).trans_eq h1_eq, le_of_eq h1_eq.symm⟩
    have hmem2 : cutToTripleW h ⟨j, by omega⟩ ∈ cutInterval (fun k => cut ⟨k.1, by omega⟩) j2 := by
      simp only [cutInterval, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨le_of_eq (h2_eq.trans heq_w.symm), (h2_eq.trans heq_w.symm).symm.trans_le (hmono (Nat.le_succ _))⟩
    exact Finset.disjoint_left.mp hd hmem1 hmem2
  · have hk_lt : k1.1 < k2.1 := by
      have hle : k1.1 ≤ k2.1 := by
        dsimp only [k1, k2, blockOfIdx]
        exact Finset.card_le_card fun c hc => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; omega
      have : k1.1 ≠ k2.1 := fun h => hk (Fin.ext h)
      omega
    have hw1_le : cutToTripleW h ⟨j, by omega⟩ ≤ cutToTripleU h ⟨2 * k1.1 + 1, by omega⟩ := hmono (by
      show blockStart r s t fA fB (2 * k1.1 + 1) + (j - splitLo fB k1 + 1) ≤
        blockStart r s t fA fB (2 * k1.1 + 2)
      rw [blockStart_succ r s t fA fB ⟨2 * k1.1 + 1, by omega⟩]
      dsimp [blockLen]; rw [dif_neg (by omega)]
      have hk_eq : (⟨(2 * k1.1 + 1) / 2, by omega⟩ : Fin (r / 2 + 1)) = k1 := Fin.ext (by dsimp; omega)
      rw [hk_eq]; omega)
    have hu_lt : cutToTripleU h ⟨2 * k1.1 + 1, by omega⟩ < cutToTripleU h ⟨2 * k2.1, by omega⟩ :=
      hu_strict (by show 2 * k1.1 + 1 < 2 * k2.1; omega)
    have hu_le : cutToTripleU h ⟨2 * k2.1, by omega⟩ ≤ cutToTripleW h ⟨j + 1, hj⟩ := hmono (by
      show blockStart r s t fA fB (2 * k2.1 + 1) ≤
        blockStart r s t fA fB (2 * k2.1 + 1) + (j + 1 - splitLo fB k2 + 1)
      omega)
    exact lt_of_le_of_lt hw1_le (lt_of_lt_of_le hu_lt hu_le)

private lemma cutToTriple_blockBound {r s t m : ℕ}
    {fA : Fin ((r + 1) / 2) → Fin (s + 2)}
    {fB : Fin (r / 2) → Fin (t + 2)}
    {cut : Fin (r + s + t + 5) → Fin (m + 1)}
    (h : ValidCompCut r s t m fA fB cut) (b : ℕ) (hb : b ≤ r + 2) :
    blockBound (cutToTripleU h) b =
      cut ⟨blockStart r s t fA fB b, by have := blockStart_le_total r s t h.1 h.2.1 b hb; omega⟩ := by
  have htot := blockStart_total r s t h.1 h.2.1
  unfold blockBound
  split_ifs with hb0 hblt
  · subst hb0; exact h.2.2.2.1.symm.trans (congrArg cut (Fin.ext (blockStart_zero r s t fA fB).symm))
  · dsimp [cutToTripleU]; congr 1; exact Fin.ext (by dsimp; rw [show b - 1 + 1 = b by omega])
  · have hbeq : b = r + 2 := by omega
    subst hbeq; exact h.2.2.2.2.1.symm.trans (congrArg cut (Fin.ext htot.symm))

private lemma cutToTripleV_mem {r s t m : ℕ}
    {fA : Fin ((r + 1) / 2) → Fin (s + 2)}
    {fB : Fin (r / 2) → Fin (t + 2)}
    {cut : Fin (r + s + t + 5) → Fin (m + 1)}
    (h : ValidCompCut r s t m fA fB cut) (i : Fin (s + 1)) :
    cutToTripleV h i ∈ cupIFirstSet r m (cutToTripleU h) := by
  rw [mem_cupIFirstSet_iff_blockBound]
  let k := blockOfIdx fA i
  have hb : splitLo fA k ≤ i.1 ∧ i.1 < splitHi fA k := blockOfIdx_bounds h.1 i
  refine ⟨k, ?_, ?_⟩
  · rw [cutToTriple_blockBound h (2 * k.1) (by omega)]
    exact h.2.2.1 (by show blockStart r s t fA fB (2 * k.1) ≤ blockStart r s t fA fB (2 * k.1) + (i.1 - splitLo fA k + 1); omega)
  · rw [cutToTriple_blockBound h (2 * k.1 + 1) (by omega)]
    exact h.2.2.1 (by
      show blockStart r s t fA fB (2 * k.1) + (i.1 - splitLo fA k + 1) ≤
        blockStart r s t fA fB (2 * k.1 + 1)
      rw [blockStart_succ r s t fA fB ⟨2 * k.1, by omega⟩]
      dsimp [blockLen]; rw [dif_pos (by omega)]
      have hk_eq : (⟨2 * k.1 / 2, by omega⟩ : Fin ((r + 1) / 2 + 1)) = k := Fin.ext (by dsimp; omega)
      rw [hk_eq]; omega)

private lemma cutToTripleW_mem {r s t m : ℕ}
    {fA : Fin ((r + 1) / 2) → Fin (s + 2)}
    {fB : Fin (r / 2) → Fin (t + 2)}
    {cut : Fin (r + s + t + 5) → Fin (m + 1)}
    (h : ValidCompCut r s t m fA fB cut) (j : Fin (t + 1)) :
    cutToTripleW h j ∈ cupISecondSet r m (cutToTripleU h) := by
  rw [mem_cupISecondSet_iff_blockBound]
  let k := blockOfIdx fB j
  have hb : splitLo fB k ≤ j.1 ∧ j.1 < splitHi fB k := blockOfIdx_bounds h.2.1 j
  refine ⟨k, ?_, ?_⟩
  · rw [cutToTriple_blockBound h (2 * k.1 + 1) (by omega)]
    exact h.2.2.1 (by show blockStart r s t fA fB (2 * k.1 + 1) ≤ blockStart r s t fA fB (2 * k.1 + 1) + (j.1 - splitLo fB k + 1); omega)
  · rw [cutToTriple_blockBound h (2 * k.1 + 2) (by omega)]
    exact h.2.2.1 (by
      show blockStart r s t fA fB (2 * k.1 + 1) + (j.1 - splitLo fB k + 1) ≤
        blockStart r s t fA fB (2 * k.1 + 2)
      rw [blockStart_succ r s t fA fB ⟨2 * k.1 + 1, by omega⟩]
      dsimp [blockLen]; rw [dif_neg (by omega)]
      have hk_eq : (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin (r / 2 + 1)) = k := Fin.ext (by dsimp; omega)
      rw [hk_eq]; omega)

/-- Extract `ValidCutTriple` from a valid `(fA, fB, cut)`. -/
noncomputable def cutToTriple {r s t m : ℕ}
    {fA : Fin ((r + 1) / 2) → Fin (s + 2)}
    {fB : Fin (r / 2) → Fin (t + 2)}
    {cut : Fin (r + s + t + 5) → Fin (m + 1)}
    (h : ValidCompCut r s t m fA fB cut) : ValidCutTriple r s t m :=
  ⟨cutToTripleU h, cutToTripleV h, cutToTripleW h,
   cutToTripleU_strictMono h, cutToTripleV_strictMono h, cutToTripleW_strictMono h,
   cutToTripleV_mem h, cutToTripleW_mem h⟩

lemma triple_valid {r s t m : ℕ} (T : ValidCutTriple r s t m) :
    ValidCompCut r s t m (tripleFA T) (tripleFB T) (tripleCut T) := by
  refine ⟨tripleFA_mono T, tripleFB_mono T, tripleCut_mono T, ?_, ?_, ?_⟩
  · have h := tripleCut_at_blockStart T 0 (Nat.zero_le _) (by rw [blockStart_zero]; exact Nat.succ_pos _)
    simpa [blockStart_zero, blockBound] using h
  · have htot := blockStart_total r s t (tripleFA_mono T) (tripleFB_mono T)
    have h := tripleCut_at_blockStart T (r + 2) le_rfl (by rw [htot]; exact Nat.lt_succ_self _)
    have hbound : blockBound T.u (r + 2) = Fin.last m := by
      unfold blockBound; rw [dif_neg (by omega), dif_neg (by omega)]
    rw [hbound] at h
    convert h using 2; exact Fin.ext htot.symm
  · intro hlen j j' hne hget
    exact tripleCut_disjoint T hlen j j' hne hget

end HopfInvariantOne.Impl.SteenrodSquares.Adem
