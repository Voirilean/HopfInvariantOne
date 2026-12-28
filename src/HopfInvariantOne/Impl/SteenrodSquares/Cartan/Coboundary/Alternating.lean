import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitnessAux

/-!
# Evaluation of concatenated alternating words as the cut sum of `cartanDefectComb`

This module proves `concatSum_eq_cartanTerm2`: for `K ≤ p + q` and `0 < p + q + K`, the sum over
`d = 0, …, p + q - K` of `wordAction (alt01 d ++ alt23 (p + q - K - d))` equals `cartanTerm2`,
corresponding to the cut-vector expansion of Lemma 4, equation (8) of Medina-Mardones
(`arXiv:1907.12113`).
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary

open scoped BigOperators
open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ### Index helpers for `Fin (d + 3)` -/

/-- Interior index `k + 1` in `Fin (d + 3)` for `k : Fin (d + 1)`. -/
private abbrev mid {d : ℕ} (k : Fin (d + 1)) : Fin (d + 3) :=
  ⟨k.val + 1, by omega⟩

/-- Final index `d + 2` in `Fin (d + 3)`. -/
private abbrev lastIdx (d : ℕ) : Fin (d + 3) :=
  ⟨d + 2, by omega⟩

/-! ### Alternating cut sequences and `d`-regular pairs -/

/-- A valid alternating cut sequence of degree `d` on the interval `[lo, hi]` in `Fin N`:
monotone, starting at `lo`, ending at `hi`, with strictly increasing interior cuts. -/
private def IsAltCut {N : ℕ} (d : ℕ) (lo hi : Fin N) (u : Fin (d + 3) → Fin N) : Prop :=
  Monotone u ∧ u 0 = lo ∧ u (lastIdx d) = hi ∧
    ∀ k₁ k₂ : Fin (d + 1), k₁ < k₂ → u (mid k₁) < u (mid k₂)

/-- The union of even (`parity = 0`) or odd (`parity = 1`) intervals of a cut sequence `u`. -/
private def altSet {N : ℕ} {d : ℕ} (u : Fin (d + 3) → Fin N) (parity : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun x : Fin N =>
    ∃ j : Fin (d + 2), j.val % 2 = parity ∧ u j.castSucc ≤ x ∧ x ≤ u j.succ)

private lemma altSet_union {N d : ℕ} {lo hi : Fin N} {u : Fin (d + 3) → Fin N}
    (hu : IsAltCut d lo hi u) :
    altSet u 0 ∪ altSet u 1 = Finset.univ.filter (fun x : Fin N => lo ≤ x ∧ x ≤ hi) := by
  ext x
  simp only [Finset.mem_union, altSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j, _, h1, h2⟩ | ⟨j, _, h1, h2⟩)
    · exact ⟨hu.2.1 ▸ (hu.1 (Fin.zero_le j.castSucc)).trans h1,
        h2.trans ((hu.1 (show j.succ ≤ lastIdx d by simp [Fin.le_def]; omega)).trans
          (le_of_eq hu.2.2.1))⟩
    · exact ⟨hu.2.1 ▸ (hu.1 (Fin.zero_le j.castSucc)).trans h1,
        h2.trans ((hu.1 (show j.succ ≤ lastIdx d by simp [Fin.le_def]; omega)).trans
          (le_of_eq hu.2.2.1))⟩
  · rintro ⟨hlo, hhi⟩
    let S : Finset (Fin (d + 3)) := Finset.univ.filter (fun r => u r ≤ x)
    have h0S : (0 : Fin (d + 3)) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hu.2.1.le.trans hlo
    let m : Fin (d + 3) := S.max' ⟨0, h0S⟩
    have hm_le : u m ≤ x := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
    have hj_ex : ∃ j : Fin (d + 2), u j.castSucc ≤ x ∧ x ≤ u j.succ := by
      by_cases hm : m.val < d + 2
      · refine ⟨⟨m.val, hm⟩, hm_le, ?_⟩
        by_contra hlt
        push_neg at hlt
        have hmem : (⟨m.val + 1, by omega⟩ : Fin (d + 3)) ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact le_of_lt hlt
        have hle := S.le_max' ⟨m.val + 1, by omega⟩ hmem
        have : m.val + 1 ≤ m.val := hle
        omega
      · have hmeq : m = lastIdx d := Fin.ext (by dsimp only [lastIdx]; omega)
        refine ⟨⟨d + 1, by omega⟩, ?_, ?_⟩
        · exact (hu.1 (show (⟨d + 1, by omega⟩ : Fin (d + 3)) ≤ m by
            rw [Fin.le_def, hmeq]; dsimp only [lastIdx]; omega)).trans hm_le
        · have hsucc : (⟨d + 1, by omega⟩ : Fin (d + 2)).succ = lastIdx d := Fin.ext rfl
          rw [hsucc, hu.2.2.1]
          exact hhi
    rcases hj_ex with ⟨j, h1, h2⟩
    rcases Nat.mod_two_eq_zero_or_one j.val with hp | hp
    · exact Or.inl ⟨j, hp, h1, h2⟩
    · exact Or.inr ⟨j, hp, h1, h2⟩

private lemma altSet_inter {N d : ℕ} {lo hi : Fin N} {u : Fin (d + 3) → Fin N}
    (hu : IsAltCut d lo hi u) :
    altSet u 0 ∩ altSet u 1 = Finset.univ.image (fun k : Fin (d + 1) => u (mid k)) := by
  ext x
  simp only [Finset.mem_inter, altSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨j₀, hj₀, h0l, h0r⟩, ⟨j₁, hj₁, h1l, h1r⟩⟩
    have hne : j₀.val ≠ j₁.val := by omega
    by_cases hlt : j₀.val < j₁.val
    · have hstep : j₁.val = j₀.val + 1 := by
        by_contra hneq
        have hlt2 : j₀.val + 1 < j₁.val := by omega
        let k₁ : Fin (d + 1) := ⟨j₀.val, by omega⟩
        let k₂ : Fin (d + 1) := ⟨j₁.val - 1, by omega⟩
        have hk : k₁ < k₂ := by simp only [k₁, k₂, Fin.lt_def]; omega
        have hstrict := hu.2.2.2 k₁ k₂ hk
        have h1 : mid k₁ = j₀.succ := Fin.ext rfl
        have h2 : mid k₂ = j₁.castSucc := Fin.ext (by dsimp only [mid, k₂]; simp; omega)
        rw [h1, h2] at hstrict
        exact not_lt_of_ge (h1l.trans h0r) hstrict
      refine ⟨⟨j₀.val, by omega⟩, ?_⟩
      have hjeq : j₁.castSucc = j₀.succ := Fin.ext (by simp [hstep])
      have hmid : mid (⟨j₀.val, by omega⟩ : Fin (d + 1)) = j₀.succ := Fin.ext rfl
      rw [hjeq] at h1l
      rw [hmid]
      exact le_antisymm h1l h0r
    · have hlt' : j₁.val < j₀.val := by omega
      have hstep : j₀.val = j₁.val + 1 := by
        by_contra hneq
        have hlt2 : j₁.val + 1 < j₀.val := by omega
        let k₁ : Fin (d + 1) := ⟨j₁.val, by omega⟩
        let k₂ : Fin (d + 1) := ⟨j₀.val - 1, by omega⟩
        have hk : k₁ < k₂ := by simp only [k₁, k₂, Fin.lt_def]; omega
        have hstrict := hu.2.2.2 k₁ k₂ hk
        have h1 : mid k₁ = j₁.succ := Fin.ext rfl
        have h2 : mid k₂ = j₀.castSucc := Fin.ext (by dsimp only [mid, k₂]; simp; omega)
        rw [h1, h2] at hstrict
        exact not_lt_of_ge (h0l.trans h1r) hstrict
      refine ⟨⟨j₁.val, by omega⟩, ?_⟩
      have hjeq : j₀.castSucc = j₁.succ := Fin.ext (by simp [hstep])
      have hmid : mid (⟨j₁.val, by omega⟩ : Fin (d + 1)) = j₁.succ := Fin.ext rfl
      rw [hjeq] at h0l
      rw [hmid]
      exact le_antisymm h0l h1r
  · rintro ⟨k, rfl⟩
    let j₁ : Fin (d + 2) := ⟨k.val, by omega⟩
    let j₂ : Fin (d + 2) := ⟨k.val + 1, by omega⟩
    have hj1 : u j₁.castSucc ≤ u (mid k) ∧ u (mid k) ≤ u j₁.succ :=
      ⟨hu.1 (show j₁.castSucc ≤ mid k by simp [j₁, mid, Fin.le_def]),
       le_of_eq (congrArg u (Fin.ext rfl))⟩
    have hj2 : u j₂.castSucc ≤ u (mid k) ∧ u (mid k) ≤ u j₂.succ :=
      ⟨le_of_eq (congrArg u (Fin.ext rfl)),
       hu.1 (show mid k ≤ j₂.succ by simp [j₂, mid, Fin.le_def])⟩
    rcases Nat.mod_two_eq_zero_or_one k.val with hp | hp
    · exact ⟨⟨j₁, hp, hj1⟩, ⟨j₂, by dsimp only [j₂]; omega, hj2⟩⟩
    · exact ⟨⟨j₂, by dsimp only [j₂]; omega, hj2⟩, ⟨j₁, hp, hj1⟩⟩

private lemma altSet_inter_card {N d : ℕ} {lo hi : Fin N} {u : Fin (d + 3) → Fin N}
    (hu : IsAltCut d lo hi u) :
    (altSet u 0 ∩ altSet u 1).card = d + 1 := by
  rw [altSet_inter hu, Finset.card_image_of_injective]
  · simp
  · intro k₁ k₂ h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (hu.2.2.2 k₁ k₂ hlt) h
    · exact ne_of_gt (hu.2.2.2 k₂ k₁ hgt) h

private lemma altSet_isRegularPair {N d : ℕ} {lo hi : Fin N} {u : Fin (d + 3) → Fin N}
    (hu : IsAltCut d lo hi u) :
    IsRegularPair d (Finset.univ.filter (fun x : Fin N => lo ≤ x ∧ x ≤ hi))
      (altSet u 0) (altSet u 1) := by
  refine ⟨altSet_union hu, altSet_inter_card hu, ?_⟩
  intro x hx hxnot
  rw [altSet_inter hu] at hxnot ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hxne : ∀ k : Fin (d + 1), u (mid k) ≠ x := by
    intro k hk
    exact hxnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
  have hinj : Function.Injective (fun k : Fin (d + 1) => u (mid k)) := by
    intro k₁ k₂ h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (hu.2.2.2 k₁ k₂ hlt) h
    · exact ne_of_gt (hu.2.2.2 k₂ k₁ hgt) h
  let Kset : Finset (Fin (d + 1)) := Finset.univ.filter (fun k => u (mid k) < x)
  have hcard_eq : ((Finset.univ.image (fun k : Fin (d + 1) => u (mid k))).filter (· < x)).card =
      Kset.card := by
    have : (Finset.univ.image (fun k : Fin (d + 1) => u (mid k))).filter (· < x) =
        Kset.image (fun k : Fin (d + 1) => u (mid k)) := by
      ext y
      simp only [Kset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨k, rfl⟩, hy⟩; exact ⟨k, hy, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, rfl⟩, hk⟩
    rw [this, Finset.card_image_of_injective _ hinj]
  rw [hcard_eq]
  set m := Kset.card
  have hm_le : m ≤ d + 1 := by
    have := Finset.card_le_univ Kset
    simpa using this
  have hK_iff : ∀ k : Fin (d + 1), u (mid k) < x ↔ k.val < m := by
    intro k
    have hdown : ∀ a b : Fin (d + 1), a < b → b ∈ Kset → a ∈ Kset := by
      intro a b hab hb
      simp only [Kset, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact (hu.2.2.2 a b hab).trans hb
    have hset : Kset = Finset.univ.filter (fun r : Fin (d + 1) => r.val < m) := by
      by_cases hfull : m = d + 1
      · have hKuniv : Kset = Finset.univ := Finset.eq_univ_of_card Kset (by simpa using hfull)
        ext r; simp [hKuniv, hfull]
      · have hnonempty : (Finset.univ \ Kset).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hKu : Kset = Finset.univ := by
            ext r; simp only [Finset.mem_univ, iff_true]
            by_contra hr
            have : r ∈ Finset.univ \ Kset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩
            rw [hemp] at this; exact Finset.not_mem_empty _ this
          have hcm : m = d + 1 := by
            change Kset.card = d + 1
            rw [hKu]; simp
          omega
        let r₀ := (Finset.univ \ Kset).min' hnonempty
        have hr₀_not : r₀ ∉ Kset := (Finset.mem_sdiff.mp (Finset.min'_mem _ hnonempty)).2
        have hK_eq_r₀ : Kset = Finset.univ.filter (fun r : Fin (d + 1) => r.val < r₀.val) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hr
            by_contra hge
            push_neg at hge
            rcases eq_or_lt_of_le hge with heq | hlt
            · exact hr₀_not (Fin.ext heq ▸ hr)
            · exact hr₀_not (hdown r₀ r hlt hr)
          · intro hr
            by_contra hnot
            have hmem : r ∈ Finset.univ \ Kset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hnot⟩
            have hle := Finset.min'_le _ r hmem
            have : r₀.val ≤ r.val := hle
            omega
        have hr₀_val : r₀.val = m := by
          have h1 : (Finset.univ.filter (fun r : Fin (d + 1) => r.val < r₀.val)).card = r₀.val := by
            calc (Finset.univ.filter (fun r : Fin (d + 1) => r.val < r₀.val)).card
                = (Finset.Iio r₀).card := by
                  congr 1; ext r
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio,
                    Fin.lt_def]
              _ = r₀.val := Fin.card_Iio r₀
          rw [← h1, ← hK_eq_r₀]
        rw [hK_eq_r₀, hr₀_val]
    have hmem : k ∈ Kset ↔ k.val < m := by
      rw [hset]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ k))).symm.trans hmem
  have hm_in : u (⟨m, by omega⟩ : Fin (d + 2)).castSucc ≤ x ∧
      x ≤ u (⟨m, by omega⟩ : Fin (d + 2)).succ := by
    constructor
    · by_cases hm0 : m = 0
      · have h0 : (⟨m, by omega⟩ : Fin (d + 2)).castSucc = 0 := Fin.ext (by simp [hm0])
        rw [h0, hu.2.1]; exact hx.1
      · have hlt : u (mid ⟨m - 1, by omega⟩) < x :=
          (hK_iff ⟨m - 1, by omega⟩).mpr (by dsimp only; omega)
        have heq : mid (⟨m - 1, by omega⟩ : Fin (d + 1)) =
            (⟨m, by omega⟩ : Fin (d + 2)).castSucc := Fin.ext (by dsimp only [mid]; simp; omega)
        rw [← heq]; exact le_of_lt hlt
    · by_cases hmd : m = d + 1
      · have heq : (⟨m, by omega⟩ : Fin (d + 2)).succ = lastIdx d :=
          Fin.ext (by dsimp only [lastIdx]; simp [hmd])
        rw [heq, hu.2.2.1]; exact hx.2
      · have hge : ¬ u (mid ⟨m, by omega⟩) < x :=
          mt (hK_iff ⟨m, by omega⟩).mp (by dsimp only; omega)
        have heq : mid (⟨m, by omega⟩ : Fin (d + 1)) =
            (⟨m, by omega⟩ : Fin (d + 2)).succ := Fin.ext rfl
        rw [← heq]; exact not_lt.mp hge
  have hj_uniq : ∀ j : Fin (d + 2), u j.castSucc ≤ x → x ≤ u j.succ → j.val = m := by
    intro j h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : u (mid ⟨j.val, by omega⟩) < x :=
        (hK_iff ⟨j.val, by omega⟩).mpr hlt
      have heq : mid (⟨j.val, by omega⟩ : Fin (d + 1)) = j.succ := Fin.ext rfl
      rw [heq] at this
      exact not_lt_of_ge h2 this
    · have : ¬ u (mid ⟨j.val - 1, by omega⟩) < x :=
        mt (hK_iff ⟨j.val - 1, by omega⟩).mp (by dsimp only; omega)
      have hneq := hxne ⟨j.val - 1, by omega⟩
      have hlt' : x < u (mid ⟨j.val - 1, by omega⟩) :=
        lt_of_le_of_ne (not_lt.mp this) hneq.symm
      have heq : mid (⟨j.val - 1, by omega⟩ : Fin (d + 1)) = j.castSucc :=
        Fin.ext (by dsimp only [mid]; simp; omega)
      rw [heq] at hlt'
      exact not_lt_of_ge h1 hlt'
  simp only [altSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    have hjm := hj_uniq j h1 h2
    rw [← hjm]
    exact Nat.even_iff.mpr hj
  · intro hev
    exact ⟨⟨m, by omega⟩, Nat.even_iff.mp hev, hm_in⟩

/-- Two `d`-regular pairs on `W` with the same intersection are equal. -/
private lemma isRegularPair_eq_of_inter_eq {N d : ℕ} {W A B A' B' : Finset (Fin N)}
    (h1 : IsRegularPair d W A B) (h2 : IsRegularPair d W A' B')
    (hinter : A ∩ B = A' ∩ B') : A = A' ∧ B = B' := by
  have hA : A = A' := by
    ext x
    by_cases hxW : x ∈ W
    · by_cases hxI : x ∈ A ∩ B
      · have hxI' : x ∈ A' ∩ B' := hinter ▸ hxI
        simp [(Finset.mem_inter.mp hxI).1, (Finset.mem_inter.mp hxI').1]
      · have hxI' : x ∉ A' ∩ B' := hinter ▸ hxI
        rw [h1.2.2 x hxW hxI, h2.2.2 x hxW hxI', hinter]
    · have h1A : x ∉ A := fun h => hxW (h1.1 ▸ Finset.mem_union_left B h)
      have h2A : x ∉ A' := fun h => hxW (h2.1 ▸ Finset.mem_union_left B' h)
      simp [h1A, h2A]
  refine ⟨hA, ?_⟩
  ext x
  by_cases hxW : x ∈ W
  · by_cases hxI : x ∈ A ∩ B
    · have hxI' : x ∈ A' ∩ B' := hinter ▸ hxI
      simp [(Finset.mem_inter.mp hxI).2, (Finset.mem_inter.mp hxI').2]
    · have hxI' : x ∉ A' ∩ B' := hinter ▸ hxI
      have hB1 : x ∈ B ↔ x ∉ A := by
        constructor
        · intro hB hA'; exact hxI (Finset.mem_inter.mpr ⟨hA', hB⟩)
        · intro hna
          rcases Finset.mem_union.mp (h1.1.symm ▸ hxW) with hA' | hB'
          · exact (hna hA').elim
          · exact hB'
      have hB2 : x ∈ B' ↔ x ∉ A' := by
        constructor
        · intro hB hA'; exact hxI' (Finset.mem_inter.mpr ⟨hA', hB⟩)
        · intro hna
          rcases Finset.mem_union.mp (h2.1.symm ▸ hxW) with hA' | hB'
          · exact (hna hA').elim
          · exact hB'
      rw [hB1, hB2, hA]
  · have h1B : x ∉ B := fun h => hxW (h1.1 ▸ Finset.mem_union_right A h)
    have h2B : x ∉ B' := fun h => hxW (h2.1 ▸ Finset.mem_union_right A' h)
    simp [h1B, h2B]

/-- Construct the alternating cut sequence from a `(d + 1)`-element subset `S ⊆ [lo, hi]`. -/
private def cutOfSubset {N : ℕ} (d : ℕ) (lo hi : Fin N) (S : Finset (Fin N))
    (hS : S.card = d + 1) : Fin (d + 3) → Fin N :=
  fun r =>
    if hr0 : r.val = 0 then lo
    else if hrd : r.val = d + 2 then hi
    else S.orderEmbOfFin hS ⟨r.val - 1, by omega⟩

private lemma cutOfSubset_congr {N d : ℕ} {lo hi : Fin N} {S₁ S₂ : Finset (Fin N)}
    (h₁ : S₁.card = d + 1) (h₂ : S₂.card = d + 1) (h : S₁ = S₂) :
    cutOfSubset d lo hi S₁ h₁ = cutOfSubset d lo hi S₂ h₂ := by
  subst h; rfl

private lemma cutOfSubset_mid {N d : ℕ} (lo hi : Fin N) (S : Finset (Fin N))
    (hS : S.card = d + 1) (k : Fin (d + 1)) :
    cutOfSubset d lo hi S hS (mid k) = S.orderEmbOfFin hS k := by
  unfold cutOfSubset
  have ha : (mid k).val ≠ 0 := by dsimp only [mid]; omega
  have hb : (mid k).val ≠ d + 2 := by dsimp only [mid]; omega
  simp only [ha, hb, ↓reduceDIte]
  congr 1

private lemma cutOfSubset_isAltCut {N d : ℕ} {lo hi : Fin N} (hlohi : lo ≤ hi)
    {S : Finset (Fin N)} (hS : S.card = d + 1)
    (hSW : ∀ x ∈ S, lo ≤ x ∧ x ≤ hi) :
    IsAltCut d lo hi (cutOfSubset d lo hi S hS) := by
  have hmem : ∀ k : Fin (d + 1), S.orderEmbOfFin hS k ∈ S := fun k =>
    Finset.orderEmbOfFin_mem S hS k
  have hstrict : ∀ k₁ k₂ : Fin (d + 1), k₁ < k₂ →
      cutOfSubset d lo hi S hS (mid k₁) < cutOfSubset d lo hi S hS (mid k₂) := by
    intro k₁ k₂ hlt
    rw [cutOfSubset_mid, cutOfSubset_mid]
    exact (S.orderEmbOfFin hS).strictMono hlt
  refine ⟨?_, ?_, ?_, hstrict⟩
  · intro r₁ r₂ hle
    unfold cutOfSubset
    by_cases h10 : r₁.val = 0
    · simp only [h10, ↓reduceDIte]
      by_cases h20 : r₂.val = 0
      · simp [h20]
      · by_cases h2d : r₂.val = d + 2
        · simp [h20, h2d, hlohi]
        · simp only [h20, h2d, ↓reduceDIte]
          exact (hSW _ (hmem _)).1
    · by_cases h1d : r₁.val = d + 2
      · have h2d : r₂.val = d + 2 := by have : r₁.val ≤ r₂.val := hle; omega
        have h20 : r₂.val ≠ 0 := by omega
        simp [h10, h1d, h20, h2d]
      · simp only [h10, h1d, ↓reduceDIte]
        have h20 : r₂.val ≠ 0 := by have : r₁.val ≤ r₂.val := hle; omega
        by_cases h2d : r₂.val = d + 2
        · simp only [h20, h2d, ↓reduceDIte]
          exact (hSW _ (hmem _)).2
        · simp only [h20, h2d, ↓reduceDIte]
          exact (S.orderEmbOfFin hS).monotone (by
            simp only [Fin.le_def]; have : r₁.val ≤ r₂.val := hle; omega)
  · simp [cutOfSubset]
  · unfold cutOfSubset
    have hne : (lastIdx d).val ≠ 0 := by dsimp only [lastIdx]; omega
    have heq : (lastIdx d).val = d + 2 := rfl
    simp [hne, heq]

private lemma cutOfSubset_inter {N d : ℕ} {lo hi : Fin N} (hlohi : lo ≤ hi)
    {S : Finset (Fin N)} (hS : S.card = d + 1)
    (hSW : ∀ x ∈ S, lo ≤ x ∧ x ≤ hi) :
    altSet (cutOfSubset d lo hi S hS) 0 ∩ altSet (cutOfSubset d lo hi S hS) 1 = S := by
  rw [altSet_inter (cutOfSubset_isAltCut hlohi hS hSW)]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    rw [cutOfSubset_mid]
    exact Finset.orderEmbOfFin_mem S hS k
  · intro hx
    have hmem : x ∈ Set.range (S.orderEmbOfFin hS) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    rcases hmem with ⟨k, rfl⟩
    exact ⟨k, cutOfSubset_mid lo hi S hS k⟩

private lemma cutOfSubset_altSet {N d : ℕ} {lo hi : Fin N} {u : Fin (d + 3) → Fin N}
    (hu : IsAltCut d lo hi u) :
    cutOfSubset d lo hi (altSet u 0 ∩ altSet u 1) (altSet_inter_card hu) = u := by
  let S := altSet u 0 ∩ altSet u 1
  have hS : S.card = d + 1 := altSet_inter_card hu
  let f : Fin (d + 1) → Fin N := fun k => u (mid k)
  have hf_mono : StrictMono f := fun _ _ h => hu.2.2.2 _ _ h
  have hf_mem : ∀ k : Fin (d + 1), f k ∈ S := by
    intro k
    change u (mid k) ∈ altSet u 0 ∩ altSet u 1
    rw [altSet_inter hu]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  have hfeq : f = (S.orderEmbOfFin hS : Fin (d + 1) → Fin N) :=
    Finset.orderEmbOfFin_unique hS hf_mem hf_mono
  funext r
  unfold cutOfSubset
  by_cases hr0 : r.val = 0
  · rw [dif_pos hr0]
    have : r = 0 := Fin.ext hr0
    rw [this, hu.2.1]
  · by_cases hrd : r.val = d + 2
    · rw [dif_neg hr0, dif_pos hrd]
      have : r = lastIdx d := Fin.ext hrd
      rw [this, hu.2.2.1]
    · rw [dif_neg hr0, dif_neg hrd]
      have hval := congrFun hfeq ⟨r.val - 1, by omega⟩
      rw [← hval]
      change u (mid ⟨r.val - 1, by omega⟩) = u r
      congr 1
      ext
      dsimp only [mid]
      omega

/-- Sum over valid alternating cut sequences equals `cupIComb`. -/
private lemma sum_isAltCut_eq_cupIComb {N d r : ℕ} {lo hi : Fin N} (hlohi : lo ≤ hi)
    (f : Finset (Fin N) → ZMod 2) :
    (∑ u : Fin (d + 3) → Fin N,
      if IsAltCut d lo hi u ∧ (altSet u 0).card = r + 1 ∧ (altSet u 1).card = r + 1
      then f (altSet u 0) * f (altSet u 1) else 0) =
    cupIComb d r r f f (Finset.univ.filter (fun x : Fin N => lo ≤ x ∧ x ≤ hi)) := by
  classical
  set W := Finset.univ.filter (fun x : Fin N => lo ≤ x ∧ x ≤ hi)
  unfold cupIComb
  rw [← Finset.sum_product']
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij
    (fun u _ => (altSet u 0, altSet u 1)) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hu ⊢
    exact ⟨altSet_isRegularPair hu.1, hu.2.1, hu.2.2⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    have h0 : altSet u₁ 0 = altSet u₂ 0 := congrArg Prod.fst heq
    have h1 : altSet u₁ 1 = altSet u₂ 1 := congrArg Prod.snd heq
    rw [← cutOfSubset_altSet hu₁.1, ← cutOfSubset_altSet hu₂.1]
    exact cutOfSubset_congr _ _ (by rw [h0, h1])
  · intro ⟨A, B⟩ hAB
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hAB
    rcases hAB with ⟨hreg, hA, hB⟩
    have hSW : ∀ x ∈ A ∩ B, lo ≤ x ∧ x ≤ hi := by
      intro x hx
      have hxW : x ∈ W := hreg.1 ▸ Finset.mem_union_left B (Finset.mem_inter.mp hx).1
      exact (Finset.mem_filter.mp hxW).2
    let u := cutOfSubset d lo hi (A ∩ B) hreg.2.1
    have hu : IsAltCut d lo hi u := cutOfSubset_isAltCut hlohi hreg.2.1 hSW
    have hinter : altSet u 0 ∩ altSet u 1 = A ∩ B := cutOfSubset_inter hlohi hreg.2.1 hSW
    have hpair := isRegularPair_eq_of_inter_eq (altSet_isRegularPair hu) hreg hinter
    refine ⟨u, ?_, Prod.ext hpair.1 hpair.2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hu, hpair.1 ▸ hA, hpair.2 ▸ hB⟩
  · intro u _; rfl

/-! ### Concatenated alternating words `alt01 d ++ alt23 e` -/

private lemma altPair_length (c₀ c₁ : Fin 4) (d : ℕ) : (altPair c₀ c₁ d).length = d + 2 := by
  simp [altPair]

private lemma altPair_get (c₀ c₁ : Fin 4) (d : ℕ) (j : Fin (altPair c₀ c₁ d).length) :
    (altPair c₀ c₁ d).get j = if j.val % 2 = 0 then c₀ else c₁ := by
  simp [altPair]

private lemma concatWord_length (d e : ℕ) :
    (alt01 d ++ alt23 e).length = d + e + 4 := by
  simp [alt01, alt23, altPair_length]; omega

private lemma fin_concat_lt {d e : ℕ} (j : Fin (alt01 d ++ alt23 e).length) :
    j.val < d + e + 4 :=
  Nat.lt_of_lt_of_eq j.isLt (concatWord_length d e)

private lemma fin_concat_succ_lt {d e : ℕ} (k : Fin ((alt01 d ++ alt23 e).length + 1)) :
    k.val < d + e + 5 :=
  Nat.lt_of_lt_of_eq k.isLt (congrArg (· + 1) (concatWord_length d e))

private lemma concatWord_get_lt (d e : ℕ) (j : Fin (alt01 d ++ alt23 e).length)
    (hj : j.val < d + 2) :
    (alt01 d ++ alt23 e).get j = if j.val % 2 = 0 then f0 else f1 := by
  have hlen : (alt01 d).length = d + 2 := altPair_length f0 f1 d
  have hget : (alt01 d ++ alt23 e).get j = (alt01 d).get ⟨j.val, hlen.symm ▸ hj⟩ := by
    simp [List.get_eq_getElem, List.getElem_append_left (hlen.symm ▸ hj)]
  rw [hget]
  exact altPair_get f0 f1 d ⟨j.val, hlen.symm ▸ hj⟩

private lemma concatWord_get_ge (d e : ℕ) (j : Fin (alt01 d ++ alt23 e).length)
    (hj : d + 2 ≤ j.val) :
    (alt01 d ++ alt23 e).get j = if (j.val - (d + 2)) % 2 = 0 then f2 else f3 := by
  have hlen : (alt01 d).length = d + 2 := altPair_length f0 f1 d
  have hlen2 : (alt23 e).length = e + 2 := altPair_length f2 f3 e
  have hjlt : j.val < d + e + 4 := fin_concat_lt j
  have hget : (alt01 d ++ alt23 e).get j =
      (alt23 e).get ⟨j.val - (d + 2), by omega⟩ := by
    simp only [List.get_eq_getElem]
    rw [List.getElem_append_right (hlen.symm ▸ hj)]
    congr 1; omega
  rw [hget]
  exact altPair_get f2 f3 e _

/-- Front slice of a cut vector for `alt01 d ++ alt23 e`. -/
private def frontCut {N : ℕ} (d e : ℕ) (t : Fin ((alt01 d ++ alt23 e).length + 1) → Fin N) :
    Fin (d + 3) → Fin N :=
  fun k => t ⟨k.val, by rw [concatWord_length]; omega⟩

/-- Back slice of a cut vector for `alt01 d ++ alt23 e`. -/
private def backCut {N : ℕ} (d e : ℕ) (t : Fin ((alt01 d ++ alt23 e).length + 1) → Fin N) :
    Fin (e + 3) → Fin N :=
  fun k => t ⟨d + 2 + k.val, by rw [concatWord_length]; omega⟩

/-- Glue a front cut and a back cut sharing the split point `c`. -/
private def glueCut {N : ℕ} (d e : ℕ) (u : Fin (d + 3) → Fin N) (v : Fin (e + 3) → Fin N) :
    Fin ((alt01 d ++ alt23 e).length + 1) → Fin N :=
  fun k =>
    if hk : k.val < d + 2 then u ⟨k.val, by omega⟩
    else v ⟨k.val - (d + 2), by have := fin_concat_succ_lt k; omega⟩

private lemma frontCut_glueCut {N d e : ℕ} (u : Fin (d + 3) → Fin N) (v : Fin (e + 3) → Fin N)
    (huv : u (lastIdx d) = v 0) :
    frontCut d e (glueCut d e u v) = u := by
  funext k
  unfold frontCut glueCut
  by_cases hk : k.val < d + 2
  · simp [hk]
  · simp only [hk, ↓reduceDIte]
    have hk2 : k = lastIdx d := Fin.ext (by dsimp only [lastIdx]; omega)
    subst hk2
    rw [huv]
    congr 1; ext; dsimp only [lastIdx]; simp

private lemma backCut_glueCut {N d e : ℕ} (u : Fin (d + 3) → Fin N) (v : Fin (e + 3) → Fin N) :
    backCut d e (glueCut d e u v) = v := by
  funext k
  unfold backCut glueCut
  have hk : ¬ d + 2 + k.val < d + 2 := by omega
  simp only [hk, ↓reduceDIte]
  congr 1; ext; simp

private lemma glueCut_front_back {N d e : ℕ}
    (t : Fin ((alt01 d ++ alt23 e).length + 1) → Fin N) :
    glueCut d e (frontCut d e t) (backCut d e t) = t := by
  funext k
  unfold glueCut frontCut backCut
  by_cases hk : k.val < d + 2
  · simp [hk]
  · simp only [hk, ↓reduceDIte]
    congr 1; ext; simp; omega

private lemma wordUnion_f0 {N d e : ℕ} (t : Fin ((alt01 d ++ alt23 e).length + 1) → Fin N) :
    wordUnion (alt01 d ++ alt23 e) t f0 = altSet (frontCut d e t) 0 := by
  ext x
  simp only [wordUnion, altSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    by_cases hlt : j.val < d + 2
    · rw [concatWord_get_lt d e j hlt] at hj
      have hpar : j.val % 2 = 0 := by
        split_ifs at hj with hp
        · exact hp
        · exact absurd hj (by decide)
      exact ⟨⟨j.val, hlt⟩, hpar, h1, h2⟩
    · rw [concatWord_get_ge d e j (by omega)] at hj
      split_ifs at hj <;> exact absurd hj (by decide)
  · rintro ⟨j, hpar, h1, h2⟩
    refine ⟨⟨j.val, by rw [concatWord_length]; omega⟩, ?_, h1, h2⟩
    rw [concatWord_get_lt d e _ j.isLt]
    simp [hpar]

private lemma wordUnion_f1 {N d e : ℕ} (t : Fin ((alt01 d ++ alt23 e).length + 1) → Fin N) :
    wordUnion (alt01 d ++ alt23 e) t f1 = altSet (frontCut d e t) 1 := by
  ext x
  simp only [wordUnion, altSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    by_cases hlt : j.val < d + 2
    · rw [concatWord_get_lt d e j hlt] at hj
      have hpar : j.val % 2 = 1 := by
        split_ifs at hj with hp
        · exact absurd hj (by decide)
        · omega
      exact ⟨⟨j.val, hlt⟩, hpar, h1, h2⟩
    · rw [concatWord_get_ge d e j (by omega)] at hj
      split_ifs at hj <;> exact absurd hj (by decide)
  · rintro ⟨j, hpar, h1, h2⟩
    refine ⟨⟨j.val, by rw [concatWord_length]; omega⟩, ?_, h1, h2⟩
    rw [concatWord_get_lt d e _ j.isLt]
    have : ¬ j.val % 2 = 0 := by omega
    simp [this]

private lemma wordUnion_f2 {N d e : ℕ} (t : Fin ((alt01 d ++ alt23 e).length + 1) → Fin N) :
    wordUnion (alt01 d ++ alt23 e) t f2 = altSet (backCut d e t) 0 := by
  ext x
  simp only [wordUnion, altSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    by_cases hlt : j.val < d + 2
    · rw [concatWord_get_lt d e j hlt] at hj
      split_ifs at hj <;> exact absurd hj (by decide)
    · rw [concatWord_get_ge d e j (by omega)] at hj
      have hpar : (j.val - (d + 2)) % 2 = 0 := by
        split_ifs at hj with hp
        · exact hp
        · exact absurd hj (by decide)
      have hjlt : j.val < d + e + 4 := fin_concat_lt j
      refine ⟨⟨j.val - (d + 2), by omega⟩, hpar, ?_, ?_⟩
      · simpa [backCut, show d + 2 + (j.val - (d + 2)) = j.val by omega] using h1
      · simpa [backCut, show d + 2 + (j.val - (d + 2) + 1) = j.val + 1 by omega] using h2
  · rintro ⟨j, hpar, h1, h2⟩
    refine ⟨⟨d + 2 + j.val, by rw [concatWord_length]; omega⟩, ?_, ?_, ?_⟩
    · rw [concatWord_get_ge d e _ (show d + 2 ≤ d + 2 + j.val by omega)]
      simp [hpar]
    · exact h1
    · simpa [backCut, Nat.add_assoc] using h2

private lemma wordUnion_f3 {N d e : ℕ} (t : Fin ((alt01 d ++ alt23 e).length + 1) → Fin N) :
    wordUnion (alt01 d ++ alt23 e) t f3 = altSet (backCut d e t) 1 := by
  ext x
  simp only [wordUnion, altSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    by_cases hlt : j.val < d + 2
    · rw [concatWord_get_lt d e j hlt] at hj
      split_ifs at hj <;> exact absurd hj (by decide)
    · rw [concatWord_get_ge d e j (by omega)] at hj
      have hpar : (j.val - (d + 2)) % 2 = 1 := by
        split_ifs at hj with hp
        · exact absurd hj (by decide)
        · omega
      have hjlt : j.val < d + e + 4 := fin_concat_lt j
      refine ⟨⟨j.val - (d + 2), by omega⟩, hpar, ?_, ?_⟩
      · simpa [backCut, show d + 2 + (j.val - (d + 2)) = j.val by omega] using h1
      · simpa [backCut, show d + 2 + (j.val - (d + 2) + 1) = j.val + 1 by omega] using h2
  · rintro ⟨j, hpar, h1, h2⟩
    refine ⟨⟨d + 2 + j.val, by rw [concatWord_length]; omega⟩, ?_, ?_, ?_⟩
    · rw [concatWord_get_ge d e _ (show d + 2 ≤ d + 2 + j.val by omega)]
      have hne : ¬ j.val % 2 = 0 := by omega
      simp [hne]
    · exact h1
    · simpa [backCut, Nat.add_assoc] using h2

/-- Equivalence between the cut-vector validity predicate for `alt01 d ++ alt23 e` and
valid front/back alternating cut sequences sharing the split vertex `c`. -/
private lemma concat_valid_iff {N d e : ℕ} (hN : 0 < N)
    (t : Fin ((alt01 d ++ alt23 e).length + 1) → Fin N) :
    (Monotone t ∧
      t ⟨0, Nat.succ_pos _⟩ = ⟨0, hN⟩ ∧
      t ⟨(alt01 d ++ alt23 e).length, Nat.lt_succ_self _⟩ = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ∧
      (∀ j j' : Fin (alt01 d ++ alt23 e).length, j ≠ j' →
        (alt01 d ++ alt23 e).get j = (alt01 d ++ alt23 e).get j' →
        Disjoint (cutInterval t j) (cutInterval t j'))) ↔
    (IsAltCut d ⟨0, hN⟩ (t ⟨d + 2, by rw [concatWord_length]; omega⟩) (frontCut d e t) ∧
      IsAltCut e (t ⟨d + 2, by rw [concatWord_length]; omega⟩)
        ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ (backCut d e t)) := by
  have hlast_idx :
      (⟨d + 2 + (e + 2), by rw [concatWord_length]; omega⟩ :
        Fin ((alt01 d ++ alt23 e).length + 1)) =
      ⟨(alt01 d ++ alt23 e).length, Nat.lt_succ_self _⟩ :=
    Fin.ext (by dsimp only; rw [concatWord_length]; omega)
  constructor
  · rintro ⟨hmono, h0, hlast, hdisj⟩
    refine ⟨⟨?_, h0, rfl, ?_⟩, ⟨?_, rfl, ?_, ?_⟩⟩
    · intro k₁ k₂ hle; exact hmono hle
    · intro k₁ k₂ hlt
      have hstep : ∀ k : ℕ, (hk : k + 1 < d + 1) →
          t ⟨k + 1, by rw [concatWord_length]; omega⟩ <
          t ⟨k + 2, by rw [concatWord_length]; omega⟩ := by
        intro k hk
        let j₁ : Fin (alt01 d ++ alt23 e).length := ⟨k, by rw [concatWord_length]; omega⟩
        let j₂ : Fin (alt01 d ++ alt23 e).length := ⟨k + 2, by rw [concatWord_length]; omega⟩
        have hne : j₁ ≠ j₂ := by
          intro h; have := congrArg Fin.val h; dsimp only [j₁, j₂] at this; omega
        have hget : (alt01 d ++ alt23 e).get j₁ = (alt01 d ++ alt23 e).get j₂ := by
          rw [concatWord_get_lt d e j₁ (by dsimp only [j₁]; omega),
              concatWord_get_lt d e j₂ (by dsimp only [j₂]; omega)]
          have hmod : (k + 2) % 2 = k % 2 := by omega
          simp [j₁, j₂, hmod]
        have hd := hdisj j₁ j₂ hne hget
        have hle' : t ⟨k + 1, by rw [concatWord_length]; omega⟩ ≤
            t ⟨k + 2, by rw [concatWord_length]; omega⟩ :=
          hmono (show (⟨k + 1, _⟩ : Fin ((alt01 d ++ alt23 e).length + 1)) ≤ ⟨k + 2, _⟩ by
            simp [Fin.le_def])
        refine lt_of_le_of_ne hle' fun heq => ?_
        have hmem1 : t ⟨k + 1, by rw [concatWord_length]; omega⟩ ∈ cutInterval t j₁ := by
          simp only [cutInterval, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hmono (show j₁.castSucc ≤ ⟨k + 1, _⟩ by simp [j₁, Fin.le_def]), le_rfl⟩
        have hmem2 : t ⟨k + 1, by rw [concatWord_length]; omega⟩ ∈ cutInterval t j₂ := by
          simp only [cutInterval, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [heq]
          exact ⟨le_rfl, hmono (show (⟨k + 2, _⟩ : Fin _) ≤ j₂.succ by simp [j₂, Fin.le_def])⟩
        exact Finset.disjoint_left.mp hd hmem1 hmem2
      exact lt_of_lt_of_le (hstep k₁.val (by omega))
        (hmono (show (⟨k₁.val + 2, _⟩ : Fin _) ≤ ⟨k₂.val + 1, _⟩ by
          simp only [Fin.le_def]; have : k₁.val < k₂.val := hlt; omega))
    · intro k₁ k₂ hle
      exact hmono (show (⟨d + 2 + k₁.val, _⟩ : Fin _) ≤ ⟨d + 2 + k₂.val, _⟩ by
        simp only [Fin.le_def]; have : k₁.val ≤ k₂.val := hle; omega)
    · change t ⟨d + 2 + (e + 2), by rw [concatWord_length]; omega⟩ = _
      rw [hlast_idx]; exact hlast
    · intro k₁ k₂ hlt
      have hstep : ∀ k : ℕ, (hk : k + 1 < e + 1) →
          t ⟨d + 2 + (k + 1), by rw [concatWord_length]; omega⟩ <
          t ⟨d + 2 + (k + 2), by rw [concatWord_length]; omega⟩ := by
        intro k hk
        let j₁ : Fin (alt01 d ++ alt23 e).length := ⟨d + 2 + k, by rw [concatWord_length]; omega⟩
        let j₂ : Fin (alt01 d ++ alt23 e).length :=
          ⟨d + 2 + (k + 2), by rw [concatWord_length]; omega⟩
        have hne : j₁ ≠ j₂ := by
          intro h; have := congrArg Fin.val h; dsimp only [j₁, j₂] at this; omega
        have hget : (alt01 d ++ alt23 e).get j₁ = (alt01 d ++ alt23 e).get j₂ := by
          rw [concatWord_get_ge d e j₁ (by dsimp only [j₁]; omega),
              concatWord_get_ge d e j₂ (by dsimp only [j₂]; omega)]
          have hmod : (d + 2 + (k + 2) - (d + 2)) % 2 = (d + 2 + k - (d + 2)) % 2 := by omega
          simp [j₁, j₂, hmod]
        have hd := hdisj j₁ j₂ hne hget
        have hle' : t ⟨d + 2 + (k + 1), by rw [concatWord_length]; omega⟩ ≤
            t ⟨d + 2 + (k + 2), by rw [concatWord_length]; omega⟩ :=
          hmono (show (⟨d + 2 + (k + 1), _⟩ : Fin _) ≤ ⟨d + 2 + (k + 2), _⟩ by
            simp only [Fin.le_def]; omega)
        refine lt_of_le_of_ne hle' fun heq => ?_
        have hmem1 : t ⟨d + 2 + (k + 1), by rw [concatWord_length]; omega⟩ ∈ cutInterval t j₁ := by
          simp only [cutInterval, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hmono (show j₁.castSucc ≤ ⟨d + 2 + (k + 1), _⟩ by
            simp only [j₁, Fin.le_def, Fin.coe_castSucc]; omega), ?_⟩
          exact le_of_eq (congrArg t (Fin.ext (by dsimp only [j₁]; simp; omega)))
        have hmem2 : t ⟨d + 2 + (k + 1), by rw [concatWord_length]; omega⟩ ∈ cutInterval t j₂ := by
          simp only [cutInterval, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [heq]
          exact ⟨le_rfl, hmono (show (⟨d + 2 + (k + 2), _⟩ : Fin _) ≤ j₂.succ by
            simp only [j₂, Fin.le_def, Fin.val_succ]; omega)⟩
        exact Finset.disjoint_left.mp hd hmem1 hmem2
      exact lt_of_lt_of_le (hstep k₁.val (by omega))
        (hmono (show (⟨d + 2 + (k₁.val + 2), _⟩ : Fin _) ≤ ⟨d + 2 + (k₂.val + 1), _⟩ by
          simp only [Fin.le_def]; have : k₁.val < k₂.val := hlt; omega))
  · rintro ⟨hu, hv⟩
    have hmono : Monotone t := by
      intro a b hab
      have halt := fin_concat_succ_lt a
      have hblt := fin_concat_succ_lt b
      by_cases ha : a.val ≤ d + 2
      · by_cases hb : b.val ≤ d + 2
        · exact hu.1 (show (⟨a.val, by omega⟩ : Fin (d + 3)) ≤ ⟨b.val, by omega⟩ from hab)
        · have h1 : t a ≤ t ⟨d + 2, by rw [concatWord_length]; omega⟩ :=
            hu.1 (show (⟨a.val, by omega⟩ : Fin (d + 3)) ≤ lastIdx d by
              simp only [lastIdx, Fin.le_def]; omega)
          have h2 : t ⟨d + 2, by rw [concatWord_length]; omega⟩ ≤ t b := by
            have := hv.1 (show (0 : Fin (e + 3)) ≤ ⟨b.val - (d + 2), by omega⟩ from Fin.zero_le _)
            simpa [backCut, show d + 2 + (b.val - (d + 2)) = b.val by omega] using this
          exact h1.trans h2
      · have hb : d + 2 ≤ b.val := by have : a.val ≤ b.val := hab; omega
        have := hv.1 (show (⟨a.val - (d + 2), by omega⟩ : Fin (e + 3)) ≤
            ⟨b.val - (d + 2), by omega⟩ by
          simp only [Fin.le_def]; have : a.val ≤ b.val := hab; omega)
        simpa [backCut, show d + 2 + (a.val - (d + 2)) = a.val by omega,
          show d + 2 + (b.val - (d + 2)) = b.val by omega] using this
    refine ⟨hmono, hu.2.1, ?_, ?_⟩
    · rw [← hlast_idx]; exact hv.2.2.1
    · intro j j' hne hget
      have hdisj_lt : ∀ a b : Fin (alt01 d ++ alt23 e).length, a.val < b.val →
          (alt01 d ++ alt23 e).get a = (alt01 d ++ alt23 e).get b →
          Disjoint (cutInterval t a) (cutInterval t b) := by
        intro a b hab hge
        have halt := fin_concat_lt a
        have hblt := fin_concat_lt b
        rw [Finset.disjoint_left]
        intro x hxa hxb
        simp only [cutInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hxa hxb
        by_cases ha : a.val < d + 2
        · have hb : b.val < d + 2 := by
            by_contra hbge
            rw [concatWord_get_lt d e a ha, concatWord_get_ge d e b (by omega)] at hge
            split_ifs at hge <;> exact absurd hge (by decide)
          rw [concatWord_get_lt d e a ha, concatWord_get_lt d e b hb] at hge
          have hpar : a.val % 2 = b.val % 2 := by
            split_ifs at hge with h1 h2
            · omega
            · exact absurd hge (by decide)
            · exact absurd hge (by decide)
            · omega
          have hgap : a.val + 2 ≤ b.val := by omega
          have hlt := hu.2.2.2 ⟨a.val, by omega⟩ ⟨b.val - 1, by omega⟩
            (by simp only [Fin.lt_def]; omega)
          have h1 : frontCut d e t (mid ⟨a.val, by omega⟩) = t a.succ :=
            congrArg t (Fin.ext rfl)
          have h2 : frontCut d e t (mid ⟨b.val - 1, by omega⟩) = t b.castSucc :=
            congrArg t (Fin.ext (by dsimp only [mid]; simp; omega))
          rw [h1, h2] at hlt
          exact not_lt_of_ge (hxb.1.trans hxa.2) hlt
        · have hb : d + 2 ≤ b.val := by omega
          rw [concatWord_get_ge d e a (by omega), concatWord_get_ge d e b hb] at hge
          have hpar : (a.val - (d + 2)) % 2 = (b.val - (d + 2)) % 2 := by
            split_ifs at hge with h1 h2
            · omega
            · exact absurd hge (by decide)
            · exact absurd hge (by decide)
            · omega
          have hgap : a.val + 2 ≤ b.val := by omega
          have hlt := hv.2.2.2 ⟨a.val - (d + 2), by omega⟩ ⟨b.val - (d + 2) - 1, by omega⟩
            (by simp only [Fin.lt_def]; omega)
          have h1 : backCut d e t (mid ⟨a.val - (d + 2), by omega⟩) = t a.succ :=
            congrArg t (Fin.ext (by dsimp only [mid]; simp; omega))
          have h2 : backCut d e t (mid ⟨b.val - (d + 2) - 1, by omega⟩) = t b.castSucc :=
            congrArg t (Fin.ext (by dsimp only [mid]; simp; omega))
          rw [h1, h2] at hlt
          exact not_lt_of_ge (hxb.1.trans hxa.2) hlt
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hdisj_lt j j' hlt hget
      · exact (hdisj_lt j' j hgt hget.symm).symm

/-- Cardinality of the initial interval `[0, c]` in `Fin N` is `c.val + 1`. -/
private lemma card_le_fin {N : ℕ} (c : Fin N) :
    (Finset.univ.filter (fun x : Fin N => x ≤ c)).card = c.val + 1 := by
  have : Finset.univ.filter (fun x : Fin N => x ≤ c) = Finset.Iic c := by
    ext x; simp
  rw [this, Fin.card_Iic]

/-- Evaluate `wordAction (alt01 d ++ alt23 (i - d))` on `Fin (p + q + K + 1)`. -/
private lemma wordAction_concat_eq (p q K d : ℕ) (hK : K ≤ p + q) (hd : d ≤ p + q - K)
    (a b : Finset (Fin (p + q + K + 1)) → ZMod 2) :
    wordAction (alt01 d ++ alt23 (p + q - K - d)) p q (p + q + K + 1) a b =
      if hdp : d ≤ p ∧ p + q - K - d ≤ q then
        cupIComb d p p a a
            (Finset.univ.filter (fun x : Fin (p + q + K + 1) => x.val ≤ 2 * p - d)) *
          cupIComb (p + q - K - d) q q b b
            (Finset.univ.filter (fun x : Fin (p + q + K + 1) => 2 * p - d ≤ x.val))
      else 0 := by
  classical
  unfold wordAction
  let N := p + q + K + 1
  set e := p + q - K - d
  have hN : 0 < N := Nat.succ_pos _
  conv_lhs => arg 2; ext t; rw [dif_pos hN]
  by_cases hdp : d ≤ p ∧ e ≤ q
  · rw [dif_pos hdp]
    have hc_lt : 2 * p - d < N := by omega
    let c : Fin N := ⟨2 * p - d, hc_lt⟩
    have h0c : (⟨0, hN⟩ : Fin N) ≤ c := Fin.zero_le c
    have hcN : c ≤ ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by
      simp only [c, Fin.le_def]; omega
    have hWle : Finset.univ.filter (fun x : Fin N => (⟨0, hN⟩ : Fin N) ≤ x ∧ x ≤ c) =
        Finset.univ.filter (fun x : Fin N => x.val ≤ 2 * p - d) := by
      ext x
      simp only [c, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      exact ⟨fun h => h.2, fun h => ⟨Nat.zero_le _, h⟩⟩
    have hWge : Finset.univ.filter (fun x : Fin N =>
          c ≤ x ∧ x ≤ ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) =
        Finset.univ.filter (fun x : Fin N => 2 * p - d ≤ x.val) := by
      ext x
      simp only [c, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
    rw [← hWle, ← hWge,
        ← sum_isAltCut_eq_cupIComb (d := d) (r := p) h0c a,
        ← sum_isAltCut_eq_cupIComb (d := e) (r := q) hcN b,
        ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter,
        Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij
      (fun t _ => (frontCut d e t, backCut d e t)) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at ht ⊢
      rcases ht with ⟨hmono, h0, hlast, hdisj, hc0, hc1, hc2, hc3⟩
      have hvalid := (concat_valid_iff hN t).mp ⟨hmono, h0, hlast, hdisj⟩
      rw [wordUnion_f0] at hc0
      rw [wordUnion_f1] at hc1
      rw [wordUnion_f2] at hc2
      rw [wordUnion_f3] at hc3
      have hceq : t ⟨d + 2, by rw [concatWord_length]; omega⟩ = c := by
        have hunion := altSet_union hvalid.1
        have hinter := altSet_inter_card hvalid.1
        have hcard_u := Finset.card_union_add_card_inter (altSet (frontCut d e t) 0)
          (altSet (frontCut d e t) 1)
        rw [hunion, hinter, hc0, hc1] at hcard_u
        have hW : (Finset.univ.filter (fun x : Fin N =>
            (⟨0, hN⟩ : Fin N) ≤ x ∧ x ≤ t ⟨d + 2, by rw [concatWord_length]; omega⟩)).card =
            (t ⟨d + 2, by rw [concatWord_length]; omega⟩).val + 1 := by
          have hfeq : Finset.univ.filter (fun x : Fin N =>
              (⟨0, hN⟩ : Fin N) ≤ x ∧ x ≤ t ⟨d + 2, by rw [concatWord_length]; omega⟩) =
              Finset.univ.filter (fun x : Fin N =>
                x ≤ t ⟨d + 2, by rw [concatWord_length]; omega⟩) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨Fin.zero_le x, h⟩⟩
          rw [hfeq, card_le_fin]
        rw [hW] at hcard_u
        exact Fin.ext (by dsimp only [c]; omega)
      rw [hceq] at hvalid
      exact ⟨⟨hvalid.1, hc0, hc1⟩, ⟨hvalid.2, hc2, hc3⟩⟩
    · intro t₁ _ t₂ _ heq
      dsimp only at heq
      rcases Prod.mk.inj heq with ⟨hf, hb⟩
      rw [← glueCut_front_back t₁, ← glueCut_front_back t₂, hf, hb]
    · intro ⟨u, v⟩ huv
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at huv
      rcases huv with ⟨⟨hu, hu0, hu1⟩, ⟨hv, hv0, hv1⟩⟩
      let t := glueCut d e u v
      have huv_c : u (lastIdx d) = v 0 := hu.2.2.1.trans hv.2.1.symm
      have hf : frontCut d e t = u := frontCut_glueCut u v huv_c
      have hb : backCut d e t = v := backCut_glueCut u v
      have htc : t ⟨d + 2, by rw [concatWord_length]; omega⟩ = c := by
        have : t ⟨d + 2, by rw [concatWord_length]; omega⟩ = backCut d e t 0 := rfl
        rw [this, hb, hv.2.1]
      have hvalid := (concat_valid_iff hN t).mpr (by rw [htc, hf, hb]; exact ⟨hu, hv⟩)
      refine ⟨t, ?_, Prod.ext hf hb⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2, ?_, ?_, ?_, ?_⟩
      · rw [wordUnion_f0, hf]; exact hu0
      · rw [wordUnion_f1, hf]; exact hu1
      · rw [wordUnion_f2, hb]; exact hv0
      · rw [wordUnion_f3, hb]; exact hv1
    · intro t _
      rw [wordUnion_f0, wordUnion_f1, wordUnion_f2, wordUnion_f3]
      ring
  · rw [dif_neg hdp]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [if_neg]
    rintro ⟨hmono, h0, hlast, hdisj, hc0, hc1, hc2, hc3⟩
    have hvalid := (concat_valid_iff hN t).mp ⟨hmono, h0, hlast, hdisj⟩
    rw [wordUnion_f0] at hc0
    rw [wordUnion_f1] at hc1
    rw [wordUnion_f2] at hc2
    rw [wordUnion_f3] at hc3
    have hd_le_p : d ≤ p := by
      have h1 := altSet_inter_card hvalid.1
      have h2 := Finset.card_le_card (Finset.inter_subset_left (s₁ := altSet (frontCut d e t) 0)
        (s₂ := altSet (frontCut d e t) 1))
      omega
    have he_le_q : e ≤ q := by
      have h1 := altSet_inter_card hvalid.2
      have h2 := Finset.card_le_card (Finset.inter_subset_left (s₁ := altSet (backCut d e t) 0)
        (s₂ := altSet (backCut d e t) 1))
      omega
    exact hdp ⟨hd_le_p, he_le_q⟩

private lemma list_range_map_sum {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ d ∈ Finset.range n, f d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih]

/-- **M4C1A2C**: The sum of `wordAction` over the concatenated alternating words
`alt01 d ++ alt23 (p + q - K - d)` equals `cartanTerm2 p q K a b`. -/
theorem concatSum_eq_cartanTerm2 :
    ∀ (p q K : ℕ) (hK : K ≤ p + q) (hpos : 0 < p + q + K)
      (a b : Finset (Fin (p + q + K + 1)) → ZMod 2),
      concatSum p q K a b = cartanTerm2 p q K a b := by
  intro p q K hK _hpos a b
  classical
  unfold concatSum concatWords cartanTerm2
  rw [List.map_map]
  change ((List.range (p + q - K + 1)).map
      (fun d => wordAction (alt01 d ++ alt23 (p + q - K - d)) p q (p + q + K + 1) a b)).sum = _
  rw [list_range_map_sum]
  have hrew :
      (∑ d ∈ Finset.range (p + q - K + 1),
        wordAction (alt01 d ++ alt23 (p + q - K - d)) p q (p + q + K + 1) a b) =
      ∑ d ∈ Finset.range (p + q - K + 1),
        if d ≤ p ∧ p + q - K - d ≤ q then
          cupIComb d p p a a
              (Finset.univ.filter (fun x : Fin (p + q + K + 1) => x.val ≤ 2 * p - d)) *
            cupIComb (p + q - K - d) q q b b
              (Finset.univ.filter (fun x : Fin (p + q + K + 1) => 2 * p - d ≤ x.val))
        else 0 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    exact wordAction_concat_eq p q K d hK (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) a b
  rw [hrew]
  simp only [dite_eq_ite]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun d _ => p - d) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
    omega
  · intro d₁ hd₁ d₂ hd₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hd₁ hd₂
    dsimp only at heq
    omega
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    refine ⟨p - t, ?_, by dsimp only; omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd
    have h1 : p - (p - d) = d := by omega
    have h2 : q - (K - (p - d)) = p + q - K - d := by omega
    have h3 : p + (p - d) = 2 * p - d := by omega
    rw [h1, h2, h3]

end

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary
