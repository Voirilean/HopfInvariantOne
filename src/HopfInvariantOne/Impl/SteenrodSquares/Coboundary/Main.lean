import HopfInvariantOne.Specs.SteenrodSquaresCupI

/-!
# Steenrod coboundary formula for cup-`i` products (`M4A2`)

Proves `HopfInvariantOne.Specs.SteenrodSquares.CupICoboundaryBundle` for the
explicit Steenrod cup-`i` cochains `cupI` (Steenrod 1947, p. 293;
Medina-Mardones, arXiv:1810.06505, §2.1).

The combinatorial heart is the characterization of `i`-regular pairs `(A, B)` of
subsets of `Fin (n + 1)` by the parity of `((A ∩ B).filter (· < x)).card` for
`x ∉ A ∩ B`, together with a telescoping cut-point identity in `ZMod 2`.
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Coboundary

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares

attribute [local instance] Classical.propDecidable

/-! ### Telescoping cut-point identity in `ZMod 2` -/

private lemma sum_zmod2_telescope {M : ℕ} (f : Fin (M + 1) → ZMod 2) :
    (∑ a : Fin M, (f a.castSucc + f a.succ)) = f 0 + f (Fin.last M) := by
  induction M with
  | zero =>
    simp [CharTwo.add_self_eq_zero]
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun k => f k.castSucc)
    simp only [Fin.castSucc_zero] at hih
    have hsucc : ∀ a : Fin M, a.castSucc.succ = a.succ.castSucc := fun a => by
      ext; simp
    simp only [hsucc]
    rw [hih]
    have hlast : (Fin.last M).succ = Fin.last (M + 1) := rfl
    rw [hlast]
    have hcancel : f 0 + f (Fin.last M).castSucc + (f (Fin.last M).castSucc + f (Fin.last (M + 1))) =
        f 0 + (f (Fin.last M).castSucc + f (Fin.last M).castSucc) + f (Fin.last (M + 1)) := by ring
    rw [hcancel, CharTwo.add_self_eq_zero, add_zero]

private lemma card_cut_points_zmod2 {M : ℕ} (P : Fin M → Prop) :
    (∑ a : Fin M,
      if (∀ x : Fin M, x < a → P x) ∧ (∀ x : Fin M, a < x → ¬ P x)
      then (1 : ZMod 2) else 0) =
    (if (∀ x : Fin M, P x) then (1 : ZMod 2) else 0) +
    (if (∀ x : Fin M, ¬ P x) then (1 : ZMod 2) else 0) := by
  let cut : Fin (M + 1) → Prop := fun k =>
    (∀ x : Fin M, x.val < k.val → P x) ∧ (∀ x : Fin M, k.val ≤ x.val → ¬ P x)
  have hterm : ∀ a : Fin M,
      (if (∀ x : Fin M, x < a → P x) ∧ (∀ x : Fin M, a < x → ¬ P x) then (1 : ZMod 2) else 0) =
      (if cut a.castSucc then (1 : ZMod 2) else 0) +
      (if cut a.succ then (1 : ZMod 2) else 0) := by
    intro a
    by_cases hpa : P a
    · have h1 : ¬ cut a.castSucc := fun hc => hc.2 a (le_refl a.val) hpa
      have hiff : ((∀ x : Fin M, x < a → P x) ∧ (∀ x : Fin M, a < x → ¬ P x)) ↔ cut a.succ := by
        constructor
        · rintro ⟨hl, hr⟩
          refine ⟨fun x hx => ?_, fun x hx => hr x (by show a.val < x.val; simp at hx; omega)⟩
          simp only [Fin.val_succ] at hx
          by_cases hxa : x = a
          · subst hxa; exact hpa
          · exact hl x (by show x.val < a.val; have := Fin.val_ne_of_ne hxa; omega)
        · rintro ⟨hl, hr⟩
          exact ⟨fun x hx => hl x (by simp; omega), fun x hx => hr x (by simp; omega)⟩
      rw [if_neg h1, zero_add]
      exact if_congr hiff rfl rfl
    · have h2 : ¬ cut a.succ := fun hc => hpa (hc.1 a (by simp))
      have hiff : ((∀ x : Fin M, x < a → P x) ∧ (∀ x : Fin M, a < x → ¬ P x)) ↔ cut a.castSucc := by
        constructor
        · rintro ⟨hl, hr⟩
          refine ⟨fun x hx => hl x (by show x.val < a.val; simpa using hx), fun x hx => ?_⟩
          simp only [Fin.coe_castSucc] at hx
          by_cases hxa : x = a
          · subst hxa; exact hpa
          · exact hr x (by show a.val < x.val; have := Fin.val_ne_of_ne hxa; omega)
        · rintro ⟨hl, hr⟩
          refine ⟨fun x hx => hl x (by simp [Fin.coe_castSucc]; exact hx),
            fun x hx => hr x (by simp [Fin.coe_castSucc]; exact le_of_lt hx)⟩
      rw [if_neg h2, add_zero]
      exact if_congr hiff rfl rfl
  have hsum :
      (∑ a : Fin M,
        if (∀ x : Fin M, x < a → P x) ∧ (∀ x : Fin M, a < x → ¬ P x) then (1 : ZMod 2) else 0) =
      ∑ a : Fin M, ((if cut a.castSucc then (1 : ZMod 2) else 0) +
        (if cut a.succ then (1 : ZMod 2) else 0)) :=
    Finset.sum_congr rfl (fun a _ => hterm a)
  rw [hsum, sum_zmod2_telescope (fun k => if cut k then (1 : ZMod 2) else 0)]
  have h0 : cut 0 ↔ ∀ x : Fin M, ¬ P x := by
    simp [cut]
  have hlast : cut (Fin.last M) ↔ ∀ x : Fin M, P x := by
    constructor
    · intro h x; exact h.1 x x.isLt
    · intro h; exact ⟨fun x _ => h x, fun x hx => absurd hx (not_le_of_gt x.isLt)⟩
  rw [add_comm]
  congr 1
  · exact if_congr hlast rfl rfl
  · exact if_congr h0 rfl rfl

private lemma finset_cut_points_zmod2 {n : ℕ} (S : Finset (Fin (n + 1)))
    (P : Fin (n + 1) → Prop) :
    (∑ v ∈ S,
      if (∀ x ∈ S, x < v → P x) ∧ (∀ x ∈ S, v < x → ¬ P x)
      then (1 : ZMod 2) else 0) =
    (if (∀ x ∈ S, P x) then (1 : ZMod 2) else 0) +
    (if (∀ x ∈ S, ¬ P x) then (1 : ZMod 2) else 0) := by
  let e : Fin S.card ↪o Fin (n + 1) := S.orderEmbOfFin rfl
  have he_mem : ∀ a : Fin S.card, e a ∈ S := fun a => Finset.orderEmbOfFin_mem S rfl a
  have hsum :
      (∑ v ∈ S,
        if (∀ x ∈ S, x < v → P x) ∧ (∀ x ∈ S, v < x → ¬ P x) then (1 : ZMod 2) else 0) =
      ∑ a : Fin S.card,
        if (∀ b : Fin S.card, b < a → P (e b)) ∧ (∀ b : Fin S.card, a < b → ¬ P (e b))
        then (1 : ZMod 2) else 0 := by
    symm
    refine Finset.sum_nbij (fun a => e a) (fun a _ => he_mem a)
      (fun a₁ _ a₂ _ h => e.injective h) ?_ ?_
    · intro v hv
      rw [Finset.mem_coe] at hv
      have hr : v ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hv
      rcases hr with ⟨a, rfl⟩
      exact ⟨a, Finset.mem_coe.mpr (Finset.mem_univ a), rfl⟩
    · intro a _
      have hiff :
          ((∀ b : Fin S.card, b < a → P (e b)) ∧ (∀ b : Fin S.card, a < b → ¬ P (e b))) ↔
          ((∀ x ∈ S, x < e a → P x) ∧ (∀ x ∈ S, e a < x → ¬ P x)) := by
        constructor
        · rintro ⟨hl, hr⟩
          refine ⟨fun x hx hlt => ?_, fun x hx hlt => ?_⟩
          · have hr' : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
            rcases hr' with ⟨b, rfl⟩
            exact hl b (e.lt_iff_lt.mp hlt)
          · have hr' : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
            rcases hr' with ⟨b, rfl⟩
            exact hr b (e.lt_iff_lt.mp hlt)
        · rintro ⟨hl, hr⟩
          exact ⟨fun b hlt => hl (e b) (he_mem b) (e.lt_iff_lt.mpr hlt),
            fun b hlt => hr (e b) (he_mem b) (e.lt_iff_lt.mpr hlt)⟩
      exact if_congr hiff rfl rfl
  rw [hsum, card_cut_points_zmod2 (fun a => P (e a))]
  have hall : (∀ a : Fin S.card, P (e a)) ↔ ∀ x ∈ S, P x := by
    constructor
    · intro h x hx
      have hr : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hr with ⟨a, rfl⟩
      exact h a
    · intro h a; exact h (e a) (he_mem a)
  have hnone : (∀ a : Fin S.card, ¬ P (e a)) ↔ ∀ x ∈ S, ¬ P x := by
    constructor
    · intro h x hx
      have hr : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hr with ⟨a, rfl⟩
      exact h a
    · intro h a; exact h (e a) (he_mem a)
  congr 1
  · exact if_congr hall rfl rfl
  · exact if_congr hnone rfl rfl

/-! ### Characterization of `i`-regular pairs `(A, B)` -/

/-- `(A, B)` is an `i`-regular pair on `Fin (n + 1)`. -/
private def IsRegular (i n : ℕ) (A B : Finset (Fin (n + 1))) : Prop :=
  ∃ s : Fin (i + 1) → Fin (n + 1), StrictMono s ∧
    cupIFirstSet i n s = A ∧ cupISecondSet i n s = B

private lemma mem_cupIFirstSet_of_mem_range {i n : ℕ} {s : Fin (i + 1) → Fin (n + 1)}
    (hs : StrictMono s) (k : Fin (i + 1)) : s k ∈ cupIFirstSet i n s := by
  simp only [cupIFirstSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hk0 : k.val = 0
  · left
    have hk : k = 0 := Fin.ext hk0
    subst hk; exact le_rfl
  · by_cases hkeven : Even k.val
    · right; left
      let j : Fin i := ⟨k.val - 1, by omega⟩
      refine ⟨j, ?_, ?_, ?_⟩
      · rcases hkeven with ⟨m, hm⟩
        refine ⟨m - 1, ?_⟩
        show k.val - 1 = 2 * (m - 1) + 1
        omega
      · exact (hs.le_iff_le).mpr (by show k.val - 1 ≤ k.val; omega)
      · exact (hs.le_iff_le).mpr (by show k.val ≤ k.val - 1 + 1; omega)
    · have hkodd : Odd k.val := Nat.not_even_iff_odd.mp hkeven
      by_cases hklast : k.val = i
      · right; right
        have hk : k = Fin.last i := Fin.ext hklast
        subst hk
        exact ⟨hkodd, le_rfl⟩
      · right; left
        let j : Fin i := ⟨k.val, by omega⟩
        refine ⟨j, hkodd, ?_, ?_⟩
        · exact (hs.le_iff_le).mpr (le_refl k.val)
        · exact (hs.le_iff_le).mpr (by show k.val ≤ k.val + 1; omega)

private lemma mem_cupISecondSet_of_mem_range {i n : ℕ} {s : Fin (i + 1) → Fin (n + 1)}
    (hs : StrictMono s) (k : Fin (i + 1)) : s k ∈ cupISecondSet i n s := by
  simp only [cupISecondSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hkeven : Even k.val
  · by_cases hklast : k.val = i
    · right
      have hk : k = Fin.last i := Fin.ext hklast
      subst hk
      exact ⟨hkeven, le_rfl⟩
    · left
      let j : Fin i := ⟨k.val, by omega⟩
      refine ⟨j, hkeven, ?_, ?_⟩
      · exact (hs.le_iff_le).mpr (le_refl k.val)
      · exact (hs.le_iff_le).mpr (by show k.val ≤ k.val + 1; omega)
  · have hkodd : Odd k.val := Nat.not_even_iff_odd.mp hkeven
    have hkpos : 0 < k.val := by
      rcases hkodd with ⟨m, hm⟩; omega
    left
    let j : Fin i := ⟨k.val - 1, by omega⟩
    refine ⟨j, ?_, ?_, ?_⟩
    · rcases hkodd with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      show k.val - 1 = m + m
      omega
    · exact (hs.le_iff_le).mpr (by show k.val - 1 ≤ k.val; omega)
    · exact (hs.le_iff_le).mpr (by show k.val ≤ k.val - 1 + 1; omega)

private lemma cupIFirstSet_inter_secondSet {i n : ℕ} {s : Fin (i + 1) → Fin (n + 1)}
    (hs : StrictMono s) :
    cupIFirstSet i n s ∩ cupISecondSet i n s = Finset.univ.image s := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hA, hB⟩
    simp only [cupIFirstSet, cupISecondSet, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    rcases hA with hle0 | ⟨j₁, hj₁, h1l, h1r⟩ | ⟨hi_odd, hge_last⟩
    · rcases hB with ⟨j₂, _, h2l, _⟩ | ⟨_, hge2⟩
      · have h0le : s 0 ≤ s j₂.castSucc := hs.monotone (Fin.zero_le _)
        have hxeq : x = s 0 := le_antisymm hle0 (le_trans h0le h2l)
        exact ⟨0, hxeq.symm⟩
      · have h0le : s 0 ≤ s (Fin.last i) := hs.monotone (Fin.zero_le _)
        have hxeq : x = s 0 := le_antisymm hle0 (le_trans h0le hge2)
        exact ⟨0, hxeq.symm⟩
    · rcases hB with ⟨j₂, hj₂, h2l, h2r⟩ | ⟨hi_even, hge2⟩
      · have hjne : j₁.val ≠ j₂.val := by
          intro h
          rw [h] at hj₁
          exact Nat.not_even_iff_odd.mpr hj₁ hj₂
        by_cases hlt : j₁.val < j₂.val
        · have hle : j₁.succ ≤ j₂.castSucc := by show j₁.val + 1 ≤ j₂.val; omega
          have hxeq : x = s j₁.succ := le_antisymm h1r (le_trans (hs.monotone hle) h2l)
          exact ⟨j₁.succ, hxeq.symm⟩
        · have hle : j₂.succ ≤ j₁.castSucc := by show j₂.val + 1 ≤ j₁.val; omega
          have hxeq : x = s j₂.succ := le_antisymm h2r (le_trans (hs.monotone hle) h1l)
          exact ⟨j₂.succ, hxeq.symm⟩
      · have hle : j₁.succ ≤ Fin.last i := Fin.le_last _
        have hxeq : x = s (Fin.last i) := le_antisymm (le_trans h1r (hs.monotone hle)) hge2
        exact ⟨Fin.last i, hxeq.symm⟩
    · rcases hB with ⟨j₂, _, _, h2r⟩ | ⟨hi_even, _⟩
      · have hle : j₂.succ ≤ Fin.last i := Fin.le_last _
        have hxeq : x = s (Fin.last i) := le_antisymm (le_trans h2r (hs.monotone hle)) hge_last
        exact ⟨Fin.last i, hxeq.symm⟩
      · exact False.elim (Nat.not_even_iff_odd.mpr hi_odd hi_even)
  · rintro ⟨k, rfl⟩
    exact ⟨mem_cupIFirstSet_of_mem_range hs k, mem_cupISecondSet_of_mem_range hs k⟩

private lemma cupIFirstSet_union_secondSet {i n : ℕ} {s : Fin (i + 1) → Fin (n + 1)}
    (_hs : StrictMono s) :
    cupIFirstSet i n s ∪ cupISecondSet i n s = Finset.univ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  by_cases h0 : x ≤ s 0
  · left
    simp only [cupIFirstSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inl h0
  · by_cases hlast : s (Fin.last i) ≤ x
    · rcases Nat.even_or_odd i with heven | hodd
      · right
        simp only [cupISecondSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨heven, hlast⟩
      · left
        simp only [cupIFirstSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr ⟨hodd, hlast⟩)
    · push_neg at h0 hlast
      let S := Finset.univ.filter (fun k : Fin (i + 1) => s k ≤ x)
      have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h0⟩⟩
      let k := S.max' hSne
      have hk_le : s k ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have hk_lt_i : k.val < i := by
        by_contra hge
        have hkeq : k = Fin.last i := Fin.ext (by
          rw [Fin.val_last]
          have hlt := k.isLt
          omega)
        rw [hkeq] at hk_le
        exact not_le_of_gt hlast hk_le
      let j : Fin i := ⟨k.val, hk_lt_i⟩
      have hj_cast : j.castSucc = k := Fin.ext rfl
      have hlt_succ : x ≤ s j.succ := by
        by_contra hgt
        push_neg at hgt
        have hmem : j.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hgt⟩
        have hmax : j.succ ≤ k := Finset.le_max' S j.succ hmem
        have hmax' : k.val + 1 ≤ k.val := hmax
        omega
      rcases Nat.even_or_odd j.val with heven | hodd
      · right
        simp only [cupISecondSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl ⟨j, heven, by rw [hj_cast]; exact hk_le, hlt_succ⟩
      · left
        simp only [cupIFirstSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr (Or.inl ⟨j, hodd, by rw [hj_cast]; exact hk_le, hlt_succ⟩)

private lemma rank_image_eq {i n : ℕ} {s : Fin (i + 1) → Fin (n + 1)}
    (hs : StrictMono s) (x : Fin (n + 1)) :
    ((Finset.univ.image s).filter (· < x)).card =
      (Finset.univ.filter (fun k : Fin (i + 1) => s k < x)).card := by
  symm
  refine Finset.card_bij (fun k _ => s k) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, hk.2⟩
  · intro k₁ _ k₂ _ h; exact hs.injective h
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_image] at hy
    rcases hy.1 with ⟨k, _, rfl⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hy.2⟩, rfl⟩

private lemma mem_cupIFirstSet_iff_even_rank {i n : ℕ} {s : Fin (i + 1) → Fin (n + 1)}
    (hs : StrictMono s) {x : Fin (n + 1)} (hx : x ∉ Finset.univ.image s) :
    x ∈ cupIFirstSet i n s ↔ Even (((Finset.univ.image s).filter (· < x)).card) := by
  rw [rank_image_eq hs x]
  by_cases h0 : x < s 0
  · have hfilt : Finset.univ.filter (fun k : Fin (i + 1) => s k < x) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
      have h0le : s 0 ≤ s k := hs.monotone (Fin.zero_le k)
      exact not_lt_of_ge (le_trans h0.le h0le)
    rw [hfilt, Finset.card_empty]
    simp only [Even.zero, iff_true, cupIFirstSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inl h0.le
  · have h0' : s 0 < x := lt_of_le_of_ne (not_lt.mp h0)
      (fun heq => hx (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, heq⟩))
    by_cases hlast : s (Fin.last i) < x
    · have hfilt : Finset.univ.filter (fun k : Fin (i + 1) => s k < x) = Finset.univ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_of_le_of_lt (hs.monotone (Fin.le_last k)) hlast
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
      have hiff_even : Even (i + 1) ↔ Odd i := Nat.even_add_one.trans Nat.not_even_iff_odd
      rw [hiff_even]
      simp only [cupIFirstSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (hle0 | ⟨j, _, _, hjr⟩ | ⟨hodd, _⟩)
        · exact absurd hle0 (not_le_of_gt h0')
        · exact absurd (le_trans hjr (hs.monotone (Fin.le_last _))) (not_le_of_gt hlast)
        · exact hodd
      · intro hodd
        exact Or.inr (Or.inr ⟨hodd, hlast.le⟩)
    · have hlast' : x < s (Fin.last i) :=
        lt_of_le_of_ne (not_lt.mp hlast)
          (fun heq => hx (Finset.mem_image.mpr ⟨Fin.last i, Finset.mem_univ _, heq.symm⟩))
      let S := Finset.univ.filter (fun k : Fin (i + 1) => s k < x)
      have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0'⟩⟩
      let k := S.max' hSne
      have hk_lt : s k < x := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have hk_lt_i : k.val < i := by
        by_contra hge
        have hkeq : k = Fin.last i := Fin.ext (by
          rw [Fin.val_last]
          have hlt := k.isLt
          omega)
        rw [hkeq] at hk_lt
        exact not_lt_of_gt hlast' hk_lt
      let j : Fin i := ⟨k.val, hk_lt_i⟩
      have hj_cast : j.castSucc = k := Fin.ext rfl
      have hlt_succ : x < s j.succ := by
        by_contra hge
        have hle := not_lt.mp hge
        have hlt' : s j.succ < x :=
          lt_of_le_of_ne hle (fun heq => hx (Finset.mem_image.mpr ⟨j.succ, Finset.mem_univ _, heq⟩))
        have hmem : j.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩
        have hmax : j.succ ≤ k := Finset.le_max' S j.succ hmem
        have hmax' : k.val + 1 ≤ k.val := hmax
        omega
      have hcard : S.card = j.val + 1 := by
        have hSeq : S = Finset.univ.filter (fun m : Fin (i + 1) => m.val < j.val + 1) := by
          ext m
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hm
            have hle := Finset.le_max' S m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
            show m.val < k.val + 1
            have : m.val ≤ k.val := hle
            omega
          · intro hm
            have hm' : m.val < k.val + 1 := hm
            have hle : m ≤ k := Nat.le_of_lt_succ hm'
            exact lt_of_le_of_lt (hs.monotone hle) hk_lt
        rw [hSeq]
        trans (Finset.range (j.val + 1)).card
        · refine Finset.card_bij (fun m _ => m.val) ?_ ?_ ?_
          · intro m hm
            rw [Finset.mem_filter] at hm
            exact Finset.mem_range.mpr hm.2
          · intro m₁ _ m₂ _ h; exact Fin.ext h
          · intro a ha
            rw [Finset.mem_range] at ha
            exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
        · exact Finset.card_range _
      change x ∈ cupIFirstSet i n s ↔ Even S.card
      rw [hcard]
      have hiff_even : Even (j.val + 1) ↔ Odd j.val := Nat.even_add_one.trans Nat.not_even_iff_odd
      rw [hiff_even]
      simp only [cupIFirstSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (hle0 | ⟨j', hj'odd, hj'l, hj'r⟩ | ⟨_, hge_last⟩)
        · exact absurd hle0 (not_le_of_gt h0')
        · have hjeq : j' = j := by
            ext
            have h1 : j'.castSucc < j.succ := hs.lt_iff_lt.mp (lt_of_le_of_lt hj'l hlt_succ)
            have h2 : j.castSucc < j'.succ := hs.lt_iff_lt.mp (lt_of_lt_of_le (by rw [hj_cast]; exact hk_lt) hj'r)
            show j'.val = j.val
            have h1' : j'.val < j.val + 1 := h1
            have h2' : j.val < j'.val + 1 := h2
            omega
          subst hjeq
          exact hj'odd
        · exact absurd hge_last (not_le_of_gt hlast')
      · intro hodd
        exact Or.inr (Or.inl ⟨j, hodd, by rw [hj_cast]; exact hk_lt.le, hlt_succ.le⟩)

/-- Purely set-theoretic characterization of `IsRegular i n A B`. -/
private lemma isRegular_iff (i n : ℕ) (A B : Finset (Fin (n + 1))) :
    IsRegular i n A B ↔
      A ∪ B = Finset.univ ∧ (A ∩ B).card = i + 1 ∧
      ∀ x : Fin (n + 1), x ∉ A ∩ B →
        (x ∈ A ↔ Even (((A ∩ B).filter (· < x)).card)) := by
  constructor
  · rintro ⟨s, hs, rfl, rfl⟩
    refine ⟨cupIFirstSet_union_secondSet hs, ?_, ?_⟩
    · rw [cupIFirstSet_inter_secondSet hs, Finset.card_image_of_injective _ hs.injective,
        Finset.card_univ, Fintype.card_fin]
    · intro x hx
      rw [cupIFirstSet_inter_secondSet hs] at hx ⊢
      exact mem_cupIFirstSet_iff_even_rank hs hx
  · rintro ⟨hun, hcard, hpar⟩
    let s : Fin (i + 1) → Fin (n + 1) := (A ∩ B).orderEmbOfFin hcard
    have hs : StrictMono s := ((A ∩ B).orderEmbOfFin hcard).strictMono
    have himg : Finset.univ.image s = A ∩ B := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hr : x ∈ Set.range ((A ∩ B).orderEmbOfFin hcard) ↔ x ∈ A ∩ B := by
        rw [Finset.range_orderEmbOfFin]; rfl
      exact hr
    refine ⟨s, hs, ?_, ?_⟩
    · ext x
      by_cases hx : x ∈ A ∩ B
      · have hx' : x ∈ Finset.univ.image s := himg.symm ▸ hx
        rcases Finset.mem_image.mp hx' with ⟨k, _, rfl⟩
        simp [mem_cupIFirstSet_of_mem_range hs k, (Finset.mem_inter.mp hx).1]
      · have hx' : x ∉ Finset.univ.image s := fun h => hx (himg ▸ h)
        rw [mem_cupIFirstSet_iff_even_rank hs hx', himg, ← hpar x hx]
    · ext x
      by_cases hx : x ∈ A ∩ B
      · have hx' : x ∈ Finset.univ.image s := himg.symm ▸ hx
        rcases Finset.mem_image.mp hx' with ⟨k, _, rfl⟩
        simp [mem_cupISecondSet_of_mem_range hs k, (Finset.mem_inter.mp hx).2]
      · have hx' : x ∉ Finset.univ.image s := fun h => hx (himg ▸ h)
        have hnotA : x ∈ cupISecondSet i n s ↔ x ∉ cupIFirstSet i n s := by
          constructor
          · intro hB hA
            have hint : x ∈ cupIFirstSet i n s ∩ cupISecondSet i n s :=
              Finset.mem_inter.mpr ⟨hA, hB⟩
            rw [cupIFirstSet_inter_secondSet hs] at hint
            exact hx' hint
          · intro hnotA
            have hun' : x ∈ cupIFirstSet i n s ∪ cupISecondSet i n s := by
              rw [cupIFirstSet_union_secondSet hs]; exact Finset.mem_univ x
            exact (Finset.mem_union.mp hun').resolve_left hnotA
        have hnotA2 : x ∈ B ↔ x ∉ A := by
          constructor
          · intro hB hA; exact hx (Finset.mem_inter.mpr ⟨hA, hB⟩)
          · intro hnotA
            have hun' : x ∈ A ∪ B := by rw [hun]; exact Finset.mem_univ x
            exact (Finset.mem_union.mp hun').resolve_left hnotA
        rw [hnotA, hnotA2, mem_cupIFirstSet_iff_even_rank hs hx', himg, ← hpar x hx]

/-- Uniqueness of the strictly increasing tuple `s` witnessing `IsRegular i n A B`. -/
private lemma regular_tuple_unique {i n : ℕ} {s₁ s₂ : Fin (i + 1) → Fin (n + 1)}
    (hs₁ : StrictMono s₁) (hs₂ : StrictMono s₂)
    (hA : cupIFirstSet i n s₁ = cupIFirstSet i n s₂)
    (hB : cupISecondSet i n s₁ = cupISecondSet i n s₂) :
    s₁ = s₂ := by
  have himg : Finset.univ.image s₁ = Finset.univ.image s₂ := by
    rw [← cupIFirstSet_inter_secondSet hs₁, ← cupIFirstSet_inter_secondSet hs₂, hA, hB]
  have hcard : (Finset.univ.image s₁).card = i + 1 := by
    rw [Finset.card_image_of_injective _ hs₁.injective, Finset.card_univ, Fintype.card_fin]
  have h1 : s₁ = ⇑((Finset.univ.image s₁).orderEmbOfFin hcard) :=
    Finset.orderEmbOfFin_unique hcard
      (fun k => Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩) hs₁
  have h2 : s₂ = ⇑((Finset.univ.image s₁).orderEmbOfFin hcard) :=
    Finset.orderEmbOfFin_unique hcard
      (fun k => by rw [himg]; exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩) hs₂
  exact h1.trans h2.symm

/-! ### Pair-indexed representation of `cupI`, `δ(cupI)`, and `cupI (δφ) ψ` -/

private noncomputable def evalPair {X : Type} [TopologicalSpace X] {p q n : ℕ}
    (σ : SingSimplex X n) (φ : SingCochain X p) (ψ : SingCochain X q)
    (P : Finset (Fin (n + 1)) × Finset (Fin (n + 1))) : ZMod 2 :=
  if hA : P.1.card = p + 1 then
    if hB : P.2.card = q + 1 then
      φ (σ.comp (faceOfSubset P.1 hA)) * ψ (σ.comp (faceOfSubset P.2 hB))
    else 0
  else 0

private lemma cupI_eq_sum_pairs {X : Type} [TopologicalSpace X] (i p q : ℕ)
    (φ : SingCochain X p) (ψ : SingCochain X q) (σ : SingSimplex X (p + q - i)) :
    cupI i p q φ ψ σ =
      ∑ P : Finset (Fin (p + q - i + 1)) × Finset (Fin (p + q - i + 1)),
        (if IsRegular i (p + q - i) P.1 P.2 then (1 : ZMod 2) else 0) * evalPair σ φ ψ P := by
  change cupICochain i p q φ ψ σ = _
  unfold cupICochain
  have hL :
      (∑ s : Fin (i + 1) → Fin (p + q - i + 1),
        if hs : StrictMono s then
          if hA : (cupIFirstSet i (p + q - i) s).card = p + 1 then
            if hB : (cupISecondSet i (p + q - i) s).card = q + 1 then
              φ (σ.comp (faceOfSubset (cupIFirstSet i (p + q - i) s) hA)) *
                ψ (σ.comp (faceOfSubset (cupISecondSet i (p + q - i) s) hB))
            else 0
          else 0
        else 0) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin (i + 1) → Fin (p + q - i + 1) => StrictMono s),
        evalPair σ φ ψ (cupIFirstSet i (p + q - i) s, cupISecondSet i (p + q - i) s) := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun s : Fin (i + 1) → Fin (p + q - i + 1) => StrictMono s) Finset.univ)]
    · apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mem_filter] at hs
      simp only [hs.2, ↓reduceDIte, evalPair]
    · intro s _ hns
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hns
      simp [hns]
  have hR :
      (∑ P : Finset (Fin (p + q - i + 1)) × Finset (Fin (p + q - i + 1)),
        (if IsRegular i (p + q - i) P.1 P.2 then (1 : ZMod 2) else 0) * evalPair σ φ ψ P) =
      ∑ P ∈ Finset.univ.filter (fun P : Finset (Fin (p + q - i + 1)) × Finset (Fin (p + q - i + 1)) =>
          IsRegular i (p + q - i) P.1 P.2),
        evalPair σ φ ψ P := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro P _
    by_cases h : IsRegular i (p + q - i) P.1 P.2 <;> simp [h]
  rw [hL, hR]
  refine Finset.sum_nbij
    (fun s => (cupIFirstSet i (p + q - i) s, cupISecondSet i (p + q - i) s))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨Finset.mem_univ _, s, hs.2, rfl, rfl⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
    rcases Prod.mk.inj heq with ⟨hA, hB⟩
    exact regular_tuple_unique hs₁.2 hs₂.2 hA hB
  · intro P hP
    rw [Finset.mem_coe, Finset.mem_filter] at hP
    rcases hP.2 with ⟨s, hs, hA, hB⟩
    exact ⟨s, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩), Prod.ext hA hB⟩

private lemma cochainCast_cupI_eq_sum_pairs {X : Type} [TopologicalSpace X]
    {i p q N : ℕ} (h : p + q - i = N)
    (φ : SingCochain X p) (ψ : SingCochain X q) (σ : SingSimplex X N) :
    cochainCast h (cupI i p q φ ψ) σ =
      ∑ P : Finset (Fin (N + 1)) × Finset (Fin (N + 1)),
        (if IsRegular i N P.1 P.2 then (1 : ZMod 2) else 0) * evalPair σ φ ψ P := by
  subst h
  simp only [cochainCast, LinearEquiv.refl_apply]
  exact cupI_eq_sum_pairs i p q φ ψ σ

private lemma faceMap_comp_faceOfSubset {p n : ℕ} (v : Fin (n + 2))
    (A : Finset (Fin (n + 1))) (hA : A.card = p + 1) :
    (faceMap v).comp (faceOfSubset A hA) =
      faceOfSubset (A.map (Fin.succAboveOrderEmb v).toEmbedding)
        (by rw [Finset.card_map, hA]) := by
  unfold faceMap faceOfSubset
  change SimplexCategory.toTop.map (SimplexCategory.mkHom (A.orderEmbOfFin hA).toOrderHom) ≫
      SimplexCategory.toTop.map (SimplexCategory.δ v) =
    SimplexCategory.toTop.map
      (SimplexCategory.mkHom
        ((A.map (Fin.succAboveOrderEmb v).toEmbedding).orderEmbOfFin
          (by rw [Finset.card_map, hA])).toOrderHom)
  rw [← Functor.map_comp]
  congr 1
  ext k
  have huniq :
      ⇑((A.orderEmbOfFin hA).trans (Fin.succAboveOrderEmb v)) =
      ⇑((A.map (Fin.succAboveOrderEmb v).toEmbedding).orderEmbOfFin
        (by rw [Finset.card_map, hA])) := by
    apply Finset.orderEmbOfFin_unique
    · intro j
      exact Finset.mem_map.mpr ⟨A.orderEmbOfFin hA j, Finset.orderEmbOfFin_mem A hA j, rfl⟩
    · exact (Fin.succAboveOrderEmb v).strictMono.comp (A.orderEmbOfFin hA).strictMono
  have hk := congrFun huniq k
  simpa [SimplexCategory.δ, SimplexCategory.comp_toOrderHom] using congrArg Fin.val hk

private lemma faceOfSubset_comp_faceMap {p n : ℕ}
    (A : Finset (Fin (n + 1))) (hA : A.card = p + 2) (j : Fin (p + 2)) :
    (faceOfSubset A hA).comp (faceMap j) =
      faceOfSubset (A.erase (A.orderEmbOfFin hA j))
        (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem A hA j), hA]; omega) := by
  unfold faceMap faceOfSubset
  change SimplexCategory.toTop.map (SimplexCategory.δ j) ≫
      SimplexCategory.toTop.map (SimplexCategory.mkHom (A.orderEmbOfFin hA).toOrderHom) =
    SimplexCategory.toTop.map
      (SimplexCategory.mkHom
        ((A.erase (A.orderEmbOfFin hA j)).orderEmbOfFin
          (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem A hA j), hA]; omega)).toOrderHom)
  rw [← Functor.map_comp]
  congr 1
  ext k
  have huniq :
      ⇑((Fin.succAboveOrderEmb j).trans (A.orderEmbOfFin hA)) =
      ⇑((A.erase (A.orderEmbOfFin hA j)).orderEmbOfFin
        (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem A hA j), hA]; omega)) := by
    apply Finset.orderEmbOfFin_unique
    · intro m
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.orderEmbOfFin_mem A hA _⟩
      intro heq
      have hne : j.succAbove m ≠ j := Fin.succAbove_ne j m
      exact hne ((A.orderEmbOfFin hA).injective heq)
    · exact (A.orderEmbOfFin hA).strictMono.comp (Fin.succAboveOrderEmb j).strictMono
  have hk := congrFun huniq k
  simpa [SimplexCategory.δ, SimplexCategory.comp_toOrderHom] using congrArg Fin.val hk

/-- Indicator count (in `ZMod 2`) of `(A, B)` in `δ(φ ⌣_i ψ)`. -/
private noncomputable def lhsCount (i n : ℕ)
    (P : Finset (Fin (n + 2)) × Finset (Fin (n + 2))) : ZMod 2 :=
  ∑ v : Fin (n + 2),
    if ∃ A₀ B₀ : Finset (Fin (n + 1)),
        IsRegular i n A₀ B₀ ∧
        A₀.map (Fin.succAboveOrderEmb v).toEmbedding = P.1 ∧
        B₀.map (Fin.succAboveOrderEmb v).toEmbedding = P.2
    then (1 : ZMod 2) else 0

/-- Indicator count (in `ZMod 2`) of `(A, B)` in `δφ ⌣_i ψ`. -/
private noncomputable def tACount (i m : ℕ)
    (P : Finset (Fin (m + 1)) × Finset (Fin (m + 1))) : ZMod 2 :=
  ∑ v ∈ P.1ᶜ,
    if IsRegular i m (insert v P.1) P.2 then (1 : ZMod 2) else 0

/-- Indicator count (in `ZMod 2`) of `(A, B)` in `φ ⌣_i δψ`. -/
private noncomputable def tBCount (i m : ℕ)
    (P : Finset (Fin (m + 1)) × Finset (Fin (m + 1))) : ZMod 2 :=
  ∑ v ∈ P.2ᶜ,
    if IsRegular i m P.1 (insert v P.2) then (1 : ZMod 2) else 0

private lemma coboundary_cupI_eq_sum_pairs {X : Type} [TopologicalSpace X]
    (i p q : ℕ) (φ : SingCochain X p) (ψ : SingCochain X q)
    (σ : SingSimplex X (p + q - i + 1)) :
    coboundary X (p + q - i) (cupI i p q φ ψ) σ =
      ∑ P : Finset (Fin (p + q - i + 2)) × Finset (Fin (p + q - i + 2)),
        lhsCount i (p + q - i) P * evalPair σ φ ψ P := by
  change ∑ v : Fin (p + q - i + 2), cupI i p q φ ψ (σ.comp (faceMap v)) = _
  simp_rw [cupI_eq_sum_pairs, lhsCount, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  symm
  apply Finset.sum_congr rfl
  intro v _
  have hL :
      (∑ Q : Finset (Fin (p + q - i + 1)) × Finset (Fin (p + q - i + 1)),
        (if IsRegular i (p + q - i) Q.1 Q.2 then (1 : ZMod 2) else 0) *
          evalPair (σ.comp (faceMap v)) φ ψ Q) =
      ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Fin (p + q - i + 1)) × Finset (Fin (p + q - i + 1)) =>
          IsRegular i (p + q - i) Q.1 Q.2),
        evalPair (σ.comp (faceMap v)) φ ψ Q := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro Q _
    by_cases h : IsRegular i (p + q - i) Q.1 Q.2 <;> simp [h]
  have hR :
      (∑ P : Finset (Fin (p + q - i + 2)) × Finset (Fin (p + q - i + 2)),
        (if ∃ A₀ B₀ : Finset (Fin (p + q - i + 1)),
            IsRegular i (p + q - i) A₀ B₀ ∧
            A₀.map (Fin.succAboveOrderEmb v).toEmbedding = P.1 ∧
            B₀.map (Fin.succAboveOrderEmb v).toEmbedding = P.2
         then (1 : ZMod 2) else 0) * evalPair σ φ ψ P) =
      ∑ P ∈ Finset.univ.filter (fun P : Finset (Fin (p + q - i + 2)) × Finset (Fin (p + q - i + 2)) =>
          ∃ A₀ B₀ : Finset (Fin (p + q - i + 1)),
            IsRegular i (p + q - i) A₀ B₀ ∧
            A₀.map (Fin.succAboveOrderEmb v).toEmbedding = P.1 ∧
            B₀.map (Fin.succAboveOrderEmb v).toEmbedding = P.2),
        evalPair σ φ ψ P := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro P _
    by_cases h : ∃ A₀ B₀ : Finset (Fin (p + q - i + 1)),
        IsRegular i (p + q - i) A₀ B₀ ∧
        A₀.map (Fin.succAboveOrderEmb v).toEmbedding = P.1 ∧
        B₀.map (Fin.succAboveOrderEmb v).toEmbedding = P.2
    · rw [if_pos h, if_pos h, one_mul]
    · rw [if_neg h, if_neg h, zero_mul]
  rw [hL, hR]
  refine Finset.sum_nbij
    (fun Q => (Q.1.map (Fin.succAboveOrderEmb v).toEmbedding,
               Q.2.map (Fin.succAboveOrderEmb v).toEmbedding))
    ?_ ?_ ?_ ?_
  · intro Q hQ
    rw [Finset.mem_filter] at hQ ⊢
    exact ⟨Finset.mem_univ _, Q.1, Q.2, hQ.2, rfl, rfl⟩
  · intro Q₁ _ Q₂ _ heq
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    exact Prod.ext (Finset.map_injective _ h1) (Finset.map_injective _ h2)
  · intro P hP
    rw [Finset.mem_coe, Finset.mem_filter] at hP
    rcases hP.2 with ⟨A₀, B₀, hreg, h1, h2⟩
    exact ⟨(A₀, B₀), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreg⟩),
      Prod.ext h1 h2⟩
  · intro Q _
    simp only [evalPair, Finset.card_map]
    split_ifs with hA hB
    · simp only [ContinuousMap.comp_assoc, faceMap_comp_faceOfSubset]
    · rfl
    · rfl

private lemma cupI_coboundary_left_eq_sum_pairs {X : Type} [TopologicalSpace X]
    {i p q N : ℕ} (h : (p + 1) + q - i = N)
    (φ : SingCochain X p) (ψ : SingCochain X q) (σ : SingSimplex X N) :
    cochainCast h (cupI i (p + 1) q (coboundary X p φ) ψ) σ =
      ∑ P : Finset (Fin (N + 1)) × Finset (Fin (N + 1)),
        tACount i N P * evalPair σ φ ψ P := by
  rw [cochainCast_cupI_eq_sum_pairs h]
  have hL :
      (∑ Q : Finset (Fin (N + 1)) × Finset (Fin (N + 1)),
        (if IsRegular i N Q.1 Q.2 then (1 : ZMod 2) else 0) *
          evalPair σ (coboundary X p φ) ψ Q) =
      ∑ Q : Finset (Fin (N + 1)) × Finset (Fin (N + 1)),
        ∑ v ∈ Q.1,
          (if IsRegular i N Q.1 Q.2 then (1 : ZMod 2) else 0) *
            evalPair σ φ ψ (Q.1.erase v, Q.2) := by
    apply Finset.sum_congr rfl
    intro Q _
    by_cases hreg : IsRegular i N Q.1 Q.2
    · simp only [hreg, ↓reduceIte, one_mul, evalPair]
      by_cases hA : Q.1.card = p + 2
      · by_cases hB : Q.2.card = q + 1
        · simp only [hA, hB, ↓reduceDIte]
          change (∑ j : Fin (p + 2), φ ((σ.comp (faceOfSubset Q.1 hA)).comp (faceMap j))) *
              ψ (σ.comp (faceOfSubset Q.2 hB)) = _
          rw [Finset.sum_mul]
          refine Finset.sum_nbij (fun j => Q.1.orderEmbOfFin hA j)
            (fun j _ => Finset.orderEmbOfFin_mem Q.1 hA j)
            (fun j₁ _ j₂ _ heq => (Q.1.orderEmbOfFin hA).injective heq) ?_ ?_
          · intro v hv
            rw [Finset.mem_coe] at hv
            have hr : v ∈ Set.range (Q.1.orderEmbOfFin hA) := by
              rw [Finset.range_orderEmbOfFin]; exact hv
            rcases hr with ⟨j, rfl⟩
            exact ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j), rfl⟩
          · intro j _
            have hcard : (Q.1.erase (Q.1.orderEmbOfFin hA j)).card = p + 1 := by
              rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem Q.1 hA j), hA]; omega
            simp only [hcard, hB, ↓reduceDIte, ContinuousMap.comp_assoc, faceOfSubset_comp_faceMap]
        · simp only [hA, hB, ↓reduceDIte]
          symm
          apply Finset.sum_eq_zero
          intro v _
          simp [hB]
      · simp only [hA, ↓reduceDIte]
        symm
        apply Finset.sum_eq_zero
        intro v hv
        have hne : (Q.1.erase v).card ≠ p + 1 := by
          rw [Finset.card_erase_of_mem hv]
          have hpos : 1 ≤ Q.1.card := Finset.card_pos.mpr ⟨v, hv⟩
          omega
        simp [hne]
    · simp [hreg]
  rw [hL]
  have hR :
      (∑ P : Finset (Fin (N + 1)) × Finset (Fin (N + 1)),
        tACount i N P * evalPair σ φ ψ P) =
      ∑ v : Fin (N + 1),
        ∑ P ∈ Finset.univ.filter (fun P : Finset (Fin (N + 1)) × Finset (Fin (N + 1)) => v ∉ P.1),
          (if IsRegular i N (insert v P.1) P.2 then (1 : ZMod 2) else 0) * evalPair σ φ ψ P := by
    simp_rw [tACount, Finset.sum_mul]
    trans ∑ P : Finset (Fin (N + 1)) × Finset (Fin (N + 1)),
        ∑ v : Fin (N + 1),
          if v ∉ P.1 then
            (if IsRegular i N (insert v P.1) P.2 then (1 : ZMod 2) else 0) * evalPair σ φ ψ P
          else 0
    · apply Finset.sum_congr rfl
      intro P _
      rw [← Finset.sum_filter (p := fun v => v ∉ P.1)]
      congr 1
      ext v; simp
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_filter]
  have hL2 :
      (∑ Q : Finset (Fin (N + 1)) × Finset (Fin (N + 1)),
        ∑ v ∈ Q.1,
          (if IsRegular i N Q.1 Q.2 then (1 : ZMod 2) else 0) *
            evalPair σ φ ψ (Q.1.erase v, Q.2)) =
      ∑ v : Fin (N + 1),
        ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Fin (N + 1)) × Finset (Fin (N + 1)) => v ∈ Q.1),
          (if IsRegular i N Q.1 Q.2 then (1 : ZMod 2) else 0) *
            evalPair σ φ ψ (Q.1.erase v, Q.2) := by
    trans ∑ Q : Finset (Fin (N + 1)) × Finset (Fin (N + 1)),
        ∑ v : Fin (N + 1),
          if v ∈ Q.1 then
            (if IsRegular i N Q.1 Q.2 then (1 : ZMod 2) else 0) *
              evalPair σ φ ψ (Q.1.erase v, Q.2)
          else 0
    · apply Finset.sum_congr rfl
      intro Q _
      rw [← Finset.sum_filter (p := fun v => v ∈ Q.1)]
      congr 1
      ext v; simp
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_filter]
  rw [hL2, hR]
  apply Finset.sum_congr rfl
  intro v _
  refine Finset.sum_nbij (fun Q => (Q.1.erase v, Q.2)) ?_ ?_ ?_ ?_
  · intro Q hQ
    rw [Finset.mem_filter] at hQ ⊢
    exact ⟨Finset.mem_univ _, Finset.not_mem_erase v Q.1⟩
  · intro Q₁ hQ₁ Q₂ hQ₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hQ₁ hQ₂
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    apply Prod.ext _ h2
    rw [← Finset.insert_erase hQ₁.2, ← Finset.insert_erase hQ₂.2, h1]
  · intro P hP
    rw [Finset.mem_coe, Finset.mem_filter] at hP
    refine ⟨(insert v P.1, P.2),
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self v P.1⟩),
      Prod.ext (Finset.erase_insert hP.2) rfl⟩
  · intro Q hQ
    rw [Finset.mem_filter] at hQ
    rw [Finset.insert_erase hQ.2]

private lemma cupI_coboundary_right_eq_sum_pairs {X : Type} [TopologicalSpace X]
    {i p q N : ℕ} (h : p + (q + 1) - i = N)
    (φ : SingCochain X p) (ψ : SingCochain X q) (σ : SingSimplex X N) :
    cochainCast h (cupI i p (q + 1) φ (coboundary X q ψ)) σ =
      ∑ P : Finset (Fin (N + 1)) × Finset (Fin (N + 1)),
        tBCount i N P * evalPair σ φ ψ P := by
  rw [cochainCast_cupI_eq_sum_pairs h]
  have hL :
      (∑ Q : Finset (Fin (N + 1)) × Finset (Fin (N + 1)),
        (if IsRegular i N Q.1 Q.2 then (1 : ZMod 2) else 0) *
          evalPair σ φ (coboundary X q ψ) Q) =
      ∑ Q : Finset (Fin (N + 1)) × Finset (Fin (N + 1)),
        ∑ v ∈ Q.2,
          (if IsRegular i N Q.1 Q.2 then (1 : ZMod 2) else 0) *
            evalPair σ φ ψ (Q.1, Q.2.erase v) := by
    apply Finset.sum_congr rfl
    intro Q _
    by_cases hreg : IsRegular i N Q.1 Q.2
    · simp only [hreg, ↓reduceIte, one_mul, evalPair]
      by_cases hA : Q.1.card = p + 1
      · by_cases hB : Q.2.card = q + 2
        · simp only [hA, hB, ↓reduceDIte]
          change φ (σ.comp (faceOfSubset Q.1 hA)) *
              (∑ j : Fin (q + 2), ψ ((σ.comp (faceOfSubset Q.2 hB)).comp (faceMap j))) = _
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (fun j => Q.2.orderEmbOfFin hB j)
            (fun j _ => Finset.orderEmbOfFin_mem Q.2 hB j)
            (fun j₁ _ j₂ _ heq => (Q.2.orderEmbOfFin hB).injective heq) ?_ ?_
          · intro v hv
            rw [Finset.mem_coe] at hv
            have hr : v ∈ Set.range (Q.2.orderEmbOfFin hB) := by
              rw [Finset.range_orderEmbOfFin]; exact hv
            rcases hr with ⟨j, rfl⟩
            exact ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j), rfl⟩
          · intro j _
            have hcard : (Q.2.erase (Q.2.orderEmbOfFin hB j)).card = q + 1 := by
              rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem Q.2 hB j), hB]; omega
            simp only [hA, hcard, ↓reduceDIte, ContinuousMap.comp_assoc, faceOfSubset_comp_faceMap]
        · simp only [hA, hB, ↓reduceDIte]
          symm
          apply Finset.sum_eq_zero
          intro v hv
          have hne : (Q.2.erase v).card ≠ q + 1 := by
            rw [Finset.card_erase_of_mem hv]
            have hpos : 1 ≤ Q.2.card := Finset.card_pos.mpr ⟨v, hv⟩
            omega
          simp [hA, hne]
      · simp only [hA, ↓reduceDIte]
        symm
        apply Finset.sum_eq_zero
        intro v _
        simp [hA]
    · simp [hreg]
  rw [hL]
  have hR :
      (∑ P : Finset (Fin (N + 1)) × Finset (Fin (N + 1)),
        tBCount i N P * evalPair σ φ ψ P) =
      ∑ v : Fin (N + 1),
        ∑ P ∈ Finset.univ.filter (fun P : Finset (Fin (N + 1)) × Finset (Fin (N + 1)) => v ∉ P.2),
          (if IsRegular i N P.1 (insert v P.2) then (1 : ZMod 2) else 0) * evalPair σ φ ψ P := by
    simp_rw [tBCount, Finset.sum_mul]
    trans ∑ P : Finset (Fin (N + 1)) × Finset (Fin (N + 1)),
        ∑ v : Fin (N + 1),
          if v ∉ P.2 then
            (if IsRegular i N P.1 (insert v P.2) then (1 : ZMod 2) else 0) * evalPair σ φ ψ P
          else 0
    · apply Finset.sum_congr rfl
      intro P _
      rw [← Finset.sum_filter (p := fun v => v ∉ P.2)]
      congr 1
      ext v; simp
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_filter]
  have hL2 :
      (∑ Q : Finset (Fin (N + 1)) × Finset (Fin (N + 1)),
        ∑ v ∈ Q.2,
          (if IsRegular i N Q.1 Q.2 then (1 : ZMod 2) else 0) *
            evalPair σ φ ψ (Q.1, Q.2.erase v)) =
      ∑ v : Fin (N + 1),
        ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Fin (N + 1)) × Finset (Fin (N + 1)) => v ∈ Q.2),
          (if IsRegular i N Q.1 Q.2 then (1 : ZMod 2) else 0) *
            evalPair σ φ ψ (Q.1, Q.2.erase v) := by
    trans ∑ Q : Finset (Fin (N + 1)) × Finset (Fin (N + 1)),
        ∑ v : Fin (N + 1),
          if v ∈ Q.2 then
            (if IsRegular i N Q.1 Q.2 then (1 : ZMod 2) else 0) *
              evalPair σ φ ψ (Q.1, Q.2.erase v)
          else 0
    · apply Finset.sum_congr rfl
      intro Q _
      rw [← Finset.sum_filter (p := fun v => v ∈ Q.2)]
      congr 1
      ext v; simp
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_filter]
  rw [hL2, hR]
  apply Finset.sum_congr rfl
  intro v _
  refine Finset.sum_nbij (fun Q => (Q.1, Q.2.erase v)) ?_ ?_ ?_ ?_
  · intro Q hQ
    rw [Finset.mem_filter] at hQ ⊢
    exact ⟨Finset.mem_univ _, Finset.not_mem_erase v Q.2⟩
  · intro Q₁ hQ₁ Q₂ hQ₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hQ₁ hQ₂
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    apply Prod.ext h1
    rw [← Finset.insert_erase hQ₁.2, ← Finset.insert_erase hQ₂.2, h2]
  · intro P hP
    rw [Finset.mem_coe, Finset.mem_filter] at hP
    refine ⟨(P.1, insert v P.2),
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self v P.2⟩),
      Prod.ext rfl (Finset.erase_insert hP.2)⟩
  · intro Q hQ
    rw [Finset.mem_filter] at hQ
    rw [Finset.insert_erase hQ.2]

private lemma cochainCast_cupI_swap_eq_sum_pairs {X : Type} [TopologicalSpace X]
    {i p q N : ℕ} (h : q + p - i = N)
    (φ : SingCochain X p) (ψ : SingCochain X q) (σ : SingSimplex X N) :
    cochainCast h (cupI i q p ψ φ) σ =
      ∑ P : Finset (Fin (N + 1)) × Finset (Fin (N + 1)),
        (if IsRegular i N P.2 P.1 then (1 : ZMod 2) else 0) * evalPair σ φ ψ P := by
  rw [cochainCast_cupI_eq_sum_pairs h]
  refine Finset.sum_nbij (fun P => (P.2, P.1))
    (fun _ _ => Finset.mem_univ _)
    (fun P₁ _ P₂ _ heq => by rcases Prod.mk.inj heq with ⟨h1, h2⟩; exact Prod.ext h2 h1)
    (fun P _ => ⟨(P.2, P.1), Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
    ?_
  intro P _
  simp only [evalPair]
  split_ifs <;> ring

/-! ### Pointwise coefficient identities for fixed `(A, B)` -/

private lemma map_succAbove_regular_iff {k n : ℕ} (v : Fin (n + 2))
    (A B : Finset (Fin (n + 2))) :
    (∃ A₀ B₀ : Finset (Fin (n + 1)),
      IsRegular k n A₀ B₀ ∧
      A₀.map (Fin.succAboveOrderEmb v).toEmbedding = A ∧
      B₀.map (Fin.succAboveOrderEmb v).toEmbedding = B) ↔
    (A ∪ B = Finset.univ.erase v ∧ (A ∩ B).card = k + 1 ∧
      ∀ x : Fin (n + 2), x ≠ v → x ∉ A ∩ B →
        (x ∈ A ↔ Even (((A ∩ B).filter (· < x)).card))) := by
  let f := Fin.succAboveOrderEmb v
  have hrange : Finset.univ.map f.toEmbedding = Finset.univ.erase v := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨a, rfl⟩; exact Fin.succAbove_ne v a
    · intro hne
      rcases Fin.exists_succAbove_eq hne with ⟨a, ha⟩
      exact ⟨a, ha⟩
  constructor
  · rintro ⟨A₀, B₀, hreg, rfl, rfl⟩
    rw [isRegular_iff] at hreg
    rcases hreg with ⟨hun, hcard, hpar⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← Finset.map_union, hun, hrange]
    · rw [← Finset.map_inter, Finset.card_map, hcard]
    · intro x hne hx
      rcases Fin.exists_succAbove_eq hne with ⟨a, rfl⟩
      have ha : a ∉ A₀ ∩ B₀ := by
        intro h
        apply hx
        rw [← Finset.map_inter]
        exact Finset.mem_map.mpr ⟨a, h, rfl⟩
      have hmem : v.succAbove a ∈ A₀.map f.toEmbedding ↔ a ∈ A₀ := by
        constructor
        · intro h
          rcases Finset.mem_map.mp h with ⟨b, hb, hba⟩
          rwa [f.injective hba] at hb
        · intro h
          exact Finset.mem_map.mpr ⟨a, h, rfl⟩
      have hfilt :
          ((A₀.map f.toEmbedding ∩ B₀.map f.toEmbedding).filter (· < v.succAbove a)).card =
          ((A₀ ∩ B₀).filter (· < a)).card := by
        rw [← Finset.map_inter]
        symm
        refine Finset.card_bij (fun b _ => f b) ?_ ?_ ?_
        · intro b hb
          rw [Finset.mem_filter] at hb ⊢
          exact ⟨Finset.mem_map.mpr ⟨b, hb.1, rfl⟩, f.lt_iff_lt.mpr hb.2⟩
        · intro b₁ _ b₂ _ h; exact f.injective h
        · intro y hy
          rw [Finset.mem_filter, Finset.mem_map] at hy
          rcases hy.1 with ⟨b, hb, rfl⟩
          exact ⟨b, Finset.mem_filter.mpr ⟨hb, f.lt_iff_lt.mp hy.2⟩, rfl⟩
      change v.succAbove a ∈ A₀.map f.toEmbedding ↔
        Even (((A₀.map f.toEmbedding ∩ B₀.map f.toEmbedding).filter (· < v.succAbove a)).card)
      rw [hmem, hfilt]
      exact hpar a ha
  · rintro ⟨hun, hcard, hpar⟩
    have hvA : v ∉ A := by
      intro h
      have : v ∈ A ∪ B := Finset.mem_union_left B h
      rw [hun] at this
      exact (Finset.mem_erase.mp this).1 rfl
    have hvB : v ∉ B := by
      intro h
      have : v ∈ A ∪ B := Finset.mem_union_right A h
      rw [hun] at this
      exact (Finset.mem_erase.mp this).1 rfl
    let A₀ : Finset (Fin (n + 1)) := Finset.univ.filter (fun a => f a ∈ A)
    let B₀ : Finset (Fin (n + 1)) := Finset.univ.filter (fun a => f a ∈ B)
    have hA₀ : A₀.map f.toEmbedding = A := by
      ext x
      simp only [A₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hx
        have hne : x ≠ v := fun h => hvA (h ▸ hx)
        rcases Fin.exists_succAbove_eq hne with ⟨a, rfl⟩
        exact ⟨a, hx, rfl⟩
    have hB₀ : B₀.map f.toEmbedding = B := by
      ext x
      simp only [B₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hx
        have hne : x ≠ v := fun h => hvB (h ▸ hx)
        rcases Fin.exists_succAbove_eq hne with ⟨a, rfl⟩
        exact ⟨a, hx, rfl⟩
    refine ⟨A₀, B₀, ?_, hA₀, hB₀⟩
    rw [isRegular_iff]
    refine ⟨?_, ?_, ?_⟩
    · apply Finset.map_injective f.toEmbedding
      rw [Finset.map_union, hA₀, hB₀, hun, hrange]
    · rw [← Finset.card_map f.toEmbedding, Finset.map_inter, hA₀, hB₀, hcard]
    · intro a ha
      have hfa : f a ∉ A ∩ B := by
        intro h
        apply ha
        rw [Finset.mem_inter] at h ⊢
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩
      have hfilt :
          ((A₀ ∩ B₀).filter (· < a)).card = ((A ∩ B).filter (· < f a)).card := by
        rw [← hA₀, ← hB₀, ← Finset.map_inter]
        refine Finset.card_bij (fun b _ => f b) ?_ ?_ ?_
        · intro b hb
          rw [Finset.mem_filter] at hb ⊢
          exact ⟨Finset.mem_map.mpr ⟨b, hb.1, rfl⟩, f.lt_iff_lt.mpr hb.2⟩
        · intro b₁ _ b₂ _ h; exact f.injective h
        · intro y hy
          rw [Finset.mem_filter, Finset.mem_map] at hy
          rcases hy.1 with ⟨b, hb, rfl⟩
          exact ⟨b, Finset.mem_filter.mpr ⟨hb, f.lt_iff_lt.mp hy.2⟩, rfl⟩
      rw [hfilt]
      have hmem : a ∈ A₀ ↔ f a ∈ A := by simp [A₀]
      rw [hmem]
      exact hpar (f a) (Fin.succAbove_ne v a) hfa

/-- Common non-covering case (`A ∪ B ≠ univ`) for any `k`. -/
private lemma coeff_identity_not_univ (k n : ℕ) (A B : Finset (Fin (n + 2)))
    (hun : A ∪ B ≠ Finset.univ) :
    lhsCount k n (A, B) = tACount k (n + 1) (A, B) + tBCount k (n + 1) (A, B) := by
  by_cases hcompl : ∃ v : Fin (n + 2), A ∪ B = Finset.univ.erase v
  · rcases hcompl with ⟨v, hv⟩
    have hv_not_un : v ∉ A ∪ B := by rw [hv]; exact Finset.not_mem_erase v _
    have hv_notA : v ∉ A := fun h => hv_not_un (Finset.mem_union_left B h)
    have hv_notB : v ∉ B := fun h => hv_not_un (Finset.mem_union_right A h)
    let Base : Prop := (A ∩ B).card = k + 1 ∧
      ∀ x : Fin (n + 2), x ≠ v → x ∉ A ∩ B →
        (x ∈ A ↔ Even (((A ∩ B).filter (· < x)).card))
    have hlhs : lhsCount k n (A, B) = if Base then (1 : ZMod 2) else 0 := by
      unfold lhsCount
      rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ v)]
      · have hiff := map_succAbove_regular_iff (k := k) v A B
        simp only [hv, true_and] at hiff
        exact if_congr hiff rfl rfl
      · intro w _ hne
        have hnot : ¬ ∃ A₀ B₀ : Finset (Fin (n + 1)),
            IsRegular k n A₀ B₀ ∧
            A₀.map (Fin.succAboveOrderEmb w).toEmbedding = A ∧
            B₀.map (Fin.succAboveOrderEmb w).toEmbedding = B := by
          rw [map_succAbove_regular_iff]
          rintro ⟨hw, _, _⟩
          have hmem : w ∈ A ∪ B := by
            rw [hv]; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ w⟩
          rw [hw] at hmem
          exact (Finset.mem_erase.mp hmem).1 rfl
        rw [if_neg hnot]
    have htA : tACount k (n + 1) (A, B) =
        if IsRegular k (n + 1) (insert v A) B then (1 : ZMod 2) else 0 := by
      unfold tACount
      rw [Finset.sum_eq_single_of_mem v (Finset.mem_compl.mpr hv_notA)]
      intro w _ hne
      have hnot : ¬ IsRegular k (n + 1) (insert w A) B := by
        rw [isRegular_iff]
        rintro ⟨hw, _, _⟩
        have hmem : v ∈ insert w A ∪ B := by rw [hw]; exact Finset.mem_univ v
        simp only [Finset.mem_union, Finset.mem_insert] at hmem
        rcases hmem with (hvw | hA') | hB'
        · exact hne hvw.symm
        · exact hv_notA hA'
        · exact hv_notB hB'
      rw [if_neg hnot]
    have htB : tBCount k (n + 1) (A, B) =
        if IsRegular k (n + 1) A (insert v B) then (1 : ZMod 2) else 0 := by
      unfold tBCount
      rw [Finset.sum_eq_single_of_mem v (Finset.mem_compl.mpr hv_notB)]
      intro w _ hne
      have hnot : ¬ IsRegular k (n + 1) A (insert w B) := by
        rw [isRegular_iff]
        rintro ⟨hw, _, _⟩
        have hmem : v ∈ A ∪ insert w B := by rw [hw]; exact Finset.mem_univ v
        simp only [Finset.mem_union, Finset.mem_insert] at hmem
        rcases hmem with hA' | (hvw | hB')
        · exact hv_notA hA'
        · exact hne hvw.symm
        · exact hv_notB hB'
      rw [if_neg hnot]
    rw [hlhs, htA, htB]
    have hunA : insert v A ∪ B = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
      by_cases hxv : x = v
      · exact Or.inl (Or.inl hxv)
      · have : x ∈ A ∪ B := by rw [hv]; exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩
        rcases Finset.mem_union.mp this with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    have hunB : A ∪ insert v B = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
      by_cases hxv : x = v
      · exact Or.inr (Or.inl hxv)
      · have : x ∈ A ∪ B := by rw [hv]; exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩
        rcases Finset.mem_union.mp this with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    have hinterA : insert v A ∩ B = A ∩ B := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxA, hxB⟩
        · exact False.elim (hv_notB hxB)
        · exact ⟨hxA, hxB⟩
      · rintro ⟨hxA, hxB⟩; exact ⟨Or.inr hxA, hxB⟩
    have hinterB : A ∩ insert v B = A ∩ B := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hxA, rfl | hxB⟩
        · exact False.elim (hv_notA hxA)
        · exact ⟨hxA, hxB⟩
      · rintro ⟨hxA, hxB⟩; exact ⟨hxA, Or.inr hxB⟩
    have hv_not_inter : v ∉ A ∩ B := fun h => hv_notA (Finset.mem_inter.mp h).1
    have hregA_iff : IsRegular k (n + 1) (insert v A) B ↔
        (Base ∧ Even (((A ∩ B).filter (· < v)).card)) := by
      rw [isRegular_iff, hunA, hinterA]
      simp only [true_and, Base]
      constructor
      · rintro ⟨hc, hpar⟩
        refine ⟨⟨hc, fun x hne hx => ?_⟩, ?_⟩
        · have := hpar x hx
          rwa [Finset.mem_insert, or_iff_right hne] at this
        · have := hpar v hv_not_inter
          exact this.mp (Finset.mem_insert_self v A)
      · rintro ⟨⟨hc, hpar⟩, heven⟩
        refine ⟨hc, fun x hx => ?_⟩
        by_cases hxv : x = v
        · subst hxv; simp [heven]
        · rw [Finset.mem_insert, or_iff_right hxv]
          exact hpar x hxv hx
    have hregB_iff : IsRegular k (n + 1) A (insert v B) ↔
        (Base ∧ ¬ Even (((A ∩ B).filter (· < v)).card)) := by
      rw [isRegular_iff, hunB, hinterB]
      simp only [true_and, Base]
      constructor
      · rintro ⟨hc, hpar⟩
        refine ⟨⟨hc, fun x _ hx => hpar x hx⟩, ?_⟩
        intro heven
        exact hv_notA ((hpar v hv_not_inter).mpr heven)
      · rintro ⟨⟨hc, hpar⟩, hnot⟩
        refine ⟨hc, fun x hx => ?_⟩
        by_cases hxv : x = v
        · subst hxv; simp [hv_notA, hnot]
        · exact hpar x hxv hx
    by_cases hbase : Base
    · by_cases heven : Even (((A ∩ B).filter (· < v)).card)
      · have hA1 : IsRegular k (n + 1) (insert v A) B := hregA_iff.mpr ⟨hbase, heven⟩
        have hB0 : ¬ IsRegular k (n + 1) A (insert v B) := fun h => (hregB_iff.mp h).2 heven
        rw [if_pos hbase, if_pos hA1, if_neg hB0, add_zero]
      · have hA0 : ¬ IsRegular k (n + 1) (insert v A) B := fun h => heven (hregA_iff.mp h).2
        have hB1 : IsRegular k (n + 1) A (insert v B) := hregB_iff.mpr ⟨hbase, heven⟩
        rw [if_pos hbase, if_neg hA0, if_pos hB1, zero_add]
    · have hA0 : ¬ IsRegular k (n + 1) (insert v A) B := fun h => hbase (hregA_iff.mp h).1
      have hB0 : ¬ IsRegular k (n + 1) A (insert v B) := fun h => hbase (hregB_iff.mp h).1
      rw [if_neg hbase, if_neg hA0, if_neg hB0, add_zero]
  · have hlhs : lhsCount k n (A, B) = 0 := by
      unfold lhsCount
      apply Finset.sum_eq_zero
      intro v _
      have hnot : ¬ ∃ A₀ B₀ : Finset (Fin (n + 1)),
          IsRegular k n A₀ B₀ ∧
          A₀.map (Fin.succAboveOrderEmb v).toEmbedding = A ∧
          B₀.map (Fin.succAboveOrderEmb v).toEmbedding = B := by
        rw [map_succAbove_regular_iff]
        rintro ⟨hv, _, _⟩
        exact hcompl ⟨v, hv⟩
      rw [if_neg hnot]
    have htA : tACount k (n + 1) (A, B) = 0 := by
      unfold tACount
      apply Finset.sum_eq_zero
      intro v hv
      have hnot : ¬ IsRegular k (n + 1) (insert v A) B := by
        rw [isRegular_iff]
        rintro ⟨hvun, _, _⟩
        apply hcompl
        refine ⟨v, ?_⟩
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hx hxv
          subst hxv
          rw [Finset.mem_compl] at hv
          have : A ∪ B = Finset.univ := by
            rw [← hvun]
            ext y; simp only [Finset.mem_union, Finset.mem_insert]
            rcases Finset.mem_union.mp hx with hA' | hB'
            · exact absurd hA' hv
            · constructor
              · rintro (hy | hy); exact Or.inl (Or.inr hy); exact Or.inr hy
              · rintro ((rfl | hy) | hy); exact Or.inr hB'; exact Or.inl hy; exact Or.inr hy
          exact hun this
        · intro hne
          have : x ∈ insert v A ∪ B := by rw [hvun]; exact Finset.mem_univ x
          simp only [Finset.mem_union, Finset.mem_insert] at this
          rcases this with (rfl | hA') | hB'
          · exact absurd rfl hne
          · exact Finset.mem_union_left B hA'
          · exact Finset.mem_union_right A hB'
      rw [if_neg hnot]
    have htB : tBCount k (n + 1) (A, B) = 0 := by
      unfold tBCount
      apply Finset.sum_eq_zero
      intro v hv
      have hnot : ¬ IsRegular k (n + 1) A (insert v B) := by
        rw [isRegular_iff]
        rintro ⟨hvun, _, _⟩
        apply hcompl
        refine ⟨v, ?_⟩
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hx hxv
          subst hxv
          rw [Finset.mem_compl] at hv
          have : A ∪ B = Finset.univ := by
            rw [← hvun]
            ext y; simp only [Finset.mem_union, Finset.mem_insert]
            rcases Finset.mem_union.mp hx with hA' | hB'
            · constructor
              · rintro (hy | hy); exact Or.inl hy; exact Or.inr (Or.inr hy)
              · rintro (hy | (rfl | hy)); exact Or.inl hy; exact Or.inl hA'; exact Or.inr hy
            · exact absurd hB' hv
          exact hun this
        · intro hne
          have : x ∈ A ∪ insert v B := by rw [hvun]; exact Finset.mem_univ x
          simp only [Finset.mem_union, Finset.mem_insert] at this
          rcases this with hA' | (rfl | hB')
          · exact Finset.mem_union_left B hA'
          · exact absurd rfl hne
          · exact Finset.mem_union_right A hB'
      rw [if_neg hnot]
    rw [hlhs, htA, htB, add_zero]

private lemma ite_dec_eq {α : Type*} {p : Prop} (d₁ d₂ : Decidable p) (a b : α) :
    @ite α p d₁ a b = @ite α p d₂ a b := by
  cases d₁ <;> cases d₂ <;> first | rfl | contradiction

/-- Pointwise coefficient identity for `coboundary_succ` (when `|A| + |B| = n + i + 3`). -/
private lemma coeff_identity_succ {i n : ℕ} (A B : Finset (Fin (n + 2)))
    (hcard : A.card + B.card = n + i + 3) :
    lhsCount (i + 1) n (A, B) =
      tACount (i + 1) (n + 1) (A, B) +
      tBCount (i + 1) (n + 1) (A, B) +
      (if IsRegular i (n + 1) A B then (1 : ZMod 2) else 0) +
      (if IsRegular i (n + 1) B A then (1 : ZMod 2) else 0) := by
  have hun_add : (A ∪ B).card + (A ∩ B).card = n + i + 3 := by
    rw [Finset.card_union_add_card_inter, hcard]
  by_cases hun : A ∪ B = Finset.univ
  · have hint_card : (A ∩ B).card = i + 1 := by
      rw [hun, Finset.card_univ, Fintype.card_fin] at hun_add
      omega
    have hlhs : lhsCount (i + 1) n (A, B) = 0 := by
      unfold lhsCount
      apply Finset.sum_eq_zero
      intro v _
      have hnot : ¬ ∃ A₀ B₀ : Finset (Fin (n + 1)),
          IsRegular (i + 1) n A₀ B₀ ∧
          A₀.map (Fin.succAboveOrderEmb v).toEmbedding = A ∧
          B₀.map (Fin.succAboveOrderEmb v).toEmbedding = B := by
        rw [map_succAbove_regular_iff]
        rintro ⟨heq, _, _⟩
        have hmem : v ∈ A ∪ B := by rw [hun]; exact Finset.mem_univ v
        rw [heq] at hmem
        exact (Finset.mem_erase.mp hmem).1 rfl
      rw [if_neg hnot]
    rw [hlhs]
    let S : Finset (Fin (n + 2)) := (A ∩ B)ᶜ
    let P : Fin (n + 2) → Prop := fun x => x ∈ A ↔ Even (((A ∩ B).filter (· < x)).card)
    have hS_eq : Aᶜ ∪ Bᶜ = S := by
      ext v
      simp [S, Finset.mem_compl, Finset.mem_union, Finset.mem_inter, not_and_or]
    have hinsert_iff : ∀ v ∈ S,
        ((if v ∈ Aᶜ then (if IsRegular (i + 1) (n + 1) (insert v A) B then (1 : ZMod 2) else 0) else 0) +
         (if v ∈ Bᶜ then (if IsRegular (i + 1) (n + 1) A (insert v B) then (1 : ZMod 2) else 0) else 0)) =
        (if (∀ x ∈ S, x < v → P x) ∧ (∀ x ∈ S, v < x → ¬ P x) then (1 : ZMod 2) else 0) := by
      intro v hv
      have hv_not_inter : v ∉ A ∩ B := Finset.mem_compl.mp hv
      have hv_un : v ∈ A ∪ B := by rw [hun]; exact Finset.mem_univ v
      have hrank_lt : ∀ x : Fin (n + 2), x < v →
          ((insert v (A ∩ B)).filter (· < x)).card = ((A ∩ B).filter (· < x)).card := by
        intro x hxv
        congr 1
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hy, hyx⟩
          · exact absurd hyx (not_lt_of_gt hxv)
          · exact ⟨hy, hyx⟩
        · rintro ⟨hy, hyx⟩
          exact ⟨Or.inr hy, hyx⟩
      have hrank_gt : ∀ x : Fin (n + 2), v < x →
          ((insert v (A ∩ B)).filter (· < x)).card = ((A ∩ B).filter (· < x)).card + 1 := by
        intro x hvx
        have heq : (insert v (A ∩ B)).filter (· < x) = insert v ((A ∩ B).filter (· < x)) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hy, hyx⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hy, hyx⟩
          · rintro (rfl | ⟨hy, hyx⟩)
            · exact ⟨Or.inl rfl, hvx⟩
            · exact ⟨Or.inr hy, hyx⟩
        rw [heq, Finset.card_insert_of_not_mem]
        intro hmem
        exact hv_not_inter (Finset.mem_filter.mp hmem).1
      rcases Finset.mem_union.mp hv_un with hvA | hvB
      · have hnotB : v ∉ B := fun h => hv_not_inter (Finset.mem_inter.mpr ⟨hvA, h⟩)
        have hvAc : v ∉ Aᶜ := by simp [hvA]
        have hvBc : v ∈ Bᶜ := by simp [hnotB]
        rw [if_neg hvAc, if_pos hvBc, zero_add]
        have hiff : IsRegular (i + 1) (n + 1) A (insert v B) ↔
            (∀ x ∈ S, x < v → P x) ∧ (∀ x ∈ S, v < x → ¬ P x) := by
          rw [isRegular_iff]
          have hun' : A ∪ insert v B = Finset.univ := by
            ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
            have : x ∈ A ∪ B := by rw [hun]; exact Finset.mem_univ x
            rcases Finset.mem_union.mp this with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          have hinter' : A ∩ insert v B = insert v (A ∩ B) := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hxA, rfl | hxB⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxA, hxB⟩
            · rintro (rfl | ⟨hxA, hxB⟩)
              · exact ⟨hvA, Or.inl rfl⟩
              · exact ⟨hxA, Or.inr hxB⟩
          have hcard' : (insert v (A ∩ B)).card = i + 1 + 1 := by
            rw [Finset.card_insert_of_not_mem hv_not_inter, hint_card]
          rw [hun', hinter', hcard']
          simp only [true_and]
          constructor
          · intro h
            refine ⟨fun x hx hxv => ?_, fun x hx hvx => ?_⟩
            · have hx' : x ∉ insert v (A ∩ B) := by
                simp only [Finset.mem_insert, not_or]
                exact ⟨ne_of_lt hxv, Finset.mem_compl.mp hx⟩
              have := h x hx'
              rw [hrank_lt x hxv] at this
              exact this
            · have hx' : x ∉ insert v (A ∩ B) := by
                simp only [Finset.mem_insert, not_or]
                exact ⟨ne_of_gt hvx, Finset.mem_compl.mp hx⟩
              have := h x hx'
              rw [hrank_gt x hvx, Nat.even_add_one] at this
              intro hPx
              exact (this.mp (hPx.mpr (by tauto))) (by tauto)
          · rintro ⟨hl, hr⟩ x hx
            simp only [Finset.mem_insert, not_or] at hx
            have hxS : x ∈ S := Finset.mem_compl.mpr hx.2
            rcases lt_or_gt_of_ne hx.1 with hxv | hvx
            · rw [hrank_lt x hxv]
              exact hl x hxS hxv
            · rw [hrank_gt x hvx, Nat.even_add_one]
              have hnotP := hr x hxS hvx
              change ¬ (x ∈ A ↔ Even (((A ∩ B).filter (· < x)).card)) at hnotP
              tauto
        exact if_congr hiff rfl rfl
      · have hnotA : v ∉ A := fun h => hv_not_inter (Finset.mem_inter.mpr ⟨h, hvB⟩)
        have hvAc : v ∈ Aᶜ := by simp [hnotA]
        have hvBc : v ∉ Bᶜ := by simp [hvB]
        rw [if_pos hvAc, if_neg hvBc, add_zero]
        have hiff : IsRegular (i + 1) (n + 1) (insert v A) B ↔
            (∀ x ∈ S, x < v → P x) ∧ (∀ x ∈ S, v < x → ¬ P x) := by
          rw [isRegular_iff]
          have hun' : insert v A ∪ B = Finset.univ := by
            ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
            have : x ∈ A ∪ B := by rw [hun]; exact Finset.mem_univ x
            rcases Finset.mem_union.mp this with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
          have hinter' : insert v A ∩ B = insert v (A ∩ B) := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxA, hxB⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxA, hxB⟩
            · rintro (rfl | ⟨hxA, hxB⟩)
              · exact ⟨Or.inl rfl, hvB⟩
              · exact ⟨Or.inr hxA, hxB⟩
          have hcard' : (insert v (A ∩ B)).card = i + 1 + 1 := by
            rw [Finset.card_insert_of_not_mem hv_not_inter, hint_card]
          rw [hun', hinter', hcard']
          simp only [true_and]
          constructor
          · intro h
            refine ⟨fun x hx hxv => ?_, fun x hx hvx => ?_⟩
            · have hx' : x ∉ insert v (A ∩ B) := by
                simp only [Finset.mem_insert, not_or]
                exact ⟨ne_of_lt hxv, Finset.mem_compl.mp hx⟩
              have := h x hx'
              rw [hrank_lt x hxv, Finset.mem_insert, or_iff_right (ne_of_lt hxv)] at this
              exact this
            · have hx' : x ∉ insert v (A ∩ B) := by
                simp only [Finset.mem_insert, not_or]
                exact ⟨ne_of_gt hvx, Finset.mem_compl.mp hx⟩
              have := h x hx'
              rw [hrank_gt x hvx, Nat.even_add_one, Finset.mem_insert,
                or_iff_right (ne_of_gt hvx)] at this
              intro hPx
              exact (this.mp (hPx.mpr (by tauto))) (by tauto)
          · rintro ⟨hl, hr⟩ x hx
            simp only [Finset.mem_insert, not_or] at hx
            have hxS : x ∈ S := Finset.mem_compl.mpr hx.2
            rw [Finset.mem_insert, or_iff_right hx.1]
            rcases lt_or_gt_of_ne hx.1 with hxv | hvx
            · rw [hrank_lt x hxv]
              exact hl x hxS hxv
            · rw [hrank_gt x hvx, Nat.even_add_one]
              have hnotP := hr x hxS hvx
              change ¬ (x ∈ A ↔ Even (((A ∩ B).filter (· < x)).card)) at hnotP
              tauto
        exact if_congr hiff rfl rfl
    have hsum_t :
        tACount (i + 1) (n + 1) (A, B) + tBCount (i + 1) (n + 1) (A, B) =
        ∑ v ∈ S,
          if (∀ x ∈ S, x < v → P x) ∧ (∀ x ∈ S, v < x → ¬ P x) then (1 : ZMod 2) else 0 := by
      unfold tACount tBCount
      have hA_eq :
          (∑ v ∈ Aᶜ, if IsRegular (i + 1) (n + 1) (insert v A) B then (1 : ZMod 2) else 0) =
          ∑ v ∈ S, if v ∈ Aᶜ then
            (if IsRegular (i + 1) (n + 1) (insert v A) B then (1 : ZMod 2) else 0) else 0 := by
        rw [← Finset.sum_filter (p := fun v => v ∈ Aᶜ)]
        congr 1
        ext v
        rw [← hS_eq]
        simp only [Finset.mem_filter, Finset.mem_union]
        tauto
      have hB_eq :
          (∑ v ∈ Bᶜ, if IsRegular (i + 1) (n + 1) A (insert v B) then (1 : ZMod 2) else 0) =
          ∑ v ∈ S, if v ∈ Bᶜ then
            (if IsRegular (i + 1) (n + 1) A (insert v B) then (1 : ZMod 2) else 0) else 0 := by
        rw [← Finset.sum_filter (p := fun v => v ∈ Bᶜ)]
        congr 1
        ext v
        rw [← hS_eq]
        simp only [Finset.mem_filter, Finset.mem_union]
        tauto
      rw [hA_eq, hB_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hinsert_iff
    rw [hsum_t]
    have hcut :
        (∑ v ∈ S,
          if (∀ x ∈ S, x < v → P x) ∧ (∀ x ∈ S, v < x → ¬ P x) then (1 : ZMod 2) else 0) =
        (if ∀ x ∈ S, P x then (1 : ZMod 2) else 0) + (if ∀ x ∈ S, ¬ P x then 1 else 0) := by
      refine Eq.trans ?_ (Eq.trans (finset_cut_points_zmod2 S P) ?_)
      · exact Finset.sum_congr rfl fun v _ => ite_dec_eq _ _ _ _
      · exact congrArg₂ (· + ·) (ite_dec_eq _ _ _ _) (ite_dec_eq _ _ _ _)
    rw [hcut]
    have hregAB : (∀ x ∈ S, P x) ↔ IsRegular i (n + 1) A B := by
      rw [isRegular_iff]
      simp only [hun, hint_card, true_and, S, Finset.mem_compl, P]
    have hregBA : (∀ x ∈ S, ¬ P x) ↔ IsRegular i (n + 1) B A := by
      rw [isRegular_iff, Finset.union_comm, Finset.inter_comm]
      simp only [hun, hint_card, true_and, S, Finset.mem_compl, P]
      constructor
      · intro h x hx
        have hnot : x ∈ B ↔ x ∉ A := by
          constructor
          · intro hB hA; exact hx (Finset.mem_inter.mpr ⟨hA, hB⟩)
          · intro hnotA
            have : x ∈ A ∪ B := by rw [hun]; exact Finset.mem_univ x
            exact (Finset.mem_union.mp this).resolve_left hnotA
        have hnotP := h x hx
        tauto
      · intro h x hx hPx
        have hnot : x ∈ B ↔ x ∉ A := by
          constructor
          · intro hB hA; exact hx (Finset.mem_inter.mpr ⟨hA, hB⟩)
          · intro hnotA
            have : x ∈ A ∪ B := by rw [hun]; exact Finset.mem_univ x
            exact (Finset.mem_union.mp this).resolve_left hnotA
        have hxB := h x hx
        tauto
    have h1 : (if ∀ x ∈ S, P x then (1 : ZMod 2) else 0) =
        (if IsRegular i (n + 1) A B then (1 : ZMod 2) else 0) :=
      if_congr hregAB rfl rfl
    have h2 : (if ∀ x ∈ S, ¬ P x then (1 : ZMod 2) else 0) =
        (if IsRegular i (n + 1) B A then (1 : ZMod 2) else 0) :=
      if_congr hregBA rfl rfl
    rw [h1, h2]
    symm
    have hring : ∀ x y : ZMod 2, x + y + x + y = (x + x) + (y + y) := fun x y => by ring
    rw [hring, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
  · have hregAB : ¬ IsRegular i (n + 1) A B := by
      rw [isRegular_iff]; rintro ⟨h, _, _⟩; exact hun h
    have hregBA : ¬ IsRegular i (n + 1) B A := by
      rw [isRegular_iff, Finset.union_comm]; rintro ⟨h, _, _⟩; exact hun h
    rw [if_neg hregAB, if_neg hregBA, add_zero, add_zero]
    exact coeff_identity_not_univ (i + 1) n A B hun

/-- Pointwise coefficient identity for `coboundary_zero` (when `|A| = p + 1`, `|B| = q + 1`). -/
private lemma coeff_identity_zero {p q : ℕ} (A B : Finset (Fin (p + q + 2)))
    (hA : A.card = p + 1) (hB : B.card = q + 1) :
    lhsCount 0 (p + q) (A, B) =
      tACount 0 (p + q + 1) (A, B) + tBCount 0 (p + q + 1) (A, B) := by
  have hun_add : (A ∪ B).card + (A ∩ B).card = p + q + 2 := by
    rw [Finset.card_union_add_card_inter, hA, hB]; omega
  by_cases hun : A ∪ B = Finset.univ
  · have hint_card : (A ∩ B).card = 0 := by
      rw [hun, Finset.card_univ, Fintype.card_fin] at hun_add
      omega
    have hint_empty : A ∩ B = ∅ := Finset.card_eq_zero.mp hint_card
    have hlhs : lhsCount 0 (p + q) (A, B) = 0 := by
      unfold lhsCount
      apply Finset.sum_eq_zero
      intro v _
      have hnot : ¬ ∃ A₀ B₀ : Finset (Fin (p + q + 1)),
          IsRegular 0 (p + q) A₀ B₀ ∧
          A₀.map (Fin.succAboveOrderEmb v).toEmbedding = A ∧
          B₀.map (Fin.succAboveOrderEmb v).toEmbedding = B := by
        rw [map_succAbove_regular_iff]
        rintro ⟨heq, _, _⟩
        have hmem : v ∈ A ∪ B := by rw [hun]; exact Finset.mem_univ v
        rw [heq] at hmem
        exact (Finset.mem_erase.mp hmem).1 rfl
      rw [if_neg hnot]
    rw [hlhs]
    let P : Fin (p + q + 2) → Prop := fun x => x ∈ A
    have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hint_empty
    have hB_eq : B = Aᶜ := by
      ext x
      simp only [Finset.mem_compl]
      constructor
      · exact fun hx => Finset.disjoint_right.mp hdisj hx
      · intro hnotA
        have : x ∈ A ∪ B := by rw [hun]; exact Finset.mem_univ x
        exact (Finset.mem_union.mp this).resolve_left hnotA
    have hsum_t :
        tACount 0 (p + q + 1) (A, B) + tBCount 0 (p + q + 1) (A, B) =
        ∑ v : Fin (p + q + 2),
          if (∀ x : Fin (p + q + 2), x < v → P x) ∧ (∀ x : Fin (p + q + 2), v < x → ¬ P x)
          then (1 : ZMod 2) else 0 := by
      unfold tACount tBCount
      have hA_eq :
          (∑ v ∈ Aᶜ, if IsRegular 0 (p + q + 1) (insert v A) B then (1 : ZMod 2) else 0) =
          ∑ v : Fin (p + q + 2), if v ∉ A then
            (if IsRegular 0 (p + q + 1) (insert v A) B then (1 : ZMod 2) else 0) else 0 := by
        rw [← Finset.sum_filter (p := fun v => v ∉ A)]
        congr 1; ext v; simp
      have hB_eq2 :
          (∑ v ∈ Bᶜ, if IsRegular 0 (p + q + 1) A (insert v B) then (1 : ZMod 2) else 0) =
          ∑ v : Fin (p + q + 2), if v ∈ A then
            (if IsRegular 0 (p + q + 1) A (insert v B) then (1 : ZMod 2) else 0) else 0 := by
        rw [← Finset.sum_filter (p := fun v => v ∈ A)]
        congr 1; ext v; rw [hB_eq]; simp
      rw [hA_eq, hB_eq2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      have hrank_lt : ∀ x : Fin (p + q + 2), x < v →
          (({v} : Finset (Fin (p + q + 2))).filter (· < x)).card = 0 := by
        intro x hxv
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y hy
        rw [Finset.mem_singleton] at hy; subst hy
        exact not_lt_of_gt hxv
      have hrank_gt : ∀ x : Fin (p + q + 2), v < x →
          (({v} : Finset (Fin (p + q + 2))).filter (· < x)).card = 1 := by
        intro x hvx
        have : ({v} : Finset (Fin (p + q + 2))).filter (· < x) = {v} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hvx⟩⟩
        rw [this, Finset.card_singleton]
      by_cases hvA : v ∈ A
      · rw [if_neg (not_not.mpr hvA), if_pos hvA, zero_add]
        have hiff : IsRegular 0 (p + q + 1) A (insert v B) ↔
            (∀ x : Fin (p + q + 2), x < v → P x) ∧ (∀ x : Fin (p + q + 2), v < x → ¬ P x) := by
          rw [isRegular_iff]
          have hun' : A ∪ insert v B = Finset.univ := by
            ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
            have : x ∈ A ∪ B := by rw [hun]; exact Finset.mem_univ x
            rcases Finset.mem_union.mp this with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          have hinter' : A ∩ insert v B = {v} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hxA, rfl | hxB⟩
              · rfl
              · exact False.elim (Finset.disjoint_left.mp hdisj hxA hxB)
            · rintro rfl; exact ⟨hvA, Or.inl rfl⟩
          rw [hun', hinter', Finset.card_singleton]
          simp only [true_and, Finset.mem_singleton]
          constructor
          · intro h
            refine ⟨fun x hxv => ?_, fun x hvx => ?_⟩
            · have := h x (ne_of_lt hxv)
              rw [hrank_lt x hxv] at this
              exact this.mpr Even.zero
            · have := h x (ne_of_gt hvx)
              rw [hrank_gt x hvx] at this
              exact fun hxA => (by decide : ¬ Even 1) (this.mp hxA)
          · rintro ⟨hl, hr⟩ x hne
            rcases lt_or_gt_of_ne hne with hxv | hvx
            · rw [hrank_lt x hxv]
              exact iff_of_true (hl x hxv) Even.zero
            · rw [hrank_gt x hvx]
              exact iff_of_false (hr x hvx) (by decide)
        exact if_congr hiff rfl rfl
      · rw [if_pos hvA, if_neg hvA, add_zero]
        have hvB : v ∈ B := by rw [hB_eq]; exact Finset.mem_compl.mpr hvA
        have hiff : IsRegular 0 (p + q + 1) (insert v A) B ↔
            (∀ x : Fin (p + q + 2), x < v → P x) ∧ (∀ x : Fin (p + q + 2), v < x → ¬ P x) := by
          rw [isRegular_iff]
          have hun' : insert v A ∪ B = Finset.univ := by
            ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
            have : x ∈ A ∪ B := by rw [hun]; exact Finset.mem_univ x
            rcases Finset.mem_union.mp this with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
          have hinter' : insert v A ∩ B = {v} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | hxA, hxB⟩
              · rfl
              · exact False.elim (Finset.disjoint_left.mp hdisj hxA hxB)
            · rintro rfl; exact ⟨Or.inl rfl, hvB⟩
          rw [hun', hinter', Finset.card_singleton]
          simp only [true_and, Finset.mem_singleton]
          constructor
          · intro h
            refine ⟨fun x hxv => ?_, fun x hvx => ?_⟩
            · have := h x (ne_of_lt hxv)
              rw [hrank_lt x hxv, Finset.mem_insert, or_iff_right (ne_of_lt hxv)] at this
              exact this.mpr Even.zero
            · have := h x (ne_of_gt hvx)
              rw [hrank_gt x hvx, Finset.mem_insert, or_iff_right (ne_of_gt hvx)] at this
              exact fun hxA => (by decide : ¬ Even 1) (this.mp hxA)
          · rintro ⟨hl, hr⟩ x hne
            rw [Finset.mem_insert, or_iff_right hne]
            rcases lt_or_gt_of_ne hne with hxv | hvx
            · rw [hrank_lt x hxv]
              exact iff_of_true (hl x hxv) Even.zero
            · rw [hrank_gt x hvx]
              exact iff_of_false (hr x hvx) (by decide)
        exact if_congr hiff rfl rfl
    rw [hsum_t]
    have hcut :
        (∑ v : Fin (p + q + 2),
          if (∀ x < v, P x) ∧ ∀ x : Fin (p + q + 2), v < x → ¬ P x then (1 : ZMod 2) else 0) =
        (if ∀ x, P x then (1 : ZMod 2) else 0) + (if ∀ x, ¬ P x then 1 else 0) := by
      convert card_cut_points_zmod2 P
    rw [hcut]
    have hnotAll : ¬ ∀ x : Fin (p + q + 2), P x := by
      intro h
      have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
      rcases hBne with ⟨x, hx⟩
      exact Finset.disjoint_left.mp hdisj (h x) hx
    have hnotNone : ¬ ∀ x : Fin (p + q + 2), ¬ P x := by
      intro h
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      rcases hAne with ⟨x, hx⟩
      exact h x hx
    rw [if_neg hnotAll, if_neg hnotNone, add_zero]
  · exact coeff_identity_not_univ 0 (p + q) A B hun

/-! ### Main theorems and `CupICoboundaryBundle` -/

private lemma cochainCast_trans {X : Type} [TopologicalSpace X] {m₁ m₂ m₃ : ℕ}
    (h₁ : m₁ = m₂) (h₂ : m₂ = m₃) (f : SingCochain X m₁) :
    cochainCast h₂ (cochainCast h₁ f) = cochainCast (h₁.trans h₂) f := by
  subst h₁; subst h₂; rfl

private lemma coboundary_zero_proof (p q : ℕ) {X : Type} [TopologicalSpace X]
    (φ : SingCochain X p) (ψ : SingCochain X q) :
    coboundary X (p + q) (cupI 0 p q φ ψ) =
      cochainCast (by omega : (p + 1) + q - 0 = p + q + 1)
        (cupI 0 (p + 1) q (coboundary X p φ) ψ) +
      cochainCast (by omega : p + (q + 1) - 0 = p + q + 1)
        (cupI 0 p (q + 1) φ (coboundary X q ψ)) := by
  ext σ
  simp only [Pi.add_apply]
  have h0 : coboundary X (p + q) (cupI 0 p q φ ψ) σ =
      ∑ P : Finset (Fin (p + q + 2)) × Finset (Fin (p + q + 2)),
        lhsCount 0 (p + q) P * evalPair σ φ ψ P :=
    coboundary_cupI_eq_sum_pairs 0 p q φ ψ σ
  have h1 := cupI_coboundary_left_eq_sum_pairs (i := 0) (by omega : (p + 1) + q - 0 = p + q + 1) φ ψ σ
  have h2 := cupI_coboundary_right_eq_sum_pairs (i := 0) (by omega : p + (q + 1) - 0 = p + q + 1) φ ψ σ
  rw [h0, h1, h2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro P _
  rw [← add_mul]
  by_cases hA : P.1.card = p + 1
  · by_cases hB : P.2.card = q + 1
    · rw [coeff_identity_zero P.1 P.2 hA hB]
    · simp [evalPair, hA, hB]
  · simp [evalPair, hA]

private lemma coboundary_succ_proof (i p q : ℕ) (hi : i + 1 ≤ p + q)
    {X : Type} [TopologicalSpace X] (φ : SingCochain X p) (ψ : SingCochain X q) :
    cochainCast (by omega : p + q - (i + 1) + 1 = p + q - i)
      (coboundary X (p + q - (i + 1)) (cupI (i + 1) p q φ ψ)) =
      cochainCast (by omega : (p + 1) + q - (i + 1) = p + q - i)
        (cupI (i + 1) (p + 1) q (coboundary X p φ) ψ) +
      cochainCast (by omega : p + (q + 1) - (i + 1) = p + q - i)
        (cupI (i + 1) p (q + 1) φ (coboundary X q ψ)) +
      cupI i p q φ ψ +
      cochainCast (by omega : q + p - i = p + q - i)
        (cupI i q p ψ φ) := by
  have hdeg : p + q - (i + 1) + 1 = p + q - i := by omega
  apply (cochainCast hdeg.symm).injective
  rw [cochainCast_symm_apply]
  simp only [map_add, cochainCast_trans]
  ext σ
  simp only [Pi.add_apply]
  rw [coboundary_cupI_eq_sum_pairs (i + 1) p q φ ψ σ,
      cupI_coboundary_left_eq_sum_pairs _ φ ψ σ,
      cupI_coboundary_right_eq_sum_pairs _ φ ψ σ,
      cochainCast_cupI_eq_sum_pairs hdeg.symm φ ψ σ,
      cochainCast_cupI_swap_eq_sum_pairs _ φ ψ σ]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro P _
  simp only [← add_mul]
  by_cases hA : P.1.card = p + 1
  · by_cases hB : P.2.card = q + 1
    · have hsum : P.1.card + P.2.card = p + q - (i + 1) + i + 3 := by omega
      rw [coeff_identity_succ P.1 P.2 hsum]
    · simp [evalPair, hA, hB]
  · simp [evalPair, hA]

private lemma coboundary_cochainCast {X : Type} [TopologicalSpace X] {m n : ℕ} (h : m = n)
    (f : SingCochain X m) :
    coboundary X n (cochainCast h f) =
      cochainCast (congrArg (· + 1) h) (coboundary X m f) := by
  subst h; rfl

private lemma self_cocycle_proof (n k : ℕ) (hk : k ≤ n) {X : Type} [TopologicalSpace X]
    (α : LinearMap.ker (coboundary X n)) :
    coboundary X (n + k)
      (cochainCast (cupISqDeg hk) (cupI (n - k) n n α.1 α.1)) = 0 := by
  have hα : coboundary X n α.1 = 0 := α.2
  rw [coboundary_cochainCast]
  by_cases hnk : n - k = 0
  · have hkn : k = n := by omega
    subst hkn
    have h0 := coboundary_zero_proof k k α.1 α.1
    simp only [hα, map_zero, LinearMap.zero_apply, add_zero] at h0
    have hzero : ∀ (m : ℕ), m = 0 →
        coboundary X (k + k - m) (cupI m k k α.1 α.1) = 0 := by
      rintro _ rfl
      exact h0
    rw [hzero (k - k) (Nat.sub_self k), map_zero]
  · obtain ⟨i, hi⟩ : ∃ i, n - k = i + 1 := Nat.exists_eq_succ_of_ne_zero hnk
    have hsucc := coboundary_succ_proof i n n (by omega) α.1 α.1
    simp only [hα, map_zero, LinearMap.zero_apply, zero_add] at hsucc
    have hself :
        cupI i n n α.1 α.1 +
          cochainCast (by omega : n + n - i = n + n - i) (cupI i n n α.1 α.1) = 0 := by
      have hcast_id : cochainCast (by omega : n + n - i = n + n - i) (cupI i n n α.1 α.1) =
          cupI i n n α.1 α.1 := rfl
      rw [hcast_id]
      ext σ
      exact CharTwo.add_self_eq_zero _
    rw [hself] at hsucc
    have hzero : coboundary X (n + n - (i + 1)) (cupI (i + 1) n n α.1 α.1) = 0 := by
      apply (cochainCast (by omega : n + n - (i + 1) + 1 = n + n - i)).injective
      rw [hsucc, map_zero]
    have hzero' : coboundary X (n + n - (n - k)) (cupI (n - k) n n α.1 α.1) = 0 := by
      rw [hi]; exact hzero
    rw [hzero', map_zero]

/-- Deliverable for card `M4A2`: the Steenrod coboundary formula for cup-`i`
products and the cocycle property for `α ⌣_{n-k} α`. -/
theorem cupICoboundaryBundle : CupICoboundaryBundle where
  coboundary_zero := coboundary_zero_proof
  coboundary_succ := coboundary_succ_proof
  self_cocycle := self_cocycle_proof

end HopfInvariantOne.Impl.SteenrodSquares.Coboundary
