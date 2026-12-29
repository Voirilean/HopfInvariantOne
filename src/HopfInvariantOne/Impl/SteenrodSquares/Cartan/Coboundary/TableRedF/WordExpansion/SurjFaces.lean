import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReductionSurj

/-!
# Face reconstruction for the constructed table-reduction cut (`M4C1A2B2CE`)

Identifies the four label-unions `wordUnion s t f0`, `f1`, `f2`, `f3` of the
candidate table-reduction word and cut vector with `A₀, A₁, B₀, B₁` and their
pairwise unions with `U, V`, proving `FacesClaim p q K Q`.

Reference: A. M. Medina-Mardones, *An effective proof of the Cartan formula*,
arXiv:1907.12113, Lemma 4, equation (7).
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjFacesPart

open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReductionSurj

attribute [local instance] Classical.propDecidable

/-! ## Section 1: Basic properties of `interEmb`, `bnd`, and blocks -/

private lemma card_fin_lt (m r : ℕ) (hr : r ≤ m) :
    (Finset.univ.filter (fun j : Fin m => j.val < r)).card = r := by
  have h : (Finset.univ.filter (fun j : Fin m => j.val < r)).card = (Finset.range r).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr hj
    · intro j₁ _ j₂ _ hval
      exact Fin.ext hval
    · intro a ha
      have har : a < r := Finset.mem_range.mp ha
      refine ⟨⟨a, lt_of_lt_of_le har hr⟩, ?_, rfl⟩
      simp [har]
  simpa using h

private lemma mem_iff_val_lt_card_of_downward {m : ℕ} (S : Finset (Fin m))
    (hdown : ∀ a b : Fin m, a ≤ b → b ∈ S → a ∈ S) (k : Fin m) :
    k ∈ S ↔ k.val < S.card := by
  constructor
  · intro hk
    have hsub : Finset.univ.filter (fun j : Fin m => j.val < k.val + 1) ⊆ S := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hdown j k (by simp only [Fin.le_def]; omega) hk
    have hle := Finset.card_le_card hsub
    rw [card_fin_lt m (k.val + 1) (by omega)] at hle
    omega
  · intro hlt
    by_contra hk
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin m => j.val < k.val) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      have hkj : k ≤ j := by simp only [Fin.le_def]; omega
      exact hk (hdown k j hkj hj)
    have hle := Finset.card_le_card hsub
    rw [card_fin_lt m k.val (le_of_lt k.isLt)] at hle
    omega

private lemma interEmb_eq_orderEmb (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hA : SurjStructure p q K Q) :
    interEmb p q K Q = (interFaces p q K Q).orderEmbOfFin hA.card_inter := by
  unfold interEmb
  exact dif_pos hA.card_inter

private lemma interEmb_mem (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hA : SurjStructure p q K Q) (k : Fin (DD p q K + 1)) :
    interEmb p q K Q k ∈ interFaces p q K Q := by
  rw [interEmb_eq_orderEmb p q K Q hA]
  exact Finset.orderEmbOfFin_mem (interFaces p q K Q) hA.card_inter k

private lemma mem_interFaces_iff (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hA : SurjStructure p q K Q) (x : Fin (NN p q K)) :
    x ∈ interFaces p q K Q ↔ ∃ k : Fin (DD p q K + 1), interEmb p q K Q k = x := by
  constructor
  · intro hx
    have hrange : Set.range ((interFaces p q K Q).orderEmbOfFin hA.card_inter) =
        (interFaces p q K Q : Set (Fin (NN p q K))) :=
      Finset.range_orderEmbOfFin (interFaces p q K Q) hA.card_inter
    have hx' : x ∈ Set.range ((interFaces p q K Q).orderEmbOfFin hA.card_inter) := by
      rw [hrange]
      exact hx
    rcases hx' with ⟨k, hk⟩
    exact ⟨k, by rw [interEmb_eq_orderEmb p q K Q hA]; exact hk⟩
  · rintro ⟨k, rfl⟩
    exact interEmb_mem p q K Q hA k

private lemma bnd_inter (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (k : Fin (DD p q K + 1)) :
    bnd p q K Q ⟨k.val + 1, by omega⟩ = interEmb p q K Q k := by
  unfold bnd
  have h1 : k.val + 1 ≠ 0 := by omega
  have h2 : k.val + 1 < DD p q K + 2 := by omega
  simp [h1, h2]

private lemma blockStart_le_blockEnd (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hC : SurjWord p q K Q) (t : Fin (DD p q K + 2)) :
    blockStart p q K Q t ≤ blockEnd p q K Q t := by
  unfold blockStart blockEnd
  exact hC.bnd_mono (by simp only [Fin.le_def]; omega)

private lemma blockEnd_lt_blockStart (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    {t₁ t₂ : Fin (DD p q K + 2)} (h : t₁.val + 2 ≤ t₂.val) :
    blockEnd p q K Q t₁ < blockStart p q K Q t₂ := by
  unfold blockEnd blockStart
  have ht1 : bnd p q K Q ⟨t₁.val + 1, by omega⟩ = interEmb p q K Q ⟨t₁.val, by omega⟩ :=
    bnd_inter p q K Q ⟨t₁.val, by omega⟩
  have ht2 : bnd p q K Q ⟨t₂.val, by omega⟩ = interEmb p q K Q ⟨t₂.val - 1, by omega⟩ := by
    have heq : (⟨t₂.val, by omega⟩ : Fin (DD p q K + 3)) = ⟨(t₂.val - 1) + 1, by omega⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [heq]
    exact bnd_inter p q K Q ⟨t₂.val - 1, by omega⟩
  rw [ht1, ht2]
  exact (interEmb p q K Q).strictMono (by simp only [Fin.lt_def]; omega)

private lemma card_filter_lt_eq_fin_filter (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hA : SurjStructure p q K Q) (x : Fin (NN p q K)) :
    ((interFaces p q K Q).filter (fun y => y < x)).card =
      (Finset.univ.filter (fun k : Fin (DD p q K + 1) => interEmb p q K Q k < x)).card := by
  symm
  refine Finset.card_bij (fun k _ => interEmb p q K Q k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_filter.mpr ⟨interEmb_mem p q K Q hA k, hk⟩
  · intro k₁ _ k₂ _ heq
    exact (interEmb p q K Q).injective heq
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyI, hyx⟩
    obtain ⟨k, rfl⟩ := (mem_interFaces_iff p q K Q hA y).mp hyI
    exact ⟨k, by simp [hyx], rfl⟩

private lemma interEmb_lt_iff_val_lt_card (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hA : SurjStructure p q K Q) (x : Fin (NN p q K)) (k : Fin (DD p q K + 1)) :
    interEmb p q K Q k < x ↔
      k.val < ((interFaces p q K Q).filter (fun y => y < x)).card := by
  rw [card_filter_lt_eq_fin_filter p q K Q hA x]
  let S := Finset.univ.filter (fun j : Fin (DD p q K + 1) => interEmb p q K Q j < x)
  have hdown : ∀ a b : Fin (DD p q K + 1), a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact lt_of_le_of_lt ((interEmb p q K Q).monotone hab) hb
  have hmem := mem_iff_val_lt_card_of_downward S hdown k
  simpa [S] using hmem

/-! ## Section 2: Characterization of `Q.1` and `Q.2.1` via block intervals -/

private lemma mem_U_iff_even_block (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hA : SurjStructure p q K Q) (hC : SurjWord p q K Q) (x : Fin (NN p q K)) :
    x ∈ Q.1 ↔ ∃ t : Fin (DD p q K + 2),
      t.val % 2 = 0 ∧ blockStart p q K Q t ≤ x ∧ x ≤ blockEnd p q K Q t := by
  by_cases hxI : x ∈ interFaces p q K Q
  · obtain ⟨k, hk⟩ := (mem_interFaces_iff p q K Q hA x).mp hxI
    constructor
    · intro _
      by_cases hpar : k.val % 2 = 0
      · refine ⟨⟨k.val, by omega⟩, hpar, ?_, ?_⟩
        · have hend : blockEnd p q K Q ⟨k.val, by omega⟩ = x := by
            unfold blockEnd
            rw [bnd_inter p q K Q k, hk]
          rw [← hend]
          exact blockStart_le_blockEnd p q K Q hC ⟨k.val, by omega⟩
        · unfold blockEnd
          rw [bnd_inter p q K Q k, hk]
      · refine ⟨⟨k.val + 1, by omega⟩, by dsimp only; omega, ?_, ?_⟩
        · unfold blockStart
          rw [bnd_inter p q K Q k, hk]
        · have hst : blockStart p q K Q ⟨k.val + 1, by omega⟩ = x := by
            unfold blockStart
            rw [bnd_inter p q K Q k, hk]
          rw [← hst]
          exact blockStart_le_blockEnd p q K Q hC ⟨k.val + 1, by omega⟩
    · intro _
      exact (hA.mem_U x).mpr (Or.inl hxI)
  · set c := ((interFaces p q K Q).filter (fun y => y < x)).card with hc_def
    have hc_le : c ≤ DD p q K + 1 := by
      calc c ≤ (interFaces p q K Q).card := Finset.card_filter_le _ _
        _ = DD p q K + 1 := hA.card_inter
    have hlt_iff : ∀ k : Fin (DD p q K + 1), interEmb p q K Q k < x ↔ k.val < c :=
      fun k => interEmb_lt_iff_val_lt_card p q K Q hA x k
    have hgt_iff : ∀ k : Fin (DD p q K + 1), x < interEmb p q K Q k ↔ c ≤ k.val := by
      intro k
      have hne : interEmb p q K Q k ≠ x := fun h => hxI (h ▸ interEmb_mem p q K Q hA k)
      constructor
      · intro hgt
        by_contra hlt
        have hklt : k.val < c := by omega
        exact lt_asymm hgt ((hlt_iff k).mpr hklt)
      · intro hge
        have hnotlt : ¬(interEmb p q K Q k < x) := fun h => by
          have := (hlt_iff k).mp h; omega
        exact lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm
    constructor
    · intro hxU
      have heven : Even c := by
        rcases (hA.mem_U x).mp hxU with h | h
        · exact absurd h hxI
        · exact h
      refine ⟨⟨c, by omega⟩, Nat.even_iff.mp heven, ?_, ?_⟩
      · unfold blockStart bnd
        by_cases hc0 : c = 0
        · simp [hc0]
        · have hlt2 : c < DD p q K + 2 := by omega
          simp only [hc0, ↓reduceDIte, hlt2]
          exact le_of_lt ((hlt_iff ⟨c - 1, by omega⟩).mpr (by dsimp only; omega))
      · unfold blockEnd bnd
        by_cases hcend : c + 1 < DD p q K + 2
        · have hne0 : c + 1 ≠ 0 := by omega
          simp only [hne0, ↓reduceDIte, hcend]
          exact le_of_lt ((hgt_iff ⟨c, by omega⟩).mpr (by dsimp only; omega))
        · have hne0 : c + 1 ≠ 0 := by omega
          simp only [hne0, ↓reduceDIte, hcend, Fin.le_def]
          have := x.isLt
          omega
    · rintro ⟨t, htpar, hst, hend⟩
      have hteq : t.val = c := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hbe : blockEnd p q K Q t = interEmb p q K Q ⟨t.val, by omega⟩ := by
            unfold blockEnd
            exact bnd_inter p q K Q ⟨t.val, by omega⟩
          rw [hbe] at hend
          have hlt' : interEmb p q K Q ⟨t.val, by omega⟩ < x :=
            (hlt_iff ⟨t.val, by omega⟩).mpr hlt
          exact not_lt_of_ge hend hlt'
        · have hbs : blockStart p q K Q t = interEmb p q K Q ⟨t.val - 1, by omega⟩ := by
            unfold blockStart
            have heq : (⟨t.val, by omega⟩ : Fin (DD p q K + 3)) = ⟨(t.val - 1) + 1, by omega⟩ := by
              apply Fin.ext; dsimp only; omega
            rw [heq]
            exact bnd_inter p q K Q ⟨t.val - 1, by omega⟩
          rw [hbs] at hst
          have hgt' : x < interEmb p q K Q ⟨t.val - 1, by omega⟩ :=
            (hgt_iff ⟨t.val - 1, by omega⟩).mpr (by dsimp only; omega)
          exact not_lt_of_ge hst hgt'
      apply (hA.mem_U x).mpr
      right
      rw [← hc_def]
      exact Nat.even_iff.mpr (hteq ▸ htpar)

private lemma mem_V_iff_odd_block (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hA : SurjStructure p q K Q) (hC : SurjWord p q K Q) (x : Fin (NN p q K)) :
    x ∈ Q.2.1 ↔ ∃ t : Fin (DD p q K + 2),
      t.val % 2 = 1 ∧ blockStart p q K Q t ≤ x ∧ x ≤ blockEnd p q K Q t := by
  by_cases hxI : x ∈ interFaces p q K Q
  · obtain ⟨k, hk⟩ := (mem_interFaces_iff p q K Q hA x).mp hxI
    constructor
    · intro _
      by_cases hpar : k.val % 2 = 1
      · refine ⟨⟨k.val, by omega⟩, hpar, ?_, ?_⟩
        · have hend : blockEnd p q K Q ⟨k.val, by omega⟩ = x := by
            unfold blockEnd
            rw [bnd_inter p q K Q k, hk]
          rw [← hend]
          exact blockStart_le_blockEnd p q K Q hC ⟨k.val, by omega⟩
        · unfold blockEnd
          rw [bnd_inter p q K Q k, hk]
      · refine ⟨⟨k.val + 1, by omega⟩, by dsimp only; omega, ?_, ?_⟩
        · unfold blockStart
          rw [bnd_inter p q K Q k, hk]
        · have hst : blockStart p q K Q ⟨k.val + 1, by omega⟩ = x := by
            unfold blockStart
            rw [bnd_inter p q K Q k, hk]
          rw [← hst]
          exact blockStart_le_blockEnd p q K Q hC ⟨k.val + 1, by omega⟩
    · intro _
      exact (hA.mem_V x).mpr (Or.inl hxI)
  · set c := ((interFaces p q K Q).filter (fun y => y < x)).card with hc_def
    have hc_le : c ≤ DD p q K + 1 := by
      calc c ≤ (interFaces p q K Q).card := Finset.card_filter_le _ _
        _ = DD p q K + 1 := hA.card_inter
    have hlt_iff : ∀ k : Fin (DD p q K + 1), interEmb p q K Q k < x ↔ k.val < c :=
      fun k => interEmb_lt_iff_val_lt_card p q K Q hA x k
    have hgt_iff : ∀ k : Fin (DD p q K + 1), x < interEmb p q K Q k ↔ c ≤ k.val := by
      intro k
      have hne : interEmb p q K Q k ≠ x := fun h => hxI (h ▸ interEmb_mem p q K Q hA k)
      constructor
      · intro hgt
        by_contra hlt
        have hklt : k.val < c := by omega
        exact lt_asymm hgt ((hlt_iff k).mpr hklt)
      · intro hge
        have hnotlt : ¬(interEmb p q K Q k < x) := fun h => by
          have := (hlt_iff k).mp h; omega
        exact lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm
    constructor
    · intro hxV
      have hodd : Odd c := by
        rcases (hA.mem_V x).mp hxV with h | h
        · exact absurd h hxI
        · exact h
      refine ⟨⟨c, by omega⟩, Nat.odd_iff.mp hodd, ?_, ?_⟩
      · unfold blockStart bnd
        by_cases hc0 : c = 0
        · simp [hc0]
        · have hlt2 : c < DD p q K + 2 := by omega
          simp only [hc0, ↓reduceDIte, hlt2]
          exact le_of_lt ((hlt_iff ⟨c - 1, by omega⟩).mpr (by dsimp only; omega))
      · unfold blockEnd bnd
        by_cases hcend : c + 1 < DD p q K + 2
        · have hne0 : c + 1 ≠ 0 := by omega
          simp only [hne0, ↓reduceDIte, hcend]
          exact le_of_lt ((hgt_iff ⟨c, by omega⟩).mpr (by dsimp only; omega))
        · have hne0 : c + 1 ≠ 0 := by omega
          simp only [hne0, ↓reduceDIte, hcend, Fin.le_def]
          have := x.isLt
          omega
    · rintro ⟨t, htpar, hst, hend⟩
      have hteq : t.val = c := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hbe : blockEnd p q K Q t = interEmb p q K Q ⟨t.val, by omega⟩ := by
            unfold blockEnd
            exact bnd_inter p q K Q ⟨t.val, by omega⟩
          rw [hbe] at hend
          have hlt' : interEmb p q K Q ⟨t.val, by omega⟩ < x :=
            (hlt_iff ⟨t.val, by omega⟩).mpr hlt
          exact not_lt_of_ge hend hlt'
        · have hbs : blockStart p q K Q t = interEmb p q K Q ⟨t.val - 1, by omega⟩ := by
            unfold blockStart
            have heq : (⟨t.val, by omega⟩ : Fin (DD p q K + 3)) = ⟨(t.val - 1) + 1, by omega⟩ := by
              apply Fin.ext; dsimp only; omega
            rw [heq]
            exact bnd_inter p q K Q ⟨t.val - 1, by omega⟩
          rw [hbs] at hst
          have hgt' : x < interEmb p q K Q ⟨t.val - 1, by omega⟩ :=
            (hgt_iff ⟨t.val - 1, by omega⟩).mpr (by dsimp only; omega)
          exact not_lt_of_ge hst hgt'
      apply (hA.mem_V x).mpr
      right
      rw [← hc_def]
      exact Nat.odd_iff.mpr (hteq ▸ htpar)

/-! ## Section 3: Decomposition of word indices into `(block, offset)` pairs -/

private lemma blockPos_succ (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hC : SurjWord p q K Q) (t : Fin (DD p q K + 2)) :
    blockPos p q K Q (t.val + 1) =
      blockPos p q K Q t.val + (blockLetters p q K Q t).length := by
  rw [hC.blockLetters_len t]
  unfold blockPos
  have h0 : (if (splitBlock0 p q K Q).val < t.val + 1 then 1 else 0) =
      (if (splitBlock0 p q K Q).val < t.val then 1 else 0) +
        (if t = splitBlock0 p q K Q then 1 else 0) := by
    by_cases hlt : (splitBlock0 p q K Q).val < t.val
    · have hne : t ≠ splitBlock0 p q K Q := fun h => by rw [h] at hlt; omega
      have hlt' : (splitBlock0 p q K Q).val < t.val + 1 := by omega
      simp [hlt, hlt', hne]
    · by_cases heq : t = splitBlock0 p q K Q
      · subst heq
        simp
      · have hne : t.val ≠ (splitBlock0 p q K Q).val := fun h => heq (Fin.ext h)
        have hnotlt : ¬((splitBlock0 p q K Q).val < t.val + 1) := by omega
        simp [hlt, hnotlt, heq]
  have h1 : (if (splitBlock1 p q K Q).val < t.val + 1 then 1 else 0) =
      (if (splitBlock1 p q K Q).val < t.val then 1 else 0) +
        (if t = splitBlock1 p q K Q then 1 else 0) := by
    by_cases hlt : (splitBlock1 p q K Q).val < t.val
    · have hne : t ≠ splitBlock1 p q K Q := fun h => by rw [h] at hlt; omega
      have hlt' : (splitBlock1 p q K Q).val < t.val + 1 := by omega
      simp [hlt, hlt', hne]
    · by_cases heq : t = splitBlock1 p q K Q
      · subst heq
        simp
      · have hne : t.val ≠ (splitBlock1 p q K Q).val := fun h => heq (Fin.ext h)
        have hnotlt : ¬((splitBlock1 p q K Q).val < t.val + 1) := by omega
        simp [hlt, hnotlt, heq]
  omega

private lemma blockPos_end (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    blockPos p q K Q (DD p q K + 2) = DD p q K + 4 := by
  unfold blockPos
  have h0 : (splitBlock0 p q K Q).val < DD p q K + 2 := (splitBlock0 p q K Q).isLt
  have h1 : (splitBlock1 p q K Q).val < DD p q K + 2 := (splitBlock1 p q K Q).isLt
  simp [h0, h1]

private lemma blockPos_le_of_le (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    {a b : ℕ} (hab : a ≤ b) :
    blockPos p q K Q a ≤ blockPos p q K Q b := by
  unfold blockPos
  split_ifs <;> omega

private lemma blockPos_add_lt (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hC : SurjWord p q K Q) (t : Fin (DD p q K + 2))
    (r : Fin (blockLetters p q K Q t).length) :
    blockPos p q K Q t.val + r.val < DD p q K + 4 := by
  calc blockPos p q K Q t.val + r.val
      < blockPos p q K Q t.val + (blockLetters p q K Q t).length := Nat.add_lt_add_left r.isLt _
    _ = blockPos p q K Q (t.val + 1) := (blockPos_succ p q K Q hC t).symm
    _ ≤ blockPos p q K Q (DD p q K + 2) := blockPos_le_of_le p q K Q (by omega)
    _ = DD p q K + 4 := blockPos_end p q K Q

private lemma exists_block_offset (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hC : SurjWord p q K Q) :
    ∀ n : ℕ, n ≤ DD p q K + 2 →
      ∀ k : ℕ, k < blockPos p q K Q n →
        ∃ (t : Fin (DD p q K + 2)) (r : Fin (blockLetters p q K Q t).length),
          t.val < n ∧ k = blockPos p q K Q t.val + r.val := by
  intro n
  induction n with
  | zero =>
    intro _ k hk
    unfold blockPos at hk
    simp at hk
  | succ n ih =>
    intro hn k hk
    let t₀ : Fin (DD p q K + 2) := ⟨n, by omega⟩
    have hsucc : blockPos p q K Q (n + 1) =
        blockPos p q K Q n + (blockLetters p q K Q t₀).length :=
      blockPos_succ p q K Q hC t₀
    rw [hsucc] at hk
    by_cases hlt : k < blockPos p q K Q n
    · obtain ⟨t, r, ht, hkr⟩ := ih (by omega) k hlt
      exact ⟨t, r, by omega, hkr⟩
    · refine ⟨t₀, ⟨k - blockPos p q K Q n, by omega⟩, by dsimp [t₀]; omega, ?_⟩
      dsimp [t₀]
      omega

private lemma cut_blockEnd (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hC : SurjWord p q K Q) (t : Fin (DD p q K + 2)) :
    candCutVal p q K Q (blockPos p q K Q (t.val + 1)) = blockEnd p q K Q t := by
  by_cases hlt : t.val + 1 < DD p q K + 2
  · have h := hC.cut_blockStart ⟨t.val + 1, hlt⟩
    simpa [blockStart, blockEnd] using h
  · have hteq : t = ⟨DD p q K + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have htval : t.val + 1 = DD p q K + 2 := by omega
    rw [htval, blockPos_end, hteq]
    exact hC.cut_last

private lemma word_get_eq_blockLetters (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hB : SurjBlock p q K Q) (hC : SurjWord p q K Q)
    (t : Fin (DD p q K + 2)) (r : Fin (blockLetters p q K Q t).length)
    (j : Fin (tableRedWord p q K (wordIdx p q K Q)).length)
    (hj : j.val = blockPos p q K Q t.val + r.val) :
    (tableRedWord p q K (wordIdx p q K Q)).get j = (blockLetters p q K Q t).get r := by
  have h1 : (tableRedWord p q K (wordIdx p q K Q)).get? j.val =
      some ((tableRedWord p q K (wordIdx p q K Q)).get j) :=
    List.get?_eq_get j.isLt
  have h2 : (blockLetters p q K Q t).get? r.val =
      some ((blockLetters p q K Q t).get r) :=
    List.get?_eq_get r.isLt
  have h3 := hC.block_get t r
  rw [← hB.wordIdx_get, ← hj, h1, h2] at h3
  exact Option.some.inj h3

/-! ## Section 4: Evaluation of `wordUnion` for each of the four labels -/

private lemma wordUnion_f0_eq (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hA : SurjStructure p q K Q) (hB : SurjBlock p q K Q) (hC : SurjWord p q K Q) :
    wordUnion (tableRedWord p q K (wordIdx p q K Q)) (tableCutCand p q K Q) f0 = Q.2.2.1 := by
  set s := tableRedWord p q K (wordIdx p q K Q) with hs_def
  set s0 := splitBlock0 p q K Q with hs0_def
  have hslen : s.length = DD p q K + 4 := by rw [hs_def, hB.wordIdx_get, hB.candWord_len]
  ext x
  rw [hA.mem_A0 x]
  simp only [wordUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj_lbl, hj_lo, hj_hi⟩
    have hjlt : j.val < blockPos p q K Q (DD p q K + 2) := by
      rw [blockPos_end]
      exact lt_of_lt_of_eq j.isLt hslen
    obtain ⟨t, r, _, hkr⟩ := exists_block_offset p q K Q hC (DD p q K + 2) le_rfl j.val hjlt
    have hlbl : (blockLetters p q K Q t).get r = f0 := by
      rw [← word_get_eq_blockLetters p q K Q hB hC t r j hkr]
      exact hj_lbl
    by_cases hpar : t.val % 2 = 0
    · by_cases hlt0 : t.val < s0.val
      · have hbl : blockLetters p q K Q t = [f0] := by
          unfold blockLetters; simp only [hpar, ↓reduceIte, ← hs0_def, hlt0]
        have hlen : (blockLetters p q K Q t).length = 1 := by rw [hbl]; rfl
        have hr0 : r.val = 0 := by have := r.isLt; omega
        have hlo : tableCutCand p q K Q (Fin.castSucc j) = blockStart p q K Q t := by
          change candCutVal p q K Q j.val = _
          rw [hkr, hr0, add_zero]
          exact hC.cut_blockStart t
        have hhi : tableCutCand p q K Q (Fin.succ j) = blockEnd p q K Q t := by
          change candCutVal p q K Q (j.val + 1) = _
          have hpos1 : j.val + 1 = blockPos p q K Q (t.val + 1) := by
            rw [blockPos_succ p q K Q hC t, hlen]; omega
          rw [hpos1]
          exact cut_blockEnd p q K Q hC t
        rw [hlo] at hj_lo
        rw [hhi] at hj_hi
        refine ⟨(mem_U_iff_even_block p q K Q hA hC x).mpr ⟨t, hpar, hj_lo, hj_hi⟩, ?_⟩
        have hstep : t.val + 2 ≤ s0.val := by have := hB.s0_par; omega
        exact le_trans hj_hi (le_trans (le_of_lt (blockEnd_lt_blockStart p q K Q hstep)) hB.s0_mem.1)
      · by_cases heq0 : t.val = s0.val
        · have ht0 : t = s0 := Fin.ext heq0
          have hbl : blockLetters p q K Q t = [f0, f2] := by
            unfold blockLetters; rw [if_pos hpar, ← hs0_def, if_neg hlt0, if_pos heq0]
          have hlen : (blockLetters p q K Q t).length = 2 := by rw [hbl]; rfl
          have hr_lt : r.val < 2 := by have := r.isLt; omega
          have hr0 : r.val = 0 := by
            by_contra hrne
            have hr1 : r.val = 1 := by omega
            have hget : (blockLetters p q K Q t).get? 1 = some f2 := by rw [hbl]; rfl
            rw [← hr1, List.get?_eq_get r.isLt, hlbl] at hget
            exact absurd (Option.some.inj hget) (by decide)
          have hlo : tableCutCand p q K Q (Fin.castSucc j) = blockStart p q K Q s0 := by
            change candCutVal p q K Q j.val = _
            rw [hkr, hr0, add_zero, ht0]
            exact hC.cut_blockStart s0
          have hhi : tableCutCand p q K Q (Fin.succ j) = firstSplit p q K Q := by
            change candCutVal p q K Q (j.val + 1) = _
            rw [hkr, hr0, add_zero, ht0]
            exact hC.cut_s0
          rw [hlo] at hj_lo
          rw [hhi] at hj_hi
          refine ⟨(mem_U_iff_even_block p q K Q hA hC x).mpr
            ⟨s0, hB.s0_par, hj_lo, le_trans hj_hi hB.s0_mem.2⟩, hj_hi⟩
        · have hbl : blockLetters p q K Q t = [f2] := by
            unfold blockLetters; rw [if_pos hpar, ← hs0_def, if_neg hlt0, if_neg heq0]
          have hlen : (blockLetters p q K Q t).length = 1 := by rw [hbl]; rfl
          have hr0 : r.val = 0 := by have := r.isLt; omega
          have hget : (blockLetters p q K Q t).get? 0 = some f2 := by rw [hbl]; rfl
          rw [← hr0, List.get?_eq_get r.isLt, hlbl] at hget
          exact absurd (Option.some.inj hget) (by decide)
    · exfalso
      have hne0 : ∀ c ∈ blockLetters p q K Q t, c ≠ f0 := by
        unfold blockLetters
        simp only [hpar, ↓reduceIte]
        split_ifs <;> intro c hc <;> simp at hc <;> rcases hc with rfl | rfl <;> decide
      exact hne0 _ (List.get_mem _ _) hlbl
  · rintro ⟨hxU, hxle⟩
    obtain ⟨t, hpar, hst, hend⟩ := (mem_U_iff_even_block p q K Q hA hC x).mp hxU
    by_cases hlt0 : t.val < s0.val
    · have hbl : blockLetters p q K Q t = [f0] := by
        unfold blockLetters; simp only [hpar, ↓reduceIte, ← hs0_def, hlt0]
      let r : Fin (blockLetters p q K Q t).length := ⟨0, by rw [hbl]; simp⟩
      have hidx : blockPos p q K Q t.val + r.val < s.length := by
        rw [hslen]; exact blockPos_add_lt p q K Q hC t r
      let j : Fin s.length := ⟨blockPos p q K Q t.val + r.val, hidx⟩
      refine ⟨j, ?_, ?_, ?_⟩
      · rw [word_get_eq_blockLetters p q K Q hB hC t r j rfl]
        have hget : (blockLetters p q K Q t).get? 0 = some f0 := by rw [hbl]; rfl
        rw [List.get?_eq_get r.isLt] at hget
        exact Option.some.inj hget
      · change candCutVal p q K Q (blockPos p q K Q t.val + 0) ≤ x
        rw [add_zero, hC.cut_blockStart t]
        exact hst
      · change x ≤ candCutVal p q K Q (blockPos p q K Q t.val + 0 + 1)
        have hpos1 : blockPos p q K Q t.val + 0 + 1 = blockPos p q K Q (t.val + 1) := by
          rw [blockPos_succ p q K Q hC t, hbl]; simp
        rw [hpos1, cut_blockEnd p q K Q hC t]
        exact hend
    · by_cases heq0 : t.val = s0.val
      · have ht0 : t = s0 := Fin.ext heq0
        have hbl : blockLetters p q K Q t = [f0, f2] := by
          unfold blockLetters; rw [if_pos hpar, ← hs0_def, if_neg hlt0, if_pos heq0]
        let r : Fin (blockLetters p q K Q t).length := ⟨0, by rw [hbl]; simp⟩
        have hidx : blockPos p q K Q t.val + r.val < s.length := by
          rw [hslen]; exact blockPos_add_lt p q K Q hC t r
        let j : Fin s.length := ⟨blockPos p q K Q t.val + r.val, hidx⟩
        refine ⟨j, ?_, ?_, ?_⟩
        · rw [word_get_eq_blockLetters p q K Q hB hC t r j rfl]
          have hget : (blockLetters p q K Q t).get? 0 = some f0 := by rw [hbl]; rfl
          rw [List.get?_eq_get r.isLt] at hget
          exact Option.some.inj hget
        · change candCutVal p q K Q (blockPos p q K Q t.val + 0) ≤ x
          rw [add_zero, hC.cut_blockStart t]
          exact hst
        · change x ≤ candCutVal p q K Q (blockPos p q K Q t.val + 0 + 1)
          rw [add_zero, ht0, hC.cut_s0]
          exact hxle
      · exfalso
        have hstep : s0.val + 2 ≤ t.val := by have := hB.s0_par; omega
        have hlt_x : firstSplit p q K Q < x :=
          lt_of_le_of_lt hB.s0_mem.2 (lt_of_lt_of_le (blockEnd_lt_blockStart p q K Q hstep) hst)
        exact not_lt_of_ge hxle hlt_x

private lemma wordUnion_f2_eq (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hA : SurjStructure p q K Q) (hB : SurjBlock p q K Q) (hC : SurjWord p q K Q) :
    wordUnion (tableRedWord p q K (wordIdx p q K Q)) (tableCutCand p q K Q) f2 = Q.2.2.2.2.1 := by
  set s := tableRedWord p q K (wordIdx p q K Q) with hs_def
  set s0 := splitBlock0 p q K Q with hs0_def
  have hslen : s.length = DD p q K + 4 := by rw [hs_def, hB.wordIdx_get, hB.candWord_len]
  ext x
  rw [hA.mem_B0 x]
  simp only [wordUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj_lbl, hj_lo, hj_hi⟩
    have hjlt : j.val < blockPos p q K Q (DD p q K + 2) := by
      rw [blockPos_end]
      exact lt_of_lt_of_eq j.isLt hslen
    obtain ⟨t, r, _, hkr⟩ := exists_block_offset p q K Q hC (DD p q K + 2) le_rfl j.val hjlt
    have hlbl : (blockLetters p q K Q t).get r = f2 := by
      rw [← word_get_eq_blockLetters p q K Q hB hC t r j hkr]
      exact hj_lbl
    by_cases hpar : t.val % 2 = 0
    · by_cases hlt0 : t.val < s0.val
      · have hbl : blockLetters p q K Q t = [f0] := by
          unfold blockLetters; simp only [hpar, ↓reduceIte, ← hs0_def, hlt0]
        have hlen : (blockLetters p q K Q t).length = 1 := by rw [hbl]; rfl
        have hr0 : r.val = 0 := by have := r.isLt; omega
        have hget : (blockLetters p q K Q t).get? 0 = some f0 := by rw [hbl]; rfl
        rw [← hr0, List.get?_eq_get r.isLt, hlbl] at hget
        exact absurd (Option.some.inj hget) (by decide)
      · by_cases heq0 : t.val = s0.val
        · have ht0 : t = s0 := Fin.ext heq0
          have hbl : blockLetters p q K Q t = [f0, f2] := by
            unfold blockLetters; rw [if_pos hpar, ← hs0_def, if_neg hlt0, if_pos heq0]
          have hlen : (blockLetters p q K Q t).length = 2 := by rw [hbl]; rfl
          have hr_lt : r.val < 2 := by have := r.isLt; omega
          have hr1 : r.val = 1 := by
            by_contra hrne
            have hr0 : r.val = 0 := by omega
            have hget : (blockLetters p q K Q t).get? 0 = some f0 := by rw [hbl]; rfl
            rw [← hr0, List.get?_eq_get r.isLt, hlbl] at hget
            exact absurd (Option.some.inj hget) (by decide)
          have hlo : tableCutCand p q K Q (Fin.castSucc j) = firstSplit p q K Q := by
            change candCutVal p q K Q j.val = _
            rw [hkr, hr1, ht0]
            exact hC.cut_s0
          have hhi : tableCutCand p q K Q (Fin.succ j) = blockEnd p q K Q s0 := by
            change candCutVal p q K Q (j.val + 1) = _
            have hpos1 : j.val + 1 = blockPos p q K Q (t.val + 1) := by
              rw [blockPos_succ p q K Q hC t, hlen]; omega
            rw [hpos1, ht0]
            exact cut_blockEnd p q K Q hC s0
          rw [hlo] at hj_lo
          rw [hhi] at hj_hi
          refine ⟨(mem_U_iff_even_block p q K Q hA hC x).mpr
            ⟨s0, hB.s0_par, le_trans hB.s0_mem.1 hj_lo, hj_hi⟩, hj_lo⟩
        · have hbl : blockLetters p q K Q t = [f2] := by
            unfold blockLetters; rw [if_pos hpar, ← hs0_def, if_neg hlt0, if_neg heq0]
          have hlen : (blockLetters p q K Q t).length = 1 := by rw [hbl]; rfl
          have hr0 : r.val = 0 := by have := r.isLt; omega
          have hlo : tableCutCand p q K Q (Fin.castSucc j) = blockStart p q K Q t := by
            change candCutVal p q K Q j.val = _
            rw [hkr, hr0, add_zero]
            exact hC.cut_blockStart t
          have hhi : tableCutCand p q K Q (Fin.succ j) = blockEnd p q K Q t := by
            change candCutVal p q K Q (j.val + 1) = _
            have hpos1 : j.val + 1 = blockPos p q K Q (t.val + 1) := by
              rw [blockPos_succ p q K Q hC t, hlen]; omega
            rw [hpos1]
            exact cut_blockEnd p q K Q hC t
          rw [hlo] at hj_lo
          rw [hhi] at hj_hi
          refine ⟨(mem_U_iff_even_block p q K Q hA hC x).mpr ⟨t, hpar, hj_lo, hj_hi⟩, ?_⟩
          have hstep : s0.val + 2 ≤ t.val := by have := hB.s0_par; omega
          exact le_trans hB.s0_mem.2 (le_trans (le_of_lt (blockEnd_lt_blockStart p q K Q hstep)) hj_lo)
    · exfalso
      have hne2 : ∀ c ∈ blockLetters p q K Q t, c ≠ f2 := by
        unfold blockLetters
        simp only [hpar, ↓reduceIte]
        split_ifs <;> intro c hc <;> simp at hc <;> rcases hc with rfl | rfl <;> decide
      exact hne2 _ (List.get_mem _ _) hlbl
  · rintro ⟨hxU, hxge⟩
    obtain ⟨t, hpar, hst, hend⟩ := (mem_U_iff_even_block p q K Q hA hC x).mp hxU
    by_cases hlt0 : t.val < s0.val
    · exfalso
      have hstep : t.val + 2 ≤ s0.val := by have := hB.s0_par; omega
      have hlt_s0 : x < firstSplit p q K Q :=
        lt_of_le_of_lt hend (lt_of_lt_of_le (blockEnd_lt_blockStart p q K Q hstep) hB.s0_mem.1)
      exact not_lt_of_ge hxge hlt_s0
    · by_cases heq0 : t.val = s0.val
      · have ht0 : t = s0 := Fin.ext heq0
        have hbl : blockLetters p q K Q t = [f0, f2] := by
          unfold blockLetters; rw [if_pos hpar, ← hs0_def, if_neg hlt0, if_pos heq0]
        let r : Fin (blockLetters p q K Q t).length := ⟨1, by rw [hbl]; simp⟩
        have hidx : blockPos p q K Q t.val + r.val < s.length := by
          rw [hslen]; exact blockPos_add_lt p q K Q hC t r
        let j : Fin s.length := ⟨blockPos p q K Q t.val + r.val, hidx⟩
        refine ⟨j, ?_, ?_, ?_⟩
        · rw [word_get_eq_blockLetters p q K Q hB hC t r j rfl]
          have hget : (blockLetters p q K Q t).get? 1 = some f2 := by rw [hbl]; rfl
          rw [List.get?_eq_get r.isLt] at hget
          exact Option.some.inj hget
        · change candCutVal p q K Q (blockPos p q K Q t.val + 1) ≤ x
          rw [ht0, hC.cut_s0]
          exact hxge
        · change x ≤ candCutVal p q K Q (blockPos p q K Q t.val + 1 + 1)
          have hpos1 : blockPos p q K Q t.val + 1 + 1 = blockPos p q K Q (t.val + 1) := by
            rw [blockPos_succ p q K Q hC t, hbl]; simp
          rw [hpos1, cut_blockEnd p q K Q hC t]
          exact hend
      · have hbl : blockLetters p q K Q t = [f2] := by
          unfold blockLetters; rw [if_pos hpar, ← hs0_def, if_neg hlt0, if_neg heq0]
        let r : Fin (blockLetters p q K Q t).length := ⟨0, by rw [hbl]; simp⟩
        have hidx : blockPos p q K Q t.val + r.val < s.length := by
          rw [hslen]; exact blockPos_add_lt p q K Q hC t r
        let j : Fin s.length := ⟨blockPos p q K Q t.val + r.val, hidx⟩
        refine ⟨j, ?_, ?_, ?_⟩
        · rw [word_get_eq_blockLetters p q K Q hB hC t r j rfl]
          have hget : (blockLetters p q K Q t).get? 0 = some f2 := by rw [hbl]; rfl
          rw [List.get?_eq_get r.isLt] at hget
          exact Option.some.inj hget
        · change candCutVal p q K Q (blockPos p q K Q t.val + 0) ≤ x
          rw [add_zero, hC.cut_blockStart t]
          exact hst
        · change x ≤ candCutVal p q K Q (blockPos p q K Q t.val + 0 + 1)
          have hpos1 : blockPos p q K Q t.val + 0 + 1 = blockPos p q K Q (t.val + 1) := by
            rw [blockPos_succ p q K Q hC t, hbl]; simp
          rw [hpos1, cut_blockEnd p q K Q hC t]
          exact hend

private lemma wordUnion_f1_eq (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hA : SurjStructure p q K Q) (hB : SurjBlock p q K Q) (hC : SurjWord p q K Q) :
    wordUnion (tableRedWord p q K (wordIdx p q K Q)) (tableCutCand p q K Q) f1 = Q.2.2.2.1 := by
  set s := tableRedWord p q K (wordIdx p q K Q) with hs_def
  set s1 := splitBlock1 p q K Q with hs1_def
  have hslen : s.length = DD p q K + 4 := by rw [hs_def, hB.wordIdx_get, hB.candWord_len]
  ext x
  rw [hA.mem_A1 x]
  simp only [wordUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj_lbl, hj_lo, hj_hi⟩
    have hjlt : j.val < blockPos p q K Q (DD p q K + 2) := by
      rw [blockPos_end]
      exact lt_of_lt_of_eq j.isLt hslen
    obtain ⟨t, r, _, hkr⟩ := exists_block_offset p q K Q hC (DD p q K + 2) le_rfl j.val hjlt
    have hlbl : (blockLetters p q K Q t).get r = f1 := by
      rw [← word_get_eq_blockLetters p q K Q hB hC t r j hkr]
      exact hj_lbl
    by_cases hpar : t.val % 2 = 0
    · exfalso
      have hne1 : ∀ c ∈ blockLetters p q K Q t, c ≠ f1 := by
        unfold blockLetters
        simp only [hpar, ↓reduceIte]
        split_ifs <;> intro c hc <;> simp at hc <;> rcases hc with rfl | rfl <;> decide
      exact hne1 _ (List.get_mem _ _) hlbl
    · have hpar1 : t.val % 2 = 1 := by omega
      by_cases hlt1 : t.val < s1.val
      · have hbl : blockLetters p q K Q t = [f1] := by
          unfold blockLetters; simp only [hpar, ↓reduceIte, ← hs1_def, hlt1]
        have hlen : (blockLetters p q K Q t).length = 1 := by rw [hbl]; rfl
        have hr0 : r.val = 0 := by have := r.isLt; omega
        have hlo : tableCutCand p q K Q (Fin.castSucc j) = blockStart p q K Q t := by
          change candCutVal p q K Q j.val = _
          rw [hkr, hr0, add_zero]
          exact hC.cut_blockStart t
        have hhi : tableCutCand p q K Q (Fin.succ j) = blockEnd p q K Q t := by
          change candCutVal p q K Q (j.val + 1) = _
          have hpos1 : j.val + 1 = blockPos p q K Q (t.val + 1) := by
            rw [blockPos_succ p q K Q hC t, hlen]; omega
          rw [hpos1]
          exact cut_blockEnd p q K Q hC t
        rw [hlo] at hj_lo
        rw [hhi] at hj_hi
        refine ⟨(mem_V_iff_odd_block p q K Q hA hC x).mpr ⟨t, hpar1, hj_lo, hj_hi⟩, ?_⟩
        have hstep : t.val + 2 ≤ s1.val := by have := hB.s1_par; omega
        exact le_trans hj_hi (le_trans (le_of_lt (blockEnd_lt_blockStart p q K Q hstep)) hB.s1_mem.1)
      · by_cases heq1 : t.val = s1.val
        · have ht1 : t = s1 := Fin.ext heq1
          have hbl : blockLetters p q K Q t = [f1, f3] := by
            unfold blockLetters; rw [if_neg hpar, ← hs1_def, if_neg hlt1, if_pos heq1]
          have hlen : (blockLetters p q K Q t).length = 2 := by rw [hbl]; rfl
          have hr_lt : r.val < 2 := by have := r.isLt; omega
          have hr0 : r.val = 0 := by
            by_contra hrne
            have hr1 : r.val = 1 := by omega
            have hget : (blockLetters p q K Q t).get? 1 = some f3 := by rw [hbl]; rfl
            rw [← hr1, List.get?_eq_get r.isLt, hlbl] at hget
            exact absurd (Option.some.inj hget) (by decide)
          have hlo : tableCutCand p q K Q (Fin.castSucc j) = blockStart p q K Q s1 := by
            change candCutVal p q K Q j.val = _
            rw [hkr, hr0, add_zero, ht1]
            exact hC.cut_blockStart s1
          have hhi : tableCutCand p q K Q (Fin.succ j) = secondSplit p q K Q := by
            change candCutVal p q K Q (j.val + 1) = _
            rw [hkr, hr0, add_zero, ht1]
            exact hC.cut_s1
          rw [hlo] at hj_lo
          rw [hhi] at hj_hi
          refine ⟨(mem_V_iff_odd_block p q K Q hA hC x).mpr
            ⟨s1, hB.s1_par, hj_lo, le_trans hj_hi hB.s1_mem.2⟩, hj_hi⟩
        · have hbl : blockLetters p q K Q t = [f3] := by
            unfold blockLetters; rw [if_neg hpar, ← hs1_def, if_neg hlt1, if_neg heq1]
          have hlen : (blockLetters p q K Q t).length = 1 := by rw [hbl]; rfl
          have hr0 : r.val = 0 := by have := r.isLt; omega
          have hget : (blockLetters p q K Q t).get? 0 = some f3 := by rw [hbl]; rfl
          rw [← hr0, List.get?_eq_get r.isLt, hlbl] at hget
          exact absurd (Option.some.inj hget) (by decide)
  · rintro ⟨hxV, hxle⟩
    obtain ⟨t, hpar1, hst, hend⟩ := (mem_V_iff_odd_block p q K Q hA hC x).mp hxV
    have hpar : t.val % 2 ≠ 0 := by omega
    by_cases hlt1 : t.val < s1.val
    · have hbl : blockLetters p q K Q t = [f1] := by
        unfold blockLetters; simp only [hpar, ↓reduceIte, ← hs1_def, hlt1]
      let r : Fin (blockLetters p q K Q t).length := ⟨0, by rw [hbl]; simp⟩
      have hidx : blockPos p q K Q t.val + r.val < s.length := by
        rw [hslen]; exact blockPos_add_lt p q K Q hC t r
      let j : Fin s.length := ⟨blockPos p q K Q t.val + r.val, hidx⟩
      refine ⟨j, ?_, ?_, ?_⟩
      · rw [word_get_eq_blockLetters p q K Q hB hC t r j rfl]
        have hget : (blockLetters p q K Q t).get? 0 = some f1 := by rw [hbl]; rfl
        rw [List.get?_eq_get r.isLt] at hget
        exact Option.some.inj hget
      · change candCutVal p q K Q (blockPos p q K Q t.val + 0) ≤ x
        rw [add_zero, hC.cut_blockStart t]
        exact hst
      · change x ≤ candCutVal p q K Q (blockPos p q K Q t.val + 0 + 1)
        have hpos1 : blockPos p q K Q t.val + 0 + 1 = blockPos p q K Q (t.val + 1) := by
          rw [blockPos_succ p q K Q hC t, hbl]; simp
        rw [hpos1, cut_blockEnd p q K Q hC t]
        exact hend
    · by_cases heq1 : t.val = s1.val
      · have ht1 : t = s1 := Fin.ext heq1
        have hbl : blockLetters p q K Q t = [f1, f3] := by
          unfold blockLetters; rw [if_neg hpar, ← hs1_def, if_neg hlt1, if_pos heq1]
        let r : Fin (blockLetters p q K Q t).length := ⟨0, by rw [hbl]; simp⟩
        have hidx : blockPos p q K Q t.val + r.val < s.length := by
          rw [hslen]; exact blockPos_add_lt p q K Q hC t r
        let j : Fin s.length := ⟨blockPos p q K Q t.val + r.val, hidx⟩
        refine ⟨j, ?_, ?_, ?_⟩
        · rw [word_get_eq_blockLetters p q K Q hB hC t r j rfl]
          have hget : (blockLetters p q K Q t).get? 0 = some f1 := by rw [hbl]; rfl
          rw [List.get?_eq_get r.isLt] at hget
          exact Option.some.inj hget
        · change candCutVal p q K Q (blockPos p q K Q t.val + 0) ≤ x
          rw [add_zero, hC.cut_blockStart t]
          exact hst
        · change x ≤ candCutVal p q K Q (blockPos p q K Q t.val + 0 + 1)
          rw [add_zero, ht1, hC.cut_s1]
          exact hxle
      · exfalso
        have hstep : s1.val + 2 ≤ t.val := by have := hB.s1_par; omega
        have hlt_x : secondSplit p q K Q < x :=
          lt_of_le_of_lt hB.s1_mem.2 (lt_of_lt_of_le (blockEnd_lt_blockStart p q K Q hstep) hst)
        exact not_lt_of_ge hxle hlt_x

private lemma wordUnion_f3_eq (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hA : SurjStructure p q K Q) (hB : SurjBlock p q K Q) (hC : SurjWord p q K Q) :
    wordUnion (tableRedWord p q K (wordIdx p q K Q)) (tableCutCand p q K Q) f3 = Q.2.2.2.2.2 := by
  set s := tableRedWord p q K (wordIdx p q K Q) with hs_def
  set s1 := splitBlock1 p q K Q with hs1_def
  have hslen : s.length = DD p q K + 4 := by rw [hs_def, hB.wordIdx_get, hB.candWord_len]
  ext x
  rw [hA.mem_B1 x]
  simp only [wordUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj_lbl, hj_lo, hj_hi⟩
    have hjlt : j.val < blockPos p q K Q (DD p q K + 2) := by
      rw [blockPos_end]
      exact lt_of_lt_of_eq j.isLt hslen
    obtain ⟨t, r, _, hkr⟩ := exists_block_offset p q K Q hC (DD p q K + 2) le_rfl j.val hjlt
    have hlbl : (blockLetters p q K Q t).get r = f3 := by
      rw [← word_get_eq_blockLetters p q K Q hB hC t r j hkr]
      exact hj_lbl
    by_cases hpar : t.val % 2 = 0
    · exfalso
      have hne3 : ∀ c ∈ blockLetters p q K Q t, c ≠ f3 := by
        unfold blockLetters
        simp only [hpar, ↓reduceIte]
        split_ifs <;> intro c hc <;> simp at hc <;> rcases hc with rfl | rfl <;> decide
      exact hne3 _ (List.get_mem _ _) hlbl
    · have hpar1 : t.val % 2 = 1 := by omega
      by_cases hlt1 : t.val < s1.val
      · have hbl : blockLetters p q K Q t = [f1] := by
          unfold blockLetters; simp only [hpar, ↓reduceIte, ← hs1_def, hlt1]
        have hlen : (blockLetters p q K Q t).length = 1 := by rw [hbl]; rfl
        have hr0 : r.val = 0 := by have := r.isLt; omega
        have hget : (blockLetters p q K Q t).get? 0 = some f1 := by rw [hbl]; rfl
        rw [← hr0, List.get?_eq_get r.isLt, hlbl] at hget
        exact absurd (Option.some.inj hget) (by decide)
      · by_cases heq1 : t.val = s1.val
        · have ht1 : t = s1 := Fin.ext heq1
          have hbl : blockLetters p q K Q t = [f1, f3] := by
            unfold blockLetters; rw [if_neg hpar, ← hs1_def, if_neg hlt1, if_pos heq1]
          have hlen : (blockLetters p q K Q t).length = 2 := by rw [hbl]; rfl
          have hr_lt : r.val < 2 := by have := r.isLt; omega
          have hr1 : r.val = 1 := by
            by_contra hrne
            have hr0 : r.val = 0 := by omega
            have hget : (blockLetters p q K Q t).get? 0 = some f1 := by rw [hbl]; rfl
            rw [← hr0, List.get?_eq_get r.isLt, hlbl] at hget
            exact absurd (Option.some.inj hget) (by decide)
          have hlo : tableCutCand p q K Q (Fin.castSucc j) = secondSplit p q K Q := by
            change candCutVal p q K Q j.val = _
            rw [hkr, hr1, ht1]
            exact hC.cut_s1
          have hhi : tableCutCand p q K Q (Fin.succ j) = blockEnd p q K Q s1 := by
            change candCutVal p q K Q (j.val + 1) = _
            have hpos1 : j.val + 1 = blockPos p q K Q (t.val + 1) := by
              rw [blockPos_succ p q K Q hC t, hlen]; omega
            rw [hpos1, ht1]
            exact cut_blockEnd p q K Q hC s1
          rw [hlo] at hj_lo
          rw [hhi] at hj_hi
          refine ⟨(mem_V_iff_odd_block p q K Q hA hC x).mpr
            ⟨s1, hB.s1_par, le_trans hB.s1_mem.1 hj_lo, hj_hi⟩, hj_lo⟩
        · have hbl : blockLetters p q K Q t = [f3] := by
            unfold blockLetters; rw [if_neg hpar, ← hs1_def, if_neg hlt1, if_neg heq1]
          have hlen : (blockLetters p q K Q t).length = 1 := by rw [hbl]; rfl
          have hr0 : r.val = 0 := by have := r.isLt; omega
          have hlo : tableCutCand p q K Q (Fin.castSucc j) = blockStart p q K Q t := by
            change candCutVal p q K Q j.val = _
            rw [hkr, hr0, add_zero]
            exact hC.cut_blockStart t
          have hhi : tableCutCand p q K Q (Fin.succ j) = blockEnd p q K Q t := by
            change candCutVal p q K Q (j.val + 1) = _
            have hpos1 : j.val + 1 = blockPos p q K Q (t.val + 1) := by
              rw [blockPos_succ p q K Q hC t, hlen]; omega
            rw [hpos1]
            exact cut_blockEnd p q K Q hC t
          rw [hlo] at hj_lo
          rw [hhi] at hj_hi
          refine ⟨(mem_V_iff_odd_block p q K Q hA hC x).mpr ⟨t, hpar1, hj_lo, hj_hi⟩, ?_⟩
          have hstep : s1.val + 2 ≤ t.val := by have := hB.s1_par; omega
          exact le_trans hB.s1_mem.2 (le_trans (le_of_lt (blockEnd_lt_blockStart p q K Q hstep)) hj_lo)
  · rintro ⟨hxV, hxge⟩
    obtain ⟨t, hpar1, hst, hend⟩ := (mem_V_iff_odd_block p q K Q hA hC x).mp hxV
    have hpar : t.val % 2 ≠ 0 := by omega
    by_cases hlt1 : t.val < s1.val
    · exfalso
      have hstep : t.val + 2 ≤ s1.val := by have := hB.s1_par; omega
      have hlt_s1 : x < secondSplit p q K Q :=
        lt_of_le_of_lt hend (lt_of_lt_of_le (blockEnd_lt_blockStart p q K Q hstep) hB.s1_mem.1)
      exact not_lt_of_ge hxge hlt_s1
    · by_cases heq1 : t.val = s1.val
      · have ht1 : t = s1 := Fin.ext heq1
        have hbl : blockLetters p q K Q t = [f1, f3] := by
          unfold blockLetters; rw [if_neg hpar, ← hs1_def, if_neg hlt1, if_pos heq1]
        let r : Fin (blockLetters p q K Q t).length := ⟨1, by rw [hbl]; simp⟩
        have hidx : blockPos p q K Q t.val + r.val < s.length := by
          rw [hslen]; exact blockPos_add_lt p q K Q hC t r
        let j : Fin s.length := ⟨blockPos p q K Q t.val + r.val, hidx⟩
        refine ⟨j, ?_, ?_, ?_⟩
        · rw [word_get_eq_blockLetters p q K Q hB hC t r j rfl]
          have hget : (blockLetters p q K Q t).get? 1 = some f3 := by rw [hbl]; rfl
          rw [List.get?_eq_get r.isLt] at hget
          exact Option.some.inj hget
        · change candCutVal p q K Q (blockPos p q K Q t.val + 1) ≤ x
          rw [ht1, hC.cut_s1]
          exact hxge
        · change x ≤ candCutVal p q K Q (blockPos p q K Q t.val + 1 + 1)
          have hpos1 : blockPos p q K Q t.val + 1 + 1 = blockPos p q K Q (t.val + 1) := by
            rw [blockPos_succ p q K Q hC t, hbl]; simp
          rw [hpos1, cut_blockEnd p q K Q hC t]
          exact hend
      · have hbl : blockLetters p q K Q t = [f3] := by
          unfold blockLetters; rw [if_neg hpar, ← hs1_def, if_neg hlt1, if_neg heq1]
        let r : Fin (blockLetters p q K Q t).length := ⟨0, by rw [hbl]; simp⟩
        have hidx : blockPos p q K Q t.val + r.val < s.length := by
          rw [hslen]; exact blockPos_add_lt p q K Q hC t r
        let j : Fin s.length := ⟨blockPos p q K Q t.val + r.val, hidx⟩
        refine ⟨j, ?_, ?_, ?_⟩
        · rw [word_get_eq_blockLetters p q K Q hB hC t r j rfl]
          have hget : (blockLetters p q K Q t).get? 0 = some f3 := by rw [hbl]; rfl
          rw [List.get?_eq_get r.isLt] at hget
          exact Option.some.inj hget
        · change candCutVal p q K Q (blockPos p q K Q t.val + 0) ≤ x
          rw [add_zero, hC.cut_blockStart t]
          exact hst
        · change x ≤ candCutVal p q K Q (blockPos p q K Q t.val + 0 + 1)
          have hpos1 : blockPos p q K Q t.val + 0 + 1 = blockPos p q K Q (t.val + 1) := by
            rw [blockPos_succ p q K Q hC t, hbl]; simp
          rw [hpos1, cut_blockEnd p q K Q hC t]
          exact hend

/-- The constructed table-reduction word and cut vector realize the six faces of
the compatible quadruple `Q`. -/
theorem surj_faces (p q K : ℕ) (_hK : K ≤ p + q) (_hpos : 0 < p + q + K)
    (Q : CartanQuadrupleData (NN p q K))
    (_hQ : tableRedQuadrupleValid p q K Q)
    (hA : SurjStructure p q K Q) (hB : SurjBlock p q K Q) (hC : SurjWord p q K Q) :
    FacesClaim p q K Q := by
  have hf0 := wordUnion_f0_eq p q K Q hA hB hC
  have hf1 := wordUnion_f1_eq p q K Q hA hB hC
  have hf2 := wordUnion_f2_eq p q K Q hA hB hC
  have hf3 := wordUnion_f3_eq p q K Q hA hB hC
  refine ⟨hf0, hf1, hf2, hf3, ?_, ?_⟩
  · rw [hf0, hf2]
    exact hA.union_A0B0
  · rw [hf1, hf3]
    exact hA.union_A1B1

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjFacesPart
