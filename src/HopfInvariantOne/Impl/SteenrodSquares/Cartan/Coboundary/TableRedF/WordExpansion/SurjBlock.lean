import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReductionSurj

/-!
# Existence and parity of the switch blocks and membership of the candidate word

This file proves `SurjBlock p q K Q` from the structural description
`SurjStructure p q K Q` of a compatible quadruple `Q` of rank data
(Medina-Mardones, arXiv:1907.12113, Lemma 4, equation (7)).  The ordered
intersection `I = U ∩ V` decomposes `Fin (NN p q K)` into consecutive blocks,
whose even and odd members contain the two splitting points `firstSplit` and
`secondSplit`; the resulting parity data yields the good bit string `bits` and
the membership and length properties of the candidate word `candWord`.
-/

open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReductionSurj

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjBlockPart

attribute [local instance] Classical.propDecidable


attribute [local instance] Classical.propDecidable

private lemma interEmb_eq (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hcard : (interFaces p q K Q).card = DD p q K + 1) :
    interEmb p q K Q = (interFaces p q K Q).orderEmbOfFin hcard := by
  unfold interEmb
  rw [dif_pos hcard]

private lemma interEmb_mono (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hcard : (interFaces p q K Q).card = DD p q K + 1) :
    Monotone (interEmb p q K Q) := by
  rw [interEmb_eq p q K Q hcard]
  exact (Finset.orderEmbOfFin (interFaces p q K Q) hcard).monotone

private lemma interEmb_mem (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hcard : (interFaces p q K Q).card = DD p q K + 1) (i : Fin (DD p q K + 1)) :
    interEmb p q K Q i ∈ interFaces p q K Q := by
  rw [interEmb_eq p q K Q hcard]
  exact Finset.orderEmbOfFin_mem _ hcard i

private lemma bnd_zero (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    bnd p q K Q ⟨0, by simp only [NN, DD]; omega⟩ = ⟨0, by simp only [NN]; omega⟩ := by
  unfold bnd
  simp

private lemma bnd_mid (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (i : ℕ) (hi : i < DD p q K + 1) :
    bnd p q K Q ⟨i + 1, by omega⟩ = interEmb p q K Q ⟨i, hi⟩ := by
  unfold bnd
  simp only [Fin.val_mk]
  rw [dif_neg (by omega), dif_pos (by omega)]
  congr 1

private lemma bnd_last (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    bnd p q K Q ⟨DD p q K + 2, by simp only [DD]; omega⟩ =
      ⟨NN p q K - 1, by simp only [NN]; omega⟩ := by
  unfold bnd
  simp only [Fin.val_mk]
  rw [dif_neg (by omega), dif_neg (by omega)]

private lemma blockStart_zero (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    blockStart p q K Q ⟨0, by simp only [DD]; omega⟩ = ⟨0, by simp only [NN]; omega⟩ := by
  unfold blockStart
  exact bnd_zero p q K Q

private lemma blockStart_eq (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (t : Fin (DD p q K + 2)) (ht : t.val ≠ 0) :
    blockStart p q K Q t = interEmb p q K Q ⟨t.val - 1, by omega⟩ := by
  unfold blockStart bnd
  simp only [Fin.val_mk]
  rw [dif_neg (by omega), dif_pos (by omega)]

private lemma blockEnd_eq (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (t : Fin (DD p q K + 2)) (ht : t.val < DD p q K + 1) :
    blockEnd p q K Q t = interEmb p q K Q ⟨t.val, by omega⟩ := by
  unfold blockEnd bnd
  simp only [Fin.val_mk]
  rw [dif_neg (by omega), dif_pos (by omega)]
  congr 1

private lemma blockEnd_last (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    blockEnd p q K Q ⟨DD p q K + 1, by simp only [DD]; omega⟩ =
      ⟨NN p q K - 1, by simp only [NN]; omega⟩ := by
  unfold blockEnd bnd
  simp only [Fin.val_mk]
  rw [dif_neg (by omega), dif_neg (by omega)]


private lemma interEmb_strictMono (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hcard : (interFaces p q K Q).card = DD p q K + 1) :
    StrictMono (interEmb p q K Q) := by
  rw [interEmb_eq p q K Q hcard]
  exact (Finset.orderEmbOfFin (interFaces p q K Q) hcard).strictMono

private lemma blockStart_le_orderEmb (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hcard : (interFaces p q K Q).card = DD p q K + 1)
    (r : Fin (DD p q K + 1)) :
    blockStart p q K Q ⟨r.val, by omega⟩ ≤ interEmb p q K Q r := by
  by_cases h0 : r.val = 0
  · have ht : (⟨r.val, by omega⟩ : Fin (DD p q K + 2)) = ⟨0, by simp only [DD]; omega⟩ :=
      Fin.ext (by simp [h0])
    rw [ht, blockStart_zero]
    exact Fin.zero_le _
  · rw [blockStart_eq p q K Q _ (by simpa using h0)]
    refine interEmb_mono p q K Q hcard ?_
    show r.val - 1 ≤ r.val
    exact Nat.sub_le _ _

private lemma orderEmb_le_blockEnd (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (r : Fin (DD p q K + 1)) :
    interEmb p q K Q r ≤ blockEnd p q K Q ⟨r.val, by omega⟩ := by
  have hlt : (⟨r.val, by omega⟩ : Fin (DD p q K + 2)).val < DD p q K + 1 := r.isLt
  rw [blockEnd_eq p q K Q _ hlt]

private lemma blockStart_le_orderEmb_succ (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (r : Fin (DD p q K + 1)) :
    blockStart p q K Q ⟨r.val + 1, by omega⟩ ≤ interEmb p q K Q r := by
  have hne : (r.val + 1) ≠ 0 := by omega
  rw [blockStart_eq p q K Q _ hne]
  have hr : (⟨r.val + 1 - 1, by omega⟩ : Fin (DD p q K + 1)) = r := Fin.ext (by simp)
  rw [hr]

private lemma orderEmb_le_blockEnd_succ (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hcard : (interFaces p q K Q).card = DD p q K + 1)
    (r : Fin (DD p q K + 1)) :
    interEmb p q K Q r ≤ blockEnd p q K Q ⟨r.val + 1, by omega⟩ := by
  by_cases hlast : r.val = DD p q K
  · have ht : (⟨r.val + 1, by omega⟩ : Fin (DD p q K + 2)) = ⟨DD p q K + 1, by simp only [DD]; omega⟩ :=
      Fin.ext (by simp [hlast])
    rw [ht, blockEnd_last]
    exact Fin.le_last _
  · have hlt : r.val + 1 < DD p q K + 1 := by omega
    rw [blockEnd_eq p q K Q _ (by simpa using hlt)]
    refine interEmb_mono p q K Q hcard ?_
    show r.val ≤ r.val + 1
    omega


private lemma exists_even_block_orderEmb (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hcard : (interFaces p q K Q).card = DD p q K + 1)
    (r : Fin (DD p q K + 1)) :
    ∃ t : Fin (DD p q K + 2), t.val % 2 = 0 ∧
      blockStart p q K Q t ≤ interEmb p q K Q r ∧
      interEmb p q K Q r ≤ blockEnd p q K Q t := by
  by_cases hr : r.val % 2 = 0
  · exact ⟨⟨r.val, by omega⟩, hr,
      blockStart_le_orderEmb p q K Q hcard r,
      orderEmb_le_blockEnd p q K Q r⟩
  · have hr1 : (r.val + 1) % 2 = 0 := by omega
    exact ⟨⟨r.val + 1, by omega⟩, hr1,
      blockStart_le_orderEmb_succ p q K Q r,
      orderEmb_le_blockEnd_succ p q K Q hcard r⟩

private lemma exists_odd_block_orderEmb (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hcard : (interFaces p q K Q).card = DD p q K + 1)
    (r : Fin (DD p q K + 1)) :
    ∃ t : Fin (DD p q K + 2), t.val % 2 = 1 ∧
      blockStart p q K Q t ≤ interEmb p q K Q r ∧
      interEmb p q K Q r ≤ blockEnd p q K Q t := by
  by_cases hr : r.val % 2 = 1
  · exact ⟨⟨r.val, by omega⟩, hr,
      blockStart_le_orderEmb p q K Q hcard r,
      orderEmb_le_blockEnd p q K Q r⟩
  · have hr1 : (r.val + 1) % 2 = 1 := by omega
    exact ⟨⟨r.val + 1, by omega⟩, hr1,
      blockStart_le_orderEmb_succ p q K Q r,
      orderEmb_le_blockEnd_succ p q K Q hcard r⟩


private lemma mem_lower_iff_lt_card {n : ℕ} (J : Finset (Fin n))
    (hlower : ∀ a b : Fin n, a ∈ J → b ≤ a → b ∈ J) (r : Fin n) :
    r ∈ J ↔ r.val < J.card := by
  constructor
  · intro hr
    have hsub : Finset.Iic r ⊆ J := by
      intro s hs
      exact hlower r s hr (Finset.mem_Iic.mp hs)
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hle
    omega
  · intro hlt
    by_contra hr
    have hsub : J ⊆ Finset.Iio r := by
      intro s hs
      rw [Finset.mem_Iio]
      by_contra hsr
      exact hr (hlower s r hs (le_of_not_gt hsr))
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hle
    omega

private lemma orderEmb_lt_iff (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hcard : (interFaces p q K Q).card = DD p q K + 1)
    (x : Fin (NN p q K))
    (r : Fin (DD p q K + 1)) :
    interEmb p q K Q r < x ↔
      r.val < ((interFaces p q K Q).filter (fun y => y < x)).card := by
  let I := interFaces p q K Q
  let e := interEmb p q K Q
  let J : Finset (Fin (DD p q K + 1)) := Finset.univ.filter (fun r => e r < x)
  have hmono : Monotone e := interEmb_mono p q K Q hcard
  have hlower : ∀ a b : Fin (DD p q K + 1), a ∈ J → b ≤ a → b ∈ J := by
    intro a b ha hba
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact lt_of_le_of_lt (hmono hba) ha
  have hcardJ : J.card = (I.filter (fun y => y < x)).card := by
    have himage : J.image e = I.filter (fun y => y < x) := by
      ext y
      constructor
      · intro hy
        rcases Finset.mem_image.mp hy with ⟨a, haJ, rfl⟩
        have ha : e a < x := by
          simpa [J] using haJ
        exact Finset.mem_filter.mpr ⟨interEmb_mem p q K Q hcard a, ha⟩
      · intro hy
        obtain ⟨hyI, hyx⟩ := Finset.mem_filter.mp hy
        have hyrange : y ∈ Set.range e := by
          have hrange : Set.range e = ↑I := by
            have he : e = I.orderEmbOfFin hcard := interEmb_eq p q K Q hcard
            rw [he]
            exact Finset.range_orderEmbOfFin I hcard
          rw [hrange]
          exact hyI
        rcases hyrange with ⟨a, ha⟩
        refine Finset.mem_image.mpr ⟨a, ?_, ha⟩
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, e]
        rw [ha]
        exact hyx
    rw [← himage]
    exact (Finset.card_image_of_injective J (interEmb_strictMono p q K Q hcard).injective).symm
  have hlow := mem_lower_iff_lt_card J hlower r
  rw [hcardJ] at hlow
  simpa [J, e] using hlow

private lemma exists_block_containing (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hcard : (interFaces p q K Q).card = DD p q K + 1)
    (x : Fin (NN p q K)) :
    ∃ t : Fin (DD p q K + 2),
      t.val = ((interFaces p q K Q).filter (fun y => y < x)).card ∧
      blockStart p q K Q t ≤ x ∧ x ≤ blockEnd p q K Q t := by
  set k := ((interFaces p q K Q).filter (fun y => y < x)).card with hk_def
  have hk_le : k ≤ DD p q K + 1 := by
    calc k ≤ (interFaces p q K Q).card := Finset.card_filter_le _ _
      _ = DD p q K + 1 := hcard
  have hk_lt : k < DD p q K + 2 := by omega
  refine ⟨⟨k, hk_lt⟩, rfl, ?_, ?_⟩
  · by_cases hk0 : k = 0
    · have ht : (⟨k, hk_lt⟩ : Fin (DD p q K + 2)) = ⟨0, by simp only [DD]; omega⟩ :=
        Fin.ext (by simp [hk0])
      rw [ht, blockStart_zero]
      exact Fin.zero_le _
    · have hpos : 0 < k := Nat.pos_of_ne_zero hk0
      rw [blockStart_eq p q K Q _ (by simpa using hk0)]
      have hlt := (orderEmb_lt_iff p q K Q hcard x
        (⟨k - 1, by omega⟩ : Fin (DD p q K + 1))).mpr (by simp; omega)
      exact le_of_lt hlt
  · by_cases hklast : k = DD p q K + 1
    · have ht : (⟨k, hk_lt⟩ : Fin (DD p q K + 2)) =
          ⟨DD p q K + 1, by simp only [DD]; omega⟩ := Fin.ext (by simp [hklast])
      rw [ht, blockEnd_last]
      exact Fin.le_last _
    · have hklt' : k < DD p q K + 1 := by omega
      rw [blockEnd_eq p q K Q _ (by simpa using hklt')]
      have hnlt : ¬ interEmb p q K Q ⟨k, by omega⟩ < x := by
        rw [orderEmb_lt_iff p q K Q hcard x ⟨k, by omega⟩]
        simp only [Fin.val_mk]
        rw [← hk_def]
        simp
      exact le_of_not_gt hnlt


private lemma orderEmb_mem_range (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hcard : (interFaces p q K Q).card = DD p q K + 1)
    {x : Fin (NN p q K)} (hx : x ∈ interFaces p q K Q) :
    ∃ r : Fin (DD p q K + 1), interEmb p q K Q r = x := by
  have hrange : Set.range (interEmb p q K Q) = ↑(interFaces p q K Q) := by
    have h := Finset.range_orderEmbOfFin (interFaces p q K Q) hcard
    rw [interEmb_eq p q K Q hcard]
    exact h
  have hx' : x ∈ Set.range (interEmb p q K Q) := by
    rw [hrange]
    exact hx
  exact hx'

private lemma exists_even_block_of_mem_U (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hcard : (interFaces p q K Q).card = DD p q K + 1)
    (hU : ∀ x : Fin (NN p q K),
      x ∈ Q.1 ↔ x ∈ interFaces p q K Q ∨
        Even ((interFaces p q K Q).filter (fun y => y < x)).card)
    (hfirst : firstSplit p q K Q ∈ Q.1) :
    ∃ t : Fin (DD p q K + 2), t.val % 2 = 0 ∧
      blockStart p q K Q t ≤ firstSplit p q K Q ∧
      firstSplit p q K Q ≤ blockEnd p q K Q t := by
  rcases (hU (firstSplit p q K Q)).mp hfirst with hI | heven
  · obtain ⟨r, hr⟩ := orderEmb_mem_range p q K Q hcard hI
    obtain ⟨t, htpar, h1, h2⟩ := exists_even_block_orderEmb p q K Q hcard r
    refine ⟨t, htpar, ?_, ?_⟩
    · rw [← hr]; exact h1
    · rw [← hr]; exact h2
  · obtain ⟨t, htval, h1, h2⟩ := exists_block_containing p q K Q hcard (firstSplit p q K Q)
    refine ⟨t, ?_, h1, h2⟩
    rw [htval]
    rcases heven with ⟨m, hm⟩
    omega

private lemma exists_odd_block_of_mem_V (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hcard : (interFaces p q K Q).card = DD p q K + 1)
    (hV : ∀ x : Fin (NN p q K),
      x ∈ Q.2.1 ↔ x ∈ interFaces p q K Q ∨
        Odd ((interFaces p q K Q).filter (fun y => y < x)).card)
    (hsecond : secondSplit p q K Q ∈ Q.2.1) :
    ∃ t : Fin (DD p q K + 2), t.val % 2 = 1 ∧
      blockStart p q K Q t ≤ secondSplit p q K Q ∧
      secondSplit p q K Q ≤ blockEnd p q K Q t := by
  rcases (hV (secondSplit p q K Q)).mp hsecond with hI | hodd
  · obtain ⟨r, hr⟩ := orderEmb_mem_range p q K Q hcard hI
    obtain ⟨t, htpar, h1, h2⟩ := exists_odd_block_orderEmb p q K Q hcard r
    refine ⟨t, htpar, ?_, ?_⟩
    · rw [← hr]; exact h1
    · rw [← hr]; exact h2
  · obtain ⟨t, htval, h1, h2⟩ := exists_block_containing p q K Q hcard (secondSplit p q K Q)
    refine ⟨t, ?_, h1, h2⟩
    rw [htval]
    rcases hodd with ⟨m, hm⟩
    omega



attribute [local instance] Classical.propDecidable

private lemma decide_eq_beq (x y : ℕ) : decide (x = y) = (x == y) := by
  by_cases h : x = y <;> simp [h]

private lemma map_val_finRange (n : ℕ) :
    (List.finRange n).map (fun x : Fin n => (x : ℕ)) = List.range n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last, List.range_succ, List.map_append, List.map_map]
    have h1 : ((fun x : Fin (n + 1) => (x : ℕ)) ∘ Fin.castSucc) =
        (fun x : Fin n => (x : ℕ)) := by
      funext x
      simp
    rw [h1, ih]
    simp

private lemma ofFn_single_eq (n a : ℕ) :
    (List.ofFn (fun j : Fin n => decide (j.val = a))) =
      (List.range n).map (fun j => j == a) := by
  rw [List.ofFn_eq_map, ← map_val_finRange n, List.map_map]
  apply List.map_congr_left
  intro j _
  exact decide_eq_beq j.val a

private lemma decide_or_eq (P Q : Prop) [Decidable P] [Decidable Q] :
    decide (P ∨ Q) = (decide P || decide Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma ofFn_pair_eq (n a b : ℕ) :
    (List.ofFn (fun j : Fin n => decide (j.val = a ∨ j.val = b))) =
      (List.range n).map (fun j => j == a || j == b) := by
  rw [List.ofFn_eq_map, ← map_val_finRange n, List.map_map]
  apply List.map_congr_left
  intro j _
  rw [decide_or_eq, decide_eq_beq j.val a, decide_eq_beq j.val b]
  rfl

private lemma ofFn_false_eq_replicate (n : ℕ) :
    (List.ofFn (fun _ : Fin n => false)) = List.replicate n false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ]
    simp [ih, List.replicate_succ]

private lemma ofFn_const_decide_eq_false {n a b : ℕ} (ha : n ≤ a) (hb : n ≤ b) :
    (List.ofFn (fun j : Fin n => decide (j.val = a ∨ j.val = b))) =
      List.replicate n false := by
  have hfun : (fun j : Fin n => decide (j.val = a ∨ j.val = b)) =
      (fun _ : Fin n => false) := by
    funext j
    have h1 : j.val ≠ a := by omega
    have h2 : j.val ≠ b := by omega
    simp [h1, h2]
  rw [hfun, ofFn_false_eq_replicate]

-- main membership lemma attempt
private lemma bits_good' (D a b : ℕ) (ha_lt : a < D + 2) (hb_lt : b < D + 2)
    (ha_par : a % 2 = 0) (hb_par : b % 2 = 1) :
    (List.ofFn (fun j : Fin D => decide (j.val = a ∨ j.val = b))) ∈ trFGoodBits D := by
  have hab : a ≠ b := by omega
  -- split on whether a,b < D
  by_cases haD : a < D
  · by_cases hbD : b < D
    · -- both below D: pair
      have hbits := ofFn_pair_eq D a b
      rw [hbits]
      -- membership in pairs
      apply List.mem_cons_of_mem
      apply List.mem_append_right
      by_cases hablt : a < b
      · -- p = a, q = b
        have hmem : (List.range D).map (fun j => j == a || j == b) ∈
            (List.range D).flatMap (fun p =>
              (List.range D).filterMap (fun q =>
                if p < q ∧ (p + q) % 2 = 1 then
                  some ((List.range D).map (fun j => j == p || j == q))
                else none)) := by
          rw [List.mem_flatMap]
          refine ⟨a, List.mem_range.mpr haD, ?_⟩
          rw [List.mem_filterMap]
          refine ⟨b, List.mem_range.mpr hbD, ?_⟩
          have hcond : a < b ∧ (a + b) % 2 = 1 := by omega
          simp [hcond]
        exact hmem
      · -- b < a
        have hba : b < a := by omega
        have hmem : (List.range D).map (fun j => j == b || j == a) ∈
            (List.range D).flatMap (fun p =>
              (List.range D).filterMap (fun q =>
                if p < q ∧ (p + q) % 2 = 1 then
                  some ((List.range D).map (fun j => j == p || j == q))
                else none)) := by
          rw [List.mem_flatMap]
          refine ⟨b, List.mem_range.mpr hbD, ?_⟩
          rw [List.mem_filterMap]
          refine ⟨a, List.mem_range.mpr haD, ?_⟩
          have hcond : b < a ∧ (b + a) % 2 = 1 := by omega
          simp [hcond]
        convert hmem using 1
        apply List.map_congr_left
        intro j hj
        simp [Bool.or_comm]
    · -- a < D, b ≥ D: single at a
      have hfun : (fun j : Fin D => decide (j.val = a ∨ j.val = b)) =
          (fun j : Fin D => decide (j.val = a)) := by
        funext j
        have hb_ne : j.val ≠ b := by omega
        simp [hb_ne]
      rw [hfun]
      rw [ofFn_single_eq D a]
      apply List.mem_cons_of_mem
      apply List.mem_append_left
      rw [List.mem_map]
      exact ⟨a, List.mem_range.mpr haD, rfl⟩
  · by_cases hbD : b < D
    · -- a ≥ D, b < D: single at b
      have hfun : (fun j : Fin D => decide (j.val = a ∨ j.val = b)) =
          (fun j : Fin D => decide (j.val = b)) := by
        funext j
        have ha_ne : j.val ≠ a := by omega
        simp [ha_ne]
      rw [hfun]
      rw [ofFn_single_eq D b]
      apply List.mem_cons_of_mem
      apply List.mem_append_left
      rw [List.mem_map]
      exact ⟨b, List.mem_range.mpr hbD, rfl⟩
    · -- both ≥ D: zero
      have := ofFn_const_decide_eq_false (n := D) (a := a) (b := b) (by omega) (by omega)
      rw [this]
      simp only [trFGoodBits]
      exact List.mem_cons_self _ _


private lemma ofFn_bits_count_le_two (D a b : ℕ) :
    ((List.ofFn (fun j : Fin D => decide (j.val = a ∨ j.val = b))).filter id).length ≤ 2 := by
  rw [List.ofFn_eq_map, List.filter_map]
  simp only [List.length_map, Function.comp_def]
  let L : List (Fin D) := List.filter (fun j : Fin D => decide (j.val = a ∨ j.val = b))
      (List.finRange D)
  change L.length ≤ 2
  have hnd : L.Nodup := List.Nodup.filter _ (List.nodup_finRange D)
  rw [← List.toFinset_card_of_nodup hnd]
  let A : Finset (Fin D) := Finset.univ.filter (fun j : Fin D => j.val = a)
  let B : Finset (Fin D) := Finset.univ.filter (fun j : Fin D => j.val = b)
  have hsub : L.toFinset ⊆ A ∪ B := by
    intro j hj
    rw [List.mem_toFinset] at hj
    simp only [L, List.mem_filter] at hj
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have h := hj.2
    rw [decide_eq_true_eq] at h
    exact h
  have hAle : A.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact Fin.ext (by omega)
  have hBle : B.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact Fin.ext (by omega)
  have hle : L.toFinset.card ≤ (A ∪ B).card := Finset.card_le_card hsub
  have hunion : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
  omega



attribute [local instance] Classical.propDecidable

private lemma trRow_length (j : ℕ) : (trRow j).length = 4 := by
  unfold trRow
  split <;> rfl

private lemma trRow_nodup (j : ℕ) : (trRow j).Nodup := by
  unfold trRow
  split <;> decide

private lemma trRow_mem (j : ℕ) (x : Fin 4) : x ∈ trRow j := by
  unfold trRow
  split
  · fin_cases x <;> decide
  · fin_cases x <;> decide

private lemma trFiltered_toFinset (j : ℕ) (removed : Finset (Fin 4)) :
    (trFiltered j removed).toFinset = Finset.univ \ removed := by
  ext x
  simp only [trFiltered, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
    Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · intro hx
    exact hx.2
  · intro hx
    exact ⟨trRow_mem j x, hx⟩

private lemma trFiltered_nodup (j : ℕ) (removed : Finset (Fin 4)) :
    (trFiltered j removed).Nodup := by
  unfold trFiltered
  exact List.Nodup.filter _ (trRow_nodup j)

private lemma trFiltered_length (j : ℕ) (removed : Finset (Fin 4)) :
    (trFiltered j removed).length = 4 - removed.card := by
  rw [← List.toFinset_card_of_nodup (trFiltered_nodup j removed),
    trFiltered_toFinset j removed]
  have hsub : removed ⊆ (Finset.univ : Finset (Fin 4)) := Finset.subset_univ removed
  rw [Finset.card_sdiff hsub]
  simp


private lemma trStep_false (j : ℕ) (rm : Finset (Fin 4)) (acc : List (Fin 4)) :
    trStep j rm acc false = (rm, acc ++ (trFiltered j rm).take 1) := rfl

private lemma trStep_true (j : ℕ) (rm : Finset (Fin 4)) (acc : List (Fin 4)) :
    trStep j rm acc true =
      (rm ∪ ((trFiltered j rm).take 1).toFinset, acc ++ (trFiltered j rm).take 2) := rfl

private lemma take_length_of_le {α : Type*} (l : List α) {n : ℕ} (hn : n ≤ l.length) :
    (l.take n).length = n := by
  rw [List.length_take]
  omega

private lemma card_union_take_one (j : ℕ) (rm : Finset (Fin 4)) (hrm : rm.card ≤ 2) :
    (rm ∪ ((trFiltered j rm).take 1).toFinset).card = rm.card + 1 := by
  have hlen : (trFiltered j rm).length = 4 - rm.card := trFiltered_length j rm
  have hnd : ((trFiltered j rm).take 1).Nodup :=
    List.Nodup.sublist (List.take_sublist 1 (trFiltered j rm)) (trFiltered_nodup j rm)
  have htlen : ((trFiltered j rm).take 1).length = 1 := by
    rw [List.length_take]; omega
  have hdisj : Disjoint rm ((trFiltered j rm).take 1).toFinset := by
    rw [Finset.disjoint_left]
    intro x hxrm hxtake
    rw [List.mem_toFinset] at hxtake
    have hxmem : x ∈ trFiltered j rm := List.mem_of_mem_take hxtake
    have hxnot : x ∉ rm := by
      have h' := hxmem
      simp [trFiltered] at h'
      exact h'.2
    exact hxnot hxrm
  rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hnd, htlen]

private def stepF : (Finset (Fin 4) × List (Fin 4)) → ℕ × Bool →
    Finset (Fin 4) × List (Fin 4) :=
  fun st jb => trStep jb.1 st.1 st.2 jb.2

private lemma foldl_zip_take_succ (bits : List Bool) {k : ℕ} (hk : k < bits.length) :
    List.foldl stepF (∅, []) ((List.range (k + 1)).zip (bits.take (k + 1))) =
      stepF (List.foldl stepF (∅, []) ((List.range k).zip (bits.take k))) (k, bits[k]) := by
  have htake : bits.take (k + 1) = bits.take k ++ [bits[k]] := by
    rw [List.take_succ, List.getElem?_eq_getElem hk]
    simp
  have hlen : (List.range k).length = (bits.take k).length := by
    rw [List.length_range, List.length_take]
    omega
  rw [List.range_succ, htake, List.zip_append hlen]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

private lemma trFWord_length_le_two (bits : List Bool)
    (hcount : (bits.filter id).length ≤ 2) :
    (trFWord bits).length = bits.length + 4 := by
  let T : ℕ → ℕ := fun k => ((bits.take k).filter id).length
  let G : ℕ → Finset (Fin 4) × List (Fin 4) := fun k =>
    List.foldl stepF (∅, []) ((List.range k).zip (bits.take k))
  have hT_le : ∀ k ≤ bits.length, T k ≤ (bits.filter id).length := by
    intro k hk
    have hs := List.take_sublist k bits
    have hle := hs.countP_le (p := fun b : Bool => b)
    simpa [T, List.countP_eq_length_filter] using hle
  have hT_succ : ∀ (k : ℕ) (hk : k < bits.length),
      T (k + 1) = T k + (if bits[k] = true then 1 else 0) := by
    intro k hk
    have htake : bits.take (k + 1) = bits.take k ++ [bits[k]] := by
      rw [List.take_succ, List.getElem?_eq_getElem hk]
      simp
    simp only [T, htake, List.filter_append, List.length_append, List.filter_cons,
      List.filter_nil]
    cases bits[k] <;> simp
  have hmain : ∀ k ≤ bits.length, (G k).2.length = k + T k ∧ (G k).1.card = T k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [G, T]
    | succ k ih =>
      intro hk
      have hklt : k < bits.length := by omega
      have hkle : k ≤ bits.length := by omega
      obtain ⟨ih1, ih2⟩ := ih hkle
      have hrec : G (k + 1) = stepF (G k) (k, bits[k]) := by
        simpa only [G] using foldl_zip_take_succ bits hklt
      have hTk2 : T k ≤ 2 := by
        have := hT_le k hkle
        omega
      have hTs := hT_succ k hklt
      have hlenf : (trFiltered k (G k).1).length = 4 - T k := by
        rw [trFiltered_length, ih2]
      by_cases hb : bits[k] = true
      · have hstep : stepF (G k) (k, bits[k]) =
            ((G k).1 ∪ ((trFiltered k (G k).1).take 1).toFinset,
             (G k).2 ++ (trFiltered k (G k).1).take 2) := by
          simp only [stepF, hb]
          rfl
        rw [hrec, hstep]
        dsimp only
        have hTnext : T (k + 1) = T k + 1 := by rw [hTs]; simp [hb]
        constructor
        · simp only [List.length_append]
          rw [take_length_of_le _ (by omega)]
          omega
        · have hcard2 : (G k).1.card ≤ 2 := by omega
          rw [card_union_take_one k (G k).1 hcard2]
          omega
      · have hbf : bits[k] = false := by
          cases h : bits[k] <;> simp_all
        have hstep : stepF (G k) (k, bits[k]) =
            ((G k).1, (G k).2 ++ (trFiltered k (G k).1).take 1) := by
          simp only [stepF, hbf]
          rfl
        rw [hrec, hstep]
        dsimp only
        have hTnext : T (k + 1) = T k := by rw [hTs]; simp [hbf]
        constructor
        · simp only [List.length_append]
          rw [take_length_of_le _ (by omega)]
          omega
        · omega
  have hfold_eq : G bits.length =
      List.foldl stepF (∅, []) ((List.range bits.length).zip bits) := by
    simp [G, List.take_length]
  have hfoldG : List.foldl (fun (st : Finset (Fin 4) × List (Fin 4)) (jb : ℕ × Bool) =>
      trStep jb.1 st.1 st.2 jb.2) (∅, []) ((List.range bits.length).zip bits) = G bits.length := by
    change List.foldl stepF (∅, []) ((List.range bits.length).zip bits) = G bits.length
    rw [hfold_eq]
  have hGlen := (hmain bits.length le_rfl).1
  have hGcard := (hmain bits.length le_rfl).2
  have hTi : T bits.length = (bits.filter id).length := by
    simp [T, List.take_length]
  have htrF : trFWord bits =
      (G bits.length).2 ++ (trFiltered bits.length (G bits.length).1).take
        (4 - (bits.filter (fun b => b)).length) := by
    unfold trFWord
    dsimp only
    rw [hfoldG]
  rw [htrF, List.length_append]
  have htlen : (trFiltered bits.length (G bits.length).1).length =
      4 - (bits.filter id).length := by
    rw [trFiltered_length, hGcard, hTi]
  have htake_len : ((trFiltered bits.length (G bits.length).1).take
      (4 - (bits.filter (fun b => b)).length)).length = 4 - (bits.filter id).length := by
    rw [List.length_take, htlen]
    have hid : (bits.filter (fun b : Bool => b)).length = (bits.filter id).length := rfl
    rw [hid]
    simp
  rw [htake_len, hGlen, hTi]
  omega


private lemma bits_mem_good (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (ha_par : (splitBlock0 p q K Q).val % 2 = 0)
    (hb_par : (splitBlock1 p q K Q).val % 2 = 1) :
    bits p q K Q ∈ trFGoodBits (DD p q K) := by
  have h := bits_good' (DD p q K) (splitBlock0 p q K Q).val (splitBlock1 p q K Q).val
    (splitBlock0 p q K Q).isLt (splitBlock1 p q K Q).isLt ha_par hb_par
  simpa [bits] using h

private lemma bits_count_le_two (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    ((bits p q K Q).filter id).length ≤ 2 := by
  have h := ofFn_bits_count_le_two (DD p q K)
    (splitBlock0 p q K Q).val (splitBlock1 p q K Q).val
  simpa [bits] using h

private lemma candWord_len_of_count (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hcount : ((bits p q K Q).filter id).length ≤ 2) :
    (candWord p q K Q).length = DD p q K + 4 := by
  unfold candWord
  rw [trFWord_length_le_two _ hcount]
  simp [bits]

private lemma wordIdx_get_of_bits_good (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hbits : bits p q K Q ∈ trFGoodBits (DD p q K)) :
    tableRedWord p q K (wordIdx p q K Q) = candWord p q K Q := by
  have hmem : candWord p q K Q ∈ trFWords (DD p q K) := by
    simp only [candWord, trFWords]
    exact List.mem_map.mpr ⟨bits p q K Q, hbits, rfl⟩
  have hex : ∃ j : Fin (trFWords (DD p q K)).length,
      (trFWords (DD p q K)).get j = candWord p q K Q :=
    List.mem_iff_get.mp hmem
  have hw : wordIdx p q K Q = hex.choose := by
    unfold wordIdx
    exact dif_pos hex
  rw [hw]
  have hspec := hex.choose_spec
  simpa [tableRedWord, DD] using hspec

theorem surj_block (p q K : ℕ) (_hK : K ≤ p + q) (_hpos : 0 < p + q + K)
    (Q : CartanQuadrupleData (NN p q K))
    (_hQ : tableRedQuadrupleValid p q K Q)
    (hA : SurjStructure p q K Q) :
    SurjBlock p q K Q := by
  have hcard := hA.card_inter
  have hex0 : ∃ t : Fin (DD p q K + 2), t.val % 2 = 0 ∧
      blockStart p q K Q t ≤ firstSplit p q K Q ∧
      firstSplit p q K Q ≤ blockEnd p q K Q t :=
    exists_even_block_of_mem_U p q K Q hcard hA.mem_U hA.first_mem
  have hex1 : ∃ t : Fin (DD p q K + 2), t.val % 2 = 1 ∧
      blockStart p q K Q t ≤ secondSplit p q K Q ∧
      secondSplit p q K Q ≤ blockEnd p q K Q t :=
    exists_odd_block_of_mem_V p q K Q hcard hA.mem_V hA.second_mem
  have hs0 : splitBlock0 p q K Q = hex0.choose := by
    unfold splitBlock0
    exact dif_pos hex0
  have hs1 : splitBlock1 p q K Q = hex1.choose := by
    unfold splitBlock1
    exact dif_pos hex1
  have hpar0 : (splitBlock0 p q K Q).val % 2 = 0 := by
    rw [hs0]
    exact hex0.choose_spec.1
  have hpar1 : (splitBlock1 p q K Q).val % 2 = 1 := by
    rw [hs1]
    exact hex1.choose_spec.1
  have hmem0 : blockStart p q K Q (splitBlock0 p q K Q) ≤ firstSplit p q K Q ∧
      firstSplit p q K Q ≤ blockEnd p q K Q (splitBlock0 p q K Q) := by
    rw [hs0]
    exact hex0.choose_spec.2
  have hmem1 : blockStart p q K Q (splitBlock1 p q K Q) ≤ secondSplit p q K Q ∧
      secondSplit p q K Q ≤ blockEnd p q K Q (splitBlock1 p q K Q) := by
    rw [hs1]
    exact hex1.choose_spec.2
  have hbitsgood := bits_mem_good p q K Q hpar0 hpar1
  have hcount := bits_count_le_two p q K Q
  exact
    { s0_par := hpar0
      s1_par := hpar1
      s0_mem := hmem0
      s1_mem := hmem1
      bits_good := hbitsgood
      wordIdx_get := wordIdx_get_of_bits_good p q K Q hbitsgood
      candWord_len := candWord_len_of_count p q K Q hcount }


end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjBlockPart
