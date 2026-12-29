import HopfInvariantOne.Impl.SteenrodSquares.Adem.SurjEvalCut

/-!
# Evaluation of the Surjection Operad on Simplicial Cochains

Re-exports `SurjEvalBase` and `SurjEvalCut`, completes the bijection
`ValidCutTriple ↔ ValidCompCut` (`cutToTriple_triple`, `triple_cutToTriple`),
characterizes `IsRegularPair`, and proves the main composition theorem `surjEval_surjComp22`.
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Adem

open scoped BigOperators
open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares

attribute [local instance] Classical.propDecidable

/-! ### Part 5b: Bijection round-trips `cutToTriple_triple` and `triple_cutToTriple` -/

lemma cutToTriple_triple {r s t m : ℕ} (T : ValidCutTriple r s t m) :
    cutToTriple (triple_valid T) = T := by
  cases T with | mk u v w hu hv hw hv_mem hw_mem =>
  let T : ValidCutTriple r s t m := ⟨u, v, w, hu, hv, hw, hv_mem, hw_mem⟩
  change cutToTriple (triple_valid T) = T
  have h1 : (cutToTriple (triple_valid T)).u = u := by
    funext i
    dsimp [cutToTriple, cutToTripleU]
    refine (tripleCut_at_blockStart T (i.1 + 1) (by omega) _).trans ?_
    unfold blockBound
    rw [dif_neg (by omega), dif_pos (by omega)]
    rfl
  have h2 : (cutToTriple (triple_valid T)).v = v := by
    funext i
    dsimp [cutToTriple, cutToTripleV]
    let k := blockOfIdx (tripleFA T) i
    have hb : splitLo (tripleFA T) k ≤ i.1 ∧ i.1 < splitHi (tripleFA T) k :=
      blockOfIdx_bounds (tripleFA_mono T) i
    have hd : i.1 - splitLo (tripleFA T) k + 1 <
        blockLen r s t (tripleFA T) (tripleFB T) ⟨2 * k.1, by have := k.2; omega⟩ := by
      dsimp [blockLen]; rw [dif_pos (by omega)]
      have hk_eq : (⟨2 * k.1 / 2, by have := k.2; omega⟩ : Fin ((r + 1) / 2 + 1)) = k := Fin.ext (by dsimp; omega)
      rw [hk_eq]; omega
    refine (tripleCut_at_block T ⟨2 * k.1, by have := k.2; omega⟩ (i.1 - splitLo (tripleFA T) k + 1) hd _).trans ?_
    unfold tripleBlockCuts
    simp only [List.getElem_cons_succ, show 2 * k.1 % 2 = 0 by omega, ↓reduceDIte, List.getElem_ofFn]
    have hk_eq : (⟨2 * k.1 / 2, by have := k.2; omega⟩ : Fin ((r + 1) / 2 + 1)) = k := Fin.ext (by dsimp; omega)
    exact congrArg v (Fin.ext (by dsimp only; rw [hk_eq]; omega))
  have h3 : (cutToTriple (triple_valid T)).w = w := by
    funext j
    dsimp [cutToTriple, cutToTripleW]
    let k := blockOfIdx (tripleFB T) j
    have hb : splitLo (tripleFB T) k ≤ j.1 ∧ j.1 < splitHi (tripleFB T) k :=
      blockOfIdx_bounds (tripleFB_mono T) j
    have hd : j.1 - splitLo (tripleFB T) k + 1 <
        blockLen r s t (tripleFA T) (tripleFB T) ⟨2 * k.1 + 1, by have := k.2; omega⟩ := by
      dsimp [blockLen]; rw [dif_neg (by omega)]
      have hk_eq : (⟨(2 * k.1 + 1) / 2, by have := k.2; omega⟩ : Fin (r / 2 + 1)) = k := Fin.ext (by dsimp; omega)
      rw [hk_eq]; omega
    refine (tripleCut_at_block T ⟨2 * k.1 + 1, by have := k.2; omega⟩ (j.1 - splitLo (tripleFB T) k + 1) hd _).trans ?_
    unfold tripleBlockCuts
    simp only [List.getElem_cons_succ, show ¬ (2 * k.1 + 1) % 2 = 0 by omega, ↓reduceDIte, List.getElem_ofFn]
    have hk_eq : (⟨(2 * k.1 + 1) / 2, by have := k.2; omega⟩ : Fin (r / 2 + 1)) = k := Fin.ext (by dsimp; omega)
    exact congrArg w (Fin.ext (by dsimp only; rw [hk_eq]; omega))
  cases hT' : cutToTriple (triple_valid T) with | mk u' v' w' _ _ _ _ _ =>
  rw [hT'] at h1 h2 h3
  dsimp at h1 h2 h3
  subst h1 h2 h3
  rfl

private lemma tripleFA_cutToTriple {r s t m : ℕ}
    {fA : Fin ((r + 1) / 2) → Fin (s + 2)}
    {fB : Fin (r / 2) → Fin (t + 2)}
    {cut : Fin (r + s + t + 5) → Fin (m + 1)}
    (h : ValidCompCut r s t m fA fB cut) :
    tripleFA (cutToTriple h) = fA := by
  let T := cutToTriple h
  have hfA := h.1
  have hmono := h.2.2.1
  have hFA : tripleFA T = fA := by
    funext k
    apply Fin.ext
    have hfilt : (Finset.univ.filter fun i : Fin (s + 1) => T.v i ≤ T.u ⟨2 * k.1, by omega⟩) =
        Finset.univ.filter fun i : Fin (s + 1) => i.1 < (fA k).1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      let kb := blockOfIdx fA i
      have hb := blockOfIdx_bounds hfA i
      constructor
      · intro hle
        by_contra hge
        push_neg at hge
        have hkb_gt : k.1 < kb.1 := by
          have hsub : Finset.univ.filter (fun c : Fin ((r + 1) / 2) => c.1 ≤ k.1) ⊆
              Finset.univ.filter (fun c : Fin ((r + 1) / 2) => (fA c).1 ≤ i.1) := by
            intro c hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
            have h1 : (fA c).1 ≤ (fA k).1 := hfA hc
            omega
          have hcard : (Finset.univ.filter fun c : Fin ((r + 1) / 2) => c.1 ≤ k.1).card = k.1 + 1 := by
            trans (Finset.range (k.1 + 1)).card
            · refine Finset.card_bij (fun c _ => c.1)
                (fun c hc => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hc).2))
                (fun _ _ _ _ h => Fin.ext h)
                (fun x hx => ⟨⟨x, by have := Finset.mem_range.mp hx; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)⟩, rfl⟩)
            · exact Finset.card_range (k.1 + 1)
          have := Finset.card_le_card hsub
          dsimp [kb, blockOfIdx]; omega
        have hu_lt : T.u ⟨2 * k.1, by omega⟩ < T.u ⟨2 * kb.1 - 1, by omega⟩ :=
          T.hu (by show 2 * k.1 < 2 * kb.1 - 1; omega)
        have hu_le : T.u ⟨2 * kb.1 - 1, by omega⟩ ≤ T.v i := hmono (by
          show blockStart r s t fA fB (2 * kb.1 - 1 + 1) ≤
            blockStart r s t fA fB (2 * kb.1) + (i.1 - splitLo fA kb + 1)
          rw [show 2 * kb.1 - 1 + 1 = 2 * kb.1 by omega]; omega)
        exact not_lt_of_ge hle (lt_of_lt_of_le hu_lt hu_le)
      · intro hlt
        have hkb_le : kb.1 ≤ k.1 := by
          have hsub : Finset.univ.filter (fun c : Fin ((r + 1) / 2) => (fA c).1 ≤ i.1) ⊆
              Finset.univ.filter (fun c : Fin ((r + 1) / 2) => c.1 < k.1) := by
            intro c hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
            by_contra hge
            have : (fA k).1 ≤ (fA c).1 := hfA (by show k.1 ≤ c.1; omega)
            omega
          have hcard : (Finset.univ.filter fun c : Fin ((r + 1) / 2) => c.1 < k.1).card = k.1 := by
            trans (Finset.range k.1).card
            · refine Finset.card_bij (fun c _ => c.1)
                (fun c hc => Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
                (fun _ _ _ _ h => Fin.ext h)
                (fun x hx => ⟨⟨x, by have := Finset.mem_range.mp hx; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
            · exact Finset.card_range k.1
          have := (Finset.card_le_card hsub).trans_eq hcard
          exact this
        have hv_le : T.v i ≤ T.u ⟨2 * kb.1, by omega⟩ := hmono (by
          show blockStart r s t fA fB (2 * kb.1) + (i.1 - splitLo fA kb + 1) ≤
            blockStart r s t fA fB (2 * kb.1 + 1)
          rw [blockStart_succ r s t fA fB ⟨2 * kb.1, by omega⟩]
          dsimp [blockLen]; rw [dif_pos (by omega)]
          have hk_eq : (⟨2 * kb.1 / 2, by omega⟩ : Fin ((r + 1) / 2 + 1)) = kb := Fin.ext (by dsimp; omega)
          have hb' : splitLo fA kb ≤ i.1 ∧ i.1 < splitHi fA kb := hb
          rw [hk_eq]; omega)
        exact hv_le.trans (T.hu.monotone (by show 2 * kb.1 ≤ 2 * k.1; omega))
    unfold tripleFA; dsimp only; rw [hfilt]
    trans (Finset.range (fA k).1).card
    · refine Finset.card_bij (fun i _ => i.1)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun x hx => ⟨⟨x, by have := Finset.mem_range.mp hx; have := (fA k).2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
    · exact Finset.card_range (fA k).1
  exact hFA

private lemma tripleFB_cutToTriple {r s t m : ℕ}
    {fA : Fin ((r + 1) / 2) → Fin (s + 2)}
    {fB : Fin (r / 2) → Fin (t + 2)}
    {cut : Fin (r + s + t + 5) → Fin (m + 1)}
    (h : ValidCompCut r s t m fA fB cut) :
    tripleFB (cutToTriple h) = fB := by
  let T := cutToTriple h
  have hfB := h.2.1
  have hmono := h.2.2.1
  have hFB : tripleFB T = fB := by
    funext k
    apply Fin.ext
    have hfilt : (Finset.univ.filter fun j : Fin (t + 1) => T.w j ≤ T.u ⟨2 * k.1 + 1, by omega⟩) =
        Finset.univ.filter fun j : Fin (t + 1) => j.1 < (fB k).1 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      let kb := blockOfIdx fB j
      have hb := blockOfIdx_bounds hfB j
      constructor
      · intro hle
        by_contra hge
        push_neg at hge
        have hkb_gt : k.1 < kb.1 := by
          have hsub : Finset.univ.filter (fun c : Fin (r / 2) => c.1 ≤ k.1) ⊆
              Finset.univ.filter (fun c : Fin (r / 2) => (fB c).1 ≤ j.1) := by
            intro c hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
            have h1 : (fB c).1 ≤ (fB k).1 := hfB hc
            omega
          have hcard : (Finset.univ.filter fun c : Fin (r / 2) => c.1 ≤ k.1).card = k.1 + 1 := by
            trans (Finset.range (k.1 + 1)).card
            · refine Finset.card_bij (fun c _ => c.1)
                (fun c hc => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hc).2))
                (fun _ _ _ _ h => Fin.ext h)
                (fun x hx => ⟨⟨x, by have := Finset.mem_range.mp hx; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)⟩, rfl⟩)
            · exact Finset.card_range (k.1 + 1)
          have := Finset.card_le_card hsub
          dsimp [kb, blockOfIdx]; omega
        have hu_lt : T.u ⟨2 * k.1 + 1, by omega⟩ < T.u ⟨2 * kb.1, by omega⟩ :=
          T.hu (by show 2 * k.1 + 1 < 2 * kb.1; omega)
        have hu_le : T.u ⟨2 * kb.1, by omega⟩ ≤ T.w j := hmono (by
          show blockStart r s t fA fB (2 * kb.1 + 1) ≤
            blockStart r s t fA fB (2 * kb.1 + 1) + (j.1 - splitLo fB kb + 1)
          omega)
        exact not_lt_of_ge hle (lt_of_lt_of_le hu_lt hu_le)
      · intro hlt
        have hkb_le : kb.1 ≤ k.1 := by
          have hsub : Finset.univ.filter (fun c : Fin (r / 2) => (fB c).1 ≤ j.1) ⊆
              Finset.univ.filter (fun c : Fin (r / 2) => c.1 < k.1) := by
            intro c hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
            by_contra hge
            have : (fB k).1 ≤ (fB c).1 := hfB (by show k.1 ≤ c.1; omega)
            omega
          have hcard : (Finset.univ.filter fun c : Fin (r / 2) => c.1 < k.1).card = k.1 := by
            trans (Finset.range k.1).card
            · refine Finset.card_bij (fun c _ => c.1)
                (fun c hc => Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
                (fun _ _ _ _ h => Fin.ext h)
                (fun x hx => ⟨⟨x, by have := Finset.mem_range.mp hx; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
            · exact Finset.card_range k.1
          have := (Finset.card_le_card hsub).trans_eq hcard
          exact this
        have hw_le : T.w j ≤ T.u ⟨2 * kb.1 + 1, by omega⟩ := hmono (by
          show blockStart r s t fA fB (2 * kb.1 + 1) + (j.1 - splitLo fB kb + 1) ≤
            blockStart r s t fA fB (2 * kb.1 + 2)
          rw [blockStart_succ r s t fA fB ⟨2 * kb.1 + 1, by omega⟩]
          dsimp [blockLen]; rw [dif_neg (by omega)]
          have hk_eq : (⟨(2 * kb.1 + 1) / 2, by omega⟩ : Fin (r / 2 + 1)) = kb := Fin.ext (by dsimp; omega)
          have hb' : splitLo fB kb ≤ j.1 ∧ j.1 < splitHi fB kb := hb
          rw [hk_eq]; omega)
        exact hw_le.trans (T.hu.monotone (by show 2 * kb.1 + 1 ≤ 2 * k.1 + 1; omega))
    unfold tripleFB; dsimp only; rw [hfilt]
    trans (Finset.range (fB k).1).card
    · refine Finset.card_bij (fun j _ => j.1)
        (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun x hx => ⟨⟨x, by have := Finset.mem_range.mp hx; have := (fB k).2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
    · exact Finset.card_range (fB k).1
  exact hFB

private lemma blockOfIdx_eq_of_bounds {n m : ℕ} {f : Fin n → Fin (m + 2)} (hf : Monotone f)
    (i : Fin (m + 1)) (k : Fin (n + 1)) (hlo : splitLo f k ≤ i.1) (hhi : i.1 < splitHi f k) :
    blockOfIdx f i = k := by
  have hb_i := blockOfIdx_bounds hf i
  apply Fin.ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : splitHi f (blockOfIdx f i) ≤ splitLo f k := by
      unfold splitHi splitLo
      rw [dif_neg (by omega), dif_neg (by omega)]
      exact hf (by show (blockOfIdx f i).1 ≤ k.1 - 1; omega)
    omega
  · have hle : splitHi f k ≤ splitLo f (blockOfIdx f i) := by
      unfold splitHi splitLo
      rw [dif_neg (by omega), dif_neg (by omega)]
      exact hf (by show k.1 ≤ (blockOfIdx f i).1 - 1; omega)
    omega

private lemma tripleCut_cutToTriple {r s t m : ℕ}
    {fA : Fin ((r + 1) / 2) → Fin (s + 2)}
    {fB : Fin (r / 2) → Fin (t + 2)}
    {cut : Fin (r + s + t + 5) → Fin (m + 1)}
    (h : ValidCompCut r s t m fA fB cut)
    (hFA : tripleFA (cutToTriple h) = fA)
    (hFB : tripleFB (cutToTriple h) = fB) :
    tripleCut (cutToTriple h) = cut := by
  let T := cutToTriple h
  have hfA := h.1
  have hfB := h.2.1
  have h0 := h.2.2.2.1
  have hlast := h.2.2.2.2.1
  funext x
  by_cases hxlast : x.1 = r + s + t + 4
  · have hxeq : x = ⟨r + s + t + 4, Nat.lt_succ_self _⟩ := Fin.ext hxlast
    rw [hxeq, hlast]
    exact (triple_valid T).2.2.2.2.1
  · have hxlt : x.1 < r + s + t + 4 := by have := x.2; omega
    rcases exists_block_offset r s t hfA hfB x.1 hxlt with ⟨b, d, hd, hxeq⟩
    have hxeq' : x = ⟨blockStart r s t (tripleFA T) (tripleFB T) b.1 + d, by rw [hFA, hFB, ← hxeq]; exact x.2⟩ := by
      apply Fin.ext; dsimp; rw [hFA, hFB, hxeq]
    refine (congrArg (tripleCut T) hxeq').trans
      ((tripleCut_at_block T b d (by rw [hFA, hFB]; exact hd) _).trans ?_)
    unfold tripleBlockCuts
    cases d with
    | zero =>
      simp only [List.getElem_cons_zero]
      unfold blockBound
      split_ifs with hb0 hblt
      · exact h0.symm.trans (congrArg cut (Fin.ext (by rw [hxeq, hb0, blockStart_zero])))
      · dsimp [T, cutToTriple, cutToTripleU]
        exact congrArg cut (Fin.ext (by show blockStart r s t fA fB (b.1 - 1 + 1) = x.1; rw [hxeq, add_zero, show b.1 - 1 + 1 = b.1 by omega]))
      · omega
    | succ d' =>
      simp only [List.getElem_cons_succ]
      split_ifs with he
      · simp only [List.getElem_ofFn]
        dsimp [T, cutToTriple, cutToTripleV]
        let k : Fin ((r + 1) / 2 + 1) := ⟨b.1 / 2, by have := b.2; omega⟩
        have hspA : splitLo (tripleFA T) k = splitLo fA k :=
          congrArg (fun f => splitLo f k) hFA
        have hbl : blockLen r s t fA fB b = splitHi fA k - splitLo fA k + 1 := by
          unfold blockLen; rw [dif_pos he]
        have hi_lt : splitLo (tripleFA T) k + d' < s + 1 := by
          have := splitHi_lt (Nat.succ_pos _) fA k; omega
        let i : Fin (s + 1) := ⟨splitLo (tripleFA T) k + d', hi_lt⟩
        have hkb : blockOfIdx fA i = k :=
          blockOfIdx_eq_of_bounds hfA i k
            (by show splitLo fA k ≤ splitLo (tripleFA T) k + d'; omega)
            (by show splitLo (tripleFA T) k + d' < splitHi fA k; omega)
        exact congrArg cut (Fin.ext (by
          show blockStart r s t fA fB (2 * (blockOfIdx fA i).1) +
            (i.1 - splitLo fA (blockOfIdx fA i) + 1) = x.1
          rw [hkb, hxeq, show 2 * k.1 = b.1 by dsimp [k]; omega]
          show blockStart r s t fA fB b.1 + (splitLo (tripleFA T) k + d' - splitLo fA k + 1) =
            blockStart r s t fA fB b.1 + (d' + 1)
          omega))
      · simp only [List.getElem_ofFn]
        dsimp [T, cutToTriple, cutToTripleW]
        let k : Fin (r / 2 + 1) := ⟨b.1 / 2, by have := b.2; omega⟩
        have hspB : splitLo (tripleFB T) k = splitLo fB k :=
          congrArg (fun f => splitLo f k) hFB
        have hbl : blockLen r s t fA fB b = splitHi fB k - splitLo fB k + 1 := by
          unfold blockLen; rw [dif_neg he]
        have hj_lt : splitLo (tripleFB T) k + d' < t + 1 := by
          have := splitHi_lt (Nat.succ_pos _) fB k; omega
        let j : Fin (t + 1) := ⟨splitLo (tripleFB T) k + d', hj_lt⟩
        have hkb : blockOfIdx fB j = k :=
          blockOfIdx_eq_of_bounds hfB j k
            (by show splitLo fB k ≤ splitLo (tripleFB T) k + d'; omega)
            (by show splitLo (tripleFB T) k + d' < splitHi fB k; omega)
        exact congrArg cut (Fin.ext (by
          show blockStart r s t fA fB (2 * (blockOfIdx fB j).1 + 1) +
            (j.1 - splitLo fB (blockOfIdx fB j) + 1) = x.1
          rw [hkb, hxeq, show 2 * k.1 + 1 = b.1 by dsimp [k]; omega]
          show blockStart r s t fA fB b.1 + (splitLo (tripleFB T) k + d' - splitLo fB k + 1) =
            blockStart r s t fA fB b.1 + (d' + 1)
          omega))

lemma triple_cutToTriple {r s t m : ℕ}
    {fA : Fin ((r + 1) / 2) → Fin (s + 2)}
    {fB : Fin (r / 2) → Fin (t + 2)}
    {cut : Fin (r + s + t + 5) → Fin (m + 1)}
    (h : ValidCompCut r s t m fA fB cut) :
    tripleFA (cutToTriple h) = fA ∧
    tripleFB (cutToTriple h) = fB ∧
    tripleCut (cutToTriple h) = cut :=
  ⟨tripleFA_cutToTriple h, tripleFB_cutToTriple h,
   tripleCut_cutToTriple h (tripleFA_cutToTriple h) (tripleFB_cutToTriple h)⟩

/-! ### Part 6: Bijection `ValidCutTriple ↔ RegularQuadruple` and `surjEval_surjComp22` -/

lemma mem_cupIFirstSet_of_mem_range' {i n : ℕ} {s : Fin (i + 1) → Fin (n + 1)}
    (hs : StrictMono s) (k : Fin (i + 1)) : s k ∈ cupIFirstSet i n s := by
  rw [mem_cupIFirstSet_iff_blockBound]
  by_cases he : k.1 % 2 = 0
  · refine ⟨⟨k.1 / 2, by have := k.2; omega⟩, ?_, ?_⟩
    · dsimp only; unfold blockBound
      by_cases h0 : 2 * (k.1 / 2) = 0
      · rw [dif_pos h0]; exact Fin.zero_le _
      · rw [dif_neg h0, dif_pos (by have := k.2; omega)]
        exact hs.monotone (Fin.mk_le_mk.mpr (by omega))
    · dsimp only; unfold blockBound
      rw [dif_neg (by omega), dif_pos (by have := k.2; omega)]
      exact hs.monotone (Fin.mk_le_mk.mpr (by omega))
  · refine ⟨⟨k.1 / 2 + 1, by have := k.2; omega⟩, ?_, ?_⟩
    · dsimp only; unfold blockBound
      rw [dif_neg (by omega), dif_pos (by have := k.2; omega)]
      exact hs.monotone (Fin.mk_le_mk.mpr (by omega))
    · dsimp only; unfold blockBound
      by_cases hlt : 2 * (k.1 / 2 + 1) + 1 ≤ i + 1
      · rw [dif_neg (by omega), dif_pos hlt]
        exact hs.monotone (Fin.mk_le_mk.mpr (by omega))
      · rw [dif_neg (by omega), dif_neg hlt]; exact Fin.le_last _

lemma mem_cupISecondSet_of_mem_range' {i n : ℕ} {s : Fin (i + 1) → Fin (n + 1)}
    (hs : StrictMono s) (k : Fin (i + 1)) : s k ∈ cupISecondSet i n s := by
  rw [mem_cupISecondSet_iff_blockBound]
  refine ⟨⟨k.1 / 2, by have := k.2; omega⟩, ?_, ?_⟩
  · dsimp only; unfold blockBound
    rw [dif_neg (by omega), dif_pos (by have := k.2; omega)]
    exact hs.monotone (Fin.mk_le_mk.mpr (by omega))
  · unfold blockBound
    by_cases hlt : 2 * (k.1 / 2) + 2 ≤ i + 1
    · rw [dif_neg (by omega), dif_pos hlt]
      exact hs.monotone (by show k.1 ≤ 2 * (k.1 / 2) + 2 - 1; omega)
    · rw [dif_neg (by omega), dif_neg hlt]; exact Fin.le_last _

lemma cupIFirstSet_inter_secondSet' {i n : ℕ} {s : Fin (i + 1) → Fin (n + 1)}
    (hs : StrictMono s) :
    cupIFirstSet i n s ∩ cupISecondSet i n s = Finset.univ.image s := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
  rw [mem_cupIFirstSet_iff_blockBound, mem_cupISecondSet_iff_blockBound]
  constructor
  · rintro ⟨⟨k1, h1l, h1r⟩, ⟨k2, h2l, h2r⟩⟩
    by_cases hlt : k1.1 ≤ k2.1
    · have hle : blockBound s (2 * k1.1 + 1) ≤ blockBound s (2 * k2.1 + 1) :=
        blockBound_mono hs (by omega)
      have heq : x = blockBound s (2 * k1.1 + 1) := le_antisymm h1r (hle.trans h2l)
      have h1lt : 2 * k1.1 + 1 ≤ i + 1 := by omega
      unfold blockBound at heq
      rw [dif_neg (by omega), dif_pos h1lt] at heq
      exact ⟨⟨2 * k1.1, by omega⟩, heq.symm⟩
    · have hle : blockBound s (2 * k2.1 + 2) ≤ blockBound s (2 * k1.1) :=
        blockBound_mono hs (by omega)
      have heq : x = blockBound s (2 * k2.1 + 2) := le_antisymm h2r (hle.trans h1l)
      have h2lt : 2 * k2.1 + 2 ≤ i + 1 := by omega
      unfold blockBound at heq
      rw [dif_neg (by omega), dif_pos h2lt] at heq
      exact ⟨⟨2 * k2.1 + 1, by omega⟩, heq.symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(mem_cupIFirstSet_iff_blockBound _).mp (mem_cupIFirstSet_of_mem_range' hs k),
           (mem_cupISecondSet_iff_blockBound _).mp (mem_cupISecondSet_of_mem_range' hs k)⟩

lemma cupIFirstSet_union_secondSet' {i n : ℕ} {s : Fin (i + 1) → Fin (n + 1)}
    (hs : StrictMono s) :
    cupIFirstSet i n s ∪ cupISecondSet i n s = Finset.univ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  rw [mem_cupIFirstSet_iff_blockBound, mem_cupISecondSet_iff_blockBound]
  let c := (Finset.univ.filter fun k : Fin (i + 1) => s k ≤ x).card
  have hlo : blockBound s c ≤ x := by
    unfold blockBound
    by_cases h0 : c = 0
    · rw [dif_pos h0]; exact Fin.zero_le x
    · have hc_le : c ≤ i + 1 := by
        have := Finset.card_le_univ (Finset.univ.filter fun k : Fin (i + 1) => s k ≤ x)
        rwa [Fintype.card_fin] at this
      rw [dif_neg h0, dif_pos hc_le]
      exact (card_filter_le_of_strictMono hs x ⟨c - 1, by omega⟩).mp (by dsimp; omega)
  have hhi : x ≤ blockBound s (c + 1) := by
    unfold blockBound
    by_cases hlt : c + 1 ≤ i + 1
    · rw [dif_neg (by omega), dif_pos hlt]
      by_contra hgt
      push_neg at hgt
      have := (card_filter_le_of_strictMono hs x ⟨c, by omega⟩).mpr (le_of_lt hgt)
      dsimp at this; omega
    · rw [dif_neg (by omega), dif_neg hlt]; exact Fin.le_last x
  have hc_le : c ≤ i + 1 := by
    have := Finset.card_le_univ (Finset.univ.filter fun k : Fin (i + 1) => s k ≤ x)
    rwa [Fintype.card_fin] at this
  by_cases he : c % 2 = 0
  · left
    refine ⟨⟨c / 2, by omega⟩, ?_, ?_⟩
    · simpa [show 2 * (c / 2) = c by omega] using hlo
    · simpa [show 2 * (c / 2) + 1 = c + 1 by omega] using hhi
  · right
    refine ⟨⟨c / 2, by omega⟩, ?_, ?_⟩
    · simpa [show 2 * (c / 2) + 1 = c by omega] using hlo
    · simpa [show 2 * (c / 2) + 2 = c + 1 by omega] using hhi

private lemma mem_cupIFirstSet_iff_even_rank' {i n : ℕ} {s : Fin (i + 1) → Fin (n + 1)}
    (hs : StrictMono s) {x : Fin (n + 1)} (hx : x ∉ Finset.univ.image s) :
    x ∈ cupIFirstSet i n s ↔ Even (((Finset.univ.image s).filter (· < x)).card) := by
  have hrank : ((Finset.univ.image s).filter (· < x)).card =
      (Finset.univ.filter fun k : Fin (i + 1) => s k ≤ x).card := by
    symm
    refine Finset.card_bij (fun k _ => s k) ?_ (fun _ _ _ _ h => hs.injective h) ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hk ⊢
      refine ⟨⟨k, rfl⟩, lt_of_le_of_ne hk fun heq => hx (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, heq⟩)⟩
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hy
      rcases hy.1 with ⟨k, rfl⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hy.2⟩, rfl⟩
  rw [hrank, mem_cupIFirstSet_iff_blockBound]
  let c := (Finset.univ.filter fun k : Fin (i + 1) => s k ≤ x).card
  have hc_le : c ≤ i + 1 := by
    have := Finset.card_le_univ (Finset.univ.filter fun k : Fin (i + 1) => s k ≤ x)
    rwa [Fintype.card_fin] at this
  constructor
  · rintro ⟨k, h1, h2⟩
    have hc_eq : c = 2 * k.1 := by
      have hge : 2 * k.1 ≤ c := by
        by_cases hk0 : k.1 = 0
        · omega
        · have hle : s ⟨2 * k.1 - 1, by omega⟩ ≤ x := by
            unfold blockBound at h1
            rw [dif_neg (by omega), dif_pos (by omega)] at h1; exact h1
          have := (card_filter_le_of_strictMono hs x ⟨2 * k.1 - 1, by omega⟩).mpr hle
          dsimp at this; omega
      have hle : c ≤ 2 * k.1 := by
        by_contra hgt
        push_neg at hgt
        have hlt_i : 2 * k.1 < i + 1 := by omega
        have hle1 : s ⟨2 * k.1, hlt_i⟩ ≤ x :=
          (card_filter_le_of_strictMono hs x ⟨2 * k.1, hlt_i⟩).mp hgt
        have hle2 : x ≤ s ⟨2 * k.1, hlt_i⟩ := by
          unfold blockBound at h2
          rw [dif_neg (by omega), dif_pos (by omega)] at h2
          simpa using h2
        exact hx (Finset.mem_image.mpr ⟨⟨2 * k.1, hlt_i⟩, Finset.mem_univ _, le_antisymm hle1 hle2⟩)
      omega
    exact ⟨k.1, by omega⟩
  · rintro ⟨k, hk⟩
    have hk_lt : k < (i + 1) / 2 + 1 := by omega
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · unfold blockBound
      by_cases h0 : 2 * k = 0
      · rw [dif_pos h0]; exact Fin.zero_le x
      · rw [dif_neg h0, dif_pos (by omega)]
        exact (card_filter_le_of_strictMono hs x ⟨2 * k - 1, by omega⟩).mp (by dsimp; omega)
    · unfold blockBound
      by_cases hlt : 2 * k + 1 ≤ i + 1
      · rw [dif_neg (by omega), dif_pos hlt]
        by_contra hgt
        push_neg at hgt
        have := (card_filter_le_of_strictMono hs x ⟨2 * k, by omega⟩).mpr (le_of_lt hgt)
        dsimp at this; omega
      · rw [dif_neg (by omega), dif_neg hlt]; exact Fin.le_last x

/-- Characterization of `IsRegularPair i W A B` inside any face `W ⊆ Fin (m + 1)`. -/
lemma isRegularPair_iff_exists_strictMono {i m : ℕ} (W A B : Finset (Fin (m + 1))) :
    IsRegularPair i W A B ↔
      ∃ s : Fin (i + 1) → Fin (m + 1), StrictMono s ∧
        (∀ k, s k ∈ W) ∧
        A = W ∩ cupIFirstSet i m s ∧
        B = W ∩ cupISecondSet i m s := by
  constructor
  · rintro ⟨hU, hI, halt⟩
    let s : Fin (i + 1) → Fin (m + 1) := (A ∩ B).orderEmbOfFin hI
    have hs : StrictMono s := (A ∩ B).orderEmbOfFin hI |>.strictMono
    have himg : Finset.univ.image s = A ∩ B := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩; exact Finset.orderEmbOfFin_mem (A ∩ B) hI k
      · intro hx
        have hr : x ∈ Set.range ((A ∩ B).orderEmbOfFin hI) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        rcases hr with ⟨k, rfl⟩; exact ⟨k, rfl⟩
    refine ⟨s, hs, fun k => hU ▸ Finset.mem_union_left B (Finset.mem_inter.mp (Finset.orderEmbOfFin_mem (A ∩ B) hI k)).1, ?_, ?_⟩
    · ext x
      simp only [Finset.mem_inter]
      by_cases hxI : x ∈ A ∩ B
      · have hxW : x ∈ W := hU ▸ Finset.mem_union_left B (Finset.mem_inter.mp hxI).1
        have hxF : x ∈ cupIFirstSet i m s := by
          rw [← himg] at hxI
          rcases Finset.mem_image.mp hxI with ⟨k, _, rfl⟩
          exact mem_cupIFirstSet_of_mem_range' hs k
        simp [hxW, hxF, (Finset.mem_inter.mp hxI).1]
      · by_cases hxW : x ∈ W
        · have hximg : x ∉ Finset.univ.image s := by rwa [himg]
          rw [mem_cupIFirstSet_iff_even_rank' hs hximg, himg]
          simpa [hxW] using halt x hxW hxI
        · have hxA : x ∉ A := fun h => hxW (hU ▸ Finset.mem_union_left B h)
          simp [hxA, hxW]
    · ext x
      simp only [Finset.mem_inter]
      by_cases hxI : x ∈ A ∩ B
      · have hxW : x ∈ W := hU ▸ Finset.mem_union_left B (Finset.mem_inter.mp hxI).1
        have hxS : x ∈ cupISecondSet i m s := by
          rw [← himg] at hxI
          rcases Finset.mem_image.mp hxI with ⟨k, _, rfl⟩
          exact mem_cupISecondSet_of_mem_range' hs k
        simp [hxW, hxS, (Finset.mem_inter.mp hxI).2]
      · by_cases hxW : x ∈ W
        · have hximg : x ∉ Finset.univ.image s := by rwa [himg]
          have hdisj : ¬ (x ∈ cupIFirstSet i m s ∧ x ∈ cupISecondSet i m s) := by
            intro ⟨h1, h2⟩
            exact hximg (cupIFirstSet_inter_secondSet' hs ▸ Finset.mem_inter.mpr ⟨h1, h2⟩)
          have hunion : x ∈ cupIFirstSet i m s ∨ x ∈ cupISecondSet i m s := by
            have := Finset.mem_union.mp (cupIFirstSet_union_secondSet' hs ▸ Finset.mem_univ x)
            exact this
          have hAB : x ∈ A ∨ x ∈ B := Finset.mem_union.mp (hU.symm ▸ hxW)
          have hnotAB : ¬ (x ∈ A ∧ x ∈ B) := fun h => hxI (Finset.mem_inter.mpr h)
          have hiffA : x ∈ A ↔ x ∈ cupIFirstSet i m s := by
            rw [mem_cupIFirstSet_iff_even_rank' hs hximg, himg]
            exact halt x hxW hxI
          simp only [hxW, true_and]
          tauto
        · have hxB : x ∉ B := fun h => hxW (hU ▸ Finset.mem_union_right A h)
          simp [hxB, hxW]
  · rintro ⟨s, hs, hW, rfl, rfl⟩
    have hU : (W ∩ cupIFirstSet i m s) ∪ (W ∩ cupISecondSet i m s) = W := by
      rw [← Finset.inter_union_distrib_left, cupIFirstSet_union_secondSet' hs, Finset.inter_univ]
    have hI_eq : (W ∩ cupIFirstSet i m s) ∩ (W ∩ cupISecondSet i m s) = Finset.univ.image s := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hx1⟩, ⟨_, hx2⟩⟩
        have := cupIFirstSet_inter_secondSet' hs ▸ Finset.mem_inter.mpr ⟨hx1, hx2⟩
        simpa using this
      · rintro ⟨k, rfl⟩
        exact ⟨⟨hW k, mem_cupIFirstSet_of_mem_range' hs k⟩, ⟨hW k, mem_cupISecondSet_of_mem_range' hs k⟩⟩
    refine ⟨hU, ?_, ?_⟩
    · rw [hI_eq, Finset.card_image_of_injective _ hs.injective, Finset.card_univ, Fintype.card_fin]
    · intro x hxW hxI
      rw [hI_eq] at hxI ⊢
      simp only [Finset.mem_inter, hxW, true_and]
      exact mem_cupIFirstSet_iff_even_rank' hs hxI

/-- **Main theorem of `SurjEval`**: evaluating `surjComp22 r s t` on `a` reproduces the
nested combinatorial `cupIComb` product! -/
theorem surjEval_surjComp22 (r s t n m : ℕ) (a : Finset (Fin (m + 1)) → ZMod 2) :
    surjEval n (m + 1) a (surjComp22 r s t) =
      if s ≤ n ∧ t ≤ n then
        cupIComb r (2 * n - s) (2 * n - t)
          (cupIComb s n n a a) (cupIComb t n n a a) Finset.univ
      else 0 := by
  have hcomp_words : surjCompWords Finset.univ false false false r s t =
      (surjSplits ((r + 1) / 2) (altWord 0 1 (s + 2))).flatMap fun spA =>
        (surjSplits (r / 2) (altWord 2 3 (t + 2))).map fun spB =>
          interleave false spA spB := by
    unfold surjCompWords blockA blockB
    have hA : ([0, 1] : List (Fin 4)).filter (· ∈ (Finset.univ : Finset (Fin 4))) = [0, 1] := by decide
    have hB : ([2, 3] : List (Fin 4)).filter (· ∈ (Finset.univ : Finset (Fin 4))) = [2, 3] := by decide
    simp [hA, hB]
  rw [surjComp22, surjCompRem, surjEval_wordsChain, hcomp_words]
  have hflat : ∀ (L : List (List (List (Fin 4)))),
      (L.flatMap fun a_1 =>
        List.map (fun w => wordAction w n n (m + 1) a a)
          (List.map (fun spB => interleave false a_1 spB)
            (surjSplits (r / 2) (altWord 2 3 (t + 2))))).sum =
      (L.map fun a_1 =>
        (List.map (fun w => wordAction w n n (m + 1) a a)
          (List.map (fun spB => interleave false a_1 spB)
            (surjSplits (r / 2) (altWord 2 3 (t + 2))))).sum).sum := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.sum_append, ih]
  rw [List.map_flatMap, hflat]
  simp only [List.map_map, Function.comp_def]
  rw [sum_surjSplits ((r + 1) / 2) (altWord 0 1 (s + 2)) (altWord_ne_nil _ _ _)]
  have hinner : ∀ fA : Fin ((r + 1) / 2) → Fin (altWord 0 1 (s + 2)).length,
      ((surjSplits (r / 2) (altWord 2 3 (t + 2))).map fun spB =>
        wordAction (interleave false (splitBy (altWord 0 1 (s + 2)) fA) spB) n n (m + 1) a a).sum =
      ∑ fB : Fin (r / 2) → Fin (altWord 2 3 (t + 2)).length,
        if Monotone fB then
          wordAction (interleave false (splitBy (altWord 0 1 (s + 2)) fA) (splitBy (altWord 2 3 (t + 2)) fB))
            n n (m + 1) a a
        else 0 := fun fA =>
    sum_surjSplits (r / 2) (altWord 2 3 (t + 2)) (altWord_ne_nil _ _ _) _
  simp_rw [hinner]
  have hreidx :
      (∑ fA : Fin ((r + 1) / 2) → Fin (altWord 0 1 (s + 2)).length,
        if Monotone fA then
          ∑ fB : Fin (r / 2) → Fin (altWord 2 3 (t + 2)).length,
            if Monotone fB then
              wordAction (interleave false (splitBy (altWord 0 1 (s + 2)) fA) (splitBy (altWord 2 3 (t + 2)) fB))
                n n (m + 1) a a
            else 0
        else 0) =
      ∑ fA : Fin ((r + 1) / 2) → Fin (s + 2),
        ∑ fB : Fin (r / 2) → Fin (t + 2),
          ∑ cut : Fin (r + s + t + 5) → Fin (m + 1),
            if hV : ValidCompCut r s t m fA fB cut then
              let T := cutToTriple hV
              if (cupIFirstSet r m T.u ∩ cupIFirstSet s m T.v).card = n + 1 ∧
                 (cupIFirstSet r m T.u ∩ cupISecondSet s m T.v).card = n + 1 ∧
                 (cupISecondSet r m T.u ∩ cupIFirstSet t m T.w).card = n + 1 ∧
                 (cupISecondSet r m T.u ∩ cupISecondSet t m T.w).card = n + 1
              then
                a (cupIFirstSet r m T.u ∩ cupIFirstSet s m T.v) *
                a (cupIFirstSet r m T.u ∩ cupISecondSet s m T.v) *
                a (cupISecondSet r m T.u ∩ cupIFirstSet t m T.w) *
                a (cupISecondSet r m T.u ∩ cupISecondSet t m T.w)
              else 0
            else 0 := by
    refine Finset.sum_nbij (fun fA : Fin ((r + 1) / 2) → Fin (altWord 0 1 (s + 2)).length =>
        fun k => ⟨(fA k).1, (fA k).2.trans_eq (altWord_length 0 1 (s + 2))⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun f1 _ f2 _ h => by funext k; apply Fin.ext; simpa using congrArg Fin.val (congrFun h k))
      (fun fA _ => ⟨fun k => ⟨(fA k).1, (fA k).2.trans_eq (altWord_length 0 1 (s + 2)).symm⟩, Finset.mem_univ _, by funext k; rfl⟩)
      (fun fA _ => ?_)
    let fA0 : Fin ((r + 1) / 2) → Fin (s + 2) :=
      fun k => ⟨(fA k).1, (fA k).2.trans_eq (altWord_length 0 1 (s + 2))⟩
    by_cases hfA : Monotone fA
    · rw [if_pos hfA]
      have hfA0 : Monotone fA0 := fun i j hij => hfA hij
      refine Finset.sum_nbij (fun fB : Fin (r / 2) → Fin (altWord 2 3 (t + 2)).length =>
          fun k => ⟨(fB k).1, (fB k).2.trans_eq (altWord_length 2 3 (t + 2))⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun f1 _ f2 _ h => by funext k; apply Fin.ext; simpa using congrArg Fin.val (congrFun h k))
        (fun fB _ => ⟨fun k => ⟨(fB k).1, (fB k).2.trans_eq (altWord_length 2 3 (t + 2)).symm⟩, Finset.mem_univ _, by funext k; rfl⟩)
        (fun fB _ => ?_)
      let fB0 : Fin (r / 2) → Fin (t + 2) :=
        fun k => ⟨(fB k).1, (fB k).2.trans_eq (altWord_length 2 3 (t + 2))⟩
      by_cases hfB : Monotone fB
      · rw [if_pos hfB]
        have hfB0 : Monotone fB0 := fun i j hij => hfB hij
        have hlen := compWord_length r s t hfA0 hfB0
        have hw_eq : interleave false (splitBy (altWord 0 1 (s + 2)) fA) (splitBy (altWord 2 3 (t + 2)) fB) =
            compWord r s t fA0 fB0 := rfl
        rw [hw_eq]
        unfold wordAction
        refine Finset.sum_nbij (fun cut : Fin ((compWord r s t fA0 fB0).length + 1) → Fin (m + 1) =>
            fun k : Fin (r + s + t + 5) => cut ⟨k.1, by omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun c1 _ c2 _ h => by funext k; exact congrFun h ⟨k.1, by omega⟩)
          (fun c _ => ⟨fun k => c ⟨k.1, by omega⟩, Finset.mem_univ _, by funext k; rfl⟩)
          (fun cut _ => ?_)
        dsimp only
        rw [dif_pos (Nat.succ_pos m)]
        let cut0 : Fin (r + s + t + 5) → Fin (m + 1) := fun k => cut ⟨k.1, by omega⟩
        by_cases hV : ValidCompCut r s t m fA0 fB0 cut0
        · rw [dif_pos hV]
          have htr := triple_cutToTriple hV
          have hwu := wordUnion_tripleCut (cutToTriple hV) (by rw [htr.1, htr.2.1]; exact hlen)
          have hwu_congr : ∀ {w₁ w₂ : List (Fin 4)} (hw : w₁ = w₂)
              {t₁ : Fin (w₁.length + 1) → Fin (m + 1)} {t₂ : Fin (w₂.length + 1) → Fin (m + 1)}
              (ht : ∀ (k : ℕ) (h1 : k < w₁.length + 1) (h2 : k < w₂.length + 1), t₁ ⟨k, h1⟩ = t₂ ⟨k, h2⟩)
              (l : Fin 4), wordUnion w₁ t₁ l = wordUnion w₂ t₂ l := by
            intro w₁ w₂ hw; subst hw; intro t₁ t₂ ht l
            have : t₁ = t₂ := funext fun k => ht k.1 k.2 k.2
            subst this; rfl
          have hwu_eq : ∀ l : Fin 4,
              wordUnion (compWord r s t fA0 fB0) cut l =
              wordUnion (compWord r s t (tripleFA (cutToTriple hV)) (tripleFB (cutToTriple hV)))
                (fun i => tripleCut (cutToTriple hV) ⟨i.1,
                  i.2.trans_eq (by rw [htr.1, htr.2.1, hlen])⟩) l := fun l =>
            hwu_congr (by rw [htr.1, htr.2.1]) (fun k h1 h2 =>
              (congrFun htr.2.2 ⟨k, h2.trans_eq (by rw [htr.1, htr.2.1, hlen])⟩).symm) l
          have h0_eq := (hwu_eq f0).trans hwu.1
          have h1_eq := (hwu_eq f1).trans hwu.2.1
          have h2_eq := (hwu_eq f2).trans hwu.2.2.1
          have h3_eq := (hwu_eq f3).trans hwu.2.2.2
          have hbase : Monotone cut ∧
              cut ⟨0, Nat.succ_pos _⟩ = ⟨0, Nat.succ_pos m⟩ ∧
              cut ⟨(compWord r s t fA0 fB0).length, Nat.lt_succ_self _⟩ =
                ⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.zero_lt_one⟩ ∧
              (∀ j j' : Fin (compWord r s t fA0 fB0).length, j ≠ j' →
                (compWord r s t fA0 fB0).get j = (compWord r s t fA0 fB0).get j' →
                Disjoint (cutInterval cut j) (cutInterval cut j')) := by
            refine ⟨fun a b hab => hV.2.2.1 (show (⟨a.1, by omega⟩ : Fin (r + s + t + 5)) ≤ ⟨b.1, by omega⟩ from hab),
              hV.2.2.2.1, ?_, ?_⟩
            · have hl := hV.2.2.2.2.1
              convert hl using 2
              exact Fin.ext hlen
            · exact hV.2.2.2.2.2 hlen
          rw [h0_eq, h1_eq, h2_eq, h3_eq]
          by_cases hcards :
              (cupIFirstSet r m (cutToTriple hV).u ∩ cupIFirstSet s m (cutToTriple hV).v).card = n + 1 ∧
              (cupIFirstSet r m (cutToTriple hV).u ∩ cupISecondSet s m (cutToTriple hV).v).card = n + 1 ∧
              (cupISecondSet r m (cutToTriple hV).u ∩ cupIFirstSet t m (cutToTriple hV).w).card = n + 1 ∧
              (cupISecondSet r m (cutToTriple hV).u ∩ cupISecondSet t m (cutToTriple hV).w).card = n + 1
          · rw [if_pos ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, hcards.1, hcards.2.1, hcards.2.2.1, hcards.2.2.2⟩,
                if_pos hcards]
          · rw [if_neg (fun hc => hcards ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩),
                if_neg hcards]
        · rw [dif_neg hV, if_neg]
          rintro ⟨hmono, h0, hlast, hdisj, _⟩
          apply hV
          refine ⟨hfA0, hfB0, fun a b hab => hmono hab, ?_, ?_, ?_⟩
          · exact h0
          · convert hlast using 2; exact Fin.ext hlen.symm
          · intro hlen' j j' hne hget
            exact hdisj j j' hne hget
      · rw [if_neg hfB]
        symm; apply Finset.sum_eq_zero; intro cut _
        rw [dif_neg]; intro hV; exact hfB (fun i j hij => hV.2.1 hij)
    · rw [if_neg hfA]
      symm; apply Finset.sum_eq_zero; intro fB _
      apply Finset.sum_eq_zero; intro cut _
      rw [dif_neg]; intro hV; exact hfA (fun i j hij => hV.1 hij)
  rw [hreidx]
  let P_cut : ((Fin ((r + 1) / 2) → Fin (s + 2)) × (Fin (r / 2) → Fin (t + 2)) ×
      (Fin (r + s + t + 5) → Fin (m + 1))) → Prop :=
    fun p => ValidCompCut r s t m p.1 p.2.1 p.2.2
  let P_tri : ((Fin (r + 1) → Fin (m + 1)) × (Fin (s + 1) → Fin (m + 1)) ×
      (Fin (t + 1) → Fin (m + 1))) → Prop :=
    fun q => StrictMono q.1 ∧ StrictMono q.2.1 ∧ StrictMono q.2.2 ∧
      (∀ i, q.2.1 i ∈ cupIFirstSet r m q.1) ∧ (∀ j, q.2.2 j ∈ cupISecondSet r m q.1)
  let val_tri : ((Fin (r + 1) → Fin (m + 1)) × (Fin (s + 1) → Fin (m + 1)) ×
      (Fin (t + 1) → Fin (m + 1))) → ZMod 2 := fun q =>
    if (cupIFirstSet r m q.1 ∩ cupIFirstSet s m q.2.1).card = n + 1 ∧
       (cupIFirstSet r m q.1 ∩ cupISecondSet s m q.2.1).card = n + 1 ∧
       (cupISecondSet r m q.1 ∩ cupIFirstSet t m q.2.2).card = n + 1 ∧
       (cupISecondSet r m q.1 ∩ cupISecondSet t m q.2.2).card = n + 1
    then
      a (cupIFirstSet r m q.1 ∩ cupIFirstSet s m q.2.1) *
      a (cupIFirstSet r m q.1 ∩ cupISecondSet s m q.2.1) *
      a (cupISecondSet r m q.1 ∩ cupIFirstSet t m q.2.2) *
      a (cupISecondSet r m q.1 ∩ cupISecondSet t m q.2.2)
    else 0
  have hstep2 :
      (∑ fA : Fin ((r + 1) / 2) → Fin (s + 2),
        ∑ fB : Fin (r / 2) → Fin (t + 2),
          ∑ cut : Fin (r + s + t + 5) → Fin (m + 1),
            if hV : ValidCompCut r s t m fA fB cut then
              let T := cutToTriple hV
              val_tri (T.u, T.v, T.w)
            else 0) =
      ∑ q ∈ Finset.univ.filter P_tri, val_tri q := by
    have hprod :
        (∑ fA : Fin ((r + 1) / 2) → Fin (s + 2),
          ∑ fB : Fin (r / 2) → Fin (t + 2),
            ∑ cut : Fin (r + s + t + 5) → Fin (m + 1),
              if hV : ValidCompCut r s t m fA fB cut then
                val_tri ((cutToTriple hV).u, (cutToTriple hV).v, (cutToTriple hV).w)
              else 0) =
        ∑ p ∈ Finset.univ.filter P_cut,
          if hV : P_cut p then
            val_tri ((cutToTriple hV).u, (cutToTriple hV).v, (cutToTriple hV).w)
          else 0 := by
      conv_lhs => arg 2; ext fA; rw [← Fintype.sum_prod_type']
      rw [← Fintype.sum_prod_type']
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P_cut]
      have hzero : (∑ p ∈ Finset.univ.filter (fun p => ¬ P_cut p),
          if hV : P_cut p then val_tri ((cutToTriple hV).u, (cutToTriple hV).v, (cutToTriple hV).w) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro p hp
        rw [dif_neg (Finset.mem_filter.mp hp).2]
      rw [hzero, add_zero]
    rw [hprod]
    symm
    refine Finset.sum_nbij
      (fun q => if hq : P_tri q then
          let T : ValidCutTriple r s t m := ⟨q.1, q.2.1, q.2.2, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2⟩
          (tripleFA T, tripleFB T, tripleCut T)
        else (fun _ => 0, fun _ => 0, fun _ => 0))
      (fun q hq => by
        have hqp : P_tri q := (Finset.mem_filter.mp hq).2
        dsimp only; rw [dif_pos hqp]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, triple_valid ⟨q.1, q.2.1, q.2.2, hqp.1, hqp.2.1, hqp.2.2.1, hqp.2.2.2.1, hqp.2.2.2.2⟩⟩)
      (fun q1 hq1 q2 hq2 heq => by
        have hp1 : P_tri q1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq1)).2
        have hp2 : P_tri q2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq2)).2
        dsimp only at heq; rw [dif_pos hp1, dif_pos hp2] at heq
        let T1 : ValidCutTriple r s t m := ⟨q1.1, q1.2.1, q1.2.2, hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2.1, hp1.2.2.2.2⟩
        let T2 : ValidCutTriple r s t m := ⟨q2.1, q2.2.1, q2.2.2, hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2.1, hp2.2.2.2.2⟩
        have h1 : tripleFA T1 = tripleFA T2 := congrArg Prod.fst heq
        have h2 : tripleFB T1 = tripleFB T2 := congrArg (fun x => x.2.1) heq
        have h3 : tripleCut T1 = tripleCut T2 := congrArg (fun x => x.2.2) heq
        have hT : T1 = T2 := by
          have hc1 := cutToTriple_triple T1
          have hc2 := cutToTriple_triple T2
          rw [← hc1, ← hc2]
          congr 1
        have hu : q1.1 = q2.1 := congrArg ValidCutTriple.u hT
        have hv : q1.2.1 = q2.2.1 := congrArg ValidCutTriple.v hT
        have hw : q1.2.2 = q2.2.2 := congrArg ValidCutTriple.w hT
        exact Prod.ext hu (Prod.ext hv hw))
      (fun p hp => by
        have hpp : P_cut p := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
        let T := cutToTriple hpp
        let q := (T.u, T.v, T.w)
        have hqp : P_tri q := ⟨T.hu, T.hv, T.hw, T.hv_mem, T.hw_mem⟩
        refine ⟨q, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp⟩), ?_⟩
        dsimp only; rw [dif_pos hqp]
        have htr := triple_cutToTriple hpp
        exact Prod.ext htr.1 (Prod.ext htr.2.1 htr.2.2))
      (fun q hq => by
        have hqp : P_tri q := (Finset.mem_filter.mp hq).2
        dsimp only; rw [dif_pos hqp]
        let T : ValidCutTriple r s t m := ⟨q.1, q.2.1, q.2.2, hqp.1, hqp.2.1, hqp.2.2.1, hqp.2.2.2.1, hqp.2.2.2.2⟩
        have hV := triple_valid T
        rw [dif_pos hV]
        have hc := cutToTriple_triple T
        rw [hc])
  rw [hstep2]
  let P_quad : (Finset (Fin (m + 1)) × Finset (Fin (m + 1)) × Finset (Fin (m + 1)) × Finset (Fin (m + 1))) → Prop :=
    fun X =>
      IsRegularPair r Finset.univ (X.1 ∪ X.2.1) (X.2.2.1 ∪ X.2.2.2) ∧
      IsRegularPair s (X.1 ∪ X.2.1) X.1 X.2.1 ∧
      IsRegularPair t (X.2.2.1 ∪ X.2.2.2) X.2.2.1 X.2.2.2 ∧
      X.1.card = n + 1 ∧ X.2.1.card = n + 1 ∧ X.2.2.1.card = n + 1 ∧ X.2.2.2.card = n + 1
  have hstep3_L : (∑ q ∈ Finset.univ.filter P_tri, val_tri q) =
      ∑ X ∈ Finset.univ.filter P_quad, a X.1 * a X.2.1 * a X.2.2.1 * a X.2.2.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter P_tri) (fun q =>
      (cupIFirstSet r m q.1 ∩ cupIFirstSet s m q.2.1).card = n + 1 ∧
      (cupIFirstSet r m q.1 ∩ cupISecondSet s m q.2.1).card = n + 1 ∧
      (cupISecondSet r m q.1 ∩ cupIFirstSet t m q.2.2).card = n + 1 ∧
      (cupISecondSet r m q.1 ∩ cupISecondSet t m q.2.2).card = n + 1)]
    have hzero : (∑ q ∈ (Finset.univ.filter P_tri).filter (fun q => ¬(
      (cupIFirstSet r m q.1 ∩ cupIFirstSet s m q.2.1).card = n + 1 ∧
      (cupIFirstSet r m q.1 ∩ cupISecondSet s m q.2.1).card = n + 1 ∧
      (cupISecondSet r m q.1 ∩ cupIFirstSet t m q.2.2).card = n + 1 ∧
      (cupISecondSet r m q.1 ∩ cupISecondSet t m q.2.2).card = n + 1)), val_tri q) = 0 := by
      apply Finset.sum_eq_zero; intro q hq
      dsimp [val_tri]; rw [if_neg (Finset.mem_filter.mp hq).2]
    rw [hzero, add_zero]
    refine Finset.sum_nbij
      (fun q => (cupIFirstSet r m q.1 ∩ cupIFirstSet s m q.2.1,
                 cupIFirstSet r m q.1 ∩ cupISecondSet s m q.2.1,
                 cupISecondSet r m q.1 ∩ cupIFirstSet t m q.2.2,
                 cupISecondSet r m q.1 ∩ cupISecondSet t m q.2.2))
      (fun q hq => by
        rw [Finset.mem_filter, Finset.mem_filter] at hq
        rcases hq with ⟨⟨_, hu, hv, hw, hvm, hwm⟩, hc1, hc2, hc3, hc4⟩
        have hUA : (cupIFirstSet r m q.1 ∩ cupIFirstSet s m q.2.1) ∪
            (cupIFirstSet r m q.1 ∩ cupISecondSet s m q.2.1) = cupIFirstSet r m q.1 := by
          rw [← Finset.inter_union_distrib_left, cupIFirstSet_union_secondSet' hv, Finset.inter_univ]
        have hUB : (cupISecondSet r m q.1 ∩ cupIFirstSet t m q.2.2) ∪
            (cupISecondSet r m q.1 ∩ cupISecondSet t m q.2.2) = cupISecondSet r m q.1 := by
          rw [← Finset.inter_union_distrib_left, cupIFirstSet_union_secondSet' hw, Finset.inter_univ]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, hc1, hc2, hc3, hc4⟩
        · rw [hUA, hUB]
          exact (isRegularPair_iff_exists_strictMono Finset.univ _ _).mpr
            ⟨q.1, hu, fun _ => Finset.mem_univ _, (Finset.univ_inter _).symm, (Finset.univ_inter _).symm⟩
        · rw [hUA]
          exact (isRegularPair_iff_exists_strictMono (cupIFirstSet r m q.1) _ _).mpr
            ⟨q.2.1, hv, hvm, rfl, rfl⟩
        · rw [hUB]
          exact (isRegularPair_iff_exists_strictMono (cupISecondSet r m q.1) _ _).mpr
            ⟨q.2.2, hw, hwm, rfl, rfl⟩)
      (fun q1 hq1 q2 hq2 heq => by
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hq1 hq2
        rcases hq1 with ⟨⟨_, hu1, hv1, hw1, hvm1, hwm1⟩, _⟩
        rcases hq2 with ⟨⟨_, hu2, hv2, hw2, hvm2, hwm2⟩, _⟩
        have h1 : cupIFirstSet r m q1.1 ∩ cupIFirstSet s m q1.2.1 =
            cupIFirstSet r m q2.1 ∩ cupIFirstSet s m q2.2.1 := congrArg Prod.fst heq
        have h2 : cupIFirstSet r m q1.1 ∩ cupISecondSet s m q1.2.1 =
            cupIFirstSet r m q2.1 ∩ cupISecondSet s m q2.2.1 := congrArg (fun x => x.2.1) heq
        have h3 : cupISecondSet r m q1.1 ∩ cupIFirstSet t m q1.2.2 =
            cupISecondSet r m q2.1 ∩ cupIFirstSet t m q2.2.2 := congrArg (fun x => x.2.2.1) heq
        have h4 : cupISecondSet r m q1.1 ∩ cupISecondSet t m q1.2.2 =
            cupISecondSet r m q2.1 ∩ cupISecondSet t m q2.2.2 := congrArg (fun x => x.2.2.2) heq
        have hFA_eq : cupIFirstSet r m q1.1 = cupIFirstSet r m q2.1 := by
          have e1 : (cupIFirstSet r m q1.1 ∩ cupIFirstSet s m q1.2.1) ∪
              (cupIFirstSet r m q1.1 ∩ cupISecondSet s m q1.2.1) = cupIFirstSet r m q1.1 := by
            rw [← Finset.inter_union_distrib_left, cupIFirstSet_union_secondSet' hv1, Finset.inter_univ]
          have e2 : (cupIFirstSet r m q2.1 ∩ cupIFirstSet s m q2.2.1) ∪
              (cupIFirstSet r m q2.1 ∩ cupISecondSet s m q2.2.1) = cupIFirstSet r m q2.1 := by
            rw [← Finset.inter_union_distrib_left, cupIFirstSet_union_secondSet' hv2, Finset.inter_univ]
          rw [← e1, ← e2, h1, h2]
        have hFB_eq : cupISecondSet r m q1.1 = cupISecondSet r m q2.1 := by
          have e1 : (cupISecondSet r m q1.1 ∩ cupIFirstSet t m q1.2.2) ∪
              (cupISecondSet r m q1.1 ∩ cupISecondSet t m q1.2.2) = cupISecondSet r m q1.1 := by
            rw [← Finset.inter_union_distrib_left, cupIFirstSet_union_secondSet' hw1, Finset.inter_univ]
          have e2 : (cupISecondSet r m q2.1 ∩ cupIFirstSet t m q2.2.2) ∪
              (cupISecondSet r m q2.1 ∩ cupISecondSet t m q2.2.2) = cupISecondSet r m q2.1 := by
            rw [← Finset.inter_union_distrib_left, cupIFirstSet_union_secondSet' hw2, Finset.inter_univ]
          rw [← e1, ← e2, h3, h4]
        have himg_u : Finset.univ.image q1.1 = Finset.univ.image q2.1 := by
          rw [← cupIFirstSet_inter_secondSet' hu1, ← cupIFirstSet_inter_secondSet' hu2, hFA_eq, hFB_eq]
        have himg_v : Finset.univ.image q1.2.1 = Finset.univ.image q2.2.1 := by
          have e1 : (cupIFirstSet r m q1.1 ∩ cupIFirstSet s m q1.2.1) ∩
              (cupIFirstSet r m q1.1 ∩ cupISecondSet s m q1.2.1) = Finset.univ.image q1.2.1 := by
            ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨_, hx1⟩, ⟨_, hx2⟩⟩
              have := cupIFirstSet_inter_secondSet' hv1 ▸ Finset.mem_inter.mpr ⟨hx1, hx2⟩
              simpa using this
            · rintro ⟨k, rfl⟩
              exact ⟨⟨hvm1 k, mem_cupIFirstSet_of_mem_range' hv1 k⟩, ⟨hvm1 k, mem_cupISecondSet_of_mem_range' hv1 k⟩⟩
          have e2 : (cupIFirstSet r m q2.1 ∩ cupIFirstSet s m q2.2.1) ∩
              (cupIFirstSet r m q2.1 ∩ cupISecondSet s m q2.2.1) = Finset.univ.image q2.2.1 := by
            ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨_, hx1⟩, ⟨_, hx2⟩⟩
              have := cupIFirstSet_inter_secondSet' hv2 ▸ Finset.mem_inter.mpr ⟨hx1, hx2⟩
              simpa using this
            · rintro ⟨k, rfl⟩
              exact ⟨⟨hvm2 k, mem_cupIFirstSet_of_mem_range' hv2 k⟩, ⟨hvm2 k, mem_cupISecondSet_of_mem_range' hv2 k⟩⟩
          rw [← e1, ← e2, h1, h2]
        have himg_w : Finset.univ.image q1.2.2 = Finset.univ.image q2.2.2 := by
          have e1 : (cupISecondSet r m q1.1 ∩ cupIFirstSet t m q1.2.2) ∩
              (cupISecondSet r m q1.1 ∩ cupISecondSet t m q1.2.2) = Finset.univ.image q1.2.2 := by
            ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨_, hx1⟩, ⟨_, hx2⟩⟩
              have := cupIFirstSet_inter_secondSet' hw1 ▸ Finset.mem_inter.mpr ⟨hx1, hx2⟩
              simpa using this
            · rintro ⟨k, rfl⟩
              exact ⟨⟨hwm1 k, mem_cupIFirstSet_of_mem_range' hw1 k⟩, ⟨hwm1 k, mem_cupISecondSet_of_mem_range' hw1 k⟩⟩
          have e2 : (cupISecondSet r m q2.1 ∩ cupIFirstSet t m q2.2.2) ∩
              (cupISecondSet r m q2.1 ∩ cupISecondSet t m q2.2.2) = Finset.univ.image q2.2.2 := by
            ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨_, hx1⟩, ⟨_, hx2⟩⟩
              have := cupIFirstSet_inter_secondSet' hw2 ▸ Finset.mem_inter.mpr ⟨hx1, hx2⟩
              simpa using this
            · rintro ⟨k, rfl⟩
              exact ⟨⟨hwm2 k, mem_cupIFirstSet_of_mem_range' hw2 k⟩, ⟨hwm2 k, mem_cupISecondSet_of_mem_range' hw2 k⟩⟩
          rw [← e1, ← e2, h3, h4]
        have hstrict_eq : ∀ {k : ℕ} {f g : Fin k → Fin (m + 1)},
            StrictMono f → StrictMono g → Finset.univ.image f = Finset.univ.image g → f = g := by
          intro k f g hf hg himg
          have hc : (Finset.univ.image f).card = k := by
            rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
          have h1 := Finset.orderEmbOfFin_unique hc (fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)) hf
          have h2 := Finset.orderEmbOfFin_unique hc (fun i => himg ▸ Finset.mem_image_of_mem g (Finset.mem_univ i)) hg
          exact h1.trans h2.symm
        exact Prod.ext (hstrict_eq hu1 hu2 himg_u)
          (Prod.ext (hstrict_eq hv1 hv2 himg_v) (hstrict_eq hw1 hw2 himg_w)))
      (fun X hX => by
        rw [Finset.mem_coe, Finset.mem_filter] at hX
        rcases hX with ⟨_, hreg_r, hreg_s, hreg_t, hc1, hc2, hc3, hc4⟩
        rcases (isRegularPair_iff_exists_strictMono Finset.univ _ _).mp hreg_r with ⟨u, hu, _, hA_eq, hB_eq⟩
        rw [Finset.univ_inter] at hA_eq hB_eq
        rcases (isRegularPair_iff_exists_strictMono _ _ _).mp hreg_s with ⟨v, hv, hvm, hA0, hA1⟩
        rcases (isRegularPair_iff_exists_strictMono _ _ _).mp hreg_t with ⟨w, hw, hwm, hB0, hB1⟩
        rw [hA_eq] at hvm hA0 hA1
        rw [hB_eq] at hwm hB0 hB1
        refine ⟨(u, v, w), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv, hw, hvm, hwm⟩,
           by rwa [← hA0], by rwa [← hA1], by rwa [← hB0], by rwa [← hB1]⟩),
          Prod.ext hA0.symm (Prod.ext hA1.symm (Prod.ext hB0.symm hB1.symm))⟩)
      (fun q hq => by
        rw [Finset.mem_filter] at hq
        dsimp [val_tri]; rw [if_pos hq.2])
  rw [hstep3_L]
  by_cases hst : s ≤ n ∧ t ≤ n
  · rw [if_pos hst]
    unfold cupIComb
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    have hrhs :
        (∑ A : Finset (Fin (m + 1)), ∑ B : Finset (Fin (m + 1)),
          if IsRegularPair r Finset.univ A B ∧ A.card = 2 * n - s + 1 ∧ B.card = 2 * n - t + 1 then
            ∑ A0 : Finset (Fin (m + 1)), ∑ A1 : Finset (Fin (m + 1)),
              ∑ B0 : Finset (Fin (m + 1)), ∑ B1 : Finset (Fin (m + 1)),
                (if IsRegularPair s A A0 A1 ∧ A0.card = n + 1 ∧ A1.card = n + 1 then a A0 * a A1 else 0) *
                (if IsRegularPair t B B0 B1 ∧ B0.card = n + 1 ∧ B1.card = n + 1 then a B0 * a B1 else 0)
          else 0) =
        ∑ X ∈ Finset.univ.filter P_quad, a X.1 * a X.2.1 * a X.2.2.1 * a X.2.2.2 := by
      have hswap2 :
          (∑ A : Finset (Fin (m + 1)), ∑ B : Finset (Fin (m + 1)),
            if IsRegularPair r Finset.univ A B ∧ A.card = 2 * n - s + 1 ∧ B.card = 2 * n - t + 1 then
              ∑ A0 : Finset (Fin (m + 1)), ∑ A1 : Finset (Fin (m + 1)),
                ∑ B0 : Finset (Fin (m + 1)), ∑ B1 : Finset (Fin (m + 1)),
                  (if IsRegularPair s A A0 A1 ∧ A0.card = n + 1 ∧ A1.card = n + 1 then a A0 * a A1 else 0) *
                  (if IsRegularPair t B B0 B1 ∧ B0.card = n + 1 ∧ B1.card = n + 1 then a B0 * a B1 else 0)
            else 0) =
          ∑ X : (Finset (Fin (m + 1)) × Finset (Fin (m + 1)) × Finset (Fin (m + 1)) × Finset (Fin (m + 1))),
            ∑ AB : (Finset (Fin (m + 1)) × Finset (Fin (m + 1))),
              if (IsRegularPair r Finset.univ AB.1 AB.2 ∧ AB.1.card = 2 * n - s + 1 ∧ AB.2.card = 2 * n - t + 1) ∧
                 (IsRegularPair s AB.1 X.1 X.2.1 ∧ X.1.card = n + 1 ∧ X.2.1.card = n + 1) ∧
                 (IsRegularPair t AB.2 X.2.2.1 X.2.2.2 ∧ X.2.2.1.card = n + 1 ∧ X.2.2.2.card = n + 1)
              then a X.1 * a X.2.1 * a X.2.2.1 * a X.2.2.2 else 0 := by
        rw [← Fintype.sum_prod_type']
        have hpush : ∀ AB : Finset (Fin (m + 1)) × Finset (Fin (m + 1)),
            (if IsRegularPair r Finset.univ AB.1 AB.2 ∧ AB.1.card = 2 * n - s + 1 ∧ AB.2.card = 2 * n - t + 1 then
              ∑ A0 : Finset (Fin (m + 1)), ∑ A1 : Finset (Fin (m + 1)),
                ∑ B0 : Finset (Fin (m + 1)), ∑ B1 : Finset (Fin (m + 1)),
                  (if IsRegularPair s AB.1 A0 A1 ∧ A0.card = n + 1 ∧ A1.card = n + 1 then a A0 * a A1 else 0) *
                  (if IsRegularPair t AB.2 B0 B1 ∧ B0.card = n + 1 ∧ B1.card = n + 1 then a B0 * a B1 else 0)
            else 0) =
            ∑ X : (Finset (Fin (m + 1)) × Finset (Fin (m + 1)) × Finset (Fin (m + 1)) × Finset (Fin (m + 1))),
              if (IsRegularPair r Finset.univ AB.1 AB.2 ∧ AB.1.card = 2 * n - s + 1 ∧ AB.2.card = 2 * n - t + 1) ∧
                 (IsRegularPair s AB.1 X.1 X.2.1 ∧ X.1.card = n + 1 ∧ X.2.1.card = n + 1) ∧
                 (IsRegularPair t AB.2 X.2.2.1 X.2.2.2 ∧ X.2.2.1.card = n + 1 ∧ X.2.2.2.card = n + 1)
              then a X.1 * a X.2.1 * a X.2.2.1 * a X.2.2.2 else 0 := by
          intro AB
          simp_rw [← Fintype.sum_prod_type']
          split_ifs with hAB
          · refine Finset.sum_congr rfl fun X _ => ?_
            by_cases h1 : IsRegularPair s AB.1 X.1 X.2.1 ∧ X.1.card = n + 1 ∧ X.2.1.card = n + 1 <;>
              by_cases h2 : IsRegularPair t AB.2 X.2.2.1 X.2.2.2 ∧ X.2.2.1.card = n + 1 ∧ X.2.2.2.card = n + 1
            · rw [if_pos h1, if_pos h2, if_pos ⟨hAB, h1, h2⟩]; ring
            · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2.2)]; ring
            · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 h.2.1)]; ring
            · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 h.2.1)]; ring
          · symm; apply Finset.sum_eq_zero; intro X _; rw [if_neg (fun h => hAB h.1)]
        simp_rw [hpush]
        exact Finset.sum_comm
      rw [hswap2]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P_quad]
      have hzero : (∑ X ∈ Finset.univ.filter (fun X => ¬ P_quad X),
          ∑ AB : (Finset (Fin (m + 1)) × Finset (Fin (m + 1))),
            if (IsRegularPair r Finset.univ AB.1 AB.2 ∧ AB.1.card = 2 * n - s + 1 ∧ AB.2.card = 2 * n - t + 1) ∧
               (IsRegularPair s AB.1 X.1 X.2.1 ∧ X.1.card = n + 1 ∧ X.2.1.card = n + 1) ∧
               (IsRegularPair t AB.2 X.2.2.1 X.2.2.2 ∧ X.2.2.1.card = n + 1 ∧ X.2.2.2.card = n + 1)
            then a X.1 * a X.2.1 * a X.2.2.1 * a X.2.2.2 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro X hX
        apply Finset.sum_eq_zero; intro AB _
        rw [if_neg]; intro hc
        apply (Finset.mem_filter.mp hX).2
        have hA : AB.1 = X.1 ∪ X.2.1 := hc.2.1.1.1.symm
        have hB : AB.2 = X.2.2.1 ∪ X.2.2.2 := hc.2.2.1.1.symm
        rw [hA, hB] at hc
        exact ⟨hc.1.1, hc.2.1.1, hc.2.2.1, hc.2.1.2.1, hc.2.1.2.2, hc.2.2.2.1, hc.2.2.2.2⟩
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun X hX => ?_
      have hXp : P_quad X := (Finset.mem_filter.mp hX).2
      rw [Finset.sum_eq_single (X.1 ∪ X.2.1, X.2.2.1 ∪ X.2.2.2)]
      · have hcardA : (X.1 ∪ X.2.1).card = 2 * n - s + 1 := by
          have h := Finset.card_union_add_card_inter X.1 X.2.1
          rw [hXp.2.1.2.1, hXp.2.2.2.1, hXp.2.2.2.2.1] at h; omega
        have hcardB : (X.2.2.1 ∪ X.2.2.2).card = 2 * n - t + 1 := by
          have h := Finset.card_union_add_card_inter X.2.2.1 X.2.2.2
          rw [hXp.2.2.1.2.1, hXp.2.2.2.2.2.1, hXp.2.2.2.2.2.2] at h; omega
        rw [if_pos ⟨⟨hXp.1, hcardA, hcardB⟩, ⟨hXp.2.1, hXp.2.2.2.1, hXp.2.2.2.2.1⟩,
          ⟨hXp.2.2.1, hXp.2.2.2.2.2.1, hXp.2.2.2.2.2.2⟩⟩]
      · intro AB _ hne
        rw [if_neg]; intro hc
        exact hne (Prod.ext hc.2.1.1.1.symm hc.2.2.1.1.symm)
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    exact hrhs.symm
  · rw [if_neg hst]
    apply Finset.sum_eq_zero
    intro X hX
    exfalso
    have hXp : P_quad X := (Finset.mem_filter.mp hX).2
    have hs_le : s ≤ n := by
      have h1 : (X.1 ∩ X.2.1).card ≤ X.1.card := Finset.card_le_card Finset.inter_subset_left
      rw [hXp.2.1.2.1, hXp.2.2.2.1] at h1; omega
    have ht_le : t ≤ n := by
      have h1 : (X.2.2.1 ∩ X.2.2.2).card ≤ X.2.2.1.card := Finset.card_le_card Finset.inter_subset_left
      rw [hXp.2.2.1.2.1, hXp.2.2.2.2.2.1] at h1; omega
    exact hst ⟨hs_le, ht_le⟩

end HopfInvariantOne.Impl.SteenrodSquares.Adem
