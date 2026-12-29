import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReductionSurj

/-!
# Validity of the constructed table-reduction cut vector (`M4C1A2B2CD`)

Proves `CutValidClaim p q K Q` from `SurjStructure`, `SurjBlock`, and `SurjWord`:
1. Monotonicity and endpoints `0`, `NN p q K - 1` of `tableCutCand p q K Q`.
2. Disjointness of `cutInterval`s carrying the same letter, using strict
   monotonicity of `bnd` on interior intersection indices.
3. Identification of `wordUnion` for `f0, f1, f2, f3` with the four faces
   `A₀, A₁, B₀, B₁`, yielding the four cardinality conditions.

Follows Medina-Mardones, arXiv:1907.12113, Lemma 4, equation (7).
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjCutPart

open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReductionSurj

attribute [local instance] Classical.propDecidable

/-! ## Section 1: Block positions and cut-vector step description -/

private lemma blockPos_zero (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    blockPos p q K Q 0 = 0 := by
  unfold blockPos
  simp

private lemma blockPos_last (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K)) :
    blockPos p q K Q (DD p q K + 2) = DD p q K + 4 := by
  unfold blockPos
  have h0 : (splitBlock0 p q K Q).val < DD p q K + 2 := (splitBlock0 p q K Q).isLt
  have h1 : (splitBlock1 p q K Q).val < DD p q K + 2 := (splitBlock1 p q K Q).isLt
  simp [h0, h1]

private lemma blockPos_succ (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hC : SurjWord p q K Q) (t : Fin (DD p q K + 2)) :
    blockPos p q K Q (t.val + 1) =
      blockPos p q K Q t.val + (blockLetters p q K Q t).length := by
  rw [hC.blockLetters_len t]
  unfold blockPos
  by_cases h0 : t = splitBlock0 p q K Q <;> by_cases h1 : t = splitBlock1 p q K Q
  · have h0v : (splitBlock0 p q K Q).val = t.val := by rw [← h0]
    have h1v : (splitBlock1 p q K Q).val = t.val := by rw [← h1]
    simp only [h0, h1, ↓reduceIte]
    split_ifs <;> omega
  · have h0v : (splitBlock0 p q K Q).val = t.val := by rw [← h0]
    have h1v : (splitBlock1 p q K Q).val ≠ t.val := fun h => h1 (Fin.ext h.symm)
    simp only [h0, h1, ↓reduceIte]
    split_ifs <;> omega
  · have h0v : (splitBlock0 p q K Q).val ≠ t.val := fun h => h0 (Fin.ext h.symm)
    have h1v : (splitBlock1 p q K Q).val = t.val := by rw [← h1]
    simp only [h0, h1, ↓reduceIte]
    split_ifs <;> omega
  · have h0v : (splitBlock0 p q K Q).val ≠ t.val := fun h => h0 (Fin.ext h.symm)
    have h1v : (splitBlock1 p q K Q).val ≠ t.val := fun h => h1 (Fin.ext h.symm)
    simp only [h0, h1, ↓reduceIte]
    split_ifs <;> omega

private lemma exists_block_of_lt_aux (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hC : SurjWord p q K Q) :
    ∀ m : ℕ, m ≤ DD p q K + 2 →
      ∀ k : ℕ, k < blockPos p q K Q m →
        ∃ (t : Fin (DD p q K + 2)) (r : Fin (blockLetters p q K Q t).length),
          k = blockPos p q K Q t.val + r.val
  | 0, _, k, hk => by
    rw [blockPos_zero] at hk
    omega
  | m + 1, hm, k, hk => by
    let tm : Fin (DD p q K + 2) := ⟨m, by omega⟩
    have hsucc : blockPos p q K Q (m + 1) =
        blockPos p q K Q m + (blockLetters p q K Q tm).length :=
      blockPos_succ p q K Q hC tm
    by_cases hlt : k < blockPos p q K Q m
    · exact exists_block_of_lt_aux p q K Q hC m (by omega) k hlt
    · refine ⟨tm, ⟨k - blockPos p q K Q m, by omega⟩, ?_⟩
      change k = blockPos p q K Q m + (k - blockPos p q K Q m)
      omega

private lemma exists_block_of_lt (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hC : SurjWord p q K Q) (k : ℕ) (hk : k < DD p q K + 4) :
    ∃ (t : Fin (DD p q K + 2)) (r : Fin (blockLetters p q K Q t).length),
      k = blockPos p q K Q t.val + r.val := by
  apply exists_block_of_lt_aux p q K Q hC (DD p q K + 2) le_rfl k
  rw [blockPos_last]
  exact hk

private lemma blockPos_add_lt (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hC : SurjWord p q K Q) (t : Fin (DD p q K + 2))
    (r : Fin (blockLetters p q K Q t).length) :
    blockPos p q K Q t.val + r.val < DD p q K + 4 := by
  have hmono : blockPos p q K Q (t.val + 1) ≤ blockPos p q K Q (DD p q K + 2) := by
    unfold blockPos
    split_ifs <;> omega
  rw [blockPos_succ p q K Q hC t, blockPos_last] at hmono
  omega

private lemma candCutVal_blockPos_succ (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hC : SurjWord p q K Q) (t : Fin (DD p q K + 2)) :
    candCutVal p q K Q (blockPos p q K Q (t.val + 1)) = blockEnd p q K Q t := by
  by_cases hlt : t.val + 1 < DD p q K + 2
  · let t' : Fin (DD p q K + 2) := ⟨t.val + 1, hlt⟩
    have h := hC.cut_blockStart t'
    simpa [t', blockStart, blockEnd] using h
  · have ht : t = ⟨DD p q K + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [ht]
    have hpos : blockPos p q K Q ((⟨DD p q K + 1, by omega⟩ : Fin (DD p q K + 2)).val + 1) =
        DD p q K + 4 :=
      blockPos_last p q K Q
    rw [hpos]
    exact hC.cut_last

private lemma candCutVal_block_step (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hB : SurjBlock p q K Q) (hC : SurjWord p q K Q)
    (t : Fin (DD p q K + 2)) (r : Fin (blockLetters p q K Q t).length) :
    blockStart p q K Q t ≤ candCutVal p q K Q (blockPos p q K Q t.val + r.val) ∧
    candCutVal p q K Q (blockPos p q K Q t.val + r.val) ≤
      candCutVal p q K Q (blockPos p q K Q t.val + r.val + 1) ∧
    candCutVal p q K Q (blockPos p q K Q t.val + r.val + 1) ≤ blockEnd p q K Q t := by
  have hlen := hC.blockLetters_len t
  have hsucc := blockPos_succ p q K Q hC t
  have hstart := hC.cut_blockStart t
  have hend := candCutVal_blockPos_succ p q K Q hC t
  have hne01 : splitBlock0 p q K Q ≠ splitBlock1 p q K Q := by
    intro h
    have h0 := hB.s0_par
    have h1 := hB.s1_par
    rw [h] at h0
    omega
  by_cases h0 : t = splitBlock0 p q K Q
  · subst h0
    have hne : splitBlock0 p q K Q ≠ splitBlock1 p q K Q := hne01
    have hl2 : (blockLetters p q K Q (splitBlock0 p q K Q)).length = 2 := by
      simp [hlen, hne]
    have hr : r.val = 0 ∨ r.val = 1 := by omega
    rcases hr with hr0 | hr1
    · rw [hr0, add_zero, hstart, hC.cut_s0]
      exact ⟨le_rfl, hB.s0_mem.1, hB.s0_mem.2⟩
    · rw [hr1, hC.cut_s0]
      have h2 : blockPos p q K Q (splitBlock0 p q K Q).val + 1 + 1 =
          blockPos p q K Q ((splitBlock0 p q K Q).val + 1) := by omega
      rw [h2, hend]
      exact ⟨hB.s0_mem.1, hB.s0_mem.2, le_rfl⟩
  · by_cases h1 : t = splitBlock1 p q K Q
    · subst h1
      have hne : splitBlock1 p q K Q ≠ splitBlock0 p q K Q := hne01.symm
      have hl2 : (blockLetters p q K Q (splitBlock1 p q K Q)).length = 2 := by
        simp [hlen, hne]
      have hr : r.val = 0 ∨ r.val = 1 := by omega
      rcases hr with hr0 | hr1
      · rw [hr0, add_zero, hstart, hC.cut_s1]
        exact ⟨le_rfl, hB.s1_mem.1, hB.s1_mem.2⟩
      · rw [hr1, hC.cut_s1]
        have h2 : blockPos p q K Q (splitBlock1 p q K Q).val + 1 + 1 =
            blockPos p q K Q ((splitBlock1 p q K Q).val + 1) := by omega
        rw [h2, hend]
        exact ⟨hB.s1_mem.1, hB.s1_mem.2, le_rfl⟩
    · have hl1 : (blockLetters p q K Q t).length = 1 := by
        simp [hlen, h0, h1]
      have hr0 : r.val = 0 := by omega
      rw [hr0, add_zero, hstart]
      have h1' : blockPos p q K Q t.val + 1 = blockPos p q K Q (t.val + 1) := by omega
      rw [h1', hend]
      have hle : blockStart p q K Q t ≤ blockEnd p q K Q t :=
        hC.bnd_mono (by simp only [Fin.le_def]; omega)
      exact ⟨le_rfl, hle, le_rfl⟩

private lemma candCutVal_le_succ (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hB : SurjBlock p q K Q) (hC : SurjWord p q K Q) (k : ℕ) (hk : k < DD p q K + 4) :
    candCutVal p q K Q k ≤ candCutVal p q K Q (k + 1) := by
  obtain ⟨t, r, rfl⟩ := exists_block_of_lt p q K Q hC k hk
  exact (candCutVal_block_step p q K Q hB hC t r).2.1

private lemma candCutVal_mono_le (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hB : SurjBlock p q K Q) (hC : SurjWord p q K Q) :
    ∀ d a : ℕ, a + d ≤ DD p q K + 4 → candCutVal p q K Q a ≤ candCutVal p q K Q (a + d)
  | 0, a, _ => le_rfl
  | d + 1, a, had =>
    le_trans
      (candCutVal_mono_le p q K Q hB hC d a (by omega))
      (by
        have hstep := candCutVal_le_succ p q K Q hB hC (a + d) (by omega)
        simpa [Nat.add_assoc] using hstep)

private lemma tableCutCand_mono (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hB : SurjBlock p q K Q) (hC : SurjWord p q K Q) :
    Monotone (tableCutCand p q K Q) := by
  intro i j hij
  have hlen : (tableRedWord p q K (wordIdx p q K Q)).length = DD p q K + 4 := by
    rw [hB.wordIdx_get]
    exact hB.candWord_len
  have hjle : j.val ≤ DD p q K + 4 := by
    have := j.isLt
    omega
  have h := candCutVal_mono_le p q K Q hB hC (j.val - i.val) i.val (by omega)
  have heq : i.val + (j.val - i.val) = j.val := by omega
  rw [heq] at h
  exact h

/-! ## Section 2: Strict interior monotonicity of `bnd` and disjointness -/

private lemma bnd_lt_of_interior (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (a b : Fin (DD p q K + 3)) (ha : 1 ≤ a.val) (hb : b.val ≤ DD p q K + 1)
    (hab : a.val < b.val) :
    bnd p q K Q a < bnd p q K Q b := by
  unfold bnd
  have ha0 : a.val ≠ 0 := by omega
  have ha2 : a.val < DD p q K + 2 := by omega
  have hb0 : b.val ≠ 0 := by omega
  have hb2 : b.val < DD p q K + 2 := by omega
  simp only [ha0, ha2, hb0, hb2, ↓reduceIte]
  exact (interEmb p q K Q).strictMono (by simp only [Fin.lt_def]; omega)

private lemma blockEnd_lt_blockStart_of_same_parity (p q K : ℕ)
    (Q : CartanQuadrupleData (NN p q K))
    (t t' : Fin (DD p q K + 2)) (hpar : t.val % 2 = t'.val % 2) (hlt : t.val < t'.val) :
    blockEnd p q K Q t < blockStart p q K Q t' := by
  unfold blockEnd blockStart
  exact bnd_lt_of_interior p q K Q ⟨t.val + 1, by omega⟩ ⟨t'.val, by omega⟩
    (by dsimp only; omega) (by dsimp only; have := t'.isLt; omega) (by dsimp only; omega)

private lemma tableRedWord_get_some (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hB : SurjBlock p q K Q)
    (j : Fin (tableRedWord p q K (wordIdx p q K Q)).length) :
    (candWord p q K Q).get? j.val =
      some ((tableRedWord p q K (wordIdx p q K Q)).get j) := by
  have h : (tableRedWord p q K (wordIdx p q K Q)).get? j.val =
      some ((tableRedWord p q K (wordIdx p q K Q)).get j) := by
    simp [List.get?_eq_get, j.isLt]
  rw [← hB.wordIdx_get]
  exact h

private lemma blockLetters_get_parity (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (t : Fin (DD p q K + 2)) (r : Fin (blockLetters p q K Q t).length) (l : Fin 4)
    (hl : (blockLetters p q K Q t).get? r.val = some l) :
    (t.val % 2 = 0 ∧ (l = f0 ∨ l = f2)) ∨ (t.val % 2 = 1 ∧ (l = f1 ∨ l = f3)) := by
  unfold blockLetters at hl
  split_ifs at hl with hpar hlt0 heq0 hlt1 heq1
  · left
    refine ⟨hpar, ?_⟩
    rcases r with ⟨rv, hrv⟩
    match rv with
    | 0 => simp at hl; left; exact hl.symm
    | rv + 1 => simp at hl
  · left
    refine ⟨hpar, ?_⟩
    rcases r with ⟨rv, hrv⟩
    match rv with
    | 0 => simp at hl; left; exact hl.symm
    | 1 => simp at hl; right; exact hl.symm
    | rv + 2 => simp at hl
  · left
    refine ⟨hpar, ?_⟩
    rcases r with ⟨rv, hrv⟩
    match rv with
    | 0 => simp at hl; right; exact hl.symm
    | rv + 1 => simp at hl
  · right
    refine ⟨by omega, ?_⟩
    rcases r with ⟨rv, hrv⟩
    match rv with
    | 0 => simp at hl; left; exact hl.symm
    | rv + 1 => simp at hl
  · right
    refine ⟨by omega, ?_⟩
    rcases r with ⟨rv, hrv⟩
    match rv with
    | 0 => simp at hl; left; exact hl.symm
    | 1 => simp at hl; right; exact hl.symm
    | rv + 2 => simp at hl
  · right
    refine ⟨by omega, ?_⟩
    rcases r with ⟨rv, hrv⟩
    match rv with
    | 0 => simp at hl; right; exact hl.symm
    | rv + 1 => simp at hl

private lemma blockLetters_get_inj (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (t : Fin (DD p q K + 2)) (r r' : Fin (blockLetters p q K Q t).length)
    (heq : (blockLetters p q K Q t).get? r.val = (blockLetters p q K Q t).get? r'.val) :
    r = r' := by
  apply Fin.ext
  rcases r with ⟨rv, hrv⟩
  rcases r' with ⟨rv', hrv'⟩
  dsimp only at heq ⊢
  unfold blockLetters at heq hrv hrv'
  split_ifs at heq hrv hrv' with hpar hlt0 heq0 hlt1 heq1
  · simp only [List.length_singleton] at hrv hrv'; omega
  · simp only [List.length_cons, List.length_nil] at hrv hrv'
    have hrv2 : rv = 0 ∨ rv = 1 := by omega
    have hrv2' : rv' = 0 ∨ rv' = 1 := by omega
    rcases hrv2 with rfl | rfl <;> rcases hrv2' with rfl | rfl
    · rfl
    · simp [f0, f2] at heq
    · simp [f0, f2] at heq
    · rfl
  · simp only [List.length_singleton] at hrv hrv'; omega
  · simp only [List.length_singleton] at hrv hrv'; omega
  · simp only [List.length_cons, List.length_nil] at hrv hrv'
    have hrv2 : rv = 0 ∨ rv = 1 := by omega
    have hrv2' : rv' = 0 ∨ rv' = 1 := by omega
    rcases hrv2 with rfl | rfl <;> rcases hrv2' with rfl | rfl
    · rfl
    · simp [f1, f3] at heq
    · simp [f1, f3] at heq
    · rfl
  · simp only [List.length_singleton] at hrv hrv'; omega

private lemma tableCutCand_disjoint (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hB : SurjBlock p q K Q) (hC : SurjWord p q K Q)
    (j j' : Fin (tableRedWord p q K (wordIdx p q K Q)).length)
    (hne : j ≠ j')
    (hget : (tableRedWord p q K (wordIdx p q K Q)).get j =
      (tableRedWord p q K (wordIdx p q K Q)).get j') :
    Disjoint (cutInterval (tableCutCand p q K Q) j)
      (cutInterval (tableCutCand p q K Q) j') := by
  have hlen : (tableRedWord p q K (wordIdx p q K Q)).length = DD p q K + 4 := by
    rw [hB.wordIdx_get]; exact hB.candWord_len
  obtain ⟨t, r, hj⟩ := exists_block_of_lt p q K Q hC j.val (by omega)
  obtain ⟨t', r', hj'⟩ := exists_block_of_lt p q K Q hC j'.val (by omega)
  have hlj : (blockLetters p q K Q t).get? r.val =
      some ((tableRedWord p q K (wordIdx p q K Q)).get j) := by
    rw [← hC.block_get t r, ← hj]
    exact tableRedWord_get_some p q K Q hB j
  have hlj' : (blockLetters p q K Q t').get? r'.val =
      some ((tableRedWord p q K (wordIdx p q K Q)).get j) := by
    rw [hget, ← hC.block_get t' r', ← hj']
    exact tableRedWord_get_some p q K Q hB j'
  have hpar : t.val % 2 = t'.val % 2 := by
    have hp1 := blockLetters_get_parity p q K Q t r _ hlj
    have hp2 := blockLetters_get_parity p q K Q t' r' _ hlj'
    rcases hp1 with ⟨p1, h1 | h1⟩ | ⟨p1, h1 | h1⟩ <;>
      rcases hp2 with ⟨p2, h2 | h2⟩ | ⟨p2, h2 | h2⟩ <;>
      first | omega | (rw [h1] at h2; simp [f0, f1, f2, f3] at h2)
  have htne : t ≠ t' := by
    intro hteq
    subst hteq
    have hreq : r = r' := blockLetters_get_inj p q K Q t r r' (hlj.trans hlj'.symm)
    apply hne
    apply Fin.ext
    rw [hj, hj', hreq]
  have hstep := candCutVal_block_step p q K Q hB hC t r
  have hstep' := candCutVal_block_step p q K Q hB hC t' r'
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [cutInterval, Finset.mem_filter, Finset.mem_univ, true_and, tableCutCand,
    Fin.coe_castSucc, Fin.val_succ] at hx hx'
  rw [hj] at hx
  rw [hj'] at hx'
  rcases lt_or_gt_of_ne (fun h => htne (Fin.ext h)) with hlt | hlt
  · have hlt_bnd := blockEnd_lt_blockStart_of_same_parity p q K Q t t' hpar hlt
    have hx_le : x ≤ blockEnd p q K Q t := le_trans hx.2 hstep.2.2
    have hx_ge : blockStart p q K Q t' ≤ x := le_trans hstep'.1 hx'.1
    exact not_lt.mpr (le_trans hx_ge hx_le) hlt_bnd
  · have hlt_bnd := blockEnd_lt_blockStart_of_same_parity p q K Q t' t hpar.symm hlt
    have hx_le : x ≤ blockEnd p q K Q t' := le_trans hx'.2 hstep'.2.2
    have hx_ge : blockStart p q K Q t ≤ x := le_trans hstep.1 hx.1
    exact not_lt.mpr (le_trans hx_ge hx_le) hlt_bnd

/-! ## Section 3: Block characterization of `Q.1` and `Q.2.1` -/

private lemma downward_closed_fin_iff {n c : ℕ} (S : Finset (Fin n)) (hcard : S.card = c)
    (hdown : ∀ i j : Fin n, i ≤ j → j ∈ S → i ∈ S) (i : Fin n) :
    i ∈ S ↔ i.val < c := by
  have hsub : S ⊆ Finset.univ.filter (fun k : Fin n => k.val < c) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let f : Fin (k.val + 1) → Fin n := fun m => ⟨m.val, by omega⟩
    have hf : Function.Injective f := fun a b hab =>
      Fin.ext (by simpa [f] using congrArg Fin.val hab)
    have himg : (Finset.univ : Finset (Fin (k.val + 1))).image f ⊆ S := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
      exact hdown (f m) k (by simp only [Fin.le_def, f]; omega) hk
    have hle := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin, hcard] at hle
    omega
  have hc_le : c ≤ n := by
    rw [← hcard]
    simpa using Finset.card_le_univ S
  have hTcard : (Finset.univ.filter (fun k : Fin n => k.val < c)).card = c := by
    let g : Fin c → Fin n := fun m => ⟨m.val, by omega⟩
    have hg : Function.Injective g := fun a b hab =>
      Fin.ext (by simpa [g] using congrArg Fin.val hab)
    have hTeq : Finset.univ.filter (fun k : Fin n => k.val < c) =
        (Finset.univ : Finset (Fin c)).image g := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
      constructor
      · intro hk
        exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
      · rintro ⟨m, rfl⟩
        exact m.isLt
    rw [hTeq, Finset.card_image_of_injective _ hg, Finset.card_fin]
  have hSeq : S = Finset.univ.filter (fun k : Fin n => k.val < c) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hTcard, hcard])
  rw [hSeq]
  simp

private lemma mem_interFaces_iff (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hA : SurjStructure p q K Q) (x : Fin (NN p q K)) :
    x ∈ interFaces p q K Q ↔ ∃ i : Fin (DD p q K + 1), interEmb p q K Q i = x := by
  have hemb : interEmb p q K Q = (interFaces p q K Q).orderEmbOfFin hA.card_inter := by
    unfold interEmb
    rw [dif_pos hA.card_inter]
  rw [hemb]
  constructor
  · intro hx
    have hx' : x ∈ Set.range ((interFaces p q K Q).orderEmbOfFin hA.card_inter) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    exact hx'
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem _ hA.card_inter i

private lemma interEmb_lt_iff_lt_card (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hA : SurjStructure p q K Q) (x : Fin (NN p q K)) (i : Fin (DD p q K + 1)) :
    interEmb p q K Q i < x ↔
      i.val < ((interFaces p q K Q).filter (fun y => y < x)).card := by
  let S : Finset (Fin (DD p q K + 1)) :=
    Finset.univ.filter (fun j => interEmb p q K Q j < x)
  have himg : S.image (interEmb p q K Q) = (interFaces p q K Q).filter (fun y => y < x) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(mem_interFaces_iff p q K Q hA _).mpr ⟨j, rfl⟩, hj⟩
    · rintro ⟨hy, hylt⟩
      obtain ⟨j, rfl⟩ := (mem_interFaces_iff p q K Q hA y).mp hy
      exact ⟨j, hylt, rfl⟩
  have hcard : S.card = ((interFaces p q K Q).filter (fun y => y < x)).card := by
    rw [← himg, Finset.card_image_of_injective _ (interEmb p q K Q).injective]
  have hdown : ∀ a b : Fin (DD p q K + 1), a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hb ⊢
    exact lt_of_le_of_lt ((interEmb p q K Q).monotone hab) hb
  have hiff := downward_closed_fin_iff S hcard hdown i
  simpa [S] using hiff

private lemma mem_block_iff_eq_card_of_not_inter (p q K : ℕ)
    (Q : CartanQuadrupleData (NN p q K)) (hA : SurjStructure p q K Q)
    (x : Fin (NN p q K)) (hx : x ∉ interFaces p q K Q) (b : Fin (DD p q K + 2)) :
    (blockStart p q K Q b ≤ x ∧ x ≤ blockEnd p q K Q b) ↔
      b.val = ((interFaces p q K Q).filter (fun y => y < x)).card := by
  set c := ((interFaces p q K Q).filter (fun y => y < x)).card
  have hlt_iff := interEmb_lt_iff_lt_card p q K Q hA x
  constructor
  · rintro ⟨hlo, hhi⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hbc | hcb
    · have hc_le : c ≤ DD p q K + 1 := by
        calc c ≤ (interFaces p q K Q).card := Finset.card_filter_le _ _
        _ = DD p q K + 1 := hA.card_inter
      have hb_lt : b.val < DD p q K + 1 := by omega
      have hend : blockEnd p q K Q b = interEmb p q K Q ⟨b.val, hb_lt⟩ := by
        unfold blockEnd bnd
        have h1 : b.val + 1 ≠ 0 := by omega
        have h2 : b.val + 1 < DD p q K + 2 := by omega
        simp [h1, h2]
      rw [hend] at hhi
      have hlt : interEmb p q K Q ⟨b.val, hb_lt⟩ < x := (hlt_iff ⟨b.val, hb_lt⟩).mpr hbc
      exact not_lt.mpr hhi hlt
    · have hb_pos : 0 < b.val := by omega
      have hb_sub : b.val - 1 < DD p q K + 1 := by have := b.isLt; omega
      have hstart : blockStart p q K Q b = interEmb p q K Q ⟨b.val - 1, hb_sub⟩ := by
        unfold blockStart bnd
        have h1 : b.val ≠ 0 := by omega
        have h2 : b.val < DD p q K + 2 := b.isLt
        simp [h1, h2]
      rw [hstart] at hlo
      have hnotlt : ¬ interEmb p q K Q ⟨b.val - 1, hb_sub⟩ < x := by
        rw [hlt_iff]
        dsimp only
        omega
      have hne_x : interEmb p q K Q ⟨b.val - 1, hb_sub⟩ ≠ x := by
        intro heq
        exact hx ((mem_interFaces_iff p q K Q hA x).mpr ⟨⟨b.val - 1, hb_sub⟩, heq⟩)
      exact hnotlt (lt_of_le_of_ne hlo hne_x)
  · intro hbc
    constructor
    · unfold blockStart bnd
      split_ifs with h0 h2
      · exact Fin.zero_le x
      · dsimp only at h0 h2 ⊢
        exact le_of_lt ((hlt_iff ⟨b.val - 1, by omega⟩).mpr (by dsimp only; omega))
      · dsimp only at h2
        have := b.isLt
        omega
    · unfold blockEnd bnd
      split_ifs with h0 h2
      · dsimp only at h0
        omega
      · dsimp only at h0 h2 ⊢
        have hnotlt : ¬ interEmb p q K Q ⟨b.val + 1 - 1, by omega⟩ < x := by
          rw [hlt_iff]
          dsimp only
          omega
        exact le_of_not_gt hnotlt
      · simp only [Fin.le_def]
        have := x.isLt
        omega

private lemma mem_U_iff_even_block (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hA : SurjStructure p q K Q) (hC : SurjWord p q K Q) (x : Fin (NN p q K)) :
    x ∈ Q.1 ↔
      ∃ t : Fin (DD p q K + 2), t.val % 2 = 0 ∧
        blockStart p q K Q t ≤ x ∧ x ≤ blockEnd p q K Q t := by
  rw [hA.mem_U x]
  by_cases hx : x ∈ interFaces p q K Q
  · simp only [hx, true_or, true_iff]
    obtain ⟨i, rfl⟩ := (mem_interFaces_iff p q K Q hA x).mp hx
    by_cases hp : i.val % 2 = 0
    · refine ⟨⟨i.val, by omega⟩, hp, ?_, ?_⟩
      · have hle : blockStart p q K Q ⟨i.val, by omega⟩ ≤
            blockEnd p q K Q ⟨i.val, by omega⟩ :=
          hC.bnd_mono (by simp only [Fin.le_def]; omega)
        have hend : blockEnd p q K Q ⟨i.val, by omega⟩ = interEmb p q K Q i := by
          unfold blockEnd bnd
          have h1 : i.val + 1 ≠ 0 := by omega
          have h2 : i.val + 1 < DD p q K + 2 := by omega
          simp [h1, h2]
        rw [hend] at hle
        exact hle
      · unfold blockEnd bnd
        have h1 : i.val + 1 ≠ 0 := by omega
        have h2 : i.val + 1 < DD p q K + 2 := by omega
        simp [h1, h2]
    · refine ⟨⟨i.val + 1, by omega⟩, by dsimp only; omega, ?_, ?_⟩
      · unfold blockStart bnd
        have h1 : i.val + 1 ≠ 0 := by omega
        have h2 : i.val + 1 < DD p q K + 2 := by omega
        simp [h1, h2]
      · have hle : blockStart p q K Q ⟨i.val + 1, by omega⟩ ≤
            blockEnd p q K Q ⟨i.val + 1, by omega⟩ :=
          hC.bnd_mono (by simp only [Fin.le_def]; omega)
        have hstart : blockStart p q K Q ⟨i.val + 1, by omega⟩ = interEmb p q K Q i := by
          unfold blockStart bnd
          have h1 : i.val + 1 ≠ 0 := by omega
          have h2 : i.val + 1 < DD p q K + 2 := by omega
          simp [h1, h2]
        rw [hstart] at hle
        exact hle
  · simp only [hx, false_or, Nat.even_iff]
    set c := ((interFaces p q K Q).filter (fun y => y < x)).card
    have hc_le : c ≤ DD p q K + 1 := by
      calc c ≤ (interFaces p q K Q).card := Finset.card_filter_le _ _
      _ = DD p q K + 1 := hA.card_inter
    constructor
    · intro hpar
      refine ⟨⟨c, by omega⟩, hpar, ?_⟩
      exact (mem_block_iff_eq_card_of_not_inter p q K Q hA x hx ⟨c, by omega⟩).mpr rfl
    · rintro ⟨t, htpar, hlo, hhi⟩
      have htc : t.val = c :=
        (mem_block_iff_eq_card_of_not_inter p q K Q hA x hx t).mp ⟨hlo, hhi⟩
      rw [← htc]
      exact htpar

private lemma mem_V_iff_odd_block (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hA : SurjStructure p q K Q) (hC : SurjWord p q K Q) (x : Fin (NN p q K)) :
    x ∈ Q.2.1 ↔
      ∃ t : Fin (DD p q K + 2), t.val % 2 = 1 ∧
        blockStart p q K Q t ≤ x ∧ x ≤ blockEnd p q K Q t := by
  rw [hA.mem_V x]
  by_cases hx : x ∈ interFaces p q K Q
  · simp only [hx, true_or, true_iff]
    obtain ⟨i, rfl⟩ := (mem_interFaces_iff p q K Q hA x).mp hx
    by_cases hp : i.val % 2 = 1
    · refine ⟨⟨i.val, by omega⟩, hp, ?_, ?_⟩
      · have hle : blockStart p q K Q ⟨i.val, by omega⟩ ≤
            blockEnd p q K Q ⟨i.val, by omega⟩ :=
          hC.bnd_mono (by simp only [Fin.le_def]; omega)
        have hend : blockEnd p q K Q ⟨i.val, by omega⟩ = interEmb p q K Q i := by
          unfold blockEnd bnd
          have h1 : i.val + 1 ≠ 0 := by omega
          have h2 : i.val + 1 < DD p q K + 2 := by omega
          simp [h1, h2]
        rw [hend] at hle
        exact hle
      · unfold blockEnd bnd
        have h1 : i.val + 1 ≠ 0 := by omega
        have h2 : i.val + 1 < DD p q K + 2 := by omega
        simp [h1, h2]
    · refine ⟨⟨i.val + 1, by omega⟩, by dsimp only; omega, ?_, ?_⟩
      · unfold blockStart bnd
        have h1 : i.val + 1 ≠ 0 := by omega
        have h2 : i.val + 1 < DD p q K + 2 := by omega
        simp [h1, h2]
      · have hle : blockStart p q K Q ⟨i.val + 1, by omega⟩ ≤
            blockEnd p q K Q ⟨i.val + 1, by omega⟩ :=
          hC.bnd_mono (by simp only [Fin.le_def]; omega)
        have hstart : blockStart p q K Q ⟨i.val + 1, by omega⟩ = interEmb p q K Q i := by
          unfold blockStart bnd
          have h1 : i.val + 1 ≠ 0 := by omega
          have h2 : i.val + 1 < DD p q K + 2 := by omega
          simp [h1, h2]
        rw [hstart] at hle
        exact hle
  · simp only [hx, false_or, Nat.odd_iff]
    set c := ((interFaces p q K Q).filter (fun y => y < x)).card
    have hc_le : c ≤ DD p q K + 1 := by
      calc c ≤ (interFaces p q K Q).card := Finset.card_filter_le _ _
      _ = DD p q K + 1 := hA.card_inter
    constructor
    · intro hpar
      refine ⟨⟨c, by omega⟩, hpar, ?_⟩
      exact (mem_block_iff_eq_card_of_not_inter p q K Q hA x hx ⟨c, by omega⟩).mpr rfl
    · rintro ⟨t, htpar, hlo, hhi⟩
      have htc : t.val = c :=
        (mem_block_iff_eq_card_of_not_inter p q K Q hA x hx t).mp ⟨hlo, hhi⟩
      rw [← htc]
      exact htpar

/-! ## Section 4: Identifying the four `wordUnion` faces and proving `CutValidClaim` -/

private lemma mem_wordUnion_iff_block (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hB : SurjBlock p q K Q) (hC : SurjWord p q K Q) (l : Fin 4) (x : Fin (NN p q K)) :
    x ∈ wordUnion (tableRedWord p q K (wordIdx p q K Q)) (tableCutCand p q K Q) l ↔
      ∃ (t : Fin (DD p q K + 2)) (r : Fin (blockLetters p q K Q t).length),
        (blockLetters p q K Q t).get? r.val = some l ∧
        candCutVal p q K Q (blockPos p q K Q t.val + r.val) ≤ x ∧
        x ≤ candCutVal p q K Q (blockPos p q K Q t.val + r.val + 1) := by
  have hlen : (tableRedWord p q K (wordIdx p q K Q)).length = DD p q K + 4 := by
    rw [hB.wordIdx_get]; exact hB.candWord_len
  simp only [wordUnion, Finset.mem_filter, Finset.mem_univ, true_and, tableCutCand,
    Fin.coe_castSucc, Fin.val_succ]
  constructor
  · rintro ⟨j, hget, hlo, hhi⟩
    obtain ⟨t, r, hj⟩ := exists_block_of_lt p q K Q hC j.val (by omega)
    refine ⟨t, r, ?_, ?_, ?_⟩
    · rw [← hC.block_get t r, ← hj, tableRedWord_get_some p q K Q hB j, hget]
    · simpa [hj] using hlo
    · simpa [hj] using hhi
  · rintro ⟨t, r, hget, hlo, hhi⟩
    have hlt := blockPos_add_lt p q K Q hC t r
    let j : Fin (tableRedWord p q K (wordIdx p q K Q)).length :=
      ⟨blockPos p q K Q t.val + r.val, by omega⟩
    refine ⟨j, ?_, hlo, hhi⟩
    have hs := tableRedWord_get_some p q K Q hB j
    have hb := hC.block_get t r
    have heq : some ((tableRedWord p q K (wordIdx p q K Q)).get j) = some l :=
      hs.symm.trans (hb.trans hget)
    exact Option.some.inj heq

private lemma wordUnion_f0_eq (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hA : SurjStructure p q K Q) (hB : SurjBlock p q K Q) (hC : SurjWord p q K Q) :
    wordUnion (tableRedWord p q K (wordIdx p q K Q)) (tableCutCand p q K Q) f0 = Q.2.2.1 := by
  ext x
  rw [mem_wordUnion_iff_block p q K Q hB hC f0 x, hA.mem_A0 x, mem_U_iff_even_block p q K Q hA hC x]
  constructor
  · rintro ⟨t, r, hget, hlo, hhi⟩
    have hstep := candCutVal_block_step p q K Q hB hC t r
    have hpar : t.val % 2 = 0 := by
      rcases blockLetters_get_parity p q K Q t r f0 hget with ⟨hp, _⟩ | ⟨_, h | h⟩
      · exact hp
      · simp [f0, f1] at h
      · simp [f0, f3] at h
    refine ⟨⟨t, hpar, le_trans hstep.1 hlo, le_trans hhi hstep.2.2⟩, ?_⟩
    have hget' : (if t.val < (splitBlock0 p q K Q).val then [f0]
        else if t.val = (splitBlock0 p q K Q).val then [f0, f2] else [f2]).get? r.val = some f0 := by
      simpa [blockLetters, hpar] using hget
    split_ifs at hget' with hlt0 heq0
    · have hle : blockEnd p q K Q t ≤ blockStart p q K Q (splitBlock0 p q K Q) :=
        hC.bnd_mono (by simp only [Fin.le_def]; omega)
      exact le_trans (le_trans hhi hstep.2.2) (le_trans hle hB.s0_mem.1)
    · have hteq : t = splitBlock0 p q K Q := Fin.ext heq0
      subst hteq
      have hr0 : r.val = 0 := by
        rcases r with ⟨rv, hrv⟩
        match rv with
        | 0 => rfl
        | 1 => simp [f0, f2] at hget'
        | rv + 2 => simp at hget'
      rw [hr0, add_zero, hC.cut_s0] at hhi
      exact hhi
    · rcases r with ⟨rv, hrv⟩
      match rv with
      | 0 => simp [f0, f2] at hget'
      | rv + 1 => simp at hget'
  · rintro ⟨⟨t, hpar, hlo, hhi⟩, hxle⟩
    have hne : t.val ≤ (splitBlock0 p q K Q).val := by
      by_contra hgt
      have hlt : (splitBlock0 p q K Q).val < t.val := by omega
      have hlt_bnd := blockEnd_lt_blockStart_of_same_parity p q K Q
        (splitBlock0 p q K Q) t (by rw [hB.s0_par, hpar]) hlt
      exact not_lt.mpr (le_trans (le_trans hlo hxle) hB.s0_mem.2) hlt_bnd
    rcases lt_or_eq_of_le hne with hlt | heq
    · have hbl : blockLetters p q K Q t = [f0] := by
        unfold blockLetters; simp [hpar, hlt]
      have hlen1 : (blockLetters p q K Q t).length = 1 := by rw [hbl]; rfl
      refine ⟨t, ⟨0, by omega⟩, by simp [hbl], ?_, ?_⟩
      · dsimp only; rw [add_zero, hC.cut_blockStart t]; exact hlo
      · dsimp only
        have hpos1 : blockPos p q K Q t.val + 0 + 1 = blockPos p q K Q (t.val + 1) := by
          rw [blockPos_succ p q K Q hC t, hlen1]
        rw [hpos1, candCutVal_blockPos_succ p q K Q hC t]
        exact hhi
    · have hteq : t = splitBlock0 p q K Q := Fin.ext heq
      subst hteq
      have hbl : blockLetters p q K Q (splitBlock0 p q K Q) = [f0, f2] := by
        unfold blockLetters; simp [hB.s0_par]
      have hlen2 : (blockLetters p q K Q (splitBlock0 p q K Q)).length = 2 := by rw [hbl]; rfl
      refine ⟨splitBlock0 p q K Q, ⟨0, by omega⟩, by simp [hbl], ?_, ?_⟩
      · dsimp only; rw [add_zero, hC.cut_blockStart]; exact hlo
      · dsimp only; rw [add_zero, hC.cut_s0]; exact hxle

private lemma wordUnion_f2_eq (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hA : SurjStructure p q K Q) (hB : SurjBlock p q K Q) (hC : SurjWord p q K Q) :
    wordUnion (tableRedWord p q K (wordIdx p q K Q)) (tableCutCand p q K Q) f2 =
      Q.2.2.2.2.1 := by
  ext x
  rw [mem_wordUnion_iff_block p q K Q hB hC f2 x, hA.mem_B0 x, mem_U_iff_even_block p q K Q hA hC x]
  constructor
  · rintro ⟨t, r, hget, hlo, hhi⟩
    have hstep := candCutVal_block_step p q K Q hB hC t r
    have hpar : t.val % 2 = 0 := by
      rcases blockLetters_get_parity p q K Q t r f2 hget with ⟨hp, _⟩ | ⟨_, h | h⟩
      · exact hp
      · simp [f2, f1] at h
      · simp [f2, f3] at h
    refine ⟨⟨t, hpar, le_trans hstep.1 hlo, le_trans hhi hstep.2.2⟩, ?_⟩
    have hget' : (if t.val < (splitBlock0 p q K Q).val then [f0]
        else if t.val = (splitBlock0 p q K Q).val then [f0, f2] else [f2]).get? r.val = some f2 := by
      simpa [blockLetters, hpar] using hget
    split_ifs at hget' with hlt0 heq0
    · rcases r with ⟨rv, hrv⟩
      match rv with
      | 0 => simp [f0, f2] at hget'
      | rv + 1 => simp at hget'
    · have hteq : t = splitBlock0 p q K Q := Fin.ext heq0
      subst hteq
      have hr1 : r.val = 1 := by
        rcases r with ⟨rv, hrv⟩
        match rv with
        | 0 => simp [f0, f2] at hget'
        | 1 => rfl
        | rv + 2 => simp at hget'
      rw [hr1, hC.cut_s0] at hlo
      exact hlo
    · have hle : blockEnd p q K Q (splitBlock0 p q K Q) ≤ blockStart p q K Q t :=
        hC.bnd_mono (by simp only [Fin.le_def]; omega)
      exact le_trans hB.s0_mem.2 (le_trans hle (le_trans hstep.1 hlo))
  · rintro ⟨⟨t, hpar, hlo, hhi⟩, hxge⟩
    have hne : (splitBlock0 p q K Q).val ≤ t.val := by
      by_contra hlt
      have hlt' : t.val < (splitBlock0 p q K Q).val := by omega
      have hlt_bnd := blockEnd_lt_blockStart_of_same_parity p q K Q
        t (splitBlock0 p q K Q) (by rw [hB.s0_par, hpar]) hlt'
      exact not_lt.mpr (le_trans hB.s0_mem.1 (le_trans hxge hhi)) hlt_bnd
    rcases lt_or_eq_of_le hne with hlt | heq
    · have hnotlt : ¬ t.val < (splitBlock0 p q K Q).val := by omega
      have hneq : t.val ≠ (splitBlock0 p q K Q).val := by omega
      have hbl : blockLetters p q K Q t = [f2] := by
        unfold blockLetters; simp [hpar, hnotlt, hneq]
      have hlen1 : (blockLetters p q K Q t).length = 1 := by rw [hbl]; rfl
      refine ⟨t, ⟨0, by omega⟩, by simp [hbl], ?_, ?_⟩
      · dsimp only; rw [add_zero, hC.cut_blockStart t]; exact hlo
      · dsimp only
        have hpos1 : blockPos p q K Q t.val + 0 + 1 = blockPos p q K Q (t.val + 1) := by
          rw [blockPos_succ p q K Q hC t, hlen1]
        rw [hpos1, candCutVal_blockPos_succ p q K Q hC t]
        exact hhi
    · have hteq : t = splitBlock0 p q K Q := Fin.ext heq.symm
      subst hteq
      have hbl : blockLetters p q K Q (splitBlock0 p q K Q) = [f0, f2] := by
        unfold blockLetters; simp [hB.s0_par]
      have hlen2 : (blockLetters p q K Q (splitBlock0 p q K Q)).length = 2 := by rw [hbl]; rfl
      refine ⟨splitBlock0 p q K Q, ⟨1, by omega⟩, by simp [hbl], ?_, ?_⟩
      · dsimp only; rw [hC.cut_s0]; exact hxge
      · dsimp only
        have hpos2 : blockPos p q K Q (splitBlock0 p q K Q).val + 1 + 1 =
            blockPos p q K Q ((splitBlock0 p q K Q).val + 1) := by
          rw [blockPos_succ p q K Q hC (splitBlock0 p q K Q), hlen2]
        rw [hpos2, candCutVal_blockPos_succ p q K Q hC (splitBlock0 p q K Q)]
        exact hhi

private lemma wordUnion_f1_eq (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hA : SurjStructure p q K Q) (hB : SurjBlock p q K Q) (hC : SurjWord p q K Q) :
    wordUnion (tableRedWord p q K (wordIdx p q K Q)) (tableCutCand p q K Q) f1 =
      Q.2.2.2.1 := by
  ext x
  rw [mem_wordUnion_iff_block p q K Q hB hC f1 x, hA.mem_A1 x, mem_V_iff_odd_block p q K Q hA hC x]
  constructor
  · rintro ⟨t, r, hget, hlo, hhi⟩
    have hstep := candCutVal_block_step p q K Q hB hC t r
    have hpar : t.val % 2 = 1 := by
      rcases blockLetters_get_parity p q K Q t r f1 hget with ⟨_, h | h⟩ | ⟨hp, _⟩
      · simp [f1, f0] at h
      · simp [f1, f2] at h
      · exact hp
    refine ⟨⟨t, hpar, le_trans hstep.1 hlo, le_trans hhi hstep.2.2⟩, ?_⟩
    have hpar0 : t.val % 2 ≠ 0 := by omega
    have hget' : (if t.val < (splitBlock1 p q K Q).val then [f1]
        else if t.val = (splitBlock1 p q K Q).val then [f1, f3] else [f3]).get? r.val = some f1 := by
      simpa [blockLetters, hpar0] using hget
    split_ifs at hget' with hlt1 heq1
    · have hle : blockEnd p q K Q t ≤ blockStart p q K Q (splitBlock1 p q K Q) :=
        hC.bnd_mono (by simp only [Fin.le_def]; omega)
      exact le_trans (le_trans hhi hstep.2.2) (le_trans hle hB.s1_mem.1)
    · have hteq : t = splitBlock1 p q K Q := Fin.ext heq1
      subst hteq
      have hr0 : r.val = 0 := by
        rcases r with ⟨rv, hrv⟩
        match rv with
        | 0 => rfl
        | 1 => simp [f1, f3] at hget'
        | rv + 2 => simp at hget'
      rw [hr0, add_zero, hC.cut_s1] at hhi
      exact hhi
    · rcases r with ⟨rv, hrv⟩
      match rv with
      | 0 => simp [f1, f3] at hget'
      | rv + 1 => simp at hget'
  · rintro ⟨⟨t, hpar, hlo, hhi⟩, hxle⟩
    have hpar0 : t.val % 2 ≠ 0 := by omega
    have hne : t.val ≤ (splitBlock1 p q K Q).val := by
      by_contra hgt
      have hlt : (splitBlock1 p q K Q).val < t.val := by omega
      have hlt_bnd := blockEnd_lt_blockStart_of_same_parity p q K Q
        (splitBlock1 p q K Q) t (by rw [hB.s1_par, hpar]) hlt
      exact not_lt.mpr (le_trans (le_trans hlo hxle) hB.s1_mem.2) hlt_bnd
    rcases lt_or_eq_of_le hne with hlt | heq
    · have hbl : blockLetters p q K Q t = [f1] := by
        unfold blockLetters; simp [hpar0, hlt]
      have hlen1 : (blockLetters p q K Q t).length = 1 := by rw [hbl]; rfl
      refine ⟨t, ⟨0, by omega⟩, by simp [hbl], ?_, ?_⟩
      · dsimp only; rw [add_zero, hC.cut_blockStart t]; exact hlo
      · dsimp only
        have hpos1 : blockPos p q K Q t.val + 0 + 1 = blockPos p q K Q (t.val + 1) := by
          rw [blockPos_succ p q K Q hC t, hlen1]
        rw [hpos1, candCutVal_blockPos_succ p q K Q hC t]
        exact hhi
    · have hteq : t = splitBlock1 p q K Q := Fin.ext heq
      subst hteq
      have hbl : blockLetters p q K Q (splitBlock1 p q K Q) = [f1, f3] := by
        unfold blockLetters; simp [hpar0]
      have hlen2 : (blockLetters p q K Q (splitBlock1 p q K Q)).length = 2 := by rw [hbl]; rfl
      refine ⟨splitBlock1 p q K Q, ⟨0, by omega⟩, by simp [hbl], ?_, ?_⟩
      · dsimp only; rw [add_zero, hC.cut_blockStart]; exact hlo
      · dsimp only; rw [add_zero, hC.cut_s1]; exact hxle

private lemma wordUnion_f3_eq (p q K : ℕ) (Q : CartanQuadrupleData (NN p q K))
    (hA : SurjStructure p q K Q) (hB : SurjBlock p q K Q) (hC : SurjWord p q K Q) :
    wordUnion (tableRedWord p q K (wordIdx p q K Q)) (tableCutCand p q K Q) f3 =
      Q.2.2.2.2.2 := by
  ext x
  rw [mem_wordUnion_iff_block p q K Q hB hC f3 x, hA.mem_B1 x, mem_V_iff_odd_block p q K Q hA hC x]
  constructor
  · rintro ⟨t, r, hget, hlo, hhi⟩
    have hstep := candCutVal_block_step p q K Q hB hC t r
    have hpar : t.val % 2 = 1 := by
      rcases blockLetters_get_parity p q K Q t r f3 hget with ⟨_, h | h⟩ | ⟨hp, _⟩
      · simp [f3, f0] at h
      · simp [f3, f2] at h
      · exact hp
    refine ⟨⟨t, hpar, le_trans hstep.1 hlo, le_trans hhi hstep.2.2⟩, ?_⟩
    have hpar0 : t.val % 2 ≠ 0 := by omega
    have hget' : (if t.val < (splitBlock1 p q K Q).val then [f1]
        else if t.val = (splitBlock1 p q K Q).val then [f1, f3] else [f3]).get? r.val = some f3 := by
      simpa [blockLetters, hpar0] using hget
    split_ifs at hget' with hlt1 heq1
    · rcases r with ⟨rv, hrv⟩
      match rv with
      | 0 => simp [f1, f3] at hget'
      | rv + 1 => simp at hget'
    · have hteq : t = splitBlock1 p q K Q := Fin.ext heq1
      subst hteq
      have hr1 : r.val = 1 := by
        rcases r with ⟨rv, hrv⟩
        match rv with
        | 0 => simp [f1, f3] at hget'
        | 1 => rfl
        | rv + 2 => simp at hget'
      rw [hr1, hC.cut_s1] at hlo
      exact hlo
    · have hle : blockEnd p q K Q (splitBlock1 p q K Q) ≤ blockStart p q K Q t :=
        hC.bnd_mono (by simp only [Fin.le_def]; omega)
      exact le_trans hB.s1_mem.2 (le_trans hle (le_trans hstep.1 hlo))
  · rintro ⟨⟨t, hpar, hlo, hhi⟩, hxge⟩
    have hpar0 : t.val % 2 ≠ 0 := by omega
    have hne : (splitBlock1 p q K Q).val ≤ t.val := by
      by_contra hlt
      have hlt' : t.val < (splitBlock1 p q K Q).val := by omega
      have hlt_bnd := blockEnd_lt_blockStart_of_same_parity p q K Q
        t (splitBlock1 p q K Q) (by rw [hB.s1_par, hpar]) hlt'
      exact not_lt.mpr (le_trans hB.s1_mem.1 (le_trans hxge hhi)) hlt_bnd
    rcases lt_or_eq_of_le hne with hlt | heq
    · have hnotlt : ¬ t.val < (splitBlock1 p q K Q).val := by omega
      have hneq : t.val ≠ (splitBlock1 p q K Q).val := by omega
      have hbl : blockLetters p q K Q t = [f3] := by
        unfold blockLetters; simp [hpar0, hnotlt, hneq]
      have hlen1 : (blockLetters p q K Q t).length = 1 := by rw [hbl]; rfl
      refine ⟨t, ⟨0, by omega⟩, by simp [hbl], ?_, ?_⟩
      · dsimp only; rw [add_zero, hC.cut_blockStart t]; exact hlo
      · dsimp only
        have hpos1 : blockPos p q K Q t.val + 0 + 1 = blockPos p q K Q (t.val + 1) := by
          rw [blockPos_succ p q K Q hC t, hlen1]
        rw [hpos1, candCutVal_blockPos_succ p q K Q hC t]
        exact hhi
    · have hteq : t = splitBlock1 p q K Q := Fin.ext heq.symm
      subst hteq
      have hbl : blockLetters p q K Q (splitBlock1 p q K Q) = [f1, f3] := by
        unfold blockLetters; simp [hpar0]
      have hlen2 : (blockLetters p q K Q (splitBlock1 p q K Q)).length = 2 := by rw [hbl]; rfl
      refine ⟨splitBlock1 p q K Q, ⟨1, by omega⟩, by simp [hbl], ?_, ?_⟩
      · dsimp only; rw [hC.cut_s1]; exact hxge
      · dsimp only
        have hpos2 : blockPos p q K Q (splitBlock1 p q K Q).val + 1 + 1 =
            blockPos p q K Q ((splitBlock1 p q K Q).val + 1) := by
          rw [blockPos_succ p q K Q hC (splitBlock1 p q K Q), hlen2]
        rw [hpos2, candCutVal_blockPos_succ p q K Q hC (splitBlock1 p q K Q)]
        exact hhi

/-- Main theorem for card `M4C1A2B2CD`: the constructed cut vector `tableCutCand`
satisfies `tableRedCutValid` for `tableRedWord p q K (wordIdx p q K Q)`. -/
theorem surj_cut_valid (p q K : ℕ) (_hK : K ≤ p + q) (_hpos : 0 < p + q + K)
    (Q : CartanQuadrupleData (NN p q K))
    (_hQ : tableRedQuadrupleValid p q K Q)
    (hA : SurjStructure p q K Q) (hB : SurjBlock p q K Q) (hC : SurjWord p q K Q) :
    CutValidClaim p q K Q := by
  have hlen : (tableRedWord p q K (wordIdx p q K Q)).length = DD p q K + 4 := by
    rw [hB.wordIdx_get]; exact hB.candWord_len
  refine ⟨tableCutCand_mono p q K Q hB hC, ?_, ?_,
    tableCutCand_disjoint p q K Q hB hC, ?_, ?_, ?_, ?_⟩
  · -- Start endpoint = 0
    change (candCutVal p q K Q 0).val = 0
    have h0 := hC.cut_blockStart ⟨0, by omega⟩
    rw [blockPos_zero] at h0
    rw [h0]
    simp [blockStart, bnd]
  · -- End endpoint = NN p q K - 1
    change (candCutVal p q K Q (tableRedWord p q K (wordIdx p q K Q)).length).val = NN p q K - 1
    rw [hlen, hC.cut_last]
    simp [blockEnd, bnd]
  · rw [wordUnion_f0_eq p q K Q hA hB hC]; exact hA.card_A0
  · rw [wordUnion_f1_eq p q K Q hA hB hC]; exact hA.card_A1
  · rw [wordUnion_f2_eq p q K Q hA hB hC]; exact hA.card_B0
  · rw [wordUnion_f3_eq p q K Q hA hB hC]; exact hA.card_B1

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjCutPart
