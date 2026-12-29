import HopfInvariantOne.Impl.SteenrodSquares.Adem.SurjEvalBase

/-!
# Evaluation of the Surjection Operad on Simplicial Cochains (Forward Cut Map)

Part 4 of `SurjEval`:
- `blockBound`, `ValidCutTriple`, `tripleFA`, `tripleFB`, `tripleCut`
- `wordUnion_tripleCut`, `tripleCut_disjoint`
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Adem

open scoped BigOperators
open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares

/-! ### Part 4: Regular-pair characterization and the `(fA, fB, cut) ↔ (u, v, w)` bijection -/

/-- Endpoint `b` (`0 ≤ b ≤ r + 2`) of the `r + 2` blocks determined by `u : Fin (r + 1) → Fin (m + 1)`. -/
def blockBound {r m : ℕ} (u : Fin (r + 1) → Fin (m + 1)) (b : ℕ) : Fin (m + 1) :=
  if h0 : b = 0 then 0
  else if hlt : b ≤ r + 1 then u ⟨b - 1, by omega⟩
  else Fin.last m

lemma blockBound_mono {r m : ℕ} {u : Fin (r + 1) → Fin (m + 1)} (hu : StrictMono u)
    {b₁ b₂ : ℕ} (h : b₁ ≤ b₂) : blockBound u b₁ ≤ blockBound u b₂ := by
  unfold blockBound
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact le_rfl
  · exact Fin.zero_le _
  · exact Fin.zero_le _
  · omega
  · exact hu.monotone (by show b₁ - 1 ≤ b₂ - 1; omega)
  · exact Fin.le_last _
  · omega
  · omega
  · exact le_rfl

lemma mem_cupIFirstSet_iff_blockBound {r m : ℕ} {u : Fin (r + 1) → Fin (m + 1)} (x : Fin (m + 1)) :
    x ∈ cupIFirstSet r m u ↔
      ∃ k : Fin ((r + 1) / 2 + 1),
        blockBound u (2 * k.1) ≤ x ∧ x ≤ blockBound u (2 * k.1 + 1) := by
  simp only [cupIFirstSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h0 | ⟨j, hj, h1, h2⟩ | ⟨hodd, hlast⟩)
    · refine ⟨⟨0, Nat.succ_pos _⟩, Fin.zero_le x, ?_⟩
      simpa [blockBound] using h0
    · rcases hj with ⟨k, hk⟩
      refine ⟨⟨k + 1, by omega⟩, ?_, ?_⟩
      · have h1' : blockBound u (2 * (k + 1)) = u j.castSucc := by
          unfold blockBound
          rw [dif_neg (by omega), dif_pos (by omega)]
          congr 1; apply Fin.ext; simp; omega
        rw [h1']; exact h1
      · have h2' : blockBound u (2 * (k + 1) + 1) = u j.succ := by
          unfold blockBound
          rw [dif_neg (by omega), dif_pos (by omega)]
          congr 1; apply Fin.ext; simp; omega
        rw [h2']; exact h2
    · rcases hodd with ⟨k, hk⟩
      refine ⟨⟨k + 1, by omega⟩, ?_, ?_⟩
      · have h1' : blockBound u (2 * (k + 1)) = u (Fin.last r) := by
          unfold blockBound
          rw [dif_neg (by omega), dif_pos (by omega)]
          congr 1; apply Fin.ext; simp; omega
        rw [h1']; exact hlast
      · have h2' : blockBound u (2 * (k + 1) + 1) = Fin.last m := by
          unfold blockBound
          rw [dif_neg (by omega), dif_neg (by omega)]
        rw [h2']; exact Fin.le_last x
  · rintro ⟨k, h1, h2⟩
    by_cases hk0 : k.1 = 0
    · left
      rw [hk0] at h2
      simpa [blockBound] using h2
    · by_cases hklast : 2 * k.1 = r + 1
      · right; right
        have hodd : Odd r := ⟨k.1 - 1, by omega⟩
        refine ⟨hodd, ?_⟩
        have h1' : blockBound u (2 * k.1) = u (Fin.last r) := by
          unfold blockBound
          rw [dif_neg (by omega), dif_pos (by omega)]
          congr 1; apply Fin.ext; simp; omega
        rwa [h1'] at h1
      · right; left
        let j : Fin r := ⟨2 * k.1 - 1, by omega⟩
        refine ⟨j, ⟨k.1 - 1, by show 2 * k.1 - 1 = 2 * (k.1 - 1) + 1; omega⟩, ?_, ?_⟩
        · have h1' : blockBound u (2 * k.1) = u j.castSucc := by
            unfold blockBound
            rw [dif_neg (by omega), dif_pos (by omega)]
            congr 1
          rwa [h1'] at h1
        · have h2' : blockBound u (2 * k.1 + 1) = u j.succ := by
            unfold blockBound
            rw [dif_neg (by omega), dif_pos (by omega)]
            congr 1; exact Fin.ext (by dsimp [j]; omega)
          rwa [h2'] at h2

lemma mem_cupISecondSet_iff_blockBound {r m : ℕ} {u : Fin (r + 1) → Fin (m + 1)} (x : Fin (m + 1)) :
    x ∈ cupISecondSet r m u ↔
      ∃ k : Fin (r / 2 + 1),
        blockBound u (2 * k.1 + 1) ≤ x ∧ x ≤ blockBound u (2 * k.1 + 2) := by
  simp only [cupISecondSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j, hj, h1, h2⟩ | ⟨heven, hlast⟩)
    · rcases hj with ⟨k, hk⟩
      refine ⟨⟨k, by omega⟩, ?_, ?_⟩
      · have h1' : blockBound u (2 * k + 1) = u j.castSucc := by
          unfold blockBound
          rw [dif_neg (by omega), dif_pos (by omega)]
          congr 1; apply Fin.ext; simp; omega
        rw [h1']; exact h1
      · have h2' : blockBound u (2 * k + 2) = u j.succ := by
          unfold blockBound
          rw [dif_neg (by omega), dif_pos (by omega)]
          congr 1; apply Fin.ext; simp; omega
        rw [h2']; exact h2
    · rcases heven with ⟨k, hk⟩
      refine ⟨⟨k, by omega⟩, ?_, ?_⟩
      · have h1' : blockBound u (2 * k + 1) = u (Fin.last r) := by
          unfold blockBound
          rw [dif_neg (by omega), dif_pos (by omega)]
          congr 1; apply Fin.ext; simp; omega
        rw [h1']; exact hlast
      · have h2' : blockBound u (2 * k + 2) = Fin.last m := by
          unfold blockBound
          rw [dif_neg (by omega), dif_neg (by omega)]
        rw [h2']; exact Fin.le_last x
  · rintro ⟨k, h1, h2⟩
    by_cases hklast : 2 * k.1 = r
    · right
      have heven : Even r := ⟨k.1, by omega⟩
      refine ⟨heven, ?_⟩
      have h1' : blockBound u (2 * k.1 + 1) = u (Fin.last r) := by
        unfold blockBound
        rw [dif_neg (by omega), dif_pos (by omega)]
        congr 1; apply Fin.ext; simp; omega
      rwa [h1'] at h1
    · left
      let j : Fin r := ⟨2 * k.1, by omega⟩
      refine ⟨j, ⟨k.1, by show 2 * k.1 = k.1 + k.1; omega⟩, ?_, ?_⟩
      · have h1' : blockBound u (2 * k.1 + 1) = u j.castSucc := by
          unfold blockBound
          rw [dif_neg (by omega), dif_pos (by omega)]
          congr 1
        rwa [h1'] at h1
      · have h2' : blockBound u (2 * k.1 + 2) = u j.succ := by
          unfold blockBound
          rw [dif_neg (by omega), dif_pos (by omega)]
          congr 1
        rwa [h2'] at h2

/-- A valid `(u, v, w)` triple for `surjComp22 r s t` on `Fin (m + 1)`. -/
structure ValidCutTriple (r s t m : ℕ) where
  u : Fin (r + 1) → Fin (m + 1)
  v : Fin (s + 1) → Fin (m + 1)
  w : Fin (t + 1) → Fin (m + 1)
  hu : StrictMono u
  hv : StrictMono v
  hw : StrictMono w
  hv_mem : ∀ i, v i ∈ cupIFirstSet r m u
  hw_mem : ∀ j, w j ∈ cupISecondSet r m u

/-- Forward map from a `ValidCutTriple` to `fA : Fin ((r + 1) / 2) → Fin (s + 2)`. -/
noncomputable def tripleFA {r s t m : ℕ} (T : ValidCutTriple r s t m) :
    Fin ((r + 1) / 2) → Fin (s + 2) :=
  fun k => ⟨(Finset.univ.filter fun i : Fin (s + 1) => T.v i ≤ T.u ⟨2 * k.1, by omega⟩).card, by
    have hle := Finset.card_le_univ (Finset.univ.filter fun i : Fin (s + 1) =>
      T.v i ≤ T.u ⟨2 * k.1, by omega⟩)
    rw [Fintype.card_fin] at hle; omega⟩

/-- Forward map from a `ValidCutTriple` to `fB : Fin (r / 2) → Fin (t + 2)`. -/
noncomputable def tripleFB {r s t m : ℕ} (T : ValidCutTriple r s t m) :
    Fin (r / 2) → Fin (t + 2) :=
  fun k => ⟨(Finset.univ.filter fun j : Fin (t + 1) => T.w j ≤ T.u ⟨2 * k.1 + 1, by omega⟩).card, by
    have hle := Finset.card_le_univ (Finset.univ.filter fun j : Fin (t + 1) =>
      T.w j ≤ T.u ⟨2 * k.1 + 1, by omega⟩)
    rw [Fintype.card_fin] at hle; omega⟩

lemma tripleFA_mono {r s t m : ℕ} (T : ValidCutTriple r s t m) : Monotone (tripleFA T) := by
  intro k₁ k₂ hk
  show (Finset.univ.filter fun i : Fin (s + 1) => T.v i ≤ T.u ⟨2 * k₁.1, by omega⟩).card ≤
    (Finset.univ.filter fun i : Fin (s + 1) => T.v i ≤ T.u ⟨2 * k₂.1, by omega⟩).card
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans (T.hu.monotone (by show 2 * k₁.1 ≤ 2 * k₂.1; omega))

lemma tripleFB_mono {r s t m : ℕ} (T : ValidCutTriple r s t m) : Monotone (tripleFB T) := by
  intro k₁ k₂ hk
  show (Finset.univ.filter fun j : Fin (t + 1) => T.w j ≤ T.u ⟨2 * k₁.1 + 1, by omega⟩).card ≤
    (Finset.univ.filter fun j : Fin (t + 1) => T.w j ≤ T.u ⟨2 * k₂.1 + 1, by omega⟩).card
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.trans (T.hu.monotone (by show 2 * k₁.1 + 1 ≤ 2 * k₂.1 + 1; omega))

lemma card_filter_le_of_strictMono {s m : ℕ} {v : Fin (s + 1) → Fin (m + 1)} (hv : StrictMono v)
    (y : Fin (m + 1)) (i : Fin (s + 1)) :
    i.1 < (Finset.univ.filter fun j : Fin (s + 1) => v j ≤ y).card ↔ v i ≤ y := by
  constructor
  · intro hlt
    by_contra hnot
    push_neg at hnot
    have hsub : (Finset.univ.filter fun j : Fin (s + 1) => v j ≤ y) ⊆
        Finset.univ.filter (fun j : Fin (s + 1) => j.1 < i.1) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      have hle : i ≤ j := by show i.1 ≤ j.1; omega
      exact not_lt_of_ge (hv.monotone hle |>.trans hj) hnot
    have hcard : (Finset.univ.filter fun j : Fin (s + 1) => j.1 < i.1).card = i.1 := by
      trans (Finset.range i.1).card
      · refine Finset.card_bij (fun j _ => j.1)
          (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun x hx => ⟨⟨x, by have := Finset.mem_range.mp hx; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
      · exact Finset.card_range i.1
    have := (Finset.card_le_card hsub).trans_eq hcard
    omega
  · intro hle
    have hsub : Finset.univ.filter (fun j : Fin (s + 1) => j.1 ≤ i.1) ⊆
        Finset.univ.filter (fun j : Fin (s + 1) => v j ≤ y) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (hv.monotone hj).trans hle
    have hcard : (Finset.univ.filter fun j : Fin (s + 1) => j.1 ≤ i.1).card = i.1 + 1 := by
      trans (Finset.range (i.1 + 1)).card
      · refine Finset.card_bij (fun j _ => j.1)
          (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
          (fun _ _ _ _ h => Fin.ext h)
          (fun x hx => ⟨⟨x, by have := Finset.mem_range.mp hx; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)⟩, rfl⟩)
      · exact Finset.card_range (i.1 + 1)
    have := (Finset.card_le_card hsub)
    omega

lemma tripleFA_lt_iff {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (k : Fin ((r + 1) / 2)) (i : Fin (s + 1)) :
    i.1 < (tripleFA T k).1 ↔ T.v i ≤ T.u ⟨2 * k.1, by omega⟩ :=
  card_filter_le_of_strictMono T.hv _ i

lemma tripleFB_lt_iff {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (k : Fin (r / 2)) (j : Fin (t + 1)) :
    j.1 < (tripleFB T k).1 ↔ T.w j ≤ T.u ⟨2 * k.1 + 1, by omega⟩ :=
  card_filter_le_of_strictMono T.hw _ j

attribute [irreducible] tripleFA tripleFB

lemma blockBound_mid {r m : ℕ} (u : Fin (r + 1) → Fin (m + 1)) (idx : ℕ)
    (h0 : idx ≠ 0) (hle : idx ≤ r + 1) :
    blockBound u idx = u ⟨idx - 1, by omega⟩ := by
  unfold blockBound; simp only [h0, hle, ↓reduceDIte]

private lemma tripleFA_lo_iff {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (k : Fin ((r + 1) / 2 + 1)) (i : Fin (s + 1)) :
    splitLo (tripleFA T) k ≤ i.1 ↔ blockBound T.u (2 * k.1) ≤ T.v i := by
  by_cases hk0 : k.1 = 0
  · unfold splitLo blockBound
    simp only [hk0, ↓reduceDIte, mul_zero, Nat.zero_le, Fin.zero_le]
  · have h2k0 : 2 * k.1 ≠ 0 := by omega
    have h2kle : 2 * k.1 ≤ r + 1 := by have := k.2; omega
    have hlo_eq : splitLo (tripleFA T) k = (tripleFA T ⟨k.1 - 1, by omega⟩).1 := by
      unfold splitLo; exact dif_neg hk0
    rw [hlo_eq, blockBound_mid T.u (2 * k.1) h2k0 h2kle, ← not_lt, tripleFA_lt_iff]
    constructor
    · intro hgt
      push_neg at hgt
      rcases (mem_cupIFirstSet_iff_blockBound (T.v i)).mp (T.hv_mem i) with ⟨k', hk1, hk2⟩
      have hk'_ge : k.1 ≤ k'.1 := by
        by_contra hlt
        have h1 : 2 * k'.1 + 1 ≠ 0 := by omega
        have h2 : 2 * k'.1 + 1 ≤ r + 1 := by have := k.2; omega
        have hle2 : blockBound T.u (2 * k'.1 + 1) ≤ T.u ⟨2 * (k.1 - 1), by omega⟩ :=
          (blockBound_mid T.u (2 * k'.1 + 1) h1 h2).trans_le
            (T.hu.monotone (Fin.mk_le_mk.mpr (by omega)))
        exact not_le_of_gt hgt (hk2.trans hle2)
      have hle_b : blockBound T.u (2 * k.1) ≤ blockBound T.u (2 * k'.1) :=
        blockBound_mono T.hu (by omega)
      exact (blockBound_mid T.u (2 * k.1) h2k0 h2kle).symm.trans_le (hle_b.trans hk1)
    · intro hge
      push_neg
      have hlt : T.u ⟨2 * (k.1 - 1), by omega⟩ < T.u ⟨2 * k.1 - 1, by omega⟩ :=
        T.hu (Fin.mk_lt_mk.mpr (by omega))
      exact lt_of_lt_of_le hlt hge

private lemma tripleFA_hi_iff {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (k : Fin ((r + 1) / 2 + 1)) (i : Fin (s + 1)) :
    i.1 < splitHi (tripleFA T) k ↔ T.v i ≤ blockBound T.u (2 * k.1 + 1) := by
  by_cases hkm : k.1 = (r + 1) / 2
  · have h1 : i.1 < splitHi (tripleFA T) k := by
      unfold splitHi; rw [dif_pos hkm]; exact i.2
    have h2 : T.v i ≤ blockBound T.u (2 * k.1 + 1) := by
      rcases (mem_cupIFirstSet_iff_blockBound (T.v i)).mp (T.hv_mem i) with ⟨k', _, hk2⟩
      exact hk2.trans (blockBound_mono T.hu (by have := k'.2; omega))
    exact iff_of_true h1 h2
  · unfold splitHi
    rw [dif_neg hkm, tripleFA_lt_iff, blockBound_mid T.u (2 * k.1 + 1) (by omega) (by have := k.2; omega)]
    rfl

/-- For `T : ValidCutTriple`, `i` lies in block `2*k` iff `splitLo (tripleFA T) k ≤ i < splitHi (tripleFA T) k`. -/
lemma tripleFA_range_iff {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (k : Fin ((r + 1) / 2 + 1)) (i : Fin (s + 1)) :
    (splitLo (tripleFA T) k ≤ i.1 ∧ i.1 < splitHi (tripleFA T) k) ↔
      (blockBound T.u (2 * k.1) ≤ T.v i ∧ T.v i ≤ blockBound T.u (2 * k.1 + 1)) :=
  and_congr (tripleFA_lo_iff T k i) (tripleFA_hi_iff T k i)

private lemma tripleFB_lo_iff {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (k : Fin (r / 2 + 1)) (j : Fin (t + 1)) :
    splitLo (tripleFB T) k ≤ j.1 ↔ blockBound T.u (2 * k.1 + 1) ≤ T.w j := by
  by_cases hk0 : k.1 = 0
  · have hlo_eq : splitLo (tripleFB T) k = 0 := by unfold splitLo; exact dif_pos hk0
    rw [hlo_eq, hk0, mul_zero, zero_add]
    refine iff_of_true (Nat.zero_le _) ?_
    rcases (mem_cupISecondSet_iff_blockBound (T.w j)).mp (T.hw_mem j) with ⟨k', hk1, _⟩
    exact (blockBound_mono T.hu (by omega)).trans hk1
  · have h1 : 2 * k.1 + 1 ≠ 0 := by omega
    have h2 : 2 * k.1 + 1 ≤ r + 1 := by have := k.2; omega
    have hlo_eq : splitLo (tripleFB T) k = (tripleFB T ⟨k.1 - 1, by omega⟩).1 := by
      unfold splitLo; exact dif_neg hk0
    rw [hlo_eq, blockBound_mid T.u (2 * k.1 + 1) h1 h2, ← not_lt, tripleFB_lt_iff]
    constructor
    · intro hgt
      push_neg at hgt
      rcases (mem_cupISecondSet_iff_blockBound (T.w j)).mp (T.hw_mem j) with ⟨k', hk1, hk2⟩
      have hk'_ge : k.1 ≤ k'.1 := by
        by_contra hlt
        have hb1 : 2 * k'.1 + 2 ≠ 0 := by omega
        have hb2 : 2 * k'.1 + 2 ≤ r + 1 := by have := k.2; omega
        have hle2 : blockBound T.u (2 * k'.1 + 2) ≤ T.u ⟨2 * (k.1 - 1) + 1, by omega⟩ :=
          (blockBound_mid T.u (2 * k'.1 + 2) hb1 hb2).trans_le
            (T.hu.monotone (Fin.mk_le_mk.mpr (by omega)))
        exact not_le_of_gt hgt (hk2.trans hle2)
      have hle_b : blockBound T.u (2 * k.1 + 1) ≤ blockBound T.u (2 * k'.1 + 1) :=
        blockBound_mono T.hu (by omega)
      exact (blockBound_mid T.u (2 * k.1 + 1) h1 h2).symm.trans_le (hle_b.trans hk1)
    · intro hge
      push_neg
      have hlt : T.u ⟨2 * (k.1 - 1) + 1, by omega⟩ < T.u ⟨2 * k.1 + 1 - 1, by omega⟩ :=
        T.hu (Fin.mk_lt_mk.mpr (by omega))
      exact lt_of_lt_of_le hlt hge

private lemma tripleFB_hi_iff {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (k : Fin (r / 2 + 1)) (j : Fin (t + 1)) :
    j.1 < splitHi (tripleFB T) k ↔ T.w j ≤ blockBound T.u (2 * k.1 + 2) := by
  by_cases hkm : k.1 = r / 2
  · have h1 : j.1 < splitHi (tripleFB T) k := by
      unfold splitHi; rw [dif_pos hkm]; exact j.2
    have h2 : T.w j ≤ blockBound T.u (2 * k.1 + 2) := by
      rcases (mem_cupISecondSet_iff_blockBound (T.w j)).mp (T.hw_mem j) with ⟨k', _, hk2⟩
      exact hk2.trans (blockBound_mono T.hu (by have := k'.2; omega))
    exact iff_of_true h1 h2
  · unfold splitHi
    rw [dif_neg hkm, tripleFB_lt_iff, blockBound_mid T.u (2 * k.1 + 2) (by omega) (by have := k.2; omega)]
    rfl

/-- For `T : ValidCutTriple`, `j` lies in block `2*k+1` iff `splitLo (tripleFB T) k ≤ j < splitHi (tripleFB T) k`. -/
lemma tripleFB_range_iff {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (k : Fin (r / 2 + 1)) (j : Fin (t + 1)) :
    (splitLo (tripleFB T) k ≤ j.1 ∧ j.1 < splitHi (tripleFB T) k) ↔
      (blockBound T.u (2 * k.1 + 1) ≤ T.w j ∧ T.w j ≤ blockBound T.u (2 * k.1 + 2)) :=
  and_congr (tripleFB_lo_iff T k j) (tripleFB_hi_iff T k j)

/-- Build the cut list of length `r + s + t + 5` from a `ValidCutTriple`. -/
noncomputable def tripleBlockCuts {r s t m : ℕ} (T : ValidCutTriple r s t m) (b : Fin (r + 2)) :
    List (Fin (m + 1)) :=
  blockBound T.u b.1 ::
    if h : b.1 % 2 = 0 then
      let k : Fin ((r + 1) / 2 + 1) := ⟨b.1 / 2, by have := b.2; omega⟩
      List.ofFn fun d : Fin (splitHi (tripleFA T) k - splitLo (tripleFA T) k) =>
        T.v ⟨splitLo (tripleFA T) k + d.1, by
          have := splitHi_lt (Nat.succ_pos _) (tripleFA T) k; omega⟩
    else
      let k : Fin (r / 2 + 1) := ⟨b.1 / 2, by have := b.2; omega⟩
      List.ofFn fun d : Fin (splitHi (tripleFB T) k - splitLo (tripleFB T) k) =>
        T.w ⟨splitLo (tripleFB T) k + d.1, by
          have := splitHi_lt (Nat.succ_pos _) (tripleFB T) k; omega⟩

lemma tripleBlockCuts_length {r s t m : ℕ} (T : ValidCutTriple r s t m) (b : Fin (r + 2)) :
    (tripleBlockCuts T b).length = blockLen r s t (tripleFA T) (tripleFB T) b := by
  unfold tripleBlockCuts blockLen
  split_ifs <;> simp

noncomputable def tripleCutList {r s t m : ℕ} (T : ValidCutTriple r s t m) : List (Fin (m + 1)) :=
  ((List.finRange (r + 2)).map (tripleBlockCuts T)).flatten ++ [Fin.last m]

lemma tripleCutList_length {r s t m : ℕ} (T : ValidCutTriple r s t m) :
    (tripleCutList T).length = r + s + t + 5 := by
  unfold tripleCutList
  rw [List.length_append, List.length_singleton, List.length_flatten, List.map_map]
  have hsum : ∀ (l : List (Fin (r + 2))) (g : Fin (r + 2) → ℕ),
      l.Nodup → (l.map g).sum = ∑ b ∈ l.toFinset, g b := by
    intro l g hnd
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1), ih hnd.2]
  rw [hsum _ _ (List.nodup_finRange _)]
  have htoF : (List.finRange (r + 2)).toFinset = Finset.univ := by
    ext b; simp [List.mem_finRange]
  rw [htoF]
  have htot := blockStart_total r s t (tripleFA_mono T) (tripleFB_mono T)
  unfold blockStart at htot
  have hfilt : Finset.univ.filter (fun b : Fin (r + 2) => b.1 < r + 2) = Finset.univ := by
    ext b; simp [b.2]
  rw [hfilt] at htot
  have hcongr : (∑ b : Fin (r + 2), (tripleBlockCuts T b).length) =
      ∑ b : Fin (r + 2), blockLen r s t (tripleFA T) (tripleFB T) b :=
    Finset.sum_congr rfl fun b _ => tripleBlockCuts_length T b
  dsimp [Function.comp]
  rw [hcongr, htot]

/-- The cut vector `Fin (r + s + t + 5) → Fin (m + 1)` associated to `T : ValidCutTriple`. -/
noncomputable def tripleCut {r s t m : ℕ} (T : ValidCutTriple r s t m) :
    Fin (r + s + t + 5) → Fin (m + 1) :=
  fun i => (tripleCutList T)[i.1]'(by rw [tripleCutList_length]; exact i.2)

lemma tripleCut_at_block {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (b : Fin (r + 2)) (d : ℕ) (hd : d < blockLen r s t (tripleFA T) (tripleFB T) b)
    (hidx : blockStart r s t (tripleFA T) (tripleFB T) b.1 + d < r + s + t + 5) :
    tripleCut T ⟨blockStart r s t (tripleFA T) (tripleFB T) b.1 + d, hidx⟩ =
      (tripleBlockCuts T b)[d]'(by rw [tripleBlockCuts_length]; exact hd) := by
  unfold tripleCut tripleCutList
  have hflatlen : (((List.finRange (r + 2)).map (tripleBlockCuts T)).flatten).length = r + s + t + 4 := by
    have := tripleCutList_length T
    unfold tripleCutList at this
    rw [List.length_append, List.length_singleton] at this; omega
  have hlt_tot : blockStart r s t (tripleFA T) (tripleFB T) b.1 + d < r + s + t + 4 := by
    have hsucc := blockStart_succ r s t (tripleFA T) (tripleFB T) b
    have hle : blockStart r s t (tripleFA T) (tripleFB T) (b.1 + 1) ≤
        blockStart r s t (tripleFA T) (tripleFB T) (r + 2) := by
      unfold blockStart
      apply Finset.sum_le_sum_of_subset
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
    rw [blockStart_total r s t (tripleFA_mono T) (tripleFB_mono T)] at hle
    omega
  dsimp only
  rw [List.getElem_append_left (by omega)]
  have hstart : blockStart r s t (tripleFA T) (tripleFB T) b.1 =
      ∑ x ∈ Finset.univ.filter (fun x : Fin (r + 2) => x.1 < b.1), (tripleBlockCuts T x).length := by
    unfold blockStart
    exact Finset.sum_congr rfl fun x _ => (tripleBlockCuts_length T x).symm
  have h1 := getElem_flatten_finRange (tripleBlockCuts T) b d
    (by rw [tripleBlockCuts_length]; exact hd) (by rw [← hstart, hflatlen]; exact hlt_tot)
  convert h1 using 2
  dsimp only; rw [hstart]

lemma tripleCut_at_blockStart {r s t m : ℕ} (T : ValidCutTriple r s t m) (k : ℕ) (hk : k ≤ r + 2)
    (hidx : blockStart r s t (tripleFA T) (tripleFB T) k < r + s + t + 5) :
    tripleCut T ⟨blockStart r s t (tripleFA T) (tripleFB T) k, hidx⟩ = blockBound T.u k := by
  by_cases hlt : k < r + 2
  · have hpos : 0 < blockLen r s t (tripleFA T) (tripleFB T) ⟨k, hlt⟩ := by
      unfold blockLen; split_ifs <;> omega
    have h1 := tripleCut_at_block T ⟨k, hlt⟩ 0 hpos (by simpa using hidx)
    simpa [tripleBlockCuts] using h1
  · have hk_eq : k = r + 2 := by omega
    subst hk_eq
    have htot := blockStart_total r s t (tripleFA_mono T) (tripleFB_mono T)
    unfold tripleCut tripleCutList blockBound
    have hflatlen : (((List.finRange (r + 2)).map (tripleBlockCuts T)).flatten).length = r + s + t + 4 := by
      have := tripleCutList_length T
      unfold tripleCutList at this
      rw [List.length_append, List.length_singleton] at this; omega
    simp only [htot, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      show ¬ (r + 2 ≤ r + 1) by omega]
    rw [List.getElem_append_right (by omega)]
    simp [hflatlen]

attribute [irreducible] tripleCut

/-- Decompose any index `j < r + s + t + 4` uniquely into block `b` and local offset `d < blockLen b`. -/
lemma exists_block_offset (r s t : ℕ)
    {fA : Fin ((r + 1) / 2) → Fin (s + 2)} (hfA : Monotone fA)
    {fB : Fin (r / 2) → Fin (t + 2)} (hfB : Monotone fB)
    (j : ℕ) (hj : j < r + s + t + 4) :
    ∃ (b : Fin (r + 2)) (d : ℕ), d < blockLen r s t fA fB b ∧
      j = blockStart r s t fA fB b.1 + d := by
  let S := Finset.univ.filter (fun b : Fin (r + 2) => blockStart r s t fA fB b.1 ≤ j)
  have hSne : S.Nonempty := ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [blockStart_zero]; exact Nat.zero_le _⟩⟩
  let b := S.max' hSne
  have hb_le : blockStart r s t fA fB b.1 ≤ j := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hb_lt : j < blockStart r s t fA fB (b.1 + 1) := by
    by_cases hlast : b.1 + 1 = r + 2
    · rw [hlast, blockStart_total r s t hfA hfB]; exact hj
    · by_contra hge
      push_neg at hge
      let b' : Fin (r + 2) := ⟨b.1 + 1, by omega⟩
      have hb'mem : b' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      have hmax : b' ≤ b := Finset.le_max' S b' hb'mem
      have : b.1 + 1 ≤ b.1 := hmax
      omega
  rw [blockStart_succ] at hb_lt
  exact ⟨b, j - blockStart r s t fA fB b.1, by omega, by omega⟩

lemma tripleCut_mono {r s t m : ℕ} (T : ValidCutTriple r s t m) : Monotone (tripleCut T) := by
  suffices hstep : ∀ (j : ℕ) (hj : j < r + s + t + 4),
      tripleCut T ⟨j, by omega⟩ ≤ tripleCut T ⟨j + 1, by omega⟩ by
    intro a b hab
    have hgen : ∀ (d : ℕ) (a : ℕ) (ha : a + d < r + s + t + 5),
        tripleCut T ⟨a, by omega⟩ ≤ tripleCut T ⟨a + d, ha⟩ := by
      intro d
      induction d with
      | zero => intro a _; exact le_rfl
      | succ d ih =>
        intro a ha
        exact (ih a (by omega)).trans (hstep (a + d) (by omega))
    have := hgen (b.1 - a.1) a.1 (by have := b.2; omega)
    have heq : (⟨a.1 + (b.1 - a.1), by have := b.2; omega⟩ : Fin (r + s + t + 5)) = b := by
      apply Fin.ext; dsimp; exact Nat.add_sub_of_le hab
    simpa [heq] using this
  intro j hj
  rcases exists_block_offset r s t (tripleFA_mono T) (tripleFB_mono T) j hj with ⟨b, d, hd, rfl⟩
  rw [tripleCut_at_block T b d hd]
  by_cases hd1 : d + 1 < blockLen r s t (tripleFA T) (tripleFB T) b
  · have hadd : (⟨blockStart r s t (tripleFA T) (tripleFB T) b.1 + d + 1, by omega⟩ : Fin (r + s + t + 5)) =
        ⟨blockStart r s t (tripleFA T) (tripleFB T) b.1 + (d + 1), by omega⟩ :=
      Fin.ext (Nat.add_assoc _ _ _)
    rw [hadd, tripleCut_at_block T b (d + 1) hd1]
    unfold tripleBlockCuts
    cases d with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      split_ifs with he
      · simp only [List.getElem_ofFn, add_zero]
        let k : Fin ((r + 1) / 2 + 1) := ⟨b.1 / 2, by have := b.2; omega⟩
        have hlo_lt : splitLo (tripleFA T) k < splitHi (tripleFA T) k := by
          dsimp [blockLen] at hd1; rw [dif_pos he] at hd1; dsimp [k]; omega
        have hmem := (tripleFA_range_iff T k ⟨splitLo (tripleFA T) k, by
          have := splitHi_lt (Nat.succ_pos _) (tripleFA T) k; omega⟩).mp ⟨le_rfl, hlo_lt⟩
        have hb_eq : 2 * k.1 = b.1 := by dsimp [k]; omega
        have hbb : blockBound T.u b.1 = blockBound T.u (2 * k.1) := by rw [hb_eq]
        rw [hbb]; exact hmem.1
      · simp only [List.getElem_ofFn, add_zero]
        let k : Fin (r / 2 + 1) := ⟨b.1 / 2, by have := b.2; omega⟩
        have hlo_lt : splitLo (tripleFB T) k < splitHi (tripleFB T) k := by
          dsimp [blockLen] at hd1; rw [dif_neg he] at hd1; dsimp [k]; omega
        have hmem := (tripleFB_range_iff T k ⟨splitLo (tripleFB T) k, by
          have := splitHi_lt (Nat.succ_pos _) (tripleFB T) k; omega⟩).mp ⟨le_rfl, hlo_lt⟩
        have hb_eq : 2 * k.1 + 1 = b.1 := by dsimp [k]; omega
        have hbb : blockBound T.u b.1 = blockBound T.u (2 * k.1 + 1) := by rw [hb_eq]
        rw [hbb]; exact hmem.1
    | succ d' =>
      simp only [List.getElem_cons_succ]
      split_ifs with he
      · simp only [List.getElem_ofFn]
        exact T.hv.monotone (by show splitLo _ _ + d' ≤ splitLo _ _ + (d' + 1); omega)
      · simp only [List.getElem_ofFn]
        exact T.hw.monotone (by show splitLo _ _ + d' ≤ splitLo _ _ + (d' + 1); omega)
  · have hdeq : blockStart r s t (tripleFA T) (tripleFB T) b.1 + d + 1 =
        blockStart r s t (tripleFA T) (tripleFB T) (b.1 + 1) := by
      rw [blockStart_succ]; omega
    have hidx' : blockStart r s t (tripleFA T) (tripleFB T) (b.1 + 1) < r + s + t + 5 := by
      rw [← hdeq]; omega
    have hright : tripleCut T ⟨blockStart r s t (tripleFA T) (tripleFB T) b.1 + d + 1, by omega⟩ =
        blockBound T.u (b.1 + 1) := by
      convert tripleCut_at_blockStart T (b.1 + 1) (by omega) hidx' using 2
      exact Fin.ext hdeq
    rw [hright]
    unfold tripleBlockCuts
    cases d with
    | zero =>
      simp only [List.getElem_cons_zero]
      exact blockBound_mono T.hu (Nat.le_succ _)
    | succ d' =>
      simp only [List.getElem_cons_succ]
      split_ifs with he
      · simp only [List.getElem_ofFn]
        let k : Fin ((r + 1) / 2 + 1) := ⟨b.1 / 2, by have := b.2; omega⟩
        have hd' : d' + 1 < splitHi (tripleFA T) k - splitLo (tripleFA T) k + 1 := by
          dsimp [blockLen] at hd; rw [dif_pos he] at hd; exact hd
        have hmem := (tripleFA_range_iff T k ⟨splitLo (tripleFA T) k + d', by
          have := splitHi_lt (Nat.succ_pos _) (tripleFA T) k; omega⟩).mp
          ⟨Nat.le_add_right _ _, by dsimp only; omega⟩
        have hb_eq : 2 * k.1 + 1 = b.1 + 1 := by dsimp [k]; omega
        have hbb : blockBound T.u (b.1 + 1) = blockBound T.u (2 * k.1 + 1) := by rw [hb_eq]
        rw [hbb]; exact hmem.2
      · simp only [List.getElem_ofFn]
        let k : Fin (r / 2 + 1) := ⟨b.1 / 2, by have := b.2; omega⟩
        have hd' : d' + 1 < splitHi (tripleFB T) k - splitLo (tripleFB T) k + 1 := by
          dsimp [blockLen] at hd; rw [dif_neg he] at hd; exact hd
        have hmem := (tripleFB_range_iff T k ⟨splitLo (tripleFB T) k + d', by
          have := splitHi_lt (Nat.succ_pos _) (tripleFB T) k; omega⟩).mp
          ⟨Nat.le_add_right _ _, by dsimp only; omega⟩
        have hb_eq : 2 * k.1 + 2 = b.1 + 1 := by dsimp [k]; omega
        have hbb : blockBound T.u (b.1 + 1) = blockBound T.u (2 * k.1 + 2) := by rw [hb_eq]
        rw [hbb]; exact hmem.2

private lemma blockStart_succ_le_total {r s t m : ℕ} (T : ValidCutTriple r s t m) (b : Fin (r + 2)) :
    blockStart r s t (tripleFA T) (tripleFB T) (b.1 + 1) ≤ r + s + t + 4 := by
  rw [← blockStart_total r s t (tripleFA_mono T) (tripleFB_mono T)]
  unfold blockStart
  apply Finset.sum_le_sum_of_subset
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  omega

private lemma tripleCut_lo {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (b : Fin (r + 2)) (d : ℕ) (hd : d < blockLen r s t (tripleFA T) (tripleFB T) b)
    (hidx : blockStart r s t (tripleFA T) (tripleFB T) b.1 + d < r + s + t + 5) :
    tripleCut T ⟨blockStart r s t (tripleFA T) (tripleFB T) b.1 + d, hidx⟩ =
      if h0 : d = 0 then blockBound T.u b.1
      else if he : b.1 % 2 = 0 then
        T.v ⟨splitLo (tripleFA T) ⟨b.1 / 2, by omega⟩ + (d - 1), by
          have := splitHi_lt (Nat.succ_pos _) (tripleFA T) ⟨b.1 / 2, by omega⟩
          dsimp [blockLen] at hd; rw [dif_pos he] at hd; omega⟩
      else
        T.w ⟨splitLo (tripleFB T) ⟨b.1 / 2, by omega⟩ + (d - 1), by
          have := splitHi_lt (Nat.succ_pos _) (tripleFB T) ⟨b.1 / 2, by omega⟩
          dsimp [blockLen] at hd; rw [dif_neg he] at hd; omega⟩ := by
  refine (tripleCut_at_block T b d hd hidx).trans ?_
  unfold tripleBlockCuts
  cases d with
  | zero => rw [dif_pos rfl]; rfl
  | succ d' =>
    rw [dif_neg (Nat.succ_ne_zero d')]
    simp only [List.getElem_cons_succ, Nat.add_sub_cancel]
    dsimp only
    split_ifs with he <;> simp only [List.getElem_ofFn]

private lemma tripleCut_hi {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (b : Fin (r + 2)) (d : ℕ) (hd : d < blockLen r s t (tripleFA T) (tripleFB T) b)
    (hidx : blockStart r s t (tripleFA T) (tripleFB T) b.1 + d + 1 < r + s + t + 5) :
    tripleCut T ⟨blockStart r s t (tripleFA T) (tripleFB T) b.1 + d + 1, hidx⟩ =
      if hlast : d + 1 = blockLen r s t (tripleFA T) (tripleFB T) b then blockBound T.u (b.1 + 1)
      else if he : b.1 % 2 = 0 then
        T.v ⟨splitLo (tripleFA T) ⟨b.1 / 2, by omega⟩ + d, by
          have := splitHi_lt (Nat.succ_pos _) (tripleFA T) ⟨b.1 / 2, by omega⟩
          dsimp [blockLen] at hd hlast; rw [dif_pos he] at hd hlast; omega⟩
      else
        T.w ⟨splitLo (tripleFB T) ⟨b.1 / 2, by omega⟩ + d, by
          have := splitHi_lt (Nat.succ_pos _) (tripleFB T) ⟨b.1 / 2, by omega⟩
          dsimp [blockLen] at hd hlast; rw [dif_neg he] at hd hlast; omega⟩ := by
  by_cases hlast : d + 1 = blockLen r s t (tripleFA T) (tripleFB T) b
  · rw [dif_pos hlast]
    have hdeq : blockStart r s t (tripleFA T) (tripleFB T) b.1 + d + 1 =
        blockStart r s t (tripleFA T) (tripleFB T) (b.1 + 1) := by
      rw [blockStart_succ]; omega
    have hidx' : blockStart r s t (tripleFA T) (tripleFB T) (b.1 + 1) < r + s + t + 5 := by
      rw [← hdeq]; exact hidx
    convert tripleCut_at_blockStart T (b.1 + 1) (by omega) hidx' using 2
    exact Fin.ext hdeq
  · rw [dif_neg hlast]
    have hd1 : d + 1 < blockLen r s t (tripleFA T) (tripleFB T) b := by omega
    have hidx1 : blockStart r s t (tripleFA T) (tripleFB T) b.1 + (d + 1) < r + s + t + 5 := by
      omega
    have h1 := tripleCut_at_block T b (d + 1) hd1 hidx1
    have hadd : (⟨blockStart r s t (tripleFA T) (tripleFB T) b.1 + d + 1, hidx⟩ : Fin (r + s + t + 5)) =
        ⟨blockStart r s t (tripleFA T) (tripleFB T) b.1 + (d + 1), hidx1⟩ :=
      Fin.ext (Nat.add_assoc _ _ _)
    refine (congrArg (tripleCut T) hadd).trans (h1.trans ?_)
    unfold tripleBlockCuts
    simp only [List.getElem_cons_succ]
    dsimp only
    split_ifs with he <;> simp only [List.getElem_ofFn]

private lemma mem_cupI_iff_blockBound_par {k m : ℕ} {v : Fin (k + 1) → Fin (m + 1)}
    (x : Fin (m + 1)) (par : Bool) :
    (if par then x ∈ cupISecondSet k m v else x ∈ cupIFirstSet k m v) ↔
    ∃ i : Fin (k + 2), (i.1 % 2 == 1) = par ∧
      blockBound v i.1 ≤ x ∧ x ≤ blockBound v (i.1 + 1) := by
  cases par
  · simp only [Bool.false_eq_true, ↓reduceIte, mem_cupIFirstSet_iff_blockBound]
    constructor
    · rintro ⟨j, h1, h2⟩
      exact ⟨⟨2 * j.1, by omega⟩, by simp, h1, h2⟩
    · rintro ⟨i, hi, h1, h2⟩
      have he : i.1 % 2 = 0 := by simp at hi; omega
      refine ⟨⟨i.1 / 2, by omega⟩, ?_, ?_⟩
      · simpa [show 2 * (i.1 / 2) = i.1 by omega] using h1
      · simpa [show 2 * (i.1 / 2) + 1 = i.1 + 1 by omega] using h2
  · simp only [↓reduceIte, mem_cupISecondSet_iff_blockBound]
    constructor
    · rintro ⟨j, h1, h2⟩
      exact ⟨⟨2 * j.1 + 1, by omega⟩, by simp, h1, h2⟩
    · rintro ⟨i, hi, h1, h2⟩
      have ho : i.1 % 2 = 1 := by simpa using hi
      refine ⟨⟨i.1 / 2, by omega⟩, ?_, ?_⟩
      · simpa [show 2 * (i.1 / 2) + 1 = i.1 by omega] using h1
      · simpa [show 2 * (i.1 / 2) + 2 = i.1 + 1 by omega] using h2

private lemma tripleCut_lo_to_blockBound_v {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (b : Fin (r + 2)) (he : b.1 % 2 = 0) (d : ℕ)
    (hd : d < blockLen r s t (tripleFA T) (tripleFB T) b)
    (hidx_lt : blockStart r s t (tripleFA T) (tripleFB T) b.1 + d < r + s + t + 5)
    (x : Fin (m + 1))
    (hlo1 : tripleCut T ⟨blockStart r s t (tripleFA T) (tripleFB T) b.1 + d, hidx_lt⟩ ≤ x) :
    blockBound T.v (splitLo (tripleFA T) ⟨b.1 / 2, by have := b.2; omega⟩ + d) ≤ x := by
  let k : Fin ((r + 1) / 2 + 1) := ⟨b.1 / 2, by have := b.2; omega⟩
  let idx := splitLo (tripleFA T) k + d
  have hidx_bound : idx < s + 2 := by
    have := splitHi_lt (Nat.succ_pos _) (tripleFA T) k
    have := splitLo_le_splitHi (Nat.succ_pos _) (tripleFA_mono T) k
    dsimp [blockLen] at hd; rw [dif_pos he] at hd; dsimp [idx, k] at *; omega
  rw [tripleCut_lo T b d hd] at hlo1
  by_cases hd0 : d = 0
  · have hlo2 : blockBound T.u b.1 ≤ x := (dif_pos hd0).symm.trans_le hlo1
    by_cases hidx0 : idx = 0
    · change blockBound T.v idx ≤ x; simp [blockBound, hidx0]
    · have hk0 : k.1 ≠ 0 := by
        intro h
        have hsp : splitLo (tripleFA T) k = 0 := by unfold splitLo; exact dif_pos h
        dsimp [idx] at hidx0; omega
      have hbk : 2 * k.1 = b.1 := by dsimp [k]; omega
      have hprev_lt : idx - 1 < (tripleFA T ⟨k.1 - 1, by omega⟩).1 := by
        have hsp : splitLo (tripleFA T) k = (tripleFA T ⟨k.1 - 1, by omega⟩).1 := by
          unfold splitLo; exact dif_neg hk0
        dsimp [idx]; omega
      have hv_le : T.v ⟨idx - 1, by omega⟩ ≤ T.u ⟨2 * (k.1 - 1), by omega⟩ :=
        (tripleFA_lt_iff T ⟨k.1 - 1, by omega⟩ ⟨idx - 1, by omega⟩).mp hprev_lt
      have hu_le : T.u ⟨2 * (k.1 - 1), by omega⟩ ≤ blockBound T.u b.1 :=
        (T.hu.monotone (by show 2 * (k.1 - 1) ≤ b.1 - 1; omega)).trans_eq
          (blockBound_mid T.u b.1 (by omega) (by have := b.2; omega)).symm
      exact (blockBound_mid T.v idx hidx0 (by omega)).trans_le ((hv_le.trans hu_le).trans hlo2)
  · have hlo2 : T.v ⟨splitLo (tripleFA T) ⟨b.1 / 2, by omega⟩ + (d - 1), by
        have := splitHi_lt (Nat.succ_pos _) (tripleFA T) ⟨b.1 / 2, by omega⟩
        dsimp [blockLen] at hd; rw [dif_pos he] at hd; omega⟩ ≤ x :=
      ((dif_neg hd0).trans (dif_pos he)).symm.trans_le hlo1
    have hidx0 : idx ≠ 0 := by dsimp [idx]; omega
    have hveq : T.v ⟨idx - 1, by omega⟩ =
        T.v ⟨splitLo (tripleFA T) ⟨b.1 / 2, by omega⟩ + (d - 1), by
          have := splitHi_lt (Nat.succ_pos _) (tripleFA T) ⟨b.1 / 2, by omega⟩
          dsimp [blockLen] at hd; rw [dif_pos he] at hd; omega⟩ :=
      congrArg T.v (Fin.ext (by show splitLo (tripleFA T) k + d - 1 = splitLo (tripleFA T) k + (d - 1); omega))
    exact (blockBound_mid T.v idx hidx0 (by omega)).trans_le (hveq.trans_le hlo2)

private lemma tripleCut_hi_to_blockBound_v {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (b : Fin (r + 2)) (he : b.1 % 2 = 0) (d : ℕ)
    (hd : d < blockLen r s t (tripleFA T) (tripleFB T) b)
    (hidx_lt : blockStart r s t (tripleFA T) (tripleFB T) b.1 + d + 1 < r + s + t + 5)
    (x : Fin (m + 1))
    (hhi1 : x ≤ tripleCut T ⟨blockStart r s t (tripleFA T) (tripleFB T) b.1 + d + 1, hidx_lt⟩) :
    x ≤ blockBound T.v (splitLo (tripleFA T) ⟨b.1 / 2, by have := b.2; omega⟩ + d + 1) := by
  let k : Fin ((r + 1) / 2 + 1) := ⟨b.1 / 2, by have := b.2; omega⟩
  let idx := splitLo (tripleFA T) k + d
  have hidx_bound : idx < s + 2 := by
    have := splitHi_lt (Nat.succ_pos _) (tripleFA T) k
    have := splitLo_le_splitHi (Nat.succ_pos _) (tripleFA_mono T) k
    dsimp [blockLen] at hd; rw [dif_pos he] at hd; dsimp [idx, k] at *; omega
  rw [tripleCut_hi T b d hd] at hhi1
  by_cases hlast : d + 1 = blockLen r s t (tripleFA T) (tripleFB T) b
  · have hhi2 : x ≤ blockBound T.u (b.1 + 1) := hhi1.trans_eq (dif_pos hlast)
    by_cases hidx_last : idx + 1 ≤ s + 1
    · have hk_lt : k.1 ≠ (r + 1) / 2 := by
        intro h
        dsimp [blockLen] at hlast; rw [dif_pos he] at hlast
        have hhi_k : splitHi (tripleFA T) k = s + 1 := by
          unfold splitHi; exact dif_pos h
        have hle_k := splitLo_le_splitHi (Nat.succ_pos _) (tripleFA_mono T) k
        dsimp [idx, k] at hidx_last hhi_k hle_k ⊢; omega
      have hidx_eq : idx = (tripleFA T ⟨k.1, by omega⟩).1 := by
        dsimp [blockLen] at hlast; rw [dif_pos he] at hlast
        have hhi_k : splitHi (tripleFA T) k = (tripleFA T ⟨k.1, by omega⟩).1 := by
          unfold splitHi; exact dif_neg hk_lt
        have hle_k := splitLo_le_splitHi (Nat.succ_pos _) (tripleFA_mono T) k
        dsimp [idx, k] at hhi_k hle_k ⊢; omega
      have hv_gt : ¬ (T.v ⟨idx, by omega⟩ ≤ T.u ⟨2 * k.1, by omega⟩) := by
        rw [← tripleFA_lt_iff T ⟨k.1, by omega⟩ ⟨idx, by omega⟩]; dsimp only; omega
      push_neg at hv_gt
      have hb_le : b.1 + 1 ≤ r + 1 := by have := b.2; dsimp [k] at hk_lt; omega
      have hu_eq : blockBound T.u (b.1 + 1) = T.u ⟨2 * k.1, by omega⟩ :=
        (blockBound_mid T.u (b.1 + 1) (by omega) hb_le).trans (congrArg T.u (Fin.ext (by dsimp [k]; omega)))
      exact (hhi2.trans (le_of_lt (hu_eq ▸ hv_gt))).trans_eq
        (blockBound_mid T.v (idx + 1) (by omega) hidx_last).symm
    · unfold blockBound; rw [dif_neg (by omega), dif_neg hidx_last]; exact Fin.le_last x
  · have hhi2 : x ≤ T.v ⟨splitLo (tripleFA T) ⟨b.1 / 2, by omega⟩ + d, by
        have := splitHi_lt (Nat.succ_pos _) (tripleFA T) ⟨b.1 / 2, by omega⟩
        dsimp [blockLen] at hd hlast; rw [dif_pos he] at hd hlast; omega⟩ :=
      hhi1.trans_eq ((dif_neg hlast).trans (dif_pos he))
    have hidx_last : idx + 1 ≤ s + 1 := by
      have := splitHi_lt (Nat.succ_pos _) (tripleFA T) k
      have := splitLo_le_splitHi (Nat.succ_pos _) (tripleFA_mono T) k
      dsimp [blockLen] at hlast hd; rw [dif_pos he] at hlast hd; dsimp [idx, k] at *; omega
    exact hhi2.trans_eq (blockBound_mid T.v (idx + 1) (by omega) hidx_last).symm

private lemma wordUnion_tripleCut_A_mp {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (hlen : (compWord r s t (tripleFA T) (tripleFB T)).length = r + s + t + 4) (par : Bool)
    (x : Fin (m + 1))
    (hx : ∃ j : Fin (compWord r s t (tripleFA T) (tripleFB T)).length,
      (compWord r s t (tripleFA T) (tripleFB T)).get j = (if par then f1 else f0) ∧
      tripleCut T ⟨j.castSucc.1, by omega⟩ ≤ x ∧ x ≤ tripleCut T ⟨j.succ.1, by omega⟩) :
    (∃ k : Fin ((r + 1) / 2 + 1), blockBound T.u (2 * k.1) ≤ x ∧ x ≤ blockBound T.u (2 * k.1 + 1)) ∧
    (∃ i : Fin (s + 2), (i.1 % 2 == 1) = par ∧
      blockBound T.v i.1 ≤ x ∧ x ≤ blockBound T.v (i.1 + 1)) := by
  rcases hx with ⟨j, hj, h1, h2⟩
  rcases exists_block_offset r s t (tripleFA_mono T) (tripleFB_mono T) j.1 (by omega) with ⟨b, d, hd, hjeq⟩
  have hget := compWord_getElem r s t (tripleFA_mono T) (tripleFB_mono T) b d hd (by rw [← hjeq]; exact j.2)
  rw [List.get_eq_getElem] at hj
  have hj' : (compWord r s t (tripleFA T) (tripleFB T))[blockStart r s t (tripleFA T) (tripleFB T) b.1 + d]'(by rw [← hjeq]; exact j.2) =
      if par then f1 else f0 := by
    have heq : ∀ {i₁ i₂ : ℕ} (h : i₁ = i₂) (hi₁ : i₁ < (compWord r s t (tripleFA T) (tripleFB T)).length)
        (hi₂ : i₂ < (compWord r s t (tripleFA T) (tripleFB T)).length),
        (compWord r s t (tripleFA T) (tripleFB T))[i₁]'hi₁ = (compWord r s t (tripleFA T) (tripleFB T))[i₂]'hi₂ := by
      rintro _ _ rfl _ _; rfl
    exact (heq hjeq.symm _ _).trans hj
  rw [hget] at hj'
  have he : b.1 % 2 = 0 := by
    by_contra hne
    rw [dif_neg hne] at hj'
    cases par <;> split_ifs at hj' <;> simp [f0, f1, f2, f3] at hj'
  rw [dif_pos he] at hj'
  let k : Fin ((r + 1) / 2 + 1) := ⟨b.1 / 2, by have := b.2; omega⟩
  have hbk : 2 * k.1 = b.1 := by dsimp [k]; omega
  have hlo_bound : blockBound T.u b.1 ≤ x := by
    have hidx0 : blockStart r s t (tripleFA T) (tripleFB T) b.1 < r + s + t + 5 := by
      have := blockStart_succ r s t (tripleFA T) (tripleFB T) b; omega
    have hm := tripleCut_mono T (a := ⟨blockStart r s t (tripleFA T) (tripleFB T) b.1, hidx0⟩)
      (b := ⟨j.castSucc.1, by omega⟩) (by show blockStart r s t (tripleFA T) (tripleFB T) b.1 ≤ j.1; omega)
    exact (tripleCut_at_blockStart T b.1 (by omega) hidx0).symm.trans_le (hm.trans h1)
  have hhi_bound : x ≤ blockBound T.u (b.1 + 1) := by
    have hidx1 : blockStart r s t (tripleFA T) (tripleFB T) (b.1 + 1) < r + s + t + 5 := by
      have := blockStart_succ_le_total T b; omega
    have hm := tripleCut_mono T (a := ⟨j.succ.1, by omega⟩)
      (b := ⟨blockStart r s t (tripleFA T) (tripleFB T) (b.1 + 1), hidx1⟩)
      (by show j.1 + 1 ≤ blockStart r s t (tripleFA T) (tripleFB T) (b.1 + 1); rw [blockStart_succ]; omega)
    exact (h2.trans hm).trans_eq (tripleCut_at_blockStart T (b.1 + 1) (by omega) hidx1)
  refine ⟨⟨k, by rw [hbk]; exact hlo_bound, by rw [hbk]; exact hhi_bound⟩, ?_⟩
  let idx := splitLo (tripleFA T) k + d
  have hidx_lt : idx < s + 2 := by
    have := splitHi_lt (Nat.succ_pos _) (tripleFA T) k
    have := splitLo_le_splitHi (Nat.succ_pos _) (tripleFA_mono T) k
    dsimp [blockLen] at hd; rw [dif_pos he] at hd; dsimp [idx, k] at *; omega
  refine ⟨⟨idx, hidx_lt⟩, ?_, ?_, ?_⟩
  · by_cases hpar : (splitLo (tripleFA T) k + d) % 2 = 0
    · have hj'' := (if_pos hpar).symm.trans hj'
      cases par
      · simp [idx, hpar]
      · exact absurd hj'' (by decide)
    · have hj'' := (if_neg hpar).symm.trans hj'
      cases par
      · exact absurd hj'' (by decide)
      · simp [idx, show (splitLo (tripleFA T) k + d) % 2 = 1 by omega]
  · exact tripleCut_lo_to_blockBound_v T b he d hd (by omega) x
      ((congrArg (tripleCut T) (Fin.ext hjeq.symm)).trans_le h1)
  · exact tripleCut_hi_to_blockBound_v T b he d hd (by omega) x
      (h2.trans_eq (congrArg (tripleCut T) (Fin.ext (by show j.1 + 1 = blockStart r s t (tripleFA T) (tripleFB T) b.1 + d + 1; omega))))

private lemma wordUnion_tripleCut_A_mpr {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (hlen : (compWord r s t (tripleFA T) (tripleFB T)).length = r + s + t + 4) (par : Bool)
    (x : Fin (m + 1))
    (hx : (∃ k : Fin ((r + 1) / 2 + 1), blockBound T.u (2 * k.1) ≤ x ∧ x ≤ blockBound T.u (2 * k.1 + 1)) ∧
      (∃ i : Fin (s + 2), (i.1 % 2 == 1) = par ∧
        blockBound T.v i.1 ≤ x ∧ x ≤ blockBound T.v (i.1 + 1))) :
    ∃ j : Fin (compWord r s t (tripleFA T) (tripleFB T)).length,
      (compWord r s t (tripleFA T) (tripleFB T)).get j = (if par then f1 else f0) ∧
      tripleCut T ⟨j.castSucc.1, by omega⟩ ≤ x ∧ x ≤ tripleCut T ⟨j.succ.1, by omega⟩ := by
  rcases hx with ⟨⟨k, hk1, hk2⟩, ⟨i, hi_par, hi1, hi2⟩⟩
  let b : Fin (r + 2) := ⟨2 * k.1, by omega⟩
  have he : b.1 % 2 = 0 := by dsimp [b]; omega
  have hlo_le : splitLo (tripleFA T) k ≤ i.1 := by
    unfold splitLo
    split_ifs with hk0
    · exact Nat.zero_le _
    · by_contra hlt
      push_neg at hlt
      have hv_le : T.v ⟨i.1, by omega⟩ ≤ T.u ⟨2 * (k.1 - 1), by omega⟩ :=
        (tripleFA_lt_iff T ⟨k.1 - 1, by omega⟩ ⟨i.1, by omega⟩).mp hlt
      have hi2' : x ≤ T.v ⟨i.1, by omega⟩ :=
        hi2.trans_eq (blockBound_mid T.v (i.1 + 1) (by omega) (by omega))
      have hu_lt : T.u ⟨2 * (k.1 - 1), by omega⟩ < blockBound T.u (2 * k.1) :=
        (T.hu (by show 2 * (k.1 - 1) < 2 * k.1 - 1; omega)).trans_eq
          (blockBound_mid T.u (2 * k.1) (by omega) (by omega)).symm
      exact not_lt_of_ge (hk1.trans (hi2'.trans hv_le)) hu_lt
  have hi_le : i.1 ≤ splitHi (tripleFA T) k := by
    unfold splitHi
    split_ifs with hkm
    · have := i.2; omega
    · by_contra hgt
      push_neg at hgt
      have hv_gt : ¬ (T.v ⟨i.1 - 1, by omega⟩ ≤ T.u ⟨2 * k.1, by omega⟩) := by
        rw [← tripleFA_lt_iff T ⟨k.1, by omega⟩ ⟨i.1 - 1, by omega⟩]; dsimp only; omega
      push_neg at hv_gt
      have hi1' : T.v ⟨i.1 - 1, by omega⟩ ≤ x :=
        (blockBound_mid T.v i.1 (by omega) (by omega)).symm.trans_le hi1
      have hu_eq : blockBound T.u (2 * k.1 + 1) = T.u ⟨2 * k.1, by omega⟩ :=
        blockBound_mid T.u (2 * k.1 + 1) (by omega) (by omega)
      exact not_lt_of_ge (hi1'.trans (hk2.trans (le_of_eq hu_eq))) hv_gt
  let d := i.1 - splitLo (tripleFA T) k
  have hd : d < blockLen r s t (tripleFA T) (tripleFB T) b := by
    dsimp [blockLen, b, d]; rw [dif_pos (by omega)]
    have hk_eq : (⟨2 * k.1 / 2, by omega⟩ : Fin ((r + 1) / 2 + 1)) = k := Fin.ext (by dsimp; omega)
    rw [hk_eq]; omega
  have hj_lt : blockStart r s t (tripleFA T) (tripleFB T) b.1 + d <
      (compWord r s t (tripleFA T) (tripleFB T)).length := by
    rw [hlen]
    have := blockStart_succ r s t (tripleFA T) (tripleFB T) b
    have := blockStart_succ_le_total T b
    omega
  refine ⟨⟨blockStart r s t (tripleFA T) (tripleFB T) b.1 + d, hj_lt⟩, ?_, ?_, ?_⟩
  · rw [List.get_eq_getElem]
    have hget := compWord_getElem r s t (tripleFA_mono T) (tripleFB_mono T) b d hd hj_lt
    rw [hget, dif_pos he]
    have hk_eq : (⟨b.1 / 2, by omega⟩ : Fin ((r + 1) / 2 + 1)) = k := Fin.ext (by dsimp [b]; omega)
    rw [hk_eq, show splitLo (tripleFA T) k + d = i.1 by omega]
    cases par
    · have he' : i.1 % 2 = 0 := by simp at hi_par; omega
      simp [he']
    · have ho' : i.1 % 2 = 1 := by simpa using hi_par
      simp [ho']
  · change tripleCut T ⟨blockStart r s t (tripleFA T) (tripleFB T) b.1 + d, by omega⟩ ≤ x
    rw [tripleCut_lo T b d hd]
    split_ifs with hd0
    · exact hk1
    · have hk_eq : (⟨b.1 / 2, by omega⟩ : Fin ((r + 1) / 2 + 1)) = k := Fin.ext (by dsimp [b]; omega)
      have hsub : splitLo (tripleFA T) k + (d - 1) = i.1 - 1 := by omega
      have hi1' := (blockBound_mid T.v i.1 (by omega) (by omega)).symm.trans_le hi1
      convert hi1' using 2; apply Fin.ext; dsimp; rw [hk_eq, hsub]
  · change x ≤ tripleCut T ⟨blockStart r s t (tripleFA T) (tripleFB T) b.1 + d + 1, by omega⟩
    rw [tripleCut_hi T b d hd]
    split_ifs with hlast
    · exact hk2
    · have hk_eq : (⟨b.1 / 2, by omega⟩ : Fin ((r + 1) / 2 + 1)) = k := Fin.ext (by dsimp [b]; omega)
      have hsub : splitLo (tripleFA T) k + d = i.1 := by omega
      have hi_lt : i.1 < s + 1 := by
        have := splitHi_lt (Nat.succ_pos _) (tripleFA T) k
        dsimp [blockLen] at hlast; rw [dif_pos he] at hlast
        rw [hk_eq] at hlast; omega
      have hi2' := hi2.trans_eq (blockBound_mid T.v (i.1 + 1) (by omega) (by omega))
      convert hi2' using 2; apply Fin.ext; dsimp; rw [hk_eq, hsub]

private lemma wordUnion_tripleCut_A {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (hlen : (compWord r s t (tripleFA T) (tripleFB T)).length = r + s + t + 4) (par : Bool) :
    wordUnion (compWord r s t (tripleFA T) (tripleFB T))
      (fun i => tripleCut T ⟨i.1, by omega⟩) (if par then f1 else f0) =
      cupIFirstSet r m T.u ∩ (if par then cupISecondSet s m T.v else cupIFirstSet s m T.v) := by
  ext x
  simp only [wordUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
  rw [apply_ite (fun S => x ∈ S), mem_cupIFirstSet_iff_blockBound, mem_cupI_iff_blockBound_par x par]
  exact ⟨wordUnion_tripleCut_A_mp T hlen par x, wordUnion_tripleCut_A_mpr T hlen par x⟩

private lemma tripleCut_lo_to_blockBound_w {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (b : Fin (r + 2)) (ho : b.1 % 2 ≠ 0) (d : ℕ)
    (hd : d < blockLen r s t (tripleFA T) (tripleFB T) b)
    (hidx_lt : blockStart r s t (tripleFA T) (tripleFB T) b.1 + d < r + s + t + 5)
    (x : Fin (m + 1))
    (hlo1 : tripleCut T ⟨blockStart r s t (tripleFA T) (tripleFB T) b.1 + d, hidx_lt⟩ ≤ x) :
    blockBound T.w (splitLo (tripleFB T) ⟨b.1 / 2, by have := b.2; omega⟩ + d) ≤ x := by
  let k : Fin (r / 2 + 1) := ⟨b.1 / 2, by have := b.2; omega⟩
  let idx := splitLo (tripleFB T) k + d
  have hidx_bound : idx < t + 2 := by
    have := splitHi_lt (Nat.succ_pos _) (tripleFB T) k
    have := splitLo_le_splitHi (Nat.succ_pos _) (tripleFB_mono T) k
    dsimp [blockLen] at hd; rw [dif_neg ho] at hd; dsimp [idx, k] at *; omega
  rw [tripleCut_lo T b d hd] at hlo1
  by_cases hd0 : d = 0
  · have hlo2 : blockBound T.u b.1 ≤ x := (dif_pos hd0).symm.trans_le hlo1
    by_cases hidx0 : idx = 0
    · change blockBound T.w idx ≤ x; simp [blockBound, hidx0]
    · have hk0 : k.1 ≠ 0 := by
        intro h
        have hsp : splitLo (tripleFB T) k = 0 := by unfold splitLo; exact dif_pos h
        dsimp [idx] at hidx0; omega
      have hbk : 2 * k.1 + 1 = b.1 := by dsimp [k]; omega
      have hprev_lt : idx - 1 < (tripleFB T ⟨k.1 - 1, by omega⟩).1 := by
        have hsp : splitLo (tripleFB T) k = (tripleFB T ⟨k.1 - 1, by omega⟩).1 := by
          unfold splitLo; exact dif_neg hk0
        dsimp [idx]; omega
      have hw_le : T.w ⟨idx - 1, by omega⟩ ≤ T.u ⟨2 * (k.1 - 1) + 1, by omega⟩ :=
        (tripleFB_lt_iff T ⟨k.1 - 1, by omega⟩ ⟨idx - 1, by omega⟩).mp hprev_lt
      have hu_le : T.u ⟨2 * (k.1 - 1) + 1, by omega⟩ ≤ blockBound T.u b.1 :=
        (T.hu.monotone (by show 2 * (k.1 - 1) + 1 ≤ b.1 - 1; omega)).trans_eq
          (blockBound_mid T.u b.1 (by omega) (by have := b.2; omega)).symm
      exact (blockBound_mid T.w idx hidx0 (by omega)).trans_le ((hw_le.trans hu_le).trans hlo2)
  · have hlo2 : T.w ⟨splitLo (tripleFB T) ⟨b.1 / 2, by omega⟩ + (d - 1), by
        have := splitHi_lt (Nat.succ_pos _) (tripleFB T) ⟨b.1 / 2, by omega⟩
        dsimp [blockLen] at hd; rw [dif_neg ho] at hd; omega⟩ ≤ x :=
      ((dif_neg hd0).trans (dif_neg ho)).symm.trans_le hlo1
    have hidx0 : idx ≠ 0 := by dsimp [idx]; omega
    have hweq : T.w ⟨idx - 1, by omega⟩ =
        T.w ⟨splitLo (tripleFB T) ⟨b.1 / 2, by omega⟩ + (d - 1), by
          have := splitHi_lt (Nat.succ_pos _) (tripleFB T) ⟨b.1 / 2, by omega⟩
          dsimp [blockLen] at hd; rw [dif_neg ho] at hd; omega⟩ :=
      congrArg T.w (Fin.ext (by show splitLo (tripleFB T) k + d - 1 = splitLo (tripleFB T) k + (d - 1); omega))
    exact (blockBound_mid T.w idx hidx0 (by omega)).trans_le (hweq.trans_le hlo2)

private lemma tripleCut_hi_to_blockBound_w {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (b : Fin (r + 2)) (ho : b.1 % 2 ≠ 0) (d : ℕ)
    (hd : d < blockLen r s t (tripleFA T) (tripleFB T) b)
    (hidx_lt : blockStart r s t (tripleFA T) (tripleFB T) b.1 + d + 1 < r + s + t + 5)
    (x : Fin (m + 1))
    (hhi1 : x ≤ tripleCut T ⟨blockStart r s t (tripleFA T) (tripleFB T) b.1 + d + 1, hidx_lt⟩) :
    x ≤ blockBound T.w (splitLo (tripleFB T) ⟨b.1 / 2, by have := b.2; omega⟩ + d + 1) := by
  let k : Fin (r / 2 + 1) := ⟨b.1 / 2, by have := b.2; omega⟩
  let idx := splitLo (tripleFB T) k + d
  have hidx_bound : idx < t + 2 := by
    have := splitHi_lt (Nat.succ_pos _) (tripleFB T) k
    have := splitLo_le_splitHi (Nat.succ_pos _) (tripleFB_mono T) k
    dsimp [blockLen] at hd; rw [dif_neg ho] at hd; dsimp [idx, k] at *; omega
  rw [tripleCut_hi T b d hd] at hhi1
  by_cases hlast : d + 1 = blockLen r s t (tripleFA T) (tripleFB T) b
  · have hhi2 : x ≤ blockBound T.u (b.1 + 1) := hhi1.trans_eq (dif_pos hlast)
    by_cases hidx_last : idx + 1 ≤ t + 1
    · have hk_lt : k.1 ≠ r / 2 := by
        intro h
        dsimp [blockLen] at hlast; rw [dif_neg ho] at hlast
        have hhi_k : splitHi (tripleFB T) k = t + 1 := by
          unfold splitHi; exact dif_pos h
        have hle_k := splitLo_le_splitHi (Nat.succ_pos _) (tripleFB_mono T) k
        dsimp [idx, k] at hidx_last hhi_k hle_k ⊢; omega
      have hidx_eq : idx = (tripleFB T ⟨k.1, by omega⟩).1 := by
        dsimp [blockLen] at hlast; rw [dif_neg ho] at hlast
        have hhi_k : splitHi (tripleFB T) k = (tripleFB T ⟨k.1, by omega⟩).1 := by
          unfold splitHi; exact dif_neg hk_lt
        have hle_k := splitLo_le_splitHi (Nat.succ_pos _) (tripleFB_mono T) k
        dsimp [idx, k] at hhi_k hle_k ⊢; omega
      have hw_gt : ¬ (T.w ⟨idx, by omega⟩ ≤ T.u ⟨2 * k.1 + 1, by omega⟩) := by
        rw [← tripleFB_lt_iff T ⟨k.1, by omega⟩ ⟨idx, by omega⟩]; dsimp only; omega
      push_neg at hw_gt
      have hb_le : b.1 + 1 ≤ r + 1 := by have := b.2; dsimp [k] at hk_lt; omega
      have hu_eq : blockBound T.u (b.1 + 1) = T.u ⟨2 * k.1 + 1, by omega⟩ :=
        (blockBound_mid T.u (b.1 + 1) (by omega) hb_le).trans (congrArg T.u (Fin.ext (by dsimp [k]; omega)))
      exact (hhi2.trans (le_of_lt (hu_eq ▸ hw_gt))).trans_eq
        (blockBound_mid T.w (idx + 1) (by omega) hidx_last).symm
    · unfold blockBound; rw [dif_neg (by omega), dif_neg hidx_last]; exact Fin.le_last x
  · have hhi2 : x ≤ T.w ⟨splitLo (tripleFB T) ⟨b.1 / 2, by omega⟩ + d, by
        have := splitHi_lt (Nat.succ_pos _) (tripleFB T) ⟨b.1 / 2, by omega⟩
        dsimp [blockLen] at hd hlast; rw [dif_neg ho] at hd hlast; omega⟩ :=
      hhi1.trans_eq ((dif_neg hlast).trans (dif_neg ho))
    have hidx_last : idx + 1 ≤ t + 1 := by
      have := splitHi_lt (Nat.succ_pos _) (tripleFB T) k
      have := splitLo_le_splitHi (Nat.succ_pos _) (tripleFB_mono T) k
      dsimp [blockLen] at hlast hd; rw [dif_neg ho] at hlast hd; dsimp [idx, k] at *; omega
    exact hhi2.trans_eq (blockBound_mid T.w (idx + 1) (by omega) hidx_last).symm

private lemma wordUnion_tripleCut_B_mp {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (hlen : (compWord r s t (tripleFA T) (tripleFB T)).length = r + s + t + 4) (par : Bool)
    (x : Fin (m + 1))
    (hx : ∃ j : Fin (compWord r s t (tripleFA T) (tripleFB T)).length,
      (compWord r s t (tripleFA T) (tripleFB T)).get j = (if par then f3 else f2) ∧
      tripleCut T ⟨j.castSucc.1, by omega⟩ ≤ x ∧ x ≤ tripleCut T ⟨j.succ.1, by omega⟩) :
    (∃ k : Fin (r / 2 + 1), blockBound T.u (2 * k.1 + 1) ≤ x ∧ x ≤ blockBound T.u (2 * k.1 + 2)) ∧
    (∃ i : Fin (t + 2), (i.1 % 2 == 1) = par ∧
      blockBound T.w i.1 ≤ x ∧ x ≤ blockBound T.w (i.1 + 1)) := by
  rcases hx with ⟨j, hj, h1, h2⟩
  rcases exists_block_offset r s t (tripleFA_mono T) (tripleFB_mono T) j.1 (by omega) with ⟨b, d, hd, hjeq⟩
  have hget := compWord_getElem r s t (tripleFA_mono T) (tripleFB_mono T) b d hd (by rw [← hjeq]; exact j.2)
  rw [List.get_eq_getElem] at hj
  have hj' : (compWord r s t (tripleFA T) (tripleFB T))[blockStart r s t (tripleFA T) (tripleFB T) b.1 + d]'(by rw [← hjeq]; exact j.2) =
      if par then f3 else f2 := by
    have heq : ∀ {i₁ i₂ : ℕ} (h : i₁ = i₂) (hi₁ : i₁ < (compWord r s t (tripleFA T) (tripleFB T)).length)
        (hi₂ : i₂ < (compWord r s t (tripleFA T) (tripleFB T)).length),
        (compWord r s t (tripleFA T) (tripleFB T))[i₁]'hi₁ = (compWord r s t (tripleFA T) (tripleFB T))[i₂]'hi₂ := by
      rintro _ _ rfl _ _; rfl
    exact (heq hjeq.symm _ _).trans hj
  rw [hget] at hj'
  have ho : b.1 % 2 ≠ 0 := by
    intro he
    rw [dif_pos he] at hj'
    cases par <;> split_ifs at hj' <;> simp [f0, f1, f2, f3] at hj'
  rw [dif_neg ho] at hj'
  let k : Fin (r / 2 + 1) := ⟨b.1 / 2, by have := b.2; omega⟩
  have hbk : 2 * k.1 + 1 = b.1 := by dsimp [k]; omega
  have hlo_bound : blockBound T.u b.1 ≤ x := by
    have hidx0 : blockStart r s t (tripleFA T) (tripleFB T) b.1 < r + s + t + 5 := by
      have := blockStart_succ r s t (tripleFA T) (tripleFB T) b; omega
    have hm := tripleCut_mono T (a := ⟨blockStart r s t (tripleFA T) (tripleFB T) b.1, hidx0⟩)
      (b := ⟨j.castSucc.1, by omega⟩) (by show blockStart r s t (tripleFA T) (tripleFB T) b.1 ≤ j.1; omega)
    exact (tripleCut_at_blockStart T b.1 (by omega) hidx0).symm.trans_le (hm.trans h1)
  have hhi_bound : x ≤ blockBound T.u (b.1 + 1) := by
    have hidx1 : blockStart r s t (tripleFA T) (tripleFB T) (b.1 + 1) < r + s + t + 5 := by
      have := blockStart_succ_le_total T b; omega
    have hm := tripleCut_mono T (a := ⟨j.succ.1, by omega⟩)
      (b := ⟨blockStart r s t (tripleFA T) (tripleFB T) (b.1 + 1), hidx1⟩)
      (by show j.1 + 1 ≤ blockStart r s t (tripleFA T) (tripleFB T) (b.1 + 1); rw [blockStart_succ]; omega)
    exact (h2.trans hm).trans_eq (tripleCut_at_blockStart T (b.1 + 1) (by omega) hidx1)
  refine ⟨⟨k, by rw [hbk]; exact hlo_bound, by rw [show 2 * k.1 + 2 = b.1 + 1 by omega]; exact hhi_bound⟩, ?_⟩
  let idx := splitLo (tripleFB T) k + d
  have hidx_lt : idx < t + 2 := by
    have := splitHi_lt (Nat.succ_pos _) (tripleFB T) k
    have := splitLo_le_splitHi (Nat.succ_pos _) (tripleFB_mono T) k
    dsimp [blockLen] at hd; rw [dif_neg ho] at hd; dsimp [idx, k] at *; omega
  refine ⟨⟨idx, hidx_lt⟩, ?_, ?_, ?_⟩
  · by_cases hpar : (splitLo (tripleFB T) k + d) % 2 = 0
    · have hj'' := (if_pos hpar).symm.trans hj'
      cases par
      · simp [idx, hpar]
      · exact absurd hj'' (by decide)
    · have hj'' := (if_neg hpar).symm.trans hj'
      cases par
      · exact absurd hj'' (by decide)
      · simp [idx, show (splitLo (tripleFB T) k + d) % 2 = 1 by omega]
  · exact tripleCut_lo_to_blockBound_w T b ho d hd (by omega) x
      ((congrArg (tripleCut T) (Fin.ext hjeq.symm)).trans_le h1)
  · exact tripleCut_hi_to_blockBound_w T b ho d hd (by omega) x
      (h2.trans_eq (congrArg (tripleCut T) (Fin.ext (by show j.1 + 1 = blockStart r s t (tripleFA T) (tripleFB T) b.1 + d + 1; omega))))

private lemma wordUnion_tripleCut_B_mpr {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (hlen : (compWord r s t (tripleFA T) (tripleFB T)).length = r + s + t + 4) (par : Bool)
    (x : Fin (m + 1))
    (hx : (∃ k : Fin (r / 2 + 1), blockBound T.u (2 * k.1 + 1) ≤ x ∧ x ≤ blockBound T.u (2 * k.1 + 2)) ∧
      (∃ i : Fin (t + 2), (i.1 % 2 == 1) = par ∧
        blockBound T.w i.1 ≤ x ∧ x ≤ blockBound T.w (i.1 + 1))) :
    ∃ j : Fin (compWord r s t (tripleFA T) (tripleFB T)).length,
      (compWord r s t (tripleFA T) (tripleFB T)).get j = (if par then f3 else f2) ∧
      tripleCut T ⟨j.castSucc.1, by omega⟩ ≤ x ∧ x ≤ tripleCut T ⟨j.succ.1, by omega⟩ := by
  rcases hx with ⟨⟨k, hk1, hk2⟩, ⟨i, hi_par, hi1, hi2⟩⟩
  let b : Fin (r + 2) := ⟨2 * k.1 + 1, by omega⟩
  have ho : b.1 % 2 ≠ 0 := by dsimp [b]; omega
  have hlo_le : splitLo (tripleFB T) k ≤ i.1 := by
    unfold splitLo
    split_ifs with hk0
    · exact Nat.zero_le _
    · by_contra hlt
      push_neg at hlt
      have hw_le : T.w ⟨i.1, by omega⟩ ≤ T.u ⟨2 * (k.1 - 1) + 1, by omega⟩ :=
        (tripleFB_lt_iff T ⟨k.1 - 1, by omega⟩ ⟨i.1, by omega⟩).mp hlt
      have hi2' : x ≤ T.w ⟨i.1, by omega⟩ :=
        hi2.trans_eq (blockBound_mid T.w (i.1 + 1) (by omega) (by omega))
      have hu_lt : T.u ⟨2 * (k.1 - 1) + 1, by omega⟩ < blockBound T.u (2 * k.1 + 1) :=
        (T.hu (by show 2 * (k.1 - 1) + 1 < 2 * k.1 + 1 - 1; omega)).trans_eq
          (blockBound_mid T.u (2 * k.1 + 1) (by omega) (by omega)).symm
      exact not_lt_of_ge (hk1.trans (hi2'.trans hw_le)) hu_lt
  have hi_le : i.1 ≤ splitHi (tripleFB T) k := by
    unfold splitHi
    split_ifs with hkm
    · have := i.2; omega
    · by_contra hgt
      push_neg at hgt
      have hw_gt : ¬ (T.w ⟨i.1 - 1, by omega⟩ ≤ T.u ⟨2 * k.1 + 1, by omega⟩) := by
        rw [← tripleFB_lt_iff T ⟨k.1, by omega⟩ ⟨i.1 - 1, by omega⟩]; dsimp only; omega
      push_neg at hw_gt
      have hi1' : T.w ⟨i.1 - 1, by omega⟩ ≤ x :=
        (blockBound_mid T.w i.1 (by omega) (by omega)).symm.trans_le hi1
      have hu_eq : blockBound T.u (2 * k.1 + 2) = T.u ⟨2 * k.1 + 1, by omega⟩ :=
        blockBound_mid T.u (2 * k.1 + 2) (by omega) (by omega)
      exact not_lt_of_ge (hi1'.trans (hk2.trans (le_of_eq hu_eq))) hw_gt
  let d := i.1 - splitLo (tripleFB T) k
  have hd : d < blockLen r s t (tripleFA T) (tripleFB T) b := by
    dsimp [blockLen, b, d]; rw [dif_neg (by omega)]
    have hk_eq : (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin (r / 2 + 1)) = k := Fin.ext (by dsimp; omega)
    rw [hk_eq]; omega
  have hj_lt : blockStart r s t (tripleFA T) (tripleFB T) b.1 + d <
      (compWord r s t (tripleFA T) (tripleFB T)).length := by
    rw [hlen]
    have := blockStart_succ r s t (tripleFA T) (tripleFB T) b
    have := blockStart_succ_le_total T b
    omega
  refine ⟨⟨blockStart r s t (tripleFA T) (tripleFB T) b.1 + d, hj_lt⟩, ?_, ?_, ?_⟩
  · rw [List.get_eq_getElem]
    have hget := compWord_getElem r s t (tripleFA_mono T) (tripleFB_mono T) b d hd hj_lt
    rw [hget, dif_neg ho]
    have hk_eq : (⟨b.1 / 2, by omega⟩ : Fin (r / 2 + 1)) = k := Fin.ext (by dsimp [b]; omega)
    rw [hk_eq, show splitLo (tripleFB T) k + d = i.1 by omega]
    cases par
    · have he' : i.1 % 2 = 0 := by simp at hi_par; omega
      simp [he']
    · have ho' : i.1 % 2 = 1 := by simpa using hi_par
      simp [ho']
  · change tripleCut T ⟨blockStart r s t (tripleFA T) (tripleFB T) b.1 + d, by omega⟩ ≤ x
    rw [tripleCut_lo T b d hd]
    by_cases hd0 : d = 0
    · rw [dif_pos hd0]; exact hk1
    · rw [dif_neg hd0, dif_neg ho]
      have hk_eq : (⟨b.1 / 2, by omega⟩ : Fin (r / 2 + 1)) = k := Fin.ext (by dsimp [b]; omega)
      have hsub : splitLo (tripleFB T) k + (d - 1) = i.1 - 1 := by omega
      have hi1' := (blockBound_mid T.w i.1 (by omega) (by omega)).symm.trans_le hi1
      exact (congrArg T.w (Fin.ext (by dsimp only; rw [hk_eq, hsub]))).trans_le hi1'
  · change x ≤ tripleCut T ⟨blockStart r s t (tripleFA T) (tripleFB T) b.1 + d + 1, by omega⟩
    rw [tripleCut_hi T b d hd]
    by_cases hlast : d + 1 = blockLen r s t (tripleFA T) (tripleFB T) b
    · rw [dif_pos hlast]; exact hk2
    · rw [dif_neg hlast, dif_neg ho]
      have hk_eq : (⟨b.1 / 2, by omega⟩ : Fin (r / 2 + 1)) = k := Fin.ext (by dsimp [b]; omega)
      have hsub : splitLo (tripleFB T) k + d = i.1 := by omega
      have hi_lt : i.1 < t + 1 := by
        have := splitHi_lt (Nat.succ_pos _) (tripleFB T) k
        dsimp [blockLen] at hlast; rw [dif_neg ho] at hlast
        rw [hk_eq] at hlast; omega
      have hi2' := hi2.trans_eq (blockBound_mid T.w (i.1 + 1) (by omega) (by omega))
      exact hi2'.trans_eq (congrArg T.w (Fin.ext (by dsimp only; rw [hk_eq, hsub]; omega))).symm

private lemma wordUnion_tripleCut_B {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (hlen : (compWord r s t (tripleFA T) (tripleFB T)).length = r + s + t + 4) (par : Bool) :
    wordUnion (compWord r s t (tripleFA T) (tripleFB T))
      (fun i => tripleCut T ⟨i.1, by omega⟩) (if par then f3 else f2) =
      cupISecondSet r m T.u ∩ (if par then cupISecondSet t m T.w else cupIFirstSet t m T.w) := by
  ext x
  simp only [wordUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
  rw [apply_ite (fun S => x ∈ S), mem_cupISecondSet_iff_blockBound, mem_cupI_iff_blockBound_par x par]
  exact ⟨wordUnion_tripleCut_B_mp T hlen par x, wordUnion_tripleCut_B_mpr T hlen par x⟩

/-- `wordUnion` of `compWord` at `tripleCut T` equals the exact nested `cupIFirstSet`/`cupISecondSet` intersections! -/
lemma wordUnion_tripleCut {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (hlen : (compWord r s t (tripleFA T) (tripleFB T)).length = r + s + t + 4) :
    let cut' : Fin ((compWord r s t (tripleFA T) (tripleFB T)).length + 1) → Fin (m + 1) :=
      fun i => tripleCut T ⟨i.1, by omega⟩
    wordUnion (compWord r s t (tripleFA T) (tripleFB T)) cut' f0 =
      cupIFirstSet r m T.u ∩ cupIFirstSet s m T.v ∧
    wordUnion (compWord r s t (tripleFA T) (tripleFB T)) cut' f1 =
      cupIFirstSet r m T.u ∩ cupISecondSet s m T.v ∧
    wordUnion (compWord r s t (tripleFA T) (tripleFB T)) cut' f2 =
      cupISecondSet r m T.u ∩ cupIFirstSet t m T.w ∧
    wordUnion (compWord r s t (tripleFA T) (tripleFB T)) cut' f3 =
      cupISecondSet r m T.u ∩ cupISecondSet t m T.w :=
  ⟨by simpa using wordUnion_tripleCut_A T hlen false,
   by simpa using wordUnion_tripleCut_A T hlen true,
   by simpa using wordUnion_tripleCut_B T hlen false,
   by simpa using wordUnion_tripleCut_B T hlen true⟩

/-- Disjointness of same-label intervals for `tripleCut T`. -/
lemma tripleCut_disjoint {r s t m : ℕ} (T : ValidCutTriple r s t m)
    (hlen : (compWord r s t (tripleFA T) (tripleFB T)).length = r + s + t + 4) :
    let cut' : Fin ((compWord r s t (tripleFA T) (tripleFB T)).length + 1) → Fin (m + 1) :=
      fun i => tripleCut T ⟨i.1, by omega⟩
    ∀ j j' : Fin (compWord r s t (tripleFA T) (tripleFB T)).length,
      j ≠ j' →
      (compWord r s t (tripleFA T) (tripleFB T)).get j =
        (compWord r s t (tripleFA T) (tripleFB T)).get j' →
      Disjoint (cutInterval cut' j) (cutInterval cut' j') := by
  intro cut' j j' hne hget
  wlog hlt : j.1 < j'.1 generalizing j j'
  · exact (this j' j hne.symm hget.symm (by omega)).symm
  rcases exists_block_offset r s t (tripleFA_mono T) (tripleFB_mono T) j.1 (by omega) with ⟨b, d, hd, hjeq⟩
  rcases exists_block_offset r s t (tripleFA_mono T) (tripleFB_mono T) j'.1 (by omega) with ⟨b', d', hd', hj'eq⟩
  have hget1 := compWord_getElem r s t (tripleFA_mono T) (tripleFB_mono T) b d hd (by rw [← hjeq]; exact j.2)
  have hget2 := compWord_getElem r s t (tripleFA_mono T) (tripleFB_mono T) b' d' hd' (by rw [← hj'eq]; exact j'.2)
  rw [List.get_eq_getElem, List.get_eq_getElem] at hget
  have hidx : ∀ {l : List (Fin 4)} {i j : ℕ} (h : i = j) (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj := by rintro _ _ _ rfl _ _; rfl
  have hgl : (if h : b.1 % 2 = 0 then if (splitLo (tripleFA T) ⟨b.1 / 2, by have := b.2; omega⟩ + d) % 2 = 0 then f0 else f1
      else if (splitLo (tripleFB T) ⟨b.1 / 2, by have := b.2; omega⟩ + d) % 2 = 0 then f2 else f3) =
      (if h : b'.1 % 2 = 0 then if (splitLo (tripleFA T) ⟨b'.1 / 2, by have := b'.2; omega⟩ + d') % 2 = 0 then f0 else f1
      else if (splitLo (tripleFB T) ⟨b'.1 / 2, by have := b'.2; omega⟩ + d') % 2 = 0 then f2 else f3) :=
    hget1.symm.trans ((hidx hjeq.symm _ _).trans (hget.trans ((hidx hj'eq _ _).trans hget2)))
  suffices hstrict : cut' j.succ < cut' j'.castSucc by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [cutInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact not_lt_of_ge (hx2.1.trans hx1.2) hstrict
  have hpar : b.1 % 2 = b'.1 % 2 := by
    by_cases h1 : b.1 % 2 = 0 <;> by_cases h2 : b'.1 % 2 = 0
    · omega
    · have hgl' := (dif_pos h1).symm.trans (hgl.trans (dif_neg h2))
      by_cases hp1 : (splitLo (tripleFA T) ⟨b.1 / 2, by have := b.2; omega⟩ + d) % 2 = 0 <;>
        by_cases hp2 : (splitLo (tripleFB T) ⟨b'.1 / 2, by have := b'.2; omega⟩ + d') % 2 = 0
      · exact absurd ((if_pos hp1).symm.trans (hgl'.trans (if_pos hp2))) (by decide)
      · exact absurd ((if_pos hp1).symm.trans (hgl'.trans (if_neg hp2))) (by decide)
      · exact absurd ((if_neg hp1).symm.trans (hgl'.trans (if_pos hp2))) (by decide)
      · exact absurd ((if_neg hp1).symm.trans (hgl'.trans (if_neg hp2))) (by decide)
    · have hgl' := (dif_neg h1).symm.trans (hgl.trans (dif_pos h2))
      by_cases hp1 : (splitLo (tripleFB T) ⟨b.1 / 2, by have := b.2; omega⟩ + d) % 2 = 0 <;>
        by_cases hp2 : (splitLo (tripleFA T) ⟨b'.1 / 2, by have := b'.2; omega⟩ + d') % 2 = 0
      · exact absurd ((if_pos hp1).symm.trans (hgl'.trans (if_pos hp2))) (by decide)
      · exact absurd ((if_pos hp1).symm.trans (hgl'.trans (if_neg hp2))) (by decide)
      · exact absurd ((if_neg hp1).symm.trans (hgl'.trans (if_pos hp2))) (by decide)
      · exact absurd ((if_neg hp1).symm.trans (hgl'.trans (if_neg hp2))) (by decide)
    · omega
  by_cases hbb : b.1 = b'.1
  · have hb_eq : b = b' := Fin.ext hbb
    subst hb_eq
    have hd_lt : d < d' := by omega
    have hdeq_par : d + 1 < d' := by
      by_contra hcon
      have hd'eq : d' = d + 1 := by omega
      subst hd'eq
      by_cases he : b.1 % 2 = 0
      · have hgl' := (dif_pos he).symm.trans (hgl.trans (dif_pos he))
        by_cases hp : (splitLo (tripleFA T) ⟨b.1 / 2, by have := b.2; omega⟩ + d) % 2 = 0
        · have hp' : (splitLo (tripleFA T) ⟨b.1 / 2, by have := b.2; omega⟩ + (d + 1)) % 2 ≠ 0 := by omega
          have hne := (if_pos hp).symm.trans (hgl'.trans (if_neg hp'))
          exact absurd hne (by decide)
        · have hp' : (splitLo (tripleFA T) ⟨b.1 / 2, by have := b.2; omega⟩ + (d + 1)) % 2 = 0 := by omega
          have hne := (if_neg hp).symm.trans (hgl'.trans (if_pos hp'))
          exact absurd hne (by decide)
      · have hgl' := (dif_neg he).symm.trans (hgl.trans (dif_neg he))
        by_cases hp : (splitLo (tripleFB T) ⟨b.1 / 2, by have := b.2; omega⟩ + d) % 2 = 0
        · have hp' : (splitLo (tripleFB T) ⟨b.1 / 2, by have := b.2; omega⟩ + (d + 1)) % 2 ≠ 0 := by omega
          have hne := (if_pos hp).symm.trans (hgl'.trans (if_neg hp'))
          exact absurd hne (by decide)
        · have hp' : (splitLo (tripleFB T) ⟨b.1 / 2, by have := b.2; omega⟩ + (d + 1)) % 2 = 0 := by omega
          have hne := (if_neg hp).symm.trans (hgl'.trans (if_pos hp'))
          exact absurd hne (by decide)
    have hidx1 : blockStart r s t (tripleFA T) (tripleFB T) b.1 + (d + 1) < r + s + t + 5 := by omega
    have hidx2 : blockStart r s t (tripleFA T) (tripleFB T) b.1 + d' < r + s + t + 5 := by omega
    have h1 : cut' j.succ = (tripleBlockCuts T b)[d + 1]'(by rw [tripleBlockCuts_length]; omega) :=
      (congrArg (tripleCut T) (Fin.ext (by dsimp only [Fin.val_succ]; omega))).trans
        (tripleCut_at_block T b (d + 1) (by omega) hidx1)
    have h2 : cut' j'.castSucc = (tripleBlockCuts T b)[d']'(by rw [tripleBlockCuts_length]; exact hd') :=
      (congrArg (tripleCut T) (Fin.ext hj'eq)).trans
        (tripleCut_at_block T b d' hd' hidx2)
    refine h1.trans_lt (lt_of_lt_of_eq ?_ h2.symm)
    unfold tripleBlockCuts
    cases d' with
    | zero => omega
    | succ d'' =>
      simp only [List.getElem_cons_succ]
      split_ifs with he
      · simp only [List.getElem_ofFn]
        exact T.hv (by show splitLo _ _ + d < splitLo _ _ + d''; omega)
      · simp only [List.getElem_ofFn]
        exact T.hw (by show splitLo _ _ + d < splitLo _ _ + d''; omega)
  · have hblt : b.1 < b'.1 := by
      by_contra hge
      have hgt : b'.1 + 1 ≤ b.1 := by omega
      have hle : blockStart r s t (tripleFA T) (tripleFB T) (b'.1 + 1) ≤
          blockStart r s t (tripleFA T) (tripleFB T) b.1 := by
        unfold blockStart; apply Finset.sum_le_sum_of_subset
        intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
      rw [blockStart_succ] at hle
      omega
    have hb2 : b.1 + 2 ≤ b'.1 := by omega
    have hm1 : cut' j.succ ≤ blockBound T.u (b.1 + 1) := by
      have hidx1 : blockStart r s t (tripleFA T) (tripleFB T) (b.1 + 1) < r + s + t + 5 := by
        have := blockStart_succ_le_total T b; omega
      have hm := tripleCut_mono T (a := ⟨j.1 + 1, by omega⟩)
        (b := ⟨blockStart r s t (tripleFA T) (tripleFB T) (b.1 + 1), hidx1⟩)
        (by show j.1 + 1 ≤ blockStart r s t (tripleFA T) (tripleFB T) (b.1 + 1); rw [blockStart_succ]; omega)
      exact hm.trans_eq (tripleCut_at_blockStart T (b.1 + 1) (by omega) hidx1)
    have hm2 : blockBound T.u b'.1 ≤ cut' j'.castSucc := by
      have hidx2 : blockStart r s t (tripleFA T) (tripleFB T) b'.1 < r + s + t + 5 := by
        have := blockStart_succ r s t (tripleFA T) (tripleFB T) b'; omega
      have hm := tripleCut_mono T (a := ⟨blockStart r s t (tripleFA T) (tripleFB T) b'.1, hidx2⟩)
        (b := ⟨j'.1, by omega⟩)
        (by show blockStart r s t (tripleFA T) (tripleFB T) b'.1 ≤ j'.1; omega)
      exact (tripleCut_at_blockStart T b'.1 (by omega) hidx2).symm.trans_le hm
    have hstrict_u : blockBound T.u (b.1 + 1) < blockBound T.u b'.1 :=
      (blockBound_mid T.u (b.1 + 1) (by omega) (by omega)).trans_lt
        ((T.hu (by show b.1 + 1 - 1 < b'.1 - 1; omega)).trans_eq
          (blockBound_mid T.u b'.1 (by omega) (by omega)).symm)
    exact lt_of_le_of_lt hm1 (lt_of_lt_of_le hstrict_u hm2)

end HopfInvariantOne.Impl.SteenrodSquares.Adem
