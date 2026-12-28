import HopfInvariantOne.Specs.MilnorSeqFacts

/-!
# Combinatorial facts for `R ↦ I(R)` and Milnor's right-lex order (`M1D2A`)

Proves `HopfInvariantOne.Specs.MilnorSeqFacts.MilnorAdmissibleSeqFacts`, aligned with
J. Milnor, *The Steenrod algebra and its dual*, Ann. of Math. (2) **67** (1958),
Lemma 8 (pp. 160–161) and Appendix 1 (p. 171) at `p = 2`.
-/

namespace HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.SeqFacts

open HopfInvariantOne.Specs.MilnorPairingMatrix
open HopfInvariantOne.Specs.MilnorSeqFacts

/-- If `0 < milnorMaxIndex r`, then `⟨milnorMaxIndex r, hm⟩` belongs to `r.support`. -/
private lemma maxIndex_mem_support (r : ℕ+ →₀ ℕ) (hm : 0 < milnorMaxIndex r) :
    (⟨milnorMaxIndex r, hm⟩ : ℕ+) ∈ r.support := by
  have hne : r.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hz : milnorMaxIndex r = 0 := by
      simp [milnorMaxIndex, h]
    omega
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup r.support hne (fun i : ℕ+ => (i : ℕ))
  have hsub : i = ⟨milnorMaxIndex r, hm⟩ := by
    apply Subtype.ext
    simpa [milnorMaxIndex] using heq.symm
  rwa [← hsub]

/-- Every element of `r.support` has value at most `milnorMaxIndex r`. -/
private lemma le_maxIndex_of_mem_support {r : ℕ+ →₀ ℕ} {i : ℕ+} (hi : i ∈ r.support) :
    (i : ℕ) ≤ milnorMaxIndex r :=
  Finset.le_sup (f := fun j : ℕ+ => (j : ℕ)) hi

/-- The zero exponent is sent to the empty sequence. -/
private lemma seq_zero : milnorAdmissibleSeq (0 : ℕ+ →₀ ℕ) = [] := by
  simp [milnorAdmissibleSeq, milnorMaxIndex]

/-- The length of `I(R)` equals `milnorMaxIndex r`. -/
private lemma length_eq_maxIndex (r : ℕ+ →₀ ℕ) :
    (milnorAdmissibleSeq r).length = milnorMaxIndex r := by
  simp [milnorAdmissibleSeq]

/-- The last entry `I_m(R)` equals the last nonzero exponent `r_m`. -/
private lemma last_entry (r : ℕ+ →₀ ℕ) (hm : 0 < milnorMaxIndex r) :
    milnorAdmissibleEntry r (milnorMaxIndex r) = r ⟨milnorMaxIndex r, hm⟩ := by
  unfold milnorAdmissibleEntry Finsupp.sum
  dsimp only
  have hmem : (⟨milnorMaxIndex r, hm⟩ : ℕ+) ∈ r.support := maxIndex_mem_support r hm
  have hsum :
      (∑ a ∈ r.support,
        if milnorMaxIndex r ≤ (a : ℕ) then r a * 2 ^ ((a : ℕ) - milnorMaxIndex r) else 0) =
      (if milnorMaxIndex r ≤ ((⟨milnorMaxIndex r, hm⟩ : ℕ+) : ℕ)
        then r ⟨milnorMaxIndex r, hm⟩ * 2 ^ (((⟨milnorMaxIndex r, hm⟩ : ℕ+) : ℕ) - milnorMaxIndex r)
        else 0) := by
    apply Finset.sum_eq_single_of_mem (⟨milnorMaxIndex r, hm⟩ : ℕ+) hmem
    intro i hi hne
    have hle : (i : ℕ) ≤ milnorMaxIndex r := le_maxIndex_of_mem_support hi
    have hlt : ¬ milnorMaxIndex r ≤ (i : ℕ) := by
      intro hge
      apply hne
      apply Subtype.ext
      exact le_antisymm hle hge
    exact if_neg hlt
  rw [hsum]
  simp

/-- Helper: `(padRightZeros I len)[k]! = 0` when `I.length ≤ k` and `k < len`. -/
private lemma padRightZeros_getElem!_of_ge (I : List ℕ) (len k : ℕ)
    (h1 : I.length ≤ k) (h2 : k < len) :
    (padRightZeros I len)[k]! = 0 := by
  unfold padRightZeros
  have hlen : (I ++ List.replicate (len - I.length) 0).length = len := by
    simp [List.length_append, List.length_replicate]
    omega
  have hk : k < (I ++ List.replicate (len - I.length) 0).length := by omega
  rw [getElem!_pos _ k hk]
  rw [List.getElem_append_right h1]
  simp

/-- Helper: `(padRightZeros I I.length)[k]! = I[k]!` for `k < I.length`. -/
private lemma padRightZeros_self (I : List ℕ) : padRightZeros I I.length = I := by
  simp [padRightZeros]

/-- Strictly smaller maximal index implies strictly smaller in Milnor's right-lex order. -/
private lemma lex_of_maxIndex_lt (r s : ℕ+ →₀ ℕ)
    (hlt : milnorMaxIndex s < milnorMaxIndex r) :
    lexLtFromRight (milnorAdmissibleSeq s) (milnorAdmissibleSeq r) := by
  unfold lexLtFromRight
  have hm : 0 < milnorMaxIndex r := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have hlen_r : (milnorAdmissibleSeq r).length = milnorMaxIndex r := length_eq_maxIndex r
  have hlen_s : (milnorAdmissibleSeq s).length = milnorMaxIndex s := length_eq_maxIndex s
  have hmax : max (milnorAdmissibleSeq s).length (milnorAdmissibleSeq r).length =
      milnorMaxIndex r := by
    rw [hlen_s, hlen_r]
    exact Nat.max_eq_right (Nat.le_of_lt hlt)
  refine ⟨milnorMaxIndex r - 1, ?_, ?_, ?_⟩
  · omega
  · intro t ht1 ht2
    omega
  · rw [hmax]
    have hs_zero : (padRightZeros (milnorAdmissibleSeq s) (milnorMaxIndex r))[milnorMaxIndex r - 1]! = 0 := by
      apply padRightZeros_getElem!_of_ge
      · rw [hlen_s]; omega
      · omega
    have hr_pad : padRightZeros (milnorAdmissibleSeq r) (milnorMaxIndex r) =
        milnorAdmissibleSeq r := by
      rw [← hlen_r, padRightZeros_self]
    rw [hs_zero, hr_pad]
    have hk_lt : milnorMaxIndex r - 1 < (milnorAdmissibleSeq r).length := by
      rw [hlen_r]; omega
    rw [getElem!_pos (milnorAdmissibleSeq r) (milnorMaxIndex r - 1) hk_lt]
    have hval : (milnorAdmissibleSeq r)[milnorMaxIndex r - 1]'hk_lt =
        milnorAdmissibleEntry r (milnorMaxIndex r) := by
      simp [milnorAdmissibleSeq, Nat.sub_add_cancel hm]
    rw [hval, last_entry r hm]
    have hmem : (⟨milnorMaxIndex r, hm⟩ : ℕ+) ∈ r.support := maxIndex_mem_support r hm
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)

/-- Right-lex order is irreflexive. -/
private lemma not_lex_self (I : List ℕ) : ¬ lexLtFromRight I I := by
  rintro ⟨k, _, _, hlt⟩
  exact Nat.lt_irrefl _ hlt

/-- Main theorem for card `M1D2A`. -/
theorem milnor_admissible_seq_facts : MilnorAdmissibleSeqFacts where
  seq_zero := seq_zero
  length_eq_maxIndex := length_eq_maxIndex
  last_entry := last_entry
  lex_of_maxIndex_lt := lex_of_maxIndex_lt
  not_lex_self := not_lex_self

end HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.SeqFacts
