import HopfInvariantOne.Specs.MilnorPairingMatrix

/-!
# Combinatorial facts for the correspondence `R ↦ I(R)`

Shared bundle for the flat children of card `M1D2`, aligned with
J. Milnor, *The Steenrod algebra and its dual*, Ann. of Math. (2) **67**
(1958), Lemma 8 and Appendix 1 (the case `p = 2`).
-/

namespace HopfInvariantOne.Specs.MilnorSeqFacts

open HopfInvariantOne.Specs.MilnorPairingMatrix

/-- Combinatorial facts about `milnorAdmissibleSeq` and right-lex order
used in Milnor 1958, proof of Lemma 8 at `p = 2`. -/
structure MilnorAdmissibleSeqFacts : Prop where
  /-- The zero exponent is sent to the empty sequence. -/
  seq_zero : milnorAdmissibleSeq (0 : ℕ+ →₀ ℕ) = []
  /-- The length of `I(R)` is the largest index occurring in `R`. -/
  length_eq_maxIndex : ∀ r : ℕ+ →₀ ℕ,
      (milnorAdmissibleSeq r).length = milnorMaxIndex r
  /-- The last entry of `I(R)` equals the last nonzero exponent `r_m`. -/
  last_entry : ∀ r : ℕ+ →₀ ℕ, ∀ hm : 0 < milnorMaxIndex r,
      milnorAdmissibleEntry r (milnorMaxIndex r) =
        r ⟨milnorMaxIndex r, hm⟩
  /-- A strictly smaller maximal index yields a strictly smaller sequence
  in the right-lex order, after zero-padding. -/
  lex_of_maxIndex_lt : ∀ r s : ℕ+ →₀ ℕ,
      milnorMaxIndex s < milnorMaxIndex r →
        lexLtFromRight (milnorAdmissibleSeq s) (milnorAdmissibleSeq r)
  /-- Right-lex order is irreflexive. -/
  not_lex_self : ∀ I : List ℕ, ¬ lexLtFromRight I I

/-! ### Positive and negative witnesses -/

/-- Positive witness: `I(0)` is the empty sequence. -/
theorem milnorAdmissibleSeq_zero_witness :
    milnorAdmissibleSeq (0 : ℕ+ →₀ ℕ) = [] := by
  simp [milnorAdmissibleSeq, milnorMaxIndex]

/-- Positive witness: `(3,0,…) < (2,1,…)` in Milnor's right-lex order. -/
theorem lexLtFromRight_pos_witness : lexLtFromRight [3] [2, 1] := by
  unfold lexLtFromRight
  refine ⟨1, ?_, ?_, ?_⟩
  · decide
  · intro t ht1 ht2
    have hlen : max ([3] : List ℕ).length [2, 1].length = 2 := by decide
    omega
  · simp [padRightZeros]

/-- Negative witness: right-lex order is not reflexive. -/
theorem lexLtFromRight_neg_witness : ¬ lexLtFromRight [2, 1] [2, 1] := by
  intro h
  unfold lexLtFromRight at h
  rcases h with ⟨k, hk, _, hlt⟩
  have hpad : padRightZeros [2, 1] (max ([2, 1] : List ℕ).length [2, 1].length) =
      [2, 1] := by
    simp [padRightZeros]
  simp [hpad] at hlt

end HopfInvariantOne.Specs.MilnorSeqFacts
