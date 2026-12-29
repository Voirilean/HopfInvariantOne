import HopfInvariantOne.Specs.SteenrodSquaresCartanWordStructure

open HopfInvariantOne.Specs.CartanWordTools
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux

/-!
# Canonical `niceWord` form of good table-reduction words

This file proves `WordBundle` (Medina-Mardones, arXiv:1907.12113, Lemma 4,
equation (7)): every bit string in `trFGoodBits i` determines two candidate
non-change cut positions `q0`, `q1` such that its table-reduction word
equals the canonical `niceWord i q0 q1`.
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Structure

theorem parSeq_append (s a b : ℕ) (x y : Fin 4) :
    parSeq s (a + b) x y = parSeq s a x y ++ parSeq (s + a) b x y := by
  apply List.ext_getElem
  · simp [parSeq_length]
  · intro k hk1 hk2
    by_cases hka : k < a
    · have hlen1 : k < (parSeq s a x y).length := by simpa [parSeq_length] using hka
      rw [List.getElem_append_left hlen1]
      rw [parSeq_getElem s (a + b) x y k (by simpa [parSeq_length] using hk1)]
      rw [parSeq_getElem s a x y k hka]
    · have hkage : a ≤ k := by omega
      have hklen : (parSeq s a x y).length ≤ k := by simpa [parSeq_length] using hkage
      rw [List.getElem_append_right hklen]
      simp only [parSeq_length]
      rw [parSeq_getElem s (a + b) x y k (by simpa [parSeq_length] using hk1)]
      rw [parSeq_getElem (s + a) b x y (k - a) (by simp [parSeq_length] at hk1 ⊢; omega)]
      have hsub : s + k = s + a + (k - a) := by omega
      rw [hsub]

theorem parSeq_succ_swap (s l : ℕ) (x y : Fin 4) :
    parSeq (s + 1) l y x = parSeq s l x y := by
  apply List.ext_getElem
  · simp [parSeq_length]
  · intro k hk1 hk2
    rw [parSeq_getElem (s + 1) l y x k (by simpa [parSeq_length] using hk1)]
    rw [parSeq_getElem s l x y k (by simpa [parSeq_length] using hk2)]
    by_cases hpar : (s + k) % 2 = 0
    · have hpar1 : (s + 1 + k) % 2 = 1 := by omega
      simp [hpar, hpar1]
    · have hpar1 : (s + k) % 2 = 1 := by omega
      have hpar2 : (s + 1 + k) % 2 = 0 := by omega
      simp [hpar, hpar1, hpar2]

theorem parSeq_one (s : ℕ) (x y : Fin 4) :
    parSeq s 1 x y = [if s % 2 = 0 then x else y] := by
  unfold parSeq
  change [if (s + 0) % 2 = 0 then x else y] = _
  simp

theorem parSeq_zero (s : ℕ) (x y : Fin 4) : parSeq s 0 x y = [] := by
  simp [parSeq]



/-- Segment form of `niceWord` when `q0 < q1` are both odd. -/
theorem niceWord_eq_segments_A (i q0 q1 : ℕ) (h0 : q0 % 2 = 1) (h1 : q1 % 2 = 1)
    (hlt : q0 < q1) (hle : q1 ≤ i + 4) :
    niceWord i q0 q1 =
      parSeq 0 q0 f0 f1 ++ parSeq q0 (q1 - q0) f1 f2 ++ parSeq q1 (i + 4 - q1) f2 f3 := by
  apply List.ext_getElem
  · simp only [niceWord_length, List.length_append, parSeq_length]
    omega
  · intro k hk1 hk2
    have hk : k < i + 4 := by simpa [niceWord_length] using hk1
    rw [niceWord_getElem i q0 q1 k hk]
    dsimp only
    by_cases hk0 : k < q0
    · have hlenAB : k < (parSeq 0 q0 f0 f1 ++ parSeq q0 (q1 - q0) f1 f2).length := by
        simp only [List.length_append, parSeq_length]; omega
      rw [List.getElem_append_left hlenAB]
      rw [List.getElem_append_left (by simpa [parSeq_length] using hk0)]
      rw [parSeq_getElem 0 q0 f0 f1 k hk0]
      have hq0 : ¬ q0 ≤ k := by omega
      have hq1 : ¬ q1 ≤ k := by omega
      rw [if_neg hq0, if_neg hq1]
      simp only [Nat.sub_zero, Nat.zero_add, if_pos hk0]
      have hkq1 : k < q1 := by omega
      rw [if_pos hkq1]
    · have hq0le : q0 ≤ k := by omega
      by_cases hk1' : k < q1
      · have hlenAB : k < (parSeq 0 q0 f0 f1 ++ parSeq q0 (q1 - q0) f1 f2).length := by
          simp only [List.length_append, parSeq_length]; omega
        rw [List.getElem_append_left hlenAB]
        rw [List.getElem_append_right (by simpa [parSeq_length] using hq0le)]
        simp only [parSeq_length]
        rw [parSeq_getElem q0 (q1 - q0) f1 f2 (k - q0) (by omega)]
        have hsub : q0 + (k - q0) = k := by omega
        rw [hsub]
        have hq1 : ¬ q1 ≤ k := by omega
        rw [if_pos hq0le, if_neg hq1]
        have hk0' : ¬ k < q0 := by omega
        rw [if_neg hk0']
        rw [if_pos hk1']
        simp only [Nat.sub_zero]
        by_cases hpar : k % 2 = 0
        · have hpar1 : (k - 1) % 2 = 1 := by omega
          simp [hpar, hpar1]
        · have hkodd : k % 2 = 1 := by omega
          have hpar1 : (k - 1) % 2 = 0 := by omega
          simp [hpar, hkodd, hpar1]
      · have hq1le : q1 ≤ k := by omega
        have hlenAB : (parSeq 0 q0 f0 f1 ++ parSeq q0 (q1 - q0) f1 f2).length ≤ k := by
          simp only [List.length_append, parSeq_length]; omega
        rw [List.getElem_append_right hlenAB]
        simp only [List.length_append, parSeq_length]
        rw [parSeq_getElem q1 (i + 4 - q1) f2 f3 (k - (q0 + (q1 - q0)))
          (by omega)]
        have hsub : q1 + (k - (q0 + (q1 - q0))) = k := by omega
        rw [hsub]
        rw [if_pos hq0le, if_pos hq1le]
        have hk0' : ¬ k < q0 := by omega
        have hk1' : ¬ k < q1 := by omega
        rw [if_neg hk0', if_neg hk1']
        have hsub2 : k - 1 - 1 = k - 2 := by omega
        rw [hsub2]
        by_cases hpar : k % 2 = 0
        · have hpar1 : (k - 2) % 2 = 0 := by omega
          simp [hpar, hpar1]
        · have hkodd : k % 2 = 1 := by omega
          have hpar1 : (k - 2) % 2 = 1 := by omega
          simp [hpar, hkodd, hpar1]

/-- Segment form of `niceWord` when `q1 < q0` are both even and `q1 > 0`. -/
theorem niceWord_eq_segments_B (i q0 q1 : ℕ) (h0 : q0 % 2 = 0) (h1 : q1 % 2 = 0)
    (hpos : 0 < q1) (hlt : q1 < q0) (hle : q0 ≤ i + 4) :
    niceWord i q0 q1 =
      parSeq 0 q1 f0 f1 ++ parSeq q1 (q0 - q1) f3 f0 ++ parSeq q0 (i + 4 - q0) f2 f3 := by
  apply List.ext_getElem
  · simp only [niceWord_length, List.length_append, parSeq_length]
    omega
  · intro k hk1 hk2
    have hk : k < i + 4 := by simpa [niceWord_length] using hk1
    rw [niceWord_getElem i q0 q1 k hk]
    dsimp only
    by_cases hk1' : k < q1
    · have hlenAB : k < (parSeq 0 q1 f0 f1 ++ parSeq q1 (q0 - q1) f3 f0).length := by
        simp only [List.length_append, parSeq_length]; omega
      rw [List.getElem_append_left hlenAB]
      rw [List.getElem_append_left (by simpa [parSeq_length] using hk1')]
      rw [parSeq_getElem 0 q1 f0 f1 k hk1']
      have hq0 : ¬ q0 ≤ k := by omega
      have hq1 : ¬ q1 ≤ k := by omega
      rw [if_neg hq0, if_neg hq1]
      simp only [Nat.sub_zero, Nat.zero_add, if_pos hk1']
      have hkq0 : k < q0 := by omega
      rw [if_pos hkq0]
    · have hq1le : q1 ≤ k := by omega
      by_cases hk0' : k < q0
      · have hlenAB : k < (parSeq 0 q1 f0 f1 ++ parSeq q1 (q0 - q1) f3 f0).length := by
          simp only [List.length_append, parSeq_length]; omega
        rw [List.getElem_append_left hlenAB]
        rw [List.getElem_append_right (by simpa [parSeq_length] using hq1le)]
        simp only [parSeq_length]
        rw [parSeq_getElem q1 (q0 - q1) f3 f0 (k - q1) (by omega)]
        have hsub : q1 + (k - q1) = k := by omega
        rw [hsub]
        have hq0 : ¬ q0 ≤ k := by omega
        rw [if_pos hq1le, if_neg hq0]
        have hk1'' : ¬ k < q1 := by omega
        rw [if_neg hk1'']
        rw [if_pos hk0']
        simp only [Nat.sub_zero]
        by_cases hpar : k % 2 = 0
        · have hpar1 : (k - 1) % 2 = 1 := by omega
          simp [hpar, hpar1]
        · have hkodd : k % 2 = 1 := by omega
          have hpar1 : (k - 1) % 2 = 0 := by omega
          simp [hpar, hkodd, hpar1]
      · have hq0le : q0 ≤ k := by omega
        have hlenAB : (parSeq 0 q1 f0 f1 ++ parSeq q1 (q0 - q1) f3 f0).length ≤ k := by
          simp only [List.length_append, parSeq_length]; omega
        rw [List.getElem_append_right hlenAB]
        simp only [List.length_append, parSeq_length]
        rw [parSeq_getElem q0 (i + 4 - q0) f2 f3 (k - (q1 + (q0 - q1)))
          (by omega)]
        have hsub : q0 + (k - (q1 + (q0 - q1))) = k := by omega
        rw [hsub]
        rw [if_pos hq0le, if_pos hq1le]
        have hk1'' : ¬ k < q1 := by omega
        have hk0'' : ¬ k < q0 := by omega
        rw [if_neg hk1'', if_neg hk0'']
        have hsub2 : k - 1 - 1 = k - 2 := by omega
        rw [hsub2]
        by_cases hpar : k % 2 = 0
        · have hpar1 : (k - 2) % 2 = 0 := by omega
          simp [hpar, hpar1]
        · have hkodd : k % 2 = 1 := by omega
          have hpar1 : (k - 2) % 2 = 1 := by omega
          simp [hpar, hkodd, hpar1]



/-- The word at the single `true` position `p`, for `p` even and `i` odd. -/
theorem niceWord_single_even_odd (i p : ℕ) (hp : p < i) (hp2 : p % 2 = 0) (hi2 : i % 2 ≠ 0) :
    niceWord i (p + 1) (i + 2) =
      (((parSeq 0 p f0 f1 ++ rowTwoStep p) ++ midSingle i p) ++ tailSingle i p) := by
  have hA := niceWord_eq_segments_A i (p + 1) (i + 2)
    (by omega) (by omega) (by omega) (by omega)
  rw [hA]
  have harith1 : i + 2 - (p + 1) = i - p + 1 := by omega
  have harith2 : i + 4 - (i + 2) = 2 := by omega
  rw [harith1, harith2]
  rw [show midSingle i p = parSeq (p + 1) (i - (p + 1)) f2 f1 from by simp [midSingle, hp2]]
  have hmid : i - (p + 1) = i - p - 1 := by omega
  rw [hmid]
  rw [show rowTwoStep p = [f0, f2] from by simp [rowTwoStep, hp2]]
  rw [show tailSingle i p = [f1, f3, f2] from by simp [tailSingle, hp2, hi2]]
  -- parSeq identities
  have h1 : parSeq 0 (p + 1) f0 f1 = parSeq 0 p f0 f1 ++ [f0] := by
    rw [show p + 1 = p + 1 from rfl, parSeq_append, parSeq_one]
    simp [hp2]
  have h2a : parSeq (p + 1) (i - p + 1) f1 f2 = parSeq p (i - p + 1) f2 f1 :=
    parSeq_succ_swap p (i - p + 1) f2 f1
  have h2b : parSeq p (i - p + 1) f2 f1 =
      parSeq p 1 f2 f1 ++ parSeq (p + 1) (i - p) f2 f1 := by
    have h := parSeq_append p 1 (i - p) f2 f1
    rwa [show 1 + (i - p) = i - p + 1 by omega] at h
  have h2c : parSeq (p + 1) (i - p) f2 f1 =
      parSeq (p + 1) (i - p - 1) f2 f1 ++ parSeq i 1 f2 f1 := by
    have h := parSeq_append (p + 1) (i - p - 1) 1 f2 f1
    rw [show i - p - 1 + 1 = i - p by omega, show p + 1 + (i - p - 1) = i by omega] at h
    exact h
  have h2 : parSeq (p + 1) (i - p + 1) f1 f2 =
      [f2] ++ (parSeq (p + 1) (i - p - 1) f2 f1 ++ [f1]) := by
    rw [h2a, h2b, h2c]
    have hp1 : parSeq p 1 f2 f1 = [f2] := by
      rw [parSeq_one]; simp [hp2]
    have hi1 : parSeq i 1 f2 f1 = [f1] := by
      rw [parSeq_one]; simp [hi2]
    rw [hp1, hi1]
  have h3 : parSeq (i + 2) 2 f2 f3 = [f3, f2] := by
    rw [show 2 = 1 + 1 by norm_num, parSeq_append, parSeq_one, parSeq_one]
    have hpar1 : (i + 2) % 2 = 1 := by omega
    have hpar2 : (i + 2 + 1) % 2 = 0 := by omega
    simp [hpar1, hpar2]
  rw [h1, h2, h3]
  simp only [List.append_assoc]
  rfl

/-- `tailPair` is the length-two parity sequence. -/
theorem tailPair_eq_parSeq (i : ℕ) : tailPair i = parSeq i 2 f2 f3 := by
  unfold tailPair parSeq
  have hr : List.range 2 = [0, 1] := rfl
  rw [hr]
  by_cases h : i % 2 = 0
  · have h1 : (i + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (i + 1) % 2 = 0 := by omega
    have h2 : i % 2 = 1 := by omega
    simp [h, h1, h2]

/-- The word at the single `true` position `p`, for `p` odd and `i` even. -/
theorem niceWord_single_odd_even (i p : ℕ) (hp : p < i) (hp2 : p % 2 ≠ 0) (hi2 : i % 2 = 0) :
    niceWord i (i + 2) (p + 1) =
      (((parSeq 0 p f0 f1 ++ rowTwoStep p) ++ midSingle i p) ++ tailSingle i p) := by
  have hA := niceWord_eq_segments_B i (i + 2) (p + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hA]
  have harith1 : i + 2 - (p + 1) = i - p + 1 := by omega
  have harith2 : i + 4 - (i + 2) = 2 := by omega
  rw [harith1, harith2]
  rw [show midSingle i p = parSeq (p + 1) (i - (p + 1)) f0 f3 from by simp [midSingle, hp2]]
  have hmid : i - (p + 1) = i - p - 1 := by omega
  rw [hmid]
  rw [show rowTwoStep p = [f1, f3] from by simp [rowTwoStep, hp2]]
  rw [show tailSingle i p = [f0, f2, f3] from by simp [tailSingle, hp2, hi2]]
  have hpodd : p % 2 = 1 := by omega
  have h1 : parSeq 0 (p + 1) f0 f1 = parSeq 0 p f0 f1 ++ [f1] := by
    have h := parSeq_append 0 p 1 f0 f1
    simp only [Nat.zero_add] at h
    rw [parSeq_one] at h
    rw [if_neg (by omega : ¬ p % 2 = 0)] at h
    exact h
  have h2a : parSeq (p + 1) (i - p + 1) f3 f0 = parSeq p (i - p + 1) f0 f3 :=
    parSeq_succ_swap p (i - p + 1) f0 f3
  have h2b : parSeq p (i - p + 1) f0 f3 =
      parSeq p 1 f0 f3 ++ parSeq (p + 1) (i - p) f0 f3 := by
    have h := parSeq_append p 1 (i - p) f0 f3
    rwa [show 1 + (i - p) = i - p + 1 by omega] at h
  have h2c : parSeq (p + 1) (i - p) f0 f3 =
      parSeq (p + 1) (i - p - 1) f0 f3 ++ parSeq i 1 f0 f3 := by
    have h := parSeq_append (p + 1) (i - p - 1) 1 f0 f3
    rw [show i - p - 1 + 1 = i - p by omega, show p + 1 + (i - p - 1) = i by omega] at h
    exact h
  have h2 : parSeq (p + 1) (i - p + 1) f3 f0 =
      [f3] ++ (parSeq (p + 1) (i - p - 1) f0 f3 ++ [f0]) := by
    rw [h2a, h2b, h2c]
    have hp1 : parSeq p 1 f0 f3 = [f3] := by
      rw [parSeq_one]; simp [hpodd]
    have hi1 : parSeq i 1 f0 f3 = [f0] := by
      rw [parSeq_one]; simp [hi2]
    rw [hp1, hi1]
  have h3 : parSeq (i + 2) 2 f2 f3 = [f2, f3] := by
    rw [show 2 = 1 + 1 by norm_num, parSeq_append, parSeq_one, parSeq_one]
    have hpar1 : (i + 2) % 2 = 0 := by omega
    have hpar2 : (i + 2 + 1) % 2 = 1 := by omega
    simp [hpar1, hpar2]
  rw [h1, h2, h3]
  simp only [List.append_assoc]
  rfl

/-- The word at the single `true` position `p`, for `p` odd and `i` odd. -/
theorem niceWord_single_odd_odd (i p : ℕ) (hp : p < i) (hp2 : p % 2 ≠ 0) (hi2 : i % 2 ≠ 0) :
    niceWord i (i + 3) (p + 1) =
      (((parSeq 0 p f0 f1 ++ rowTwoStep p) ++ midSingle i p) ++ tailSingle i p) := by
  have hA := niceWord_eq_segments_B i (i + 3) (p + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hA]
  have harith1 : i + 3 - (p + 1) = i - p + 2 := by omega
  have harith2 : i + 4 - (i + 3) = 1 := by omega
  rw [harith1, harith2]
  rw [show midSingle i p = parSeq (p + 1) (i - (p + 1)) f0 f3 from by simp [midSingle, hp2]]
  have hmid : i - (p + 1) = i - p - 1 := by omega
  rw [hmid]
  rw [show rowTwoStep p = [f1, f3] from by simp [rowTwoStep, hp2]]
  rw [show tailSingle i p = [f3, f0, f2] from by simp [tailSingle, hp2, hi2]]
  have hpodd : p % 2 = 1 := by omega
  have hiodd : i % 2 = 1 := by omega
  have h1 : parSeq 0 (p + 1) f0 f1 = parSeq 0 p f0 f1 ++ [f1] := by
    have h := parSeq_append 0 p 1 f0 f1
    simp only [Nat.zero_add] at h
    rw [parSeq_one] at h
    rw [if_neg (by omega : ¬ p % 2 = 0)] at h
    exact h
  have h2a : parSeq (p + 1) (i - p + 2) f3 f0 = parSeq p (i - p + 2) f0 f3 :=
    parSeq_succ_swap p (i - p + 2) f0 f3
  have h2b : parSeq p (i - p + 2) f0 f3 =
      parSeq p 1 f0 f3 ++ parSeq (p + 1) (i - p + 1) f0 f3 := by
    have h := parSeq_append p 1 (i - p + 1) f0 f3
    rwa [show 1 + (i - p + 1) = i - p + 2 by omega] at h
  have h2c : parSeq (p + 1) (i - p + 1) f0 f3 =
      parSeq (p + 1) (i - p - 1) f0 f3 ++ parSeq i 2 f0 f3 := by
    have h := parSeq_append (p + 1) (i - p - 1) 2 f0 f3
    rw [show i - p - 1 + 2 = i - p + 1 by omega, show p + 1 + (i - p - 1) = i by omega] at h
    exact h
  have h2 : parSeq (p + 1) (i - p + 2) f3 f0 =
      [f3] ++ (parSeq (p + 1) (i - p - 1) f0 f3 ++ [f3, f0]) := by
    rw [h2a, h2b, h2c]
    have hp1 : parSeq p 1 f0 f3 = [f3] := by
      rw [parSeq_one]; simp [hpodd]
    have hi2' : parSeq i 2 f0 f3 = [f3, f0] := by
      rw [show 2 = 1 + 1 by norm_num, parSeq_append, parSeq_one, parSeq_one]
      have hpa : i % 2 = 1 := hiodd
      have hpb : (i + 1) % 2 = 0 := by omega
      simp [hpa, hpb]
    rw [hp1, hi2']
  have h3 : parSeq (i + 3) 1 f2 f3 = [f2] := by
    rw [parSeq_one]
    have hpar : (i + 3) % 2 = 0 := by omega
    simp [hpar]
  rw [h1, h2, h3]
  simp only [List.append_assoc]
  rfl

/-- The word at the pair `p < q` of opposite parity, for `p` even and `q` odd. -/
theorem niceWord_pair_even_odd (i p q : ℕ) (hpq : p < q) (hqi : q < i)
    (hp2 : p % 2 = 0) (hq2 : q % 2 = 1) :
    niceWord i (p + 1) (q + 2) =
      (((((parSeq 0 p f0 f1 ++ rowTwoStep p) ++ midPair i p q) ++ rowTwoStep q)
        ++ afterPair i q) ++ tailPair i) := by
  have hA := niceWord_eq_segments_A i (p + 1) (q + 2)
    (by omega) (by omega) (by omega) (by omega)
  rw [hA]
  have harith1 : q + 2 - (p + 1) = q - p + 1 := by omega
  have harith2 : i + 4 - (q + 2) = i - q + 2 := by omega
  rw [harith1, harith2]
  rw [show midPair i p q = parSeq (p + 1) (q - (p + 1)) f2 f1 from by simp [midPair, hp2]]
  have hmid : q - (p + 1) = q - p - 1 := by omega
  rw [hmid]
  rw [show rowTwoStep p = [f0, f2] from by simp [rowTwoStep, hp2]]
  rw [show rowTwoStep q = [f1, f3] from by simp [rowTwoStep, hq2]]
  rw [show afterPair i q = parSeq (q + 1) (i - (q + 1)) f2 f3 from rfl]
  have haf : i - (q + 1) = i - q - 1 := by omega
  rw [haf, tailPair_eq_parSeq]
  have qodd : q % 2 = 1 := hq2
  have h1 : parSeq 0 (p + 1) f0 f1 = parSeq 0 p f0 f1 ++ [f0] := by
    have h := parSeq_append 0 p 1 f0 f1
    simp only [Nat.zero_add] at h
    rw [parSeq_one] at h
    rw [if_pos hp2] at h
    exact h
  have h2a : parSeq (p + 1) (q - p + 1) f1 f2 = parSeq p (q - p + 1) f2 f1 :=
    parSeq_succ_swap p (q - p + 1) f2 f1
  have h2b : parSeq p (q - p + 1) f2 f1 =
      parSeq p 1 f2 f1 ++ parSeq (p + 1) (q - p) f2 f1 := by
    have h := parSeq_append p 1 (q - p) f2 f1
    rwa [show 1 + (q - p) = q - p + 1 by omega] at h
  have h2c : parSeq (p + 1) (q - p) f2 f1 =
      parSeq (p + 1) (q - p - 1) f2 f1 ++ parSeq q 1 f2 f1 := by
    have h := parSeq_append (p + 1) (q - p - 1) 1 f2 f1
    rw [show q - p - 1 + 1 = q - p by omega, show p + 1 + (q - p - 1) = q by omega] at h
    exact h
  have h2 : parSeq (p + 1) (q - p + 1) f1 f2 =
      [f2] ++ (parSeq (p + 1) (q - p - 1) f2 f1 ++ [f1]) := by
    rw [h2a, h2b, h2c]
    have hp1 : parSeq p 1 f2 f1 = [f2] := by
      rw [parSeq_one]; simp [hp2]
    have hq1 : parSeq q 1 f2 f1 = [f1] := by
      rw [parSeq_one]; simp [qodd]
    rw [hp1, hq1]
  have h3a : parSeq (q + 2) (i - q + 2) f2 f3 = parSeq (q + 1) (i - q + 2) f3 f2 :=
    parSeq_succ_swap (q + 1) (i - q + 2) f3 f2
  have h3b : parSeq (q + 1) (i - q + 2) f3 f2 =
      parSeq (q + 1) 1 f3 f2 ++ parSeq (q + 2) (i - q + 1) f3 f2 := by
    have h := parSeq_append (q + 1) 1 (i - q + 1) f3 f2
    rwa [show 1 + (i - q + 1) = i - q + 2 by omega] at h
  have h3c : parSeq (q + 2) (i - q + 1) f3 f2 =
      parSeq (q + 1) (i - q + 1) f2 f3 :=
    parSeq_succ_swap (q + 1) (i - q + 1) f2 f3
  have h3d : parSeq (q + 1) (i - q + 1) f2 f3 =
      parSeq (q + 1) (i - q - 1) f2 f3 ++ parSeq i 2 f2 f3 := by
    have h := parSeq_append (q + 1) (i - q - 1) 2 f2 f3
    rw [show i - q - 1 + 2 = i - q + 1 by omega, show q + 1 + (i - q - 1) = i by omega] at h
    exact h
  have h3 : parSeq (q + 2) (i - q + 2) f2 f3 =
      [f3] ++ (parSeq (q + 1) (i - q - 1) f2 f3 ++ parSeq i 2 f2 f3) := by
    rw [h3a, h3b, h3c, h3d]
    have hq1 : parSeq (q + 1) 1 f3 f2 = [f3] := by
      rw [parSeq_one]
      have hqe : (q + 1) % 2 = 0 := by omega
      simp [hqe]
    rw [hq1]
  rw [h1, h2, h3]
  simp only [List.append_assoc]
  rfl

/-- The word at the pair `p < q` of opposite parity, for `p` odd and `q` even. -/
theorem niceWord_pair_odd_even (i p q : ℕ) (hpq : p < q) (hqi : q < i)
    (hp2 : p % 2 = 1) (hq2 : q % 2 = 0) :
    niceWord i (q + 2) (p + 1) =
      (((((parSeq 0 p f0 f1 ++ rowTwoStep p) ++ midPair i p q) ++ rowTwoStep q)
        ++ afterPair i q) ++ tailPair i) := by
  have hA := niceWord_eq_segments_B i (q + 2) (p + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hA]
  have harith1 : q + 2 - (p + 1) = q - p + 1 := by omega
  have harith2 : i + 4 - (q + 2) = i - q + 2 := by omega
  rw [harith1, harith2]
  rw [show midPair i p q = parSeq (p + 1) (q - (p + 1)) f0 f3 from by simp [midPair, hp2]]
  have hmid : q - (p + 1) = q - p - 1 := by omega
  rw [hmid]
  rw [show rowTwoStep p = [f1, f3] from by simp [rowTwoStep, hp2]]
  rw [show rowTwoStep q = [f0, f2] from by simp [rowTwoStep, hq2]]
  rw [show afterPair i q = parSeq (q + 1) (i - (q + 1)) f2 f3 from rfl]
  have haf : i - (q + 1) = i - q - 1 := by omega
  rw [haf, tailPair_eq_parSeq]
  have h1 : parSeq 0 (p + 1) f0 f1 = parSeq 0 p f0 f1 ++ [f1] := by
    have h := parSeq_append 0 p 1 f0 f1
    simp only [Nat.zero_add] at h
    rw [parSeq_one] at h
    rw [if_neg (by omega : ¬ p % 2 = 0)] at h
    exact h
  have h2a : parSeq (p + 1) (q - p + 1) f3 f0 = parSeq p (q - p + 1) f0 f3 :=
    parSeq_succ_swap p (q - p + 1) f0 f3
  have h2b : parSeq p (q - p + 1) f0 f3 =
      parSeq p 1 f0 f3 ++ parSeq (p + 1) (q - p) f0 f3 := by
    have h := parSeq_append p 1 (q - p) f0 f3
    rwa [show 1 + (q - p) = q - p + 1 by omega] at h
  have h2c : parSeq (p + 1) (q - p) f0 f3 =
      parSeq (p + 1) (q - p - 1) f0 f3 ++ parSeq q 1 f0 f3 := by
    have h := parSeq_append (p + 1) (q - p - 1) 1 f0 f3
    rw [show q - p - 1 + 1 = q - p by omega, show p + 1 + (q - p - 1) = q by omega] at h
    exact h
  have h2 : parSeq (p + 1) (q - p + 1) f3 f0 =
      [f3] ++ (parSeq (p + 1) (q - p - 1) f0 f3 ++ [f0]) := by
    rw [h2a, h2b, h2c]
    have hp1 : parSeq p 1 f0 f3 = [f3] := by
      rw [parSeq_one]; simp [hp2]
    have hq1 : parSeq q 1 f0 f3 = [f0] := by
      rw [parSeq_one]; simp [hq2]
    rw [hp1, hq1]
  have h3a : parSeq (q + 2) (i - q + 2) f2 f3 =
      parSeq (q + 1) (i - q + 2) f3 f2 := by
    exact parSeq_succ_swap (q + 1) (i - q + 2) f3 f2
  have h3b : parSeq (q + 1) (i - q + 2) f3 f2 =
      parSeq (q + 1) 1 f3 f2 ++ parSeq (q + 2) (i - q + 1) f3 f2 := by
    have h := parSeq_append (q + 1) 1 (i - q + 1) f3 f2
    rwa [show 1 + (i - q + 1) = i - q + 2 by omega] at h
  have h3c : parSeq (q + 2) (i - q + 1) f3 f2 =
      parSeq (q + 1) (i - q + 1) f2 f3 :=
    parSeq_succ_swap (q + 1) (i - q + 1) f2 f3
  have h3d : parSeq (q + 1) (i - q + 1) f2 f3 =
      parSeq (q + 1) (i - q - 1) f2 f3 ++ parSeq i 2 f2 f3 := by
    have h := parSeq_append (q + 1) (i - q - 1) 2 f2 f3
    rw [show i - q - 1 + 2 = i - q + 1 by omega, show q + 1 + (i - q - 1) = i by omega] at h
    exact h
  have h3 : parSeq (q + 2) (i - q + 2) f2 f3 =
      [f2] ++ (parSeq (q + 1) (i - q - 1) f2 f3 ++ parSeq i 2 f2 f3) := by
    rw [h3a, h3b, h3c, h3d]
    have hq1 : parSeq (q + 1) 1 f3 f2 = [f2] := by
      rw [parSeq_one]
      have hqo : (q + 1) % 2 = 1 := by omega
      simp [hqo]
    rw [hq1]
  rw [h1, h2, h3]
  simp only [List.append_assoc]
  rfl



theorem replicate_eq_map_range (i : ℕ) (b : Bool) :
    List.replicate i b = (List.range i).map (fun _ => b) := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp

theorem mem_trFGoodBits_cases (i : ℕ) {bits : List Bool}
    (h : bits ∈ trFGoodBits i) :
    bits = List.replicate i false ∨
      (∃ p < i, bits = (List.range i).map (fun j => j == p)) ∨
      (∃ p q, p < q ∧ q < i ∧ (p + q) % 2 = 1 ∧
        bits = (List.range i).map (fun j => (j == p) || (j == q))) := by
  dsimp only [trFGoodBits] at h
  rcases List.mem_cons.mp h with hz | hsp
  · exact Or.inl hz
  · rcases List.mem_append.mp hsp with hs | hp
    · rw [List.mem_map] at hs
      obtain ⟨p, hpm, rfl⟩ := hs
      rw [List.mem_range] at hpm
      exact Or.inr (Or.inl ⟨p, hpm, rfl⟩)
    · rw [List.mem_flatMap] at hp
      obtain ⟨p, hpm, hpq⟩ := hp
      rw [List.mem_range] at hpm
      rw [List.mem_filterMap] at hpq
      obtain ⟨q, hqm, hfilt⟩ := hpq
      rw [List.mem_range] at hqm
      by_cases hcond : p < q ∧ (p + q) % 2 = 1
      · rw [if_pos hcond] at hfilt
        simp only [Option.some.injEq] at hfilt
        exact Or.inr (Or.inr ⟨p, q, hcond.1, hqm, hcond.2, hfilt.symm⟩)
      · rw [if_neg hcond] at hfilt
        simp at hfilt

theorem trFWord_goodBundle : WordBundle := by
  refine ⟨?goodWord⟩
  intro i bits hbits
  rcases mem_trFGoodBits_cases i hbits with hzero | hsingle | hpair
  · have hbitsmap : bits = (List.range i).map (fun _ => false) := by
      rw [hzero, replicate_eq_map_range]
    rw [hbitsmap, trFWord_range i (fun _ => false), trFWordMap_false i]
    by_cases hi : i % 2 = 0
    · refine ⟨i + 1, i + 3, ?_, ?_⟩
      · exact ⟨by omega, by omega, by omega, by omega,
          Or.inl ⟨by omega, by omega, by omega⟩⟩
      · rw [niceWord_zero_even i hi]
    · refine ⟨i + 3, i + 1, ?_, ?_⟩
      · exact ⟨by omega, by omega, by omega, by omega,
          Or.inr ⟨by omega, by omega, by omega⟩⟩
      · rw [niceWord_zero_odd i hi]
  · rcases hsingle with ⟨p, hp, hbitsEq⟩
    rw [hbitsEq, trFWord_range i (fun j => j == p), trFWordMap_single i p hp]
    by_cases hp2 : p % 2 = 0
    · by_cases hi2 : i % 2 = 0
      · refine ⟨p + 1, i + 3, ?_, ?_⟩
        · exact ⟨by omega, by omega, by omega, by omega,
            Or.inl ⟨by omega, by omega, by omega⟩⟩
        · exact (niceWord_single_even_even i p hp hp2 hi2).symm
      · refine ⟨p + 1, i + 2, ?_, ?_⟩
        · exact ⟨by omega, by omega, by omega, by omega,
            Or.inl ⟨by omega, by omega, by omega⟩⟩
        · exact (niceWord_single_even_odd i p hp hp2 hi2).symm
    · by_cases hi2 : i % 2 = 0
      · refine ⟨i + 2, p + 1, ?_, ?_⟩
        · exact ⟨by omega, by omega, by omega, by omega,
            Or.inr ⟨by omega, by omega, by omega⟩⟩
        · exact (niceWord_single_odd_even i p hp hp2 hi2).symm
      · refine ⟨i + 3, p + 1, ?_, ?_⟩
        · exact ⟨by omega, by omega, by omega, by omega,
            Or.inr ⟨by omega, by omega, by omega⟩⟩
        · exact (niceWord_single_odd_odd i p hp hp2 hi2).symm
  · rcases hpair with ⟨p, q, hpq, hqi, hpar, hbitsEq⟩
    have hpar' : p % 2 ≠ q % 2 := by omega
    rw [hbitsEq, trFWord_range i (fun j => (j == p) || (j == q)),
      trFWordMap_pair i p q hpq hqi hpar']
    by_cases hp2 : p % 2 = 0
    · have hq2 : q % 2 = 1 := by omega
      refine ⟨p + 1, q + 2, ?_, ?_⟩
      · exact ⟨by omega, by omega, by omega, by omega,
          Or.inl ⟨by omega, by omega, by omega⟩⟩
      · exact (niceWord_pair_even_odd i p q hpq hqi hp2 hq2).symm
    · have hp1 : p % 2 = 1 := by omega
      have hq0 : q % 2 = 0 := by omega
      refine ⟨q + 2, p + 1, ?_, ?_⟩
      · exact ⟨by omega, by omega, by omega, by omega,
          Or.inr ⟨by omega, by omega, by omega⟩⟩
      · exact (niceWord_pair_odd_even i p q hpq hqi hp1 hq0).symm

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Structure
