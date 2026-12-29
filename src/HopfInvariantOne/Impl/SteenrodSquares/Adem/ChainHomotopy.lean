import HopfInvariantOne.Impl.SteenrodSquares.Adem.Ez3Map

/-!
# BMM Chain Homotopy `Φ`, `Ψ = ez3 ∘ Φ ∘ awV4`, and `bmmSymCycle_isCoinvariantBoundary`

This module completes BMM (2021) §3.2–§3.3:
1. Constructs `tildeAW : E2Tensor2 d →ₗ[ZMod 2] E2Tensor2 d` (BMM Theorem 2.2 / §3.2.4)
   and proves `tildeAW_diff`.
2. Constructs `phiMap : E2Tensor2 d →ₗ[ZMod 2] E2Tensor3 d` (`(Id ⊗ ~AW_Δ) ∘ (AW_Δ ⊗ Id)`,
   BMM Formula (3.1)) and proves `phiMap_equivariant` and `phiMap_diff`.
3. Composes `psiMap = ez3 ∘ phiMap ∘ awV4 : NormBarG V₄ d →ₗ[ZMod 2] NormBarE 4 d` and applies
   `joinHomotopy_coinvariantBoundary` (Application 2) to relate `ez3 (phiMap (e2T2 p q))` to
   `barCompV4 p q`.
4. Combines with `barCompV4_sym_coinv`, `barComp22_drop_bits_coinv`, and `barComp22_swap_coinv`
   to prove `bmmSymCycle_isCoinvariantBoundary (p q : ℕ) : IsCoinvariantBoundary (bmmSymCycle p q)`.
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Adem

open HopfInvariantOne.Impl.SteenrodSquares

/-! ### Part 0: `ZMod 2` and Binomial Coefficient Identities -/

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> decide

private lemma choose_succ_succ_zmod2 (n k : ℕ) :
    ((Nat.choose (n + 1) (k + 1) : ℕ) : ZMod 2) =
      ((Nat.choose n k : ℕ) : ZMod 2) + ((Nat.choose n (k + 1) : ℕ) : ZMod 2) := by
  rw [Nat.choose_succ_succ, Nat.cast_add]

private lemma choose_add_two_zmod2 (r n : ℕ) :
    ((Nat.choose (r + 2) (n + 1) : ℕ) : ZMod 2) =
      (if 0 < n then ((Nat.choose r (n - 1) : ℕ) : ZMod 2) else 0) +
      ((Nat.choose r (n + 1) : ℕ) : ZMod 2) := by
  cases n with
  | zero =>
    simp only [Nat.not_lt_zero, ↓reduceIte, zero_add, Nat.choose_one_right, Nat.cast_add,
      Nat.cast_ofNat]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, add_zero]
  | succ m =>
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
    rw [choose_succ_succ_zmod2 (r + 1) (m + 1), choose_succ_succ_zmod2 r m,
      choose_succ_succ_zmod2 r (m + 1)]
    have hadd : ∀ (a b c : ZMod 2), (a + b) + (b + c) = a + c := fun a b c => by
      calc (a + b) + (b + c) = (a + c) + (b + b) := by abel
        _ = a + c := by rw [zmod2_add_self, add_zero]
    exact hadd _ _ _

/-- Coefficient `c^ε_{n, k, j}` mod 2 from BMM Theorem 2.2 (§3.2.4):
- `ε = false`: `C(j + 1, n + 1) * C(n + k - j, n)` mod 2
- `ε = true`:  `C(j, n + 1) * C(n + k - j, n)` mod 2 -/
def tildeAWCoeff (n k j : ℕ) (ε : Bool) : ZMod 2 :=
  if j ≤ n + k then
    if ε then
      ((Nat.choose j (n + 1) * Nat.choose (n + k - j) n : ℕ) : ZMod 2)
    else
      ((Nat.choose (j + 1) (n + 1) * Nat.choose (n + k - j) n : ℕ) : ZMod 2)
  else 0

private lemma tildeAWCoeff_add_bool (n k j : ℕ) (hj : j ≤ n + k) :
    tildeAWCoeff n k j false + tildeAWCoeff n k j true =
      ((Nat.choose j n : ℕ) : ZMod 2) * ((Nat.choose (n + k - j) n : ℕ) : ZMod 2) := by
  simp only [tildeAWCoeff, if_pos hj, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul]
  rw [← add_mul, choose_succ_succ_zmod2]
  have hcancel : ∀ (a b : ZMod 2), (a + b) + b = a := fun a b => by
    rw [add_assoc, zmod2_add_self, add_zero]
  rw [hcancel]

private lemma tildeAWCoeff_tt (n k d r : ℕ) (hd : n + k = d + 1) (hr : r ≤ d) :
    tildeAWCoeff n k (r + 1) true =
      if 0 < k then tildeAWCoeff n (k - 1) r false else 0 := by
  have h1 : r + 1 ≤ n + k := by omega
  have hsub1 : n + k - (r + 1) = d - r := by omega
  simp only [tildeAWCoeff, if_pos h1, ↓reduceIte, hsub1, Nat.cast_mul]
  by_cases hk : 0 < k
  · rw [if_pos hk]
    have h2 : r ≤ n + (k - 1) := by omega
    have hsub2 : n + (k - 1) - r = d - r := by omega
    simp only [if_pos h2, Bool.false_eq_true, ↓reduceIte, hsub2, Nat.cast_mul]
  · rw [if_neg hk]
    have hlt : d - r < n := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

private lemma tildeAWCoeff_tf (n k d r : ℕ) (hd : n + k = d + 1) (hr : r ≤ d) :
    tildeAWCoeff n k (r + 1) false =
      (if 0 < n then tildeAWCoeff (n - 1) k (d - r) true else 0) +
      (if 0 < k then tildeAWCoeff n (k - 1) r true else 0) := by
  have h1 : r + 1 ≤ n + k := by omega
  have hsub1 : n + k - (r + 1) = d - r := by omega
  simp only [tildeAWCoeff, if_pos h1, Bool.false_eq_true, ↓reduceIte, hsub1, Nat.cast_mul]
  rw [choose_add_two_zmod2 r n, add_mul]
  congr 1
  · by_cases hn : 0 < n
    · rw [if_pos hn, if_pos hn]
      have h2 : d - r ≤ (n - 1) + k := by omega
      have hsub2 : (n - 1) + k - (d - r) = r := by omega
      have hn1 : n - 1 + 1 = n := by omega
      simp only [if_pos h2, ↓reduceIte, hsub2, hn1, Nat.cast_mul, mul_comm]
    · rw [if_neg hn, if_neg hn, zero_mul]
  · by_cases hk : 0 < k
    · rw [if_pos hk]
      have h2 : r ≤ n + (k - 1) := by omega
      have hsub2 : n + (k - 1) - r = d - r := by omega
      simp only [if_pos h2, ↓reduceIte, hsub2, Nat.cast_mul]
    · rw [if_neg hk]
      have hlt : d - r < n := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

private lemma tildeAWCoeff_ft (n k d r : ℕ) (hd : n + k = d + 1) (hr : r ≤ d) :
    tildeAWCoeff n k (r + 1) true + tildeAWCoeff n k r false + tildeAWCoeff n k r true =
      (if 0 < n then tildeAWCoeff (n - 1) k r true else 0) +
      (if 0 < k then tildeAWCoeff n (k - 1) r true else 0) := by
  have h1 : r + 1 ≤ n + k := by omega
  have h0 : r ≤ n + k := by omega
  have hsub1 : n + k - (r + 1) = d - r := by omega
  have hsub0 : n + k - r = (d - r) + 1 := by omega
  rw [add_assoc, tildeAWCoeff_add_bool n k r h0]
  simp only [tildeAWCoeff, if_pos h1, ↓reduceIte, hsub1, hsub0, Nat.cast_mul]
  cases n with
  | zero =>
    have hk : 0 < k := by omega
    have h2 : r ≤ k - 1 := by omega
    have hsub2 : k - 1 - r = d - r := by omega
    simp only [Nat.not_lt_zero, ↓reduceIte, zero_add, Nat.choose_zero_right, Nat.cast_one,
      mul_one, Nat.choose_one_right, Nat.cast_add, if_pos hk, if_pos h2, hsub2]
    have hcancel : ∀ (a : ZMod 2), a + 1 + 1 = a := fun a => by
      rw [add_assoc, zmod2_add_self, add_zero]
    exact hcancel _
  | succ m =>
    have hn : 0 < m + 1 := Nat.succ_pos m
    rw [if_pos hn]
    have h2 : r ≤ m + k := by omega
    have hsub2 : m + k - r = d - r := by omega
    simp only [Nat.add_sub_cancel, if_pos h2, ↓reduceIte, hsub2, Nat.cast_mul]
    rw [choose_succ_succ_zmod2 (d - r) m, mul_add, choose_succ_succ_zmod2 r (m + 1), add_mul]
    by_cases hk : 0 < k
    · rw [if_pos hk]
      have h3 : r ≤ m + 1 + (k - 1) := by omega
      have hsub3 : m + 1 + (k - 1) - r = d - r := by omega
      simp only [if_pos h3, ↓reduceIte, hsub3, Nat.cast_mul]
      have hcancel : ∀ (a b c : ZMod 2), (a + b) + (c + a) = c + b := fun a b c => by
        calc (a + b) + (c + a) = (c + b) + (a + a) := by abel
          _ = c + b := by rw [zmod2_add_self, add_zero]
      exact hcancel _ _ _
    · rw [if_neg hk, add_zero]
      have hlt : d - r < m + 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
      simp

private lemma tildeAWCoeff_ff (n k d r : ℕ) (hd : n + k = d + 1) (hr : r ≤ d) :
    tildeAWCoeff n k (r + 1) false + tildeAWCoeff n k r false + tildeAWCoeff n k r true =
      (if 0 < n then
        tildeAWCoeff (n - 1) k r false + tildeAWCoeff (n - 1) k (d - r) false
      else 0) +
      (if 0 < k then tildeAWCoeff n (k - 1) r false else 0) := by
  have h1 : r + 1 ≤ n + k := by omega
  have h0 : r ≤ n + k := by omega
  have hsub1 : n + k - (r + 1) = d - r := by omega
  have hsub0 : n + k - r = (d - r) + 1 := by omega
  rw [add_assoc, tildeAWCoeff_add_bool n k r h0]
  simp only [tildeAWCoeff, if_pos h1, Bool.false_eq_true, ↓reduceIte, hsub1, hsub0, Nat.cast_mul]
  cases n with
  | zero =>
    have hk : 0 < k := by omega
    have h2 : r ≤ k - 1 := by omega
    have hsub2 : k - 1 - r = d - r := by omega
    simp only [Nat.not_lt_zero, ↓reduceIte, zero_add, Nat.choose_zero_right, Nat.cast_one,
      mul_one, Nat.choose_one_right, Nat.cast_add, Nat.cast_ofNat, if_pos hk, if_pos h2,
      Bool.false_eq_true, hsub2]
    have hcancel : ∀ (a : ZMod 2), a + 1 + 1 + 1 = a + 1 := fun a => by
      rw [add_assoc (a + 1), zmod2_add_self, add_zero]
    exact hcancel _
  | succ m =>
    have hn : 0 < m + 1 := Nat.succ_pos m
    rw [if_pos hn]
    have h2a : r ≤ m + k := by omega
    have h2b : d - r ≤ m + k := by omega
    have hsub2a : m + k - r = d - r := by omega
    have hsub2b : m + k - (d - r) = r := by omega
    simp only [Nat.add_sub_cancel, if_pos h2a, if_pos h2b, Bool.false_eq_true, ↓reduceIte,
      hsub2a, hsub2b, Nat.cast_mul]
    rw [choose_succ_succ_zmod2 (r + 1) (m + 1), add_mul]
    rw [choose_succ_succ_zmod2 (d - r) m, mul_add]
    have hpascal : ((Nat.choose (r + 1) (m + 1) : ℕ) : ZMod 2) =
        ((Nat.choose r m : ℕ) : ZMod 2) + ((Nat.choose r (m + 1) : ℕ) : ZMod 2) :=
      choose_succ_succ_zmod2 r m
    by_cases hk : 0 < k
    · rw [if_pos hk]
      have h3 : r ≤ m + 1 + (k - 1) := by omega
      have hsub3 : m + 1 + (k - 1) - r = d - r := by omega
      simp only [if_pos h3, Bool.false_eq_true, ↓reduceIte, hsub3, Nat.cast_mul]
      rw [add_mul, hpascal, add_mul, add_mul]
      have hm1 : ((Nat.choose (d - r) m : ℕ) : ZMod 2) * ((Nat.choose r m : ℕ) : ZMod 2) =
          ((Nat.choose r m : ℕ) : ZMod 2) * ((Nat.choose (d - r) m : ℕ) : ZMod 2) := mul_comm _ _
      have hm2 : ((Nat.choose (d - r) (m + 1) : ℕ) : ZMod 2) * ((Nat.choose r m : ℕ) : ZMod 2) =
          ((Nat.choose r m : ℕ) : ZMod 2) * ((Nat.choose (d - r) (m + 1) : ℕ) : ZMod 2) := mul_comm _ _
      rw [hm1, hm2]
      have hring : ∀ (A B C D E : ZMod 2),
          ((A + B) + C) + (D + B) = ((E + D) + (E + A)) + C := fun A B C D E => by
        calc ((A + B) + C) + (D + B) = (A + C + D) + (B + B) := by abel
          _ = A + C + D := by rw [zmod2_add_self, add_zero]
          _ = (A + C + D) + (E + E) := by rw [zmod2_add_self, add_zero]
          _ = ((E + D) + (E + A)) + C := by abel
      exact hring _ _ _ _ _
    · rw [if_neg hk, add_zero]
      have hlt : d - r < m + 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, mul_zero, mul_zero,
        add_zero, add_zero, zero_add, add_zero]
      rw [hpascal, add_mul, mul_comm ((Nat.choose (d - r) m : ℕ) : ZMod 2)]
      have hcancel : ∀ (a b : ZMod 2), (a + b) + a = b := fun a b => by
        calc (a + b) + a = b + (a + a) := by abel
          _ = b := by rw [zmod2_add_self, add_zero]
      exact (hcancel _ _).symm

/-! ### Part 1: `tildeAW : E2Tensor2 d →ₗ[ZMod 2] E2Tensor2 d` (BMM §3.2.4) -/

/-- Swap operator `S : E2Tensor2 d →ₗ[ZMod 2] E2Tensor2 d` exchanging the two `EΣ₂` factors. -/
noncomputable def swapT2 (d : ℕ) : E2Tensor2 d →ₗ[ZMod 2] E2Tensor2 d :=
  Finsupp.linearCombination (ZMod 2) fun p =>
    Finsupp.single (⟨d - p.1.1, by omega⟩, p.2.2, p.2.1) (1 : ZMod 2)

lemma swapT2_single (d : ℕ) (p : E2Basis2 d) :
    swapT2 d (Finsupp.single p 1) =
      Finsupp.single (⟨d - p.1.1, by omega⟩, p.2.2, p.2.1) 1 := by
  simp [swapT2]

lemma swapT2_invol (d : ℕ) (x : E2Tensor2 d) : swapT2 d (swapT2 d x) = x := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [map_add, ha, hb]
  | hsingle p c =>
    have hsc : Finsupp.single p c = c • Finsupp.single p (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, map_smul, map_smul, swapT2_single, swapT2_single]
    congr 1; congr 1
    rcases p with ⟨⟨r, hr⟩, b₁, b₂⟩
    dsimp only; congr 1; apply Fin.ext; dsimp only; omega

set_option maxHeartbeats 400000 in
lemma swapT2_diff (d : ℕ) (x : E2Tensor2 (d + 1)) :
    e2Tensor2Diff d (swapT2 (d + 1) x) = swapT2 d (e2Tensor2Diff d x) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [LinearMap.map_add, ha, hb]
  | hsingle p c =>
    have hsc : Finsupp.single p c = c • Finsupp.single p (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]; congr 1
    rcases p with ⟨⟨r, hr⟩, b₁, b₂⟩
    conv_lhs => rw [swapT2_single, e2Tensor2Diff_single, add_comm]
    conv_rhs => rw [e2Tensor2Diff_single, LinearMap.map_add]
    dsimp only
    congr 1
    · by_cases h : 0 < r
      · have h' : d + 1 - r < d + 1 := by omega
        conv_lhs => rw [dif_pos h']
        conv_rhs => rw [dif_pos h, LinearMap.map_add, swapT2_single, swapT2_single]
        dsimp only
        have hfin : (⟨d + 1 - r, by omega⟩ : Fin (d + 1)) = ⟨d - (r - 1), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin]
      · have h' : ¬ d + 1 - r < d + 1 := by omega
        conv_lhs => rw [dif_neg h']
        conv_rhs => rw [dif_neg h, LinearMap.map_zero]
    · by_cases h : r < d + 1
      · have h' : 0 < d + 1 - r := by omega
        conv_lhs => rw [dif_pos h']
        conv_rhs => rw [dif_pos h, LinearMap.map_add, swapT2_single, swapT2_single]
        dsimp only
        have hfin : (⟨d + 1 - r - 1, by omega⟩ : Fin (d + 1)) = ⟨d - r, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin]
      · have h' : ¬ 0 < d + 1 - r := by omega
        conv_lhs => rw [dif_neg h']
        conv_rhs => rw [dif_neg h, LinearMap.map_zero]

/-- `~AW_Δ : E2Tensor2 d →ₗ[ZMod 2] E2Tensor2 d` (BMM Theorem 2.2 / §3.2.4). -/
noncomputable def tildeAW (d : ℕ) : E2Tensor2 d →ₗ[ZMod 2] E2Tensor2 d :=
  Finsupp.linearCombination (ZMod 2) fun p =>
    let n := p.1.1
    let k := d - n
    let b := p.2.1
    let a := p.2.2
    let base : E2Tensor2 d :=
      ∑ j : Fin (d + 1),
        (tildeAWCoeff n k j.1 false • Finsupp.single (j, a, a) (1 : ZMod 2) +
         tildeAWCoeff n k j.1 true • Finsupp.single (j, a, !a) (1 : ZMod 2))
    if b then swapT2 d base else base

lemma tildeAW_single_false (d : ℕ) (n : Fin (d + 1)) (a : Bool) :
    tildeAW d (Finsupp.single (n, false, a) 1) =
      ∑ j : Fin (d + 1),
        (tildeAWCoeff n.1 (d - n.1) j.1 false • Finsupp.single (j, a, a) (1 : ZMod 2) +
         tildeAWCoeff n.1 (d - n.1) j.1 true • Finsupp.single (j, a, !a) (1 : ZMod 2)) := by
  simp [tildeAW]

lemma tildeAW_single_true (d : ℕ) (n : Fin (d + 1)) (a : Bool) :
    tildeAW d (Finsupp.single (n, true, a) 1) =
      swapT2 d (tildeAW d (Finsupp.single (n, false, a) 1)) := by
  simp [tildeAW]

private lemma tildeAW_flip_a (d : ℕ) (n : Fin (d + 1)) (b a : Bool) :
    tildeAW d (Finsupp.single (n, b, !a) 1) =
      e2Tensor2Action d (perm2Swap, perm2Swap) (tildeAW d (Finsupp.single (n, b, a) 1)) := by
  have hswap_act : ∀ x : E2Tensor2 d,
      swapT2 d (e2Tensor2Action d (perm2Swap, perm2Swap) x) =
        e2Tensor2Action d (perm2Swap, perm2Swap) (swapT2 d x) := by
    intro x
    induction x using Finsupp.induction_linear with
    | h0 => simp
    | hadd u v hu hv => simp [map_add, hu, hv]
    | hsingle p c =>
      have hsc : Finsupp.single p c = c • Finsupp.single p (1 : ZMod 2) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsc, map_smul, map_smul, map_smul, map_smul]; congr 1
      rw [e2Tensor2Action_single, swapT2_single, swapT2_single, e2Tensor2Action_single]
  have hfalse : tildeAW d (Finsupp.single (n, false, !a) 1) =
      e2Tensor2Action d (perm2Swap, perm2Swap) (tildeAW d (Finsupp.single (n, false, a) 1)) := by
    rw [tildeAW_single_false, tildeAW_single_false, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, map_smul, map_smul, e2Tensor2Action_single, e2Tensor2Action_single]
    simp only [perm2Bit_swap, Bool.xor_true]
  cases b
  · exact hfalse
  · rw [tildeAW_single_true, tildeAW_single_true, hfalse, hswap_act]

private lemma e2Tensor2Diff_single_apply (d : ℕ) (j : Fin (d + 2)) (a b : Bool)
    (r : Fin (d + 1)) (e₁ e₂ : Bool) :
    (e2Tensor2Diff d (Finsupp.single (j, a, b) 1)) (r, e₁, e₂) =
      (if j = r.succ ∧ e₂ = b then (1 : ZMod 2) else 0) +
      (if j = r.castSucc ∧ e₁ = a then (1 : ZMod 2) else 0) := by
  rw [e2Tensor2Diff_single, Finsupp.add_apply]
  congr 1
  · by_cases hj : 0 < j.1
    · rw [dif_pos hj, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      by_cases hje : j = r.succ
      · subst hje; cases a <;> cases b <;> cases e₁ <;> cases e₂ <;> simp
      · have hne : (⟨j.1 - 1, by omega⟩ : Fin (d + 1)) ≠ r := by
          intro heq; apply hje; apply Fin.ext; simp only [Fin.val_succ]
          have := congrArg Fin.val heq; dsimp only at this; omega
        simp [hne, hje]
    · rw [dif_neg hj, Finsupp.zero_apply]
      have hne : j ≠ r.succ := by intro heq; rw [heq] at hj; simp at hj
      simp [hne]
  · by_cases hj : j.1 < d + 1
    · rw [dif_pos hj, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      by_cases hje : j = r.castSucc
      · subst hje; cases a <;> cases b <;> cases e₁ <;> cases e₂ <;> simp
      · have hne : (⟨j.1, by omega⟩ : Fin (d + 1)) ≠ r := by
          intro heq; apply hje; apply Fin.ext; simp only [Fin.coe_castSucc]
          exact congrArg Fin.val heq
        simp [hne, hje]
    · rw [dif_neg hj, Finsupp.zero_apply]
      have hne : j ≠ r.castSucc := by intro heq; rw [heq] at hj; exact hj r.isLt
      simp [hne]

/-- `tildeAW` is a chain map: `∂ ∘ ~AW_Δ = ~AW_Δ ∘ ∂`. -/
theorem tildeAW_diff (d : ℕ) (x : E2Tensor2 (d + 1)) :
    e2Tensor2Diff d (tildeAW (d + 1) x) = tildeAW d (e2Tensor2Diff d x) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [map_add, ha, hb]
  | hsingle p c =>
    have hsc : Finsupp.single p c = c • Finsupp.single p (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, map_smul, map_smul, map_smul, map_smul]; congr 1
    have hmain : ∀ (n : Fin (d + 2)),
        e2Tensor2Diff d (tildeAW (d + 1) (Finsupp.single (n, false, false) 1)) =
          tildeAW d (e2Tensor2Diff d (Finsupp.single (n, false, false) 1)) := by
      intro n
      have hhd : n.1 + (d + 1 - n.1) = d + 1 := by omega
      ext ⟨r, e₁, e₂⟩
      -- LHS at `(r, e₁, e₂)`
      rw [tildeAW_single_false, map_sum, Finsupp.finset_sum_apply]
      have hlhs :
          (∑ j : Fin (d + 2),
            (e2Tensor2Diff d
              (tildeAWCoeff n.1 (d + 1 - n.1) j.1 false • Finsupp.single (j, false, false) 1 +
               tildeAWCoeff n.1 (d + 1 - n.1) j.1 true • Finsupp.single (j, false, !false) 1))
              (r, e₁, e₂)) =
          (if e₂ = false then tildeAWCoeff n.1 (d + 1 - n.1) (r.1 + 1) false
           else tildeAWCoeff n.1 (d + 1 - n.1) (r.1 + 1) true) +
          (if e₁ = false then
            tildeAWCoeff n.1 (d + 1 - n.1) r.1 false + tildeAWCoeff n.1 (d + 1 - n.1) r.1 true
           else 0) := by
        have hterm : ∀ j : Fin (d + 2),
            (e2Tensor2Diff d
              (tildeAWCoeff n.1 (d + 1 - n.1) j.1 false • Finsupp.single (j, false, false) 1 +
               tildeAWCoeff n.1 (d + 1 - n.1) j.1 true • Finsupp.single (j, false, !false) 1))
              (r, e₁, e₂) =
            (if j = r.succ then
              if e₂ = false then tildeAWCoeff n.1 (d + 1 - n.1) (r.1 + 1) false
              else tildeAWCoeff n.1 (d + 1 - n.1) (r.1 + 1) true
            else 0) +
            (if j = r.castSucc then
              if e₁ = false then
                tildeAWCoeff n.1 (d + 1 - n.1) r.1 false + tildeAWCoeff n.1 (d + 1 - n.1) r.1 true
              else 0
            else 0) := by
          intro j
          rw [map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
            smul_eq_mul, smul_eq_mul, Bool.not_false,
            e2Tensor2Diff_single_apply, e2Tensor2Diff_single_apply]
          have hne : r.succ ≠ r.castSucc := by
            intro h; have := congrArg Fin.val h; simp at this
          by_cases hj1 : j = r.succ <;> by_cases hj2 : j = r.castSucc <;>
            cases e₁ <;> cases e₂ <;> simp [hj1, hj2, hne, hne.symm]
        conv_lhs => arg 2; ext j; rw [hterm j]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hlhs]
      -- RHS at `(r, e₁, e₂)`
      have hEvalF : ∀ (m : Fin (d + 1)),
          (tildeAW d (Finsupp.single (m, false, false) 1)) (r, e₁, e₂) =
          if e₁ = false then
            if e₂ = false then tildeAWCoeff m.1 (d - m.1) r.1 false
            else tildeAWCoeff m.1 (d - m.1) r.1 true
          else 0 := by
        intro m
        rw [tildeAW_single_false, Finsupp.finset_sum_apply]
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Bool.not_false,
          Finsupp.single_apply]
        rw [Finset.sum_eq_single r]
        · cases e₁ <;> cases e₂ <;> simp
        · intro j _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hEvalT : ∀ (m : Fin (d + 1)),
          (tildeAW d (Finsupp.single (m, true, false) 1)) (r, e₁, e₂) =
          if e₂ = false then
            if e₁ = false then tildeAWCoeff m.1 (d - m.1) (d - r.1) false
            else tildeAWCoeff m.1 (d - m.1) (d - r.1) true
          else 0 := by
        intro m
        rw [tildeAW_single_true, tildeAW_single_false, map_sum, Finsupp.finset_sum_apply]
        have hsing : ∀ j : Fin (d + 1),
            (swapT2 d (tildeAWCoeff m.1 (d - m.1) j.1 false • Finsupp.single (j, false, false) 1 +
                       tildeAWCoeff m.1 (d - m.1) j.1 true • Finsupp.single (j, false, !false) 1))
              (r, e₁, e₂) =
            if j = ⟨d - r.1, by omega⟩ then
              if e₂ = false then
                if e₁ = false then tildeAWCoeff m.1 (d - m.1) (d - r.1) false
                else tildeAWCoeff m.1 (d - m.1) (d - r.1) true
              else 0
            else 0 := by
          intro j
          rw [map_add, map_smul, map_smul, swapT2_single, swapT2_single]
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Bool.not_false,
            Finsupp.single_apply]
          by_cases hj : j = ⟨d - r.1, by omega⟩
          · subst hj
            have hrr : (⟨d - (d - r.1), by omega⟩ : Fin (d + 1)) = r :=
              Fin.ext (by dsimp only; have := r.isLt; omega)
            rw [hrr]; cases e₁ <;> cases e₂ <;> simp
          · have hne : (⟨d - j.1, by omega⟩ : Fin (d + 1)) ≠ r := by
              intro heq; apply hj; apply Fin.ext; dsimp only
              have hval := congrArg Fin.val heq; dsimp only at hval
              have := j.isLt; have := r.isLt; omega
            simp [hne, hj]
        conv_lhs => arg 2; ext j; rw [hsing j]
        rw [Finset.sum_ite_eq']; simp
      have hEvalA : ∀ (m : Fin (d + 1)),
          (tildeAW d (Finsupp.single (m, false, true) 1)) (r, e₁, e₂) =
          if e₁ = true then
            if e₂ = true then tildeAWCoeff m.1 (d - m.1) r.1 false
            else tildeAWCoeff m.1 (d - m.1) r.1 true
          else 0 := by
        intro m
        rw [tildeAW_single_false, Finsupp.finset_sum_apply]
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Bool.not_true,
          Finsupp.single_apply]
        rw [Finset.sum_eq_single r]
        · cases e₁ <;> cases e₂ <;> simp
        · intro j _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [e2Tensor2Diff_single, map_add, Finsupp.add_apply]
      dsimp only
      have h1 : (tildeAW d (if hr : 0 < n.1 then
            Finsupp.single (⟨n.1 - 1, by omega⟩, false, false) (1 : ZMod 2) +
            Finsupp.single (⟨n.1 - 1, by omega⟩, !false, false) 1 else 0)) (r, e₁, e₂) =
          if 0 < n.1 then
            (if e₁ = false then
              if e₂ = false then tildeAWCoeff (n.1 - 1) (d + 1 - n.1) r.1 false
              else tildeAWCoeff (n.1 - 1) (d + 1 - n.1) r.1 true
            else 0) +
            (if e₂ = false then
              if e₁ = false then tildeAWCoeff (n.1 - 1) (d + 1 - n.1) (d - r.1) false
              else tildeAWCoeff (n.1 - 1) (d + 1 - n.1) (d - r.1) true
            else 0)
          else 0 := by
        by_cases hn : 0 < n.1
        · rw [dif_pos hn, if_pos hn, map_add, Finsupp.add_apply, Bool.not_false, hEvalF, hEvalT]
          have hsub : d - (n.1 - 1) = d + 1 - n.1 := by omega
          dsimp only; rw [hsub]
        · rw [dif_neg hn, if_neg hn, map_zero, Finsupp.zero_apply]
      have h2 : (tildeAW d (if hs : n.1 < d + 1 then
            Finsupp.single (⟨n.1, by omega⟩, false, false) (1 : ZMod 2) +
            Finsupp.single (⟨n.1, by omega⟩, false, !false) 1 else 0)) (r, e₁, e₂) =
          if 0 < d + 1 - n.1 then
            (if e₁ = false then
              if e₂ = false then tildeAWCoeff n.1 (d + 1 - n.1 - 1) r.1 false
              else tildeAWCoeff n.1 (d + 1 - n.1 - 1) r.1 true
            else 0) +
            (if e₁ = true then
              if e₂ = true then tildeAWCoeff n.1 (d + 1 - n.1 - 1) r.1 false
              else tildeAWCoeff n.1 (d + 1 - n.1 - 1) r.1 true
            else 0)
          else 0 := by
        by_cases hk : 0 < d + 1 - n.1
        · have hs : n.1 < d + 1 := by omega
          rw [dif_pos hs, if_pos hk, map_add, Finsupp.add_apply, Bool.not_false, hEvalF, hEvalA]
          have hsub : d - n.1 = d + 1 - n.1 - 1 := by omega
          dsimp only; rw [hsub]
        · have hs : ¬ n.1 < d + 1 := by omega
          rw [dif_neg hs, if_neg hk, map_zero, Finsupp.zero_apply]
      rw [h1, h2]
      cases e₁ <;> cases e₂
      · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero, zero_add]
        have := tildeAWCoeff_ff n.1 (d + 1 - n.1) d r.1 hhd (Nat.lt_succ_iff.mp r.isLt)
        rwa [add_assoc] at this
      · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero, zero_add]
        have := tildeAWCoeff_ft n.1 (d + 1 - n.1) d r.1 hhd (Nat.lt_succ_iff.mp r.isLt)
        rwa [add_assoc] at this
      · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero, zero_add]
        exact tildeAWCoeff_tf n.1 (d + 1 - n.1) d r.1 hhd (Nat.lt_succ_iff.mp r.isLt)
      · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero, zero_add, ite_self]
        exact tildeAWCoeff_tt n.1 (d + 1 - n.1) d r.1 hhd (Nat.lt_succ_iff.mp r.isLt)
    -- Lift from `(false, false)` to arbitrary `(b, a)`
    have hact_diff : ∀ (m : ℕ) (g : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) (y : E2Tensor2 (m + 1)),
        e2Tensor2Diff m (e2Tensor2Action (m + 1) g y) = e2Tensor2Action m g (e2Tensor2Diff m y) := by
      intro m g y
      induction y using Finsupp.induction_linear with
      | h0 => simp
      | hadd u v hu hv => simp [map_add, hu, hv]
      | hsingle q c' =>
        have hsc' : Finsupp.single q c' = c' • Finsupp.single q (1 : ZMod 2) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsc', map_smul, map_smul, map_smul, map_smul]; congr 1
        rw [e2Tensor2Action_single, e2Tensor2Diff_single, e2Tensor2Diff_single, map_add]
        congr 1
        · by_cases hr : 0 < q.1.1
          · rw [dif_pos hr, dif_pos hr, map_add, e2Tensor2Action_single, e2Tensor2Action_single]
            simp only [Bool.not_xor]
          · rw [dif_neg hr, dif_neg hr, map_zero]
        · by_cases hs : q.1.1 < m + 1
          · rw [dif_pos hs, dif_pos hs, map_add, e2Tensor2Action_single, e2Tensor2Action_single]
            simp only [Bool.not_xor]
          · rw [dif_neg hs, dif_neg hs, map_zero]
    have htilde_act2 : ∀ (m : ℕ) (y : E2Tensor2 m),
        tildeAW m (e2Tensor2Action m (1, perm2Swap) y) =
          e2Tensor2Action m (perm2Swap, perm2Swap) (tildeAW m y) := by
      intro m y
      induction y using Finsupp.induction_linear with
      | h0 => simp
      | hadd u v hu hv => simp [map_add, hu, hv]
      | hsingle q c' =>
        have hsc' : Finsupp.single q c' = c' • Finsupp.single q (1 : ZMod 2) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsc', map_smul, map_smul, map_smul, map_smul]; congr 1
        rw [e2Tensor2Action_single]
        simp only [perm2Bit_one, perm2Bit_swap, Bool.xor_false, Bool.xor_true]
        exact tildeAW_flip_a m q.1 q.2.1 q.2.2
    have htilde_act1 : ∀ (m : ℕ) (y : E2Tensor2 m),
        tildeAW m (e2Tensor2Action m (perm2Swap, 1) y) = swapT2 m (tildeAW m y) := by
      intro m y
      induction y using Finsupp.induction_linear with
      | h0 => simp
      | hadd u v hu hv => simp [map_add, hu, hv]
      | hsingle q c' =>
        have hsc' : Finsupp.single q c' = c' • Finsupp.single q (1 : ZMod 2) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsc', map_smul, map_smul, map_smul, map_smul]; congr 1
        rw [e2Tensor2Action_single]
        simp only [perm2Bit_one, perm2Bit_swap, Bool.xor_false, Bool.xor_true]
        rcases q with ⟨n', b', a'⟩
        cases b'
        · exact tildeAW_single_true m n' a'
        · rw [Bool.not_true, tildeAW_single_true, swapT2_invol]
    rcases p with ⟨n, b, a⟩
    have hstep_a : e2Tensor2Diff d (tildeAW (d + 1) (Finsupp.single (n, false, a) 1)) =
        tildeAW d (e2Tensor2Diff d (Finsupp.single (n, false, a) 1)) := by
      cases a
      · exact hmain n
      · have hsing : Finsupp.single (n, false, true) (1 : ZMod 2) =
            e2Tensor2Action (d + 1) (1, perm2Swap) (Finsupp.single (n, false, false) 1) := by
          rw [e2Tensor2Action_single]; simp [perm2Bit_one, perm2Bit_swap]
        rw [hsing, htilde_act2, hact_diff, hmain n, hact_diff, htilde_act2]
    cases b
    · exact hstep_a
    · have hsing : Finsupp.single (n, true, a) (1 : ZMod 2) =
          e2Tensor2Action (d + 1) (perm2Swap, 1) (Finsupp.single (n, false, a) 1) := by
        rw [e2Tensor2Action_single]; simp [perm2Bit_one, perm2Bit_swap]
      rw [hsing, htilde_act1, swapT2_diff, hstep_a, hact_diff, htilde_act1]

/-! ### Part 2: `phiMap : E2Tensor2 d →ₗ[ZMod 2] E2Tensor3 d` (BMM Formula (3.1)) -/

/-- Embed `E2Tensor2 m` into `E2Tensor3 d` by prepending `T^{b₀} ~x_r` (with `r + m = d`). -/
noncomputable def embedLast2 (r m d : ℕ) (hd : r + m = d) (b₀ : Bool) :
    E2Tensor2 m →ₗ[ZMod 2] E2Tensor3 d :=
  Finsupp.linearCombination (ZMod 2) fun p =>
    Finsupp.single ⟨(⟨r, by omega⟩, ⟨p.1.1, by omega⟩, b₀, p.2.1, p.2.2), by dsimp only; omega⟩ (1 : ZMod 2)

lemma embedLast2_single (r m d : ℕ) (hd : r + m = d) (b₀ : Bool) (p : E2Basis2 m) :
    embedLast2 r m d hd b₀ (Finsupp.single p 1) =
      Finsupp.single ⟨(⟨r, by omega⟩, ⟨p.1.1, by omega⟩, b₀, p.2.1, p.2.2), by dsimp only; omega⟩ 1 := by
  simp [embedLast2]

private lemma e2Tensor2_cast_zero {m₁ m₂ : ℕ} (he : m₁ = m₂) :
    (he ▸ (0 : E2Tensor2 m₁) : E2Tensor2 m₂) = 0 := by
  subst he; rfl

private lemma e2Tensor2_cast_add {m₁ m₂ : ℕ} (he : m₁ = m₂) (u v : E2Tensor2 m₁) :
    (he ▸ (u + v) : E2Tensor2 m₂) = (he ▸ u) + (he ▸ v) := by
  subst he; rfl

private lemma e2Tensor2_cast_smul {m₁ m₂ : ℕ} (he : m₁ = m₂) (c : ZMod 2) (u : E2Tensor2 m₁) :
    (he ▸ (c • u) : E2Tensor2 m₂) = c • (he ▸ u) := by
  subst he; rfl

private lemma embedLast2_diff_single (r m d : ℕ) (hd : r + m = d + 1) (b₀ : Bool) (p : E2Basis2 m) :
    e2Tensor3Diff d (embedLast2 r m (d + 1) hd b₀ (Finsupp.single p 1)) =
      (if hr : 0 < r then
        embedLast2 (r - 1) m d (by omega) b₀ (Finsupp.single p 1) +
        embedLast2 (r - 1) m d (by omega) (!b₀) (Finsupp.single p 1)
      else 0) +
      (if hm : 0 < m then
        embedLast2 r (m - 1) d (by omega) b₀
          (e2Tensor2Diff (m - 1) ((show m = (m - 1) + 1 by omega) ▸ Finsupp.single p 1))
      else 0) := by
  rw [embedLast2_single, e2Tensor3Diff_single]
  dsimp only
  rw [add_assoc]
  congr 1
  · by_cases hr : 0 < r
    · rw [dif_pos hr, dif_pos hr, embedLast2_single, embedLast2_single]
    · rw [dif_neg hr, dif_neg hr]
  · by_cases hm : 0 < m
    · rw [dif_pos hm]
      have hm1 : m = (m - 1) + 1 := by omega
      have hcast_single :
          (hm1 ▸ Finsupp.single p (1 : ZMod 2) : E2Tensor2 ((m - 1) + 1)) =
          Finsupp.single (⟨p.1.1, by omega⟩, p.2.1, p.2.2) (1 : ZMod 2) := by
        have haux : ∀ (m₁ m₂ : ℕ) (he : m₁ = m₂) (q : E2Basis2 m₁),
            (he ▸ Finsupp.single q (1 : ZMod 2) : E2Tensor2 m₂) =
            Finsupp.single (⟨q.1.1, by omega⟩, q.2.1, q.2.2) (1 : ZMod 2) := by
          intro m₁ m₂ he q; subst he; rfl
        exact haux m ((m - 1) + 1) hm1 p
      rw [hcast_single, e2Tensor2Diff_single]
      conv_rhs => rw [map_add]
      dsimp only
      congr 1
      · by_cases hs : 0 < p.1.1
        · rw [dif_pos hs, dif_pos hs]
          conv_rhs => rw [map_add, embedLast2_single, embedLast2_single]
        · rw [dif_neg hs, dif_neg hs, map_zero]
      · by_cases ht : r + p.1.1 ≤ d
        · have ht' : p.1.1 < (m - 1) + 1 := by omega
          rw [dif_pos ht, dif_pos ht']
          conv_rhs => rw [map_add, embedLast2_single, embedLast2_single]
        · have ht' : ¬ p.1.1 < (m - 1) + 1 := by omega
          rw [dif_neg ht, dif_neg ht', map_zero]
    · rw [dif_neg hm]
      have hs : ¬ 0 < p.1.1 := by omega
      have ht : ¬ r + p.1.1 ≤ d := by omega
      rw [dif_neg hs, dif_neg ht, add_zero]

private lemma embedLast2_diff (r m d : ℕ) (hd : r + m = d + 1) (b₀ : Bool) (y : E2Tensor2 m) :
    e2Tensor3Diff d (embedLast2 r m (d + 1) hd b₀ y) =
      (if hr : 0 < r then
        embedLast2 (r - 1) m d (by omega) b₀ y +
        embedLast2 (r - 1) m d (by omega) (!b₀) y
      else 0) +
      (if hm : 0 < m then
        embedLast2 r (m - 1) d (by omega) b₀
          (e2Tensor2Diff (m - 1) ((show m = (m - 1) + 1 by omega) ▸ y))
      else 0) := by
  induction y using Finsupp.induction_linear with
  | h0 =>
    simp only [map_zero, add_zero]
    by_cases hr : 0 < r <;> by_cases hm : 0 < m
    · simp only [dif_pos hr, dif_pos hm, map_zero, add_zero, e2Tensor2_cast_zero]
    · simp only [dif_pos hr, dif_neg hm, map_zero, add_zero]
    · simp only [dif_neg hr, dif_pos hm, zero_add, e2Tensor2_cast_zero, map_zero]
    · simp only [dif_neg hr, dif_neg hm, add_zero]
  | hadd u v hu hv =>
    rw [map_add, map_add, hu, hv]
    by_cases hr : 0 < r <;> by_cases hm : 0 < m
    · simp only [dif_pos hr, dif_pos hm, map_add, e2Tensor2_cast_add]; abel
    · simp only [dif_pos hr, dif_neg hm, map_add, add_zero]; abel
    · simp only [dif_neg hr, dif_pos hm, map_add, zero_add, e2Tensor2_cast_add]
    · simp only [dif_neg hr, dif_neg hm, add_zero]
  | hsingle p c =>
    have hsc : Finsupp.single p c = c • Finsupp.single p (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, map_smul, map_smul, embedLast2_diff_single]
    by_cases hr : 0 < r <;> by_cases hm : 0 < m
    · simp only [dif_pos hr, dif_pos hm, map_smul, smul_add, e2Tensor2_cast_smul]
    · simp only [dif_pos hr, dif_neg hm, map_smul, smul_add, add_zero]
    · simp only [dif_neg hr, dif_pos hm, map_smul, zero_add, e2Tensor2_cast_smul]
    · simp only [dif_neg hr, dif_neg hm, add_zero, smul_zero]

/-- **BMM Formula (3.1)**: `Φ = (Id ⊗ ~AW_Δ) ∘ (AW_Δ ⊗ Id) : E2Tensor2 d →ₗ[ZMod 2] E2Tensor3 d`. -/
noncomputable def phiMap (d : ℕ) : E2Tensor2 d →ₗ[ZMod 2] E2Tensor3 d :=
  Finsupp.linearCombination (ZMod 2) fun p =>
    let q := p.1.1
    let b₁ := p.2.1
    let b₂ := p.2.2
    ∑ i : Fin (q + 1),
      embedLast2 i.1 (d - i.1) d (by omega) b₁
        (tildeAW (d - i.1)
          (Finsupp.single (⟨q - i.1, by omega⟩, xor b₁ (decide (Odd i.1)), b₂) (1 : ZMod 2)))

lemma phiMap_single (d : ℕ) (p : E2Basis2 d) :
    phiMap d (Finsupp.single p 1) =
      ∑ i : Fin (p.1.1 + 1),
        embedLast2 i.1 (d - i.1) d (by omega) p.2.1
          (tildeAW (d - i.1)
            (Finsupp.single (⟨p.1.1 - i.1, by omega⟩, xor p.2.1 (decide (Odd i.1)), p.2.2) (1 : ZMod 2))) := by
  simp [phiMap]

private lemma embedLast2_action (d : ℕ) (g : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2))
    (r m : ℕ) (hd : r + m = d) (b₀ : Bool) (y : E2Tensor2 m) :
    e2Tensor3Action d g (embedLast2 r m d hd b₀ y) =
      embedLast2 r m d hd (xor b₀ (perm2Bit g.1))
        (if perm2Bit g.1 then
          swapT2 m (e2Tensor2Action m (g.2, g.2) y)
        else
          e2Tensor2Action m (g.2, g.2) y) := by
  cases h1 : perm2Bit g.1
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    induction y using Finsupp.induction_linear with
    | h0 => simp
    | hadd u v hu hv => simp [LinearMap.map_add, hu, hv]
    | hsingle p c =>
      have hsc : Finsupp.single p c = c • Finsupp.single p (1 : ZMod 2) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsc, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]; congr 1
      conv_lhs => rw [embedLast2_single, e2Tensor3Action_single]
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      conv_rhs => rw [e2Tensor2Action_single, embedLast2_single]
  · simp only [↓reduceIte, Bool.xor_true]
    induction y using Finsupp.induction_linear with
    | h0 => simp
    | hadd u v hu hv => simp [LinearMap.map_add, hu, hv]
    | hsingle p c =>
      have hsc : Finsupp.single p c = c • Finsupp.single p (1 : ZMod 2) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsc, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]; congr 1
      conv_lhs => rw [embedLast2_single, e2Tensor3Action_single]
      simp only [h1, ↓reduceIte]
      conv_rhs => rw [e2Tensor2Action_single, swapT2_single, embedLast2_single]
      dsimp only
      have hsub : d - r - p.1.1 = m - p.1.1 := by omega
      congr 1; apply Subtype.ext; dsimp only; congr 1; congr 1; exact Fin.ext hsub

/-- `phiMap` is `V₄`-equivariant. -/
theorem phiMap_equivariant (d : ℕ) (g : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2))
    (x : E2Tensor2 d) :
    phiMap d (e2Tensor2Action d g x) = e2Tensor3Action d g (phiMap d x) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [map_add, ha, hb]
  | hsingle p c =>
    have hsc : Finsupp.single p c = c • Finsupp.single p (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, map_smul, map_smul, map_smul, map_smul]; congr 1
    rw [e2Tensor2Action_single, phiMap_single, phiMap_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [embedLast2_action]
    congr 1
    have hg2 : ∀ (m : ℕ) (n : Fin (m + 1)) (b a : Bool),
        tildeAW m (Finsupp.single (n, b, xor a (perm2Bit g.2)) 1) =
          e2Tensor2Action m (g.2, g.2) (tildeAW m (Finsupp.single (n, b, a) 1)) := by
      intro m n b a
      rw [← perm2OfBool_perm2Bit g.2]
      cases h2 : perm2Bit g.2
      · simp only [Bool.xor_false, perm2OfBool, Bool.false_eq_true, ↓reduceIte, perm2Bit_one]
        have hid : ∀ y : E2Tensor2 m, e2Tensor2Action m (1, 1) y = y := by
          intro y
          induction y using Finsupp.induction_linear with
          | h0 => simp
          | hadd u v hu hv => rw [map_add, hu, hv]
          | hsingle q c' =>
            have hsc' : Finsupp.single q c' = c' • Finsupp.single q (1 : ZMod 2) := by
              rw [Finsupp.smul_single, smul_eq_mul, mul_one]
            rw [hsc', map_smul, e2Tensor2Action_single]; simp [perm2Bit_one]
        exact (hid _).symm
      · simp only [Bool.xor_true, perm2OfBool, ↓reduceIte, perm2Bit_swap]
        exact tildeAW_flip_a m n b a
    have hxor_assoc : xor (xor p.2.1 (perm2Bit g.1)) (decide (Odd i.1)) =
        xor (xor p.2.1 (decide (Odd i.1))) (perm2Bit g.1) := by
      cases p.2.1 <;> cases perm2Bit g.1 <;> cases decide (Odd i.1) <;> rfl
    rw [hxor_assoc]
    cases h1 : perm2Bit g.1
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
      exact hg2 (d - i.1) ⟨p.1.1 - i.1, by omega⟩ (xor p.2.1 (decide (Odd i.1))) p.2.2
    · simp only [↓reduceIte, Bool.xor_true]
      rw [hg2 (d - i.1) ⟨p.1.1 - i.1, by omega⟩ (!(xor p.2.1 (decide (Odd i.1)))) p.2.2]
      have hswap_flip : ∀ (m : ℕ) (n : Fin (m + 1)) (b a : Bool),
          tildeAW m (Finsupp.single (n, !b, a) 1) = swapT2 m (tildeAW m (Finsupp.single (n, b, a) 1)) := by
        intro m n b a
        cases b
        · exact tildeAW_single_true m n a
        · rw [Bool.not_true, tildeAW_single_true, swapT2_invol]
      rw [hswap_flip]
      have hswap_act : ∀ (m : ℕ) (y : E2Tensor2 m),
          e2Tensor2Action m (g.2, g.2) (swapT2 m y) = swapT2 m (e2Tensor2Action m (g.2, g.2) y) := by
        intro m y
        induction y using Finsupp.induction_linear with
        | h0 => simp
        | hadd u v hu hv => simp [map_add, hu, hv]
        | hsingle q c' =>
          have hsc' : Finsupp.single q c' = c' • Finsupp.single q (1 : ZMod 2) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [hsc', map_smul, map_smul, map_smul, map_smul]; congr 1
          rw [swapT2_single, e2Tensor2Action_single, e2Tensor2Action_single, swapT2_single]
      exact hswap_act _ _

set_option maxHeartbeats 1000000 in
/-- `phiMap` is a chain map: `∂ ∘ Φ = Φ ∘ ∂`. -/
theorem phiMap_diff (d : ℕ) (x : E2Tensor2 (d + 1)) :
    e2Tensor3Diff d (phiMap (d + 1) x) = phiMap d (e2Tensor2Diff d x) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [map_add, ha, hb]
  | hsingle p c =>
    have hsc : Finsupp.single p c = c • Finsupp.single p (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, map_smul, map_smul, map_smul, map_smul]; congr 1
    rcases p with ⟨⟨q, hq⟩, b₁, b₂⟩
    rw [phiMap_single, map_sum]
    have hterm : ∀ i : Fin (q + 1),
        e2Tensor3Diff d
          (embedLast2 i.1 (d + 1 - i.1) (d + 1) (by omega) b₁
            (tildeAW (d + 1 - i.1)
              (Finsupp.single (⟨q - i.1, by omega⟩, xor b₁ (decide (Odd i.1)), b₂) 1))) =
        (if hi : 0 < i.1 then
          embedLast2 (i.1 - 1) (d + 1 - i.1) d (by omega) b₁
            (tildeAW (d + 1 - i.1)
              (Finsupp.single (⟨q - i.1, by omega⟩, xor b₁ (decide (Odd i.1)), b₂) 1)) +
          embedLast2 (i.1 - 1) (d + 1 - i.1) d (by omega) (!b₁)
            (tildeAW (d + 1 - i.1)
              (Finsupp.single (⟨q - i.1, by omega⟩, xor b₁ (decide (Odd i.1)), b₂) 1))
        else 0) +
        (if hqi : i.1 < q then
          embedLast2 i.1 (d - i.1) d (by omega) b₁
            (tildeAW (d - i.1)
              (Finsupp.single (⟨q - 1 - i.1, by omega⟩, xor b₁ (decide (Odd i.1)), b₂) 1)) +
          embedLast2 i.1 (d - i.1) d (by omega) b₁
            (tildeAW (d - i.1)
              (Finsupp.single (⟨q - 1 - i.1, by omega⟩, !(xor b₁ (decide (Odd i.1))), b₂) 1))
        else 0) +
        (if hqd : q < d + 1 then
          embedLast2 i.1 (d - i.1) d (by omega) b₁
            (tildeAW (d - i.1)
              (Finsupp.single (⟨q - i.1, by omega⟩, xor b₁ (decide (Odd i.1)), b₂) 1)) +
          embedLast2 i.1 (d - i.1) d (by omega) b₁
            (tildeAW (d - i.1)
              (Finsupp.single (⟨q - i.1, by omega⟩, xor b₁ (decide (Odd i.1)), !b₂) 1))
        else 0) := by
      intro i
      rw [embedLast2_diff]
      conv_rhs => rw [add_assoc]
      congr 1
      by_cases hm : 0 < d + 1 - i.1
      · rw [dif_pos hm]
        have hcast_aw :
            ((show d + 1 - i.1 = (d + 1 - i.1 - 1) + 1 by omega) ▸
              tildeAW (d + 1 - i.1)
                (Finsupp.single (⟨q - i.1, by omega⟩, xor b₁ (decide (Odd i.1)), b₂) 1)) =
            tildeAW ((d + 1 - i.1 - 1) + 1)
              (Finsupp.single (⟨q - i.1, by omega⟩, xor b₁ (decide (Odd i.1)), b₂) 1) := by
          have haux : ∀ (m₁ m₂ : ℕ) (he : m₁ = m₂) (n : ℕ) (hn : n < m₁ + 1) (bb aa : Bool),
              (he ▸ tildeAW m₁ (Finsupp.single (⟨n, hn⟩, bb, aa) 1) : E2Tensor2 m₂) =
              tildeAW m₂ (Finsupp.single (⟨n, by omega⟩, bb, aa) 1) := by
            intro m₁ m₂ he n hn bb aa; subst he; rfl
          exact haux _ _ (by omega) _ _ _ _
        rw [hcast_aw, tildeAW_diff, e2Tensor2Diff_single]
        conv_lhs => rw [LinearMap.map_add, LinearMap.map_add]
        have hdm : d + 1 - i.1 - 1 = d - i.1 := by omega
        congr 1
        · by_cases hqi : i.1 < q
          · have hpos : 0 < q - i.1 := by omega
            conv_lhs => rw [dif_pos hpos, LinearMap.map_add, LinearMap.map_add]
            conv_rhs => rw [dif_pos hqi]
            have h1 : ∀ (bb : Bool),
                embedLast2 i.1 (d + 1 - i.1 - 1) d (by omega) b₁
                  (tildeAW (d + 1 - i.1 - 1) (Finsupp.single (⟨q - i.1 - 1, by omega⟩, bb, b₂) 1)) =
                embedLast2 i.1 (d - i.1) d (by omega) b₁
                  (tildeAW (d - i.1) (Finsupp.single (⟨q - 1 - i.1, by omega⟩, bb, b₂) 1)) := by
              intro bb
              have haux : ∀ (m₁ m₂ n₁ n₂ : ℕ) (hm' : m₁ = m₂) (hn' : n₁ = n₂)
                  (h1' : i.1 + m₁ = d) (h2' : i.1 + m₂ = d) (hn1 : n₁ < m₁ + 1) (hn2 : n₂ < m₂ + 1),
                  embedLast2 i.1 m₁ d h1' b₁ (tildeAW m₁ (Finsupp.single (⟨n₁, hn1⟩, bb, b₂) 1)) =
                  embedLast2 i.1 m₂ d h2' b₁ (tildeAW m₂ (Finsupp.single (⟨n₂, hn2⟩, bb, b₂) 1)) := by
                intro m₁ m₂ n₁ n₂ hm' hn' h1' h2' hn1 hn2; subst hm'; subst hn'; rfl
              exact haux _ _ _ _ hdm (by omega) _ _ _ _
            rw [h1 _, h1 _]
          · have hpos : ¬ 0 < q - i.1 := by omega
            conv_lhs => rw [dif_neg hpos, LinearMap.map_zero, LinearMap.map_zero]
            conv_rhs => rw [dif_neg hqi]
        · by_cases hqd : q < d + 1
          · have hlt : q - i.1 < (d + 1 - i.1 - 1) + 1 := by omega
            conv_lhs => rw [dif_pos hlt, LinearMap.map_add, LinearMap.map_add]
            conv_rhs => rw [dif_pos hqd]
            have h1 : ∀ (aa : Bool),
                embedLast2 i.1 (d + 1 - i.1 - 1) d (by omega) b₁
                  (tildeAW (d + 1 - i.1 - 1) (Finsupp.single (⟨q - i.1, by omega⟩, xor b₁ (decide (Odd i.1)), aa) 1)) =
                embedLast2 i.1 (d - i.1) d (by omega) b₁
                  (tildeAW (d - i.1) (Finsupp.single (⟨q - i.1, by omega⟩, xor b₁ (decide (Odd i.1)), aa) 1)) := by
              intro aa
              have haux : ∀ (m₁ m₂ : ℕ) (hm' : m₁ = m₂) (h1' : i.1 + m₁ = d) (h2' : i.1 + m₂ = d)
                  (hn1 : q - i.1 < m₁ + 1) (hn2 : q - i.1 < m₂ + 1),
                  embedLast2 i.1 m₁ d h1' b₁ (tildeAW m₁ (Finsupp.single (⟨q - i.1, hn1⟩, xor b₁ (decide (Odd i.1)), aa) 1)) =
                  embedLast2 i.1 m₂ d h2' b₁ (tildeAW m₂ (Finsupp.single (⟨q - i.1, hn2⟩, xor b₁ (decide (Odd i.1)), aa) 1)) := by
                intro m₁ m₂ hm' h1' h2' hn1 hn2; subst hm'; rfl
              exact haux _ _ hdm _ _ _ _
            rw [h1 _, h1 _]
          · have hlt : ¬ q - i.1 < (d + 1 - i.1 - 1) + 1 := by omega
            conv_lhs => rw [dif_neg hlt, LinearMap.map_zero, LinearMap.map_zero]
            conv_rhs => rw [dif_neg hqd]
      · have hqi : ¬ i.1 < q := by omega
        have hqd : ¬ q < d + 1 := by omega
        conv_lhs => rw [dif_neg hm]
        conv_rhs => rw [dif_neg hqi, dif_neg hqd, add_zero]
    conv_lhs => arg 2; ext i; rw [hterm i]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    conv_rhs => rw [e2Tensor2Diff_single, LinearMap.map_add]
    dsimp only
    have hsum3 :
        (∑ i : Fin (q + 1),
          if hqd : q < d + 1 then
            embedLast2 i.1 (d - i.1) d (by omega) b₁
              (tildeAW (d - i.1)
                (Finsupp.single (⟨q - i.1, by omega⟩, xor b₁ (decide (Odd i.1)), b₂) 1)) +
            embedLast2 i.1 (d - i.1) d (by omega) b₁
              (tildeAW (d - i.1)
                (Finsupp.single (⟨q - i.1, by omega⟩, xor b₁ (decide (Odd i.1)), !b₂) 1))
          else 0) =
        phiMap d (if hs : q < d + 1 then
          Finsupp.single (⟨q, by omega⟩, b₁, b₂) 1 +
          Finsupp.single (⟨q, by omega⟩, b₁, !b₂) 1 else 0) := by
      by_cases hqd : q < d + 1
      · simp only [dif_pos hqd]
        conv_lhs => rw [Finset.sum_add_distrib]
        conv_rhs => rw [LinearMap.map_add]
        congr 1
        · exact (phiMap_single d (⟨q, by omega⟩, b₁, b₂)).symm
        · exact (phiMap_single d (⟨q, by omega⟩, b₁, !b₂)).symm
      · simp only [dif_neg hqd, Finset.sum_const_zero, LinearMap.map_zero]
    rw [hsum3]
    congr 1
    by_cases hq0 : 0 < q
    · conv_rhs => rw [dif_pos hq0, LinearMap.map_add]
      conv_rhs => arg 1; rw [phiMap_single]
      conv_rhs => arg 2; rw [phiMap_single]
      have hsum1 :
          (∑ i : Fin (q + 1),
            if hi : 0 < i.1 then
              embedLast2 (i.1 - 1) (d + 1 - i.1) d (by omega) b₁
                (tildeAW (d + 1 - i.1)
                  (Finsupp.single (⟨q - i.1, by omega⟩, xor b₁ (decide (Odd i.1)), b₂) 1)) +
              embedLast2 (i.1 - 1) (d + 1 - i.1) d (by omega) (!b₁)
                (tildeAW (d + 1 - i.1)
                  (Finsupp.single (⟨q - i.1, by omega⟩, xor b₁ (decide (Odd i.1)), b₂) 1))
            else 0) =
          ∑ j : Fin (q - 1 + 1),
            (embedLast2 j.1 (d - j.1) d (by omega) b₁
              (tildeAW (d - j.1)
                (Finsupp.single (⟨q - 1 - j.1, by omega⟩, !(xor b₁ (decide (Odd j.1))), b₂) 1)) +
             embedLast2 j.1 (d - j.1) d (by omega) (!b₁)
              (tildeAW (d - j.1)
                (Finsupp.single (⟨q - 1 - j.1, by omega⟩, xor (!b₁) (decide (Odd j.1)), b₂) 1))) := by
        rw [Fin.sum_univ_succ]
        conv_lhs => arg 1; rw [dif_neg (by simp : ¬ 0 < (0 : Fin (q + 1)).1)]
        rw [zero_add]
        refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; dsimp only at h; exact Fin.ext (congrArg (Fin.val : Fin (q - 1 + 1) → ℕ) h)
        · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
        · intro j _
          have hpos : 0 < (j.succ : Fin (q + 1)).1 := Nat.succ_pos j.1
          conv_lhs => rw [dif_pos hpos]
          have hodd : decide (Odd (j.1 + 1)) = !(decide (Odd j.1)) := by
            by_cases ho : Odd j.1
            · have he : ¬ Odd (j.1 + 1) := by
                rcases ho with ⟨m, hm⟩; intro ⟨m', hm'⟩; omega
              simp [ho, he]
            · have ho' : Odd (j.1 + 1) := by
                rcases Nat.even_or_odd j.1 with ⟨m, hm⟩ | ho1
                · exact ⟨m, by omega⟩
                · exact absurd ho1 ho
              simp [ho, ho']
          have hxor1 : xor b₁ (decide (Odd (j.succ : Fin (q + 1)).1)) = !(xor b₁ (decide (Odd j.1))) := by
            rw [Fin.val_succ, hodd]; cases b₁ <;> cases decide (Odd j.1) <;> rfl
          have hxor2 : xor b₁ (decide (Odd (j.succ : Fin (q + 1)).1)) = xor (!b₁) (decide (Odd j.1)) := by
            rw [Fin.val_succ, hodd]; cases b₁ <;> cases decide (Odd j.1) <;> rfl
          have haux : ∀ (b0 : Bool) (k₁ k₂ m₁ m₂ n₁ n₂ : ℕ) (hk' : k₁ = k₂) (hm' : m₁ = m₂) (hn' : n₁ = n₂)
              (h1' : k₁ + m₁ = d) (h2' : k₂ + m₂ = d) (hn1 : n₁ < m₁ + 1) (hn2 : n₂ < m₂ + 1)
              (bb₁ bb₂ : Bool) (hbb : bb₁ = bb₂),
              embedLast2 k₁ m₁ d h1' b0 (tildeAW m₁ (Finsupp.single (⟨n₁, hn1⟩, bb₁, b₂) 1)) =
              embedLast2 k₂ m₂ d h2' b0 (tildeAW m₂ (Finsupp.single (⟨n₂, hn2⟩, bb₂, b₂) 1)) := by
            intro b0 k₁ k₂ m₁ m₂ n₁ n₂ hk' hm' hn' h1' h2' hn1 hn2 bb₁ bb₂ hbb
            subst hk'; subst hm'; subst hn'; subst hbb; rfl
          congr 1
          · exact haux b₁ _ _ _ _ _ _ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega) _ _ _ _ _ _ hxor1
          · exact haux (!b₁) _ _ _ _ _ _ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega) _ _ _ _ _ _ hxor2
      have hsum2 :
          (∑ i : Fin (q + 1),
            if hqi : i.1 < q then
              embedLast2 i.1 (d - i.1) d (by omega) b₁
                (tildeAW (d - i.1)
                  (Finsupp.single (⟨q - 1 - i.1, by omega⟩, xor b₁ (decide (Odd i.1)), b₂) 1)) +
              embedLast2 i.1 (d - i.1) d (by omega) b₁
                (tildeAW (d - i.1)
                  (Finsupp.single (⟨q - 1 - i.1, by omega⟩, !(xor b₁ (decide (Odd i.1))), b₂) 1))
            else 0) =
          ∑ j : Fin (q - 1 + 1),
            (embedLast2 j.1 (d - j.1) d (by omega) b₁
              (tildeAW (d - j.1)
                (Finsupp.single (⟨q - 1 - j.1, by omega⟩, xor b₁ (decide (Odd j.1)), b₂) 1)) +
             embedLast2 j.1 (d - j.1) d (by omega) b₁
              (tildeAW (d - j.1)
                (Finsupp.single (⟨q - 1 - j.1, by omega⟩, !(xor b₁ (decide (Odd j.1))), b₂) 1))) := by
        rw [Fin.sum_univ_castSucc]
        conv_lhs => arg 2; rw [dif_neg (by simp : ¬ (Fin.last q).1 < q)]
        rw [add_zero]
        refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; dsimp only at h; exact Fin.ext (congrArg (Fin.val : Fin (q - 1 + 1) → ℕ) h)
        · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
        · intro j _
          have hlt : (j.castSucc : Fin (q + 1)).1 < q := j.isLt
          conv_lhs => rw [dif_pos hlt]
          have haux : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
              (h1' : k₁ + (d - k₁) = d) (h2' : k₂ + (d - k₂) = d)
              (hn1 : q - 1 - k₁ < (d - k₁) + 1) (hn2 : q - 1 - k₂ < (d - k₂) + 1)
              (bb₁ bb₂ : Bool) (hbb : bb₁ = bb₂),
              embedLast2 k₁ (d - k₁) d h1' b₁ (tildeAW (d - k₁) (Finsupp.single (⟨q - 1 - k₁, hn1⟩, bb₁, b₂) 1)) =
              embedLast2 k₂ (d - k₂) d h2' b₁ (tildeAW (d - k₂) (Finsupp.single (⟨q - 1 - k₂, hn2⟩, bb₂, b₂) 1)) := by
            intro k₁ k₂ hk h1' h2' hn1 hn2 bb₁ bb₂ hbb; subst hk; subst hbb; rfl
          exact congrArg₂ (· + ·) (haux _ _ rfl _ _ _ _ _ _ rfl) (haux _ _ rfl _ _ _ _ _ _ rfl)
      conv_lhs => arg 1; rw [hsum1]
      conv_lhs => arg 2; rw [hsum2]
      conv_lhs => rw [← Finset.sum_add_distrib]
      conv_rhs => rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcancel : ∀ (A B C : E2Tensor3 d), (A + B) + (C + A) = C + B := fun A B C => by
        calc (A + B) + (C + A) = (C + B) + (A + A) := by abel
          _ = C + B := by rw [zmod2_add_self, add_zero]
      exact hcancel _ _ _
    · conv_rhs => rw [dif_neg hq0, LinearMap.map_zero]
      have hqeq : q = 0 := by omega
      subst hqeq
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      simp [Fin.val_zero]

/-! ### Part 3: `psiMap = ez3 ∘ phiMap ∘ awV4` and Application 2 of `joinHomotopy` -/

/-- `Ψ = ez3 ∘ Φ ∘ awV4 : NormBarG V₄ d →ₗ[ZMod 2] NormBarE 4 d`. -/
noncomputable def psiMap (d : ℕ) :
    NormBarG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) d →ₗ[ZMod 2] NormBarE 4 d :=
  (ez3 d).comp ((phiMap d).comp (awV4 d))

theorem psiMap_equivariant (d : ℕ) (g : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2))
    (x : NormBarG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) d) :
    normBarAction 4 d (v4MulHom g) (psiMap d x) = psiMap d (normBarActionG _ d g x) := by
  simp only [psiMap, LinearMap.comp_apply]
  rw [ez3_equivariant, ← phiMap_equivariant, ← awV4_equivariant]

theorem psiMap_diff (d : ℕ) (x : NormBarG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) (d + 1)) :
    normBarDiff 4 d (psiMap (d + 1) x) = psiMap d (normBarDiffG _ d x) := by
  simp only [psiMap, LinearMap.comp_apply]
  rw [ez3_diff, phiMap_diff, awV4_diff]

theorem psiMap_aug (t : NormBarTupleG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) 0) :
    normBarAug4 (psiMap 0 (Finsupp.single t 1)) = 1 := by
  simp only [psiMap, LinearMap.comp_apply, awV4_single]
  rw [Fin.sum_univ_one]
  have hnd : IsNonDegenG (frontSlice t.1 0) ∧ IsNonDegenG (backSlice t.1 0) :=
    ⟨fun k => k.elim0, fun k => k.elim0⟩
  simp only [awV4Term, if_pos hnd, phiMap_single, Fin.val_zero, zero_add]
  rw [Fin.sum_univ_one]
  have hodd0 : decide (Odd 0) = false := by decide
  simp only [Fin.val_zero, Nat.sub_zero, hodd0, Bool.xor_false]
  have htilde0 : ∀ (b₁ b₂ : Bool),
      tildeAW 0 (Finsupp.single (0, b₁, b₂) 1) = Finsupp.single (0, b₂, b₂) 1 := by
    intro b₁ b₂
    have hf : tildeAW 0 (Finsupp.single (0, false, b₂) 1) = Finsupp.single (0, b₂, b₂) 1 := by
      rw [tildeAW_single_false, Fin.sum_univ_one]
      have hc0 : tildeAWCoeff 0 0 0 false = 1 := by decide
      have hc1 : tildeAWCoeff 0 0 0 true = 0 := by decide
      simp [hc0, hc1]
    cases b₁
    · exact hf
    · rw [tildeAW_single_true, hf, swapT2_single]; rfl
  have hfin0 : (⟨0, by omega⟩ : Fin 1) = 0 := Fin.ext rfl
  rw [hfin0, htilde0, embedLast2_single]
  exact ez3_aug _

/-- **BMM §3.2 (Application 2 of `joinHomotopy`)**:
`ez3 (p + q) (phiMap (p + q) (e2T2 p q false false)) + barCompV4 p q (~x_p) (~x_q)`
is a `Σ₄`-coinvariant boundary. -/
theorem ez3_phiMap_sub_barCompV4_coinv (p q : ℕ) :
    IsCoinvariantBoundary
      (ez3 (p + q) (phiMap (p + q) (e2T2 p q false false)) +
        barCompV4 p q (tildeX p) (tildeX q)) := by
  have heq : ez3 (p + q) (phiMap (p + q) (e2T2 p q false false)) =
      psiMap (p + q) (ezV4Tuple p q (e2Tuple p false) (e2Tuple q false)) := by
    simp only [psiMap, LinearMap.comp_apply, awV4_ezV4]
  rw [heq, tildeX_eq_e2Tuple p, tildeX_eq_e2Tuple q]
  change IsCoinvariantBoundary
    (psiMap (p + q) (ezV4Tuple p q (e2Tuple p false) (e2Tuple q false)) +
     v4ToE4 (p + q) (ezV4Tuple p q (e2Tuple p false) (e2Tuple q false)))
  apply joinHomotopy_coinvariantBoundary v4MulHom
    (fun d => v4ToE4 d) (fun d => psiMap d)
    (fun d g x => v4ToE4_equivariant d g x)
    (fun d g x => (psiMap_equivariant d g x).symm)
    (fun d x => v4ToE4_diff d x)
    (fun d x => psiMap_diff d x)
    (fun t => v4ToE4_aug t)
    (fun t => psiMap_aug t)
    (p + q) (ezV4Tuple p q (e2Tuple p false) (e2Tuple q false))
  intro d' hd
  have hr : 0 < p + q := by omega
  have hd' : d' = p + q - 1 := by omega
  subst hd'
  exact ezV4Tuple_diff_coinv p q hr false false

/-! ### Part 4: Diagonal Reduction & `bmmSymCycle_isCoinvariantBoundary` (BMM Corollary 3.3) -/

private lemma ez3_embedLast2_single (r m d : ℕ) (hd : r + m = d) (b₀ : Bool) (p : E2Basis2 m) :
    ez3 d (embedLast2 r m d hd b₀ (Finsupp.single p 1)) =
      barE4Cast (by omega : r + p.1.1 + (m - p.1.1) = d)
        (barComp22 r p.1.1 (m - p.1.1)
          (e2Tuple r b₀) (e2Tuple p.1.1 p.2.1) (e2Tuple (m - p.1.1) p.2.2)) := by
  rw [embedLast2_single, ez3_single]
  dsimp only
  have hu : d - r - p.1.1 = m - p.1.1 := by omega
  have hcongr : ∀ (u₁ u₂ : ℕ) (he : u₁ = u₂) (h1 : r + p.1.1 + u₁ = d) (h2 : r + p.1.1 + u₂ = d),
      barE4Cast h1 (barComp22 r p.1.1 u₁ (e2Tuple r b₀) (e2Tuple p.1.1 p.2.1) (e2Tuple u₁ p.2.2)) =
      barE4Cast h2 (barComp22 r p.1.1 u₂ (e2Tuple r b₀) (e2Tuple p.1.1 p.2.1) (e2Tuple u₂ p.2.2)) := by
    intro u₁ u₂ he h1 h2; subst he; rfl
  exact hcongr (d - r - p.1.1) (m - p.1.1) hu _ _

/-- Helper: `ez3 d (embedLast2 i (d - i) d hi b₁ (tildeAW (d - i) (single (n, b, b₂) 1)))`
reduces modulo `IsCoinvariantBoundary` to the diagonal term `s = u = (d - i) / 2`. -/
private lemma ez3_embed_tildeAW_coinv (d i n : ℕ) (hi : i ≤ d) (hn : n ≤ d - i)
    (b₁ b b₂ : Bool) :
    IsCoinvariantBoundary
      (ez3 d (embedLast2 i (d - i) d (by omega) b₁
          (tildeAW (d - i) (Finsupp.single (⟨n, by omega⟩, b, b₂) 1))) +
        if hev : Even (d - i) then
          ((Nat.choose ((d - i) / 2) n : ℕ) : ZMod 2) •
            barE4Cast (by rcases hev with ⟨m, hm⟩; omega : i + (d - i) / 2 + (d - i) / 2 = d)
              (barComp22 i ((d - i) / 2) ((d - i) / 2)
                (tildeX i) (tildeX ((d - i) / 2)) (tildeX ((d - i) / 2)))
        else 0) := by
  let m := d - i
  have hbase_coinv : ∀ (y : E2Tensor2 m),
      IsCoinvariantBoundary
        (ez3 d (embedLast2 i m d (by omega) b₁ (swapT2 m y)) +
         ez3 d (embedLast2 i m d (by omega) b₁ y)) := by
    intro y
    induction y using Finsupp.induction_linear with
    | h0 => simp only [map_zero, add_zero]; exact IsCoinvariantBoundary.zero
    | hadd u v hu hv =>
      have hre : ∀ (a₁ b₁' a₂ b₂' : NormBarE 4 d),
          (a₁ + a₂) + (b₁' + b₂') = (a₁ + b₁') + (a₂ + b₂') := fun _ _ _ _ => by abel
      simp only [map_add]
      rw [hre]
      exact IsCoinvariantBoundary.add hu hv
    | hsingle q c =>
      have hsc : Finsupp.single q c = c • Finsupp.single q (1 : ZMod 2) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsc, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add]
      apply IsCoinvariantBoundary.smul
      rw [swapT2_single, ez3_embedLast2_single, ez3_embedLast2_single]
      dsimp only
      let s := q.1.1
      let u := m - s
      have h1 : IsCoinvariantBoundary
          (barE4Cast (by omega : i + u + (m - u) = d)
              (barComp22 i u (m - u) (e2Tuple i b₁) (e2Tuple u q.2.2) (e2Tuple (m - u) q.2.1)) +
           barE4Cast (by omega : i + u + s = d)
              (barComp22 i u s (tildeX i) (tildeX u) (tildeX s))) := by
        have hu : m - u = s := by omega
        have hcongr : ∀ (u₁ u₂ : ℕ) (he : u₁ = u₂) (h1 : i + u + u₁ = d) (h2 : i + u + u₂ = d),
            barE4Cast h1 (barComp22 i u u₁ (e2Tuple i b₁) (e2Tuple u q.2.2) (e2Tuple u₁ q.2.1)) =
            barE4Cast h2 (barComp22 i u u₂ (e2Tuple i b₁) (e2Tuple u q.2.2) (e2Tuple u₂ q.2.1)) := by
          intro u₁ u₂ he h1 h2; subst he; rfl
        rw [hcongr (m - u) s hu _ (by omega), ← map_add]
        exact barE4Cast_isCoinvariantBoundary _ (barComp22_drop_bits_coinv i u s b₁ q.2.2 q.2.1)
      have h2 : IsCoinvariantBoundary
          (barE4Cast (by omega : i + s + u = d)
              (barComp22 i s u (e2Tuple i b₁) (e2Tuple s q.2.1) (e2Tuple u q.2.2)) +
           barE4Cast (by omega : i + s + u = d)
              (barComp22 i s u (tildeX i) (tildeX s) (tildeX u))) := by
        rw [← map_add]
        exact barE4Cast_isCoinvariantBoundary _ (barComp22_drop_bits_coinv i s u b₁ q.2.1 q.2.2)
      have h3 : IsCoinvariantBoundary
          (barE4Cast (by omega : i + s + u = d)
              (barComp22 i s u (tildeX i) (tildeX s) (tildeX u)) +
           barE4Cast (by omega : i + u + s = d)
              (barComp22 i u s (tildeX i) (tildeX u) (tildeX s))) := by
        have hsw := barE4Cast_isCoinvariantBoundary (by omega : i + s + u = d)
          (barComp22_swap_coinv i s u)
        rw [map_add, barE4Cast_trans] at hsw
        exact hsw
      have htot := IsCoinvariantBoundary.add (IsCoinvariantBoundary.add h1 h2) h3
      have hcancel : ∀ (A B C D : NormBarE 4 d), ((A + B) + (C + D)) + (D + B) = A + C := by
        intro A B C D
        calc ((A + B) + (C + D)) + (D + B) = (A + C) + ((B + B) + (D + D)) := by abel
          _ = A + C := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
      rwa [hcancel] at htot
  have hstrip_b : IsCoinvariantBoundary
      (ez3 d (embedLast2 i m d (by omega) b₁
          (tildeAW m (Finsupp.single (⟨n, by omega⟩, b, b₂) 1))) +
       ez3 d (embedLast2 i m d (by omega) b₁
          (tildeAW m (Finsupp.single (⟨n, by omega⟩, false, b₂) 1)))) := by
    cases b
    · rw [zmod2_add_self]; exact IsCoinvariantBoundary.zero
    · rw [tildeAW_single_true]; exact hbase_coinv _
  have hsum_red : IsCoinvariantBoundary
      (ez3 d (embedLast2 i m d (by omega) b₁
          (tildeAW m (Finsupp.single (⟨n, by omega⟩, false, b₂) 1))) +
       ∑ j : Fin (m + 1),
         (((Nat.choose j.1 n : ℕ) : ZMod 2) * ((Nat.choose (m - j.1) n : ℕ) : ZMod 2)) •
           barE4Cast (by omega : i + j.1 + (m - j.1) = d)
             (barComp22 i j.1 (m - j.1) (tildeX i) (tildeX j.1) (tildeX (m - j.1)))) := by
    rw [tildeAW_single_false, map_sum, map_sum, ← Finset.sum_add_distrib]
    apply IsCoinvariantBoundary.sum
    intro j _
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      ez3_embedLast2_single, ez3_embedLast2_single]
    dsimp only
    have hcoeff := tildeAWCoeff_add_bool n (m - n) j.1 (by omega)
    have hsub_nm : n + (m - n) - j.1 = m - j.1 := by omega
    rw [hsub_nm] at hcoeff
    rw [← hcoeff, add_smul]
    have hd1 : IsCoinvariantBoundary
        (barE4Cast (by omega : i + j.1 + (m - j.1) = d)
            (barComp22 i j.1 (m - j.1) (e2Tuple i b₁) (e2Tuple j.1 b₂) (e2Tuple (m - j.1) b₂)) +
         barE4Cast (by omega : i + j.1 + (m - j.1) = d)
            (barComp22 i j.1 (m - j.1) (tildeX i) (tildeX j.1) (tildeX (m - j.1)))) := by
      rw [← map_add]
      exact barE4Cast_isCoinvariantBoundary _ (barComp22_drop_bits_coinv i j.1 (m - j.1) b₁ b₂ b₂)
    have hd2 : IsCoinvariantBoundary
        (barE4Cast (by omega : i + j.1 + (m - j.1) = d)
            (barComp22 i j.1 (m - j.1) (e2Tuple i b₁) (e2Tuple j.1 b₂) (e2Tuple (m - j.1) (!b₂))) +
         barE4Cast (by omega : i + j.1 + (m - j.1) = d)
            (barComp22 i j.1 (m - j.1) (tildeX i) (tildeX j.1) (tildeX (m - j.1)))) := by
      rw [← map_add]
      exact barE4Cast_isCoinvariantBoundary _ (barComp22_drop_bits_coinv i j.1 (m - j.1) b₁ b₂ (!b₂))
    have htot := IsCoinvariantBoundary.add
      (IsCoinvariantBoundary.smul (tildeAWCoeff n (m - n) j.1 false) hd1)
      (IsCoinvariantBoundary.smul (tildeAWCoeff n (m - n) j.1 true) hd2)
    have hre : ∀ (c₁ c₂ : ZMod 2) (A B C : NormBarE 4 d),
        c₁ • (A + C) + c₂ • (B + C) = (c₁ • A + c₂ • B) + (c₁ • C + c₂ • C) := fun _ _ _ _ _ => by
      simp only [smul_add]; abel
    rwa [hre] at htot
  let F : Fin (m + 1) → NormBarE 4 d := fun j =>
    (((Nat.choose j.1 n : ℕ) : ZMod 2) * ((Nat.choose (m - j.1) n : ℕ) : ZMod 2)) •
      barE4Cast (by omega : i + j.1 + (m - j.1) = d)
        (barComp22 i j.1 (m - j.1) (tildeX i) (tildeX j.1) (tildeX (m - j.1)))
  have hdiag : IsCoinvariantBoundary
      ((∑ j : Fin (m + 1), F j) +
        if hev : Even m then
          ((Nat.choose (m / 2) n : ℕ) : ZMod 2) •
            barE4Cast (by rcases hev with ⟨k, hk⟩; omega : i + m / 2 + m / 2 = d)
              (barComp22 i (m / 2) (m / 2) (tildeX i) (tildeX (m / 2)) (tildeX (m / 2)))
        else 0) := by
    have hsplit : (Finset.univ : Finset (Fin (m + 1))) =
        Finset.univ.filter (fun j : Fin (m + 1) => 2 * j.1 < m) ∪
        Finset.univ.filter (fun j : Fin (m + 1) => m < 2 * j.1) ∪
        Finset.univ.filter (fun j : Fin (m + 1) => 2 * j.1 = m) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
    rw [hsplit, Finset.sum_union, Finset.sum_union]
    · have hpair_bij :
          (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => m < 2 * j.1), F j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => 2 * j.1 < m),
            F ⟨m - j.1, by omega⟩ := by
        refine Finset.sum_bij (fun j _ => ⟨m - j.1, by omega⟩) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
        · intro a ha b' hb' h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'
          have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨m - j.1, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
            Fin.ext (by dsimp only; omega)⟩
        · intro j _; congr 1; apply Fin.ext; dsimp only; omega
      have hoff : IsCoinvariantBoundary
          ((∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => 2 * j.1 < m), F j) +
           (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => m < 2 * j.1), F j)) := by
        rw [hpair_bij, ← Finset.sum_add_distrib]
        apply IsCoinvariantBoundary.sum
        intro j _
        dsimp only [F]
        have hsub : m - (m - j.1) = j.1 := by omega
        have hcongr : ∀ (u₁ u₂ : ℕ) (he : u₁ = u₂) (h1 : i + (m - j.1) + u₁ = d) (h2 : i + (m - j.1) + u₂ = d),
            barE4Cast h1 (barComp22 i (m - j.1) u₁ (tildeX i) (tildeX (m - j.1)) (tildeX u₁)) =
            barE4Cast h2 (barComp22 i (m - j.1) u₂ (tildeX i) (tildeX (m - j.1)) (tildeX u₂)) := by
          intro u₁ u₂ he h1 h2; subst he; rfl
        rw [hcongr (m - (m - j.1)) j.1 hsub _ (by omega)]
        have hsc_eq : (((Nat.choose (m - j.1) n : ℕ) : ZMod 2) *
            ((Nat.choose (m - (m - j.1)) n : ℕ) : ZMod 2)) =
            (((Nat.choose j.1 n : ℕ) : ZMod 2) * ((Nat.choose (m - j.1) n : ℕ) : ZMod 2)) := by
          rw [hsub, mul_comm]
        rw [hsc_eq, ← smul_add]
        apply IsCoinvariantBoundary.smul
        have hsw := barE4Cast_isCoinvariantBoundary (by omega : i + j.1 + (m - j.1) = d)
          (barComp22_swap_coinv i j.1 (m - j.1))
        rwa [map_add, barE4Cast_trans] at hsw
      have hmid :
          (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => 2 * j.1 = m), F j) =
          if hev : Even m then
            ((Nat.choose (m / 2) n : ℕ) : ZMod 2) •
              barE4Cast (by rcases hev with ⟨k, hk⟩; omega : i + m / 2 + m / 2 = d)
                (barComp22 i (m / 2) (m / 2) (tildeX i) (tildeX (m / 2)) (tildeX (m / 2)))
          else 0 := by
        by_cases hev : Even m
        · rw [dif_pos hev]
          rcases hev with ⟨k, hk⟩
          have hfilt : Finset.univ.filter (fun j : Fin (m + 1) => 2 * j.1 = m) =
              {⟨m / 2, by omega⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]; omega
          rw [hfilt, Finset.sum_singleton]
          dsimp only [F]
          have hsub : m - m / 2 = m / 2 := by omega
          have hcongr : ∀ (u₁ u₂ : ℕ) (he : u₁ = u₂) (h1 : i + m / 2 + u₁ = d) (h2 : i + m / 2 + u₂ = d),
              barE4Cast h1 (barComp22 i (m / 2) u₁ (tildeX i) (tildeX (m / 2)) (tildeX u₁)) =
              barE4Cast h2 (barComp22 i (m / 2) u₂ (tildeX i) (tildeX (m / 2)) (tildeX u₂)) := by
            intro u₁ u₂ he h1 h2; subst he; rfl
          rw [hcongr (m - m / 2) (m / 2) hsub _ (by omega)]
          have hsc_eq : (((Nat.choose (m / 2) n : ℕ) : ZMod 2) *
              ((Nat.choose (m - m / 2) n : ℕ) : ZMod 2)) =
              ((Nat.choose (m / 2) n : ℕ) : ZMod 2) := by
            rw [hsub, zmod2_mul_self]
          rw [hsc_eq]
        · rw [dif_neg hev]
          apply Finset.sum_eq_zero; intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact absurd ⟨j.1, by omega⟩ hev
      rw [hmid, add_assoc, zmod2_add_self, add_zero]
      exact hoff
    · rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
    · rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have htot := IsCoinvariantBoundary.add (IsCoinvariantBoundary.add hstrip_b hsum_red) hdiag
  have hcancel : ∀ (A B C D : NormBarE 4 d), ((A + B) + (B + C)) + (C + D) = A + D := by
    intro A B C D
    calc ((A + B) + (B + C)) + (C + D) = (A + D) + ((B + B) + (C + C)) := by abel
      _ = A + D := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  rwa [hcancel] at htot

/-- `ez3 (p + q) (phiMap (p + q) (e2T2 p q false false))` is congruent modulo
`IsCoinvariantBoundary` to the first sum in `bmmSymCycle p q`. -/
theorem ez3_phiMap_e2T2_coinv (p q : ℕ) :
    IsCoinvariantBoundary
      (ez3 (p + q) (phiMap (p + q) (e2T2 p q false false)) +
        ∑ ℓ ∈ Finset.range (q / 2 + 1),
          if hℓ : q ≤ p + 2 * ℓ ∧ 2 * ℓ ≤ q then
            ((Nat.choose (q - ℓ) (q - 2 * ℓ) : ℕ) : ZMod 2) •
              barE4Cast (by omega : (p + 2 * ℓ - q) + (q - ℓ) + (q - ℓ) = p + q)
                (barComp22 (p + 2 * ℓ - q) (q - ℓ) (q - ℓ)
                  (tildeX (p + 2 * ℓ - q)) (tildeX (q - ℓ)) (tildeX (q - ℓ)))
          else 0) := by
  unfold e2T2
  rw [phiMap_single, map_sum]
  have hsum : IsCoinvariantBoundary
      ((∑ i : Fin (p + 1),
          ez3 (p + q)
            (embedLast2 i.1 (p + q - i.1) (p + q) (by omega) false
              (tildeAW (p + q - i.1)
                (Finsupp.single (⟨p - i.1, by omega⟩, xor false (decide (Odd i.1)), false) 1)))) +
       (∑ i : Fin (p + 1),
          if hev : Even (p + q - i.1) then
            ((Nat.choose ((p + q - i.1) / 2) (p - i.1) : ℕ) : ZMod 2) •
              barE4Cast (by rcases hev with ⟨m, hm⟩; omega :
                  i.1 + (p + q - i.1) / 2 + (p + q - i.1) / 2 = p + q)
                (barComp22 i.1 ((p + q - i.1) / 2) ((p + q - i.1) / 2)
                  (tildeX i.1) (tildeX ((p + q - i.1) / 2)) (tildeX ((p + q - i.1) / 2)))
          else 0)) := by
    rw [← Finset.sum_add_distrib]
    apply IsCoinvariantBoundary.sum
    intro i _
    exact ez3_embed_tildeAW_coinv (p + q) i.1 (p - i.1) (by omega) (by omega) false _ false
  have heq_sums :
      (∑ i : Fin (p + 1),
        if hev : Even (p + q - i.1) then
          ((Nat.choose ((p + q - i.1) / 2) (p - i.1) : ℕ) : ZMod 2) •
            barE4Cast (by rcases hev with ⟨m, hm⟩; omega :
                i.1 + (p + q - i.1) / 2 + (p + q - i.1) / 2 = p + q)
              (barComp22 i.1 ((p + q - i.1) / 2) ((p + q - i.1) / 2)
                (tildeX i.1) (tildeX ((p + q - i.1) / 2)) (tildeX ((p + q - i.1) / 2)))
        else 0) =
      ∑ ℓ ∈ Finset.range (q / 2 + 1),
        if hℓ : q ≤ p + 2 * ℓ ∧ 2 * ℓ ≤ q then
          ((Nat.choose (q - ℓ) (q - 2 * ℓ) : ℕ) : ZMod 2) •
            barE4Cast (by omega : (p + 2 * ℓ - q) + (q - ℓ) + (q - ℓ) = p + q)
              (barComp22 (p + 2 * ℓ - q) (q - ℓ) (q - ℓ)
                (tildeX (p + 2 * ℓ - q)) (tildeX (q - ℓ)) (tildeX (q - ℓ)))
        else 0 := by
    have hL : (∑ i : Fin (p + 1),
        if hev : Even (p + q - i.1) then
          ((Nat.choose ((p + q - i.1) / 2) (p - i.1) : ℕ) : ZMod 2) •
            barE4Cast (by rcases hev with ⟨m, hm⟩; omega :
                i.1 + (p + q - i.1) / 2 + (p + q - i.1) / 2 = p + q)
              (barComp22 i.1 ((p + q - i.1) / 2) ((p + q - i.1) / 2)
                (tildeX i.1) (tildeX ((p + q - i.1) / 2)) (tildeX ((p + q - i.1) / 2)))
        else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (p + 1) => Even (p + q - i.1) ∧ (p + q - i.1) / 2 ≤ q),
          if hev : Even (p + q - i.1) then
            ((Nat.choose ((p + q - i.1) / 2) (p - i.1) : ℕ) : ZMod 2) •
              barE4Cast (by rcases hev with ⟨m, hm⟩; omega :
                  i.1 + (p + q - i.1) / 2 + (p + q - i.1) / 2 = p + q)
                (barComp22 i.1 ((p + q - i.1) / 2) ((p + q - i.1) / 2)
                  (tildeX i.1) (tildeX ((p + q - i.1) / 2)) (tildeX ((p + q - i.1) / 2)))
          else 0 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hnot
      by_cases hev : Even (p + q - i.1)
      · rw [dif_pos hev]
        have hgt := hnot hev
        rcases hev with ⟨m, hm⟩
        have hlt : (p + q - i.1) / 2 < p - i.1 := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_smul]
      · rw [dif_neg hev]
    have hR : (∑ ℓ ∈ Finset.range (q / 2 + 1),
        if hℓ : q ≤ p + 2 * ℓ ∧ 2 * ℓ ≤ q then
          ((Nat.choose (q - ℓ) (q - 2 * ℓ) : ℕ) : ZMod 2) •
            barE4Cast (by omega : (p + 2 * ℓ - q) + (q - ℓ) + (q - ℓ) = p + q)
              (barComp22 (p + 2 * ℓ - q) (q - ℓ) (q - ℓ)
                (tildeX (p + 2 * ℓ - q)) (tildeX (q - ℓ)) (tildeX (q - ℓ)))
        else 0) =
        ∑ ℓ ∈ (Finset.range (q / 2 + 1)).filter (fun ℓ => q ≤ p + 2 * ℓ ∧ 2 * ℓ ≤ q),
          if hℓ : q ≤ p + 2 * ℓ ∧ 2 * ℓ ≤ q then
            ((Nat.choose (q - ℓ) (q - 2 * ℓ) : ℕ) : ZMod 2) •
              barE4Cast (by omega : (p + 2 * ℓ - q) + (q - ℓ) + (q - ℓ) = p + q)
                (barComp22 (p + 2 * ℓ - q) (q - ℓ) (q - ℓ)
                  (tildeX (p + 2 * ℓ - q)) (tildeX (q - ℓ)) (tildeX (q - ℓ)))
          else 0 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro ℓ hmem hnot
      simp only [Finset.mem_filter] at hnot
      rw [dif_neg (fun h => hnot ⟨hmem, h⟩)]
    rw [hL, hR]
    refine Finset.sum_bij (fun i _ => q - (p + q - i.1) / 2) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
      rcases hi.1 with ⟨m, hm⟩
      omega
    · intro a ha b hb heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      dsimp only at heq
      rcases ha.1 with ⟨ma, hma⟩
      rcases hb.1 with ⟨mb, hmb⟩
      exact Fin.ext (by omega)
    · intro ℓ hℓ
      simp only [Finset.mem_filter, Finset.mem_range] at hℓ
      refine ⟨⟨p + 2 * ℓ - q, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨q - ℓ, by omega⟩, by omega⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi.1 with ⟨m, hm⟩
      have hℓ : q ≤ p + 2 * (q - (p + q - i.1) / 2) ∧ 2 * (q - (p + q - i.1) / 2) ≤ q := by omega
      rw [dif_pos hi.1, dif_pos hℓ]
      have h1 : q - (q - (p + q - i.1) / 2) = (p + q - i.1) / 2 := by omega
      have h2 : q - 2 * (q - (p + q - i.1) / 2) = p - i.1 := by omega
      have h3 : p + 2 * (q - (p + q - i.1) / 2) - q = i.1 := by omega
      have hcongr : ∀ (a₁ a₂ b₁ b₂ : ℕ) (ha : a₁ = a₂) (hb : b₁ = b₂)
          (h1' : a₁ + b₁ + b₁ = p + q) (h2' : a₂ + b₂ + b₂ = p + q),
          barE4Cast h1' (barComp22 a₁ b₁ b₁ (tildeX a₁) (tildeX b₁) (tildeX b₁)) =
          barE4Cast h2' (barComp22 a₂ b₂ b₂ (tildeX a₂) (tildeX b₂) (tildeX b₂)) := by
        intro a₁ a₂ b₁ b₂ ha hb h1' h2'; subst ha; subst hb; rfl
      have hsc_eq : ((Nat.choose ((p + q - i.1) / 2) (p - i.1) : ℕ) : ZMod 2) =
          ((Nat.choose (q - (q - (p + q - i.1) / 2)) (q - 2 * (q - (p + q - i.1) / 2)) : ℕ) : ZMod 2) := by
        rw [h1, h2]
      dsimp only
      rw [hsc_eq]
      congr 1
      exact hcongr i.1 _ ((p + q - i.1) / 2) _ h3.symm h1.symm _ _
  rwa [heq_sums] at hsum

/-- **BMM Corollary 3.3**: The symmetric Adem cycle `bmmSymCycle p q` is a `Σ₄`-coinvariant boundary. -/
theorem bmmSymCycle_isCoinvariantBoundary (p q : ℕ) :
    IsCoinvariantBoundary (bmmSymCycle p q) := by
  let S1 : NormBarE 4 (p + q) :=
    ∑ ℓ ∈ Finset.range (q / 2 + 1),
      if hℓ : q ≤ p + 2 * ℓ ∧ 2 * ℓ ≤ q then
        ((Nat.choose (q - ℓ) (q - 2 * ℓ) : ℕ) : ZMod 2) •
          barE4Cast (by omega : (p + 2 * ℓ - q) + (q - ℓ) + (q - ℓ) = p + q)
            (barComp22 (p + 2 * ℓ - q) (q - ℓ) (q - ℓ)
              (tildeX (p + 2 * ℓ - q)) (tildeX (q - ℓ)) (tildeX (q - ℓ)))
      else 0
  let S2 : NormBarE 4 (p + q) :=
    ∑ ℓ ∈ Finset.range (p / 2 + 1),
      if hℓ : p ≤ q + 2 * ℓ ∧ 2 * ℓ ≤ p then
        ((Nat.choose (p - ℓ) (p - 2 * ℓ) : ℕ) : ZMod 2) •
          barE4Cast (by omega : (q + 2 * ℓ - p) + (p - ℓ) + (p - ℓ) = p + q)
            (barComp22 (q + 2 * ℓ - p) (p - ℓ) (p - ℓ)
              (tildeX (q + 2 * ℓ - p)) (tildeX (p - ℓ)) (tildeX (p - ℓ)))
      else 0
  change IsCoinvariantBoundary (S1 + S2)
  have h1 : IsCoinvariantBoundary
      (ez3 (p + q) (phiMap (p + q) (e2T2 p q false false)) + S1) :=
    ez3_phiMap_e2T2_coinv p q
  have h2 : IsCoinvariantBoundary
      (ez3 (p + q) (phiMap (p + q) (e2T2 p q false false)) + barCompV4 p q (tildeX p) (tildeX q)) :=
    ez3_phiMap_sub_barCompV4_coinv p q
  have h3 : IsCoinvariantBoundary
      (barE4Cast (Nat.add_comm q p) (ez3 (q + p) (phiMap (q + p) (e2T2 q p false false))) + S2) := by
    have h := barE4Cast_isCoinvariantBoundary (Nat.add_comm q p) (ez3_phiMap_e2T2_coinv q p)
    rw [map_add, map_sum] at h
    have hS2 :
        (∑ ℓ ∈ Finset.range (p / 2 + 1),
          barE4Cast (Nat.add_comm q p)
            (if hℓ : p ≤ q + 2 * ℓ ∧ 2 * ℓ ≤ p then
              ((Nat.choose (p - ℓ) (p - 2 * ℓ) : ℕ) : ZMod 2) •
                barE4Cast (by omega : (q + 2 * ℓ - p) + (p - ℓ) + (p - ℓ) = q + p)
                  (barComp22 (q + 2 * ℓ - p) (p - ℓ) (p - ℓ)
                    (tildeX (q + 2 * ℓ - p)) (tildeX (p - ℓ)) (tildeX (p - ℓ)))
            else 0)) = S2 := by
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases hℓ : p ≤ q + 2 * ℓ ∧ 2 * ℓ ≤ p
      · rw [dif_pos hℓ, dif_pos hℓ, map_smul, barE4Cast_trans]
      · rw [dif_neg hℓ, dif_neg hℓ, map_zero]
    rwa [hS2] at h
  have h4 : IsCoinvariantBoundary
      (barE4Cast (Nat.add_comm q p) (ez3 (q + p) (phiMap (q + p) (e2T2 q p false false))) +
       barE4Cast (Nat.add_comm q p) (barCompV4 q p (tildeX q) (tildeX p))) := by
    have h := barE4Cast_isCoinvariantBoundary (Nat.add_comm q p) (ez3_phiMap_sub_barCompV4_coinv q p)
    rwa [map_add] at h
  have h5 : IsCoinvariantBoundary
      (barE4Cast (Nat.add_comm q p) (barCompV4 q p (tildeX q) (tildeX p)) +
       barCompV4 p q (tildeX p) (tildeX q)) := by
    have h := barE4Cast_isCoinvariantBoundary (Nat.add_comm q p) (barCompV4_sym_coinv p q)
    rwa [map_add, barE4Cast_trans, barE4Cast_rfl] at h
  have htot := IsCoinvariantBoundary.add
    (IsCoinvariantBoundary.add (IsCoinvariantBoundary.add h1 h2) (IsCoinvariantBoundary.add h3 h4)) h5
  have hcancel : ∀ (P1 V1 P2 V2 : NormBarE 4 (p + q)),
      (((P1 + S1) + (P1 + V1)) + ((P2 + S2) + (P2 + V2))) + (V2 + V1) = S1 + S2 := by
    intro P1 V1 P2 V2
    calc (((P1 + S1) + (P1 + V1)) + ((P2 + S2) + (P2 + V2))) + (V2 + V1)
        = (S1 + S2) + (((P1 + P1) + (P2 + P2)) + ((V1 + V1) + (V2 + V2))) := by abel
      _ = S1 + S2 := by simp only [zmod2_add_self, add_zero]
  rwa [hcancel] at htot

end HopfInvariantOne.Impl.SteenrodSquares.Adem
