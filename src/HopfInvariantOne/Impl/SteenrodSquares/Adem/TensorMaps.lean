import HopfInvariantOne.Impl.SteenrodSquares.Adem.ShuffleMaps

/-!
# Finite Tensor Models (`E2Tensor2`, `E2Tensor3`) and Alexander–Whitney Map `awV4`

This module defines the finite `ZMod 2`-basis tensor models for:
- `N_*(EΣ₂) ⊗ N_*(EΣ₂)` (`E2Tensor2`), with `V₄ = Σ₂ × Σ₂` action and differential,
- `N_*(EΣ₂) ⊗ N_*(EΣ₂) ⊗ N_*(EΣ₂)` (`E2Tensor3`), with `V₄` action (via `a, bc ∈ D₈`) and differential,

and constructs the `V₄`-equivariant Alexander–Whitney chain map
`awV4 : ∀ d, NormBarG (Perm (Fin 2) × Perm (Fin 2)) d →ₗ[ZMod 2] E2Tensor2 d`,
proving `awV4_equivariant`, `awV4_diff`, and `awV4_ezV4`.
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Adem

open HopfInvariantOne.Impl.SteenrodSquares

/-! ### Part 0: Helper Lemmas on `Equiv.Perm (Fin 2)` and `perm2Bit` -/

lemma perm2Bit_one : perm2Bit (1 : Equiv.Perm (Fin 2)) = false := by decide

lemma perm2Bit_swap : perm2Bit perm2Swap = true := by decide

private lemma perm2Bit_inj {σ τ : Equiv.Perm (Fin 2)} (h : perm2Bit σ = perm2Bit τ) : σ = τ := by
  rw [← perm2OfBool_perm2Bit σ, ← perm2OfBool_perm2Bit τ, h]

lemma perm2_ne_iff_bit (σ τ : Equiv.Perm (Fin 2)) :
    σ ≠ τ ↔ perm2Bit σ = !(perm2Bit τ) := by
  constructor
  · intro hne
    have hbit : perm2Bit σ ≠ perm2Bit τ := fun h => hne (perm2Bit_inj h)
    cases h1 : perm2Bit σ <;> cases h2 : perm2Bit τ <;> simp_all
  · intro h heq
    rw [heq] at h
    cases h1 : perm2Bit τ <;> simp_all

lemma perm2_eq_of_ne_ne {a b c : Equiv.Perm (Fin 2)} (hab : a ≠ b) (hbc : b ≠ c) : a = c := by
  apply perm2Bit_inj
  rw [perm2_ne_iff_bit] at hab hbc
  rw [hab, hbc, Bool.not_not]

/-! ### Part 1: Finite Tensor Models `E2Tensor2` and `E2Tensor3` -/

/-- Basis index for `N_d(EΣ₂ ⊗ EΣ₂)`: `(r, b₁, b₂)` represents `T^{b₁} ~x_r ⊗ T^{b₂} ~x_{d-r}`. -/
abbrev E2Basis2 (d : ℕ) := Fin (d + 1) × Bool × Bool

/-- Degree-`d` chains of `N_*(EΣ₂) ⊗ N_*(EΣ₂)` over `ZMod 2`. -/
abbrev E2Tensor2 (d : ℕ) := E2Basis2 d →₀ ZMod 2

/-- Basis element `T^{b₁} ~x_r ⊗ T^{b₂} ~x_s` in `E2Tensor2 (r + s)`. -/
noncomputable def e2T2 (r s : ℕ) (b₁ b₂ : Bool) : E2Tensor2 (r + s) :=
  Finsupp.single (⟨r, by omega⟩, b₁, b₂) 1

/-- `V₄ = Σ₂ × Σ₂` action on `E2Tensor2 d`. -/
noncomputable def e2Tensor2Action (d : ℕ) (g : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) :
    E2Tensor2 d →ₗ[ZMod 2] E2Tensor2 d :=
  Finsupp.linearCombination (ZMod 2) fun p =>
    Finsupp.single (p.1, xor p.2.1 (perm2Bit g.1), xor p.2.2 (perm2Bit g.2)) (1 : ZMod 2)

lemma e2Tensor2Action_single (d : ℕ) (g : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2))
    (p : E2Basis2 d) :
    e2Tensor2Action d g (Finsupp.single p 1) =
      Finsupp.single (p.1, xor p.2.1 (perm2Bit g.1), xor p.2.2 (perm2Bit g.2)) 1 := by
  simp [e2Tensor2Action]

/-- Differential `∂ : E2Tensor2 (d + 1) →ₗ[ZMod 2] E2Tensor2 d`. -/
noncomputable def e2Tensor2Diff (d : ℕ) : E2Tensor2 (d + 1) →ₗ[ZMod 2] E2Tensor2 d :=
  Finsupp.linearCombination (ZMod 2) fun p =>
    (if hr : 0 < p.1.1 then
      Finsupp.single (⟨p.1.1 - 1, by omega⟩, p.2.1, p.2.2) (1 : ZMod 2) +
      Finsupp.single (⟨p.1.1 - 1, by omega⟩, !p.2.1, p.2.2) (1 : ZMod 2)
    else 0) +
    (if hs : p.1.1 < d + 1 then
      Finsupp.single (⟨p.1.1, by omega⟩, p.2.1, p.2.2) (1 : ZMod 2) +
      Finsupp.single (⟨p.1.1, by omega⟩, p.2.1, !p.2.2) (1 : ZMod 2)
    else 0)

lemma e2Tensor2Diff_single (d : ℕ) (p : E2Basis2 (d + 1)) :
    e2Tensor2Diff d (Finsupp.single p 1) =
      (if hr : 0 < p.1.1 then
        Finsupp.single (⟨p.1.1 - 1, by omega⟩, p.2.1, p.2.2) (1 : ZMod 2) +
        Finsupp.single (⟨p.1.1 - 1, by omega⟩, !p.2.1, p.2.2) (1 : ZMod 2)
      else 0) +
      (if hs : p.1.1 < d + 1 then
        Finsupp.single (⟨p.1.1, by omega⟩, p.2.1, p.2.2) (1 : ZMod 2) +
        Finsupp.single (⟨p.1.1, by omega⟩, p.2.1, !p.2.2) (1 : ZMod 2)
      else 0) := by
  simp [e2Tensor2Diff]

/-- Basis index for `N_d(EΣ₂ ⊗ EΣ₂ ⊗ EΣ₂)`:
`⟨(r, s, b₀, b₁, b₂), h⟩` represents `T^{b₀} ~x_r ⊗ T^{b₁} ~x_s ⊗ T^{b₂} ~x_{d - r - s}`. -/
abbrev E2Basis3 (d : ℕ) :=
  { t : Fin (d + 1) × Fin (d + 1) × Bool × Bool × Bool // t.1.1 + t.2.1.1 ≤ d }

/-- Degree-`d` chains of `N_*(EΣ₂) ⊗ N_*(EΣ₂) ⊗ N_*(EΣ₂)` over `ZMod 2`. -/
abbrev E2Tensor3 (d : ℕ) := E2Basis3 d →₀ ZMod 2

/-- Basis element `T^{b₀} ~x_r ⊗ T^{b₁} ~x_s ⊗ T^{b₂} ~x_t` in `E2Tensor3 (r + s + t)`. -/
noncomputable def e2T3 (r s t : ℕ) (b₀ b₁ b₂ : Bool) : E2Tensor3 (r + s + t) :=
  Finsupp.single ⟨(⟨r, by omega⟩, ⟨s, by omega⟩, b₀, b₁, b₂), by dsimp only; omega⟩ 1

/-- `V₄ = Σ₂ × Σ₂` action on `E2Tensor3 d` matching `v4MulHom : V₄ → D₈ ⊂ Σ₄`:
- `(perm2Swap, 1) ↦ a`: flips `b₀` and swaps `(s, b₁) ↔ (d - r - s, b₂)`.
- `(1, perm2Swap) ↦ bc`: flips `b₁` and `b₂`. -/
noncomputable def e2Tensor3Action (d : ℕ) (g : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) :
    E2Tensor3 d →ₗ[ZMod 2] E2Tensor3 d :=
  Finsupp.linearCombination (ZMod 2) fun t =>
    let r := t.1.1
    let s := t.1.2.1
    let b₀ := t.1.2.2.1
    let b₁ := t.1.2.2.2.1
    let b₂ := t.1.2.2.2.2
    let h := t.2
    if perm2Bit g.1 then
      Finsupp.single
        ⟨(r, ⟨d - r.1 - s.1, by omega⟩, !b₀, xor b₂ (perm2Bit g.2), xor b₁ (perm2Bit g.2)),
          by dsimp only; omega⟩ (1 : ZMod 2)
    else
      Finsupp.single
        ⟨(r, s, b₀, xor b₁ (perm2Bit g.2), xor b₂ (perm2Bit g.2)), h⟩ (1 : ZMod 2)

lemma e2Tensor3Action_single (d : ℕ) (g : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2))
    (t : E2Basis3 d) :
    e2Tensor3Action d g (Finsupp.single t 1) =
      if perm2Bit g.1 then
        Finsupp.single
          ⟨(t.1.1, ⟨d - t.1.1.1 - t.1.2.1.1, by have := t.2; omega⟩,
            !t.1.2.2.1, xor t.1.2.2.2.2 (perm2Bit g.2), xor t.1.2.2.2.1 (perm2Bit g.2)),
            by have := t.2; dsimp only; omega⟩ (1 : ZMod 2)
      else
        Finsupp.single
          ⟨(t.1.1, t.1.2.1, t.1.2.2.1,
            xor t.1.2.2.2.1 (perm2Bit g.2), xor t.1.2.2.2.2 (perm2Bit g.2)), t.2⟩ (1 : ZMod 2) := by
  simp [e2Tensor3Action]

/-- Differential `∂ : E2Tensor3 (d + 1) →ₗ[ZMod 2] E2Tensor3 d`. -/
noncomputable def e2Tensor3Diff (d : ℕ) : E2Tensor3 (d + 1) →ₗ[ZMod 2] E2Tensor3 d :=
  Finsupp.linearCombination (ZMod 2) fun t =>
    let r := t.1.1.1
    let s := t.1.2.1.1
    let b₀ := t.1.2.2.1
    let b₁ := t.1.2.2.2.1
    let b₂ := t.1.2.2.2.2
    let h := t.2
    (if hr : 0 < r then
      Finsupp.single ⟨(⟨r - 1, by omega⟩, ⟨s, by omega⟩, b₀, b₁, b₂), by dsimp only; omega⟩ (1 : ZMod 2) +
      Finsupp.single ⟨(⟨r - 1, by omega⟩, ⟨s, by omega⟩, !b₀, b₁, b₂), by dsimp only; omega⟩ (1 : ZMod 2)
    else 0) +
    (if hs : 0 < s then
      Finsupp.single ⟨(⟨r, by omega⟩, ⟨s - 1, by omega⟩, b₀, b₁, b₂), by dsimp only; omega⟩ (1 : ZMod 2) +
      Finsupp.single ⟨(⟨r, by omega⟩, ⟨s - 1, by omega⟩, b₀, !b₁, b₂), by dsimp only; omega⟩ (1 : ZMod 2)
    else 0) +
    (if ht : r + s ≤ d then
      Finsupp.single ⟨(⟨r, by omega⟩, ⟨s, by omega⟩, b₀, b₁, b₂), by dsimp only; omega⟩ (1 : ZMod 2) +
      Finsupp.single ⟨(⟨r, by omega⟩, ⟨s, by omega⟩, b₀, b₁, !b₂), by dsimp only; omega⟩ (1 : ZMod 2)
    else 0)

lemma e2Tensor3Diff_single (d : ℕ) (t : E2Basis3 (d + 1)) :
    e2Tensor3Diff d (Finsupp.single t 1) =
      (if hr : 0 < t.1.1.1 then
        Finsupp.single ⟨(⟨t.1.1.1 - 1, by have := t.2; omega⟩, ⟨t.1.2.1.1, by have := t.2; omega⟩,
          t.1.2.2.1, t.1.2.2.2.1, t.1.2.2.2.2), by have := t.2; dsimp only; omega⟩ (1 : ZMod 2) +
        Finsupp.single ⟨(⟨t.1.1.1 - 1, by have := t.2; omega⟩, ⟨t.1.2.1.1, by have := t.2; omega⟩,
          !t.1.2.2.1, t.1.2.2.2.1, t.1.2.2.2.2), by have := t.2; dsimp only; omega⟩ (1 : ZMod 2)
      else 0) +
      (if hs : 0 < t.1.2.1.1 then
        Finsupp.single ⟨(⟨t.1.1.1, by have := t.2; omega⟩, ⟨t.1.2.1.1 - 1, by have := t.2; omega⟩,
          t.1.2.2.1, t.1.2.2.2.1, t.1.2.2.2.2), by have := t.2; dsimp only; omega⟩ (1 : ZMod 2) +
        Finsupp.single ⟨(⟨t.1.1.1, by have := t.2; omega⟩, ⟨t.1.2.1.1 - 1, by have := t.2; omega⟩,
          t.1.2.2.1, !t.1.2.2.2.1, t.1.2.2.2.2), by have := t.2; dsimp only; omega⟩ (1 : ZMod 2)
      else 0) +
      (if ht : t.1.1.1 + t.1.2.1.1 ≤ d then
        Finsupp.single ⟨(⟨t.1.1.1, by omega⟩, ⟨t.1.2.1.1, by omega⟩,
          t.1.2.2.1, t.1.2.2.2.1, t.1.2.2.2.2), by dsimp only; omega⟩ (1 : ZMod 2) +
        Finsupp.single ⟨(⟨t.1.1.1, by omega⟩, ⟨t.1.2.1.1, by omega⟩,
          t.1.2.2.1, t.1.2.2.2.1, !t.1.2.2.2.2), by dsimp only; omega⟩ (1 : ZMod 2)
      else 0) := by
  simp [e2Tensor3Diff]

/-! ### Part 2: Alexander–Whitney Chain Map `awV4 : N_*(E(Σ₂ × Σ₂)) → E2Tensor2` -/

/-- Front `i`-face of the first coordinate of a `V₄` tuple. -/
def frontSlice {d : ℕ} (u : Fin (d + 1) → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2))
    (i : Fin (d + 1)) : Fin (i.1 + 1) → Equiv.Perm (Fin 2) :=
  fun k => (u ⟨k.1, by omega⟩).1

/-- Back `(d - i)`-face of the second coordinate of a `V₄` tuple. -/
def backSlice {d : ℕ} (u : Fin (d + 1) → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2))
    (i : Fin (d + 1)) : Fin (d - i.1 + 1) → Equiv.Perm (Fin 2) :=
  fun k => (u ⟨i.1 + k.1, by omega⟩).2

/-- Single Alexander–Whitney term at cut `i : Fin (d + 1)` for a `V₄` tuple `u`. -/
noncomputable def awV4Term (d : ℕ)
    (u : Fin (d + 1) → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2))
    (i : Fin (d + 1)) : E2Tensor2 d :=
  if IsNonDegenG (frontSlice u i) ∧ IsNonDegenG (backSlice u i) then
    Finsupp.single (i, perm2Bit (u 0).1, perm2Bit (u i).2) (1 : ZMod 2)
  else 0

/-- Alexander–Whitney map `AW : N_d(E(Σ₂ × Σ₂)) →ₗ[ZMod 2] E2Tensor2 d`. -/
noncomputable def awV4 (d : ℕ) :
    NormBarG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) d →ₗ[ZMod 2] E2Tensor2 d :=
  Finsupp.linearCombination (ZMod 2) fun t =>
    ∑ i : Fin (d + 1), awV4Term d t.1 i

lemma awV4_single (d : ℕ) (t : NormBarTupleG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) d) :
    awV4 d (Finsupp.single t 1) = ∑ i : Fin (d + 1), awV4Term d t.1 i := by
  simp [awV4]

/-- `awV4` is `V₄`-equivariant. -/
theorem awV4_equivariant (d : ℕ) (g : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2))
    (x : NormBarG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) d) :
    awV4 d (normBarActionG _ d g x) = e2Tensor2Action d g (awV4 d x) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [map_add, ha, hb]
  | hsingle t c =>
    have hsc : Finsupp.single t c = c • Finsupp.single t (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, map_smul, map_smul, map_smul, map_smul]
    congr 1
    simp only [normBarActionG, Finsupp.linearCombination_single, one_smul]
    rw [awV4_single, awV4_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold awV4Term
    have hfront : IsNonDegenG (frontSlice (permActTupleG g t).1 i) ↔ IsNonDegenG (frontSlice t.1 i) := by
      unfold IsNonDegenG frontSlice permActTupleG
      constructor
      · intro h k heq; exact h k (congrArg (g.1 * ·) heq)
      · intro h k heq; exact h k (mul_left_cancel heq)
    have hback : IsNonDegenG (backSlice (permActTupleG g t).1 i) ↔ IsNonDegenG (backSlice t.1 i) := by
      unfold IsNonDegenG backSlice permActTupleG
      constructor
      · intro h k heq; exact h k (congrArg (g.2 * ·) heq)
      · intro h k heq; exact h k (mul_left_cancel heq)
    by_cases hnd : IsNonDegenG (frontSlice t.1 i) ∧ IsNonDegenG (backSlice t.1 i)
    · rw [if_pos ⟨hfront.mpr hnd.1, hback.mpr hnd.2⟩, if_pos hnd, e2Tensor2Action_single]
      congr 1
      simp only [permActTupleG, Prod.fst_mul, Prod.snd_mul, perm2Bit_mul, Bool.xor_comm]
    · rw [if_neg (fun h => hnd ⟨hfront.mp h.1, hback.mp h.2⟩), if_neg hnd, map_zero]

/-- Key combinatorial lemma for `awV4_diff`: summing non-degenerate faces of ANY sequence
`f : Fin (k + 2) → Equiv.Perm (Fin 2)` gives `single(f 0) + single(!f 0)` if `f` is non-degenerate,
and `0` otherwise. -/
private lemma perm2_seq_diff_sum (k : ℕ) (f : Fin (k + 2) → Equiv.Perm (Fin 2)) :
    (∑ j : Fin (k + 2),
      if IsNonDegenG (f ∘ j.succAbove) then
        Finsupp.single (perm2Bit (f (j.succAbove 0))) (1 : ZMod 2)
      else 0) =
    if IsNonDegenG f then
      Finsupp.single (perm2Bit (f 0)) (1 : ZMod 2) +
        Finsupp.single (!(perm2Bit (f 0))) (1 : ZMod 2)
    else 0 := by
  by_cases hnd : IsNonDegenG f
  · rw [if_pos hnd]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0_nd : IsNonDegenG (f ∘ (0 : Fin (k + 2)).succAbove) := by
      intro m heq
      simp only [Function.comp, Fin.succAbove_zero] at heq
      exact hnd m.succ heq
    have hlast_nd : IsNonDegenG (f ∘ (Fin.last (k + 1)).succAbove) := by
      intro m heq
      simp only [Function.comp, Fin.succAbove_last] at heq
      exact hnd m.castSucc heq
    have hmid : ∀ j : Fin k, ¬ IsNonDegenG (f ∘ j.castSucc.succ.succAbove) := by
      intro j hj
      have hne := hj j
      apply hne
      simp only [Function.comp]
      have ha : j.castSucc.succ.succAbove j.castSucc = j.castSucc.castSucc := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_iff_val_lt_val])]
      have hb : j.castSucc.succ.succAbove j.succ = j.succ.succ := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val])]
      rw [ha, hb]
      exact perm2_eq_of_ne_ne (hnd j.castSucc) (hnd j.succ)
    have hsum_mid :
        (∑ j : Fin k,
          if IsNonDegenG (f ∘ j.castSucc.succ.succAbove) then
            Finsupp.single (perm2Bit (f (j.castSucc.succ.succAbove 0))) (1 : ZMod 2)
          else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      rw [if_neg (hmid j)]
    rw [Fin.succ_last, hsum_mid, zero_add, if_pos h0_nd, if_pos hlast_nd]
    have h0_val : perm2Bit (f ((0 : Fin (k + 2)).succAbove 0)) = !(perm2Bit (f 0)) := by
      rw [Fin.succAbove_zero]
      exact (perm2_ne_iff_bit (f 1) (f 0)).mp (Ne.symm (hnd 0))
    have hlast_val : perm2Bit (f ((Fin.last (k + 1)).succAbove 0)) = perm2Bit (f 0) := by
      rw [Fin.succAbove_last]; rfl
    rw [h0_val, hlast_val, add_comm]
  · rw [if_neg hnd]
    unfold IsNonDegenG at hnd
    push_neg at hnd
    obtain ⟨m, hm⟩ := hnd
    -- Check whether `m` is the unique adjacent equality in `f`.
    by_cases huniq : ∀ m' : Fin (k + 1), f m'.castSucc = f m'.succ → m' = m
    · -- Only `j = m.castSucc` and `j = m.succ` can be non-degenerate, and they are EQUAL!
      have hother : ∀ j : Fin (k + 2), j ≠ m.castSucc → j ≠ m.succ →
          ¬ IsNonDegenG (f ∘ j.succAbove) := by
        intro j hj1 hj2 hjnd
        by_cases hlt : j.1 < m.1
        · have hne := hjnd ⟨m.1 - 1, by omega⟩
          apply hne; simp only [Function.comp]
          have ha : j.succAbove (⟨m.1 - 1, by omega⟩ : Fin k).castSucc = m.castSucc := by
            rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val]; omega)]
            ext; simp; omega
          have hb : j.succAbove (⟨m.1 - 1, by omega⟩ : Fin k).succ = m.succ := by
            rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val]; omega)]
            ext; simp; omega
          rw [ha, hb]; exact hm
        · have hgt : m.1 + 1 < j.1 := by
            have h1 : j.1 ≠ m.1 := fun h => hj1 (Fin.ext h)
            have h2 : j.1 ≠ m.1 + 1 := fun h => hj2 (Fin.ext h)
            omega
          have hne := hjnd ⟨m.1, by omega⟩
          apply hne; simp only [Function.comp]
          have ha : j.succAbove (⟨m.1, by omega⟩ : Fin k).castSucc = m.castSucc := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_iff_val_lt_val]; omega)]
            ext; simp
          have hb : j.succAbove (⟨m.1, by omega⟩ : Fin k).succ = m.succ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_iff_val_lt_val]; omega)]
            ext; simp
          rw [ha, hb]; exact hm
      have hpair_eq : f ∘ m.castSucc.succAbove = f ∘ m.succ.succAbove := by
        funext x
        simp only [Function.comp]
        by_cases hx : x.1 < m.1
        · have h1 : m.castSucc.succAbove x = x.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp only [Fin.coe_castSucc]; omega))
          have h2 : m.succ.succAbove x = x.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp only [Fin.coe_castSucc, Fin.val_succ]; omega))
          rw [h1, h2]
        · by_cases hxe : x.1 = m.1
          · have h1 : m.castSucc.succAbove x = m.succ := by
              rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp only [Fin.coe_castSucc]; omega))]
              ext; simp [hxe]
            have h2 : m.succ.succAbove x = m.castSucc := by
              rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp only [Fin.coe_castSucc, Fin.val_succ]; omega))]
              ext; simp [hxe]
            rw [h1, h2, hm]
          · have h1 : m.castSucc.succAbove x = x.succ :=
              Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp only [Fin.coe_castSucc]; omega))
            have h2 : m.succ.succAbove x = x.succ :=
              Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp only [Fin.coe_castSucc, Fin.val_succ]; omega))
            rw [h1, h2]
      have hsub : (∑ j : Fin (k + 2),
          if IsNonDegenG (f ∘ j.succAbove) then
            Finsupp.single (perm2Bit (f (j.succAbove 0))) (1 : ZMod 2)
          else 0) =
          ∑ j ∈ ({m.castSucc, m.succ} : Finset (Fin (k + 2))),
            if IsNonDegenG (f ∘ j.succAbove) then
              Finsupp.single (perm2Bit (f (j.succAbove 0))) (1 : ZMod 2)
            else 0 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [if_neg (hother j hj.1 hj.2)]
      rw [hsub, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
      have hval : f (m.castSucc.succAbove 0) = f (m.succ.succAbove 0) :=
        congrFun hpair_eq 0
      rw [hpair_eq, hval, zmod2_add_self]
    · -- There is a second `m' ≠ m` with `f m'.castSucc = f m'.succ`; every face is degenerate!
      push_neg at huniq
      obtain ⟨m', hm', hne_m⟩ := huniq
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      intro hjnd
      -- Helper: if `j ∉ {p.castSucc, p.succ}` and `f p.castSucc = f p.succ`, then `f ∘ j.succAbove` is degenerate.
      have hdegen_of : ∀ (p : Fin (k + 1)), f p.castSucc = f p.succ →
          j ≠ p.castSucc → j ≠ p.succ → False := by
        intro p hp hj1 hj2
        by_cases hlt : j.1 < p.1
        · apply hjnd ⟨p.1 - 1, by omega⟩; simp only [Function.comp]
          have ha : j.succAbove (⟨p.1 - 1, by omega⟩ : Fin k).castSucc = p.castSucc := by
            rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val]; omega)]
            ext; simp; omega
          have hb : j.succAbove (⟨p.1 - 1, by omega⟩ : Fin k).succ = p.succ := by
            rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val]; omega)]
            ext; simp; omega
          rw [ha, hb]; exact hp
        · have hgt : p.1 + 1 < j.1 := by
            have h1 : j.1 ≠ p.1 := fun h => hj1 (Fin.ext h)
            have h2 : j.1 ≠ p.1 + 1 := fun h => hj2 (Fin.ext h)
            omega
          apply hjnd ⟨p.1, by omega⟩; simp only [Function.comp]
          have ha : j.succAbove (⟨p.1, by omega⟩ : Fin k).castSucc = p.castSucc := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_iff_val_lt_val]; omega)]
            ext; simp
          have hb : j.succAbove (⟨p.1, by omega⟩ : Fin k).succ = p.succ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_iff_val_lt_val]; omega)]
            ext; simp
          rw [ha, hb]; exact hp
      by_cases h1 : j ≠ m.castSucc ∧ j ≠ m.succ
      · exact hdegen_of m hm h1.1 h1.2
      · by_cases h2 : j ≠ m'.castSucc ∧ j ≠ m'.succ
        · exact hdegen_of m' hm' h2.1 h2.2
        · -- `j ∈ {m, m+1} ∩ {m', m'+1}` with `m ≠ m'`, so `m` and `m'` are adjacent and `j` is the middle vertex!
          have hm_ne : m.1 ≠ m'.1 := fun h => hne_m (Fin.ext h).symm
          have hcase : (j.1 = m.1 + 1 ∧ m'.1 = m.1 + 1) ∨ (j.1 = m'.1 + 1 ∧ m.1 = m'.1 + 1) := by
            push_neg at h1 h2
            by_cases ha : j = m.castSucc
            · have hb : j = m'.succ := by
                by_contra hne
                have := h2 (fun h => hm_ne (by rw [← Fin.coe_castSucc m, ← ha, h]; rfl))
                exact hne this
              right; exact ⟨by rw [hb]; rfl, by rw [← Fin.coe_castSucc m, ← ha, hb]; rfl⟩
            · have hb := h1 ha
              by_cases hc : j = m'.castSucc
              · left; exact ⟨by rw [hb]; rfl, by rw [← Fin.coe_castSucc m', ← hc, hb]; rfl⟩
              · exfalso
                have hd := h2 hc
                have : m.1 + 1 = m'.1 + 1 := by
                  rw [← Fin.val_succ m, ← hb, hd, Fin.val_succ]
                omega
          rcases hcase with ⟨hjv, hm'v⟩ | ⟨hjv, hmv⟩
          · -- `f m = f (m+1) = f (m+2)` and `j = m + 1`, so `f (j.succAbove m) = f (j.succAbove (m+1))`!
            apply hjnd ⟨m.1, by omega⟩; simp only [Function.comp]
            have ha : j.succAbove (⟨m.1, by omega⟩ : Fin k).castSucc = m.castSucc := by
              rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_iff_val_lt_val]; omega)]
              ext; simp
            have hb : j.succAbove (⟨m.1, by omega⟩ : Fin k).succ = m'.succ := by
              rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val]; omega)]
              ext; simp; omega
            have hmid : m.succ = m'.castSucc := Fin.ext (by simp; omega)
            rw [ha, hb, hm, hmid, hm']
          · apply hjnd ⟨m'.1, by omega⟩; simp only [Function.comp]
            have ha : j.succAbove (⟨m'.1, by omega⟩ : Fin k).castSucc = m'.castSucc := by
              rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_iff_val_lt_val]; omega)]
              ext; simp
            have hb : j.succAbove (⟨m'.1, by omega⟩ : Fin k).succ = m.succ := by
              rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val]; omega)]
              ext; simp; omega
            have hmid : m'.succ = m.castSucc := Fin.ext (by simp; omega)
            rw [ha, hb, hm', hmid, hm]

set_option maxHeartbeats 800000 in
/-- `awV4` is a chain map: `e2Tensor2Diff d ∘ awV4 (d + 1) = awV4 d ∘ normBarDiffG _ d`. -/
theorem awV4_diff (d : ℕ)
    (x : NormBarG (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) (d + 1)) :
    e2Tensor2Diff d (awV4 (d + 1) x) = awV4 d (normBarDiffG _ d x) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [map_add, ha, hb]
  | hsingle u c =>
    have hsc : Finsupp.single u c = c • Finsupp.single u (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, map_smul, map_smul, map_smul, map_smul]
    congr 1
    -- Expand both sides on `Finsupp.single u 1`
    rw [awV4_single]
    simp only [normBarDiffG, Finsupp.linearCombination_single, one_smul]
    rw [map_sum, map_sum]
    -- Step 1: On the RHS, drop the `IsNonDegenG (u.1 ∘ j.succAbove)` guard
    have hrhs_drop :
        (∑ j : Fin (d + 2),
          awV4 d (if h : IsNonDegenG (u.1 ∘ j.succAbove) then
            Finsupp.single ⟨u.1 ∘ j.succAbove, h⟩ 1 else 0)) =
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 2), awV4Term d (u.1 ∘ j.succAbove) i := by
      rw [Finset.sum_comm]
      have hswap : ∀ j : Fin (d + 2),
          awV4 d (if h : IsNonDegenG (u.1 ∘ j.succAbove) then
            Finsupp.single ⟨u.1 ∘ j.succAbove, h⟩ 1 else 0) =
          ∑ i : Fin (d + 1), awV4Term d (u.1 ∘ j.succAbove) i := by
        intro j
        by_cases hnd : IsNonDegenG (u.1 ∘ j.succAbove)
        · rw [dif_pos hnd, awV4_single]
        · rw [dif_neg hnd, map_zero]
          symm; apply Finset.sum_eq_zero; intro i _
          unfold awV4Term; rw [if_neg]
          intro ⟨hf, hb⟩
          apply hnd
          intro k heq
          by_cases hki : k.1 < i.1
          · exact hf ⟨k.1, hki⟩ (congrArg Prod.fst heq)
          · exact hb ⟨k.1 - i.1, by omega⟩ (by
              have h1 : (⟨i.1 + (k.1 - i.1), by omega⟩ : Fin (d + 1)) = k.castSucc := by
                ext; simp; omega
              have h2 : (⟨i.1 + (k.1 - i.1 + 1), by omega⟩ : Fin (d + 1)) = k.succ := by
                ext; simp; omega
              simpa only [backSlice, Fin.coe_castSucc, Fin.val_succ, h1, h2] using congrArg Prod.snd heq)
      simp_rw [hswap]
    rw [hrhs_drop]
    -- Step 2: For each `i : Fin (d + 1)`, compute `∑ j : Fin (d + 2), awV4Term d (u.1 ∘ j.succAbove) i`
    -- by splitting into `j.1 ≤ i.1` (front) and `i.1 < j.1` (back).
    have hsplit_i : ∀ i : Fin (d + 1),
        (∑ j : Fin (d + 2), awV4Term d (u.1 ∘ j.succAbove) i) =
        (if IsNonDegenG (frontSlice u.1 i.succ) ∧ IsNonDegenG (backSlice u.1 i.succ) then
          Finsupp.single (i, perm2Bit (u.1 0).1, perm2Bit (u.1 i.succ).2) (1 : ZMod 2) +
          Finsupp.single (i, !(perm2Bit (u.1 0).1), perm2Bit (u.1 i.succ).2) (1 : ZMod 2)
        else 0) +
        (if IsNonDegenG (frontSlice u.1 i.castSucc) ∧ IsNonDegenG (backSlice u.1 i.castSucc) then
          Finsupp.single (i, perm2Bit (u.1 0).1, perm2Bit (u.1 i.castSucc).2) (1 : ZMod 2) +
          Finsupp.single (i, perm2Bit (u.1 0).1, !(perm2Bit (u.1 i.castSucc).2)) (1 : ZMod 2)
        else 0) := by
      intro i
      -- Split `Fin (d + 2)` into `{j | j.1 ≤ i.1}` and `{j | i.1 < j.1}`
      have hpart : (Finset.univ : Finset (Fin (d + 2))) =
          Finset.univ.filter (fun j : Fin (d + 2) => j.1 ≤ i.1) ∪
          Finset.univ.filter (fun j : Fin (d + 2) => i.1 < j.1) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        omega
      have hdisj : Disjoint
          (Finset.univ.filter (fun j : Fin (d + 2) => j.1 ≤ i.1))
          (Finset.univ.filter (fun j : Fin (d + 2) => i.1 < j.1)) := by
        rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
      conv_lhs => rw [hpart, Finset.sum_union hdisj]
      -- Cross term that appears in both halves and cancels mod 2
      let cross : E2Tensor2 d :=
        if IsNonDegenG (frontSlice u.1 i.castSucc) ∧ IsNonDegenG (backSlice u.1 i.succ) then
          Finsupp.single (i, perm2Bit (u.1 0).1, perm2Bit (u.1 i.succ).2) (1 : ZMod 2)
        else 0
      -- Helper: reindexed `backSlice u.1 i.castSucc` on `Fin (d - i.1 + 2)` so `succAbove` types match directly.
      let bs : Fin (d - i.1 + 2) → Equiv.Perm (Fin 2) := fun k => (u.1 ⟨i.1 + k.1, by omega⟩).2
      have hbs_cast : IsNonDegenG (backSlice u.1 i.castSucc) ↔ IsNonDegenG bs := by
        unfold IsNonDegenG backSlice bs
        constructor
        · intro h k heq
          exact h ⟨k.1, by dsimp only [Fin.coe_castSucc]; omega⟩ (by
            simpa only [Fin.coe_castSucc, Fin.val_succ] using heq)
        · intro h k heq
          exact h ⟨k.1, by dsimp only [Fin.coe_castSucc] at k ⊢; omega⟩ (by
            simpa only [Fin.coe_castSucc, Fin.val_succ] using heq)
      have hbs_succ : IsNonDegenG (backSlice u.1 i.succ) ↔ IsNonDegenG (bs ∘ (0 : Fin (d - i.1 + 2)).succAbove) := by
        unfold IsNonDegenG backSlice bs
        constructor
        · intro h k heq
          exact h ⟨k.1, by dsimp only [Fin.val_succ]; omega⟩ (by
            simp only [Function.comp, Fin.succAbove_zero, Fin.coe_castSucc, Fin.val_succ] at heq ⊢
            have h1 : (⟨i.1 + 1 + k.1, by omega⟩ : Fin (d + 2)) = ⟨i.1 + (k.1 + 1), by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have h2 : (⟨i.1 + 1 + (k.1 + 1), by omega⟩ : Fin (d + 2)) = ⟨i.1 + (k.1 + 1 + 1), by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [h1, h2]; exact heq)
        · intro h k heq
          have hk := k.isLt
          simp only [Fin.val_succ] at hk
          exact h ⟨k.1, by omega⟩ (by
            simp only [Function.comp, Fin.succAbove_zero, Fin.coe_castSucc, Fin.val_succ] at heq ⊢
            have h1 : (⟨i.1 + (k.1 + 1), by omega⟩ : Fin (d + 2)) = ⟨i.1 + 1 + k.1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have h2 : (⟨i.1 + (k.1 + 1 + 1), by omega⟩ : Fin (d + 2)) = ⟨i.1 + 1 + (k.1 + 1), by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [h1, h2]; exact heq)
      -- Front half: `j.1 ≤ i.1`
      have hfront_half :
          (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 2) => j.1 ≤ i.1),
            awV4Term d (u.1 ∘ j.succAbove) i) =
          (if IsNonDegenG (frontSlice u.1 i.succ) ∧ IsNonDegenG (backSlice u.1 i.succ) then
            Finsupp.single (i, perm2Bit (u.1 0).1, perm2Bit (u.1 i.succ).2) (1 : ZMod 2) +
            Finsupp.single (i, !(perm2Bit (u.1 0).1), perm2Bit (u.1 i.succ).2) (1 : ZMod 2)
          else 0) + cross := by
        -- Linear map lifting `Bool →₀ ZMod 2` into `E2Tensor2 d` at `(i, ·, b₂)`
        let lift1 : (Bool →₀ ZMod 2) →ₗ[ZMod 2] E2Tensor2 d :=
          Finsupp.linearCombination (ZMod 2) fun b =>
            Finsupp.single (i, b, perm2Bit (u.1 i.succ).2) (1 : ZMod 2)
        by_cases hback : IsNonDegenG (backSlice u.1 i.succ)
        · -- For `j.1 ≤ i.1`, `backSlice (u.1 ∘ j.succAbove) i = bs ∘ 0.succAbove`
          have hsum_eq :
              (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 2) => j.1 ≤ i.1),
                awV4Term d (u.1 ∘ j.succAbove) i) =
              lift1 (∑ j' : Fin (i.1 + 1),
                if IsNonDegenG (frontSlice u.1 i.succ ∘ j'.castSucc.succAbove) then
                  Finsupp.single (perm2Bit (frontSlice u.1 i.succ (j'.castSucc.succAbove 0))) (1 : ZMod 2)
                else 0) := by
            rw [map_sum]
            refine Finset.sum_bij (fun j hj => ⟨j.1, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
            · intro j' _
              refine ⟨⟨j'.1, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, by ext; rfl⟩
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              unfold awV4Term
              have hback_eq : backSlice (u.1 ∘ j.succAbove) i = bs ∘ (0 : Fin (d - i.1 + 2)).succAbove := by
                funext k; simp only [backSlice, bs, Function.comp, Fin.succAbove_zero, Fin.val_succ]
                have hs : j.succAbove ⟨i.1 + k.1, by omega⟩ = ⟨i.1 + (k.1 + 1), by omega⟩ := by
                  rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val]; omega)]
                  ext; simp; omega
                rw [hs]
              have hfront_eq : frontSlice (u.1 ∘ j.succAbove) i =
                  frontSlice u.1 i.succ ∘ (⟨j.1, by omega⟩ : Fin (i.1 + 1)).castSucc.succAbove := by
                funext k; simp only [frontSlice, Function.comp]
                by_cases hkj : k.1 < j.1
                · have h1 : j.succAbove ⟨k.1, by omega⟩ = ⟨k.1, by omega⟩ := by
                    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_iff_val_lt_val]; omega)]; rfl
                  have h2 : (⟨j.1, by omega⟩ : Fin (i.1 + 1)).castSucc.succAbove k = ⟨k.1, by omega⟩ := by
                    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_iff_val_lt_val]; omega)]; rfl
                  rw [h1, h2]
                · have h1 : j.succAbove ⟨k.1, by omega⟩ = ⟨k.1 + 1, by omega⟩ := by
                    rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val]; omega)]; rfl
                  have h2 : (⟨j.1, by omega⟩ : Fin (i.1 + 1)).castSucc.succAbove k = ⟨k.1 + 1, by omega⟩ := by
                    rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val]; omega)]; rfl
                  rw [h1, h2]
              have hu_i : (u.1 ∘ j.succAbove) i = u.1 i.succ := by
                simp only [Function.comp]
                rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val]; omega)]
              have hu_0 : ((u.1 ∘ j.succAbove) 0).1 =
                  frontSlice u.1 i.succ ((⟨j.1, by omega⟩ : Fin (i.1 + 1)).castSucc.succAbove 0) :=
                congrFun hfront_eq 0
              rw [hback_eq, hfront_eq, hu_i, hu_0]
              by_cases hfn : IsNonDegenG (frontSlice u.1 i.succ ∘ (⟨j.1, by omega⟩ : Fin (i.1 + 1)).castSucc.succAbove)
              · rw [if_pos ⟨hfn, hbs_succ.mp hback⟩, if_pos hfn]
                simp only [lift1, Finsupp.linearCombination_single, one_smul]
              · rw [if_neg (fun h => hfn h.1), if_neg hfn, map_zero]
          rw [hsum_eq]
          -- Use `perm2_seq_diff_sum` on `frontSlice u.1 i.succ`!
          have hfull := perm2_seq_diff_sum i.1 (frontSlice u.1 i.succ)
          rw [Fin.sum_univ_castSucc] at hfull
          -- `∑ castSucc = RHS + last` (mod 2)
          have hcast_eq :
              (∑ j' : Fin (i.1 + 1),
                if IsNonDegenG (frontSlice u.1 i.succ ∘ j'.castSucc.succAbove) then
                  Finsupp.single (perm2Bit (frontSlice u.1 i.succ (j'.castSucc.succAbove 0))) (1 : ZMod 2)
                else 0) =
              (if IsNonDegenG (frontSlice u.1 i.succ) then
                Finsupp.single (perm2Bit (frontSlice u.1 i.succ 0)) (1 : ZMod 2) +
                Finsupp.single (!(perm2Bit (frontSlice u.1 i.succ 0))) (1 : ZMod 2)
              else 0) +
              (if IsNonDegenG (frontSlice u.1 i.succ ∘ (Fin.last (i.1 + 1)).succAbove) then
                Finsupp.single (perm2Bit (frontSlice u.1 i.succ ((Fin.last (i.1 + 1)).succAbove 0))) (1 : ZMod 2)
              else 0) := by
            have hadd := congrArg (· + (if IsNonDegenG (frontSlice u.1 i.succ ∘ (Fin.last (i.1 + 1)).succAbove) then
              Finsupp.single (perm2Bit (frontSlice u.1 i.succ ((Fin.last (i.1 + 1)).succAbove 0))) (1 : ZMod 2) else 0)) hfull
            dsimp only at hadd
            rw [add_assoc, zmod2_add_self, add_zero] at hadd
            exact hadd
          rw [hcast_eq, map_add]
          have hlast_slice : frontSlice u.1 i.succ ∘ (Fin.last (i.1 + 1)).succAbove = frontSlice u.1 i.castSucc := by
            funext k; simp only [frontSlice, Function.comp, Fin.succAbove_last]; rfl
          have hf0 : frontSlice u.1 i.succ 0 = (u.1 0).1 := rfl
          have hfl0 : frontSlice u.1 i.succ ((Fin.last (i.1 + 1)).succAbove 0) = (u.1 0).1 := by
            rw [Fin.succAbove_last]; rfl
          rw [hlast_slice, hf0, hfl0]
          congr 1
          · by_cases hf : IsNonDegenG (frontSlice u.1 i.succ)
            · rw [if_pos hf, if_pos ⟨hf, hback⟩, map_add]; simp only [lift1, Finsupp.linearCombination_single, one_smul]
            · rw [if_neg hf, if_neg (fun h => hf h.1), map_zero]
          · dsimp only [cross]
            by_cases hf : IsNonDegenG (frontSlice u.1 i.castSucc)
            · rw [if_pos hf, if_pos ⟨hf, hback⟩]; simp only [lift1, Finsupp.linearCombination_single, one_smul]
            · rw [if_neg hf, if_neg (fun h => hf h.1), map_zero]
        · -- `¬ IsNonDegenG (backSlice u.1 i.succ)`: everything is 0!
          dsimp only [cross]
          rw [if_neg (fun h => hback h.2), if_neg (fun h => hback h.2), add_zero]
          apply Finset.sum_eq_zero; intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          unfold awV4Term; rw [if_neg]
          intro ⟨_, hb⟩; apply hback
          have hback_eq : backSlice (u.1 ∘ j.succAbove) i = bs ∘ (0 : Fin (d - i.1 + 2)).succAbove := by
            funext k; simp only [backSlice, bs, Function.comp, Fin.succAbove_zero, Fin.val_succ]
            have hs : j.succAbove ⟨i.1 + k.1, by omega⟩ = ⟨i.1 + (k.1 + 1), by omega⟩ := by
              rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val]; omega)]
              ext; simp; omega
            rw [hs]
          rw [hback_eq] at hb
          exact hbs_succ.mpr hb
      -- Back half: `i.1 < j.1`
      have hback_half :
          (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 2) => i.1 < j.1),
            awV4Term d (u.1 ∘ j.succAbove) i) =
          (if IsNonDegenG (frontSlice u.1 i.castSucc) ∧ IsNonDegenG (backSlice u.1 i.castSucc) then
            Finsupp.single (i, perm2Bit (u.1 0).1, perm2Bit (u.1 i.castSucc).2) (1 : ZMod 2) +
            Finsupp.single (i, perm2Bit (u.1 0).1, !(perm2Bit (u.1 i.castSucc).2)) (1 : ZMod 2)
          else 0) + cross := by
        let lift2 : (Bool →₀ ZMod 2) →ₗ[ZMod 2] E2Tensor2 d :=
          Finsupp.linearCombination (ZMod 2) fun b =>
            Finsupp.single (i, perm2Bit (u.1 0).1, b) (1 : ZMod 2)
        by_cases hfront : IsNonDegenG (frontSlice u.1 i.castSucc)
        · have hsum_eq :
              (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 2) => i.1 < j.1),
                awV4Term d (u.1 ∘ j.succAbove) i) =
              lift2 (∑ m : Fin (d - i.1 + 1),
                if IsNonDegenG (bs ∘ m.succ.succAbove) then
                  Finsupp.single (perm2Bit (bs (m.succ.succAbove 0))) (1 : ZMod 2)
                else 0) := by
            rw [map_sum]
            refine Finset.sum_bij (fun j hj => ⟨j.1 - i.1 - 1, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a ha b hb h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
              dsimp only at h
              have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
            · intro m _
              refine ⟨⟨i.1 + m.1 + 1, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, by ext; simp; omega⟩
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              unfold awV4Term
              have hfront_eq : frontSlice (u.1 ∘ j.succAbove) i = frontSlice u.1 i.castSucc := by
                funext k; simp only [frontSlice, Function.comp]
                have hs : j.succAbove ⟨k.1, by omega⟩ = ⟨k.1, by omega⟩ := by
                  rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_iff_val_lt_val]; omega)]; rfl
                rw [hs]
              have hback_eq : backSlice (u.1 ∘ j.succAbove) i =
                  bs ∘ (⟨j.1 - i.1 - 1, by omega⟩ : Fin (d - i.1 + 1)).succ.succAbove := by
                funext k; simp only [backSlice, bs, Function.comp]
                by_cases hkj : i.1 + k.1 < j.1
                · have h1 : j.succAbove ⟨i.1 + k.1, by omega⟩ = ⟨i.1 + k.1, by omega⟩ := by
                    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_iff_val_lt_val]; omega)]; rfl
                  have h2 : (⟨j.1 - i.1 - 1, by omega⟩ : Fin (d - i.1 + 1)).succ.succAbove k = ⟨k.1, by omega⟩ := by
                    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_iff_val_lt_val]; omega)]; rfl
                  rw [h1, h2]
                · have h1 : j.succAbove ⟨i.1 + k.1, by omega⟩ = ⟨i.1 + k.1 + 1, by omega⟩ := by
                    rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val]; omega)]; rfl
                  have h2 : (⟨j.1 - i.1 - 1, by omega⟩ : Fin (d - i.1 + 1)).succ.succAbove k = ⟨k.1 + 1, by omega⟩ := by
                    rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val]; omega)]; rfl
                  rw [h1, h2]
                  apply congrArg (fun x => (u.1 x).2)
                  exact Fin.ext (by dsimp only; omega)
              have hu_0 : (u.1 ∘ j.succAbove) 0 = u.1 0 := by
                simp only [Function.comp]
                rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_iff_val_lt_val]; omega)]; rfl
              have hu_i : ((u.1 ∘ j.succAbove) i).2 =
                  bs ((⟨j.1 - i.1 - 1, by omega⟩ : Fin (d - i.1 + 1)).succ.succAbove 0) :=
                congrFun hback_eq 0
              rw [hfront_eq, hback_eq, hu_0, hu_i]
              by_cases hbn : IsNonDegenG (bs ∘ (⟨j.1 - i.1 - 1, by omega⟩ : Fin (d - i.1 + 1)).succ.succAbove)
              · rw [if_pos ⟨hfront, hbn⟩, if_pos hbn]; simp only [lift2, Finsupp.linearCombination_single, one_smul]
              · rw [if_neg (fun h => hbn h.2), if_neg hbn, map_zero]
          rw [hsum_eq]
          have hfull := perm2_seq_diff_sum (d - i.1) bs
          rw [Fin.sum_univ_succ] at hfull
          have hsucc_eq :
              (∑ m : Fin (d - i.1 + 1),
                if IsNonDegenG (bs ∘ m.succ.succAbove) then
                  Finsupp.single (perm2Bit (bs (m.succ.succAbove 0))) (1 : ZMod 2)
                else 0) =
              (if IsNonDegenG bs then
                Finsupp.single (perm2Bit (bs 0)) (1 : ZMod 2) +
                Finsupp.single (!(perm2Bit (bs 0))) (1 : ZMod 2)
              else 0) +
              (if IsNonDegenG (bs ∘ (0 : Fin (d - i.1 + 2)).succAbove) then
                Finsupp.single (perm2Bit (bs ((0 : Fin (d - i.1 + 2)).succAbove 0))) (1 : ZMod 2)
              else 0) := by
            have hadd := congrArg (· + (if IsNonDegenG (bs ∘ (0 : Fin (d - i.1 + 2)).succAbove) then
              Finsupp.single (perm2Bit (bs ((0 : Fin (d - i.1 + 2)).succAbove 0))) (1 : ZMod 2) else 0)) hfull
            dsimp only at hadd
            rw [add_comm (if IsNonDegenG (bs ∘ (0 : Fin (d - i.1 + 2)).succAbove) then _ else _),
              add_assoc, zmod2_add_self, add_zero] at hadd
            exact hadd
          rw [hsucc_eq, map_add]
          have hb0 : bs 0 = (u.1 i.castSucc).2 := by
            simp only [bs, Fin.val_zero, add_zero]; rfl
          have hb0' : bs ((0 : Fin (d - i.1 + 2)).succAbove 0) = (u.1 i.succ).2 := by
            rw [Fin.succAbove_zero]; simp only [bs]; rfl
          rw [hb0, hb0']
          congr 1
          · by_cases hb : IsNonDegenG bs
            · rw [if_pos hb, if_pos ⟨hfront, hbs_cast.mpr hb⟩, map_add]; simp only [lift2, Finsupp.linearCombination_single, one_smul]
            · rw [if_neg hb, if_neg (fun h => hb (hbs_cast.mp h.2)), map_zero]
          · dsimp only [cross]
            by_cases hb : IsNonDegenG (bs ∘ (0 : Fin (d - i.1 + 2)).succAbove)
            · rw [if_pos hb, if_pos ⟨hfront, hbs_succ.mpr hb⟩]; simp only [lift2, Finsupp.linearCombination_single, one_smul]
            · rw [if_neg hb, if_neg (fun h => hb (hbs_succ.mp h.2)), map_zero]
        · dsimp only [cross]
          rw [if_neg (fun h => hfront h.1), if_neg (fun h => hfront h.1), add_zero]
          apply Finset.sum_eq_zero; intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          unfold awV4Term; rw [if_neg]
          intro ⟨hf, _⟩; apply hfront
          have hfront_eq : frontSlice (u.1 ∘ j.succAbove) i = frontSlice u.1 i.castSucc := by
            funext k; simp only [frontSlice, Function.comp]
            have hs : j.succAbove ⟨k.1, by omega⟩ = ⟨k.1, by omega⟩ := by
              rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_iff_val_lt_val]; omega)]; rfl
            rw [hs]
          rwa [← hfront_eq]
      rw [hfront_half, hback_half]
      -- Cancel `cross + cross = 0` mod 2
      have hcancel : ∀ (A B C : E2Tensor2 d), (A + C) + (B + C) = A + B := fun A B C => by
        rw [add_assoc, ← add_assoc C, add_comm C B, add_assoc, zmod2_add_self, add_zero]
      exact hcancel _ _ cross
    simp_rw [hsplit_i]
    rw [Finset.sum_add_distrib]
    -- Now match the LHS `∑ k : Fin (d + 2), e2Tensor2Diff d (awV4Term (d + 1) u.1 k)`!
    have hlhs_expand :
        (∑ k : Fin (d + 2), e2Tensor2Diff d (awV4Term (d + 1) u.1 k)) =
        (∑ k : Fin (d + 2),
          if hk : 0 < k.1 then
            if IsNonDegenG (frontSlice u.1 k) ∧ IsNonDegenG (backSlice u.1 k) then
              Finsupp.single (⟨k.1 - 1, by omega⟩, perm2Bit (u.1 0).1, perm2Bit (u.1 k).2) (1 : ZMod 2) +
              Finsupp.single (⟨k.1 - 1, by omega⟩, !(perm2Bit (u.1 0).1), perm2Bit (u.1 k).2) (1 : ZMod 2)
            else 0
          else 0) +
        (∑ k : Fin (d + 2),
          if hk : k.1 < d + 1 then
            if IsNonDegenG (frontSlice u.1 k) ∧ IsNonDegenG (backSlice u.1 k) then
              Finsupp.single (⟨k.1, by omega⟩, perm2Bit (u.1 0).1, perm2Bit (u.1 k).2) (1 : ZMod 2) +
              Finsupp.single (⟨k.1, by omega⟩, perm2Bit (u.1 0).1, !(perm2Bit (u.1 k).2)) (1 : ZMod 2)
            else 0
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold awV4Term
      by_cases hnd : IsNonDegenG (frontSlice u.1 k) ∧ IsNonDegenG (backSlice u.1 k)
      · rw [if_pos hnd, e2Tensor2Diff_single]
        congr 1
        · by_cases hk : 0 < k.1 <;> simp [hk, hnd]
        · by_cases hk : k.1 < d + 1 <;> simp [hk, hnd]
      · rw [if_neg hnd, map_zero]
        by_cases h1 : 0 < k.1 <;> by_cases h2 : k.1 < d + 1 <;> simp [h1, h2, hnd]
    rw [hlhs_expand]
    congr 1
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : 0 < i.succ.1 := Nat.succ_pos _
      rw [dif_pos hi]
      rfl
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i.castSucc.1 < d + 1 := i.isLt
      rw [dif_pos hi]
      rfl

/-- `awV4` is a left inverse to `ezV4Tuple` on `e2Tuple`s:
`awV4 (r + s) (ezV4Tuple r s (e2Tuple r b₁) (e2Tuple s b₂)) = e2T2 r s b₁ b₂`. -/
theorem awV4_ezV4 (r s : ℕ) (b₁ b₂ : Bool) :
    awV4 (r + s) (ezV4Tuple r s (e2Tuple r b₁) (e2Tuple s b₂)) = e2T2 r s b₁ b₂ := by
  unfold ezV4Tuple
  rw [map_sum]
  -- Define the unique shuffle `π₀` with `false` on `0..r-1` and `true` on `r..r+s-1`.
  let π₀ : Fin (r + s) → Bool := fun k => decide (r ≤ k.1)
  have hπ₀ : IsShuffle2 r s π₀ := by
    unfold IsShuffle2
    constructor
    · have h1 : (Finset.univ.filter (fun k : Fin (r + s) => π₀ k = false)).card =
          (Finset.range r).card := by
        refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and, π₀, decide_eq_false_iff_not, not_le] at hk
          exact Finset.mem_range.mpr hk
        · intro a _ b _ h; exact Fin.ext h
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, π₀, decide_eq_false_iff_not]; omega, rfl⟩
      rw [h1, Finset.card_range]
    · have h2 : (Finset.univ.filter (fun k : Fin (r + s) => π₀ k = true)).card =
          (Finset.range s).card := by
        refine Finset.card_bij (fun k _ => k.1 - r) ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and, π₀, decide_eq_true_eq] at hk
          exact Finset.mem_range.mpr (by dsimp only; omega)
        · intro a ha b hb h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, π₀, decide_eq_true_eq] at ha hb
          dsimp only at h
          exact Fin.ext (by omega)
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨⟨r + m, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, π₀, decide_eq_true_eq]; omega, by dsimp only; omega⟩
      rw [h2, Finset.card_range]
  -- For any shuffle `π` and cut `i`, `frontSlice` is non-degen iff `∀ k < i, π k = false`,
  -- and `backSlice` is non-degen iff `∀ k ≥ i, π k = true`!
  -- Together with `IsShuffle2 r s π`, this holds iff `π = π₀` and `i = ⟨r, _⟩`.
  have hfront_iff : ∀ (π : Fin (r + s) → Bool) (hπ : IsShuffle2 r s π) (i : Fin (r + s + 1)),
      IsNonDegenG (frontSlice (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ).1 i) ↔
      ∀ k : Fin (r + s), k.1 < i.1 → π k = false := by
    intro π hπ i
    constructor
    · intro hnd k hk
      by_contra hne
      have hT : π k = true := by cases h : π k <;> simp_all
      apply hnd ⟨k.1, hk⟩
      simp only [frontSlice, shuffle2Tuple]
      have hidx : shuffle2Idx π false ⟨k.1 + 1, by omega⟩ = shuffle2Idx π false ⟨k.1, by omega⟩ := by
        have h := shuffle2Idx_succ_ne π false k (by rw [hT]; decide)
        exact h
      apply congrArg (e2Tuple r b₁).1; exact Fin.ext hidx.symm
    · intro hall k heq
      simp only [frontSlice, shuffle2Tuple] at heq
      have hF : π ⟨k.1, by omega⟩ = false := hall ⟨k.1, by omega⟩ k.isLt
      have hidx : shuffle2Idx π false ⟨k.1 + 1, by omega⟩ = shuffle2Idx π false ⟨k.1, by omega⟩ + 1 := by
        have h := shuffle2Idx_succ_eq π ⟨k.1, by omega⟩
        rw [hF] at h; exact h
      simp only [e2Tuple_apply, Fin.coe_castSucc, Fin.val_succ] at heq
      dsimp only at heq
      simp only [hidx, Nat.even_add_one] at heq
      have hbit := congrArg perm2Bit heq
      rw [perm2Bit_perm2OfBool, perm2Bit_perm2OfBool] at hbit
      cases b₁ <;> by_cases he : Even (shuffle2Idx π false ⟨k.1, by omega⟩) <;> simp_all
  have hback_iff : ∀ (π : Fin (r + s) → Bool) (hπ : IsShuffle2 r s π) (i : Fin (r + s + 1)),
      IsNonDegenG (backSlice (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π hπ).1 i) ↔
      ∀ k : Fin (r + s), i.1 ≤ k.1 → π k = true := by
    intro π hπ i
    constructor
    · intro hnd k hk
      by_contra hne
      have hF : π k = false := by cases h : π k <;> simp_all
      apply hnd ⟨k.1 - i.1, by omega⟩
      simp only [backSlice, shuffle2Tuple]
      have hidx : shuffle2Idx π true ⟨i.1 + (k.1 - i.1 + 1), by omega⟩ =
          shuffle2Idx π true ⟨i.1 + (k.1 - i.1), by omega⟩ := by
        have h := shuffle2Idx_succ_ne π true k (by rw [hF]; decide)
        have h1 : k.succ = ⟨i.1 + (k.1 - i.1 + 1), by omega⟩ := Fin.ext (by simp; omega)
        have h2 : k.castSucc = ⟨i.1 + (k.1 - i.1), by omega⟩ := Fin.ext (by simp; omega)
        rwa [h1, h2] at h
      apply congrArg (e2Tuple s b₂).1; exact Fin.ext hidx.symm
    · intro hall k heq
      simp only [backSlice, shuffle2Tuple] at heq
      have hT : π ⟨i.1 + k.1, by omega⟩ = true := hall ⟨i.1 + k.1, by omega⟩ (by dsimp only; omega)
      have hidx : shuffle2Idx π true ⟨i.1 + (k.1 + 1), by omega⟩ =
          shuffle2Idx π true ⟨i.1 + k.1, by omega⟩ + 1 := by
        have h := shuffle2Idx_succ_eq π ⟨i.1 + k.1, by omega⟩
        rw [hT] at h
        have h1 : (⟨i.1 + k.1, by omega⟩ : Fin (r + s)).succ = ⟨i.1 + (k.1 + 1), by omega⟩ :=
          Fin.ext (by simp; omega)
        have h2 : (⟨i.1 + k.1, by omega⟩ : Fin (r + s)).castSucc = ⟨i.1 + k.1, by omega⟩ :=
          Fin.ext rfl
        rwa [h1, h2] at h
      simp only [e2Tuple_apply, Fin.coe_castSucc, Fin.val_succ] at heq
      dsimp only at heq
      simp only [hidx, Nat.even_add_one] at heq
      have hbit := congrArg perm2Bit heq
      rw [perm2Bit_perm2OfBool, perm2Bit_perm2OfBool] at hbit
      cases b₂ <;> by_cases he : Even (shuffle2Idx π true ⟨i.1 + k.1, by omega⟩) <;> simp_all
  -- Collapse the outer sum to `π = π₀`
  rw [Finset.sum_eq_single π₀]
  · rw [dif_pos hπ₀, awV4_single]
    rw [Finset.sum_eq_single (⟨r, by omega⟩ : Fin (r + s + 1))]
    · unfold awV4Term
      have hf : IsNonDegenG (frontSlice (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π₀ hπ₀).1 ⟨r, by omega⟩) :=
        (hfront_iff π₀ hπ₀ ⟨r, by omega⟩).mpr fun k hk => by dsimp only at hk; simp [π₀]; omega
      have hb : IsNonDegenG (backSlice (shuffle2Tuple r s (e2Tuple r b₁) (e2Tuple s b₂) π₀ hπ₀).1 ⟨r, by omega⟩) :=
        (hback_iff π₀ hπ₀ ⟨r, by omega⟩).mpr fun k hk => by dsimp only at hk; simp [π₀]; exact hk
      rw [if_pos ⟨hf, hb⟩]
      unfold e2T2
      congr 1
      simp only [shuffle2Tuple, shuffle2Idx_zero, e2Tuple_apply]
      dsimp only
      have hidxT0 : shuffle2Idx π₀ true ⟨r, by omega⟩ = 0 := by
        unfold shuffle2Idx
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _; simp [π₀]
      rw [hidxT0]
      simp [Even.zero, perm2Bit_perm2OfBool]
    · intro i _ hne
      unfold awV4Term; rw [if_neg]
      intro ⟨hf, hb⟩
      have hf' := (hfront_iff π₀ hπ₀ i).mp hf
      have hb' := (hback_iff π₀ hπ₀ i).mp hb
      have hi : i.1 ≠ r := fun h => hne (Fin.ext h)
      by_cases hlt : i.1 < r
      · have := hb' ⟨i.1, by omega⟩ (le_refl _)
        simp [π₀] at this; omega
      · have := hf' ⟨r, by omega⟩ (by dsimp only; omega)
        simp [π₀] at this
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro π _ hne
    by_cases hπ : IsShuffle2 r s π
    · rw [dif_pos hπ, awV4_single]
      apply Finset.sum_eq_zero; intro i _
      unfold awV4Term; rw [if_neg]
      intro ⟨hf, hb⟩
      have hf' := (hfront_iff π hπ i).mp hf
      have hb' := (hback_iff π hπ i).mp hb
      -- `π` has `false` on `< i` and `true` on `≥ i`, so `i.1 = r` and `π = π₀`!
      have hir : i.1 = r := by
        have hcard : (Finset.univ.filter (fun k : Fin (r + s) => π k = false)).card = i.1 := by
          have hset : (Finset.univ.filter (fun k : Fin (r + s) => π k = false)).card =
              (Finset.range i.1).card := by
            refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
            · intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              rw [Finset.mem_range]
              by_contra hge; push_neg at hge
              have := hb' k hge; rw [hk] at this; cases this
            · intro a _ b _ h; exact Fin.ext h
            · intro m hm; rw [Finset.mem_range] at hm
              exact ⟨⟨m, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hf' ⟨m, by omega⟩ hm, rfl⟩
          rw [hset, Finset.card_range]
        rw [hπ.1] at hcard; exact hcard.symm
      apply hne
      funext k
      by_cases hkr : k.1 < r
      · rw [hf' k (by omega)]; simp [π₀]; omega
      · rw [hb' k (by omega)]; simp [π₀]; omega
    · rw [dif_neg hπ, map_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end HopfInvariantOne.Impl.SteenrodSquares.Adem
