import HopfInvariantOne.Impl.SteenrodSquares.Adem.TensorMaps

/-!
# 3-Way Eilenberg–Zilber Map `ez3 : E2Tensor3 → NormBarE 4` and BMM Corollary 3.2

This module constructs the `V₄`-equivariant chain map `ez3 : E2Tensor3 d →ₗ[ZMod 2] NormBarE 4 d`
wrapping `barComp22`, proves:
- `ez3_equivariant` (via `D₈` actions `barComp22_action_a/b/c`),
- `ez3_aug` (degree-0 augmentation = 1 on every basis element),
- `ez3_diff` (`barComp22_diff`, boundary of 3-way shuffles),
- BMM Corollary 3.2 coinvariant boundary lemmas:
  `barComp22_flip_b1_coinv`, `barComp22_flip_b2_coinv`, `barComp22_flip_b0_coinv`,
  `barComp22_drop_bits_coinv`, and `barComp22_swap_coinv`.
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Adem

open HopfInvariantOne.Impl.SteenrodSquares

/-! ### Part 0: Helper Lemmas on `e2Tuple`, `barE4Cast`, and `shuffleIdx` -/

lemma permActTuple_e2Tuple (σ : Equiv.Perm (Fin 2)) (d : ℕ) (b : Bool) :
    permActTuple σ (e2Tuple d b) = e2Tuple d (xor b (perm2Bit σ)) := by
  apply Subtype.ext; funext i
  simp only [permActTuple, e2Tuple_apply]
  apply perm2Bit_injective_aux
  · rw [perm2Bit_mul, perm2Bit_perm2OfBool, perm2Bit_perm2OfBool]
    cases b <;> cases perm2Bit σ <;> cases decide (¬ Even i.1) <;> rfl
where
  perm2Bit_injective_aux {x y : Equiv.Perm (Fin 2)} (h : perm2Bit x = perm2Bit y) : x = y := by
    rw [← perm2OfBool_perm2Bit x, ← perm2OfBool_perm2Bit y, h]

lemma tildeX_eq_e2Tuple (d : ℕ) : tildeX d = e2Tuple d false := by
  apply Subtype.ext; funext i
  simp [e2Tuple, permActTuple, perm2OfBool]

private lemma barE4Cast_single_gcast {d₁ d₂ : ℕ} (h : d₁ = d₂) (t : NormBarTuple 4 d₁) :
    barE4Cast h (Finsupp.single t (1 : ZMod 2)) =
      Finsupp.single (barTupleGCast h t) (1 : ZMod 2) := by
  subst h; rfl

lemma barE4Cast_isCoinvariantBoundary {d₁ d₂ : ℕ} (h : d₁ = d₂) {x : NormBarE 4 d₁}
    (hx : IsCoinvariantBoundary x) : IsCoinvariantBoundary (barE4Cast h x) := by
  subst h; simpa only [barE4Cast_rfl] using hx

lemma shuffleIdx_zero {n : ℕ} (π : Fin n → Fin 3) (c : Fin 3) :
    shuffleIdx π c 0 = 0 := by
  unfold shuffleIdx
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _; simp only [Fin.val_zero, Nat.not_lt_zero, false_and, not_false_eq_true]

private lemma shuffleIdx_step2 {N : ℕ} (π : Fin N → Fin 3) (c : Fin 3)
    (k : ℕ) (hk0 : 0 < k) (hkl : k < N)
    (hsame : π ⟨k - 1, by omega⟩ = π ⟨k, by omega⟩) :
    shuffleIdx π c ⟨k + 1, by omega⟩ =
      shuffleIdx π c ⟨k - 1, by omega⟩ + (if π ⟨k, by omega⟩ = c then 2 else 0) := by
  unfold shuffleIdx
  by_cases hc : π ⟨k, by omega⟩ = c
  · rw [if_pos hc]
    have hc' : π ⟨k - 1, by omega⟩ = c := hsame.trans hc
    have hset : Finset.univ.filter (fun j : Fin N => j.1 < k + 1 ∧ π j = c) =
        insert (⟨k, hkl⟩ : Fin N) (insert (⟨k - 1, by omega⟩ : Fin N)
          (Finset.univ.filter (fun j : Fin N => j.1 < k - 1 ∧ π j = c))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨hlt, hjc⟩
        by_cases h1 : j.1 = k
        · exact Or.inl (Fin.ext h1)
        · by_cases h2 : j.1 = k - 1
          · exact Or.inr (Or.inl (Fin.ext h2))
          · exact Or.inr (Or.inr ⟨by omega, hjc⟩)
      · rintro (rfl | rfl | ⟨hlt, hjc⟩)
        · exact ⟨by dsimp only; omega, hc⟩
        · exact ⟨by dsimp only; omega, hc'⟩
        · exact ⟨by omega, hjc⟩
    have hnot2 : (⟨k - 1, by omega⟩ : Fin N) ∉
        Finset.univ.filter (fun j : Fin N => j.1 < k - 1 ∧ π j = c) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, false_and, not_false_eq_true]
    have hnot1 : (⟨k, hkl⟩ : Fin N) ∉ insert (⟨k - 1, by omega⟩ : Fin N)
        (Finset.univ.filter (fun j : Fin N => j.1 < k - 1 ∧ π j = c)) := by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      omega
    rw [hset, Finset.card_insert_of_not_mem hnot1, Finset.card_insert_of_not_mem hnot2]
  · rw [if_neg hc, add_zero]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hlt, hjc⟩
      refine ⟨?_, hjc⟩
      have h1 : j.1 ≠ k := fun heq => hc (by have hj : j = ⟨k, hkl⟩ := Fin.ext heq; rw [← hj]; exact hjc)
      have h2 : j.1 ≠ k - 1 := fun heq => hc (hsame.symm.trans (by have hj : j = ⟨k - 1, by omega⟩ := Fin.ext heq; rw [← hj]; exact hjc))
      omega
    · intro ⟨hlt, hjc⟩; exact ⟨by omega, hjc⟩

/-! ### Part 1: `D₈` Actions on `barComp22` and `ez3` -/

lemma barComp22_action_b (r s u : ℕ) (b₀ b₁ b₂ : Bool) :
    normBarAction 4 (r + s + u) (operadMul22 1 perm2Swap 1)
      (barComp22 r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂)) =
      barComp22 r s u (e2Tuple r b₀) (e2Tuple s (!b₁)) (e2Tuple u b₂) := by
  unfold barComp22
  rw [map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hπ : IsShuffle3 r s u π
  · rw [dif_pos hπ, dif_pos hπ, normBarAction_single]
    congr 1; apply Subtype.ext; funext m
    simp only [permActTuple, shuffleTuple, operadMul22_act_b]
    have hact : ∀ k, perm2Swap * (e2Tuple s b₁).1 k = (e2Tuple s (!b₁)).1 k := fun k => by
      have := congrArg (fun t : NormBarTuple 2 s => t.1 k) (permActTuple_e2Tuple perm2Swap s b₁)
      simpa only [permActTuple, perm2Bit_swap, Bool.xor_true] using this
    rw [hact]
  · rw [dif_neg hπ, dif_neg hπ, map_zero]

lemma barComp22_action_c (r s u : ℕ) (b₀ b₁ b₂ : Bool) :
    normBarAction 4 (r + s + u) (operadMul22 1 1 perm2Swap)
      (barComp22 r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂)) =
      barComp22 r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u (!b₂)) := by
  unfold barComp22
  rw [map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hπ : IsShuffle3 r s u π
  · rw [dif_pos hπ, dif_pos hπ, normBarAction_single]
    congr 1; apply Subtype.ext; funext m
    simp only [permActTuple, shuffleTuple, operadMul22_act_c]
    have hact : ∀ k, perm2Swap * (e2Tuple u b₂).1 k = (e2Tuple u (!b₂)).1 k := fun k => by
      have := congrArg (fun t : NormBarTuple 2 u => t.1 k) (permActTuple_e2Tuple perm2Swap u b₂)
      simpa only [permActTuple, perm2Bit_swap, Bool.xor_true] using this
    rw [hact]
  · rw [dif_neg hπ, dif_neg hπ, map_zero]

lemma barComp22_action_a (r s u : ℕ) (b₀ b₁ b₂ : Bool) :
    normBarAction 4 (r + s + u) (operadMul22 perm2Swap 1 1)
      (barComp22 r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂)) =
      barE4Cast (by omega : r + u + s = r + s + u)
        (barComp22 r u s (e2Tuple r (!b₀)) (e2Tuple u b₂) (e2Tuple s b₁)) := by
  unfold barComp22
  rw [map_sum, map_sum]
  let swap12_3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hcast_len : r + s + u = r + u + s := by omega
  let e : (Fin (r + u + s) → Fin 3) ≃ (Fin (r + s + u) → Fin 3) :=
    (Equiv.arrowCongr (finCongr hcast_len.symm) (Equiv.refl (Fin 3))).trans
      (Equiv.arrowCongr (Equiv.refl _) swap12_3)
  have he_apply : ∀ (π : Fin (r + u + s) → Fin 3) (k : Fin (r + s + u)),
      e π k = swap12_3 (π (finCongr hcast_len k)) := fun _ _ => rfl
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hshuf : IsShuffle3 r s u (e π) ↔ IsShuffle3 r u s π := by
    unfold IsShuffle3
    have hcard : ∀ c : Fin 3,
        (Finset.univ.filter (fun k : Fin (r + s + u) => e π k = c)).card =
        (Finset.univ.filter (fun k : Fin (r + u + s) => π k = swap12_3 c)).card := by
      intro c
      refine Finset.card_bij (fun k _ => finCongr hcast_len k) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, he_apply] at hk ⊢
        rw [← hk]; simp [swap12_3]
      · intro a _ b _ h; exact (finCongr hcast_len).injective h
      · intro k hk
        refine ⟨finCongr hcast_len.symm k, ?_, by ext; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, he_apply] at hk ⊢
        have hkk : finCongr hcast_len (finCongr hcast_len.symm k) = k := by ext; simp
        rw [hkk, hk]; simp [swap12_3]
    rw [hcard 0, hcard 1, hcard 2]
    have h0 : swap12_3 0 = 0 := by decide
    have h1 : swap12_3 1 = 2 := by decide
    have h2 : swap12_3 2 = 1 := by decide
    rw [h0, h1, h2]
    tauto
  by_cases hπ : IsShuffle3 r u s π
  · rw [dif_pos (hshuf.mpr hπ), dif_pos hπ, normBarAction_single, barE4Cast_single_gcast]
    congr 1; apply Subtype.ext; funext m
    simp only [permActTuple, barTupleGCast, shuffleTuple, operadMul22_act_a]
    have hact : ∀ k, perm2Swap * (e2Tuple r b₀).1 k = (e2Tuple r (!b₀)).1 k := fun k => by
      have := congrArg (fun t : NormBarTuple 2 r => t.1 k) (permActTuple_e2Tuple perm2Swap r b₀)
      simpa only [permActTuple, perm2Bit_swap, Bool.xor_true] using this
    rw [hact]
    have hidx : ∀ c : Fin 3,
        shuffleIdx (e π) c m = shuffleIdx π (swap12_3 c) ⟨m.1, by omega⟩ := by
      intro c; unfold shuffleIdx
      refine Finset.card_bij (fun k _ => finCongr hcast_len k) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, he_apply] at hk ⊢
        refine ⟨hk.1, ?_⟩
        rw [← hk.2]; simp [swap12_3]
      · intro a _ b _ h; exact (finCongr hcast_len).injective h
      · intro k hk
        refine ⟨finCongr hcast_len.symm k, ?_, by ext; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, he_apply] at hk ⊢
        refine ⟨hk.1, ?_⟩
        have hkk : finCongr hcast_len (finCongr hcast_len.symm k) = k := by ext; simp
        rw [hkk, hk.2]; simp [swap12_3]
    have h0 := hidx 0; have h1 := hidx 1; have h2 := hidx 2
    have hs0 : swap12_3 0 = 0 := by decide
    have hs1 : swap12_3 1 = 2 := by decide
    have hs2 : swap12_3 2 = 1 := by decide
    rw [hs0] at h0; rw [hs1] at h1; rw [hs2] at h2
    congr 1
    · apply congrArg (e2Tuple r (!b₀)).1; exact Fin.ext h0
    · apply congrArg (e2Tuple u b₂).1; exact Fin.ext h2
    · apply congrArg (e2Tuple s b₁).1; exact Fin.ext h1
  · rw [dif_neg (fun h => hπ (hshuf.mp h)), dif_neg hπ, map_zero, map_zero]

/-- 3-way Eilenberg–Zilber map `ez3 : E2Tensor3 d →ₗ[ZMod 2] NormBarE 4 d`. -/
noncomputable def ez3 (d : ℕ) : E2Tensor3 d →ₗ[ZMod 2] NormBarE 4 d :=
  Finsupp.linearCombination (ZMod 2) fun t =>
    let r := t.1.1.1
    let s := t.1.2.1.1
    let u := d - r - s
    barE4Cast (by have := t.2; omega : r + s + u = d)
      (barComp22 r s u (e2Tuple r t.1.2.2.1) (e2Tuple s t.1.2.2.2.1) (e2Tuple u t.1.2.2.2.2))

lemma ez3_single (d : ℕ) (t : E2Basis3 d) :
    ez3 d (Finsupp.single t 1) =
      barE4Cast (by have := t.2; omega : t.1.1.1 + t.1.2.1.1 + (d - t.1.1.1 - t.1.2.1.1) = d)
        (barComp22 t.1.1.1 t.1.2.1.1 (d - t.1.1.1 - t.1.2.1.1)
          (e2Tuple t.1.1.1 t.1.2.2.1)
          (e2Tuple t.1.2.1.1 t.1.2.2.2.1)
          (e2Tuple (d - t.1.1.1 - t.1.2.1.1) t.1.2.2.2.2)) := by
  simp only [ez3, Finsupp.linearCombination_single, one_smul]

private lemma barE4Cast_barComp22_congr_u {d r s u₁ u₂ : ℕ} (hu : u₁ = u₂)
    (h₁ : r + s + u₁ = d) (h₂ : r + s + u₂ = d) (b₀ b₁ b₂ : Bool) :
    barE4Cast h₁ (barComp22 r s u₁ (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u₁ b₂)) =
      barE4Cast h₂ (barComp22 r s u₂ (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u₂ b₂)) := by
  subst hu; rfl

lemma ez3_e2T3 (r s u : ℕ) (b₀ b₁ b₂ : Bool) :
    ez3 (r + s + u) (e2T3 r s u b₀ b₁ b₂) =
      barComp22 r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) := by
  unfold e2T3
  rw [ez3_single]
  have hu : r + s + u - r - s = u := by omega
  rw [barE4Cast_barComp22_congr_u hu _ rfl b₀ b₁ b₂, barE4Cast_rfl]

/-- `ez3` is `V₄`-equivariant (with respect to `v4MulHom : V₄ → Σ₄`). -/
theorem ez3_equivariant (d : ℕ) (g : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2))
    (x : E2Tensor3 d) :
    normBarAction 4 d (v4MulHom g) (ez3 d x) = ez3 d (e2Tensor3Action d g x) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [map_add, ha, hb]
  | hsingle t c =>
    have hsc : Finsupp.single t c = c • Finsupp.single t (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [ez3_single, e2Tensor3Action_single]
    rcases t with ⟨⟨⟨r, hr⟩, ⟨s, hs⟩, b₀, b₁, b₂⟩, hle⟩
    dsimp only at hle ⊢
    have hsum : r + s + (d - r - s) = d := by omega
    rw [← barE4Cast_action hsum]
    have hfactor : v4MulHom g =
        (if perm2Bit g.1 then operadMul22 perm2Swap 1 1 else 1) *
        ((if perm2Bit g.2 then operadMul22 1 perm2Swap 1 else 1) *
         (if perm2Bit g.2 then operadMul22 1 1 perm2Swap else 1)) := by
      change operadMul22 g.1 g.2 g.2 = _
      rw [← perm2OfBool_perm2Bit g.1, ← perm2OfBool_perm2Bit g.2]
      cases perm2Bit g.1 <;> cases perm2Bit g.2 <;> decide
    rw [hfactor, normBarAction_mul, normBarAction_mul]
    cases h1 : perm2Bit g.1 <;> cases h2 : perm2Bit g.2
    · simp only [Bool.false_eq_true, ↓reduceIte, normBarAction_one, Bool.xor_false]
      conv_rhs => rw [ez3_single]
    · simp only [Bool.false_eq_true, ↓reduceIte, normBarAction_one, Bool.xor_true]
      conv_lhs => rw [barComp22_action_c, barComp22_action_b]
      conv_rhs => rw [ez3_single]
    · simp only [↓reduceIte, Bool.false_eq_true, normBarAction_one, Bool.xor_false]
      conv_lhs => rw [barComp22_action_a, barE4Cast_trans]
      conv_rhs => rw [ez3_single]
      have hs_eq : s = d - r - (d - r - s) := by omega
      exact barE4Cast_barComp22_congr_u hs_eq _ _ (!b₀) b₂ b₁
    · simp only [↓reduceIte, Bool.xor_true]
      conv_lhs => rw [barComp22_action_c, barComp22_action_b, barComp22_action_a, barE4Cast_trans]
      conv_rhs => rw [ez3_single]
      have hs_eq : s = d - r - (d - r - s) := by omega
      exact barE4Cast_barComp22_congr_u hs_eq _ _ (!b₀) (!b₂) (!b₁)

/-- `ez3` preserves degree-0 augmentation (`normBarAug4 (ez3 0 (single t 1)) = 1`). -/
theorem ez3_aug (t : E2Basis3 0) :
    normBarAug4 (ez3 0 (Finsupp.single t 1)) = 1 := by
  rw [ez3_single]
  rcases t with ⟨⟨⟨r, hr⟩, ⟨s, hs⟩, b₀, b₁, b₂⟩, hle⟩
  dsimp only at hle ⊢
  have hr0 : r = 0 := by omega
  have hs0 : s = 0 := by omega
  subst hr0; subst hs0
  rw [barE4Cast_rfl]
  unfold barComp22
  rw [map_sum]
  let π₀ : Fin (0 + 0 + (0 - 0 - 0)) → Fin 3 := Fin.elim0
  have hπ₀ : IsShuffle3 0 0 0 π₀ := by
    unfold IsShuffle3; decide
  rw [Finset.sum_eq_single π₀]
  · rw [dif_pos hπ₀]
    simp only [normBarAug4, Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  · intro π _ hne
    exfalso; apply hne; funext k; exact Fin.elim0 k
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Part 2: Boundary of `barComp22` and `ez3_diff` -/

private lemma shuffleIdx_le_card {N : ℕ} (π : Fin N → Fin 3) (c : Fin 3) (m : Fin (N + 1)) :
    shuffleIdx π c m ≤ (Finset.univ.filter (fun k : Fin N => π k = c)).card :=
  Finset.card_le_card fun _ hk => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.2

private lemma e2Tuple_eq_of_add_two (d : ℕ) (b : Bool) (i j : Fin (d + 1))
    (h : j.1 = i.1 + 2 ∨ j.1 = i.1) : (e2Tuple d b).1 i = (e2Tuple d b).1 j := by
  simp only [e2Tuple_apply]
  rcases h with h | h
  · have hev : Even j.1 ↔ Even i.1 := by
      rw [h]; exact ⟨fun ⟨m, hm⟩ => ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ => ⟨m + 1, by omega⟩⟩
    simp only [hev]
  · simp only [h]

private lemma succAbove_pred_castSucc (d : ℕ) (i : Fin (d + 2)) (h0 : 0 < i.1) (hlast : i.1 < d + 1) :
    i.succAbove (⟨i.1 - 1, by omega⟩ : Fin d).castSucc = ⟨i.1 - 1, by omega⟩ := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_iff_val_lt_val, Fin.coe_castSucc]
  split_ifs with h
  · simp
  · exfalso; exact h (by omega)

private lemma succAbove_pred_succ (d : ℕ) (i : Fin (d + 2)) (h0 : 0 < i.1) (hlast : i.1 < d + 1) :
    i.succAbove (⟨i.1 - 1, by omega⟩ : Fin d).succ = ⟨i.1 + 1, by omega⟩ := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_iff_val_lt_val, Fin.coe_castSucc, Fin.val_succ]
  split_ifs with h
  · exfalso; omega
  · simp; omega

private lemma shuffle3_coord_eq {n m : ℕ} (π : Fin n → Fin 3) (c : Fin 3) (b : Bool)
    (hcard : (Finset.univ.filter (fun k => π k = c)).card = m)
    (idx : ℕ) (h0 : 0 < idx) (hlast : idx < n)
    (hsame : π ⟨idx - 1, by omega⟩ = π ⟨idx, by omega⟩) :
    (e2Tuple m b).1 ⟨shuffleIdx π c ⟨idx - 1, by omega⟩,
      Nat.lt_succ_of_le ((shuffleIdx_le_card π c ⟨idx - 1, by omega⟩).trans hcard.le)⟩ =
    (e2Tuple m b).1 ⟨shuffleIdx π c ⟨idx + 1, by omega⟩,
      Nat.lt_succ_of_le ((shuffleIdx_le_card π c ⟨idx + 1, by omega⟩).trans hcard.le)⟩ := by
  have hs := shuffleIdx_step2 π c idx h0 hlast hsame
  apply e2Tuple_eq_of_add_two; dsimp only
  by_cases hc : π ⟨idx, by omega⟩ = c
  · left; rw [hs, if_pos hc]
  · right; rw [hs, if_neg hc, add_zero]

/-- Deleting interior face `i` from `shuffleTuple` is degenerate when `π (i - 1) = π i`. -/
private lemma shuffle3_face_degen_same (r s u d : ℕ) (hd : r + s + u = d + 1)
    (b₀ b₁ b₂ : Bool) (π : Fin (r + s + u) → Fin 3) (hπ : IsShuffle3 r s u π)
    (i : Fin (d + 2)) (h0 : 0 < i.1) (hlast : i.1 < r + s + u)
    (hsame : π ⟨i.1 - 1, by omega⟩ = π ⟨i.1, by omega⟩) :
    ¬ IsNonDegen ((barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ i.succAbove) := by
  intro hnd
  have hne := hnd ⟨i.1 - 1, by omega⟩
  apply hne
  let f := (barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1
  have h1 := succAbove_pred_castSucc d i h0 (by omega)
  have h2 := succAbove_pred_succ d i h0 (by omega)
  have hA := shuffle3_coord_eq π 0 b₀ hπ.1 i.1 h0 hlast hsame
  have hB := shuffle3_coord_eq π 1 b₁ hπ.2.1 i.1 h0 hlast hsame
  have hC := shuffle3_coord_eq π 2 b₂ hπ.2.2 i.1 h0 hlast hsame
  have heq : f ⟨i.1 - 1, by omega⟩ = f ⟨i.1 + 1, by omega⟩ := by
    simp only [f, barTupleGCast, shuffleTuple]
    exact congr (congr (congrArg operadMul22 hA) hB) hC
  exact (congrArg f h1).trans (heq.trans (congrArg f h2).symm)

/-- Helper: interior face `j.castSucc.succ` (`j : Fin d`) of `barComp22` sums to `0` mod 2. -/
private lemma barComp22_interior_face_zero (r s u d : ℕ) (hd : r + s + u = d + 1)
    (b₀ b₁ b₂ : Bool) (j : Fin d) :
    (∑ π : Fin (r + s + u) → Fin 3,
      if hπ : IsShuffle3 r s u π then
        if hnd : IsNonDegen ((barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ j.castSucc.succ.succAbove) then
          Finsupp.single (⟨(barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ j.castSucc.succ.succAbove, hnd⟩ : NormBarTuple 4 d) (1 : ZMod 2)
        else 0
      else 0) = (0 : NormBarE 4 d) := by
  let p1 : Fin (r + s + u) := ⟨j.1, by omega⟩
  let p2 : Fin (r + s + u) := ⟨j.1 + 1, by omega⟩
  let τ : Equiv.Perm (Fin (r + s + u)) := Equiv.swap p1 p2
  let inv : (Fin (r + s + u) → Fin 3) ≃ (Fin (r + s + u) → Fin 3) :=
    Equiv.arrowCongr τ (Equiv.refl (Fin 3))
  have hinv_apply : ∀ π k, inv π k = π (τ k) := fun _ _ => rfl
  have hinv_invol : ∀ π, inv (inv π) = π := fun π => by
    funext k; simp [hinv_apply, τ]
  let f : (Fin (r + s + u) → Fin 3) → NormBarE 4 d := fun π =>
    if hπ : IsShuffle3 r s u π then
      if hnd : IsNonDegen ((barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ j.castSucc.succ.succAbove) then
        Finsupp.single ⟨(barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ j.castSucc.succ.succAbove, hnd⟩ (1 : ZMod 2)
      else 0
    else 0
  change ∑ π, f π = 0
  have hshuf : ∀ π, IsShuffle3 r s u (inv π) ↔ IsShuffle3 r s u π := fun π => by
    unfold IsShuffle3
    have hc : ∀ c : Fin 3, (Finset.univ.filter (fun k => inv π k = c)).card =
        (Finset.univ.filter (fun k => π k = c)).card := fun c => by
      refine Finset.card_bij (fun k _ => τ k) ?_ ?_ ?_
      · intro k hk; simpa [hinv_apply] using hk
      · intro a _ b _ h; exact τ.injective h
      · intro k hk; exact ⟨τ k, by simpa [hinv_apply, τ] using hk, by simp [τ]⟩
    rw [hc 0, hc 1, hc 2]
  have hf_eq : ∀ π, f (inv π) = f π := fun π => by
    dsimp only [f]
    by_cases hπ : IsShuffle3 r s u π
    · rw [dif_pos ((hshuf π).mpr hπ), dif_pos hπ]
      have hface :
          (barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) (inv π) ((hshuf π).mpr hπ))).1 ∘ j.castSucc.succ.succAbove =
          (barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ j.castSucc.succ.succAbove := by
        funext k
        simp only [Function.comp, barTupleGCast, shuffleTuple]
        have hne_val : (j.castSucc.succ.succAbove k).1 ≠ j.1 + 1 := by
          have hne := Fin.succAbove_ne j.castSucc.succ k
          intro heq; apply hne; exact Fin.ext heq
        have hidx : ∀ c : Fin 3,
            shuffleIdx (inv π) c ⟨(j.castSucc.succ.succAbove k).1, by omega⟩ =
            shuffleIdx π c ⟨(j.castSucc.succ.succAbove k).1, by omega⟩ := by
          intro c; unfold shuffleIdx
          refine Finset.card_bij (fun m _ => τ m) ?_ ?_ ?_
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinv_apply] at hm ⊢
            refine ⟨?_, hm.2⟩
            by_cases hm1 : m = p1
            · subst hm1; simp only [τ, Equiv.swap_apply_left, p1, p2] at hm ⊢; omega
            · by_cases hm2 : m = p2
              · subst hm2; simp only [τ, Equiv.swap_apply_right, p1, p2] at hm ⊢; omega
              · rw [Equiv.swap_apply_of_ne_of_ne hm1 hm2]; exact hm.1
          · intro a _ b _ h; exact τ.injective h
          · intro m hm
            refine ⟨τ m, ?_, by simp [τ]⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinv_apply, τ, Equiv.swap_apply_self] at hm ⊢
            refine ⟨?_, hm.2⟩
            by_cases hm1 : m = p1
            · subst hm1; simp only [Equiv.swap_apply_left, p1, p2] at hm ⊢; omega
            · by_cases hm2 : m = p2
              · subst hm2; simp only [Equiv.swap_apply_right, p1, p2] at hm ⊢; omega
              · rw [Equiv.swap_apply_of_ne_of_ne hm1 hm2]; exact hm.1
        exact congr
          (congr
            (congrArg operadMul22 (congrArg (e2Tuple r b₀).1 (Fin.ext (hidx 0))))
            (congrArg (e2Tuple s b₁).1 (Fin.ext (hidx 1))))
          (congrArg (e2Tuple u b₂).1 (Fin.ext (hidx 2)))
      by_cases hnd : IsNonDegen ((barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ j.castSucc.succ.succAbove)
      · have hnd' : IsNonDegen ((barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) (inv π) ((hshuf π).mpr hπ))).1 ∘ j.castSucc.succ.succAbove) := by
          rw [hface]; exact hnd
        rw [dif_pos hnd', dif_pos hnd]; congr 1; exact Subtype.ext hface
      · have hnd' : ¬ IsNonDegen ((barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) (inv π) ((hshuf π).mpr hπ))).1 ∘ j.castSucc.succ.succAbove) := by
          rw [hface]; exact hnd
        rw [dif_neg hnd', dif_neg hnd]
    · rw [dif_neg (fun h => hπ ((hshuf π).mp h)), dif_neg hπ]
  have hf_fix : ∀ π, π p1 = π p2 → f π = 0 := fun π hsame => by
    dsimp only [f]
    by_cases hπ : IsShuffle3 r s u π
    · rw [dif_pos hπ]
      have hnot := shuffle3_face_degen_same r s u d hd b₀ b₁ b₂ π hπ j.castSucc.succ
        (by simp) (by simp; omega) (by simpa [p1, p2] using hsame)
      rw [dif_neg hnot]
    · rw [dif_neg hπ]
  have hsplit : (Finset.univ : Finset (Fin (r + s + u) → Fin 3)) =
      Finset.univ.filter (fun π => (π p1).1 < (π p2).1) ∪
      Finset.univ.filter (fun π => (π p2).1 < (π p1).1) ∪
      Finset.univ.filter (fun π => π p1 = π p2) := by
    ext π; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, Fin.ext_iff]
    omega
  rw [hsplit, Finset.sum_union, Finset.sum_union]
  · have hzero : (∑ π ∈ Finset.univ.filter (fun π => π p1 = π p2), f π) = 0 := by
      apply Finset.sum_eq_zero; intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      exact hf_fix π hπ
    have hbij : (∑ π ∈ Finset.univ.filter (fun π => (π p2).1 < (π p1).1), f π) =
        ∑ π ∈ Finset.univ.filter (fun π => (π p1).1 < (π p2).1), f π := by
      refine Finset.sum_bij (fun π _ => inv π) ?_ ?_ ?_ ?_
      · intro π hπ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinv_apply, τ,
          Equiv.swap_apply_left, Equiv.swap_apply_right] at hπ ⊢; exact hπ
      · intro a _ b _ h; exact inv.injective h
      · intro π hπ
        refine ⟨inv π, ?_, hinv_invol π⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinv_apply, τ,
          Equiv.swap_apply_left, Equiv.swap_apply_right] at hπ ⊢; exact hπ
      · intro π _; exact (hf_eq π).symm
    rw [hzero, add_zero, hbij, zmod2_add_self]
  · rw [Finset.disjoint_filter]; intro π _ h1 h2; omega
  · rw [Finset.disjoint_left]; intro π h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at h1 h2
    omega

/-- Helper: boundary of face `i = 0` for `barComp22` splits into the three `(!b_c)` terms. -/
private lemma barComp22_face_zero (r s u d : ℕ) (hd : r + s + u = d + 1) (b₀ b₁ b₂ : Bool) :
    (∑ π : Fin (r + s + u) → Fin 3,
      if hπ : IsShuffle3 r s u π then
        if hnd : IsNonDegen ((barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ (0 : Fin (d + 2)).succAbove) then
          Finsupp.single ⟨(barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ (0 : Fin (d + 2)).succAbove, hnd⟩ (1 : ZMod 2)
        else 0
      else 0) =
    (if hr : 0 < r then
      barE4Cast (by omega : (r - 1) + s + u = d)
        (barComp22 (r - 1) s u (e2Tuple (r - 1) (!b₀)) (e2Tuple s b₁) (e2Tuple u b₂))
    else 0) +
    (if hs : 0 < s then
      barE4Cast (by omega : r + (s - 1) + u = d)
        (barComp22 r (s - 1) u (e2Tuple r b₀) (e2Tuple (s - 1) (!b₁)) (e2Tuple u b₂))
    else 0) +
    (if hu : 0 < u then
      barE4Cast (by omega : r + s + (u - 1) = d)
        (barComp22 r s (u - 1) (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple (u - 1) (!b₂)))
    else 0) := by
  let g : (Fin (r + s + u) → Fin 3) → NormBarE 4 d := fun π =>
    if hπ : IsShuffle3 r s u π then
      if hnd : IsNonDegen ((barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ (0 : Fin (d + 2)).succAbove) then
        Finsupp.single ⟨(barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ (0 : Fin (d + 2)).succAbove, hnd⟩ (1 : ZMod 2)
      else 0
    else 0
  change ∑ π, g π = _
  have hsplit : (Finset.univ : Finset (Fin (r + s + u) → Fin 3)) =
      Finset.univ.filter (fun π => π ⟨0, by omega⟩ = 0) ∪
      Finset.univ.filter (fun π => π ⟨0, by omega⟩ = 1) ∪
      Finset.univ.filter (fun π => π ⟨0, by omega⟩ = 2) := by
    ext π; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases hv : π ⟨0, by omega⟩ with ⟨v, hvlt⟩
    interval_cases v <;> simp
  rw [hsplit, Finset.sum_union, Finset.sum_union]
  · have hdrop0 : ∀ (π : Fin (r + s + u) → Fin 3) (c : Fin 3) (hc : π ⟨0, by omega⟩ = c)
        (n' : ℕ) (hn' : n' = d) (π' : Fin n' → Fin 3)
        (hπ' : ∀ k : Fin n', π' k = π ⟨k.1 + 1, by omega⟩) (b : Fin 3) (m : Fin (n' + 1)),
        shuffleIdx π b ⟨m.1 + 1, by omega⟩ = shuffleIdx π' b m + (if b = c then 1 else 0) := by
      intro π c hc n' hn' π' hπ' b m
      unfold shuffleIdx
      have hpart : Finset.univ.filter (fun k : Fin (r + s + u) => k.1 < m.1 + 1 ∧ π k = b) =
          (if b = c then {⟨0, by omega⟩} else ∅) ∪
          Finset.univ.filter (fun k : Fin (r + s + u) => 0 < k.1 ∧ k.1 < m.1 + 1 ∧ π k = b) := by
        ext k
        by_cases hbc : b = c
        · simp only [hbc, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · intro ⟨hlt, hkb⟩
            by_cases hk0 : k.1 = 0
            · left; exact Fin.ext hk0
            · right; exact ⟨by omega, hlt, hkb⟩
          · rintro (rfl | ⟨_, hlt, hkb⟩)
            · exact ⟨by dsimp only; omega, hc⟩
            · exact ⟨hlt, hkb⟩
        · simp only [hbc, ↓reduceIte, Finset.empty_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hlt, hkb⟩
            have hk0 : k.1 ≠ 0 := fun hz => by
              have : k = ⟨0, by omega⟩ := Fin.ext hz; rw [this] at hkb; exact hbc (hkb.symm.trans hc)
            exact ⟨by omega, hlt, hkb⟩
          · intro ⟨_, hlt, hkb⟩; exact ⟨hlt, hkb⟩
      rw [hpart, Finset.card_union_of_disjoint]
      · have hbij :
            (Finset.univ.filter (fun k : Fin (r + s + u) => 0 < k.1 ∧ k.1 < m.1 + 1 ∧ π k = b)).card =
            (Finset.univ.filter (fun k : Fin n' => k.1 < m.1 ∧ π' k = b)).card := by
          refine Finset.card_bij (fun k hk => ⟨k.1 - 1, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega⟩) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            refine ⟨by omega, ?_⟩
            rw [hπ']
            have hkeq : (⟨k.1 - 1 + 1, by omega⟩ : Fin (r + s + u)) = k := Fin.ext (by dsimp only; omega)
            rw [hkeq]; exact hk.2.2
          · intro a ha b' hb' h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'
            have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            refine ⟨⟨k.1 + 1, by omega⟩, ?_, by ext; simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by omega, by omega, by rw [← hπ' k]; exact hk.2⟩
        rw [hbij]
        by_cases hbc : b = c <;> simp [hbc, add_comm]
      · by_cases hbc : b = c <;> simp [hbc]
    have hcard_drop0 : ∀ (π : Fin (r + s + u) → Fin 3) (c : Fin 3) (hc : π ⟨0, by omega⟩ = c)
        (n' : ℕ) (hn' : n' = d) (π' : Fin n' → Fin 3)
        (hπ' : ∀ k : Fin n', π' k = π ⟨k.1 + 1, by omega⟩) (b : Fin 3),
        (Finset.univ.filter (fun k : Fin (r + s + u) => π k = b)).card =
        (Finset.univ.filter (fun k : Fin n' => π' k = b)).card + (if b = c then 1 else 0) := by
      intro π c hc n' hn' π' hπ' b
      have h := hdrop0 π c hc n' hn' π' hπ' b (Fin.last n')
      unfold shuffleIdx at h
      have h1 : Finset.univ.filter (fun k : Fin (r + s + u) => k.1 < n' + 1 ∧ π k = b) =
          Finset.univ.filter (fun k : Fin (r + s + u) => π k = b) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro _; omega
      have h2 : Finset.univ.filter (fun k : Fin n' => k.1 < n' ∧ π' k = b) =
          Finset.univ.filter (fun k : Fin n' => π' k = b) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro _; exact k.isLt
      simpa only [Fin.val_last, h1, h2] using h
    congr 1
    · congr 1
      · -- Branch `c = 0`
        by_cases hr : 0 < r
        · rw [dif_pos hr]
          unfold barComp22; rw [map_sum]
          refine Finset.sum_bij
            (fun π _ => fun k : Fin ((r - 1) + s + u) => π ⟨k.1 + 1, by omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            funext k
            by_cases hk0 : k.1 = 0
            · have : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [this, ha, hb]
            · have := congrFun h ⟨k.1 - 1, by omega⟩
              dsimp only at this
              have hkeq : (⟨k.1 - 1 + 1, by omega⟩ : Fin (r + s + u)) = k := Fin.ext (by dsimp only; omega)
              rwa [hkeq] at this
          · intro π' _
            refine ⟨fun k => if hk : k.1 = 0 then 0 else π' ⟨k.1 - 1, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte]
            · funext k; simp
          · intro π hπ_mem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ_mem
            dsimp only [g]
            let π' : Fin ((r - 1) + s + u) → Fin 3 := fun k => π ⟨k.1 + 1, by omega⟩
            have hshuf : IsShuffle3 r s u π ↔ IsShuffle3 (r - 1) s u π' := by
              unfold IsShuffle3
              have h0 := hcard_drop0 π 0 hπ_mem ((r - 1) + s + u) (by omega) π' (fun _ => rfl) 0
              have h1 := hcard_drop0 π 0 hπ_mem ((r - 1) + s + u) (by omega) π' (fun _ => rfl) 1
              have h2 := hcard_drop0 π 0 hπ_mem ((r - 1) + s + u) (by omega) π' (fun _ => rfl) 2
              simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, add_zero] at h0 h1 h2
              omega
            by_cases hπ : IsShuffle3 r s u π
            · rw [dif_pos hπ, dif_pos (hshuf.mp hπ), barE4Cast_single_gcast]
              have hface :
                  (barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ (0 : Fin (d + 2)).succAbove =
                  (barTupleGCast (by omega : (r - 1) + s + u = d)
                    (shuffleTuple (r - 1) s u (e2Tuple (r - 1) (!b₀)) (e2Tuple s b₁) (e2Tuple u b₂) π' (hshuf.mp hπ))).1 := by
                funext m
                simp only [Function.comp, Fin.succAbove_zero, barTupleGCast, shuffleTuple, Fin.val_succ]
                have h0 := hdrop0 π 0 hπ_mem ((r - 1) + s + u) (by omega) π' (fun _ => rfl) 0 ⟨m.1, by omega⟩
                have h1 := hdrop0 π 0 hπ_mem ((r - 1) + s + u) (by omega) π' (fun _ => rfl) 1 ⟨m.1, by omega⟩
                have h2 := hdrop0 π 0 hπ_mem ((r - 1) + s + u) (by omega) π' (fun _ => rfl) 2 ⟨m.1, by omega⟩
                simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, add_zero] at h0 h1 h2
                congr 1
                · simp only [e2Tuple_apply]; dsimp only
                  simp only [h0, Nat.even_add_one]
                  cases b₀ <;> by_cases he : Even (shuffleIdx π' 0 ⟨m.1, by omega⟩) <;> simp [he]
                · apply congrArg (e2Tuple s b₁).1; exact Fin.ext h1
                · apply congrArg (e2Tuple u b₂).1; exact Fin.ext h2
              have hnd : IsNonDegen ((barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ (0 : Fin (d + 2)).succAbove) := by
                rw [hface]; exact (barTupleGCast _ _).2
              rw [dif_pos hnd]; congr 1; exact Subtype.ext hface
            · rw [dif_neg hπ, dif_neg (fun h => hπ (hshuf.mpr h)), map_zero]
        · rw [dif_neg hr]
          apply Finset.sum_eq_zero; intro π hπ_mem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ_mem
          dsimp only [g]; rw [dif_neg]
          intro hπ
          have hpos : 0 < (Finset.univ.filter (fun k : Fin (r + s + u) => π k = 0)).card :=
            Finset.card_pos.mpr ⟨⟨0, by omega⟩, by simp [hπ_mem]⟩
          rw [hπ.1] at hpos; omega
      · -- Branch `c = 1`
        by_cases hs : 0 < s
        · rw [dif_pos hs]
          unfold barComp22; rw [map_sum]
          refine Finset.sum_bij
            (fun π _ => fun k : Fin (r + (s - 1) + u) => π ⟨k.1 + 1, by omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            funext k
            by_cases hk0 : k.1 = 0
            · have : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [this, ha, hb]
            · have := congrFun h ⟨k.1 - 1, by omega⟩
              dsimp only at this
              have hkeq : (⟨k.1 - 1 + 1, by omega⟩ : Fin (r + s + u)) = k := Fin.ext (by dsimp only; omega)
              rwa [hkeq] at this
          · intro π' _
            refine ⟨fun k => if hk : k.1 = 0 then 1 else π' ⟨k.1 - 1, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte]
            · funext k; simp
          · intro π hπ_mem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ_mem
            dsimp only [g]
            let π' : Fin (r + (s - 1) + u) → Fin 3 := fun k => π ⟨k.1 + 1, by omega⟩
            have hshuf : IsShuffle3 r s u π ↔ IsShuffle3 r (s - 1) u π' := by
              unfold IsShuffle3
              have h0 := hcard_drop0 π 1 hπ_mem (r + (s - 1) + u) (by omega) π' (fun _ => rfl) 0
              have h1 := hcard_drop0 π 1 hπ_mem (r + (s - 1) + u) (by omega) π' (fun _ => rfl) 1
              have h2 := hcard_drop0 π 1 hπ_mem (r + (s - 1) + u) (by omega) π' (fun _ => rfl) 2
              simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, add_zero] at h0 h1 h2
              omega
            by_cases hπ : IsShuffle3 r s u π
            · rw [dif_pos hπ, dif_pos (hshuf.mp hπ), barE4Cast_single_gcast]
              have hface :
                  (barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ (0 : Fin (d + 2)).succAbove =
                  (barTupleGCast (by omega : r + (s - 1) + u = d)
                    (shuffleTuple r (s - 1) u (e2Tuple r b₀) (e2Tuple (s - 1) (!b₁)) (e2Tuple u b₂) π' (hshuf.mp hπ))).1 := by
                funext m
                simp only [Function.comp, Fin.succAbove_zero, barTupleGCast, shuffleTuple, Fin.val_succ]
                have h0 := hdrop0 π 1 hπ_mem (r + (s - 1) + u) (by omega) π' (fun _ => rfl) 0 ⟨m.1, by omega⟩
                have h1 := hdrop0 π 1 hπ_mem (r + (s - 1) + u) (by omega) π' (fun _ => rfl) 1 ⟨m.1, by omega⟩
                have h2 := hdrop0 π 1 hπ_mem (r + (s - 1) + u) (by omega) π' (fun _ => rfl) 2 ⟨m.1, by omega⟩
                simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, add_zero] at h0 h1 h2
                congr 1
                · apply congrArg (e2Tuple r b₀).1; exact Fin.ext h0
                · simp only [e2Tuple_apply]; dsimp only
                  simp only [h1, Nat.even_add_one]
                  cases b₁ <;> by_cases he : Even (shuffleIdx π' 1 ⟨m.1, by omega⟩) <;> simp [he]
                · apply congrArg (e2Tuple u b₂).1; exact Fin.ext h2
              have hnd : IsNonDegen ((barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ (0 : Fin (d + 2)).succAbove) := by
                rw [hface]; exact (barTupleGCast _ _).2
              rw [dif_pos hnd]; congr 1; exact Subtype.ext hface
            · rw [dif_neg hπ, dif_neg (fun h => hπ (hshuf.mpr h)), map_zero]
        · rw [dif_neg hs]
          apply Finset.sum_eq_zero; intro π hπ_mem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ_mem
          dsimp only [g]; rw [dif_neg]
          intro hπ
          have hpos : 0 < (Finset.univ.filter (fun k : Fin (r + s + u) => π k = 1)).card :=
            Finset.card_pos.mpr ⟨⟨0, by omega⟩, by simp [hπ_mem]⟩
          rw [hπ.2.1] at hpos; omega
    · -- Branch `c = 2`
      by_cases hu : 0 < u
      · rw [dif_pos hu]
        unfold barComp22; rw [map_sum]
        refine Finset.sum_bij
          (fun π _ => fun k : Fin (r + s + (u - 1)) => π ⟨k.1 + 1, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          funext k
          by_cases hk0 : k.1 = 0
          · have : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [this, ha, hb]
          · have := congrFun h ⟨k.1 - 1, by omega⟩
            dsimp only at this
            have hkeq : (⟨k.1 - 1 + 1, by omega⟩ : Fin (r + s + u)) = k := Fin.ext (by dsimp only; omega)
            rwa [hkeq] at this
        · intro π' _
          refine ⟨fun k => if hk : k.1 = 0 then 2 else π' ⟨k.1 - 1, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte]
          · funext k; simp
        · intro π hπ_mem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ_mem
          dsimp only [g]
          let π' : Fin (r + s + (u - 1)) → Fin 3 := fun k => π ⟨k.1 + 1, by omega⟩
          have hshuf : IsShuffle3 r s u π ↔ IsShuffle3 r s (u - 1) π' := by
            unfold IsShuffle3
            have h0 := hcard_drop0 π 2 hπ_mem (r + s + (u - 1)) (by omega) π' (fun _ => rfl) 0
            have h1 := hcard_drop0 π 2 hπ_mem (r + s + (u - 1)) (by omega) π' (fun _ => rfl) 1
            have h2 := hcard_drop0 π 2 hπ_mem (r + s + (u - 1)) (by omega) π' (fun _ => rfl) 2
            simp only [↓reduceIte, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, add_zero] at h0 h1 h2
            omega
          by_cases hπ : IsShuffle3 r s u π
          · rw [dif_pos hπ, dif_pos (hshuf.mp hπ), barE4Cast_single_gcast]
            have hface :
                (barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ (0 : Fin (d + 2)).succAbove =
                (barTupleGCast (by omega : r + s + (u - 1) = d)
                  (shuffleTuple r s (u - 1) (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple (u - 1) (!b₂)) π' (hshuf.mp hπ))).1 := by
              funext m
              simp only [Function.comp, Fin.succAbove_zero, barTupleGCast, shuffleTuple, Fin.val_succ]
              have h0 := hdrop0 π 2 hπ_mem (r + s + (u - 1)) (by omega) π' (fun _ => rfl) 0 ⟨m.1, by omega⟩
              have h1 := hdrop0 π 2 hπ_mem (r + s + (u - 1)) (by omega) π' (fun _ => rfl) 1 ⟨m.1, by omega⟩
              have h2 := hdrop0 π 2 hπ_mem (r + s + (u - 1)) (by omega) π' (fun _ => rfl) 2 ⟨m.1, by omega⟩
              simp only [↓reduceIte, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, add_zero] at h0 h1 h2
              congr 1
              · apply congrArg (e2Tuple r b₀).1; exact Fin.ext h0
              · apply congrArg (e2Tuple s b₁).1; exact Fin.ext h1
              · simp only [e2Tuple_apply]; dsimp only
                simp only [h2, Nat.even_add_one]
                cases b₂ <;> by_cases he : Even (shuffleIdx π' 2 ⟨m.1, by omega⟩) <;> simp [he]
            have hnd : IsNonDegen ((barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ (0 : Fin (d + 2)).succAbove) := by
              rw [hface]; exact (barTupleGCast _ _).2
            rw [dif_pos hnd]; congr 1; exact Subtype.ext hface
          · rw [dif_neg hπ, dif_neg (fun h => hπ (hshuf.mpr h)), map_zero]
      · rw [dif_neg hu]
        apply Finset.sum_eq_zero; intro π hπ_mem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ_mem
        dsimp only [g]; rw [dif_neg]
        intro hπ
        have hpos : 0 < (Finset.univ.filter (fun k : Fin (r + s + u) => π k = 2)).card :=
          Finset.card_pos.mpr ⟨⟨0, by omega⟩, by simp [hπ_mem]⟩
        rw [hπ.2.2] at hpos; omega
  · rw [Finset.disjoint_filter]; intro π _ h1 h2; rw [h1] at h2; cases h2
  · rw [Finset.disjoint_left]; intro π h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h | h <;> rw [h] at h2 <;> cases h2

/-- Helper: boundary of face `i = Fin.last (d + 1)` for `barComp22` splits into the three `(b_c)` terms. -/
private lemma barComp22_face_last (r s u d : ℕ) (hd : r + s + u = d + 1) (b₀ b₁ b₂ : Bool) :
    (∑ π : Fin (r + s + u) → Fin 3,
      if hπ : IsShuffle3 r s u π then
        if hnd : IsNonDegen ((barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ (Fin.last (d + 1)).succAbove) then
          Finsupp.single ⟨(barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ (Fin.last (d + 1)).succAbove, hnd⟩ (1 : ZMod 2)
        else 0
      else 0) =
    (if hr : 0 < r then
      barE4Cast (by omega : (r - 1) + s + u = d)
        (barComp22 (r - 1) s u (e2Tuple (r - 1) b₀) (e2Tuple s b₁) (e2Tuple u b₂))
    else 0) +
    (if hs : 0 < s then
      barE4Cast (by omega : r + (s - 1) + u = d)
        (barComp22 r (s - 1) u (e2Tuple r b₀) (e2Tuple (s - 1) b₁) (e2Tuple u b₂))
    else 0) +
    (if hu : 0 < u then
      barE4Cast (by omega : r + s + (u - 1) = d)
        (barComp22 r s (u - 1) (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple (u - 1) b₂))
    else 0) := by
  let g : (Fin (r + s + u) → Fin 3) → NormBarE 4 d := fun π =>
    if hπ : IsShuffle3 r s u π then
      if hnd : IsNonDegen ((barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ (Fin.last (d + 1)).succAbove) then
        Finsupp.single ⟨(barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ (Fin.last (d + 1)).succAbove, hnd⟩ (1 : ZMod 2)
      else 0
    else 0
  change ∑ π, g π = _
  have hsplit : (Finset.univ : Finset (Fin (r + s + u) → Fin 3)) =
      Finset.univ.filter (fun π => π ⟨d, by omega⟩ = 0) ∪
      Finset.univ.filter (fun π => π ⟨d, by omega⟩ = 1) ∪
      Finset.univ.filter (fun π => π ⟨d, by omega⟩ = 2) := by
    ext π; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases hv : π ⟨d, by omega⟩ with ⟨v, hvlt⟩
    interval_cases v <;> simp
  rw [hsplit, Finset.sum_union, Finset.sum_union]
  · have hdropL : ∀ (π : Fin (r + s + u) → Fin 3)
        (n' : ℕ) (hn' : n' = d) (π' : Fin n' → Fin 3)
        (hπ' : ∀ k : Fin n', π' k = π ⟨k.1, by omega⟩) (b : Fin 3) (m : Fin (n' + 1)),
        shuffleIdx π b ⟨m.1, by omega⟩ = shuffleIdx π' b m := by
      intro π n' hn' π' hπ' b m
      unfold shuffleIdx
      refine Finset.card_bij (fun k hk => ⟨k.1, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega⟩) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        refine ⟨hk.1, ?_⟩
        rw [hπ']; exact hk.2
      · intro a _ b' _ h; exact Fin.ext (Fin.mk.inj h)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨⟨k.1, by omega⟩, ?_, by ext; rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hk.1, by rw [← hπ' k]; exact hk.2⟩
    have hcard_dropL : ∀ (π : Fin (r + s + u) → Fin 3) (c : Fin 3) (hc : π ⟨d, by omega⟩ = c)
        (n' : ℕ) (hn' : n' = d) (π' : Fin n' → Fin 3)
        (hπ' : ∀ k : Fin n', π' k = π ⟨k.1, by omega⟩) (b : Fin 3),
        (Finset.univ.filter (fun k : Fin (r + s + u) => π k = b)).card =
        (Finset.univ.filter (fun k : Fin n' => π' k = b)).card + (if b = c then 1 else 0) := by
      intro π c hc n' hn' π' hπ' b
      have hpart : Finset.univ.filter (fun k : Fin (r + s + u) => π k = b) =
          (if b = c then {⟨d, by omega⟩} else ∅) ∪
          Finset.univ.filter (fun k : Fin (r + s + u) => k.1 < d ∧ π k = b) := by
        ext k
        by_cases hbc : b = c
        · simp only [hbc, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · intro hkb
            by_cases hkd : k.1 = d
            · left; exact Fin.ext hkd
            · right; exact ⟨by omega, hkb⟩
          · rintro (rfl | ⟨_, hkb⟩)
            · exact hc
            · exact hkb
        · simp only [hbc, ↓reduceIte, Finset.empty_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hkb
            have hkd : k.1 ≠ d := fun heq => by
              have : k = ⟨d, by omega⟩ := Fin.ext heq; rw [this] at hkb; exact hbc (hkb.symm.trans hc)
            exact ⟨by omega, hkb⟩
          · intro ⟨_, hkb⟩; exact hkb
      rw [hpart, Finset.card_union_of_disjoint]
      · have hbij : (Finset.univ.filter (fun k : Fin (r + s + u) => k.1 < d ∧ π k = b)).card =
            (Finset.univ.filter (fun k : Fin n' => π' k = b)).card := by
          have h := hdropL π n' hn' π' hπ' b (Fin.last n')
          unfold shuffleIdx at h
          have h1 : Finset.univ.filter (fun k : Fin (r + s + u) => k.1 < n' ∧ π k = b) =
              Finset.univ.filter (fun k : Fin (r + s + u) => k.1 < d ∧ π k = b) := by
            ext k; simp [hn']
          have h2 : Finset.univ.filter (fun k : Fin n' => k.1 < n' ∧ π' k = b) =
              Finset.univ.filter (fun k : Fin n' => π' k = b) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
            intro _; exact k.isLt
          simpa only [Fin.val_last, h1, h2] using h
        rw [hbij]
        by_cases hbc : b = c <;> simp [hbc, add_comm]
      · by_cases hbc : b = c <;> simp [hbc]
    congr 1
    · congr 1
      · -- Branch `c = 0`
        by_cases hr : 0 < r
        · rw [dif_pos hr]
          unfold barComp22; rw [map_sum]
          refine Finset.sum_bij
            (fun π _ => fun k : Fin ((r - 1) + s + u) => π ⟨k.1, by omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            funext k
            by_cases hkd : k.1 = d
            · have : k = ⟨d, by omega⟩ := Fin.ext hkd; rw [this, ha, hb]
            · exact congrFun h ⟨k.1, by omega⟩
          · intro π' _
            refine ⟨fun k => if hk : k.1 = d then 0 else π' ⟨k.1, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte]
            · funext k; dsimp only; rw [dif_neg (by omega)]
          · intro π hπ_mem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ_mem
            dsimp only [g]
            let π' : Fin ((r - 1) + s + u) → Fin 3 := fun k => π ⟨k.1, by omega⟩
            have hshuf : IsShuffle3 r s u π ↔ IsShuffle3 (r - 1) s u π' := by
              unfold IsShuffle3
              have h0 := hcard_dropL π 0 hπ_mem ((r - 1) + s + u) (by omega) π' (fun _ => rfl) 0
              have h1 := hcard_dropL π 0 hπ_mem ((r - 1) + s + u) (by omega) π' (fun _ => rfl) 1
              have h2 := hcard_dropL π 0 hπ_mem ((r - 1) + s + u) (by omega) π' (fun _ => rfl) 2
              simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, add_zero] at h0 h1 h2
              omega
            by_cases hπ : IsShuffle3 r s u π
            · rw [dif_pos hπ, dif_pos (hshuf.mp hπ), barE4Cast_single_gcast]
              have hface :
                  (barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ (Fin.last (d + 1)).succAbove =
                  (barTupleGCast (by omega : (r - 1) + s + u = d)
                    (shuffleTuple (r - 1) s u (e2Tuple (r - 1) b₀) (e2Tuple s b₁) (e2Tuple u b₂) π' (hshuf.mp hπ))).1 := by
                funext m
                simp only [Function.comp, Fin.succAbove_last, barTupleGCast, shuffleTuple, Fin.coe_castSucc]
                have h0 := hdropL π ((r - 1) + s + u) (by omega) π' (fun _ => rfl) 0 ⟨m.1, by omega⟩
                have h1 := hdropL π ((r - 1) + s + u) (by omega) π' (fun _ => rfl) 1 ⟨m.1, by omega⟩
                have h2 := hdropL π ((r - 1) + s + u) (by omega) π' (fun _ => rfl) 2 ⟨m.1, by omega⟩
                congr 1
                · simp only [e2Tuple_apply]; dsimp only; simp only [h0]
                · apply congrArg (e2Tuple s b₁).1; exact Fin.ext h1
                · apply congrArg (e2Tuple u b₂).1; exact Fin.ext h2
              have hnd : IsNonDegen ((barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ (Fin.last (d + 1)).succAbove) := by
                rw [hface]; exact (barTupleGCast _ _).2
              rw [dif_pos hnd]; congr 1; exact Subtype.ext hface
            · rw [dif_neg hπ, dif_neg (fun h => hπ (hshuf.mpr h)), map_zero]
        · rw [dif_neg hr]
          apply Finset.sum_eq_zero; intro π hπ_mem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ_mem
          dsimp only [g]; rw [dif_neg]
          intro hπ
          have hpos : 0 < (Finset.univ.filter (fun k : Fin (r + s + u) => π k = 0)).card :=
            Finset.card_pos.mpr ⟨⟨d, by omega⟩, by simp [hπ_mem]⟩
          rw [hπ.1] at hpos; omega
      · -- Branch `c = 1`
        by_cases hs : 0 < s
        · rw [dif_pos hs]
          unfold barComp22; rw [map_sum]
          refine Finset.sum_bij
            (fun π _ => fun k : Fin (r + (s - 1) + u) => π ⟨k.1, by omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            funext k
            by_cases hkd : k.1 = d
            · have : k = ⟨d, by omega⟩ := Fin.ext hkd; rw [this, ha, hb]
            · exact congrFun h ⟨k.1, by omega⟩
          · intro π' _
            refine ⟨fun k => if hk : k.1 = d then 1 else π' ⟨k.1, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte]
            · funext k; dsimp only; rw [dif_neg (by omega)]
          · intro π hπ_mem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ_mem
            dsimp only [g]
            let π' : Fin (r + (s - 1) + u) → Fin 3 := fun k => π ⟨k.1, by omega⟩
            have hshuf : IsShuffle3 r s u π ↔ IsShuffle3 r (s - 1) u π' := by
              unfold IsShuffle3
              have h0 := hcard_dropL π 1 hπ_mem (r + (s - 1) + u) (by omega) π' (fun _ => rfl) 0
              have h1 := hcard_dropL π 1 hπ_mem (r + (s - 1) + u) (by omega) π' (fun _ => rfl) 1
              have h2 := hcard_dropL π 1 hπ_mem (r + (s - 1) + u) (by omega) π' (fun _ => rfl) 2
              simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, add_zero] at h0 h1 h2
              omega
            by_cases hπ : IsShuffle3 r s u π
            · rw [dif_pos hπ, dif_pos (hshuf.mp hπ), barE4Cast_single_gcast]
              have hface :
                  (barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ (Fin.last (d + 1)).succAbove =
                  (barTupleGCast (by omega : r + (s - 1) + u = d)
                    (shuffleTuple r (s - 1) u (e2Tuple r b₀) (e2Tuple (s - 1) b₁) (e2Tuple u b₂) π' (hshuf.mp hπ))).1 := by
                funext m
                simp only [Function.comp, Fin.succAbove_last, barTupleGCast, shuffleTuple, Fin.coe_castSucc]
                have h0 := hdropL π (r + (s - 1) + u) (by omega) π' (fun _ => rfl) 0 ⟨m.1, by omega⟩
                have h1 := hdropL π (r + (s - 1) + u) (by omega) π' (fun _ => rfl) 1 ⟨m.1, by omega⟩
                have h2 := hdropL π (r + (s - 1) + u) (by omega) π' (fun _ => rfl) 2 ⟨m.1, by omega⟩
                congr 1
                · apply congrArg (e2Tuple r b₀).1; exact Fin.ext h0
                · simp only [e2Tuple_apply]; dsimp only; simp only [h1]
                · apply congrArg (e2Tuple u b₂).1; exact Fin.ext h2
              have hnd : IsNonDegen ((barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ (Fin.last (d + 1)).succAbove) := by
                rw [hface]; exact (barTupleGCast _ _).2
              rw [dif_pos hnd]; congr 1; exact Subtype.ext hface
            · rw [dif_neg hπ, dif_neg (fun h => hπ (hshuf.mpr h)), map_zero]
        · rw [dif_neg hs]
          apply Finset.sum_eq_zero; intro π hπ_mem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ_mem
          dsimp only [g]; rw [dif_neg]
          intro hπ
          have hpos : 0 < (Finset.univ.filter (fun k : Fin (r + s + u) => π k = 1)).card :=
            Finset.card_pos.mpr ⟨⟨d, by omega⟩, by simp [hπ_mem]⟩
          rw [hπ.2.1] at hpos; omega
    · -- Branch `c = 2`
      by_cases hu : 0 < u
      · rw [dif_pos hu]
        unfold barComp22; rw [map_sum]
        refine Finset.sum_bij
          (fun π _ => fun k : Fin (r + s + (u - 1)) => π ⟨k.1, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          funext k
          by_cases hkd : k.1 = d
          · have : k = ⟨d, by omega⟩ := Fin.ext hkd; rw [this, ha, hb]
          · exact congrFun h ⟨k.1, by omega⟩
        · intro π' _
          refine ⟨fun k => if hk : k.1 = d then 2 else π' ⟨k.1, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte]
          · funext k; dsimp only; rw [dif_neg (by omega)]
        · intro π hπ_mem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ_mem
          dsimp only [g]
          let π' : Fin (r + s + (u - 1)) → Fin 3 := fun k => π ⟨k.1, by omega⟩
          have hshuf : IsShuffle3 r s u π ↔ IsShuffle3 r s (u - 1) π' := by
            unfold IsShuffle3
            have h0 := hcard_dropL π 2 hπ_mem (r + s + (u - 1)) (by omega) π' (fun _ => rfl) 0
            have h1 := hcard_dropL π 2 hπ_mem (r + s + (u - 1)) (by omega) π' (fun _ => rfl) 1
            have h2 := hcard_dropL π 2 hπ_mem (r + s + (u - 1)) (by omega) π' (fun _ => rfl) 2
            simp only [↓reduceIte, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, add_zero] at h0 h1 h2
            omega
          by_cases hπ : IsShuffle3 r s u π
          · rw [dif_pos hπ, dif_pos (hshuf.mp hπ), barE4Cast_single_gcast]
            have hface :
                (barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ (Fin.last (d + 1)).succAbove =
                (barTupleGCast (by omega : r + s + (u - 1) = d)
                  (shuffleTuple r s (u - 1) (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple (u - 1) b₂) π' (hshuf.mp hπ))).1 := by
              funext m
              simp only [Function.comp, Fin.succAbove_last, barTupleGCast, shuffleTuple, Fin.coe_castSucc]
              have h0 := hdropL π (r + s + (u - 1)) (by omega) π' (fun _ => rfl) 0 ⟨m.1, by omega⟩
              have h1 := hdropL π (r + s + (u - 1)) (by omega) π' (fun _ => rfl) 1 ⟨m.1, by omega⟩
              have h2 := hdropL π (r + s + (u - 1)) (by omega) π' (fun _ => rfl) 2 ⟨m.1, by omega⟩
              congr 1
              · apply congrArg (e2Tuple r b₀).1; exact Fin.ext h0
              · apply congrArg (e2Tuple s b₁).1; exact Fin.ext h1
              · simp only [e2Tuple_apply]; dsimp only; simp only [h2]
            have hnd : IsNonDegen ((barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ (Fin.last (d + 1)).succAbove) := by
              rw [hface]; exact (barTupleGCast _ _).2
            rw [dif_pos hnd]; congr 1; exact Subtype.ext hface
          · rw [dif_neg hπ, dif_neg (fun h => hπ (hshuf.mpr h)), map_zero]
      · rw [dif_neg hu]
        apply Finset.sum_eq_zero; intro π hπ_mem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ_mem
        dsimp only [g]; rw [dif_neg]
        intro hπ
        have hpos : 0 < (Finset.univ.filter (fun k : Fin (r + s + u) => π k = 2)).card :=
          Finset.card_pos.mpr ⟨⟨d, by omega⟩, by simp [hπ_mem]⟩
        rw [hπ.2.2] at hpos; omega
  · rw [Finset.disjoint_filter]; intro π _ h1 h2; rw [h1] at h2; cases h2
  · rw [Finset.disjoint_left]; intro π h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h | h <;> rw [h] at h2 <;> cases h2

/-- Full boundary formula for `barComp22` on `e2Tuple`s! -/
theorem barComp22_diff (r s u d : ℕ) (hd : r + s + u = d + 1) (b₀ b₁ b₂ : Bool) :
    normBarDiff 4 d
      (barE4Cast hd (barComp22 r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂))) =
      (if hr : 0 < r then
        barE4Cast (by omega : (r - 1) + s + u = d)
          (barComp22 (r - 1) s u (e2Tuple (r - 1) b₀) (e2Tuple s b₁) (e2Tuple u b₂)) +
        barE4Cast (by omega : (r - 1) + s + u = d)
          (barComp22 (r - 1) s u (e2Tuple (r - 1) (!b₀)) (e2Tuple s b₁) (e2Tuple u b₂))
      else 0) +
      (if hs : 0 < s then
        barE4Cast (by omega : r + (s - 1) + u = d)
          (barComp22 r (s - 1) u (e2Tuple r b₀) (e2Tuple (s - 1) b₁) (e2Tuple u b₂)) +
        barE4Cast (by omega : r + (s - 1) + u = d)
          (barComp22 r (s - 1) u (e2Tuple r b₀) (e2Tuple (s - 1) (!b₁)) (e2Tuple u b₂))
      else 0) +
      (if hu : 0 < u then
        barE4Cast (by omega : r + s + (u - 1) = d)
          (barComp22 r s (u - 1) (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple (u - 1) b₂)) +
        barE4Cast (by omega : r + s + (u - 1) = d)
          (barComp22 r s (u - 1) (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple (u - 1) (!b₂)))
      else 0) := by
  have hexpand :
      normBarDiff 4 d
        (barE4Cast hd (barComp22 r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂))) =
      ∑ i : Fin (d + 2), ∑ π : Fin (r + s + u) → Fin 3,
        if hπ : IsShuffle3 r s u π then
          if hnd : IsNonDegen ((barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ i.succAbove) then
            Finsupp.single ⟨(barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ i.succAbove, hnd⟩ (1 : ZMod 2)
          else 0
        else 0 := by
    unfold barComp22
    rw [map_sum, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hπ : IsShuffle3 r s u π
    · rw [dif_pos hπ, barE4Cast_single_gcast, normBarDiff_single]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dif_pos hπ]
    · rw [dif_neg hπ, map_zero, map_zero]
      symm; apply Finset.sum_eq_zero; intro i _; rw [dif_neg hπ]
  rw [hexpand, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hmid : (∑ j : Fin d, ∑ π : Fin (r + s + u) → Fin 3,
      if hπ : IsShuffle3 r s u π then
        if hnd : IsNonDegen ((barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ j.castSucc.succ.succAbove) then
          Finsupp.single (⟨(barTupleGCast hd (shuffleTuple r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) π hπ)).1 ∘ j.castSucc.succ.succAbove, hnd⟩ : NormBarTuple 4 d) (1 : ZMod 2)
        else 0
      else 0) = (0 : NormBarE 4 d) := by
    apply Finset.sum_eq_zero; intro j _
    exact barComp22_interior_face_zero r s u d hd b₀ b₁ b₂ j
  rw [Fin.succ_last, hmid, zero_add, barComp22_face_zero r s u d hd b₀ b₁ b₂,
    barComp22_face_last r s u d hd b₀ b₁ b₂]
  by_cases hr : 0 < r <;> by_cases hs : 0 < s <;> by_cases hu : 0 < u <;>
    simp only [hr, hs, hu, ↓reduceDIte] <;> abel

/-- `ez3` is a chain map: `normBarDiff 4 d (ez3 (d + 1) x) = ez3 d (e2Tensor3Diff d x)`. -/
theorem ez3_diff (d : ℕ) (x : E2Tensor3 (d + 1)) :
    normBarDiff 4 d (ez3 (d + 1) x) = ez3 d (e2Tensor3Diff d x) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [map_add, ha, hb]
  | hsingle t c =>
    have hsc : Finsupp.single t c = c • Finsupp.single t (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [ez3_single, e2Tensor3Diff_single, map_add, map_add]
    rcases t with ⟨⟨⟨r, hr⟩, ⟨s, hs⟩, b₀, b₁, b₂⟩, hle⟩
    dsimp only at hle ⊢
    have hd : r + s + (d + 1 - r - s) = d + 1 := by omega
    rw [barComp22_diff r s (d + 1 - r - s) d hd b₀ b₁ b₂]
    congr 1
    · congr 1
      · by_cases hr0 : 0 < r
        · rw [dif_pos hr0, dif_pos hr0, map_add]
          conv_rhs => arg 1; rw [ez3_single]
          conv_rhs => arg 2; rw [ez3_single]
          have hu_eq : d + 1 - r - s = d - (r - 1) - s := by omega
          exact congrArg₂ (· + ·)
            (barE4Cast_barComp22_congr_u hu_eq _ _ b₀ b₁ b₂)
            (barE4Cast_barComp22_congr_u hu_eq _ _ (!b₀) b₁ b₂)
        · rw [dif_neg hr0, dif_neg hr0, map_zero]
      · by_cases hs0 : 0 < s
        · rw [dif_pos hs0, dif_pos hs0, map_add]
          conv_rhs => arg 1; rw [ez3_single]
          conv_rhs => arg 2; rw [ez3_single]
          have hu_eq : d + 1 - r - s = d - r - (s - 1) := by omega
          exact congrArg₂ (· + ·)
            (barE4Cast_barComp22_congr_u hu_eq _ _ b₀ b₁ b₂)
            (barE4Cast_barComp22_congr_u hu_eq _ _ b₀ (!b₁) b₂)
        · rw [dif_neg hs0, dif_neg hs0, map_zero]
    · by_cases hu0 : 0 < d + 1 - r - s
      · have hle' : r + s ≤ d := by omega
        rw [dif_pos hu0, dif_pos hle', map_add]
        conv_rhs => arg 1; rw [ez3_single]
        conv_rhs => arg 2; rw [ez3_single]
        have hu_eq : d + 1 - r - s - 1 = d - r - s := by omega
        exact congrArg₂ (· + ·)
          (barE4Cast_barComp22_congr_u hu_eq _ _ b₀ b₁ b₂)
          (barE4Cast_barComp22_congr_u hu_eq _ _ b₀ b₁ (!b₂))
      · have hle' : ¬ r + s ≤ d := by omega
        rw [dif_neg hu0, dif_neg hle', map_zero]

/-! ### Part 3: BMM Corollary 3.2 Coinvariant Boundary Lemmas -/

/-- Flipping `b₁` in `barComp22` changes the element by a `Σ₄`-coinvariant boundary. -/
theorem barComp22_flip_b1_coinv (r s u : ℕ) (b₀ b₁ b₂ : Bool) :
    IsCoinvariantBoundary
      (barComp22 r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) +
       barComp22 r s u (e2Tuple r b₀) (e2Tuple s (!b₁)) (e2Tuple u b₂)) := by
  have h := IsCoinvariantBoundary.of_action_diff (operadMul22 1 perm2Swap 1)
    (barComp22 r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂))
  rw [barComp22_action_b] at h
  rwa [add_comm (barComp22 r s u (e2Tuple r b₀) (e2Tuple s (!b₁)) (e2Tuple u b₂))] at h

/-- Flipping `b₂` in `barComp22` changes the element by a `Σ₄`-coinvariant boundary. -/
theorem barComp22_flip_b2_coinv (r s u : ℕ) (b₀ b₁ b₂ : Bool) :
    IsCoinvariantBoundary
      (barComp22 r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) +
       barComp22 r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u (!b₂))) := by
  have h := IsCoinvariantBoundary.of_action_diff (operadMul22 1 1 perm2Swap)
    (barComp22 r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂))
  rw [barComp22_action_c] at h
  rwa [add_comm (barComp22 r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u (!b₂)))] at h

/-- Flipping `b₀` in `barComp22` changes the element by a `Σ₄`-coinvariant boundary
(via `∂(barComp22 (r + 1) s u)` + `barComp22_flip_b1_coinv` + `barComp22_flip_b2_coinv`). -/
theorem barComp22_flip_b0_coinv (r s u : ℕ) (b₀ b₁ b₂ : Bool) :
    IsCoinvariantBoundary
      (barComp22 r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) +
       barComp22 r s u (e2Tuple r (!b₀)) (e2Tuple s b₁) (e2Tuple u b₂)) := by
  have hd : (r + 1) + s + u = (r + s + u) + 1 := by omega
  have hdiff := barComp22_diff (r + 1) s u (r + s + u) hd b₀ b₁ b₂
  have hbdy : IsCoinvariantBoundary
      (normBarDiff 4 (r + s + u)
        (barE4Cast hd (barComp22 (r + 1) s u (e2Tuple (r + 1) b₀) (e2Tuple s b₁) (e2Tuple u b₂)))) :=
    IsCoinvariantBoundary.of_diff _
  rw [hdiff] at hbdy
  have hr : 0 < r + 1 := Nat.succ_pos r
  rw [dif_pos hr] at hbdy
  have hterm_s : IsCoinvariantBoundary
      (if hs : 0 < s then
        barE4Cast (by omega : (r + 1) + (s - 1) + u = r + s + u)
          (barComp22 (r + 1) (s - 1) u (e2Tuple (r + 1) b₀) (e2Tuple (s - 1) b₁) (e2Tuple u b₂)) +
        barE4Cast (by omega : (r + 1) + (s - 1) + u = r + s + u)
          (barComp22 (r + 1) (s - 1) u (e2Tuple (r + 1) b₀) (e2Tuple (s - 1) (!b₁)) (e2Tuple u b₂))
      else 0) := by
    by_cases hs : 0 < s
    · rw [dif_pos hs, ← map_add]
      exact barE4Cast_isCoinvariantBoundary _ (barComp22_flip_b1_coinv (r + 1) (s - 1) u b₀ b₁ b₂)
    · rw [dif_neg hs]; exact IsCoinvariantBoundary.zero
  have hterm_u : IsCoinvariantBoundary
      (if hu : 0 < u then
        barE4Cast (by omega : (r + 1) + s + (u - 1) = r + s + u)
          (barComp22 (r + 1) s (u - 1) (e2Tuple (r + 1) b₀) (e2Tuple s b₁) (e2Tuple (u - 1) b₂)) +
        barE4Cast (by omega : (r + 1) + s + (u - 1) = r + s + u)
          (barComp22 (r + 1) s (u - 1) (e2Tuple (r + 1) b₀) (e2Tuple s b₁) (e2Tuple (u - 1) (!b₂)))
      else 0) := by
    by_cases hu : 0 < u
    · rw [dif_pos hu, ← map_add]
      exact barE4Cast_isCoinvariantBoundary _ (barComp22_flip_b2_coinv (r + 1) s (u - 1) b₀ b₁ b₂)
    · rw [dif_neg hu]; exact IsCoinvariantBoundary.zero
  have htot := IsCoinvariantBoundary.add hbdy (IsCoinvariantBoundary.add hterm_s hterm_u)
  have hcancel : ∀ (A B C : NormBarE 4 (r + s + u)), (A + B + C) + (B + C) = A := fun A B C => by
    calc (A + B + C) + (B + C) = A + ((B + B) + (C + C)) := by abel
      _ = A := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  rw [hcancel] at htot
  have hcast_r : ∀ (r' : ℕ) (hr' : r' = r) (h : r' + s + u = r + s + u) (b : Bool),
      barE4Cast h (barComp22 r' s u (e2Tuple r' b) (e2Tuple s b₁) (e2Tuple u b₂)) =
        barComp22 r s u (e2Tuple r b) (e2Tuple s b₁) (e2Tuple u b₂) := by
    intro r' hr' h b; subst hr'; exact barE4Cast_rfl _
  rw [hcast_r (r + 1 - 1) (Nat.add_sub_cancel r 1) _ b₀,
      hcast_r (r + 1 - 1) (Nat.add_sub_cancel r 1) _ (!b₀)] at htot
  exact htot

/-- Any `T^{b_i}` twists on `barComp22` can be dropped modulo `Σ₄`-coinvariant boundaries. -/
theorem barComp22_drop_bits_coinv (r s u : ℕ) (b₀ b₁ b₂ : Bool) :
    IsCoinvariantBoundary
      (barComp22 r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) +
       barComp22 r s u (tildeX r) (tildeX s) (tildeX u)) := by
  rw [tildeX_eq_e2Tuple r, tildeX_eq_e2Tuple s, tildeX_eq_e2Tuple u]
  have h0 : IsCoinvariantBoundary
      (barComp22 r s u (e2Tuple r b₀) (e2Tuple s b₁) (e2Tuple u b₂) +
       barComp22 r s u (e2Tuple r false) (e2Tuple s b₁) (e2Tuple u b₂)) := by
    cases b₀
    · rw [zmod2_add_self]; exact IsCoinvariantBoundary.zero
    · exact barComp22_flip_b0_coinv r s u true b₁ b₂
  have h1 : IsCoinvariantBoundary
      (barComp22 r s u (e2Tuple r false) (e2Tuple s b₁) (e2Tuple u b₂) +
       barComp22 r s u (e2Tuple r false) (e2Tuple s false) (e2Tuple u b₂)) := by
    cases b₁
    · rw [zmod2_add_self]; exact IsCoinvariantBoundary.zero
    · exact barComp22_flip_b1_coinv r s u false true b₂
  have h2 : IsCoinvariantBoundary
      (barComp22 r s u (e2Tuple r false) (e2Tuple s false) (e2Tuple u b₂) +
       barComp22 r s u (e2Tuple r false) (e2Tuple s false) (e2Tuple u false)) := by
    cases b₂
    · rw [zmod2_add_self]; exact IsCoinvariantBoundary.zero
    · exact barComp22_flip_b2_coinv r s u false false true
  have hsum := IsCoinvariantBoundary.add (IsCoinvariantBoundary.add h0 h1) h2
  have hcancel : ∀ (A B C D : NormBarE 4 (r + s + u)), ((A + B) + (B + C)) + (C + D) = A + D := by
    intro A B C D
    calc ((A + B) + (B + C)) + (C + D) = (A + D) + ((B + B) + (C + C)) := by abel
      _ = A + D := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  rwa [hcancel] at hsum

/-- **BMM Corollary 3.2 (Swap Symmetry)**:
Swapping the second and third factors of `barComp22` changes the element by a `Σ₄`-coinvariant boundary. -/
theorem barComp22_swap_coinv (r s u : ℕ) :
    IsCoinvariantBoundary
      (barComp22 r s u (tildeX r) (tildeX s) (tildeX u) +
       barE4Cast (by omega : r + u + s = r + s + u)
         (barComp22 r u s (tildeX r) (tildeX u) (tildeX s))) := by
  rw [tildeX_eq_e2Tuple r, tildeX_eq_e2Tuple s, tildeX_eq_e2Tuple u]
  have ha : IsCoinvariantBoundary
      (barE4Cast (by omega : r + u + s = r + s + u)
          (barComp22 r u s (e2Tuple r true) (e2Tuple u false) (e2Tuple s false)) +
       barComp22 r s u (e2Tuple r false) (e2Tuple s false) (e2Tuple u false)) := by
    have h := IsCoinvariantBoundary.of_action_diff (operadMul22 perm2Swap 1 1)
      (barComp22 r s u (e2Tuple r false) (e2Tuple s false) (e2Tuple u false))
    have hact := barComp22_action_a r s u false false false
    simp only [Bool.not_false] at hact
    rwa [hact] at h
  have hflip : IsCoinvariantBoundary
      (barE4Cast (by omega : r + u + s = r + s + u)
          (barComp22 r u s (e2Tuple r true) (e2Tuple u false) (e2Tuple s false)) +
       barE4Cast (by omega : r + u + s = r + s + u)
          (barComp22 r u s (e2Tuple r false) (e2Tuple u false) (e2Tuple s false))) := by
    rw [← map_add]
    exact barE4Cast_isCoinvariantBoundary _ (barComp22_flip_b0_coinv r u s true false false)
  have hsum := IsCoinvariantBoundary.add ha hflip
  have hcancel : ∀ (A B C : NormBarE 4 (r + s + u)), (A + B) + (A + C) = B + C := fun A B C => by
    calc (A + B) + (A + C) = (B + C) + (A + A) := by abel
      _ = B + C := by rw [zmod2_add_self, add_zero]
  rwa [hcancel] at hsum

end HopfInvariantOne.Impl.SteenrodSquares.Adem
