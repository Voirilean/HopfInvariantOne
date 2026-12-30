import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.ShuffleComb

/-!
# Unique Preimage Bijection for Shuffle Face Pairs

Proves `exists_unique_facePair_preimage`: every `(π', a)` with `π'` a length-`M` sequence having
`r` occurrences of color `c` and `a : Fin (r + 2)` has a unique `IsFacePair c` preimage `(π, i)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.ShuffleBij

open HopfInvariantOne.Impl.SteenrodSquares.Adem
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.ShuffleComb

private lemma shuffle2Idx_surj {M : ℕ} {c : Bool} (π' : Fin M → Bool) :
    ∀ k : ℕ, (hk : k ≤ M) → ∀ t : ℕ, t ≤ shuffle2Idx π' c ⟨k, by omega⟩ →
      ∃ m : Fin (M + 1), shuffle2Idx π' c m = t := by
  intro k
  induction k with
  | zero =>
    intro _ t ht
    have h0 : shuffle2Idx π' c ⟨0, by omega⟩ = 0 := shuffle2Idx_zero π' c
    rw [h0] at ht
    exact ⟨0, by rw [shuffle2Idx_zero]; omega⟩
  | succ k ih =>
    intro hk t ht
    by_cases hprev : t ≤ shuffle2Idx π' c ⟨k, by omega⟩
    · exact ih (by omega) t hprev
    · have hklt : k < M := by omega
      have hstep : shuffle2Idx π' c ⟨k + 1, by omega⟩ ≤ shuffle2Idx π' c ⟨k, by omega⟩ + 1 := by
        by_cases hc : π' ⟨k, hklt⟩ = c
        · have hs := shuffle2Idx_succ_eq π' ⟨k, hklt⟩
          rw [hc] at hs; exact le_of_eq hs
        · have hs := shuffle2Idx_succ_ne π' c ⟨k, hklt⟩ hc
          exact le_trans (le_of_eq hs) (Nat.le_succ _)
      exact ⟨⟨k + 1, by omega⟩, by omega⟩

private lemma exists_min_idx {M r : ℕ} {c : Bool}
    (π' : Fin M → Bool) (hr : (Finset.univ.filter (fun k : Fin M => π' k = c)).card = r)
    (a : Fin (r + 2)) (_ha0 : a.1 ≠ 0) (halast : a.1 ≠ r + 1) :
    ∃ m0 : Fin (M + 1), shuffle2Idx π' c m0 = a.1 ∧
      ∀ m : Fin (M + 1), shuffle2Idx π' c m = a.1 → m0 ≤ m := by
  have ha_le : a.1 ≤ r := by omega
  let S : Finset (Fin (M + 1)) := Finset.univ.filter (fun m => shuffle2Idx π' c m = a.1)
  have hS : S.Nonempty := by
    have hle_last : a.1 ≤ shuffle2Idx π' c ⟨M, by omega⟩ := by
      have hl := shuffle2Idx_last π' c
      rw [hr] at hl
      change a.1 ≤ shuffle2Idx π' c (Fin.last M)
      rw [hl]; exact ha_le
    obtain ⟨m, hm⟩ := shuffle2Idx_surj π' M (le_refl M) a.1 hle_last
    exact ⟨m, by simp [S, hm]⟩
  exact ⟨S.min' hS, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2,
    fun m hm => Finset.min'_le S m (by simp [S, hm])⟩

private lemma facePair_preimage_mid_ok {M r : ℕ} {c : Bool}
    (π' : Fin M → Bool) (a : Fin (r + 2)) (ha0 : a.1 ≠ 0)
    (m0 : Fin (M + 1)) (hm0_mem : shuffle2Idx π' c m0 = a.1)
    (hm0_min : ∀ m : Fin (M + 1), shuffle2Idx π' c m = a.1 → m0 ≤ m) :
    IsFacePair c (insStep π' m0 c) m0.castSucc ∧
      delStep (insStep π' m0 c) (faceDelPos m0.castSucc) = π' ∧
      shuffle2Idx (insStep π' m0 c) c m0.castSucc = a.1 := by
  have hm0_pos : 0 < m0.1 := by
    by_contra h0
    have hm0_eq : m0 = 0 := Fin.ext (by simp; omega)
    rw [hm0_eq, shuffle2Idx_zero] at hm0_mem; omega
  let j0 : Fin M := ⟨m0.1 - 1, by omega⟩
  have hm0_prev : π' j0 = c := by
    by_contra hne
    have hs := shuffle2Idx_succ_ne π' c j0 hne
    have hsucc : j0.succ = m0 := Fin.ext (by simp [j0]; omega)
    rw [hsucc, hm0_mem] at hs
    have hle := hm0_min j0.castSucc hs.symm
    change m0.1 ≤ m0.1 - 1 at hle; omega
  have hfp0 : faceDelPos m0.castSucc = m0 := by
    simp only [faceDelPos, Fin.coe_castSucc, show m0.1 ≠ M + 1 by omega, ↓reduceDIte]
  have hface0 : IsFacePair c (insStep π' m0 c) m0.castSucc := by
    refine Or.inr (Or.inr ⟨hm0_pos, m0.2, ?_, by simp [insStep]⟩)
    simp only [insStep, Fin.coe_castSucc]
    have hne : (⟨m0.1 - 1, by omega⟩ : Fin (M + 1)) ≠ m0 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [dif_neg hne, dif_pos (by show m0.1 - 1 < m0.1; omega)]
    exact hm0_prev
  have hidx0 : shuffle2Idx (insStep π' m0 c) c m0.castSucc = a.1 := by
    rw [← hm0_mem]
    unfold shuffle2Idx
    refine Finset.card_bij (fun k hk => ⟨k.1, by
      have hlt := (Finset.mem_filter.mp hk).2.1
      change k.1 < m0.1 at hlt; omega⟩) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_castSucc] at hk ⊢
      have hne : k ≠ m0 := fun h => by rw [h] at hk; exact lt_irrefl _ hk.1
      refine ⟨hk.1, ?_⟩
      simpa [insStep, hne, hk.1] using hk.2
    · intro k₁ _ k₂ _ h; dsimp only at h; exact Fin.ext (Fin.mk.inj h)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_castSucc]
      have hne : (⟨j.1, by omega⟩ : Fin (M + 1)) ≠ m0 := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      refine ⟨hj.1, ?_⟩
      simp [insStep, hne, hj.1, hj.2]
  exact ⟨hface0, by rw [hfp0]; exact delStep_insStep π' m0 c, hidx0⟩

private lemma facePair_preimage_mid_uniq {M r : ℕ} {c : Bool}
    (π' : Fin M → Bool) (hr : (Finset.univ.filter (fun k : Fin M => π' k = c)).card = r)
    (a : Fin (r + 2)) (ha0 : a.1 ≠ 0) (halast : a.1 ≠ r + 1)
    (m0 : Fin (M + 1)) (hm0_mem : shuffle2Idx π' c m0 = a.1)
    (hm0_min : ∀ m : Fin (M + 1), shuffle2Idx π' c m = a.1 → m0 ≤ m)
    (π : Fin (M + 1) → Bool) (i : Fin (M + 2))
    (hface : IsFacePair c π i) (hdel : delStep π (faceDelPos i) = π')
    (hidx : shuffle2Idx π c i = a.1) :
    (π, i) = (insStep π' m0 c, m0.castSucc) := by
  have hi_mid : 0 < i.1 ∧ i.1 < M + 1 := by
    rcases hface with ⟨h0, _⟩ | ⟨hl, hc⟩ | ⟨h0, hl, _, _⟩
    · rw [show i = 0 from Fin.ext h0, shuffle2Idx_zero] at hidx; omega
    · have htot : (Finset.univ.filter (fun j : Fin (M + 1) => π j = c)).card = r + 1 := by
        have hcard := card_filter_delStep π (faceDelPos i) c
        have hfp_l : faceDelPos i = Fin.last M := by simp [faceDelPos, hl]
        rw [hdel, hr, hfp_l, hc, if_pos rfl] at hcard; exact hcard.symm
      rw [show i = Fin.last (M + 1) from Fin.ext hl, shuffle2Idx_last, htot] at hidx; omega
    · exact ⟨h0, hl⟩
  have hfp : faceDelPos i = ⟨i.1, hi_mid.2⟩ := by
    simp [faceDelPos, show i.1 ≠ M + 1 by omega]
  let mi : Fin (M + 1) := ⟨i.1, hi_mid.2⟩
  have hmi_eq : shuffle2Idx π' c mi = a.1 := by
    rw [← hdel, ← hidx]
    unfold shuffle2Idx
    refine Finset.card_bij (fun k _ => (faceDelPos i).succAbove k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, delStep] at hk ⊢
      have hlt : k.castSucc < faceDelPos i := by show k.1 < (faceDelPos i).1; rw [hfp]; exact hk.1
      have hsa : (faceDelPos i).succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt _ _ hlt
      rw [hsa] at hk ⊢
      exact ⟨hk.1, hk.2⟩
    · intro k₁ _ k₂ _ h; exact Fin.succAbove_right_injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjlt : j.1 < (faceDelPos i).1 := by rw [hfp]; exact hj.1
      have hjne : j ≠ faceDelPos i := fun h => by rw [h] at hjlt; exact lt_irrefl _ hjlt
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hjne
      have hklt : k.castSucc < faceDelPos i := by
        by_contra hge
        have h1 : faceDelPos i ≤ k.castSucc := le_of_not_lt hge
        have h1' : (faceDelPos i).1 ≤ k.1 := h1
        rw [Fin.succAbove_of_le_castSucc _ _ h1] at hjlt
        simp only [Fin.val_succ] at hjlt
        omega
      have hsa : (faceDelPos i).succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt _ _ hklt
      rw [hsa] at hj
      refine ⟨k, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, delStep, hsa]
      exact ⟨hj.1, hj.2⟩
  let j : Fin M := ⟨mi.1 - 1, by omega⟩
  have hmi_prev : π' j = c := by
    rcases hface with ⟨h0, _⟩ | ⟨hl, _⟩ | ⟨_, _, hc1, _⟩
    · omega
    · omega
    · rw [← hdel, delStep]
      have hlt : j.castSucc < faceDelPos i := by
        show j.1 < (faceDelPos i).1; rw [hfp]; dsimp [j, mi]; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      exact hc1
  have hmi_m0 : mi = m0 := by
    apply le_antisymm
    · by_contra hgt
      have hlt : m0 < mi := lt_of_not_ge hgt
      have hle1 : shuffle2Idx π' c m0 ≤ shuffle2Idx π' c j.castSucc :=
        shuffle2Idx_mono π' c (by show m0.1 ≤ j.1; dsimp [j]; exact Nat.le_sub_one_of_lt hlt)
      have hstep := shuffle2Idx_succ_eq π' j
      rw [hmi_prev] at hstep
      have hmi_s : j.succ = mi := Fin.ext (by dsimp [j, mi]; omega)
      rw [hmi_s, hmi_eq] at hstep
      rw [hm0_mem] at hle1; omega
    · exact hm0_min mi hmi_eq
  have hi_val : mi.1 = m0.1 := congrArg Fin.val hmi_m0
  have hi_eq : i = m0.castSucc := Fin.ext hi_val
  have hfp0 : faceDelPos m0.castSucc = m0 := by
    simp only [faceDelPos, Fin.coe_castSucc, show m0.1 ≠ M + 1 by omega, ↓reduceDIte]
  rw [hi_eq] at hdel hface
  rw [hfp0] at hdel
  have hπm0 : π m0 = c := by simpa [hfp0] using facePair_pos_eq hface
  exact Prod.ext (by rw [← hdel, ← hπm0, insStep_delStep]) hi_eq

private lemma exists_unique_facePair_preimage_mid {M r : ℕ} {c : Bool}
    (π' : Fin M → Bool) (hr : (Finset.univ.filter (fun k : Fin M => π' k = c)).card = r)
    (a : Fin (r + 2)) (ha0 : a.1 ≠ 0) (halast : a.1 ≠ r + 1) :
    ∃! (p : (Fin (M + 1) → Bool) × Fin (M + 2)),
      IsFacePair c p.1 p.2 ∧
      delStep p.1 (faceDelPos p.2) = π' ∧
      shuffle2Idx p.1 c p.2 = a.1 := by
  obtain ⟨m0, hm0_mem, hm0_min⟩ := exists_min_idx π' hr a ha0 halast
  refine ⟨(insStep π' m0 c, m0.castSucc),
    facePair_preimage_mid_ok π' a ha0 m0 hm0_mem hm0_min, ?_⟩
  rintro ⟨π, i⟩ ⟨hface, hdel, hidx⟩
  exact facePair_preimage_mid_uniq π' hr a ha0 halast m0 hm0_mem hm0_min π i hface hdel hidx

/-- Given a length-`M` sequence `π'` with `r` occurrences of `c` and a face index `a : Fin (r + 2)`,
there is a unique `IsFacePair c` pair `(π, i)` deleting to `π'` at coordinate `a`. -/
theorem exists_unique_facePair_preimage {M r : ℕ} {c : Bool}
    (π' : Fin M → Bool) (hr : (Finset.univ.filter (fun k : Fin M => π' k = c)).card = r)
    (a : Fin (r + 2)) :
    ∃! (p : (Fin (M + 1) → Bool) × Fin (M + 2)),
      IsFacePair c p.1 p.2 ∧
      delStep p.1 (faceDelPos p.2) = π' ∧
      shuffle2Idx p.1 c p.2 = a.1 := by
  by_cases ha0 : a.1 = 0
  · refine ⟨(insStep π' 0 c, 0), ?_, ?_⟩
    · dsimp only
      refine ⟨Or.inl ⟨rfl, by simp [insStep]⟩, ?_, by simp [shuffle2Idx_zero, ha0]⟩
      have hfp : faceDelPos (0 : Fin (M + 2)) = 0 := by simp [faceDelPos]
      rw [hfp]; exact delStep_insStep π' 0 c
    · rintro ⟨π, i⟩ ⟨hface, hdel, hidx⟩
      dsimp only at hface hdel hidx
      have hi0 : i = 0 := by
        rcases hface with ⟨h0, _⟩ | ⟨hl, hc⟩ | ⟨h0, hl, hc, _⟩
        · exact Fin.ext h0
        · have hstep := shuffle2Idx_succ_eq π (Fin.last M)
          rw [hc] at hstep
          have hi : i = (Fin.last M).succ := Fin.ext (by simp [hl])
          rw [hi, hstep] at hidx; omega
        · have hstep := shuffle2Idx_succ_eq π ⟨i.1 - 1, by omega⟩
          rw [hc] at hstep
          have hi : i = (⟨i.1 - 1, by omega⟩ : Fin (M + 1)).succ := Fin.ext (by simp; omega)
          rw [hi, hstep] at hidx; omega
      subst hi0
      have hfp : faceDelPos (0 : Fin (M + 2)) = 0 := by simp [faceDelPos]
      have hπ0 : π 0 = c := by simpa [hfp] using facePair_pos_eq hface
      rw [hfp] at hdel
      exact Prod.ext (by rw [← hdel, ← hπ0, insStep_delStep]) rfl
  · by_cases halast : a.1 = r + 1
    · refine ⟨(insStep π' (Fin.last M) c, Fin.last (M + 1)), ?_, ?_⟩
      · dsimp only
        have hfp : faceDelPos (Fin.last (M + 1)) = Fin.last M := by simp [faceDelPos]
        refine ⟨Or.inr (Or.inl ⟨by simp, by simp [insStep]⟩), ?_, ?_⟩
        · rw [hfp]; exact delStep_insStep π' (Fin.last M) c
        · rw [shuffle2Idx_last, halast]
          have hcard := card_filter_delStep (insStep π' (Fin.last M) c) (Fin.last M) c
          rw [delStep_insStep, hr] at hcard
          have hlastc : insStep π' (Fin.last M) c (Fin.last M) = c := by simp [insStep]
          rw [hlastc, if_pos rfl] at hcard
          exact hcard.symm
      · rintro ⟨π, i⟩ ⟨hface, hdel, hidx⟩
        dsimp only at hface hdel hidx
        have htot : (Finset.univ.filter (fun j : Fin (M + 1) => π j = c)).card = r + 1 := by
          have hcard := card_filter_delStep π (faceDelPos i) c
          rw [hdel, hr, facePair_pos_eq hface, if_pos rfl] at hcard
          exact hcard.symm
        have hilast : i = Fin.last (M + 1) := by
          rcases hface with ⟨h0, _⟩ | ⟨hl, _⟩ | ⟨_, hl, _, hc⟩
          · rw [show i = 0 from Fin.ext h0, shuffle2Idx_zero] at hidx; omega
          · exact Fin.ext hl
          · have hstep := shuffle2Idx_succ_eq π ⟨i.1, hl⟩
            rw [hc] at hstep
            have hle := shuffle2Idx_le π c (⟨i.1, hl⟩ : Fin (M + 1)).succ
            rw [htot, hstep] at hle
            have hi_eq : (⟨i.1, hl⟩ : Fin (M + 1)).castSucc = i := Fin.ext rfl
            rw [hi_eq, hidx, halast] at hle; omega
        subst hilast
        have hfp : faceDelPos (Fin.last (M + 1)) = Fin.last M := by simp [faceDelPos]
        have hπl : π (Fin.last M) = c := by simpa [hfp] using facePair_pos_eq hface
        rw [hfp] at hdel
        exact Prod.ext (by rw [← hdel, ← hπl, insStep_delStep]) rfl
    · exact exists_unique_facePair_preimage_mid π' hr a ha0 halast

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.ShuffleBij
