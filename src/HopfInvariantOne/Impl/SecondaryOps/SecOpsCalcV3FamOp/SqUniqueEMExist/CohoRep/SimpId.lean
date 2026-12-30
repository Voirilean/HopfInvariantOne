import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-!
# Simplicial Identities and Degeneracy Factorization

Elementary `SimplexCategory` identities for `δ` and `σ`, plus factorization of non-injective
morphisms through degeneracies `σ k`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.SimpId

open CategoryTheory

/-- Every non-injective morphism `α : [m + 1] ⟶ [r]` factors through some degeneracy `σ k`. -/
theorem factor_through_sigma {m r : ℕ}
    (α : SimplexCategory.mk (m + 1) ⟶ SimplexCategory.mk r)
    (hnotinj : ¬ Function.Injective α.toOrderHom) :
    ∃ (k : Fin (m + 1)) (β : SimplexCategory.mk m ⟶ SimplexCategory.mk r),
      SimplexCategory.σ k ≫ β = α := by
  have hex : ∃ k : Fin (m + 1), α.toOrderHom k.castSucc = α.toOrderHom k.succ := by
    by_contra hnone
    push_neg at hnone
    apply hnotinj
    have hstrict : StrictMono α.toOrderHom := by
      intro a b hab
      have hstep : ∀ d : ℕ, ∀ x y : Fin (m + 2), x.1 + d + 1 = y.1 →
          α.toOrderHom x < α.toOrderHom y := by
        intro d
        induction d with
        | zero =>
          intro x y hxy
          have hy_lt : y.1 < m + 2 := y.2
          let k : Fin (m + 1) := ⟨x.1, by omega⟩
          have hx : k.castSucc = x := Fin.ext rfl
          have hy : k.succ = y := Fin.ext (by simp [k]; omega)
          rw [← hx, ← hy]
          exact lt_of_le_of_ne (α.toOrderHom.monotone (by show k.1 ≤ k.1 + 1; omega)) (hnone k)
        | succ d ih =>
          intro x y hxy
          have hy_lt : y.1 < m + 2 := y.2
          let z : Fin (m + 2) := ⟨x.1 + d + 1, by omega⟩
          have hz_val : z.1 = x.1 + d + 1 := rfl
          have h1 := ih x z rfl
          let k : Fin (m + 1) := ⟨z.1, by omega⟩
          have hz : k.castSucc = z := Fin.ext rfl
          have hy : k.succ = y := Fin.ext (by simp [k, hz_val]; omega)
          have h2 : α.toOrderHom z < α.toOrderHom y := by
            rw [← hz, ← hy]
            exact lt_of_le_of_ne (α.toOrderHom.monotone (by show k.1 ≤ k.1 + 1; omega)) (hnone k)
          exact lt_trans h1 h2
      exact hstep (b.1 - a.1 - 1) a b (by omega)
    exact hstrict.injective
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, SimplexCategory.δ k.succ ≫ α, ?_⟩
  ext x
  change (α.toOrderHom (k.succ.succAbove (k.predAbove x)) : ℕ) = (α.toOrderHom x : ℕ)
  congr 1
  by_cases h1 : x.1 ≤ k.1
  · have hlt : x < k.succ := by show x.1 < k.1 + 1; omega
    have hne : x ≠ Fin.last (m + 1) := by intro h; have := congrArg Fin.val h; simp at this; omega
    have hp : k.predAbove x = x.castPred hne := Fin.predAbove_of_lt_succ k x hlt
    rw [hp]
    have hlt2 : (x.castPred hne).castSucc < k.succ := by show x.1 < k.1 + 1; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt2]
    exact congrArg α.toOrderHom (Fin.ext rfl)
  · by_cases h2 : x.1 = k.1 + 1
    · have hxk : x = k.succ := Fin.ext h2
      subst hxk
      rw [Fin.predAbove_succ_self, Fin.succAbove_succ_self]
      exact hk
    · have hne0 : x ≠ 0 := by intro h; subst h; simp at h1
      have hp' : k.predAbove x = x.pred hne0 :=
        Fin.predAbove_of_castSucc_lt k x (by show k.1 < x.1; omega)
      rw [hp']
      have hle2 : k.succ ≤ (x.pred hne0).castSucc := by show k.1 + 1 ≤ x.1 - 1; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hle2]
      exact congrArg α.toOrderHom (Fin.ext (by simp))

private lemma val_succAbove {n : ℕ} (p : Fin (n + 1)) (x : Fin n) :
    (p.succAbove x : ℕ) = if x.1 < p.1 then x.1 else x.1 + 1 := by
  by_cases h : x.1 < p.1
  · rw [Fin.succAbove_of_castSucc_lt p x h, if_pos h]; rfl
  · rw [Fin.succAbove_of_le_castSucc p x (Nat.le_of_not_lt h), if_neg h]; rfl

private lemma val_predAbove {n : ℕ} (p : Fin (n + 1)) (x : Fin (n + 2)) :
    (p.predAbove x : ℕ) = if x.1 ≤ p.1 then x.1 else x.1 - 1 := by
  by_cases h : x.1 ≤ p.1
  · have hlt : x < p.succ := by show x.1 < p.1 + 1; omega
    rw [Fin.predAbove_of_lt_succ p x hlt, if_pos h]; rfl
  · have hgt : p.castSucc < x := by show p.1 < x.1; omega
    rw [Fin.predAbove_of_castSucc_lt p x hgt, if_neg h]; rfl

/-- Simplicial identity: `δ_i ≫ σ_j = σ_{j-1} ≫ δ_i` for `i < j`. -/
theorem delta_comp_sigma_of_lt {m : ℕ} {i : Fin (m + 3)} {j : Fin (m + 2)}
    (hij : i.1 < j.1) :
    SimplexCategory.δ i ≫ SimplexCategory.σ j =
      SimplexCategory.σ (⟨j.1 - 1, by omega⟩ : Fin (m + 1)) ≫
        SimplexCategory.δ (⟨i.1, by omega⟩ : Fin (m + 2)) := by
  ext x
  change (j.predAbove (i.succAbove x) : ℕ) =
    ((⟨i.1, by omega⟩ : Fin (m + 2)).succAbove
      ((⟨j.1 - 1, by omega⟩ : Fin (m + 1)).predAbove x) : ℕ)
  rw [val_predAbove, val_succAbove, val_succAbove, val_predAbove]
  dsimp only
  split_ifs <;> omega

/-- Simplicial identity: `δ_j ≫ σ_j = 𝟙`. -/
theorem delta_castSucc_comp_sigma {m : ℕ} (j : Fin (m + 1)) :
    SimplexCategory.δ j.castSucc ≫ SimplexCategory.σ j = 𝟙 (SimplexCategory.mk m) := by
  ext x
  change (j.predAbove (j.castSucc.succAbove x) : ℕ) = x.1
  rw [val_predAbove, val_succAbove]
  simp only [Fin.coe_castSucc]
  split_ifs <;> omega

/-- Simplicial identity: `δ_{j+1} ≫ σ_j = 𝟙`. -/
theorem delta_succ_comp_sigma {m : ℕ} (j : Fin (m + 1)) :
    SimplexCategory.δ j.succ ≫ SimplexCategory.σ j = 𝟙 (SimplexCategory.mk m) := by
  ext x
  change (j.predAbove (j.succ.succAbove x) : ℕ) = x.1
  rw [val_predAbove, val_succAbove]
  simp only [Fin.val_succ]
  split_ifs <;> omega

/-- Simplicial identity: `δ_i ≫ σ_j = σ_j ≫ δ_{i-1}` for `j + 1 < i`. -/
theorem delta_comp_sigma_of_gt {m : ℕ} {i : Fin (m + 3)} {j : Fin (m + 2)}
    (hij : j.1 + 1 < i.1) :
    SimplexCategory.δ i ≫ SimplexCategory.σ j =
      SimplexCategory.σ (⟨j.1, by omega⟩ : Fin (m + 1)) ≫
        SimplexCategory.δ (⟨i.1 - 1, by omega⟩ : Fin (m + 2)) := by
  ext x
  change (j.predAbove (i.succAbove x) : ℕ) =
    ((⟨i.1 - 1, by omega⟩ : Fin (m + 2)).succAbove
      ((⟨j.1, by omega⟩ : Fin (m + 1)).predAbove x) : ℕ)
  rw [val_predAbove, val_succAbove, val_succAbove, val_predAbove]
  dsimp only
  split_ifs <;> omega

/-- Simplicial identity: `σ_k ≫ σ_j = σ_j ≫ σ_{k-1}` for `j < k`. -/
theorem sigma_comp_sigma_of_lt {m : ℕ} {k : Fin (m + 2)} {j : Fin (m + 1)}
    (hjk : j.1 < k.1) :
    SimplexCategory.σ k ≫ SimplexCategory.σ j =
      SimplexCategory.σ (⟨j.1, by omega⟩ : Fin (m + 2)) ≫
        SimplexCategory.σ (⟨k.1 - 1, by omega⟩ : Fin (m + 1)) := by
  ext x
  change (j.predAbove (k.predAbove x) : ℕ) =
    ((⟨k.1 - 1, by omega⟩ : Fin (m + 1)).predAbove
      ((⟨j.1, by omega⟩ : Fin (m + 2)).predAbove x) : ℕ)
  rw [val_predAbove, val_predAbove, val_predAbove, val_predAbove]
  dsimp only
  split_ifs <;> omega

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.SimpId
