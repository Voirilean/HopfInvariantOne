import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit

/-!
# Uniqueness of Non-Degenerate Simplices in `emSimpSet 1`

Proves that for every `k : ℕ`, `emSimpSet 1` has at most one non-degenerate `k`-simplex:
any non-degenerate `c : EMCocycle 1 k` must take value `1` on every adjacent edge `(p, p+1)`
(otherwise `c` factors through the degeneracy `σ p`), and hence `c(a, b) = (b - a : ZMod 2)`
for all `a ≤ b`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Base.NonDeg

open CategoryTheory
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit

lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private lemma zmod2_eq_of_add_add_eq_zero {x y z : ZMod 2} (h : x + y + z = 0) :
    y = x + z := by
  calc y = y + 0 := (add_zero y).symm
    _ = y + (x + y + z) := by rw [h]
    _ = (y + y) + (x + z) := by abel
    _ = x + z := by rw [CharTwo.add_self_eq_zero, zero_add]

private def edgeHom {k : ℕ} (a b : Fin (k + 1)) (hab : a ≤ b) :
    SimplexCategory.mk 1 ⟶ SimplexCategory.mk k :=
  SimplexCategory.mkHom
    ⟨fun i => if i.1 = 0 then a else b, by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all⟩

private def triHom {k : ℕ} (a b c : Fin (k + 1)) (hab : a ≤ b) (hbc : b ≤ c) :
    SimplexCategory.mk 2 ⟶ SimplexCategory.mk k :=
  SimplexCategory.mkHom
    ⟨fun i => if i.1 = 0 then a else if i.1 = 1 then b else c, by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [le_trans hab hbc]⟩

private lemma edgeHom_eq_of_apply {k : ℕ} (α : SimplexCategory.mk 1 ⟶ SimplexCategory.mk k) :
    α = edgeHom (α.toOrderHom 0) (α.toOrderHom 1)
      (α.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)) := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  fin_cases i <;> rfl

private lemma emCocycle_tri {k : ℕ} (c : EMCocycle 1 k)
    (a b d : Fin (k + 1)) (hab : a ≤ b) (hbd : b ≤ d) :
    c.1 (edgeHom a d (le_trans hab hbd)) = c.1 (edgeHom b d hbd) + c.1 (edgeHom a b hab) := by
  have h := c.2.2 (triHom a b d hab hbd)
  rw [Fin.sum_univ_three] at h
  have h0 : SimplexCategory.δ (0 : Fin 3) ≫ triHom a b d hab hbd = edgeHom b d hbd := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    fin_cases i <;> rfl
  have h1 : SimplexCategory.δ (1 : Fin 3) ≫ triHom a b d hab hbd =
      edgeHom a d (le_trans hab hbd) := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    fin_cases i <;> rfl
  have h2 : SimplexCategory.δ (2 : Fin 3) ≫ triHom a b d hab hbd = edgeHom a b hab := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    fin_cases i <;> rfl
  rw [h0, h1, h2] at h
  exact zmod2_eq_of_add_add_eq_zero h

private lemma emCocycle_diag {k : ℕ} (c : EMCocycle 1 k) (a : Fin (k + 1)) :
    c.1 (edgeHom a a (le_refl a)) = 0 := by
  apply c.2.1
  intro hinj
  have h := hinj (a₁ := (0 : Fin 2)) (a₂ := (1 : Fin 2)) rfl
  exact absurd h (by decide)

private lemma sigma_comp_delta_apply {m : ℕ} (p : Fin (m + 1)) (j : Fin (m + 2)) :
    (SimplexCategory.σ p ≫ SimplexCategory.δ p.castSucc).toOrderHom j =
      if j = p.castSucc then p.succ else j := by
  change Fin.succAbove p.castSucc (Fin.predAbove p j) = if j = p.castSucc then p.succ else j
  by_cases hj : j.1 < p.1
  · have hne : j ≠ p.castSucc := fun h => by subst h; simp at hj
    rw [if_neg hne]
    have hle : j ≤ p.castSucc := Fin.le_def.mpr (by simp; omega)
    rw [Fin.predAbove_of_le_castSucc p j hle,
        Fin.succAbove_of_castSucc_lt p.castSucc _ (Fin.lt_def.mpr (by simp; omega))]
    apply Fin.ext; simp
  · by_cases hjeq : j.1 = p.1
    · have hj' : j = p.castSucc := Fin.ext (by simp [hjeq])
      rw [if_pos hj', hj']
      rw [Fin.predAbove_of_le_castSucc p p.castSucc (le_refl _),
          Fin.succAbove_of_le_castSucc p.castSucc _ (Fin.le_def.mpr (by simp))]
      apply Fin.ext; simp
    · have hne : j ≠ p.castSucc := fun h => hjeq (by rw [h]; simp)
      rw [if_neg hne]
      have hlt : p.castSucc < j := Fin.lt_def.mpr (by simp; omega)
      rw [Fin.predAbove_of_castSucc_lt p j hlt,
          Fin.succAbove_of_le_castSucc p.castSucc _ (Fin.le_def.mpr (by simp; omega))]
      apply Fin.ext; simp

private lemma edge_comp_sigma_delta_eq {m : ℕ} (c : EMCocycle 1 (m + 1)) (p : Fin (m + 1))
    (hzero : c.1 (edgeHom p.castSucc p.succ (Fin.castSucc_le_succ p)) = 0)
    (u v : Fin (m + 2)) (huv : u ≤ v) :
    c.1 (edgeHom u v huv ≫ (SimplexCategory.σ p ≫ SimplexCategory.δ p.castSucc)) =
      c.1 (edgeHom u v huv) := by
  have hle' : (if u = p.castSucc then p.succ else u) ≤ (if v = p.castSucc then p.succ else v) := by
    split_ifs with hu hv1 hv2
    · exact le_refl _
    · have hlt : p.castSucc < v := lt_of_le_of_ne (hu ▸ huv) (Ne.symm hv1)
      exact Fin.le_def.mpr (by simp; exact Fin.lt_def.mp hlt)
    · exact le_trans huv (hv2 ▸ Fin.castSucc_le_succ p)
    · exact huv
  have hcomp : edgeHom u v huv ≫ (SimplexCategory.σ p ≫ SimplexCategory.δ p.castSucc) =
      edgeHom (if u = p.castSucc then p.succ else u)
        (if v = p.castSucc then p.succ else v) hle' := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    fin_cases i
    · exact sigma_comp_delta_apply p u
    · exact sigma_comp_delta_apply p v
  rw [hcomp]
  by_cases hu : u = p.castSucc
  · subst hu
    by_cases hv : v = p.castSucc
    · subst hv; simp [emCocycle_diag]
    · simp only [if_pos rfl, if_neg hv]
      have hps : p.succ ≤ v := by
        have hlt : p.castSucc < v := lt_of_le_of_ne huv (Ne.symm hv)
        exact Fin.le_def.mpr (by simp; exact Fin.lt_def.mp hlt)
      have htri := emCocycle_tri c p.castSucc p.succ v (Fin.castSucc_le_succ p) hps
      rw [hzero, add_zero] at htri
      exact htri.symm
  · by_cases hv : v = p.castSucc
    · subst hv
      simp only [if_neg hu, if_pos rfl]
      have htri := emCocycle_tri c u p.castSucc p.succ huv (Fin.castSucc_le_succ p)
      rw [hzero, zero_add] at htri
      exact htri
    · simp only [if_neg hu, if_neg hv]

private lemma adj_edge_ne_zero_of_nondeg {m : ℕ} (c : EMCocycle 1 (m + 1))
    (hnd : ¬ IsDegenerate (emSimpSet 1) c) (p : Fin (m + 1)) :
    c.1 (edgeHom p.castSucc p.succ (Fin.castSucc_le_succ p)) ≠ 0 := by
  intro hzero
  apply hnd
  refine ⟨m, SimplexCategory.σ p, (emSimpSet 1).map (SimplexCategory.δ p.castSucc) c,
    Nat.lt_succ_self m, ?_⟩
  apply Subtype.ext; funext β
  change c.1 (β ≫ (SimplexCategory.σ p ≫ SimplexCategory.δ p.castSucc)) = c.1 β
  rw [edgeHom_eq_of_apply β]
  exact edge_comp_sigma_delta_eq c p hzero _ _ _

private lemma emCocycle_nondeg_eval {k : ℕ} (c : EMCocycle 1 k)
    (hnd : ¬ IsDegenerate (emSimpSet 1) c)
    (a b : Fin (k + 1)) (hab : a ≤ b) :
    c.1 (edgeHom a b hab) = ((b.1 - a.1 : ℕ) : ZMod 2) := by
  have haux : ∀ (d : ℕ) (a b : Fin (k + 1)) (hab : a ≤ b),
      b.1 - a.1 = d → c.1 (edgeHom a b hab) = (d : ZMod 2) := by
    intro d
    induction d with
    | zero =>
      intro a b hab hd
      have hba : a = b := Fin.ext (by have := Fin.le_def.mp hab; omega)
      subst hba
      simpa using emCocycle_diag c a
    | succ d ih =>
      intro a b hab hd
      cases k with
      | zero =>
        exfalso; have := a.2; have := b.2; omega
      | succ m =>
        let p : Fin (m + 1) := ⟨a.1, by have := b.2; omega⟩
        have ha : a = p.castSucc := Fin.ext rfl
        have hps : p.succ ≤ b := Fin.le_def.mpr (by simp [p]; omega)
        have htri := emCocycle_tri c p.castSucc p.succ b (Fin.castSucc_le_succ p) hps
        have hadj : c.1 (edgeHom p.castSucc p.succ (Fin.castSucc_le_succ p)) = 1 :=
          zmod2_eq_one_of_ne_zero (adj_edge_ne_zero_of_nondeg c hnd p)
        have hrest : c.1 (edgeHom p.succ b hps) = (d : ZMod 2) :=
          ih p.succ b hps (by simp [p]; omega)
        have heq : edgeHom a b hab = edgeHom p.castSucc b (le_trans (Fin.castSucc_le_succ p) hps) := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          fin_cases i
          · exact ha
          · rfl
        rw [heq, htri, hrest, hadj, Nat.cast_succ]
  exact haux (b.1 - a.1) a b hab rfl

theorem nondeg_emSimpSet1_unique {k : ℕ} (c₁ c₂ : (emSimpSet 1).obj k)
    (h₁ : ¬ IsDegenerate (emSimpSet 1) c₁) (h₂ : ¬ IsDegenerate (emSimpSet 1) c₂) :
    c₁ = c₂ := by
  apply Subtype.ext; funext α
  rw [edgeHom_eq_of_apply α]
  rw [emCocycle_nondeg_eval c₁ h₁, emCocycle_nondeg_eval c₂ h₂]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Base.NonDeg
