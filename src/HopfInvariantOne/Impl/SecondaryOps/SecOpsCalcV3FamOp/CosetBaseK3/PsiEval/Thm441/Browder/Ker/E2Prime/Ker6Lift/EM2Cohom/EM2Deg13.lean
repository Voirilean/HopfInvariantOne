import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6Split
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.EMAlgebra
import HopfInvariantOne.Impl.Cohomology.Main

/-!
# Low-Degree Dimension Bounds for `emSpace 2` in Degrees 1, 2, 3

Establishes:
1. `H^1(emSpace 2; ℤ₂) = 0` (`emSpace2_H1_subsingleton`)
2. `H^2(emSpace 2; ℤ₂) = ℤ₂ · ι_2` (`emSpace2_H2_span`)
3. `dim H^3(emSpace 2; ℤ₂) ≤ 1` (`emSpace2_H3_dim_le_one`) via explicit cocycle relations on
   the 8 three-simplices of `emSimpSet 2`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.EM2Deg13

open CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Susp.EMAlgebra

noncomputable section

theorem emSpace2_H1_subsingleton : Subsingleton (SingCohomology (emSpace 2) 1) := by
  have hiso := geomRealCohomIso (emSimpSet 2) 1
  haveI hsub1 : Subsingleton ((emSimpSet 2).obj 1) := by
    refine ⟨fun c₁ c₂ => Subtype.ext (funext fun α => ?_)⟩
    have hnot : ¬ Function.Injective α.toOrderHom := fun hinj => by
      have hcard := Fintype.card_le_of_injective α.toOrderHom hinj
      simp at hcard
    rw [c₁.2.1 α hnot, c₂.2.1 α hnot]
  refine ⟨fun x y => hiso.1 ?_⟩
  have h0 : ∀ z : SimpCohomology (emSimpSet 2) 1, z = 0 := fun z => by
    refine Submodule.Quotient.induction_on _ z fun φ => ?_
    rw [Submodule.Quotient.mk_eq_zero]
    have hφ0 : φ = 0 := by
      apply Subtype.ext; funext c
      let c₂ : EMCocycle 2 2 := ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩
      have hcoc := congrFun φ.2 c₂
      change ∑ i : Fin 3, φ.1 ((emSimpSet 2).map (SimplexCategory.δ i) c₂) = 0 at hcoc
      rw [Fin.sum_univ_three] at hcoc
      have hf0 : (emSimpSet 2).map (SimplexCategory.δ (0 : Fin 3)) c₂ = c := Subsingleton.elim _ _
      have hf1 : (emSimpSet 2).map (SimplexCategory.δ (1 : Fin 3)) c₂ = c := Subsingleton.elim _ _
      have hf2 : (emSimpSet 2).map (SimplexCategory.δ (2 : Fin 3)) c₂ = c := Subsingleton.elim _ _
      rw [hf0, hf1, hf2, CharTwo.add_self_eq_zero, zero_add] at hcoc
      exact hcoc
    rw [hφ0]; exact Submodule.zero_mem _
  rw [h0 (geomRealUnitCohom (emSimpSet 2) 1 x), h0 (geomRealUnitCohom (emSimpSet 2) 1 y)]

theorem emSpace2_H2_span (ι : EMFundClasses) (x : SingCohomology (emSpace 2) 2) :
    ∃ a : ZMod 2, x = a • ι.ι 2 := by
  rcases emSpace_cohomology_eq_zero_or_fund ι 2 (by decide) x with rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

/-! ### Degree 3 dimension bound on `emSimpSet 2` -/

private def bitZ2 (mask k : ℕ) : ZMod 2 := if (mask >>> k) % 2 = 1 then 1 else 0

private def edgeZ2 (m mask a b : ℕ) : ZMod 2 :=
  if a = 0 ∨ a = b then 0
  else if m = 3 then
    if a = 1 ∧ b = 2 then bitZ2 mask 0
    else if a = 1 ∧ b = 3 then bitZ2 mask 1
    else if a = 2 ∧ b = 3 then bitZ2 mask 2
    else 0
  else
    if a = 1 ∧ b = 2 then bitZ2 mask 0
    else if a = 1 ∧ b = 3 then bitZ2 mask 1
    else if a = 1 ∧ b = 4 then bitZ2 mask 2
    else if a = 2 ∧ b = 3 then bitZ2 mask 3
    else if a = 2 ∧ b = 4 then bitZ2 mask 4
    else if a = 3 ∧ b = 4 then bitZ2 mask 5
    else 0

private def triZ2 (m mask a b c : ℕ) : ZMod 2 :=
  edgeZ2 m mask b c + edgeZ2 m mask a c + edgeZ2 m mask a b

private lemma triZ2_diag_left (m mask a c : ℕ) : triZ2 m mask a a c = 0 := by
  unfold triZ2 edgeZ2; simp [CharTwo.add_self_eq_zero]

private lemma triZ2_diag_right (m mask a b : ℕ) : triZ2 m mask a b b = 0 := by
  unfold triZ2 edgeZ2; simp [CharTwo.add_self_eq_zero]

private lemma triZ2_cocycle (m mask v0 v1 v2 v3 : ℕ) :
    triZ2 m mask v1 v2 v3 + triZ2 m mask v0 v2 v3 +
    triZ2 m mask v0 v1 v3 + triZ2 m mask v0 v1 v2 = 0 := by
  unfold triZ2
  have h : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
  calc (edgeZ2 m mask v2 v3 + edgeZ2 m mask v1 v3 + edgeZ2 m mask v1 v2) +
       (edgeZ2 m mask v2 v3 + edgeZ2 m mask v0 v3 + edgeZ2 m mask v0 v2) +
       (edgeZ2 m mask v1 v3 + edgeZ2 m mask v0 v3 + edgeZ2 m mask v0 v1) +
       (edgeZ2 m mask v1 v2 + edgeZ2 m mask v0 v2 + edgeZ2 m mask v0 v1)
      = (edgeZ2 m mask v2 v3 + edgeZ2 m mask v2 v3) +
        (edgeZ2 m mask v1 v3 + edgeZ2 m mask v1 v3) +
        (edgeZ2 m mask v1 v2 + edgeZ2 m mask v1 v2) +
        (edgeZ2 m mask v0 v3 + edgeZ2 m mask v0 v3) +
        (edgeZ2 m mask v0 v2 + edgeZ2 m mask v0 v2) +
        (edgeZ2 m mask v0 v1 + edgeZ2 m mask v0 v1) := by abel
    _ = 0 := by simp [h]

private def mkS (m mask : ℕ) : EMCocycle 2 m :=
  ⟨fun α => triZ2 m mask (α.toOrderHom 0).1 (α.toOrderHom 1).1 (α.toOrderHom 2).1,
   fun α hα => by
     dsimp only
     have hnot : (α.toOrderHom 0).1 = (α.toOrderHom 1).1 ∨
                 (α.toOrderHom 1).1 = (α.toOrderHom 2).1 := by
       by_contra h; push_neg at h; apply hα; intro i j hij
       have h01 : (α.toOrderHom 0).1 < (α.toOrderHom 1).1 :=
         lt_of_le_of_ne (α.toOrderHom.monotone (by decide : (0 : Fin 3) ≤ 1)) h.1
       have h12 : (α.toOrderHom 1).1 < (α.toOrderHom 2).1 :=
         lt_of_le_of_ne (α.toOrderHom.monotone (by decide : (1 : Fin 3) ≤ 2)) h.2
       have hij' : (α.toOrderHom i).1 = (α.toOrderHom j).1 := congrArg Fin.val hij
       have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
       fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, h2] at hij' ⊢ <;>
         first | rfl | omega
     rcases hnot with h1 | h2
     · rw [h1]; exact triZ2_diag_left m mask _ _
     · rw [h2]; exact triZ2_diag_right m mask _ _,
   fun γ => by
     rw [Fin.sum_univ_four]
     exact triZ2_cocycle m mask
       (γ.toOrderHom 0).1 (γ.toOrderHom 1).1 (γ.toOrderHom 2).1 (γ.toOrderHom 3).1⟩

private def triH {m : ℕ} (a b c : Fin (m + 1)) (hab : a ≤ b) (hbc : b ≤ c) :
    SimplexCategory.mk 2 ⟶ SimplexCategory.mk m :=
  SimplexCategory.mkHom
    ⟨fun i => if i.1 = 0 then a else if i.1 = 1 then b else c, by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [le_trans hab hbc]⟩

private def tri3012 : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 3 := triH 0 1 2 (by decide) (by decide)
private def tri3013 : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 3 := triH 0 1 3 (by decide) (by decide)
private def tri3023 : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 3 := triH 0 2 3 (by decide) (by decide)
private def tri3123 : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 3 := triH 1 2 3 (by decide) (by decide)

private def enc3 (c : EMCocycle 2 3) : Fin 8 :=
  ⟨(if c.1 tri3012 = 0 then 0 else 1) +
   2 * (if c.1 tri3013 = 0 then 0 else 1) +
   4 * (if c.1 tri3023 = 0 then 0 else 1), by
     split_ifs <;> omega⟩

private lemma triZ2_3_eval (b0 b1 b2 : ZMod 2) :
    let m := (if b0 = 0 then 0 else 1) + 2 * (if b1 = 0 then 0 else 1) + 4 * (if b2 = 0 then 0 else 1)
    triZ2 3 m 0 1 2 = b0 ∧ triZ2 3 m 0 1 3 = b1 ∧ triZ2 3 m 0 2 3 = b2 ∧
      triZ2 3 m 1 2 3 = b0 + b1 + b2 := by
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> decide

private lemma mkS3_enc3 (c : EMCocycle 2 3) : mkS 3 (enc3 c).1 = c := by
  apply Subtype.ext; funext α
  have h01 : α.toOrderHom 0 ≤ α.toOrderHom 1 := α.toOrderHom.monotone (by decide)
  have h12 : α.toOrderHom 1 ≤ α.toOrderHom 2 := α.toOrderHom.monotone (by decide)
  have hα : α = triH (α.toOrderHom 0) (α.toOrderHom 1) (α.toOrderHom 2) h01 h12 := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
  have hcoc := c.2.2 (𝟙 (SimplexCategory.mk 3))
  rw [Fin.sum_univ_four] at hcoc
  have hf0 : SimplexCategory.δ (0 : Fin 4) ≫ 𝟙 (SimplexCategory.mk 3) = tri3123 := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
  have hf1 : SimplexCategory.δ (1 : Fin 4) ≫ 𝟙 (SimplexCategory.mk 3) = tri3023 := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
  have hf2 : SimplexCategory.δ (2 : Fin 4) ≫ 𝟙 (SimplexCategory.mk 3) = tri3013 := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
  have hf3 : SimplexCategory.δ (3 : Fin 4) ≫ 𝟙 (SimplexCategory.mk 3) = tri3012 := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
  rw [hf0, hf1, hf2, hf3] at hcoc
  have h123 : c.1 tri3123 = c.1 tri3012 + c.1 tri3013 + c.1 tri3023 := by
    calc c.1 tri3123 = c.1 tri3123 + (c.1 tri3023 + c.1 tri3023) +
          (c.1 tri3013 + c.1 tri3013) + (c.1 tri3012 + c.1 tri3012) := by
            simp [CharTwo.add_self_eq_zero]
      _ = (c.1 tri3123 + c.1 tri3023 + c.1 tri3013 + c.1 tri3012) +
          (c.1 tri3012 + c.1 tri3013 + c.1 tri3023) := by abel
      _ = c.1 tri3012 + c.1 tri3013 + c.1 tri3023 := by rw [hcoc, zero_add]
  have hev := triZ2_3_eval (c.1 tri3012) (c.1 tri3013) (c.1 tri3023)
  rw [hα]
  generalize ha : α.toOrderHom 0 = a at h01
  generalize hb : α.toOrderHom 1 = b at h01 h12
  generalize hd : α.toOrderHom 2 = d at h12
  have hdeg : ∀ (x y z : Fin 4) (hxy : x ≤ y) (hyz : y ≤ z), (x = y ∨ y = z) →
      c.1 (triH x y z hxy hyz) = 0 := fun x y z hxy hyz h =>
    c.2.1 _ fun hinj => by
      rcases h with rfl | rfl
      · exact absurd (hinj (a₁ := (0 : Fin 3)) (a₂ := 1) rfl) (by decide)
      · exact absurd (hinj (a₁ := (1 : Fin 3)) (a₂ := 2) rfl) (by decide)
  change triZ2 3 (enc3 c).1 a.1 b.1 d.1 = c.1 (triH a b d h01 h12)
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    first
    | exact absurd h01 (by decide)
    | exact absurd h12 (by decide)
    | (rw [hdeg _ _ _ _ _ (Or.inl rfl)]; exact triZ2_diag_left 3 _ _ _)
    | (rw [hdeg _ _ _ _ _ (Or.inr rfl)]; exact triZ2_diag_right 3 _ _ _)
    | exact hev.1
    | exact hev.2.1
    | exact hev.2.2.1
    | (change triZ2 3 _ 1 2 3 = c.1 tri3123; rw [h123]; exact hev.2.2.2)

private lemma face4_mkS (t : ℕ) (i : Fin 5) (u : Fin 8)
    (h : enc3 ((emSimpSet 2).map (SimplexCategory.δ i) (mkS 4 t)) = u) :
    (emSimpSet 2).map (SimplexCategory.δ i) (mkS 4 t) = mkS 3 u.1 := by
  rw [← mkS3_enc3 ((emSimpSet 2).map (SimplexCategory.δ i) (mkS 4 t)), h]

private lemma cocycle3_eq_zero_of_at2 (φ : LinearMap.ker (simpCoboundary (emSimpSet 2) 3))
    (h2 : φ.1 (mkS 3 2) = 0) : φ = 0 := by
  let v : Fin 8 → ZMod 2 := fun u => φ.1 (mkS 3 u.1)
  have hrel : ∀ (t : ℕ) (f0 f1 f2 f3 f4 : Fin 8),
      enc3 ((emSimpSet 2).map (SimplexCategory.δ (0 : Fin 5)) (mkS 4 t)) = f0 →
      enc3 ((emSimpSet 2).map (SimplexCategory.δ (1 : Fin 5)) (mkS 4 t)) = f1 →
      enc3 ((emSimpSet 2).map (SimplexCategory.δ (2 : Fin 5)) (mkS 4 t)) = f2 →
      enc3 ((emSimpSet 2).map (SimplexCategory.δ (3 : Fin 5)) (mkS 4 t)) = f3 →
      enc3 ((emSimpSet 2).map (SimplexCategory.δ (4 : Fin 5)) (mkS 4 t)) = f4 →
      v f0 + v f1 + v f2 + v f3 + v f4 = 0 := by
    intro t f0 f1 f2 f3 f4 hf0 hf1 hf2 hf3 hf4
    have hcoc := congrFun φ.2 (mkS 4 t)
    change ∑ i : Fin 5, φ.1 ((emSimpSet 2).map (SimplexCategory.δ i) (mkS 4 t)) = 0 at hcoc
    rw [Fin.sum_univ_five] at hcoc
    rw [face4_mkS t 0 f0 hf0, face4_mkS t 1 f1 hf1, face4_mkS t 2 f2 hf2,
      face4_mkS t 3 f3 hf3, face4_mkS t 4 f4 hf4] at hcoc
    exact hcoc
  have hv0 : v 0 = 0 := by
    have h := hrel 0 0 0 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    generalize hx : v 0 = x at h ⊢; fin_cases x <;> first | rfl | exact absurd h (by decide)
  have hv3 : v 3 = 0 := by
    have h := hrel 1 3 0 0 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    calc v 3 = v 3 + (v 0 + v 0) + (v 1 + v 1) := by simp [CharTwo.add_self_eq_zero]
      _ = v 3 + v 0 + v 0 + v 1 + v 1 := by abel
      _ = 0 := h
  have hv6 : v 6 = 0 := by
    have h := hrel 4 6 0 2 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    calc v 6 = v 6 + (v 0 + v 0) + (v 2 + v 2) := by simp [CharTwo.add_self_eq_zero]
      _ = v 6 + v 0 + v 2 + v 2 + v 0 := by abel
      _ = 0 := h
  have hv4 : v 4 = 0 := by
    have h := hrel 8 1 1 0 0 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    calc v 4 = (v 1 + v 1) + (v 0 + v 0) + v 4 := by simp [CharTwo.add_self_eq_zero]
      _ = v 1 + v 1 + v 0 + v 0 + v 4 := by abel
      _ = 0 := h
  have hv1 : v 1 = 0 := by
    have h := hrel 11 7 1 1 1 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    calc v 1 = (v 7 + v 7) + (v 1 + v 1) + v 1 := by simp [CharTwo.add_self_eq_zero]
      _ = v 7 + v 1 + v 1 + v 1 + v 7 := by abel
      _ = 0 := h
  have hv7 : v 7 = 0 := by
    have h := hrel 15 1 1 3 3 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    calc v 7 = (v 1 + v 1) + (v 3 + v 3) + v 7 := by simp [CharTwo.add_self_eq_zero]
      _ = v 1 + v 1 + v 3 + v 3 + v 7 := by abel
      _ = 0 := h
  have hv2 : v 2 = 0 := h2
  have hv5 : v 5 = 0 := by
    have h := hrel 9 2 1 0 1 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hv2, hv1, hv0] at h; simpa using h
  apply Subtype.ext; funext c
  rw [← mkS3_enc3 c]
  change v (enc3 c) = 0
  generalize hu : enc3 c = u
  fin_cases u <;> assumption

theorem emSpace2_H3_dim_le_one (x y : SingCohomology (emSpace 2) 3) (hy : y ≠ 0) :
    x = 0 ∨ x = y := by
  have hiso := geomRealCohomIso (emSimpSet 2) 3
  let sx := geomRealUnitCohom (emSimpSet 2) 3 x
  let sy := geomRealUnitCohom (emSimpSet 2) 3 y
  have hsy : sy ≠ 0 := fun h0 => hy (hiso.1 (by rw [map_zero]; exact h0))
  obtain ⟨φx, hφx⟩ := Submodule.Quotient.mk_surjective _ sx
  obtain ⟨φy, hφy⟩ := Submodule.Quotient.mk_surjective _ sy
  have hLy : φy.1 (mkS 3 2) ≠ 0 := fun h0 =>
    hsy (by rw [← hφy, cocycle3_eq_zero_of_at2 φy h0]; rfl)
  have hLy1 : φy.1 (mkS 3 2) = 1 := by
    generalize hv : φy.1 (mkS 3 2) = v at hLy; fin_cases v
    · exact absurd rfl hLy
    · rfl
  generalize hvx : φx.1 (mkS 3 2) = vx
  fin_cases vx
  · left; apply hiso.1; rw [map_zero]; change sx = 0
    rw [← hφx, cocycle3_eq_zero_of_at2 φx hvx]; rfl
  · right; apply hiso.1
    have hsum : (φx + φy).1 (mkS 3 2) = 0 := by
      change φx.1 (mkS 3 2) + φy.1 (mkS 3 2) = 0; rw [hvx, hLy1]; decide
    have hq0 : sx + sy = 0 := by
      rw [← hφx, ← hφy, ← Submodule.Quotient.mk_add, cocycle3_eq_zero_of_at2 _ hsum]; rfl
    have h2 : sy + sy = 0 := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [← one_smul (ZMod 2) sy, ← add_smul, h11, zero_smul]
    calc sx = sx + 0 := (add_zero _).symm
      _ = sx + (sy + sy) := by rw [h2]
      _ = (sx + sy) + sy := by abel
      _ = sy := by rw [hq0, zero_add]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.EM2Deg13
