import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInj.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5.Sq2Sq1Nonzero

/-!
# Degree-4 Cohomology of `K(ℤ₂, 2)` and Suspension Consequences

Proves `dim H^4(emSpace 2; ℤ₂) ≤ 1` directly on the finite normalized simplicial cochain
complex of `emSimpSet 2` (64 4-simplices, 23 degenerate, 41 nondegenerate, `dim B^4 = 3`,
`dim Z^4 = 4`), then applies `emSpaceSuspInj` in the stable range (`5 ≤ 5` and `6 ≤ 7`)
together with `sq2_iota3_ne_zero` and `sq2_iota4_ne_zero` to obtain:
- `emSpace3_H5_span`: `H^5(K(ℤ₂, 3); ℤ₂) = ℤ₂ · Sq^2(ι_3)`
- `emSpace4_H6_span`: `H^6(K(ℤ₂, 4); ℤ₂) = ℤ₂ · Sq^2(ι_4)`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit

/-! ### Part 1: Bit-encoded cocycles on `Δ^3`, `Δ^4`, `Δ^5` -/
private def bitZ2 (n k : ℕ) : ZMod 2 := if n.testBit k then 1 else 0

private def pairIdx (k a b : ℕ) : ℕ :=
  match k with
  | 3 => match a, b with | 1, 2 => 0 | 1, 3 => 1 | 2, 3 => 2 | _, _ => 0
  | 4 => match a, b with | 1, 2 => 0 | 1, 3 => 1 | 1, 4 => 2 | 2, 3 => 3 | 2, 4 => 4 | 3, 4 => 5 | _, _ => 0
  | 5 => match a, b with
    | 1, 2 => 0 | 1, 3 => 1 | 1, 4 => 2 | 1, 5 => 3 | 2, 3 => 4
    | 2, 4 => 5 | 2, 5 => 6 | 3, 4 => 7 | 3, 5 => 8 | 4, 5 => 9 | _, _ => 0
  | _ => 0

private def edgeVal (k n : ℕ) (a b : Fin (k + 1)) : ZMod 2 :=
  if 0 < a.1 ∧ a.1 < b.1 then bitZ2 n (pairIdx k a.1 b.1) else 0

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

private def mkEM2 (k n : ℕ) : EMCocycle 2 k :=
  ⟨fun α =>
    let a := α.toOrderHom 0; let b := α.toOrderHom 1; let c := α.toOrderHom 2
    if a < b ∧ b < c then edgeVal k n a b + edgeVal k n a c + edgeVal k n b c else 0,
   ⟨fun α hα => by
      dsimp only; split_ifs with h
      · exfalso; apply hα
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all only [Fin.isValue]
        · exact absurd hij (ne_of_lt h.1)
        · exact absurd hij (ne_of_lt (lt_trans h.1 h.2))
        · exact absurd hij.symm (ne_of_lt h.1)
        · exact absurd hij (ne_of_lt h.2)
        · exact absurd hij.symm (ne_of_lt (lt_trans h.1 h.2))
        · exact absurd hij.symm (ne_of_lt h.2)
      · rfl,
    fun γ => by
      have h01 : γ.toOrderHom 0 ≤ γ.toOrderHom 1 := γ.toOrderHom.monotone (by decide)
      have h12 : γ.toOrderHom 1 ≤ γ.toOrderHom 2 := γ.toOrderHom.monotone (by decide)
      have h23 : γ.toOrderHom 2 ≤ γ.toOrderHom 3 := γ.toOrderHom.monotone (by decide)
      set x0 := γ.toOrderHom 0; set x1 := γ.toOrderHom 1
      set x2 := γ.toOrderHom 2; set x3 := γ.toOrderHom 3
      rw [Fin.sum_univ_four]
      change (if x1 < x2 ∧ x2 < x3 then edgeVal k n x1 x2 + edgeVal k n x1 x3 + edgeVal k n x2 x3 else 0) +
        (if x0 < x2 ∧ x2 < x3 then edgeVal k n x0 x2 + edgeVal k n x0 x3 + edgeVal k n x2 x3 else 0) +
        (if x0 < x1 ∧ x1 < x3 then edgeVal k n x0 x1 + edgeVal k n x0 x3 + edgeVal k n x1 x3 else 0) +
        (if x0 < x1 ∧ x1 < x2 then edgeVal k n x0 x1 + edgeVal k n x0 x2 + edgeVal k n x1 x2 else 0) = 0
      rcases lt_or_eq_of_le h01 with h01' | h01'
      · rcases lt_or_eq_of_le h12 with h12' | h12'
        · rcases lt_or_eq_of_le h23 with h23' | h23'
          · have h02' : x0 < x2 := lt_trans h01' h12'
            have h13' : x1 < x3 := lt_trans h12' h23'
            simp only [h01', h12', h23', h02', h13', and_self, ↓reduceIte]
            have hz : ∀ u : ZMod 2, u + u = 0 := zmod2_add_self
            linear_combination hz (edgeVal k n x0 x1) + hz (edgeVal k n x0 x2) +
              hz (edgeVal k n x0 x3) + hz (edgeVal k n x1 x2) +
              hz (edgeVal k n x1 x3) + hz (edgeVal k n x2 x3)
          · rw [h23']
            simp only [lt_irrefl, and_false, false_and, ↓reduceIte, zero_add, add_zero]
            by_cases h : x0 < x1 ∧ x1 < x3
            · simp only [h, ↓reduceIte]; exact zmod2_add_self _
            · simp only [h, ↓reduceIte, add_zero]
        · rw [h12']
          simp only [lt_irrefl, and_false, false_and, ↓reduceIte, zero_add, add_zero]
          by_cases h : x0 < x2 ∧ x2 < x3
          · simp only [h, ↓reduceIte]; exact zmod2_add_self _
          · simp only [h, ↓reduceIte, add_zero]
      · rw [h01']
        simp only [lt_irrefl, false_and, ↓reduceIte, add_zero]
        by_cases h : x1 < x2 ∧ x2 < x3
        · simp only [h, ↓reduceIte]; exact zmod2_add_self _
        · simp only [h, ↓reduceIte, add_zero]⟩⟩

private def mk2Hom {k : ℕ} (a b c : Fin (k + 1)) (hab : a ≤ b) (hbc : b ≤ c) :
    SimplexCategory.mk 2 ⟶ SimplexCategory.mk k :=
  SimplexCategory.Hom.mk ⟨![a, b, c], fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [le_trans hab hbc]⟩

private def mk3Hom {k : ℕ} (a b c d : Fin (k + 1)) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    SimplexCategory.mk 3 ⟶ SimplexCategory.mk k :=
  SimplexCategory.Hom.mk ⟨![a, b, c, d], fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [le_trans hab hbc, le_trans hbc hcd, le_trans hab (le_trans hbc hcd)]⟩

private def code4 (c : EMCocycle 2 4) : Fin 64 :=
  ⟨(if c.1 (mk2Hom 0 1 2 (by decide) (by decide)) = 1 then 1 else 0) +
   (if c.1 (mk2Hom 0 1 3 (by decide) (by decide)) = 1 then 2 else 0) +
   (if c.1 (mk2Hom 0 1 4 (by decide) (by decide)) = 1 then 4 else 0) +
   (if c.1 (mk2Hom 0 2 3 (by decide) (by decide)) = 1 then 8 else 0) +
   (if c.1 (mk2Hom 0 2 4 (by decide) (by decide)) = 1 then 16 else 0) +
   (if c.1 (mk2Hom 0 3 4 (by decide) (by decide)) = 1 then 32 else 0), by
   split_ifs <;> omega⟩

private lemma zmod2_eq_if (x : ZMod 2) : (if x = 1 then (1 : ZMod 2) else 0) = x := by
  fin_cases x <;> decide

private lemma emCocycle_eq_of_zero_vals {k : ℕ} {c₁ c₂ : EMCocycle 2 k}
    (h : ∀ (a b : Fin (k + 1)) (ha : 0 < a) (hab : a < b),
      c₁.1 (mk2Hom 0 a b (le_of_lt ha) (le_of_lt hab)) =
      c₂.1 (mk2Hom 0 a b (le_of_lt ha) (le_of_lt hab))) : c₁ = c₂ := by
  apply Subtype.ext; funext α
  let x := α.toOrderHom 0; let y := α.toOrderHom 1; let z := α.toOrderHom 2
  have hxy : x ≤ y := α.toOrderHom.monotone (by decide)
  have hyz : y ≤ z := α.toOrderHom.monotone (by decide)
  by_cases hinj : x < y ∧ y < z
  · have hα : α = mk2Hom x y z hxy hyz := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      fin_cases i <;> rfl
    rw [hα]
    by_cases hx0 : x = 0
    · have h0y : 0 < y := hx0 ▸ hinj.1
      have hmk : mk2Hom x y z hxy hyz = mk2Hom 0 y z (le_of_lt h0y) (le_of_lt hinj.2) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        fin_cases i <;> simp [mk2Hom, hx0]
      rw [hmk]
      exact h y z h0y hinj.2
    · have hxpos : 0 < x := Fin.pos_of_ne_zero hx0
      have hc1 := c₁.2.2 (mk3Hom 0 x y z (le_of_lt hxpos) hxy hyz)
      have hc2 := c₂.2.2 (mk3Hom 0 x y z (le_of_lt hxpos) hxy hyz)
      rw [Fin.sum_univ_four] at hc1 hc2
      have hf0 : SimplexCategory.δ (0 : Fin 4) ≫ mk3Hom 0 x y z (le_of_lt hxpos) hxy hyz = mk2Hom x y z hxy hyz := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
      have hf1 : SimplexCategory.δ (1 : Fin 4) ≫ mk3Hom 0 x y z (le_of_lt hxpos) hxy hyz = mk2Hom 0 y z (le_of_lt (lt_trans hxpos hinj.1)) hyz := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
      have hf2 : SimplexCategory.δ (2 : Fin 4) ≫ mk3Hom 0 x y z (le_of_lt hxpos) hxy hyz = mk2Hom 0 x z (le_of_lt hxpos) (le_trans hxy hyz) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
      have hf3 : SimplexCategory.δ (3 : Fin 4) ≫ mk3Hom 0 x y z (le_of_lt hxpos) hxy hyz = mk2Hom 0 x y (le_of_lt hxpos) hxy := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
      rw [hf0, hf1, hf2, hf3] at hc1 hc2
      rw [h y z (lt_trans hxpos hinj.1) hinj.2, h x z hxpos (lt_trans hinj.1 hinj.2), h x y hxpos hinj.1] at hc1
      linear_combination hc1 - hc2
  · have hni : ¬ Function.Injective α.toOrderHom := by
      intro hi; apply hinj
      exact ⟨lt_of_le_of_ne hxy (fun heq => absurd (hi heq) (by decide)),
             lt_of_le_of_ne hyz (fun heq => absurd (hi heq) (by decide))⟩
    rw [c₁.2.1 α hni, c₂.2.1 α hni]

private lemma mkEM2_4_bits : ∀ (j : Fin 6) (v0 v1 v2 v3 v4 v5 : ZMod 2),
    (mkEM2 4 ((if v0 = 1 then 1 else 0) + (if v1 = 1 then 2 else 0) +
      (if v2 = 1 then 4 else 0) + (if v3 = 1 then 8 else 0) +
      (if v4 = 1 then 16 else 0) + (if v5 = 1 then 32 else 0))).1 (match j with
      | 0 => mk2Hom 0 1 2 (by decide) (by decide)
      | 1 => mk2Hom 0 1 3 (by decide) (by decide)
      | 2 => mk2Hom 0 1 4 (by decide) (by decide)
      | 3 => mk2Hom 0 2 3 (by decide) (by decide)
      | 4 => mk2Hom 0 2 4 (by decide) (by decide)
      | 5 => mk2Hom 0 3 4 (by decide) (by decide)) =
    ![v0, v1, v2, v3, v4, v5] j := by
  decide

private lemma mkEM2_4_code4 (c : EMCocycle 2 4) : mkEM2 4 (code4 c).1 = c := by
  apply emCocycle_eq_of_zero_vals
  intro a b ha hab
  have hbit := fun j => mkEM2_4_bits j
    (c.1 (mk2Hom 0 1 2 (by decide) (by decide)))
    (c.1 (mk2Hom 0 1 3 (by decide) (by decide)))
    (c.1 (mk2Hom 0 1 4 (by decide) (by decide)))
    (c.1 (mk2Hom 0 2 3 (by decide) (by decide)))
    (c.1 (mk2Hom 0 2 4 (by decide) (by decide)))
    (c.1 (mk2Hom 0 3 4 (by decide) (by decide)))
  fin_cases a <;> fin_cases b <;>
    first | exact absurd ha (by decide) | exact absurd hab (by decide)
          | exact hbit 0 | exact hbit 1 | exact hbit 2 | exact hbit 3 | exact hbit 4 | exact hbit 5

/-! ### Part 2: Computable face & degeneracy tables + 37-step unit propagation -/
private def evalC5 (s : Fin 1024) (x y z : Fin 6) : Bool :=
  if x < y ∧ y < z then
    Bool.xor
      (Bool.xor (if 0 < x.1 then s.1.testBit (pairIdx 5 x.1 y.1) else false)
                (if 0 < x.1 then s.1.testBit (pairIdx 5 x.1 z.1) else false))
      (s.1.testBit (pairIdx 5 y.1 z.1))
  else false

private def face5Idx (s : Fin 1024) (i : Fin 6) : Fin 64 :=
  let v : Fin 5 → Fin 6 := fun j => i.succAbove j
  ⟨(if evalC5 s (v 0) (v 1) (v 2) then 1 else 0) +
   (if evalC5 s (v 0) (v 1) (v 3) then 2 else 0) +
   (if evalC5 s (v 0) (v 1) (v 4) then 4 else 0) +
   (if evalC5 s (v 0) (v 2) (v 3) then 8 else 0) +
   (if evalC5 s (v 0) (v 2) (v 4) then 16 else 0) +
   (if evalC5 s (v 0) (v 3) (v 4) then 32 else 0), by split_ifs <;> omega⟩

private def evalC3 (b3 : Fin 8) (x y z : Fin 4) : Bool :=
  if x < y ∧ y < z then
    Bool.xor
      (Bool.xor (if 0 < x.1 then b3.1.testBit (pairIdx 3 x.1 y.1) else false)
                (if 0 < x.1 then b3.1.testBit (pairIdx 3 x.1 z.1) else false))
      (b3.1.testBit (pairIdx 3 y.1 z.1))
  else false

private def sigma3to4Idx (p : Fin 4) (b3 : Fin 8) : Fin 64 :=
  let v : Fin 5 → Fin 4 := fun j => p.predAbove j
  ⟨(if evalC3 b3 (v 0) (v 1) (v 2) then 1 else 0) +
   (if evalC3 b3 (v 0) (v 1) (v 3) then 2 else 0) +
   (if evalC3 b3 (v 0) (v 1) (v 4) then 4 else 0) +
   (if evalC3 b3 (v 0) (v 2) (v 3) then 8 else 0) +
   (if evalC3 b3 (v 0) (v 2) (v 4) then 16 else 0) +
   (if evalC3 b3 (v 0) (v 3) (v 4) then 32 else 0), by split_ifs <;> omega⟩

private lemma code4_face5 (s : Fin 1024) (i : Fin 6) :
    code4 ((emSimpSet 2).map (SimplexCategory.δ i) (mkEM2 5 s.1)) = face5Idx s i := by
  have hval : ∀ (a b : Fin 5) (ha : (0 : Fin 5) < a) (hab : a < b),
      ((emSimpSet 2).map (SimplexCategory.δ i) (mkEM2 5 s.1)).1
        (mk2Hom 0 a b (le_of_lt ha) (le_of_lt hab)) =
      (if evalC5 s (i.succAbove 0) (i.succAbove a) (i.succAbove b) then 1 else 0) := by
    intro a b ha hab
    have h0a : i.succAbove 0 < i.succAbove a := Fin.succAbove_lt_succAbove_iff.mpr ha
    have hab' : i.succAbove a < i.succAbove b := Fin.succAbove_lt_succAbove_iff.mpr hab
    change (if i.succAbove 0 < i.succAbove a ∧ i.succAbove a < i.succAbove b then
        edgeVal 5 s.1 (i.succAbove 0) (i.succAbove a) +
        edgeVal 5 s.1 (i.succAbove 0) (i.succAbove b) +
        edgeVal 5 s.1 (i.succAbove a) (i.succAbove b) else 0) = _
    simp only [h0a, hab', and_self, ↓reduceIte, evalC5, edgeVal, bitZ2]
    have ha_pos : 0 < (i.succAbove a).1 := by
      have := h0a; omega
    have h0a_nat : (i.succAbove 0).1 < (i.succAbove a).1 := h0a
    have hab_nat : (i.succAbove a).1 < (i.succAbove b).1 := hab'
    have h0b : (i.succAbove 0).1 < (i.succAbove b).1 := lt_trans h0a hab'
    simp only [h0a, hab', h0a_nat, hab_nat, h0b, ha_pos, and_self, ↓reduceIte]
    by_cases h0pos : 0 < (i.succAbove 0).1
    · simp only [h0pos, true_and, ↓reduceIte]
      cases s.1.testBit (pairIdx 5 (i.succAbove 0).1 (i.succAbove a).1) <;>
      cases s.1.testBit (pairIdx 5 (i.succAbove 0).1 (i.succAbove b).1) <;>
      cases s.1.testBit (pairIdx 5 (i.succAbove a).1 (i.succAbove b).1) <;> decide
    · simp only [h0pos, false_and, ↓reduceIte, Bool.false_xor, zero_add]
  apply Fin.ext
  simp only [code4, face5Idx,
    hval 1 2 (by decide) (by decide), hval 1 3 (by decide) (by decide),
    hval 1 4 (by decide) (by decide), hval 2 3 (by decide) (by decide),
    hval 2 4 (by decide) (by decide), hval 3 4 (by decide) (by decide)]
  cases evalC5 s (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) <;>
  cases evalC5 s (i.succAbove 0) (i.succAbove 1) (i.succAbove 3) <;>
  cases evalC5 s (i.succAbove 0) (i.succAbove 1) (i.succAbove 4) <;>
  cases evalC5 s (i.succAbove 0) (i.succAbove 2) (i.succAbove 3) <;>
  cases evalC5 s (i.succAbove 0) (i.succAbove 2) (i.succAbove 4) <;>
  cases evalC5 s (i.succAbove 0) (i.succAbove 3) (i.succAbove 4) <;> decide

private lemma code4_sigma3 (p : Fin 4) (b3 : Fin 8) :
    code4 ((emSimpSet 2).map (SimplexCategory.σ p) (mkEM2 3 b3.1)) = sigma3to4Idx p b3 := by
  have hval : ∀ (a b : Fin 5) (ha : (0 : Fin 5) < a) (hab : a < b),
      ((emSimpSet 2).map (SimplexCategory.σ p) (mkEM2 3 b3.1)).1
        (mk2Hom 0 a b (le_of_lt ha) (le_of_lt hab)) =
      (if evalC3 b3 (p.predAbove 0) (p.predAbove a) (p.predAbove b) then 1 else 0) := by
    intro a b ha hab
    change (if p.predAbove 0 < p.predAbove a ∧ p.predAbove a < p.predAbove b then
        edgeVal 3 b3.1 (p.predAbove 0) (p.predAbove a) +
        edgeVal 3 b3.1 (p.predAbove 0) (p.predAbove b) +
        edgeVal 3 b3.1 (p.predAbove a) (p.predAbove b) else 0) = _
    by_cases hlt : p.predAbove 0 < p.predAbove a ∧ p.predAbove a < p.predAbove b
    · simp only [hlt, ↓reduceIte, evalC3, edgeVal, bitZ2]
      have ha_pos : 0 < (p.predAbove a).1 := by have := hlt.1; omega
      have h0a_nat : (p.predAbove 0).1 < (p.predAbove a).1 := hlt.1
      have hab_nat : (p.predAbove a).1 < (p.predAbove b).1 := hlt.2
      have h0b : (p.predAbove 0).1 < (p.predAbove b).1 := lt_trans hlt.1 hlt.2
      simp only [hlt.1, hlt.2, h0a_nat, hab_nat, h0b, ha_pos, and_self, ↓reduceIte]
      by_cases h0pos : 0 < (p.predAbove 0).1
      · simp only [h0pos, true_and, ↓reduceIte]
        cases b3.1.testBit (pairIdx 3 (p.predAbove 0).1 (p.predAbove a).1) <;>
        cases b3.1.testBit (pairIdx 3 (p.predAbove 0).1 (p.predAbove b).1) <;>
        cases b3.1.testBit (pairIdx 3 (p.predAbove a).1 (p.predAbove b).1) <;> decide
      · simp only [h0pos, false_and, ↓reduceIte, Bool.false_xor, zero_add]
    · simp only [hlt, ↓reduceIte, evalC3]; rfl
  apply Fin.ext
  simp only [code4, sigma3to4Idx,
    hval 1 2 (by decide) (by decide), hval 1 3 (by decide) (by decide),
    hval 1 4 (by decide) (by decide), hval 2 3 (by decide) (by decide),
    hval 2 4 (by decide) (by decide), hval 3 4 (by decide) (by decide)]
  cases evalC3 b3 (p.predAbove 0) (p.predAbove 1) (p.predAbove 2) <;>
  cases evalC3 b3 (p.predAbove 0) (p.predAbove 1) (p.predAbove 3) <;>
  cases evalC3 b3 (p.predAbove 0) (p.predAbove 1) (p.predAbove 4) <;>
  cases evalC3 b3 (p.predAbove 0) (p.predAbove 2) (p.predAbove 3) <;>
  cases evalC3 b3 (p.predAbove 0) (p.predAbove 2) (p.predAbove 4) <;>
  cases evalC3 b3 (p.predAbove 0) (p.predAbove 3) (p.predAbove 4) <;> decide

private lemma isDegenerate_sigma3to4Idx (p : Fin 4) (b3 : Fin 8) :
    IsDegenerate (emSimpSet 2) (mkEM2 4 (sigma3to4Idx p b3).1) := by
  refine ⟨3, SimplexCategory.σ p, mkEM2 3 b3.1, by decide, ?_⟩
  rw [← mkEM2_4_code4 ((emSimpSet 2).map (SimplexCategory.σ p) (mkEM2 3 b3.1)), code4_sigma3]

private def applyPropStep (mask : List (Fin 64)) (step : Fin 1024 × Fin 64) : List (Fin 64) :=
  let fs := (List.finRange 6).map (face5Idx step.1)
  if fs.all (fun v => v == step.2 || mask.any (· == v)) &&
     (fs.countP (fun v => v == step.2) % 2 == 1) then
    step.2 :: mask
  else mask

private def propSteps : List (Fin 1024 × Fin 64) :=
  [(20, 43), (24, 53), (40, 54), (100, 26), (76, 22), (38, 49), (102, 18), (34, 27),
   (66, 29), (68, 46), (129, 15), (23, 11), (39, 23), (51, 9), (21, 13), (131, 35),
   (136, 60), (135, 39), (142, 38), (134, 59), (150, 58), (152, 61), (151, 47), (37, 21),
   (42, 5), (5, 45), (25, 50), (22, 14), (33, 17), (43, 19), (35, 28), (52, 41),
   (130, 34), (132, 36), (138, 37), (166, 57), (184, 63)]

private def maskFree : List (Fin 64) := [12, 44, 2, 33]

private def maskInit : List (Fin 64) :=
  ((List.finRange 4).flatMap fun p => (List.finRange 8).map (sigma3to4Idx p)) ++ maskFree

set_option maxRecDepth 4096 in
private lemma propSteps_complete :
    let res := propSteps.foldl applyPropStep maskInit
    (List.finRange 64).all (fun t => res.any (· == t)) = true := by
  decide

private lemma applyPropStep_sound {f : Fin 64 → ZMod 2}
    (hcoc : ∀ s : Fin 1024, (∑ i : Fin 6, f (face5Idx s i)) = 0)
    (mask : List (Fin 64)) (hmask : ∀ t : Fin 64, t ∈ mask → f t = 0)
    (step : Fin 1024 × Fin 64) :
    ∀ t : Fin 64, t ∈ applyPropStep mask step → f t = 0 := by
  intro x hx
  dsimp only [applyPropStep] at hx
  split_ifs at hx with hcond
  · rw [List.mem_cons] at hx
    rcases hx with rfl | hm
    · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_map, List.mem_finRange, true_and,
        forall_exists_index, forall_apply_eq_imp_iff, Bool.or_eq_true, beq_iff_eq,
        List.any_eq_true] at hcond
      have hsum := hcoc step.1
      have hrew : (∑ i : Fin 6, f (face5Idx step.1 i)) =
          ∑ i : Fin 6, if face5Idx step.1 i = step.2 then f step.2 else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hi
        · rw [hi]
        · rcases hcond.1 i with heq | ⟨y, hy, hyeq⟩
          · exact absurd heq hi
          · rw [← hyeq]; exact hmask y hy
      rw [hrew, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hsum
      have hcard : (Finset.univ.filter fun i : Fin 6 => face5Idx step.1 i = step.2).card =
          ((List.finRange 6).map (face5Idx step.1)).countP (fun v => v == step.2) := by
        rw [List.countP_map, List.countP_eq_length_filter]
        have : (Finset.univ.filter fun i : Fin 6 => face5Idx step.1 i = step.2).val =
            ((List.finRange 6).filter fun i => face5Idx step.1 i == step.2) := by
          simp [Finset.filter_val, Fin.univ_def]
          have hfn : (fun b : Fin 6 => decide (face5Idx step.1 b = step.2)) =
              (fun i : Fin 6 => face5Idx step.1 i == step.2) := by
            funext i; rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
          rw [hfn]
        rw [Finset.card, this, Multiset.coe_card]; rfl
      rw [hcard] at hsum
      have hmod : ((((List.finRange 6).map (face5Idx step.1)).countP (fun v => v == step.2) : ℕ) : ZMod 2) = 1 := by
        rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
        exact hcond.2
      rw [hmod, one_mul] at hsum
      exact hsum
    · exact hmask x hm
  · exact hmask x hx

private lemma cocycle_zero_of_free_zero (φ : NormSimpCochain (emSimpSet 2) 4)
    (hcoc : simpCoboundary (emSimpSet 2) 4 φ.1 = 0)
    (h12 : φ.1 (mkEM2 4 12) = 0) (h44 : φ.1 (mkEM2 4 44) = 0)
    (h2 : φ.1 (mkEM2 4 2) = 0) (h33 : φ.1 (mkEM2 4 33) = 0) : φ = 0 := by
  let f : Fin 64 → ZMod 2 := fun t => φ.1 (mkEM2 4 t.1)
  have hf_coc : ∀ s : Fin 1024, (∑ i : Fin 6, f (face5Idx s i)) = 0 := by
    intro s
    have hs := congrFun hcoc (mkEM2 5 s.1)
    change ∑ i : Fin 6, φ.1 ((emSimpSet 2).map (SimplexCategory.δ i) (mkEM2 5 s.1)) = 0 at hs
    rw [← hs]; refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [f]
    rw [← code4_face5 s i, mkEM2_4_code4]
  have hinit : ∀ t : Fin 64, t ∈ maskInit → f t = 0 := by
    intro t ht
    simp only [maskInit, maskFree, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ⟨p, b3, rfl⟩ | rfl | rfl | rfl | rfl
    · exact φ.2 _ (isDegenerate_sigma3to4Idx p b3)
    · exact h12
    · exact h44
    · exact h2
    · exact h33
  have hfold : ∀ (l : List (Fin 1024 × Fin 64)) (m : List (Fin 64)),
      (∀ t : Fin 64, t ∈ m → f t = 0) →
      ∀ t : Fin 64, t ∈ l.foldl applyPropStep m → f t = 0 := by
    intro l; induction l with
    | nil => intro m hm; exact hm
    | cons hd tl ih => intro m hm; exact ih _ (applyPropStep_sound hf_coc m hm hd)
  have hall : ∀ t : Fin 64, f t = 0 := fun t => by
    have ht := (List.all_eq_true.mp propSteps_complete) t (List.mem_finRange t)
    simp only [List.any_eq_true, beq_iff_eq] at ht
    rcases ht with ⟨y, hy, rfl⟩
    exact hfold propSteps maskInit hinit y hy
  apply Subtype.ext; funext c
  rw [← mkEM2_4_code4 c]
  exact hall (code4 c)

/-! ### Part 3: Three explicit coboundaries kill 3 of the 4 free variables -/
private lemma not_isDegenerate_em3 (b3 : Fin 8) (hb : b3 = 1 ∨ b3 = 2 ∨ b3 = 7) :
    ¬ IsDegenerate (emSimpSet 2) (mkEM2 3 b3.1) := by
  rintro ⟨m, α, y, hm, hmap⟩
  have hadj : ∃ p : Fin 3, α.toOrderHom p.castSucc = α.toOrderHom p.succ := by
    by_contra h; push_neg at h
    have h01 : α.toOrderHom 0 < α.toOrderHom 1 := lt_of_le_of_ne (α.toOrderHom.monotone (by decide)) (h 0)
    have h12 : α.toOrderHom 1 < α.toOrderHom 2 := lt_of_le_of_ne (α.toOrderHom.monotone (by decide)) (h 1)
    have h23 : α.toOrderHom 2 < α.toOrderHom 3 := lt_of_le_of_ne (α.toOrderHom.monotone (by decide)) (h 2)
    have := (α.toOrderHom 3).2; simp only [SimplexCategory.len_mk] at this; omega
  obtain ⟨p, hp⟩ := hadj
  have heval : ∀ (a b c : Fin 4) (hab : a ≤ b) (hbc : b ≤ c),
      (mkEM2 3 b3.1).1 (mk2Hom a b c hab hbc) = y.1 (mk2Hom a b c hab hbc ≫ α) := fun a b c hab hbc => by
    rw [← hmap]; rfl
  have hv012 : (mkEM2 3 b3.1).1 (mk2Hom 0 1 2 (by decide) (by decide)) =
      (if b3 = 1 ∨ b3 = 7 then 1 else 0) := by rcases hb with rfl | rfl | rfl <;> decide
  have hv013 : (mkEM2 3 b3.1).1 (mk2Hom 0 1 3 (by decide) (by decide)) =
      (if b3 = 2 ∨ b3 = 7 then 1 else 0) := by rcases hb with rfl | rfl | rfl <;> decide
  have hv023 : (mkEM2 3 b3.1).1 (mk2Hom 0 2 3 (by decide) (by decide)) =
      (if b3 = 7 then 1 else 0) := by rcases hb with rfl | rfl | rfl <;> decide
  fin_cases p
  · have h012 : (mkEM2 3 b3.1).1 (mk2Hom 0 1 2 (by decide) (by decide)) = 0 := by
      rw [heval]; exact y.2.1 _ fun hi =>
        absurd (hi (show (mk2Hom 0 1 2 (by decide) (by decide) ≫ α).toOrderHom 0 =
          (mk2Hom 0 1 2 (by decide) (by decide) ≫ α).toOrderHom 1 from hp)) (by decide)
    have h013 : (mkEM2 3 b3.1).1 (mk2Hom 0 1 3 (by decide) (by decide)) = 0 := by
      rw [heval]; exact y.2.1 _ fun hi =>
        absurd (hi (show (mk2Hom 0 1 3 (by decide) (by decide) ≫ α).toOrderHom 0 =
          (mk2Hom 0 1 3 (by decide) (by decide) ≫ α).toOrderHom 1 from hp)) (by decide)
    rw [hv012] at h012; rw [hv013] at h013
    rcases hb with rfl | rfl | rfl <;> simp at h012 h013
  · have h012 : (mkEM2 3 b3.1).1 (mk2Hom 0 1 2 (by decide) (by decide)) = 0 := by
      rw [heval]; exact y.2.1 _ fun hi =>
        absurd (hi (show (mk2Hom 0 1 2 (by decide) (by decide) ≫ α).toOrderHom 1 =
          (mk2Hom 0 1 2 (by decide) (by decide) ≫ α).toOrderHom 2 from hp)) (by decide)
    have heq : mk2Hom 0 1 3 (by decide) (by decide) ≫ α = mk2Hom 0 2 3 (by decide) (by decide) ≫ α := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i
      · rfl
      · exact hp
      · rfl
    have h13 : (mkEM2 3 b3.1).1 (mk2Hom 0 1 3 (by decide) (by decide)) =
        (mkEM2 3 b3.1).1 (mk2Hom 0 2 3 (by decide) (by decide)) := by rw [heval, heval, heq]
    rw [hv012] at h012; rw [hv013, hv023] at h13
    rcases hb with rfl | rfl | rfl <;> simp at h012 h13
  · have h023 : (mkEM2 3 b3.1).1 (mk2Hom 0 2 3 (by decide) (by decide)) = 0 := by
      rw [heval]; exact y.2.1 _ fun hi =>
        absurd (hi (show (mk2Hom 0 2 3 (by decide) (by decide) ≫ α).toOrderHom 1 =
          (mk2Hom 0 2 3 (by decide) (by decide) ≫ α).toOrderHom 2 from hp)) (by decide)
    have heq : mk2Hom 0 1 2 (by decide) (by decide) ≫ α = mk2Hom 0 1 3 (by decide) (by decide) ≫ α := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i
      · rfl
      · rfl
      · exact hp
    have h12 : (mkEM2 3 b3.1).1 (mk2Hom 0 1 2 (by decide) (by decide)) =
        (mkEM2 3 b3.1).1 (mk2Hom 0 1 3 (by decide) (by decide)) := by rw [heval, heval, heq]
    rw [hv023] at h023; rw [hv012, hv013] at h12
    rcases hb with rfl | rfl | rfl <;> simp at h023 h12

private def code3 (c : EMCocycle 2 3) : Fin 8 :=
  ⟨(if c.1 (mk2Hom 0 1 2 (by decide) (by decide)) = 1 then 1 else 0) +
   (if c.1 (mk2Hom 0 1 3 (by decide) (by decide)) = 1 then 2 else 0) +
   (if c.1 (mk2Hom 0 2 3 (by decide) (by decide)) = 1 then 4 else 0), by split_ifs <;> omega⟩

private lemma mkEM2_3_bits (j : Fin 3) (v0 v1 v2 : ZMod 2) :
    0 + 0 + bitZ2 ((if v0 = 1 then 1 else 0) + (if v1 = 1 then 2 else 0) + (if v2 = 1 then 4 else 0)) j.1 =
    ![v0, v1, v2] j := by
  decide +revert

private lemma mkEM2_3_code3 (c : EMCocycle 2 3) : mkEM2 3 (code3 c).1 = c := by
  apply emCocycle_eq_of_zero_vals; intro a b ha hab
  have hbit := fun j => mkEM2_3_bits j
    (c.1 (mk2Hom 0 1 2 (by decide) (by decide)))
    (c.1 (mk2Hom 0 1 3 (by decide) (by decide)))
    (c.1 (mk2Hom 0 2 3 (by decide) (by decide)))
  fin_cases a <;> fin_cases b <;>
    first | exact absurd ha (by decide) | exact absurd hab (by decide)
          | exact hbit 0 | exact hbit 1 | exact hbit 2

private lemma eq_mkEM2_3_iff (c : EMCocycle 2 3) (b3 : Fin 8) :
    c = mkEM2 3 b3.1 ↔ code3 c = b3 := by
  constructor
  · rintro rfl; fin_cases b3 <;> decide
  · intro h; rw [← h, mkEM2_3_code3]

private def basis3 (b3 : Fin 8) (hb : b3 = 1 ∨ b3 = 2 ∨ b3 = 7) :
    NormSimpCochain (emSimpSet 2) 3 :=
  ⟨fun c => if code3 c = b3 then 1 else 0, fun c hc => by
    dsimp only; split_ifs with h
    · rw [← eq_mkEM2_3_iff] at h; subst h; exact absurd hc (not_isDegenerate_em3 b3 hb)
    · rfl⟩

private lemma coboundary_basis3_eval (b3 : Fin 8) (hb : b3 = 1 ∨ b3 = 2 ∨ b3 = 7) (t : ℕ) :
    (simpCoboundary (emSimpSet 2) 3 (basis3 b3 hb).1) (mkEM2 4 t) =
    ∑ i : Fin 5, if code3 ((emSimpSet 2).map (SimplexCategory.δ i) (mkEM2 4 t)) = b3 then (1 : ZMod 2) else 0 :=
  rfl

private lemma normSimpCohom_em2_deg4_unique_ne_zero
    {u v : NormSimpCohomology (emSimpSet 2) 4} (hu : u ≠ 0) (hv : v ≠ 0) : u = v := by
  let L : NormSimpCochain (emSimpSet 2) 4 → ZMod 2 := fun φ =>
    φ.1 (mkEM2 4 12) + φ.1 (mkEM2 4 44) + φ.1 (mkEM2 4 2) + φ.1 (mkEM2 4 33)
  let e1 := basis3 1 (Or.inl rfl)
  let e2 := basis3 2 (Or.inr (Or.inl rfl))
  let e7 := basis3 7 (Or.inr (Or.inr rfl))
  have h1_12 : (∑ i : Fin 5, if code3 ((emSimpSet 2).map (SimplexCategory.δ i) (mkEM2 4 12)) = 1 then (1 : ZMod 2) else 0) = 1 := by decide
  have h2_12 : (∑ i : Fin 5, if code3 ((emSimpSet 2).map (SimplexCategory.δ i) (mkEM2 4 12)) = 2 then (1 : ZMod 2) else 0) = 0 := by decide
  have h7_12 : (∑ i : Fin 5, if code3 ((emSimpSet 2).map (SimplexCategory.δ i) (mkEM2 4 12)) = 7 then (1 : ZMod 2) else 0) = 1 := by decide
  have h1_44 : (∑ i : Fin 5, if code3 ((emSimpSet 2).map (SimplexCategory.δ i) (mkEM2 4 44)) = 1 then (1 : ZMod 2) else 0) = 0 := by decide
  have h2_44 : (∑ i : Fin 5, if code3 ((emSimpSet 2).map (SimplexCategory.δ i) (mkEM2 4 44)) = 2 then (1 : ZMod 2) else 0) = 1 := by decide
  have h7_44 : (∑ i : Fin 5, if code3 ((emSimpSet 2).map (SimplexCategory.δ i) (mkEM2 4 44)) = 7 then (1 : ZMod 2) else 0) = 0 := by decide
  have h1_2  : (∑ i : Fin 5, if code3 ((emSimpSet 2).map (SimplexCategory.δ i) (mkEM2 4 2))  = 1 then (1 : ZMod 2) else 0) = 1 := by decide
  have h2_2  : (∑ i : Fin 5, if code3 ((emSimpSet 2).map (SimplexCategory.δ i) (mkEM2 4 2))  = 2 then (1 : ZMod 2) else 0) = 1 := by decide
  have h7_2  : (∑ i : Fin 5, if code3 ((emSimpSet 2).map (SimplexCategory.δ i) (mkEM2 4 2))  = 7 then (1 : ZMod 2) else 0) = 0 := by decide
  have h1_33 : (∑ i : Fin 5, if code3 ((emSimpSet 2).map (SimplexCategory.δ i) (mkEM2 4 33)) = 1 then (1 : ZMod 2) else 0) = 0 := by decide
  have h2_33 : (∑ i : Fin 5, if code3 ((emSimpSet 2).map (SimplexCategory.δ i) (mkEM2 4 33)) = 2 then (1 : ZMod 2) else 0) = 0 := by decide
  have h7_33 : (∑ i : Fin 5, if code3 ((emSimpSet 2).map (SimplexCategory.δ i) (mkEM2 4 33)) = 7 then (1 : ZMod 2) else 0) = 1 := by decide
  have hkill : ∀ (c : LinearMap.ker (normSimpCoboundary (emSimpSet 2) 4)),
      L c.1 = 0 → (Submodule.Quotient.mk c : NormSimpCohomology (emSimpSet 2) 4) = 0 := by
    intro c hL
    rw [Submodule.Quotient.mk_eq_zero]
    let a1 : ZMod 2 := c.1.1 (mkEM2 4 12) + c.1.1 (mkEM2 4 33)
    let a2 : ZMod 2 := c.1.1 (mkEM2 4 44)
    let a7 : ZMod 2 := c.1.1 (mkEM2 4 33)
    refine ⟨a1 • e1 + a2 • e2 + a7 • e7, ?_⟩
    apply Subtype.ext
    have hdiff : c.1 - (normSimpCoboundary (emSimpSet 2) 3 (a1 • e1 + a2 • e2 + a7 • e7)) = 0 := by
      apply cocycle_zero_of_free_zero
      · have hc0 : simpCoboundary (emSimpSet 2) 4 c.1.1 = 0 := congrArg Subtype.val c.2
        have hd0 : simpCoboundary (emSimpSet 2) 4 (simpCoboundary (emSimpSet 2) 3 (a1 • e1 + a2 • e2 + a7 • e7).1) = 0 :=
          LinearMap.congr_fun (simpCoboundary_comp_simpCoboundary (emSimpSet 2) 3) _
        change simpCoboundary (emSimpSet 2) 4 (c.1.1 - simpCoboundary (emSimpSet 2) 3 (a1 • e1 + a2 • e2 + a7 • e7).1) = 0
        rw [map_sub, hc0, hd0, sub_self]
      all_goals
        simp only [Submodule.coe_sub, Pi.sub_apply, normSimpCoboundary, LinearMap.coe_mk, AddHom.coe_mk,
          map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          coboundary_basis3_eval 1 _ _, coboundary_basis3_eval 2 _ _, coboundary_basis3_eval 7 _ _]
        dsimp only [a1, a2, a7, L] at hL ⊢
        try rw [h1_12, h2_12, h7_12]
        try rw [h1_44, h2_44, h7_44]
        try rw [h1_2, h2_2, h7_2]
        try rw [h1_33, h2_33, h7_33]
        generalize c.1.1 (mkEM2 4 12) = x12 at hL ⊢
        generalize c.1.1 (mkEM2 4 44) = x44 at hL ⊢
        generalize c.1.1 (mkEM2 4 2)  = x2  at hL ⊢
        generalize c.1.1 (mkEM2 4 33) = x33 at hL ⊢
        revert x12 x44 x2 x33 hL; decide
    exact (sub_eq_zero.mp hdiff).symm
  refine Submodule.Quotient.induction_on _ u (fun c hc =>
    Submodule.Quotient.induction_on _ v (fun d hd => ?_) hv) hu
  have hLc : L c.1 = 1 := by
    have hne : L c.1 ≠ 0 := fun h0 => hc (hkill c h0)
    generalize hr : L c.1 = x at hne ⊢; fin_cases x <;> first | exact absurd rfl hne | rfl
  have hLd : L d.1 = 1 := by
    have hne : L d.1 ≠ 0 := fun h0 => hd (hkill d h0)
    generalize hr : L d.1 = x at hne ⊢; fin_cases x <;> first | exact absurd rfl hne | rfl
  have hsub : (Submodule.Quotient.mk (c - d) : NormSimpCohomology (emSimpSet 2) 4) = 0 := by
    apply hkill (c - d)
    have : L (c - d).1 = L c.1 - L d.1 := by
      dsimp only [L]; simp only [Submodule.coe_sub, Pi.sub_apply]; ring
    rw [this, hLc, hLd, sub_self]
  exact sub_eq_zero.mp hsub

/-! ### Part 4: Transfer to `emSpace 2`, `emSpace 3`, `emSpace 4` -/
private lemma singCohom_em2_deg4_unique_ne_zero
    {u v : SingCohomology (emSpace 2) 4} (hu : u ≠ 0) (hv : v ≠ 0) : u = v := by
  let e1 : NormSimpCohomology (emSimpSet 2) 4 ≃ₗ[ZMod 2] SimpCohomology (emSimpSet 2) 4 :=
    LinearEquiv.ofBijective (normToSimpCohom (emSimpSet 2) 4)
      (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic.normSimpCohomIso
        (emSimpSet 2) 4)
  let e2 : SingCohomology (emSpace 2) 4 ≃ₗ[ZMod 2] SimpCohomology (emSimpSet 2) 4 :=
    LinearEquiv.ofBijective (geomRealUnitCohom (emSimpSet 2) 4)
      (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
        (emSimpSet 2) 4)
  let e := e2.trans e1.symm
  exact e.injective (normSimpCohom_em2_deg4_unique_ne_zero
    (fun h => hu (e.injective (by rw [h, map_zero])))
    (fun h => hv (e.injective (by rw [h, map_zero]))))

private noncomputable def emSpaceModelFamily' : EMSpaceFamily :=
  let h_iso := HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
  let h_coho := HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm
  let h_htpy := HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic.emSpaceHomotopy
  let h_susp := HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic.emSpaceSuspMap
  let ι_fn : ∀ n, SingCohomology (emSpace n) n :=
    fun n => (Equiv.ofBijective _ (h_iso (emSimpSet n) n)).symm (emFundSimpClass n)
  let h_ι : ∀ n, geomRealUnitCohom (emSimpSet n) n (ι_fn n) = emFundSimpClass n :=
    fun n => (Equiv.ofBijective _ (h_iso (emSimpSet n) n)).apply_symm_apply (emFundSimpClass n)
  {
    K := emSpace, top := fun n => instTopologicalSpaceGeomReal (emSimpSet n), ι := ι_fn
    ι_ne_zero := fun n hn h0 => (h_coho.1 n hn).1 (by rw [← h_ι n, h0, map_zero])
    h_n_span := fun n hn x => by
      rcases (h_coho.1 n hn).2 (geomRealUnitCohom (emSimpSet n) n x) with h0 | h1
      · left; exact (h_iso (emSimpSet n) n).1 (by rw [h0, map_zero])
      · right; exact (h_iso (emSimpSet n) n).1 (by rw [h1, h_ι n])
    rep := fun n hn {X} _ x => by
      obtain ⟨φ, hφ⟩ := h_coho.2 n hn x
      refine ⟨GeomReal (singSimpSet X), instTopologicalSpaceGeomReal (singSimpSet X),
        geomRealCounit X, geomRealMap φ, fun q a b hab => ?_, ?_⟩
      · rw [← geomRealUnitCohom_counit X q a, ← geomRealUnitCohom_counit X q b, hab]
      · exact (h_iso (singSimpSet X) n).1 (by rw [geomRealUnitCohom_counit, geomRealUnitCohom_natural, h_ι n, hφ])
    path_conn := h_htpy.1, pi_vanish := h_htpy.2.1
    pi_n_iso := fun n hn => h_htpy.2.2 n hn (ι_fn n) (h_ι n)
    susp_map := fun n hn => h_susp n hn (ι_fn (n + 1)) (h_ι (n + 1)) }

private lemma singCohom_em3_deg5_unique_ne_zero
    {S : SteenrodSquareOperations} (σ : SuspensionStructure S)
    {u v : SingCohomology (emSpace 3) 5} (hu : u ≠ 0) (hv : v ≠ 0) : u = v := by
  letI : ∀ n, TopologicalSpace (emSpaceModelFamily'.K n) := emSpaceModelFamily'.top
  obtain ⟨ε, hε⟩ := emSpaceModelFamily'.susp_map 2 (by decide)
  have hinj := HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInj.Basic.emSpaceSuspInj
    emSpaceModelFamily' 2 (by decide) ε hε 5 (by decide)
  let g := (σ.susp 4 (by decide)).symm.toLinearMap.comp (cohomologyMap ε 5)
  have hg_inj : Function.Injective g := (σ.susp 4 (by decide)).symm.injective.comp hinj
  exact hg_inj (singCohom_em2_deg4_unique_ne_zero
    (fun h => hu (hg_inj (by rw [h, map_zero])))
    (fun h => hv (hg_inj (by rw [h, map_zero]))))

/-- `H^5(K(ℤ₂, 3); ℤ₂)` is spanned by `Sq^2(ι_3)`. -/
lemma emSpace3_H5_span
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (ι : EMFundClasses)
    (x : SingCohomology (emSpace 3) 5) :
    ∃ a : ZMod 2, x = a • S.sq 2 3 (ι.ι 3) := by
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx, zero_smul]⟩
  · exact ⟨1, by rw [one_smul]; exact singCohom_em3_deg5_unique_ne_zero σ hx (sq2_iota3_ne_zero S hS ι)⟩

/-- `H^6(K(ℤ₂, 4); ℤ₂)` is spanned by `Sq^2(ι_4)`. -/
lemma emSpace4_H6_span
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (ι : EMFundClasses)
    (x : SingCohomology (emSpace 4) 6) :
    ∃ a : ZMod 2, x = a • S.sq 2 4 (ι.ι 4) := by
  letI : ∀ n, TopologicalSpace (emSpaceModelFamily'.K n) := emSpaceModelFamily'.top
  obtain ⟨ε, hε⟩ := emSpaceModelFamily'.susp_map 3 (by decide)
  have hinj := HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInj.Basic.emSpaceSuspInj
    emSpaceModelFamily' 3 (by decide) ε hε 6 (by decide)
  let g := (σ.susp 5 (by decide)).symm.toLinearMap.comp (cohomologyMap ε 6)
  have hg_inj : Function.Injective g := (σ.susp 5 (by decide)).symm.injective.comp hinj
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx, zero_smul]⟩
  · refine ⟨1, ?_⟩; rw [one_smul]
    exact hg_inj (singCohom_em3_deg5_unique_ne_zero σ
      (fun h => hx (hg_inj (by rw [h, map_zero])))
      (fun h => sq2_iota4_ne_zero S hS ι (hg_inj (by rw [h, map_zero]))))

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5
