import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.EM2Cert

/-!
# Dimension bound `dim_{ℤ₂} H^4(K(ℤ₂, 2); ℤ₂) ≤ 1`

Proves `emSpace2_deg4_dim_le_one : ∀ x y : SingCohomology (emSpace 2) 4, y ≠ 0 → x = 0 ∨ x = y`
directly on the finite simplicial model `emSimpSet 2` using the kernel-verified certificate in
`EM2Cert`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.EM2Deg4

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.EM2Cert

private def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0
private def edgeVal (m mask a b : ℕ) : ZMod 2 := boolToZ2 (edgeBool m mask a b)
private def triVal (m mask a b c : ℕ) : ZMod 2 :=
  edgeVal m mask b c + edgeVal m mask a c + edgeVal m mask a b

private lemma triVal_eq_bool (m mask a b c : ℕ) :
    triVal m mask a b c = boolToZ2 (triBool m mask a b c) := by
  unfold triVal edgeVal triBool boolToZ2
  cases edgeBool m mask b c <;> cases edgeBool m mask a c <;> cases edgeBool m mask a b <;> decide

private lemma edgeVal_diag (m mask a : ℕ) : edgeVal m mask a a = 0 := by
  unfold edgeVal edgeBool pairIdx; rw [if_neg (lt_irrefl a)]; rfl
private lemma edgeVal_zero_left4 (mask b : ℕ) : edgeVal 4 mask 0 b = 0 := by
  unfold edgeVal edgeBool pairIdx; split_ifs <;> rfl
private lemma triVal_diag_left (m mask a c : ℕ) : triVal m mask a a c = 0 := by
  unfold triVal; rw [edgeVal_diag, add_zero, CharTwo.add_self_eq_zero]
private lemma triVal_diag_right (m mask a b : ℕ) : triVal m mask a b b = 0 := by
  unfold triVal; rw [edgeVal_diag, zero_add, CharTwo.add_self_eq_zero]

private lemma triVal_cocycle (m mask v0 v1 v2 v3 : ℕ) :
    triVal m mask v1 v2 v3 + triVal m mask v0 v2 v3 +
    triVal m mask v0 v1 v3 + triVal m mask v0 v1 v2 = 0 := by
  unfold triVal
  have h : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
  calc (edgeVal m mask v2 v3 + edgeVal m mask v1 v3 + edgeVal m mask v1 v2) +
       (edgeVal m mask v2 v3 + edgeVal m mask v0 v3 + edgeVal m mask v0 v2) +
       (edgeVal m mask v1 v3 + edgeVal m mask v0 v3 + edgeVal m mask v0 v1) +
       (edgeVal m mask v1 v2 + edgeVal m mask v0 v2 + edgeVal m mask v0 v1)
      = (edgeVal m mask v2 v3 + edgeVal m mask v2 v3) +
        (edgeVal m mask v1 v3 + edgeVal m mask v1 v3) +
        (edgeVal m mask v1 v2 + edgeVal m mask v1 v2) +
        (edgeVal m mask v0 v3 + edgeVal m mask v0 v3) +
        (edgeVal m mask v0 v2 + edgeVal m mask v0 v2) +
        (edgeVal m mask v0 v1 + edgeVal m mask v0 v1) := by abel
    _ = 0 := by simp [h]

private def mkSimplex (m mask : ℕ) : EMCocycle 2 m :=
  ⟨fun α => triVal m mask (α.toOrderHom 0).1 (α.toOrderHom 1).1 (α.toOrderHom 2).1,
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
       fin_cases i <;> fin_cases j
       · rfl
       · change (α.toOrderHom 0).1 = (α.toOrderHom 1).1 at hij'; omega
       · change (α.toOrderHom 0).1 = (α.toOrderHom 2).1 at hij'; omega
       · change (α.toOrderHom 1).1 = (α.toOrderHom 0).1 at hij'; omega
       · rfl
       · change (α.toOrderHom 1).1 = (α.toOrderHom 2).1 at hij'; omega
       · change (α.toOrderHom 2).1 = (α.toOrderHom 0).1 at hij'; omega
       · change (α.toOrderHom 2).1 = (α.toOrderHom 1).1 at hij'; omega
       · rfl
     rcases hnot with h1 | h2
     · rw [h1]; exact triVal_diag_left m mask _ _
     · rw [h2]; exact triVal_diag_right m mask _ _,
   fun γ => by
     rw [Fin.sum_univ_four]
     exact triVal_cocycle m mask
       (γ.toOrderHom 0).1 (γ.toOrderHom 1).1 (γ.toOrderHom 2).1 (γ.toOrderHom 3).1⟩

private def triHom2 {m : ℕ} (a b c : Fin (m + 1)) (hab : a ≤ b) (hbc : b ≤ c) :
    SimplexCategory.mk 2 ⟶ SimplexCategory.mk m :=
  SimplexCategory.mkHom
    ⟨fun i => if i.1 = 0 then a else if i.1 = 1 then b else c, by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [le_trans hab hbc]⟩

private def tetHom3 {m : ℕ} (a b c d : Fin (m + 1)) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    SimplexCategory.mk 3 ⟶ SimplexCategory.mk m :=
  SimplexCategory.mkHom
    ⟨fun i => if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = 2 then c else d, by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [le_trans hab hbc, le_trans hbc hcd,
        le_trans hab (le_trans hbc hcd)]⟩

private def z2ToBit (x : ZMod 2) : ℕ := if x = 0 then 0 else 1
private lemma z2ToBit_le_one (x : ZMod 2) : z2ToBit x ≤ 1 := by unfold z2ToBit; split_ifs <;> omega
private lemma boolToZ2_z2ToBit (x : ZMod 2) : boolToZ2 (z2ToBit x == 1) = x := by
  fin_cases x <;> decide

private lemma bitAt_pack6 (b0 b1 b2 b3 b4 b5 : ZMod 2) :
    let n := z2ToBit b0 + 2 * z2ToBit b1 + 4 * z2ToBit b2 +
             8 * z2ToBit b3 + 16 * z2ToBit b4 + 32 * z2ToBit b5
    boolToZ2 (bitAt n 0) = b0 ∧ boolToZ2 (bitAt n 1) = b1 ∧ boolToZ2 (bitAt n 2) = b2 ∧
    boolToZ2 (bitAt n 3) = b3 ∧ boolToZ2 (bitAt n 4) = b4 ∧ boolToZ2 (bitAt n 5) = b5 := by
  have h0 := z2ToBit_le_one b0; have h1 := z2ToBit_le_one b1; have h2 := z2ToBit_le_one b2
  have h3 := z2ToBit_le_one b3; have h4 := z2ToBit_le_one b4; have h5 := z2ToBit_le_one b5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold bitAt; rw [Nat.shiftRight_eq_div_pow, show (_ / 2 ^ 0) % 2 = z2ToBit b0 by omega]; exact boolToZ2_z2ToBit b0
  · unfold bitAt; rw [Nat.shiftRight_eq_div_pow, show (_ / 2 ^ 1) % 2 = z2ToBit b1 by omega]; exact boolToZ2_z2ToBit b1
  · unfold bitAt; rw [Nat.shiftRight_eq_div_pow, show (_ / 2 ^ 2) % 2 = z2ToBit b2 by omega]; exact boolToZ2_z2ToBit b2
  · unfold bitAt; rw [Nat.shiftRight_eq_div_pow, show (_ / 2 ^ 3) % 2 = z2ToBit b3 by omega]; exact boolToZ2_z2ToBit b3
  · unfold bitAt; rw [Nat.shiftRight_eq_div_pow, show (_ / 2 ^ 4) % 2 = z2ToBit b4 by omega]; exact boolToZ2_z2ToBit b4
  · unfold bitAt; rw [Nat.shiftRight_eq_div_pow, show (_ / 2 ^ 5) % 2 = z2ToBit b5 by omega]; exact boolToZ2_z2ToBit b5

private def enc3 (c : EMCocycle 2 3) : Fin 8 :=
  ⟨z2ToBit (c.1 (triHom2 0 1 2 (by decide) (by decide))) +
   2 * z2ToBit (c.1 (triHom2 0 1 3 (by decide) (by decide))) +
   4 * z2ToBit (c.1 (triHom2 0 2 3 (by decide) (by decide))), by
     have := z2ToBit_le_one (c.1 (triHom2 0 1 2 (by decide) (by decide)))
     have := z2ToBit_le_one (c.1 (triHom2 0 1 3 (by decide) (by decide)))
     have := z2ToBit_le_one (c.1 (triHom2 0 2 3 (by decide) (by decide)))
     omega⟩

private def enc4 (c : EMCocycle 2 4) : Fin 64 :=
  ⟨z2ToBit (c.1 (triHom2 0 1 2 (by decide) (by decide))) +
   2 * z2ToBit (c.1 (triHom2 0 1 3 (by decide) (by decide))) +
   4 * z2ToBit (c.1 (triHom2 0 1 4 (by decide) (by decide))) +
   8 * z2ToBit (c.1 (triHom2 0 2 3 (by decide) (by decide))) +
   16 * z2ToBit (c.1 (triHom2 0 2 4 (by decide) (by decide))) +
   32 * z2ToBit (c.1 (triHom2 0 3 4 (by decide) (by decide))), by
     have := z2ToBit_le_one (c.1 (triHom2 0 1 2 (by decide) (by decide))); have := z2ToBit_le_one (c.1 (triHom2 0 1 3 (by decide) (by decide)))
     have := z2ToBit_le_one (c.1 (triHom2 0 1 4 (by decide) (by decide))); have := z2ToBit_le_one (c.1 (triHom2 0 2 3 (by decide) (by decide)))
     have := z2ToBit_le_one (c.1 (triHom2 0 2 4 (by decide) (by decide))); have := z2ToBit_le_one (c.1 (triHom2 0 3 4 (by decide) (by decide)))
     omega⟩

private lemma mkSimplex_enc4 (c : EMCocycle 2 4) : mkSimplex 4 (enc4 c).1 = c := by
  apply Subtype.ext; funext α
  have h01 : α.toOrderHom 0 ≤ α.toOrderHom 1 := α.toOrderHom.monotone (by decide)
  have h12 : α.toOrderHom 1 ≤ α.toOrderHom 2 := α.toOrderHom.monotone (by decide)
  have hα : α = triHom2 (α.toOrderHom 0) (α.toOrderHom 1) (α.toOrderHom 2) h01 h12 := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩ := bitAt_pack6
    (c.1 (triHom2 0 1 2 (by decide) (by decide))) (c.1 (triHom2 0 1 3 (by decide) (by decide)))
    (c.1 (triHom2 0 1 4 (by decide) (by decide))) (c.1 (triHom2 0 2 3 (by decide) (by decide)))
    (c.1 (triHom2 0 2 4 (by decide) (by decide))) (c.1 (triHom2 0 3 4 (by decide) (by decide)))
  change boolToZ2 (bitAt (enc4 c).1 0) = _ at hb0; change boolToZ2 (bitAt (enc4 c).1 1) = _ at hb1
  change boolToZ2 (bitAt (enc4 c).1 2) = _ at hb2; change boolToZ2 (bitAt (enc4 c).1 3) = _ at hb3
  change boolToZ2 (bitAt (enc4 c).1 4) = _ at hb4; change boolToZ2 (bitAt (enc4 c).1 5) = _ at hb5
  have hbase : ∀ (b d : Fin 5) (hbd : b ≤ d),
      edgeVal 4 (enc4 c).1 b.1 d.1 = c.1 (triHom2 0 b d (Fin.zero_le b) hbd) := by
    intro b d hbd
    by_cases h0b : b = 0
    · subst h0b; change edgeVal 4 (enc4 c).1 0 d.1 = _
      rw [edgeVal_zero_left4]
      exact (c.2.1 (triHom2 0 0 d (by decide) hbd) fun hinj =>
        absurd (hinj (a₁ := (0 : Fin 3)) (a₂ := 1) rfl) (by decide)).symm
    · by_cases hbd_eq : b = d
      · subst hbd_eq; rw [edgeVal_diag]
        exact (c.2.1 (triHom2 0 b b (Fin.zero_le b) hbd) fun hinj =>
          absurd (hinj (a₁ := (1 : Fin 3)) (a₂ := 2) rfl) (by decide)).symm
      · have hlt : b < d := lt_of_le_of_ne hbd hbd_eq
        fin_cases b <;> fin_cases d <;> first
          | exact absurd rfl h0b
          | exact absurd hlt (by decide)
          | exact hb0 | exact hb1 | exact hb2 | exact hb3 | exact hb4 | exact hb5
  rw [hα]
  generalize ha : α.toOrderHom 0 = a at h01
  generalize hb : α.toOrderHom 1 = b at h01 h12
  generalize hd : α.toOrderHom 2 = d at h12
  change triVal 4 (enc4 c).1 a.1 b.1 d.1 = c.1 (triHom2 a b d h01 h12)
  unfold triVal
  rw [hbase b d h12, hbase a d (le_trans h01 h12), hbase a b h01]
  have h := c.2.2 (tetHom3 0 a b d (Fin.zero_le a) h01 h12)
  rw [Fin.sum_univ_four] at h
  have hf0 : SimplexCategory.δ (0 : Fin 4) ≫ tetHom3 0 a b d (Fin.zero_le a) h01 h12 = triHom2 a b d h01 h12 := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
  have hf1 : SimplexCategory.δ (1 : Fin 4) ≫ tetHom3 0 a b d (Fin.zero_le a) h01 h12 = triHom2 0 b d (Fin.zero_le b) h12 := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
  have hf2 : SimplexCategory.δ (2 : Fin 4) ≫ tetHom3 0 a b d (Fin.zero_le a) h01 h12 = triHom2 0 a d (Fin.zero_le a) (le_trans h01 h12) := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
  have hf3 : SimplexCategory.δ (3 : Fin 4) ≫ tetHom3 0 a b d (Fin.zero_le a) h01 h12 = triHom2 0 a b (Fin.zero_le a) h01 := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
  rw [hf0, hf1, hf2, hf3] at h
  have h2 : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
  calc c.1 (triHom2 0 b d (Fin.zero_le b) h12) + c.1 (triHom2 0 a d (Fin.zero_le a) (le_trans h01 h12)) + c.1 (triHom2 0 a b (Fin.zero_le a) h01)
      = 0 + (c.1 (triHom2 0 b d (Fin.zero_le b) h12) + c.1 (triHom2 0 a d (Fin.zero_le a) (le_trans h01 h12)) + c.1 (triHom2 0 a b (Fin.zero_le a) h01)) := (zero_add _).symm
    _ = (c.1 (triHom2 a b d h01 h12) + c.1 (triHom2 0 b d (Fin.zero_le b) h12) + c.1 (triHom2 0 a d (Fin.zero_le a) (le_trans h01 h12)) + c.1 (triHom2 0 a b (Fin.zero_le a) h01)) +
        (c.1 (triHom2 0 b d (Fin.zero_le b) h12) + c.1 (triHom2 0 a d (Fin.zero_le a) (le_trans h01 h12)) + c.1 (triHom2 0 a b (Fin.zero_le a) h01)) := by rw [h]
    _ = c.1 (triHom2 a b d h01 h12) + ((c.1 (triHom2 0 b d (Fin.zero_le b) h12) + c.1 (triHom2 0 b d (Fin.zero_le b) h12)) +
        (c.1 (triHom2 0 a d (Fin.zero_le a) (le_trans h01 h12)) + c.1 (triHom2 0 a d (Fin.zero_le a) (le_trans h01 h12))) +
        (c.1 (triHom2 0 a b (Fin.zero_le a) h01) + c.1 (triHom2 0 a b (Fin.zero_le a) h01))) := by abel
    _ = c.1 (triHom2 a b d h01 h12) := by simp [h2]

private lemma delta_apply_val {m : ℕ} (i : Fin (m + 2)) (v : Fin (m + 1)) :
    ((SimplexCategory.δ i).toOrderHom v).1 = liftIdx i.1 v.1 := by
  change (Fin.succAbove i v).1 = if v.1 < i.1 then v.1 else v.1 + 1
  unfold Fin.succAbove; split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.lt_def.mp h1) h2
  · exact absurd (Fin.lt_def.mpr h2) h1
  · rfl
private lemma z2ToBit_boolToZ2 (b : Bool) : z2ToBit (boolToZ2 b) = if b then 1 else 0 := by cases b <;> decide
private lemma mul_ite_one (k : ℕ) (b : Bool) : k * (if b then 1 else 0) = if b then k else 0 := by cases b <;> simp

private lemma enc3_face4 (t : Fin 64) (i : Fin 5) :
    enc3 ((emSimpSet 2).map (SimplexCategory.δ i) (mkSimplex 4 t.1)) = face4Idx t i := by
  apply Fin.ext
  change z2ToBit (triVal 4 t.1 ((SimplexCategory.δ i).toOrderHom 0).1
        ((SimplexCategory.δ i).toOrderHom 1).1 ((SimplexCategory.δ i).toOrderHom 2).1) +
      2 * z2ToBit (triVal 4 t.1 ((SimplexCategory.δ i).toOrderHom 0).1
        ((SimplexCategory.δ i).toOrderHom 1).1 ((SimplexCategory.δ i).toOrderHom 3).1) +
      4 * z2ToBit (triVal 4 t.1 ((SimplexCategory.δ i).toOrderHom 0).1
        ((SimplexCategory.δ i).toOrderHom 2).1 ((SimplexCategory.δ i).toOrderHom 3).1) =
    (face4Idx t i).1
  simp only [delta_apply_val, triVal_eq_bool, z2ToBit_boolToZ2, mul_ite_one]; rfl

private lemma enc4_face5 (s : Fin 1024) (i : Fin 6) :
    enc4 ((emSimpSet 2).map (SimplexCategory.δ i) (mkSimplex 5 s.1)) = face5Idx s i := by
  apply Fin.ext
  change z2ToBit (triVal 5 s.1 ((SimplexCategory.δ i).toOrderHom 0).1
        ((SimplexCategory.δ i).toOrderHom 1).1 ((SimplexCategory.δ i).toOrderHom 2).1) +
      2 * z2ToBit (triVal 5 s.1 ((SimplexCategory.δ i).toOrderHom 0).1
        ((SimplexCategory.δ i).toOrderHom 1).1 ((SimplexCategory.δ i).toOrderHom 3).1) +
      4 * z2ToBit (triVal 5 s.1 ((SimplexCategory.δ i).toOrderHom 0).1
        ((SimplexCategory.δ i).toOrderHom 1).1 ((SimplexCategory.δ i).toOrderHom 4).1) +
      8 * z2ToBit (triVal 5 s.1 ((SimplexCategory.δ i).toOrderHom 0).1
        ((SimplexCategory.δ i).toOrderHom 2).1 ((SimplexCategory.δ i).toOrderHom 3).1) +
      16 * z2ToBit (triVal 5 s.1 ((SimplexCategory.δ i).toOrderHom 0).1
        ((SimplexCategory.δ i).toOrderHom 2).1 ((SimplexCategory.δ i).toOrderHom 4).1) +
      32 * z2ToBit (triVal 5 s.1 ((SimplexCategory.δ i).toOrderHom 0).1
        ((SimplexCategory.δ i).toOrderHom 3).1 ((SimplexCategory.δ i).toOrderHom 4).1) =
    (face5Idx s i).1
  simp only [delta_apply_val, triVal_eq_bool, z2ToBit_boolToZ2, mul_ite_one]; rfl

private def bvDot (v : BitVec 64) (φ : Fin 64 → ZMod 2) : ZMod 2 :=
  ∑ u : Fin 64, if v.getLsbD u.1 then φ u else 0

private lemma bvDot_xor (v w : BitVec 64) (φ : Fin 64 → ZMod 2) :
    bvDot (v ^^^ w) φ = bvDot v φ + bvDot w φ := by
  unfold bvDot; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [BitVec.getLsbD_xor]
  cases v.getLsbD u.1 <;> cases w.getLsbD u.1 <;> simp [CharTwo.add_self_eq_zero]

private lemma bvDot_unit (t : Fin 64) (φ : Fin 64 → ZMod 2) :
    bvDot (1#64 <<< t.1) φ = φ t := by
  unfold bvDot; rw [Finset.sum_eq_single t]
  · simp [BitVec.getLsbD_shiftLeft, t.2]
  · intro u _ hut
    have hne : u.1 ≠ t.1 := fun h => hut (Fin.ext h)
    have hbit : ((1#64 <<< t.1).getLsbD u.1) = false := by
      simp only [BitVec.getLsbD_shiftLeft, u.2, decide_true, Bool.true_and]
      by_cases hlt : u.1 < t.1
      · simp [hlt]
      · have hne0 : u.1 - t.1 ≠ 0 := by omega
        simp [hlt, BitVec.getLsbD_one, hne0]
    simp [hbit]
  · intro h; exact absurd (Finset.mem_univ t) h

private lemma bvDot_xorLits_zero (c : ℕ) (φ : Fin 64 → ZMod 2)
    (hd4 : ∀ k : Fin 56, bvDot (d4LitsArr.getD k.1 0#64) φ = 0) :
    ∀ (n : ℕ), n ≤ 56 → ∀ (init : BitVec 64), bvDot init φ = 0 →
      bvDot (xorLits c n init) φ = 0 := by
  intro n; induction n with
  | zero => intro _ init hinit; exact hinit
  | succ k ih =>
    intro hk init hinit; apply ih (by omega); split_ifs
    · rw [bvDot_xor, hinit, hd4 ⟨k, by omega⟩, add_zero]
    · exact hinit

private lemma simp_cocycle_exact_of_z_zero
    (φ : LinearMap.ker (simpCoboundary (emSimpSet 2) 4))
    (hz : bvDot zMask64 (fun u : Fin 64 => φ.1 (mkSimplex 4 u.1)) = 0) :
    φ ∈ LinearMap.range (simpCoboundaryToKer (emSimpSet 2) 3) := by
  let f : Fin 64 → ZMod 2 := fun u => φ.1 (mkSimplex 4 u.1)
  let ψ : SimpCochain (emSimpSet 2) 3 := fun c => bvDot (psiMasks (enc3 c)) f
  refine ⟨ψ, Subtype.ext (funext fun c => ?_)⟩
  have hc : c = mkSimplex 4 (enc4 c).1 := (mkSimplex_enc4 c).symm
  rw [hc]; let t := enc4 c
  have hd4 : ∀ k : Fin 56, bvDot (d4LitsArr.getD k.1 0#64) f = 0 := by
    intro k; rw [d4_lits_eq k]; let s := chosenS5Arr.getD k.1 0
    have hcoc := congrFun φ.2 (mkSimplex 5 s.1)
    change ∑ i : Fin 6, φ.1 ((emSimpSet 2).map (SimplexCategory.δ i) (mkSimplex 5 s.1)) = 0 at hcoc
    rw [Fin.sum_univ_six] at hcoc
    have hstep : ∀ i : Fin 6,
        φ.1 ((emSimpSet 2).map (SimplexCategory.δ i) (mkSimplex 5 s.1)) = f (face5Idx s i) := by
      intro i
      rw [← mkSimplex_enc4 ((emSimpSet 2).map (SimplexCategory.δ i) (mkSimplex 5 s.1)), enc4_face5]
    simp only [hstep] at hcoc; unfold d4RowBV; simp only [bvDot_xor, bvDot_unit]; exact hcoc
  have hrhs : bvDot (rhsBV t) f = 0 := by
    unfold rhsBV; apply bvDot_xorLits_zero _ f hd4 56 (le_refl _); split_ifs
    · exact hz
    · simp [bvDot]
  have hlhs : bvDot ((1#64 <<< t.1) ^^^ qRowBV t) f = 0 := by rw [cert_bv_eq t]; exact hrhs
  rw [bvDot_xor, bvDot_unit] at hlhs
  have hq : bvDot (qRowBV t) f = simpCoboundary (emSimpSet 2) 3 ψ (mkSimplex 4 t.1) := by
    change bvDot (qRowBV t) f = ∑ i : Fin 5, ψ ((emSimpSet 2).map (SimplexCategory.δ i) (mkSimplex 4 t.1))
    rw [Fin.sum_univ_five]; unfold qRowBV; simp only [bvDot_xor, ψ, enc3_face4]
  rw [hq] at hlhs
  calc simpCoboundary (emSimpSet 2) 3 ψ (mkSimplex 4 t.1)
      = f t + (f t + simpCoboundary (emSimpSet 2) 3 ψ (mkSimplex 4 t.1)) := by
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    _ = f t := by rw [hlhs, add_zero]

/-- `dim_{ℤ₂} H^4(emSpace 2; ℤ₂) ≤ 1`: any nonzero class spans the whole group. -/
theorem emSpace2_deg4_dim_le_one (x y : SingCohomology (emSpace 2) 4) (hy : y ≠ 0) :
    x = 0 ∨ x = y := by
  have hiso :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
      (emSimpSet 2) 4
  let sx := geomRealUnitCohom (emSimpSet 2) 4 x
  let sy := geomRealUnitCohom (emSimpSet 2) 4 y
  have hsy : sy ≠ 0 := fun h0 => hy (hiso.1 (by rw [map_zero]; exact h0))
  obtain ⟨φx, hφx⟩ := Submodule.Quotient.mk_surjective _ sx
  obtain ⟨φy, hφy⟩ := Submodule.Quotient.mk_surjective _ sy
  let L : LinearMap.ker (simpCoboundary (emSimpSet 2) 4) → ZMod 2 :=
    fun φ => bvDot zMask64 (fun u : Fin 64 => φ.1 (mkSimplex 4 u.1))
  have hLy : L φy ≠ 0 := fun h0 =>
    hsy (by rw [← hφy]; exact (Submodule.Quotient.mk_eq_zero _).mpr (simp_cocycle_exact_of_z_zero φy h0))
  have hLy1 : L φy = 1 := by
    generalize hv : L φy = v at hLy; fin_cases v
    · exact absurd rfl hLy
    · rfl
  generalize hvx : L φx = vx
  fin_cases vx
  · left; apply hiso.1; rw [map_zero]; change sx = 0; rw [← hφx]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (simp_cocycle_exact_of_z_zero φx hvx)
  · right; apply hiso.1
    have hsum : L (φx + φy) = 0 := by
      have hadd : L (φx + φy) = L φx + L φy := by
        unfold L bvDot; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_; split_ifs <;> simp
      rw [hadd, hvx, hLy1]; decide
    have hq0 : sx + sy = 0 := by
      rw [← hφx, ← hφy, ← Submodule.Quotient.mk_add]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (simp_cocycle_exact_of_z_zero (φx + φy) hsum)
    have h2 : sy + sy = 0 := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [← one_smul (ZMod 2) sy, ← add_smul, h11, zero_smul]
    calc sx = sx + 0 := (add_zero _).symm
      _ = sx + (sy + sy) := by rw [h2]
      _ = (sx + sy) + sy := by abel
      _ = sy := by rw [hq0, zero_add]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.EM2Deg4
