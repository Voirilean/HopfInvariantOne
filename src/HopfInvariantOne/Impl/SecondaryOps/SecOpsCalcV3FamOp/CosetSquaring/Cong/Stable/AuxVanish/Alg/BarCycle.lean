import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Cobar.Duality

/-!
# Bar-to-`C_0''` cycle map and trilinear `pair3` helpers

Modularized helper layer for `M10M_SQFAM_COSET_SQUARING_CONG_STABLE_AUXVANISH_ALG`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.Alg

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.Chapter2ExtCorrected
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSpanSplit
open HopfInvariantOne.Impl.SteenrodMilnor.Grading
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Cobar

lemma sub_eq_add_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  have h : -y = y := by
    have := add_self_zmod2 y
    exact eq_of_sub_eq_zero (by
      rw [sub_eq_add_neg]
      exact neg_eq_iff_add_eq_zero.2 this |> fun h => by rw [h, add_self_zmod2])
  rw [sub_eq_add_neg, h]

lemma mStarDeg_0 (k : ℕ) : mStarDeg k 0 = 0 := rfl
lemma mStarDeg_1 (k : ℕ) : mStarDeg k 1 = 2 ^ k := rfl
lemma mStarDeg_2 (k : ℕ) : mStarDeg (k + 1) 2 = 2 ^ (k + 2) := rfl

lemma one_le_degC0'' (k : ℕ) (i : Fin (2 * (k + 1))) : 1 ≤ degC0'' k i := by
  unfold degC0''
  split_ifs
  · exact Nat.one_le_two_pow
  · exact Nat.le_trans Nat.one_le_two_pow (Nat.le_add_left _ _)

lemma sec_s1_congr {k : ℕ} {hk : 3 ≤ k} {M : AdemRightMulMatrix k}
    {P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2}
    (sec : BarToC0Section k hk M P) (q : Fin 3) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (hm1 : 1 ≤ m₁) (hle1 : m₁ + mStarDeg (k + 1) q ≤ 2 ^ (k + 2) + 1)
    (hm2 : 1 ≤ m₂) (hle2 : m₂ + mStarDeg (k + 1) q ≤ 2 ^ (k + 2) + 1)
    (u₁ : steenrodDegreePiece m₁) (u₂ : steenrodDegreePiece m₂) (hu : u₁.1 = u₂.1)
    (i : Fin (2 * (k + 1))) :
    sec.s1 q m₁ hm1 hle1 u₁ i = sec.s1 q m₂ hm2 hle2 u₂ i := by
  subst hm
  have : u₁ = u₂ := Subtype.ext hu
  subst this; rfl

lemma pair3_zero_left
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2) (hP : MilnorPairingProps P)
    (k : ℕ) (q : Fin 3) {x y z : SteenrodAlgebra} (hx : x ∈ steenrodDegreePiece 0)
    (u : MCochain k 3) : pair3 P k q x y z u = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add u₁ u₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | tmul f w =>
    induction w using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero]
    | add w₁ w₂ ih₁ ih₂ => rw [TensorProduct.tmul_add, map_add, ih₁, ih₂, add_zero]
    | tmul v γ =>
      induction v using TensorProduct.induction_on with
      | zero => rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
      | add v₁ v₂ ih₁ ih₂ =>
        rw [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, ih₁, ih₂, add_zero]
      | tmul v' β =>
        induction v' using TensorProduct.induction_on with
        | zero =>
          rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
        | add v₁ v₂ ih₁ ih₂ =>
          rw [TensorProduct.add_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
            ih₁, ih₂, add_zero]
        | tmul r α =>
          rw [pair3_tmul, cobarPair3_tmul, cobarPair2_tmul, cobarPair1_tmul,
            P_aug_deg_zero P hP α hx]
          ring

lemma pair3_zero_mid
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2) (hP : MilnorPairingProps P)
    (k : ℕ) (q : Fin 3) {x y z : SteenrodAlgebra} (hy : y ∈ steenrodDegreePiece 0)
    (u : MCochain k 3) : pair3 P k q x y z u = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add u₁ u₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | tmul f w =>
    induction w using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero]
    | add w₁ w₂ ih₁ ih₂ => rw [TensorProduct.tmul_add, map_add, ih₁, ih₂, add_zero]
    | tmul v γ =>
      induction v using TensorProduct.induction_on with
      | zero => rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
      | add v₁ v₂ ih₁ ih₂ =>
        rw [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, ih₁, ih₂, add_zero]
      | tmul v' β =>
        rw [pair3_tmul, cobarPair3_tmul, cobarPair2_tmul, P_aug_deg_zero P hP β hy]
        ring

lemma pair3_zero_right
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2) (hP : MilnorPairingProps P)
    (k : ℕ) (q : Fin 3) {x y z : SteenrodAlgebra} (hz : z ∈ steenrodDegreePiece 0)
    (u : MCochain k 3) : pair3 P k q x y z u = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add u₁ u₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | tmul f w =>
    induction w using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero]
    | add w₁ w₂ ih₁ ih₂ => rw [TensorProduct.tmul_add, map_add, ih₁, ih₂, add_zero]
    | tmul v γ =>
      rw [pair3_tmul, cobarPair3_tmul, P_aug_deg_zero P hP γ hz]
      ring

noncomputable def barCycleVal {k : ℕ} {hk : 3 ≤ k} {M : AdemRightMulMatrix k}
    {P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2}
    (sec : BarToC0Section k hk M P) (q : Fin 3) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hle : mStarDeg (k + 1) q + a + b ≤ 2 ^ (k + 2) + 1)
    (x : steenrodDegreePiece a) (y : steenrodDegreePiece b) :
    Fin (2 * (k + 1)) → SteenrodAlgebra :=
  fun i =>
    x.1 * sec.s1 q b hb (by omega) y i +
    sec.s1 q (a + b) (by omega) (by omega)
      ⟨x.1 * y.1, steenrodDegreePiece_mul_mem a b x.2 y.2⟩ i +
    if hq : q = 0 then
      (if hb1 : b = 2 ^ (k + 1) then
        P (xiOnePowTwo (k + 1)).1 y.1 •
          sec.s1 1 a ha (by subst hq; subst hb1; simp only [mStarDeg_0, mStarDeg_1] at hle ⊢; omega) x i
      else 0) +
      (if hb2 : b = 2 ^ (k + 2) then
        P (xiOnePowTwo (k + 2)).1 y.1 •
          sec.s1 2 a ha (by subst hq; subst hb2; simp only [mStarDeg_0, mStarDeg_2] at hle ⊢; omega) x i
      else 0)
    else 0

lemma barCycleVal_mem {k : ℕ} {hk : 3 ≤ k} {M : AdemRightMulMatrix k}
    {P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2} (hP : MilnorPairingProps P)
    (sec : BarToC0Section k hk M P) (q : Fin 3) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hle : mStarDeg (k + 1) q + a + b ≤ 2 ^ (k + 2) + 1)
    (x : steenrodDegreePiece a) (y : steenrodDegreePiece b) :
    barCycleVal sec q a b ha hb hle x y ∈ kerC0Submodule k (mStarDeg (k + 1) q + a + b) := by
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · intro hlt
    have h1 := (sec.hs1_deg q b hb (by omega) y i).1 (by omega)
    have h2 := (sec.hs1_deg q (a + b) (by omega) (by omega)
      ⟨x.1 * y.1, steenrodDegreePiece_mul_mem a b x.2 y.2⟩ i).1 (by omega)
    simp only [barCycleVal, h1, mul_zero, h2, add_zero]
    by_cases hq : q = 0
    · subst hq
      simp only [↓reduceDIte]
      have hterm1 : (if hb1 : b = 2 ^ (k + 1) then
          P (xiOnePowTwo (k + 1)).1 y.1 •
            sec.s1 1 a ha (by subst hb1; simp only [mStarDeg_0, mStarDeg_1] at hle ⊢; omega) x i
        else 0) = 0 := by
        by_cases hb1 : b = 2 ^ (k + 1)
        · subst hb1
          simp only [↓reduceDIte]
          have h3 := (sec.hs1_deg 1 a ha (by simp only [mStarDeg_0, mStarDeg_1] at hle ⊢; omega) x i).1
            (by simp only [mStarDeg_0, mStarDeg_1] at hlt ⊢; omega)
          rw [h3, smul_zero]
        · simp only [eq_false hb1, ↓reduceDIte]
      have hterm2 : (if hb2 : b = 2 ^ (k + 2) then
          P (xiOnePowTwo (k + 2)).1 y.1 •
            sec.s1 2 a ha (by subst hb2; simp only [mStarDeg_0, mStarDeg_2] at hle ⊢; omega) x i
        else 0) = 0 := by
        by_cases hb2 : b = 2 ^ (k + 2)
        · subst hb2
          simp only [↓reduceDIte]
          have h4 := (sec.hs1_deg 2 a ha (by simp only [mStarDeg_0, mStarDeg_2] at hle ⊢; omega) x i).1
            (by simp only [mStarDeg_0, mStarDeg_2] at hlt ⊢; omega)
          rw [h4, smul_zero]
        · simp only [eq_false hb2, ↓reduceDIte]
      rw [hterm1, hterm2, add_zero, zero_add]
    · simp only [eq_false hq, ↓reduceDIte, add_zero]
  · refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · by_cases hlt : b + mStarDeg (k + 1) q < degC0'' k i
      · rw [(sec.hs1_deg q b hb (by omega) y i).1 hlt, mul_zero]
        exact Submodule.zero_mem _
      · have hmul := steenrodDegreePiece_mul_mem a (b + mStarDeg (k + 1) q - degC0'' k i)
          x.2 (sec.hs1_deg q b hb (by omega) y i).2
        have hdeg : a + (b + mStarDeg (k + 1) q - degC0'' k i) =
            mStarDeg (k + 1) q + a + b - degC0'' k i := by omega
        rwa [hdeg] at hmul
    · have h2 := (sec.hs1_deg q (a + b) (by omega) (by omega)
        ⟨x.1 * y.1, steenrodDegreePiece_mul_mem a b x.2 y.2⟩ i).2
      have hdeg : a + b + mStarDeg (k + 1) q - degC0'' k i =
          mStarDeg (k + 1) q + a + b - degC0'' k i := by omega
      rwa [hdeg] at h2
    · by_cases hq : q = 0
      · subst hq
        simp only [↓reduceDIte]
        refine Submodule.add_mem _ ?_ ?_
        · by_cases hb1 : b = 2 ^ (k + 1)
          · subst hb1
            simp only [↓reduceDIte]
            refine Submodule.smul_mem _ _ ?_
            have h3 := (sec.hs1_deg 1 a ha (by simp only [mStarDeg_0, mStarDeg_1] at hle ⊢; omega) x i).2
            have hdeg : a + mStarDeg (k + 1) 1 - degC0'' k i =
                mStarDeg (k + 1) 0 + a + 2 ^ (k + 1) - degC0'' k i := by
              simp only [mStarDeg_0, mStarDeg_1]; omega
            rwa [hdeg] at h3
          · simp only [eq_false hb1, ↓reduceDIte]; exact Submodule.zero_mem _
        · by_cases hb2 : b = 2 ^ (k + 2)
          · subst hb2
            simp only [↓reduceDIte]
            refine Submodule.smul_mem _ _ ?_
            have h4 := (sec.hs1_deg 2 a ha (by simp only [mStarDeg_0, mStarDeg_2] at hle ⊢; omega) x i).2
            have hdeg : a + mStarDeg (k + 1) 2 - degC0'' k i =
                mStarDeg (k + 1) 0 + a + 2 ^ (k + 2) - degC0'' k i := by
              simp only [mStarDeg_0, mStarDeg_2]; omega
            rwa [hdeg] at h4
          · simp only [eq_false hb2, ↓reduceDIte]; exact Submodule.zero_mem _
      · simp only [eq_false hq, ↓reduceDIte]; exact Submodule.zero_mem _
  · simp only [barCycleVal, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by fin_cases q <;> simp
    rcases hq_cases with rfl | rfl | rfl
    · simp only [↓reduceDIte, add_mul, Finset.sum_add_distrib]
      rw [sec.hs1_diff0 b hb (by simp only [mStarDeg_0] at hle ⊢; omega) y,
        sec.hs1_diff0 (a + b) (by omega) (by simp only [mStarDeg_0] at hle ⊢; omega)
          ⟨x.1 * y.1, steenrodDegreePiece_mul_mem a b x.2 y.2⟩]
      rw [P_xiOnePowTwo_mul P hP (k + 1) ha hb x.2 y.2,
        P_xiOnePowTwo_mul P hP (k + 2) ha hb x.2 y.2]
      simp only [zero_smul, ite_self, sub_zero, sub_eq_add_zmod2, mul_add]
      have h1 : (∑ i : Fin (2 * (k + 1)),
          (if hb1 : b = 2 ^ (k + 1) then
            P (xiOnePowTwo (k + 1)).1 y.1 •
              sec.s1 1 a ha (by subst hb1; simp only [mStarDeg_0, mStarDeg_1] at hle ⊢; omega) x i
          else 0) * Specs.SteenrodAlgebra.sq (degC0'' k i)) =
          x.1 * (if b = 2 ^ (k + 1) then
            P (xiOnePowTwo (k + 1)).1 y.1 • Specs.SteenrodAlgebra.sq (2 ^ (k + 1)) else 0) := by
        by_cases hb1 : b = 2 ^ (k + 1)
        · subst hb1
          simp only [↓reduceDIte, ↓reduceIte, smul_mul_assoc, ← Finset.smul_sum,
            sec.hs1_diff1, mul_smul_comm]
        · simp [hb1]
      have h2 : (∑ i : Fin (2 * (k + 1)),
          (if hb2 : b = 2 ^ (k + 2) then
            P (xiOnePowTwo (k + 2)).1 y.1 •
              sec.s1 2 a ha (by subst hb2; simp only [mStarDeg_0, mStarDeg_2] at hle ⊢; omega) x i
          else 0) * Specs.SteenrodAlgebra.sq (degC0'' k i)) =
          x.1 * (if b = 2 ^ (k + 2) then
            P (xiOnePowTwo (k + 2)).1 y.1 • Specs.SteenrodAlgebra.sq (2 ^ (k + 2)) else 0) := by
        by_cases hb2 : b = 2 ^ (k + 2)
        · subst hb2
          simp only [↓reduceDIte, ↓reduceIte, smul_mul_assoc, ← Finset.smul_sum,
            sec.hs1_diff2, mul_smul_comm]
        · simp [hb2]
      rw [h1, h2]
      set u := x.1 * y.1
      set v1 := x.1 * (if b = 2 ^ (k + 1) then
        P (xiOnePowTwo (k + 1)).1 y.1 • Specs.SteenrodAlgebra.sq (2 ^ (k + 1)) else 0)
      set v2 := x.1 * (if b = 2 ^ (k + 2) then
        P (xiOnePowTwo (k + 2)).1 y.1 • Specs.SteenrodAlgebra.sq (2 ^ (k + 2)) else 0)
      have : (u + v1 + v2) + u + (v1 + v2) = (u + u) + (v1 + v1) + (v2 + v2) := by abel
      simp only [add_zero]
      rw [this, add_self_zmod2 u, add_self_zmod2 v1, add_self_zmod2 v2, add_zero, add_zero]
    · simp only [Fin.reduceEq, ↓reduceDIte, zero_mul, Finset.sum_const_zero, add_zero]
      rw [sec.hs1_diff1 b hb (by omega) y,
        sec.hs1_diff1 (a + b) (by omega) (by omega)
          ⟨x.1 * y.1, steenrodDegreePiece_mul_mem a b x.2 y.2⟩, ← mul_assoc]
      exact add_self_zmod2 _
    · simp only [Fin.reduceEq, ↓reduceDIte, zero_mul, Finset.sum_const_zero, add_zero]
      rw [sec.hs1_diff2 b hb (by omega) y,
        sec.hs1_diff2 (a + b) (by omega) (by omega)
          ⟨x.1 * y.1, steenrodDegreePiece_mul_mem a b x.2 y.2⟩, ← mul_assoc]
      exact add_self_zmod2 _

set_option maxHeartbeats 600000 in
noncomputable def barCycleBilin {k : ℕ} {hk : 3 ≤ k} {M : AdemRightMulMatrix k}
    {P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2} (hP : MilnorPairingProps P)
    (sec : BarToC0Section k hk M P) {N : ℕ} (hNle : N ≤ 2 ^ (k + 2) + 1)
    (q : Fin 3) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hN : mStarDeg (k + 1) q + a + b = N) :
    steenrodDegreePiece a →ₗ[ZMod 2] steenrodDegreePiece b →ₗ[ZMod 2] kerC0Submodule k N where
  toFun x :=
    { toFun := fun y =>
        ⟨barCycleVal sec q a b ha hb (by omega) x y,
          hN ▸ barCycleVal_mem hP sec q a b ha hb (by omega) x y⟩
      map_add' := fun y₁ y₂ => by
        apply Subtype.ext; funext i
        simp only [barCycleVal, Submodule.coe_add, Pi.add_apply, map_add, mul_add]
        have hmul : (⟨x.1 * y₁.1 + x.1 * y₂.1, by
            rw [← mul_add]; exact steenrodDegreePiece_mul_mem a b x.2 (y₁ + y₂).2⟩ :
            steenrodDegreePiece (a + b)) =
            ⟨x.1 * y₁.1, steenrodDegreePiece_mul_mem a b x.2 y₁.2⟩ +
            ⟨x.1 * y₂.1, steenrodDegreePiece_mul_mem a b x.2 y₂.2⟩ := rfl
        rw [hmul, map_add, Pi.add_apply]
        split_ifs <;> simp only [add_smul, add_zero, zero_add] <;> abel
      map_smul' := fun r y => by
        apply Subtype.ext; funext i
        simp only [barCycleVal, SetLike.val_smul, Pi.smul_apply, map_smul, RingHom.id_apply,
          mul_smul_comm, smul_add]
        have hmul : (⟨r • (x.1 * y.1), by
            rw [← mul_smul_comm]; exact steenrodDegreePiece_mul_mem a b x.2 (r • y).2⟩ :
            steenrodDegreePiece (a + b)) =
            r • ⟨x.1 * y.1, steenrodDegreePiece_mul_mem a b x.2 y.2⟩ := rfl
        rw [hmul, map_smul, Pi.smul_apply]
        split_ifs <;> simp only [smul_add, smul_zero, smul_smul, smul_eq_mul] }
  map_add' x₁ x₂ := by
    apply LinearMap.ext; intro y; apply Subtype.ext; funext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
      Pi.add_apply, barCycleVal, add_mul, map_add]
    have hmul : (⟨x₁.1 * y.1 + x₂.1 * y.1, by
        rw [← add_mul]; exact steenrodDegreePiece_mul_mem a b (x₁ + x₂).2 y.2⟩ :
        steenrodDegreePiece (a + b)) =
        ⟨x₁.1 * y.1, steenrodDegreePiece_mul_mem a b x₁.2 y.2⟩ +
        ⟨x₂.1 * y.1, steenrodDegreePiece_mul_mem a b x₂.2 y.2⟩ := rfl
    rw [hmul, map_add, Pi.add_apply]
    split_ifs <;> simp only [smul_add, add_zero, zero_add] <;> abel
  map_smul' r x := by
    apply LinearMap.ext; intro y; apply Subtype.ext; funext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, SetLike.val_smul,
      Pi.smul_apply, barCycleVal, smul_mul_assoc, map_smul, RingHom.id_apply, smul_add]
    have hmul : (⟨r • (x.1 * y.1), by
        rw [← smul_mul_assoc]; exact steenrodDegreePiece_mul_mem a b (r • x).2 y.2⟩ :
        steenrodDegreePiece (a + b)) =
        r • ⟨x.1 * y.1, steenrodDegreePiece_mul_mem a b x.2 y.2⟩ := rfl
    rw [hmul, map_smul, Pi.smul_apply]
    congr 1
    by_cases hq : q = 0
    · simp only [hq, ↓reduceDIte, smul_add]
      congr 1
      · by_cases hb1 : b = 2 ^ (k + 1)
        · simp only [hb1, ↓reduceDIte]; rw [smul_smul, smul_smul, mul_comm r]
        · simp only [eq_false hb1, ↓reduceDIte, smul_zero]
      · by_cases hb2 : b = 2 ^ (k + 2)
        · simp only [hb2, ↓reduceDIte]; rw [smul_smul, smul_smul, mul_comm r]
        · simp only [eq_false hb2, ↓reduceDIte, smul_zero]
    · simp only [eq_false hq, ↓reduceDIte, smul_zero]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.Alg
