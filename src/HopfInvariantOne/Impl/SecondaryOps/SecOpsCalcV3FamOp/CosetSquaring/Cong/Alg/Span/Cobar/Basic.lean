import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Cobar.Duality

/-!
# Cobar duality and functional vanishing for `KerC0''` (`M10M_SQFAM_COSET_SQUARING_CONG_ALG_SPAN_COBAR`)

Proves `KerC0FunctionalVanishing`: given a `BarToC0Section`, a Milnor pairing `P`, and
`Theorem262StatementCorrected (k + 1)`, any `ZMod 2`-linear functional `φ` on `kerC0Submodule k N`
(`2 ≤ N ≤ 2^{k+2} + 1`) vanishing on decomposable cycles (and on `iotaK k d₁.z` at `N = 2^k + 1`,
or `rhoK k M d₁.z` at `N = 3·2^k + 1`) vanishes identically outside `InHNRang k`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Cobar.Basic

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.Chapter2ExtCorrected
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSpanSplit
open HopfInvariantOne.Impl.SteenrodMilnor.Grading
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Cobar

private lemma sub_eq_add_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  have h : -y = y := by
    have := add_self_zmod2 y
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact neg_eq_iff_add_eq_zero.2 this |> fun h => by rw [h, add_self_zmod2])
  rw [sub_eq_add_neg, h]

private lemma mStarDeg_0 (k : ℕ) : mStarDeg k 0 = 0 := rfl
private lemma mStarDeg_1 (k : ℕ) : mStarDeg k 1 = 2 ^ k := rfl
private lemma mStarDeg_2 (k : ℕ) : mStarDeg (k + 1) 2 = 2 ^ (k + 2) := rfl

private lemma one_le_degC0'' (k : ℕ) (i : Fin (2 * (k + 1))) : 1 ≤ degC0'' k i := by
  unfold degC0''
  split_ifs
  · exact Nat.one_le_two_pow
  · exact Nat.le_trans Nat.one_le_two_pow (Nat.le_add_left _ _)

private lemma sec_s1_congr {k : ℕ} {hk : 3 ≤ k} {M : AdemRightMulMatrix k}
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

private lemma pair3_zero_left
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

private lemma pair3_zero_mid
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

private lemma pair3_zero_right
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

/-! ### Bar-to-`C_0''` cycle map -/

private noncomputable def barCycleVal {k : ℕ} {hk : 3 ≤ k} {M : AdemRightMulMatrix k}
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

private lemma barCycleVal_mem {k : ℕ} {hk : 3 ≤ k} {M : AdemRightMulMatrix k}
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
private noncomputable def barCycleBilin {k : ℕ} {hk : 3 ≤ k} {M : AdemRightMulMatrix k}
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

/-! ### Trilinear extension of `pair3` from homogeneous elements -/

private lemma pair3_add_z
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (k : ℕ) (q : Fin 3) (x y u v : SteenrodAlgebra) (t : MCochain k 3) :
    pair3 P k q x y (u + v) t = pair3 P k q x y u t + pair3 P k q x y v t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, add_zero]
  | add t₁ t₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]; ring
  | tmul f w =>
    induction w using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero, add_zero]
    | add w₁ w₂ ih₁ ih₂ =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, ih₁, ih₂]; ring
    | tmul v' γ =>
      rw [pair3_tmul, cobarPair3_tmul, map_add, pair3_tmul, cobarPair3_tmul,
        pair3_tmul, cobarPair3_tmul]; ring

private lemma pair3_smul_z
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (k : ℕ) (q : Fin 3) (x y : SteenrodAlgebra) (r : ZMod 2) (u : SteenrodAlgebra)
    (t : MCochain k 3) :
    pair3 P k q x y (r • u) t = r * pair3 P k q x y u t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, mul_zero]
  | add t₁ t₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]; ring
  | tmul f w =>
    induction w using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, mul_zero]
    | add w₁ w₂ ih₁ ih₂ => rw [TensorProduct.tmul_add, map_add, map_add, ih₁, ih₂]; ring
    | tmul v' γ =>
      rw [pair3_tmul, cobarPair3_tmul, map_smul, smul_eq_mul,
        pair3_tmul, cobarPair3_tmul]; ring

private lemma pair3_add_y
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (k : ℕ) (q : Fin 3) (x u v z : SteenrodAlgebra) (t : MCochain k 3) :
    pair3 P k q x (u + v) z t = pair3 P k q x u z t + pair3 P k q x v z t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, add_zero]
  | add t₁ t₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]; ring
  | tmul f w =>
    induction w using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero, add_zero]
    | add w₁ w₂ ih₁ ih₂ =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, ih₁, ih₂]; ring
    | tmul v' γ =>
      induction v' using TensorProduct.induction_on with
      | zero => rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, map_zero, map_zero, add_zero]
      | add v₁ v₂ ih₁ ih₂ =>
        rw [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, map_add, map_add, ih₁, ih₂]; ring
      | tmul v'' β =>
        rw [pair3_tmul, cobarPair3_tmul, cobarPair2_tmul, map_add,
          pair3_tmul, cobarPair3_tmul, cobarPair2_tmul,
          pair3_tmul, cobarPair3_tmul, cobarPair2_tmul]; ring

private lemma pair3_smul_y
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (k : ℕ) (q : Fin 3) (x : SteenrodAlgebra) (r : ZMod 2) (u z : SteenrodAlgebra)
    (t : MCochain k 3) :
    pair3 P k q x (r • u) z t = r * pair3 P k q x u z t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, mul_zero]
  | add t₁ t₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]; ring
  | tmul f w =>
    induction w using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, mul_zero]
    | add w₁ w₂ ih₁ ih₂ => rw [TensorProduct.tmul_add, map_add, map_add, ih₁, ih₂]; ring
    | tmul v' γ =>
      induction v' using TensorProduct.induction_on with
      | zero => rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, map_zero, mul_zero]
      | add v₁ v₂ ih₁ ih₂ =>
        rw [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, map_add, ih₁, ih₂]; ring
      | tmul v'' β =>
        rw [pair3_tmul, cobarPair3_tmul, cobarPair2_tmul, map_smul, smul_eq_mul,
          pair3_tmul, cobarPair3_tmul, cobarPair2_tmul]; ring

private lemma pair3_add_x
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (k : ℕ) (q : Fin 3) (u v y z : SteenrodAlgebra) (t : MCochain k 3) :
    pair3 P k q (u + v) y z t = pair3 P k q u y z t + pair3 P k q v y z t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, add_zero]
  | add t₁ t₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]; ring
  | tmul f w =>
    induction w using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero, add_zero]
    | add w₁ w₂ ih₁ ih₂ =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, ih₁, ih₂]; ring
    | tmul v' γ =>
      induction v' using TensorProduct.induction_on with
      | zero => rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, map_zero, map_zero, add_zero]
      | add v₁ v₂ ih₁ ih₂ =>
        rw [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, map_add, map_add, ih₁, ih₂]; ring
      | tmul v'' β =>
        induction v'' using TensorProduct.induction_on with
        | zero =>
          rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
            map_zero, map_zero, map_zero, add_zero]
        | add v₁ v₂ ih₁ ih₂ =>
          rw [TensorProduct.add_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
            map_add, map_add, map_add, ih₁, ih₂]; ring
        | tmul r α =>
          rw [pair3_tmul, cobarPair3_tmul, cobarPair2_tmul, cobarPair1_tmul, map_add,
            pair3_tmul, cobarPair3_tmul, cobarPair2_tmul, cobarPair1_tmul,
            pair3_tmul, cobarPair3_tmul, cobarPair2_tmul, cobarPair1_tmul]; ring

private lemma pair3_smul_x
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (k : ℕ) (q : Fin 3) (r : ZMod 2) (u y z : SteenrodAlgebra) (t : MCochain k 3) :
    pair3 P k q (r • u) y z t = r * pair3 P k q u y z t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, mul_zero]
  | add t₁ t₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]; ring
  | tmul f w =>
    induction w using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, mul_zero]
    | add w₁ w₂ ih₁ ih₂ => rw [TensorProduct.tmul_add, map_add, map_add, ih₁, ih₂]; ring
    | tmul v' γ =>
      induction v' using TensorProduct.induction_on with
      | zero => rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, map_zero, mul_zero]
      | add v₁ v₂ ih₁ ih₂ =>
        rw [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, map_add, ih₁, ih₂]; ring
      | tmul v'' β =>
        induction v'' using TensorProduct.induction_on with
        | zero =>
          rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
            map_zero, map_zero, mul_zero]
        | add v₁ v₂ ih₁ ih₂ =>
          rw [TensorProduct.add_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
            map_add, map_add, ih₁, ih₂]; ring
        | tmul s α =>
          rw [pair3_tmul, cobarPair3_tmul, cobarPair2_tmul, cobarPair1_tmul, map_smul,
            smul_eq_mul, pair3_tmul, cobarPair3_tmul, cobarPair2_tmul, cobarPair1_tmul]; ring

private lemma pair3_eq_zero_of_hom
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2) (hP : MilnorPairingProps P)
    (k : ℕ) (q : Fin 3) (t : MCochain k 3) (x y z' : SteenrodAlgebra)
    (h0 : ∀ (a b c : ℕ) (x' : steenrodDegreePiece a) (y' : steenrodDegreePiece b)
        (z'' : steenrodDegreePiece c), pair3 P k q x'.1 y'.1 z''.1 t = 0) :
    pair3 P k q x y z' t = 0 := by
  have hspan : ∀ (w : SteenrodAlgebra), w ∈ ⨆ n : ℕ, steenrodDegreePiece n := fun w => by
    rw [iSup_steenrodDegreePiece]; trivial
  let pZ (u v : SteenrodAlgebra) : Submodule (ZMod 2) SteenrodAlgebra :=
    { carrier := { w | pair3 P k q u v w t = 0 }
      add_mem' := fun hu hv => by change pair3 P k q u v (_ + _) t = 0; rw [pair3_add_z, hu, hv, add_zero]
      zero_mem' := pair3_zero_right P hP k q (Submodule.zero_mem _) t
      smul_mem' := fun r _ hu => by change pair3 P k q u v (r • _) t = 0; rw [pair3_smul_z, hu, mul_zero] }
  have hxy : ∀ (a b : ℕ) (x' : steenrodDegreePiece a) (y' : steenrodDegreePiece b)
      (z'' : SteenrodAlgebra), pair3 P k q x'.1 y'.1 z'' t = 0 := fun a b x' y' z'' =>
    (iSup_le (fun c z'' hz'' => h0 a b c x' y' ⟨z'', hz''⟩) : (⨆ c, steenrodDegreePiece c) ≤ pZ x'.1 y'.1)
      (hspan z'')
  let pY (u z'' : SteenrodAlgebra) : Submodule (ZMod 2) SteenrodAlgebra :=
    { carrier := { v | pair3 P k q u v z'' t = 0 }
      add_mem' := fun hu hv => by change pair3 P k q u (_ + _) z'' t = 0; rw [pair3_add_y, hu, hv, add_zero]
      zero_mem' := pair3_zero_mid P hP k q (Submodule.zero_mem _) t
      smul_mem' := fun r _ hu => by change pair3 P k q u (r • _) z'' t = 0; rw [pair3_smul_y, hu, mul_zero] }
  have hx : ∀ (a : ℕ) (x' : steenrodDegreePiece a) (y'' z'' : SteenrodAlgebra),
      pair3 P k q x'.1 y'' z'' t = 0 := fun a x' y'' z'' =>
    (iSup_le (fun b y'' hy'' => hxy a b x' ⟨y'', hy''⟩ z'') : (⨆ b, steenrodDegreePiece b) ≤ pY x'.1 z'')
      (hspan y'')
  let pX (y'' z'' : SteenrodAlgebra) : Submodule (ZMod 2) SteenrodAlgebra :=
    { carrier := { u | pair3 P k q u y'' z'' t = 0 }
      add_mem' := fun hu hv => by change pair3 P k q (_ + _) y'' z'' t = 0; rw [pair3_add_x, hu, hv, add_zero]
      zero_mem' := pair3_zero_left P hP k q (Submodule.zero_mem _) t
      smul_mem' := fun r _ hu => by change pair3 P k q (r • _) y'' z'' t = 0; rw [pair3_smul_x, hu, mul_zero] }
  exact (iSup_le (fun a x' hx' => hx a ⟨x', hx'⟩ y z') : (⨆ a, steenrodDegreePiece a) ≤ pX y z') (hspan x)

/-! ### Construction of the 2-cocycle `z_φ ∈ mCochainPiece (k + 1) 2 N` -/

set_option maxHeartbeats 1200000 in
private lemma exists_cocycle_for_functional {k : ℕ} {hk : 3 ≤ k} {M : AdemRightMulMatrix k}
    {P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2} (hP : MilnorPairingProps P)
    (sec : BarToC0Section k hk M P) {N : ℕ} (hNle : N ≤ 2 ^ (k + 2) + 1)
    (φ : kerC0Submodule k N →ₗ[ZMod 2] ZMod 2)
    (hφ_dec : ∀ w ∈ decomposableKerSubmodule k N, φ w = 0) :
    ∃ z : MCochain (k + 1) 2,
      IsCocycle2 (k + 1) z ∧
      z ∈ mCochainPiece (k + 1) 2 N ∧
      ∀ (q : Fin 3) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hN : mStarDeg (k + 1) q + a + b = N)
        (x : steenrodDegreePiece a) (y : steenrodDegreePiece b),
        pair2 P (k + 1) q x.1 y.1 z = φ (barCycleBilin hP sec hNle q a b ha hb hN x y) := by
  classical
  have hpiece : ∀ (q : Fin 3) (a : ℕ),
      ∃ z : MCochain (k + 1) 2,
        z ∈ mCochainPiece (k + 1) 2 N ∧
        ∀ (q' : Fin 3) {a' b' : ℕ} (x : steenrodDegreePiece a') (y : steenrodDegreePiece b'),
          pair2 P (k + 1) q' x.1 y.1 z =
            if hq : q' = q then
              if ha' : a' = a then
                if hcond : 1 ≤ a ∧ mStarDeg (k + 1) q + a + 1 ≤ N ∧
                    b' = N - mStarDeg (k + 1) q - a then
                  φ (barCycleBilin hP sec hNle q a (N - mStarDeg (k + 1) q - a)
                    hcond.1 (by omega) (by omega)
                    ⟨x.1, ha' ▸ x.2⟩ ⟨y.1, hcond.2.2 ▸ y.2⟩)
                else 0
              else 0
            else 0 := by
    intro q a
    by_cases hcond : 1 ≤ a ∧ mStarDeg (k + 1) q + a + 1 ≤ N
    · let b := N - mStarDeg (k + 1) q - a
      have hb : 1 ≤ b := by omega
      have hN : mStarDeg (k + 1) q + a + b = N := by omega
      let B : steenrodDegreePiece a →ₗ[ZMod 2] steenrodDegreePiece b →ₗ[ZMod 2] ZMod 2 :=
        (LinearMap.llcomp (ZMod 2) _ _ _ φ).comp
          (barCycleBilin hP sec hNle q a b hcond.1 hb hN)
      obtain ⟨z, hz_mem, hz_pair⟩ := dualize_bilinear_piece P hP (k + 1) q a b hcond.1 hb B
      refine ⟨z, hN ▸ hz_mem, fun q' a' b' x y => ?_⟩
      rw [hz_pair q' x y]
      by_cases hq : q' = q
      · simp only [hq, ↓reduceDIte]
        by_cases ha' : a' = a
        · simp only [ha', ↓reduceDIte]
          by_cases hb' : b' = b
          · have hb_rfl : b = N - mStarDeg (k + 1) q - a := rfl
            simp only [hb', hcond.1, hcond.2, hb_rfl, and_self, ↓reduceDIte]; rfl
          · simp [hb', b]
        · simp [ha']
      · simp [hq]
    · refine ⟨0, Submodule.zero_mem _, fun q' a' b' x y => ?_⟩
      simp only [map_zero]
      symm
      split_ifs with hq ha' hc
      · exact absurd ⟨hc.1, hc.2.1⟩ hcond
      · rfl
      · rfl
      · rfl
  choose zPiece hz_mem hz_pair using hpiece
  let z : MCochain (k + 1) 2 :=
    ∑ q : Fin 3, ∑ a ∈ Finset.range (N + 1), zPiece q a
  have hz_deg : z ∈ mCochainPiece (k + 1) 2 N :=
    Submodule.sum_mem _ fun q _ => Submodule.sum_mem _ fun a _ => hz_mem q a
  have hz_eval : ∀ (q : Fin 3) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
      (hN : mStarDeg (k + 1) q + a + b = N)
      (x : steenrodDegreePiece a) (y : steenrodDegreePiece b),
      pair2 P (k + 1) q x.1 y.1 z = φ (barCycleBilin hP sec hNle q a b ha hb hN x y) := by
    intro q a b ha hb hN x y
    simp only [z, map_sum]
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single a]
      · rw [hz_pair q a q x y]
        have hb_eq : b = N - mStarDeg (k + 1) q - a := by omega
        have hcond : 1 ≤ a ∧ mStarDeg (k + 1) q + a + 1 ≤ N ∧
            b = N - mStarDeg (k + 1) q - a := ⟨ha, by omega, hb_eq⟩
        rw [dif_pos rfl, dif_pos rfl, dif_pos hcond]
        congr 1; apply Subtype.ext; funext i
        simp only [barCycleBilin, LinearMap.coe_mk, AddHom.coe_mk, barCycleVal]
        subst hb_eq; rfl
      · intro a' _ ha'
        rw [hz_pair q a' q x y]
        simp [Ne.symm ha']
      · intro hnot
        exact absurd (Finset.mem_range.2 (by omega)) hnot
    · intro q' _ hq'
      refine Finset.sum_eq_zero fun a' _ => ?_
      rw [hz_pair q' a' q x y]
      simp [Ne.symm hq']
    · intro hnot; exact absurd (Finset.mem_univ q) hnot
  refine ⟨z, ?_, hz_deg, hz_eval⟩
  -- Prove `IsCocycle2 (k + 1) z`, i.e. `mCobarDiff (k + 1) 2 z = 0`
  change mCobarDiff (k + 1) 2 z = 0
  refine eq_zero_of_pair3_eq_zero P hP (k + 1) _ fun q x y z' => ?_
  have hspan : ∀ (w : SteenrodAlgebra), w ∈ ⨆ n : ℕ, steenrodDegreePiece n := fun w => by
    rw [iSup_steenrodDegreePiece]; trivial
  have hhom : ∀ (a b c : ℕ) (x : steenrodDegreePiece a) (y : steenrodDegreePiece b)
      (z' : steenrodDegreePiece c),
      pair3 P (k + 1) q x.1 y.1 z'.1 (mCobarDiff (k + 1) 2 z) = 0 := by
    intro a b c x y z'
    by_cases ha : a = 0
    · subst ha; exact pair3_zero_left P hP (k + 1) q x.2 _
    by_cases hb : b = 0
    · subst hb; exact pair3_zero_mid P hP (k + 1) q y.2 _
    by_cases hc : c = 0
    · subst hc; exact pair3_zero_right P hP (k + 1) q z'.2 _
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have hc1 : 1 ≤ c := by omega
    rw [pair3_mCobarDiff2 P hP (k + 1) q ha1 hb1 hc1 x.2 y.2 z'.2 z]
    by_cases htot : mStarDeg (k + 1) q + a + b + c = N
    · have h1 := hz_eval q (a + b) c (by omega) hc1 (by omega)
        ⟨x.1 * y.1, steenrodDegreePiece_mul_mem a b x.2 y.2⟩ z'
      have h2 := hz_eval q a (b + c) ha1 (by omega) (by omega)
        x ⟨y.1 * z'.1, steenrodDegreePiece_mul_mem b c y.2 z'.2⟩
      rw [h1, h2]
      have hco : (if q = 0 then
          P (xiOnePowTwo (k + 1)).1 z'.1 * pair2 P (k + 1) 1 x.1 y.1 z +
            P (xiOnePowTwo (k + 2)).1 z'.1 * pair2 P (k + 1) 2 x.1 y.1 z
          else 0) =
          if hq : q = 0 then
            (if hc1' : c = 2 ^ (k + 1) then
              P (xiOnePowTwo (k + 1)).1 z'.1 *
                φ (barCycleBilin hP sec hNle 1 a b ha1 hb1
                  (by subst hq; subst hc1'; simp only [mStarDeg_0, mStarDeg_1] at htot ⊢; omega) x y)
            else 0) +
            (if hc2' : c = 2 ^ (k + 2) then
              P (xiOnePowTwo (k + 2)).1 z'.1 *
                φ (barCycleBilin hP sec hNle 2 a b ha1 hb1
                  (by subst hq; subst hc2'; simp only [mStarDeg_0, mStarDeg_2] at htot ⊢; omega) x y)
            else 0)
          else 0 := by
        by_cases hq : q = 0
        · subst hq
          simp only [↓reduceIte, ↓reduceDIte]
          congr 1
          · by_cases hc1' : c = 2 ^ (k + 1)
            · subst hc1'
              simp only [↓reduceDIte]
              congr 1
              exact hz_eval 1 a b ha1 hb1 (by simp only [mStarDeg_0, mStarDeg_1] at htot ⊢; omega) x y
            · simp only [eq_false hc1', ↓reduceDIte]
              rw [hP.graded (2 ^ (k + 1)) c (Ne.symm hc1') _ (xiOnePowTwo_mem_milnorDegreePiece _) z'.1 z'.2,
                zero_mul]
          · by_cases hc2' : c = 2 ^ (k + 2)
            · subst hc2'
              simp only [↓reduceDIte]
              congr 1
              exact hz_eval 2 a b ha1 hb1 (by simp only [mStarDeg_0, mStarDeg_2] at htot ⊢; omega) x y
            · simp only [eq_false hc2', ↓reduceDIte]
              rw [hP.graded (2 ^ (k + 2)) c (Ne.symm hc2') _ (xiOnePowTwo_mem_milnorDegreePiece _) z'.1 z'.2,
                zero_mul]
        · simp only [eq_false hq, ↓reduceIte, ↓reduceDIte]
      rw [hco]
      -- Combine into `φ` of a single cycle in `decomposableKerSubmodule k N`
      let wComb : kerC0Submodule k N :=
        barCycleBilin hP sec hNle q (a + b) c (by omega) hc1 (by omega)
          ⟨x.1 * y.1, steenrodDegreePiece_mul_mem a b x.2 y.2⟩ z' +
        barCycleBilin hP sec hNle q a (b + c) ha1 (by omega) (by omega)
          x ⟨y.1 * z'.1, steenrodDegreePiece_mul_mem b c y.2 z'.2⟩ +
        if hq : q = 0 then
          (if hc1' : c = 2 ^ (k + 1) then
            P (xiOnePowTwo (k + 1)).1 z'.1 •
              barCycleBilin hP sec hNle 1 a b ha1 hb1
                (by subst hq; subst hc1'; simp only [mStarDeg_0, mStarDeg_1] at htot ⊢; omega) x y
          else 0) +
          (if hc2' : c = 2 ^ (k + 2) then
            P (xiOnePowTwo (k + 2)).1 z'.1 •
              barCycleBilin hP sec hNle 2 a b ha1 hb1
                (by subst hq; subst hc2'; simp only [mStarDeg_0, mStarDeg_2] at htot ⊢; omega) x y
          else 0)
        else 0
      have hφ_eq : φ (barCycleBilin hP sec hNle q (a + b) c (by omega) hc1 (by omega)
            ⟨x.1 * y.1, steenrodDegreePiece_mul_mem a b x.2 y.2⟩ z') +
          φ (barCycleBilin hP sec hNle q a (b + c) ha1 (by omega) (by omega)
            x ⟨y.1 * z'.1, steenrodDegreePiece_mul_mem b c y.2 z'.2⟩) +
          (if hq : q = 0 then
            (if hc1' : c = 2 ^ (k + 1) then
              P (xiOnePowTwo (k + 1)).1 z'.1 *
                φ (barCycleBilin hP sec hNle 1 a b ha1 hb1
                  (by subst hq; subst hc1'; simp only [mStarDeg_0, mStarDeg_1] at htot ⊢; omega) x y)
            else 0) +
            (if hc2' : c = 2 ^ (k + 2) then
              P (xiOnePowTwo (k + 2)).1 z'.1 *
                φ (barCycleBilin hP sec hNle 2 a b ha1 hb1
                  (by subst hq; subst hc2'; simp only [mStarDeg_0, mStarDeg_2] at htot ⊢; omega) x y)
            else 0)
          else 0) = φ wComb := by
        simp only [wComb, map_add]
        congr 1
        by_cases hq : q = 0
        · simp only [hq, ↓reduceDIte, map_add]
          congr 1
          · by_cases hc1' : c = 2 ^ (k + 1)
            · simp only [hc1', ↓reduceDIte, map_smul, smul_eq_mul]
            · simp only [eq_false hc1', ↓reduceDIte, map_zero]
          · by_cases hc2' : c = 2 ^ (k + 2)
            · simp only [hc2', ↓reduceDIte, map_smul, smul_eq_mul]
            · simp only [eq_false hc2', ↓reduceDIte, map_zero]
        · simp only [eq_false hq, ↓reduceDIte, map_zero]
      rw [hφ_eq]
      apply hφ_dec wComb
      refine Submodule.subset_span ⟨mStarDeg (k + 1) q + b + c, by omega,
        x.1, by have hsub : N - (mStarDeg (k + 1) q + b + c) = a := by omega
                rw [hsub]; exact x.2,
        ⟨barCycleVal sec q b c hb1 hc1 (by omega) y z',
          barCycleVal_mem hP sec q b c hb1 hc1 (by omega) y z'⟩, ?_⟩
      intro i
      simp only [wComb, Submodule.coe_add, Pi.add_apply, barCycleBilin, LinearMap.coe_mk,
        AddHom.coe_mk, barCycleVal]
      have hs1_eq : sec.s1 q (a + b + c) (by omega) (by omega)
            ⟨x.1 * y.1 * z'.1, steenrodDegreePiece_mul_mem (a + b) c
              (steenrodDegreePiece_mul_mem a b x.2 y.2) z'.2⟩ i =
          sec.s1 q (a + (b + c)) (by omega) (by omega)
            ⟨x.1 * (y.1 * z'.1), steenrodDegreePiece_mul_mem a (b + c) x.2
              (steenrodDegreePiece_mul_mem b c y.2 z'.2)⟩ i :=
        sec_s1_congr sec q (Nat.add_assoc a b c) _ _ _ _ _ _ (mul_assoc x.1 y.1 z'.1) i
      have hP1 := P_xiOnePowTwo_mul P hP (k + 1) hb1 hc1 y.2 z'.2
      have hP2 := P_xiOnePowTwo_mul P hP (k + 2) hb1 hc1 y.2 z'.2
      rw [hs1_eq]
      simp only [hP1, hP2, zero_smul, dite_eq_ite, ite_self, add_zero, mul_add, mul_assoc]
      clear hφ_eq wComb hs1_eq hP1 hP2
      have hcancel3 : ∀ (a₁ b₁ c₁ e₁ f₁ : SteenrodAlgebra),
          (a₁ + b₁ + c₁) + (e₁ + b₁) + (f₁ + c₁) = a₁ + e₁ + f₁ := by
        intro a₁ b₁ c₁ e₁ f₁
        have h : (a₁ + b₁ + c₁) + (e₁ + b₁) + (f₁ + c₁) =
            (a₁ + e₁ + f₁) + (b₁ + b₁) + (c₁ + c₁) := by abel
        rw [h, add_self_zmod2 b₁, add_self_zmod2 c₁, add_zero, add_zero]
      have hcancel2 : ∀ (a₁ b₁ e₁ : SteenrodAlgebra),
          (a₁ + b₁) + (e₁ + b₁) = a₁ + e₁ := by
        intro a₁ b₁ e₁
        have h : (a₁ + b₁) + (e₁ + b₁) = (a₁ + e₁) + (b₁ + b₁) := by abel
        rw [h, add_self_zmod2 b₁, add_zero]
      by_cases hq : q = 0
      · subst hq
        simp only [↓reduceDIte, ↓reduceIte, Submodule.coe_add, Pi.add_apply, add_zero, mul_add]
        by_cases hc1' : c = 2 ^ (k + 1)
        · subst hc1'
          have hne2 : 2 ^ (k + 1) ≠ 2 ^ (k + 2) := by
            have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
            have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
            omega
          simp only [↓reduceDIte, eq_false hne2, SetLike.val_smul, Pi.smul_apply, barCycleVal,
            Fin.reduceEq, Submodule.coe_zero, Pi.zero_apply, add_zero, mul_zero, smul_add,
            mul_smul_comm]
          exact hcancel3 _ _ _ _ _
        · by_cases hc2' : c = 2 ^ (k + 2)
          · subst hc2'
            simp only [↓reduceDIte, eq_false hc1', SetLike.val_smul, Pi.smul_apply, barCycleVal,
              Fin.reduceEq, Submodule.coe_zero, Pi.zero_apply, zero_add, add_zero, mul_zero,
              smul_add, mul_smul_comm]
            exact hcancel3 _ _ _ _ _
          · simp only [eq_false hc1', eq_false hc2', ↓reduceDIte, Submodule.coe_zero,
              Pi.zero_apply, add_zero, mul_zero]
            exact hcancel2 _ _ _
      · simp only [eq_false hq, ↓reduceDIte, ↓reduceIte, Submodule.coe_zero, Pi.zero_apply,
          add_zero, mul_zero]
        exact hcancel2 _ _ _
    · rw [pair2_eq_zero_of_mem_mCochainPiece_ne P hP (k + 1) N z hz_deg q
          (steenrodDegreePiece_mul_mem a b x.2 y.2) z'.2 (by omega),
        pair2_eq_zero_of_mem_mCochainPiece_ne P hP (k + 1) N z hz_deg q
          x.2 (steenrodDegreePiece_mul_mem b c y.2 z'.2) (by omega),
        zero_add]
      by_cases hq : q = 0
      · subst hq
        simp only [↓reduceIte]
        have h1 : P (xiOnePowTwo (k + 1)).1 z'.1 * pair2 P (k + 1) 1 x.1 y.1 z = 0 := by
          by_cases hc1' : c = 2 ^ (k + 1)
          · subst hc1'
            rw [pair2_eq_zero_of_mem_mCochainPiece_ne P hP (k + 1) N z hz_deg 1 x.2 y.2
              (by simp only [mStarDeg_0, mStarDeg_1] at htot ⊢; omega), mul_zero]
          · rw [hP.graded (2 ^ (k + 1)) c (Ne.symm hc1') _ (xiOnePowTwo_mem_milnorDegreePiece _) z'.1 z'.2,
              zero_mul]
        have h2 : P (xiOnePowTwo (k + 2)).1 z'.1 * pair2 P (k + 1) 2 x.1 y.1 z = 0 := by
          by_cases hc2' : c = 2 ^ (k + 2)
          · subst hc2'
            rw [pair2_eq_zero_of_mem_mCochainPiece_ne P hP (k + 1) N z hz_deg 2 x.2 y.2
              (by simp only [mStarDeg_0, mStarDeg_2] at htot ⊢; omega), mul_zero]
          · rw [hP.graded (2 ^ (k + 2)) c (Ne.symm hc2') _ (xiOnePowTwo_mem_milnorDegreePiece _) z'.1 z'.2,
              zero_mul]
        rw [h1, h2, add_zero, zero_add]
      · simp only [eq_false hq, ↓reduceIte, add_zero]
  exact pair3_eq_zero_of_hom P hP (k + 1) q (mCobarDiff (k + 1) 2 z) x y z' hhom

/-! ### Cycle evaluation and coboundary reduction -/

private lemma degC0''_ne_of_not_inHNRang {k N : ℕ} (_hk : 3 ≤ k) (hN2 : 2 ≤ N)
    (hnot : ¬ InHNRang k N) (i : Fin (2 * (k + 1))) : degC0'' k i ≠ N := by
  intro heq
  apply hnot
  unfold degC0'' at heq
  split_ifs at heq with hi
  · by_cases hi0 : i.1 = 0
    · rw [hi0] at heq; simp at heq; omega
    · left
      refine ⟨?_, ?_, ?_⟩
      · rw [← heq]
        have : 2 ^ i.1 = 2 * 2 ^ (i.1 - 1) := by
          rw [← Nat.pow_succ']; congr 1; omega
        rw [this]; exact even_two_mul _
      · omega
      · rw [← heq]; exact Nat.pow_le_pow_right (by omega) (by omega)
  · by_cases hi0 : i.1 - (k + 1) = 0
    · rw [hi0] at heq; simp at heq; right; left; omega
    · left
      refine ⟨?_, ?_, ?_⟩
      · rw [← heq]
        have h1 : Even (2 ^ (k + 1)) := by
          rw [Nat.pow_succ, mul_comm]; exact even_two_mul _
        have h2 : Even (2 ^ (i.1 - (k + 1))) := by
          have : 2 ^ (i.1 - (k + 1)) = 2 * 2 ^ (i.1 - (k + 1) - 1) := by
            rw [← Nat.pow_succ']; congr 1; omega
          rw [this]; exact even_two_mul _
        exact h1.add h2
      · omega
      · rw [← heq]
        have hle : 2 ^ (i.1 - (k + 1)) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have h3 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega

private lemma degC0''_ne_pow_succ {k : ℕ} (i : Fin (2 * (k + 1))) :
    degC0'' k i ≠ 2 ^ (k + 1) ∧ degC0'' k i ≠ 2 ^ (k + 2) := by
  unfold degC0''
  split_ifs with hi
  · have h1 : 2 ^ i.1 < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) hi
    have h2 : 2 ^ (k + 1) < 2 ^ (k + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  · have hpos : 1 ≤ 2 ^ (i.1 - (k + 1)) := Nat.one_le_two_pow
    have hle : 2 ^ (i.1 - (k + 1)) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have h2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; omega
    omega

private lemma eval_phi_on_cycle {k : ℕ} {hk : 3 ≤ k} {M : AdemRightMulMatrix k}
    {P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2} (hP : MilnorPairingProps P)
    (sec : BarToC0Section k hk M P) {N : ℕ} (hN2 : 2 ≤ N) (hNle : N ≤ 2 ^ (k + 2) + 1)
    (hnot : ¬ InHNRang k N) (φ : kerC0Submodule k N →ₗ[ZMod 2] ZMod 2)
    (z : MCochain (k + 1) 2)
    (hz_eval : ∀ (q : Fin 3) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
      (hN : mStarDeg (k + 1) q + a + b = N)
      (x : steenrodDegreePiece a) (y : steenrodDegreePiece b),
      pair2 P (k + 1) q x.1 y.1 z = φ (barCycleBilin hP sec hNle q a b ha hb hN x y))
    (w : kerC0Submodule k N) :
    φ w = ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => degC0'' k i < N),
      pair2 P (k + 1) 0 (w.1 i) (Specs.SteenrodAlgebra.sq (degC0'' k i)) z := by
  classical
  have hmul_mem : ∀ i : Fin (2 * (k + 1)),
      w.1 i * Specs.SteenrodAlgebra.sq (degC0'' k i) ∈ steenrodDegreePiece N := by
    intro i
    by_cases hlt : degC0'' k i < N
    · have hm := steenrodDegreePiece_mul_mem (N - degC0'' k i) (degC0'' k i)
        (w.2.1 i).2 (sq_mem_degreePiece (degC0'' k i))
      have : N - degC0'' k i + degC0'' k i = N := by omega
      rwa [this] at hm
    · have hgt : N < degC0'' k i := by
        have hne := degC0''_ne_of_not_inHNRang hk hN2 hnot i
        omega
      rw [(w.2.1 i).1 hgt, zero_mul]
      exact Submodule.zero_mem _
  have hsum_w : w = ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => degC0'' k i < N),
      if hlt : degC0'' k i < N then
        barCycleBilin hP sec hNle 0 (N - degC0'' k i) (degC0'' k i) (by omega)
          (one_le_degC0'' k i)
          (by simp only [mStarDeg_0]; omega)
          ⟨w.1 i, (w.2.1 i).2⟩ ⟨Specs.SteenrodAlgebra.sq (degC0'' k i), sq_mem_degreePiece _⟩
      else 0 := by
    apply Subtype.ext; funext j
    simp only [Submodule.coe_sum, Finset.sum_apply]
    have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => degC0'' k i < N),
        (if hlt : degC0'' k i < N then
          barCycleBilin hP sec hNle 0 (N - degC0'' k i) (degC0'' k i) (by omega)
            (one_le_degC0'' k i)
            (by simp only [mStarDeg_0]; omega)
            ⟨w.1 i, (w.2.1 i).2⟩ ⟨Specs.SteenrodAlgebra.sq (degC0'' k i), sq_mem_degreePiece _⟩
        else 0).1 j =
        (if j = i then w.1 i else 0) +
          sec.s1 0 N (by omega) (by simp only [mStarDeg_0]; omega)
            ⟨w.1 i * Specs.SteenrodAlgebra.sq (degC0'' k i), hmul_mem i⟩ j := by
      intro i hi
      have hlt : degC0'' k i < N := (Finset.mem_filter.1 hi).2
      simp only [hlt, ↓reduceDIte, barCycleBilin, LinearMap.coe_mk, AddHom.coe_mk, barCycleVal]
      have hne := degC0''_ne_pow_succ i
      simp only [eq_false hne.1, eq_false hne.2, ↓reduceDIte, add_zero]
      rw [sec.hs1_gen0 i (one_le_degC0'' k i) (by simp only [mStarDeg_0]; omega)]
      simp only [mul_ite, mul_one, mul_zero]
      congr 1
      exact sec_s1_congr sec 0 (by omega : N - degC0'' k i + degC0'' k i = N) _ _ _ _ _ _ rfl j
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hfirst : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => degC0'' k i < N),
        if j = i then w.1 i else 0) = w.1 j := by
      by_cases hj : degC0'' k j < N
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Ne.symm hij]
        · intro hnot; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) hnot
      · have hgt : N < degC0'' k j := by
          have hne := degC0''_ne_of_not_inHNRang hk hN2 hnot j
          omega
        rw [(w.2.1 j).1 hgt]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hlt : degC0'' k i < N := (Finset.mem_filter.1 hi).2
        have hij : j ≠ i := by intro h; subst h; omega
        simp [hij]
    have hsecond : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => degC0'' k i < N),
        sec.s1 0 N (by omega) (by simp only [mStarDeg_0]; omega)
          ⟨w.1 i * Specs.SteenrodAlgebra.sq (degC0'' k i), hmul_mem i⟩ j) = 0 := by
      rw [← Finset.sum_apply, ← map_sum]
      have hsum_zero : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => degC0'' k i < N),
          (⟨w.1 i * Specs.SteenrodAlgebra.sq (degC0'' k i), hmul_mem i⟩ :
            steenrodDegreePiece N)) = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, Submodule.coe_zero]
        rw [Finset.sum_subset (Finset.subset_univ _)]
        · exact w.2.2
        · intro i _ hi
          have hgt : N < degC0'' k i := by
            have hne := degC0''_ne_of_not_inHNRang hk hN2 hnot i
            have hnotlt : ¬ degC0'' k i < N := fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
            omega
          dsimp only
          rw [(w.2.1 i).1 hgt, zero_mul]
      rw [hsum_zero, map_zero]; rfl
    rw [hfirst, hsecond, add_zero]
  conv_lhs => rw [hsum_w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : degC0'' k i < N := (Finset.mem_filter.1 hi).2
  simp only [hlt, ↓reduceDIte]
  exact (hz_eval 0 (N - degC0'' k i) (degC0'' k i) (by omega)
    (one_le_degC0'' k i)
    (by simp only [mStarDeg_0]; omega)
    ⟨w.1 i, (w.2.1 i).2⟩ ⟨Specs.SteenrodAlgebra.sq (degC0'' k i), sq_mem_degreePiece _⟩).symm

private lemma sum_pair2_mCobarDiff1_cycle {k N : ℕ} (hk : 3 ≤ k) (hN2 : 2 ≤ N)
    (hnot : ¬ InHNRang k N)
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2) (hP : MilnorPairingProps P)
    (b : MCochain (k + 1) 1) (w : kerC0Submodule k N) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => degC0'' k i < N),
      pair2 P (k + 1) 0 (w.1 i) (Specs.SteenrodAlgebra.sq (degC0'' k i))
        (mCobarDiff (k + 1) 1 b)) = 0 := by
  have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => degC0'' k i < N),
      pair2 P (k + 1) 0 (w.1 i) (Specs.SteenrodAlgebra.sq (degC0'' k i))
        (mCobarDiff (k + 1) 1 b) =
      pair1 P (k + 1) 0 (w.1 i * Specs.SteenrodAlgebra.sq (degC0'' k i)) b := by
    intro i hi
    have hlt : degC0'' k i < N := (Finset.mem_filter.1 hi).2
    rw [pair2_mCobarDiff1 P hP (k + 1) 0 (by omega)
      (one_le_degC0'' k i)
      (w.2.1 i).2 (sq_mem_degreePiece _) b]
    have hne := degC0''_ne_pow_succ i
    rw [P_xiOnePowTwo_sq P hP (k + 1) (degC0'' k i), P_xiOnePowTwo_sq P hP (k + 2) (degC0'' k i)]
    simp [Ne.symm hne.1, Ne.symm hne.2]
  rw [Finset.sum_congr rfl hterm, ← pair1_sum_x]
  have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => degC0'' k i < N),
      w.1 i * Specs.SteenrodAlgebra.sq (degC0'' k i)) = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ _)]
    · exact w.2.2
    · intro i _ hi
      have hgt : N < degC0'' k i := by
        have hne := degC0''_ne_of_not_inHNRang hk hN2 hnot i
        have hnotlt : ¬ degC0'' k i < N := fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
        omega
      rw [(w.2.1 i).1 hgt, zero_mul]
  rw [hsum, pair1_zero_x]

/-! ### Degree classification of `ext2Family (k + 1) D` -/

private lemma jPairCocycle_mem_piece (k i l : ℕ) :
    jPairCocycle k i l ∈ mCochainPiece k 2 (2 ^ i + 2 ^ l) := by
  refine Submodule.subset_span ⟨0, 2 ^ i + 2 ^ l, mStarOne k, hPairCocycle i l, by omega,
    Submodule.subset_span ⟨0, rfl, rfl⟩, ?_, rfl⟩
  refine Submodule.subset_span ⟨2 ^ i, 2 ^ l, rfl, hCocycle i, ?_, xiOnePowTwo l,
    xiOnePowTwo_mem_milnorDegreePiece l, rfl⟩
  refine Submodule.subset_span ⟨0, 2 ^ i, by omega, (1 : ZMod 2), by simp [cobarDegreePiece],
    xiOnePowTwo i, xiOnePowTwo_mem_milnorDegreePiece i, rfl⟩

private lemma ext2Family_deg_ne {k N : ℕ} (hk : 3 ≤ k) (hN2 : 2 ≤ N) (hNle : N ≤ 2 ^ (k + 2) + 1)
    (hnot : ¬ InHNRang k N) (D : Theorem262Data (k + 1)) (hD : Theorem262Conditions (k + 1) D)
    (idx : Ext2Idx (k + 1))
    (hneq1 : N = 2 ^ k + 1 → idx ≠ Sum.inl ⟨(⟨0, by omega⟩, ⟨k, by omega⟩), by simp, by dsimp; omega⟩)
    (hneq2 : N = 3 * 2 ^ k + 1 → idx ≠ Sum.inr (Sum.inl ⟨⟨0, by omega⟩, by dsimp; omega⟩)) :
    ∃ t : ℕ, t ≠ N ∧ ext2Family (k + 1) D idx ∈ mCochainPiece (k + 1) 2 t := by
  rcases idx with p | i | u
  · refine ⟨2 ^ p.1.1.1 + 2 ^ p.1.2.1, ?_, jPairCocycle_mem_piece (k + 1) p.1.1.1 p.1.2.1⟩
    intro heq
    by_cases hi0 : p.1.1.1 = 0
    · by_cases hl0 : p.1.2.1 = 0
      · apply hnot; left
        refine ⟨?_, by omega, ?_⟩
        · rw [← heq, hi0, hl0]; decide
        · rw [← heq, hi0, hl0]
          have : 2 ≤ 2 ^ (k + 2) :=
            le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
          omega
      · have hl2 : 2 ≤ p.1.2.1 := by have := p.2.2; omega
        by_cases hlk : p.1.2.1 < k
        · apply hnot; right; right
          exact ⟨p.1.2.1, hl2, hlk, Or.inl (by rw [← heq, hi0]; omega)⟩
        · have hle : p.1.2.1 = k := by have := p.1.2.2; omega
          have hN : N = 2 ^ k + 1 := by rw [← heq, hi0, hle]; omega
          apply hneq1 hN
          apply congrArg Sum.inl; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
    · have hl0 : p.1.2.1 ≠ 0 := by have := p.2.1; omega
      apply hnot; left
      refine ⟨?_, by omega, ?_⟩
      · rw [← heq]
        have h1 : Even (2 ^ p.1.1.1) := by
          have : 2 ^ p.1.1.1 = 2 * 2 ^ (p.1.1.1 - 1) := by rw [← Nat.pow_succ']; congr 1; omega
          rw [this]; exact even_two_mul _
        have h2 : Even (2 ^ p.1.2.1) := by
          have : 2 ^ p.1.2.1 = 2 * 2 ^ (p.1.2.1 - 1) := by rw [← Nat.pow_succ']; congr 1; omega
          rw [this]; exact even_two_mul _
        exact h1.add h2
      · rw [← heq]
        have h1 : 2 ^ p.1.1.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by have := p.1.1.2; omega)
        have h2 : 2 ^ p.1.2.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by have := p.1.2.2; omega)
        have h3 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; omega
        omega
  · refine ⟨2 ^ i.1.1 + 2 ^ (k + 1) + 2 ^ ((k + 1) - 1), ?_, hD.pre2_degree i⟩
    intro heq
    have hsub : (k + 1) - 1 = k := by omega
    rw [hsub] at heq
    by_cases hi0 : i.1.1 = 0
    · have hN : N = 3 * 2 ^ k + 1 := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
        rw [← heq, hi0]; omega
      apply hneq2 hN
      apply congrArg (fun x => Sum.inr (Sum.inl x))
      apply Subtype.ext; apply Fin.ext; exact hi0
    · apply hnot; left
      refine ⟨?_, by omega, ?_⟩
      · rw [← heq]
        have h1 : Even (2 ^ i.1.1) := by
          have : 2 ^ i.1.1 = 2 * 2 ^ (i.1.1 - 1) := by rw [← Nat.pow_succ']; congr 1; omega
          rw [this]; exact even_two_mul _
        have h2 : Even (2 ^ (k + 1)) := by rw [Nat.pow_succ, mul_comm]; exact even_two_mul _
        have h3 : Even (2 ^ k) := by
          have : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← Nat.pow_succ']; congr 1; omega
          rw [this]; exact even_two_mul _
        exact (h1.add h2).add h3
      · rw [← heq]
        have h1 : 2 ^ i.1.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by have := i.1.2; omega)
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
        have h3 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; omega
        omega
  · refine ⟨2 ^ ((k + 1) - 2) + 2 ^ ((k + 1) + 1), ?_, hD.pre2'_degree⟩
    have h1 : 4 ≤ 2 ^ ((k + 1) - 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ ((k + 1) - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (k + 1) + 1 = k + 2 := by omega
    rw [h2]; omega

/-! ### Main theorem `kerC0FunctionalVanishing` -/

private lemma not_inHNRang_z1 {k : ℕ} (hk : 3 ≤ k) : ¬ InHNRang k (2 ^ k + 1) := by
  rintro (⟨heven, _, _⟩ | heq | ⟨r, _, hrk, h1 | h2⟩)
  · have h2 : Even (2 ^ k) := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      rw [this]; exact even_two_mul _
    rcases heven with ⟨a, ha⟩
    rcases h2 with ⟨b, hb⟩
    omega
  · have : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  · have : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by omega) hrk
    omega
  · have : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    omega

private lemma not_inHNRang_z2 {k : ℕ} (hk : 3 ≤ k) : ¬ InHNRang k (3 * 2 ^ k + 1) := by
  rintro (⟨heven, _, _⟩ | heq | ⟨r, _, hrk, h1 | h2⟩)
  · have h2 : Even (3 * 2 ^ k) := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      rw [this]; exact ⟨3 * 2 ^ (k - 1), by ring⟩
    rcases heven with ⟨a, ha⟩
    rcases h2 with ⟨b, hb⟩
    omega
  · have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  · have : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by omega) hrk
    omega
  · have h1 : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by omega) hrk
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    omega

private lemma hlt3_of_le_pow2 {k : ℕ} (hk : 3 ≤ k) {N : ℕ} (hN : N ≤ 2 ^ (k + 2) + 1) :
    N < 3 * 2 ^ (k + 1) := by
  have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  have h2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  have h3 : 8 ≤ 2 ^ k := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  omega

private lemma kerC0_vanish_other {k : ℕ} (hk : 3 ≤ k) {M : AdemRightMulMatrix k}
    {P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2} (hP : MilnorPairingProps P)
    (sec : BarToC0Section k hk M P) (D : Theorem262Data (k + 1)) (hD : Theorem262Conditions (k + 1) D)
    (N : ℕ) (hN2 : 2 ≤ N) (hNle : N ≤ 2 ^ (k + 2) + 1) (hnot : ¬ InHNRang k N)
    (hne1 : N ≠ 2 ^ k + 1) (hne2 : N ≠ 3 * 2 ^ k + 1)
    (φ : kerC0Submodule k N →ₗ[ZMod 2] ZMod 2)
    (hφ_dec : ∀ w ∈ decomposableKerSubmodule k N, φ w = 0) : φ = 0 := by
    obtain ⟨z, hz_cyc, hz_deg, hz_eval⟩ := exists_cocycle_for_functional hP sec hNle φ hφ_dec
    obtain ⟨μ, b, hspan⟩ := hD.span2 N (hlt3_of_le_pow2 hk hNle) z hz_cyc hz_deg
    ext w
    rw [LinearMap.zero_apply, eval_phi_on_cycle hP sec hN2 hNle hnot φ z hz_eval w]
    have hpair_eq : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => degC0'' k i < N),
        pair2 P (k + 1) 0 (w.1 i) (Specs.SteenrodAlgebra.sq (degC0'' k i)) z =
          pair2 P (k + 1) 0 (w.1 i) (Specs.SteenrodAlgebra.sq (degC0'' k i))
            (mCobarDiff (k + 1) 1 b) := by
      intro i hi
      have hlt : degC0'' k i < N := (Finset.mem_filter.1 hi).2
      rw [hspan, map_add, map_sum]
      have hzero : (∑ idx : Ext2Idx (k + 1),
          pair2 P (k + 1) 0 (w.1 i) (Specs.SteenrodAlgebra.sq (degC0'' k i))
            (μ idx • ext2Family (k + 1) D idx)) = 0 := by
        refine Finset.sum_eq_zero fun idx _ => ?_
        rw [map_smul]
        obtain ⟨t, htn, htmem⟩ := ext2Family_deg_ne hk hN2 hNle hnot D hD idx
          (fun h => absurd h hne1) (fun h => absurd h hne2)
        rw [pair2_eq_zero_of_mem_mCochainPiece_ne P hP (k + 1) t _ htmem 0
          (w.2.1 i).2 (sq_mem_degreePiece _) (by simp [mStarDeg]; omega), smul_zero]
      rw [hzero, zero_add]
    rw [Finset.sum_congr rfl hpair_eq]
    exact sum_pair2_mCobarDiff1_cycle hk hN2 hnot P hP b w

set_option maxHeartbeats 400000 in
private lemma kerC0_vanish_z1 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {k : ℕ} (hk : 3 ≤ k) {M : AdemRightMulMatrix k}
    {P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2} (hP : MilnorPairingProps P)
    (sec : BarToC0Section k hk M P) (D : Theorem262Data (k + 1)) (hD : Theorem262Conditions (k + 1) D)
    (d₁ : StdCycle S α k)
    (φ : kerC0Submodule k (2 ^ k + 1) →ₗ[ZMod 2] ZMod 2)
    (hφ_dec : ∀ w ∈ decomposableKerSubmodule k (2 ^ k + 1), φ w = 0)
    (hφ_z1 : ∀ hz₁ : iotaK k d₁.z ∈ kerC0Submodule k (2 ^ k + 1), φ ⟨iotaK k d₁.z, hz₁⟩ = 0) :
    φ = 0 := by
    have hN2 : 2 ≤ 2 ^ k + 1 := by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
    have hNle : 2 ^ k + 1 ≤ 2 ^ (k + 2) + 1 := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : k ≤ k + 2); omega
    have hnot : ¬ InHNRang k (2 ^ k + 1) := not_inHNRang_z1 hk
    obtain ⟨z, hz_cyc, hz_deg, hz_eval⟩ := exists_cocycle_for_functional hP sec hNle φ hφ_dec
    obtain ⟨μ, b, hspan⟩ := hD.span2 (2 ^ k + 1) (hlt3_of_le_pow2 hk hNle) z hz_cyc hz_deg
    let idx0 : Ext2Idx (k + 1) :=
      Sum.inl ⟨(⟨0, by omega⟩, ⟨k, by omega⟩), by simp, by dsimp; omega⟩
    have hpair_z : ∀ (q : Fin 3) {a b' : ℕ} {x y : SteenrodAlgebra}
        (hx : x ∈ steenrodDegreePiece a) (hy : y ∈ steenrodDegreePiece b')
        (hdeg : mStarDeg (k + 1) q + a + b' = 2 ^ k + 1),
        pair2 P (k + 1) q x y z =
          μ idx0 * pair2 P (k + 1) q x y (jPairCocycle (k + 1) 0 k) +
            pair2 P (k + 1) q x y (mCobarDiff (k + 1) 1 b) := by
      intro q a b' x y hx hy hdeg
      rw [hspan, map_add, map_sum, Finset.sum_eq_single idx0]
      · simp [idx0, ext2Family, map_smul, smul_eq_mul]
      · intro idx _ hne
        rw [map_smul]
        obtain ⟨t, htn, htmem⟩ := ext2Family_deg_ne hk hN2 hNle hnot D hD idx
          (fun _ => hne) (fun h => by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega)
        rw [pair2_eq_zero_of_mem_mCochainPiece_ne P hP (k + 1) t _ htmem q hx hy (by omega),
          smul_zero]
      · intro hnot0; exact absurd (Finset.mem_univ idx0) hnot0
    have hz1_mem : iotaK k d₁.z ∈ kerC0Submodule k (2 ^ k + 1) := by
      refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
      · intro hlt
        simp only [iotaK]
        split_ifs with hi
        · have hdeg := (d₁.hN i.1).1
          rw [d₁.hNk] at hdeg
          unfold degC0'' at hlt; simp only [hi, ↓reduceIte] at hlt
          exact hdeg hlt
        · rfl
      · simp only [iotaK]
        split_ifs with hi
        · have hdeg := (d₁.hN i.1).2
          rw [d₁.hNk] at hdeg
          unfold degC0''; simp only [hi, ↓reduceIte]; exact hdeg
        · exact Submodule.zero_mem _
      · have hsum' : (∑ i : Fin (2 * (k + 1)),
            iotaK k d₁.z i * Specs.SteenrodAlgebra.sq (degC0'' k i)) =
            ∑ r : Fin (k + 1), d₁.z r.1 * Specs.SteenrodAlgebra.sq (2 ^ r.1) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i : Fin (2 * (k + 1)) => i.1 < k + 1)]
          have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => ¬ i.1 < k + 1),
              iotaK k d₁.z i * Specs.SteenrodAlgebra.sq (degC0'' k i)) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hni : ¬ i.1 < k + 1 := (Finset.mem_filter.1 hi).2
            simp [iotaK, hni]
          rw [hzero, add_zero]
          refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.1 hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by injection h))
            (fun r _ => ⟨⟨r.1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
            (fun i hi => by
              have hlt : i.1 < k + 1 := (Finset.mem_filter.1 hi).2
              simp [iotaK, degC0'', hlt])
        rw [hsum']
        have hd1 : d1Free d₁.z = ∑ r : Fin (k + 1), d₁.z r.1 * Specs.SteenrodAlgebra.sq (2 ^ r.1) := by
          rw [d1Free, Finsupp.lsum_apply, Finsupp.sum]
          have hsub : d₁.z.support ⊆ Finset.range (k + 1) := by
            intro r hr
            rw [Finset.mem_range]
            by_contra hge
            exact Finsupp.mem_support_iff.1 hr (d₁.hcut r (by rw [d₁.hJk]; omega))
          rw [Finset.sum_subset hsub (fun r _ hr => by simp [Finsupp.not_mem_support_iff.1 hr]),
            Finset.sum_range]
          rfl
        rw [← hd1, d₁.hz.1]
    have hμ0 : μ idx0 = 0 := by
      have h0 := hφ_z1 hz1_mem
      rw [eval_phi_on_cycle hP sec hN2 hNle hnot φ z hz_eval ⟨iotaK k d₁.z, hz1_mem⟩] at h0
      have hrew : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => degC0'' k i < 2 ^ k + 1),
          pair2 P (k + 1) 0 (iotaK k d₁.z i) (Specs.SteenrodAlgebra.sq (degC0'' k i)) z) =
          μ idx0 * (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => degC0'' k i < 2 ^ k + 1),
            pair2 P (k + 1) 0 (iotaK k d₁.z i) (Specs.SteenrodAlgebra.sq (degC0'' k i))
              (jPairCocycle (k + 1) 0 k)) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => degC0'' k i < 2 ^ k + 1),
            pair2 P (k + 1) 0 (iotaK k d₁.z i) (Specs.SteenrodAlgebra.sq (degC0'' k i))
              (mCobarDiff (k + 1) 1 b) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : degC0'' k i < 2 ^ k + 1 := (Finset.mem_filter.1 hi).2
        exact hpair_z 0 (hz1_mem.1 i).2 (sq_mem_degreePiece _) (by simp [mStarDeg]; omega)
      rw [hrew, sum_pair2_mCobarDiff1_cycle hk hN2 hnot P hP b ⟨iotaK k d₁.z, hz1_mem⟩, add_zero] at h0
      have hsum1 : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => degC0'' k i < 2 ^ k + 1),
          pair2 P (k + 1) 0 (iotaK k d₁.z i) (Specs.SteenrodAlgebra.sq (degC0'' k i))
            (jPairCocycle (k + 1) 0 k)) = 1 := by
        let ik : Fin (2 * (k + 1)) := ⟨k, by omega⟩
        rw [Finset.sum_eq_single ik]
        · change (mStarOne (k + 1) 0) *
            ((1 : ZMod 2) * P (xiOnePowTwo 0).1 (iotaK k d₁.z ik) *
              P (xiOnePowTwo k).1 (Specs.SteenrodAlgebra.sq (degC0'' k ik))) = 1
          have hik_deg : degC0'' k ik = 2 ^ k := by simp [degC0'', ik]
          have hik_val : iotaK k d₁.z ik = Specs.SteenrodAlgebra.sq 1 := by
            simp [iotaK, ik, d₁.hstd]
          rw [hik_deg, hik_val, P_xiOnePowTwo_sq P hP 0 1, P_xiOnePowTwo_sq P hP k (2 ^ k)]
          simp [mStarOne]
        · intro i _ hne
          change (mStarOne (k + 1) 0) *
            ((1 : ZMod 2) * P (xiOnePowTwo 0).1 (iotaK k d₁.z i) *
              P (xiOnePowTwo k).1 (Specs.SteenrodAlgebra.sq (degC0'' k i))) = 0
          have hdeg_ne : 2 ^ k ≠ degC0'' k i := by
            intro heq
            apply hne
            unfold degC0'' at heq
            split_ifs at heq with hi
            · apply Fin.ext
              exact (Nat.pow_right_injective (by omega : 2 ≤ 2) heq).symm
            · have : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
              have : 1 ≤ 2 ^ (i.1 - (k + 1)) := Nat.one_le_two_pow
              omega
          rw [P_xiOnePowTwo_sq P hP k (degC0'' k i)]
          simp [hdeg_ne]
        · intro hnotk
          exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [degC0'', ik]⟩) hnotk
      rw [hsum1, mul_one] at h0
      exact h0
    ext w
    rw [LinearMap.zero_apply, eval_phi_on_cycle hP sec hN2 hNle hnot φ z hz_eval w]
    have hrew : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => degC0'' k i < 2 ^ k + 1),
        pair2 P (k + 1) 0 (w.1 i) (Specs.SteenrodAlgebra.sq (degC0'' k i)) z =
          pair2 P (k + 1) 0 (w.1 i) (Specs.SteenrodAlgebra.sq (degC0'' k i))
            (mCobarDiff (k + 1) 1 b) := by
      intro i hi
      have hlt : degC0'' k i < 2 ^ k + 1 := (Finset.mem_filter.1 hi).2
      rw [hpair_z 0 (w.2.1 i).2 (sq_mem_degreePiece _) (by simp [mStarDeg]; omega),
        hμ0, zero_mul, zero_add]
    rw [Finset.sum_congr rfl hrew]
    exact sum_pair2_mCobarDiff1_cycle hk hN2 hnot P hP b w

set_option maxHeartbeats 800000 in
private lemma kerC0_vanish_z2 {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {k : ℕ} (hk : 3 ≤ k) {M : AdemRightMulMatrix k}
    {P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2} (hP : MilnorPairingProps P)
    (sec : BarToC0Section k hk M P) (D : Theorem262Data (k + 1)) (hD : Theorem262Conditions (k + 1) D)
    (d₁ : StdCycle S α k)
    (φ : kerC0Submodule k (3 * 2 ^ k + 1) →ₗ[ZMod 2] ZMod 2)
    (hφ_dec : ∀ w ∈ decomposableKerSubmodule k (3 * 2 ^ k + 1), φ w = 0)
    (hφ_z2 : ∀ hz₂ : rhoK k M d₁.z ∈ kerC0Submodule k (3 * 2 ^ k + 1), φ ⟨rhoK k M d₁.z, hz₂⟩ = 0) :
    φ = 0 := by
    have hN2 : 2 ≤ 3 * 2 ^ k + 1 := by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
    have hNle : 3 * 2 ^ k + 1 ≤ 2 ^ (k + 2) + 1 := by
      have : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; omega
      omega
    have hnot : ¬ InHNRang k (3 * 2 ^ k + 1) := not_inHNRang_z2 hk
    obtain ⟨z, hz_cyc, hz_deg, hz_eval⟩ := exists_cocycle_for_functional hP sec hNle φ hφ_dec
    obtain ⟨μ, b, hspan⟩ := hD.span2 (3 * 2 ^ k + 1) (hlt3_of_le_pow2 hk hNle) z hz_cyc hz_deg
    let idx1 : Ext2Idx (k + 1) := Sum.inr (Sum.inl ⟨⟨0, by omega⟩, by dsimp; omega⟩)
    have hpair_z : ∀ (q : Fin 3) {a b' : ℕ} {x y : SteenrodAlgebra}
        (hx : x ∈ steenrodDegreePiece a) (hy : y ∈ steenrodDegreePiece b')
        (hdeg : mStarDeg (k + 1) q + a + b' = 3 * 2 ^ k + 1),
        pair2 P (k + 1) q x y z =
          μ idx1 * pair2 P (k + 1) q x y (D.pre2 ⟨⟨0, by omega⟩, by dsimp; omega⟩) +
            pair2 P (k + 1) q x y (mCobarDiff (k + 1) 1 b) := by
      intro q a b' x y hx hy hdeg
      rw [hspan, map_add, map_sum, Finset.sum_eq_single idx1]
      · simp [idx1, ext2Family, map_smul, smul_eq_mul]
      · intro idx _ hne
        rw [map_smul]
        obtain ⟨t, htn, htmem⟩ := ext2Family_deg_ne hk hN2 hNle hnot D hD idx
          (fun h => by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega) (fun _ => hne)
        rw [pair2_eq_zero_of_mem_mCochainPiece_ne P hP (k + 1) t _ htmem q hx hy (by omega),
          smul_zero]
      · intro hnot1; exact absurd (Finset.mem_univ idx1) hnot1
    have hd1_sum : (∑ r : Fin (k + 1), d₁.z r.1 * Specs.SteenrodAlgebra.sq (2 ^ r.1)) = 0 := by
      have hd1 : d1Free d₁.z = ∑ r : Fin (k + 1), d₁.z r.1 * Specs.SteenrodAlgebra.sq (2 ^ r.1) := by
        rw [d1Free, Finsupp.lsum_apply, Finsupp.sum]
        have hsub : d₁.z.support ⊆ Finset.range (k + 1) := by
          intro r hr
          rw [Finset.mem_range]
          by_contra hge
          exact Finsupp.mem_support_iff.1 hr (d₁.hcut r (by rw [d₁.hJk]; omega))
        rw [Finset.sum_subset hsub (fun r _ hr => by simp [Finsupp.not_mem_support_iff.1 hr]),
          Finset.sum_range]
        rfl
      rw [← hd1, d₁.hz.1]
    have hrho_eq : ∃ hz2_mem : rhoK k M d₁.z ∈ kerC0Submodule k (3 * 2 ^ k + 1),
        (⟨rhoK k M d₁.z, hz2_mem⟩ : kerC0Submodule k (3 * 2 ^ k + 1)) =
          ∑ r : Fin (k + 1),
            barCycleBilin hP sec hNle 1 (2 ^ k + 1 - 2 ^ r.1) (2 ^ r.1)
              (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : r.1 ≤ k); omega)
              Nat.one_le_two_pow
              (by
                have hle_r : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
                have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
                simp [mStarDeg]; omega)
              ⟨d₁.z r.1, by have h := (d₁.hN r.1).2; rwa [d₁.hNk] at h⟩
              ⟨Specs.SteenrodAlgebra.sq (2 ^ r.1), sq_mem_degreePiece _⟩ := by
      let rhs : kerC0Submodule k (3 * 2 ^ k + 1) :=
        ∑ r : Fin (k + 1),
          barCycleBilin hP sec hNle 1 (2 ^ k + 1 - 2 ^ r.1) (2 ^ r.1)
            (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : r.1 ≤ k); omega)
            Nat.one_le_two_pow
            (by
              have hle_r : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
              have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
              simp [mStarDeg]; omega)
            ⟨d₁.z r.1, by have h := (d₁.hN r.1).2; rwa [d₁.hNk] at h⟩
            ⟨Specs.SteenrodAlgebra.sq (2 ^ r.1), sq_mem_degreePiece _⟩
      have hval : rhs.1 = rhoK k M d₁.z := by
        funext i
        simp only [rhs, Submodule.coe_sum, Finset.sum_apply, barCycleBilin, LinearMap.coe_mk,
          AddHom.coe_mk, barCycleVal, Fin.reduceEq, ↓reduceDIte, add_zero]
        rw [Finset.sum_add_distrib]
        have h1 : (∑ r : Fin (k + 1),
            d₁.z r.1 * sec.s1 1 (2 ^ r.1) Nat.one_le_two_pow
              (by
                have hle_r : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
                have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
                have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; omega
                simp [mStarDeg]; omega)
              ⟨Specs.SteenrodAlgebra.sq (2 ^ r.1), sq_mem_degreePiece _⟩ i) =
            rhoK k M d₁.z i := by
          unfold rhoK
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [sec.hs1_gen1 r]
        have h2 : (∑ r : Fin (k + 1),
            sec.s1 1 (2 ^ k + 1 - 2 ^ r.1 + 2 ^ r.1) (by omega)
              (by
                have hle_r : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
                have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
                have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; omega
                simp [mStarDeg]; omega)
              ⟨d₁.z r.1 * Specs.SteenrodAlgebra.sq (2 ^ r.1),
                steenrodDegreePiece_mul_mem _ _ (by have h := (d₁.hN r.1).2; rwa [d₁.hNk] at h)
                  (sq_mem_degreePiece _)⟩ i) = 0 := by
          have hcast : ∀ r : Fin (k + 1),
              sec.s1 1 (2 ^ k + 1 - 2 ^ r.1 + 2 ^ r.1) (by omega)
                (by
                  have hle_r : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
                  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
                  have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; omega
                  simp [mStarDeg]; omega)
                ⟨d₁.z r.1 * Specs.SteenrodAlgebra.sq (2 ^ r.1),
                  steenrodDegreePiece_mul_mem _ _ (by have h := (d₁.hN r.1).2; rwa [d₁.hNk] at h)
                    (sq_mem_degreePiece _)⟩ i =
              sec.s1 1 (2 ^ k + 1) (by omega)
                (by
                  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
                  have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; omega
                  simp [mStarDeg]; omega)
                ⟨d₁.z r.1 * Specs.SteenrodAlgebra.sq (2 ^ r.1), by
                  have hle_r : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
                  have hm := steenrodDegreePiece_mul_mem (2 ^ k + 1 - 2 ^ r.1) (2 ^ r.1)
                    (by have h := (d₁.hN r.1).2; rwa [d₁.hNk] at h) (sq_mem_degreePiece (2 ^ r.1))
                  have : 2 ^ k + 1 - 2 ^ r.1 + 2 ^ r.1 = 2 ^ k + 1 := by omega
                  rwa [this] at hm⟩ i := by
            intro r
            have hle_r : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
            exact sec_s1_congr sec 1 (by omega : 2 ^ k + 1 - 2 ^ r.1 + 2 ^ r.1 = 2 ^ k + 1)
              _ _ _ _ _ _ rfl i
          rw [Finset.sum_congr rfl (fun r _ => hcast r), ← Finset.sum_apply, ← map_sum]
          have hsum0 : (∑ r : Fin (k + 1),
              (⟨d₁.z r.1 * Specs.SteenrodAlgebra.sq (2 ^ r.1), by
                have hle_r : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
                have hm := steenrodDegreePiece_mul_mem (2 ^ k + 1 - 2 ^ r.1) (2 ^ r.1)
                  (by have h := (d₁.hN r.1).2; rwa [d₁.hNk] at h) (sq_mem_degreePiece (2 ^ r.1))
                have : 2 ^ k + 1 - 2 ^ r.1 + 2 ^ r.1 = 2 ^ k + 1 := by omega
                rwa [this] at hm⟩ : steenrodDegreePiece (2 ^ k + 1))) = 0 := by
            apply Subtype.ext
            rw [Submodule.coe_sum, Submodule.coe_zero]
            exact hd1_sum
          rw [hsum0, map_zero]; rfl
        rw [h1, h2, add_zero]
      exact ⟨hval ▸ rhs.2, Subtype.ext hval.symm⟩
    obtain ⟨hz2_mem, hrho_sum⟩ := hrho_eq
    have hμ1 : μ idx1 = 0 := by
      have h0 := hφ_z2 hz2_mem
      rw [hrho_sum, map_sum] at h0
      have hrew : ∀ r : Fin (k + 1),
          φ (barCycleBilin hP sec hNle 1 (2 ^ k + 1 - 2 ^ r.1) (2 ^ r.1)
            (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : r.1 ≤ k); omega)
            Nat.one_le_two_pow
            (by
              have hle_r : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
              have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
              simp [mStarDeg]; omega)
            ⟨d₁.z r.1, by have h := (d₁.hN r.1).2; rwa [d₁.hNk] at h⟩
            ⟨Specs.SteenrodAlgebra.sq (2 ^ r.1), sq_mem_degreePiece _⟩) =
          μ idx1 * pair2 P (k + 1) 1 (d₁.z r.1) (Specs.SteenrodAlgebra.sq (2 ^ r.1))
              (D.pre2 ⟨⟨0, by omega⟩, by dsimp; omega⟩) +
            pair2 P (k + 1) 1 (d₁.z r.1) (Specs.SteenrodAlgebra.sq (2 ^ r.1))
              (mCobarDiff (k + 1) 1 b) := by
        intro r
        have hle_r : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
        rw [← hz_eval 1 (2 ^ k + 1 - 2 ^ r.1) (2 ^ r.1) (by omega) Nat.one_le_two_pow
          (by simp [mStarDeg]; omega) _ _]
        exact hpair_z 1 (by have h := (d₁.hN r.1).2; rwa [d₁.hNk] at h) (sq_mem_degreePiece _)
          (by simp [mStarDeg]; omega)
      rw [Finset.sum_congr rfl (fun r _ => hrew r), Finset.sum_add_distrib, ← Finset.mul_sum] at h0
      have hcob_zero : ∀ u : MCochain (k + 1) 1,
          (∑ r : Fin (k + 1),
            pair2 P (k + 1) 1 (d₁.z r.1) (Specs.SteenrodAlgebra.sq (2 ^ r.1))
              (mCobarDiff (k + 1) 1 u)) = 0 := by
        intro u
        have ht : ∀ r : Fin (k + 1),
            pair2 P (k + 1) 1 (d₁.z r.1) (Specs.SteenrodAlgebra.sq (2 ^ r.1))
              (mCobarDiff (k + 1) 1 u) =
            pair1 P (k + 1) 1 (d₁.z r.1 * Specs.SteenrodAlgebra.sq (2 ^ r.1)) u := by
          intro r
          have hle_r : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          rw [pair2_mCobarDiff1 P hP (k + 1) 1 (a := 2 ^ k + 1 - 2 ^ r.1) (b := 2 ^ r.1)
            (by omega) Nat.one_le_two_pow
            (by have h := (d₁.hN r.1).2; rwa [d₁.hNk] at h) (sq_mem_degreePiece _) u]
          simp
        rw [Finset.sum_congr rfl (fun r _ => ht r), ← pair1_sum_x, hd1_sum, pair1_zero_x]
      rw [hcob_zero b, add_zero] at h0
      have hpair_i2 : ∀ (x y : SteenrodAlgebra) (u : MCochain (k + 1) 2),
          pair2 P (k + 1) 1 x y (i2StarCochain (k + 1) 2 u) = pair2 P (k + 1) 1 x y u := by
        intro x y u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | tmul f w =>
          change (f 1 • mStarTwo (k + 1)) 1 * cobarPair2 P x y w = f 1 * cobarPair2 P x y w
          simp [mStarTwo]
      obtain ⟨b', hb'⟩ := hD.pre2_image ⟨⟨0, by omega⟩, by dsimp; omega⟩
      have hpre_sum : (∑ r : Fin (k + 1),
          pair2 P (k + 1) 1 (d₁.z r.1) (Specs.SteenrodAlgebra.sq (2 ^ r.1))
            (D.pre2 ⟨⟨0, by omega⟩, by dsimp; omega⟩)) = 1 := by
        have h1 : ∀ r : Fin (k + 1),
            pair2 P (k + 1) 1 (d₁.z r.1) (Specs.SteenrodAlgebra.sq (2 ^ r.1))
              (D.pre2 ⟨⟨0, by omega⟩, by dsimp; omega⟩) =
            pair2 P (k + 1) 1 (d₁.z r.1) (Specs.SteenrodAlgebra.sq (2 ^ r.1))
              (mStarTwo (k + 1) ⊗ₜ[ZMod 2] hPairCocycle 0 k) +
            pair2 P (k + 1) 1 (d₁.z r.1) (Specs.SteenrodAlgebra.sq (2 ^ r.1))
              (mCobarDiff (k + 1) 1 b') := by
          intro r
          rw [← hpair_i2, hb', map_add, hpair_i2]
          rfl
        rw [Finset.sum_congr rfl (fun r _ => h1 r), Finset.sum_add_distrib, hcob_zero b', add_zero]
        rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (k + 1))]
        · change (mStarTwo (k + 1) 1) *
            ((1 : ZMod 2) * P (xiOnePowTwo 0).1 (d₁.z k) *
              P (xiOnePowTwo k).1 (Specs.SteenrodAlgebra.sq (2 ^ k))) = 1
          rw [d₁.hstd, P_xiOnePowTwo_sq P hP 0 1, P_xiOnePowTwo_sq P hP k (2 ^ k)]
          simp [mStarTwo]
        · intro r _ hne
          change (mStarTwo (k + 1) 1) *
            ((1 : ZMod 2) * P (xiOnePowTwo 0).1 (d₁.z r.1) *
              P (xiOnePowTwo k).1 (Specs.SteenrodAlgebra.sq (2 ^ r.1))) = 0
          have hpow_ne : 2 ^ k ≠ 2 ^ r.1 := fun heq =>
            hne (Fin.ext (Nat.pow_right_injective (by omega : 2 ≤ 2) heq).symm)
          rw [P_xiOnePowTwo_sq P hP k (2 ^ r.1)]
          simp [hpow_ne]
        · intro hnotk; exact absurd (Finset.mem_univ _) hnotk
      rw [hpre_sum, mul_one] at h0
      exact h0
    ext w
    rw [LinearMap.zero_apply, eval_phi_on_cycle hP sec hN2 hNle hnot φ z hz_eval w]
    have hrew : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => degC0'' k i < 3 * 2 ^ k + 1),
        pair2 P (k + 1) 0 (w.1 i) (Specs.SteenrodAlgebra.sq (degC0'' k i)) z =
          pair2 P (k + 1) 0 (w.1 i) (Specs.SteenrodAlgebra.sq (degC0'' k i))
            (mCobarDiff (k + 1) 1 b) := by
      intro i hi
      have hlt : degC0'' k i < 3 * 2 ^ k + 1 := (Finset.mem_filter.1 hi).2
      rw [hpair_z 0 (w.2.1 i).2 (sq_mem_degreePiece _) (by simp [mStarDeg]; omega),
        hμ1, zero_mul, zero_add]
    rw [Finset.sum_congr rfl hrew]
    exact sum_pair2_mCobarDiff1_cycle hk hN2 hnot P hP b w

theorem kerC0FunctionalVanishing : KerC0FunctionalVanishing := by
  intro S α _hS _hα k hk M P hP sec h262 d₁
  obtain ⟨D, hD⟩ := h262
  exact ⟨kerC0_vanish_other hk hP sec D hD,
    kerC0_vanish_z1 hk hP sec D hD d₁,
    kerC0_vanish_z2 hk hP sec D hD d₁⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Span.Cobar.Basic
