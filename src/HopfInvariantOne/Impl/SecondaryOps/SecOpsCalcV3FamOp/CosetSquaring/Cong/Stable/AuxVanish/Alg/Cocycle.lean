import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.Alg.BarCycle

/-!
# Cobar cocycle duality and functional vanishing for auxiliary degrees `< 3·2^k + 1`

Proves `aux_kerC0_vanish`: for `k ≥ 3` and any `N` with `2 ≤ N < 3·2^k + 1` that is odd,
not `2^(k+1) + 1`, not `2^k + 1`, and not `2^r + 1` (`2 ≤ r < k`), every `ZMod 2`-linear
functional on `kerC0Submodule k N` vanishing on `decomposableKerSubmodule k N` is zero.
In particular, this includes all upper auxiliary degrees `N = 2^(k+1) + 2^r + 1` (`2 ≤ r < k`).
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

set_option maxHeartbeats 1200000 in
lemma exists_cocycle_for_functional {k : ℕ} {hk : 3 ≤ k} {M : AdemRightMulMatrix k}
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
  change mCobarDiff (k + 1) 2 z = 0
  refine eq_zero_of_pair3_eq_zero P hP (k + 1) _ fun q x y z' => ?_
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

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.Alg
