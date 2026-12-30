import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.SteenrodSquares
import HopfInvariantOne.Specs.ProjectiveSpaces
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimSteenrodSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.RPAction
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.BinPow.GradedCoh
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.LeadExp

/-!
# Steenrod Square Expansion on `(ℝP^∞)^n` and `2^p`-th Cup Powers of `sqList`

Proves:
1. `sq_monomClass_subset`: `S.sq k` on `monomClass RP n e` expands as a sum over subsets `s`.
2. `sqList_monomClass_zero`: `sqList S J n` on `x_1 ⋯ x_n` has coefficients `sqListCoeff n J`.
3. `cupPow_sqList_eq`: `(sqList S I n x)^(2^p) = sqList S (prependPow p d I) n x`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.LeadMonom

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimSteenrodSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.RPAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.BinPow.GradedCoh
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.LeadExp

noncomputable section

private lemma choose_two_pow_zmod2 (a k : ℕ) :
    ((Nat.choose (2 ^ a) k : ℕ) : ZMod 2) = if k = 0 ∨ k = 2 ^ a then 1 else 0 := by
  have hpoly : ∀ m : ℕ, ((1 : Polynomial (ZMod 2)) + Polynomial.X) ^ (2 ^ m) =
      1 + Polynomial.X ^ (2 ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_mul, ih, pow_mul, add_sq]
      have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
        rw [show (2 : Polynomial (ZMod 2)) = 1 + 1 by ring]
        ext i
        rw [Polynomial.coeff_add, Polynomial.coeff_zero]
        exact CharTwo.add_self_eq_zero _
      rw [show 2 * (1 : Polynomial (ZMod 2)) * Polynomial.X ^ (2 ^ m) = 0 by
        rw [h2, zero_mul, zero_mul], add_zero, one_pow]
  have hcoeff : (((Polynomial.X + (1 : Polynomial (ZMod 2))) ^ (2 ^ a)).coeff k) =
      ((1 : Polynomial (ZMod 2)) + Polynomial.X ^ (2 ^ a)).coeff k := by
    rw [add_comm Polynomial.X 1, hpoly a]
  rw [Polynomial.coeff_X_add_one_pow (ZMod 2) (2 ^ a) k,
    Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow] at hcoeff
  rw [hcoeff]
  have hne0 : (2 ^ a : ℕ) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos a)
  by_cases hk0 : k = 0
  · subst hk0; simp [hne0.symm]
  · by_cases hka : k = 2 ^ a
    · subst hka; simp [hk0]
    · simp [hk0, hka, eq_comm]

private lemma cohomologyCast_monomClass_eq {RP : RealProjectiveSpaceData} {n q : ℕ}
    {e₁ e₂ : Fin n → ℕ} (he : e₁ = e₂) (h₁ : monomDeg n e₁ = q) (h₂ : monomDeg n e₂ = q) :
    cohomologyCast h₁ (monomClass RP n e₁) = cohomologyCast h₂ (monomClass RP n e₂) := by
  subst he; rfl

private lemma cohomologyCast_monomClass_succ {RP : RealProjectiveSpaceData} {n q : ℕ}
    {a : ℕ} {t : Fin n → ℕ} {E : Fin (n + 1) → ℕ}
    (h0 : a = E 0) (ht : t = Fin.tail E)
    (h₁ : 2 ^ a + monomDeg n t = q) (h₂ : monomDeg (n + 1) E = q) :
    letI : TopologicalSpace RP.space := RP.top
    cohomologyCast h₁
      (cupProduct (2 ^ a) (monomDeg n t)
        (cohomologyMap (ContinuousMap.fst : C(RPProd RP (n + 1), RP.space)) (2 ^ a) (cupPowOdd RP.x (2 ^ a)))
        (cohomologyMap (ContinuousMap.snd : C(RPProd RP (n + 1), RPProd RP n)) (monomDeg n t) (monomClass RP n t))) =
      cohomologyCast h₂ (monomClass RP (n + 1) E) := by
  subst h0; subst ht; simp only [monomClass, cohomologyCast_trans]; rfl

set_option maxHeartbeats 800000 in
lemma sq_monomClass_subset {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {RP : RealProjectiveSpaceData} (hRP : RealProjectiveSpaceAxioms S RP) :
    ∀ (n : ℕ) (e : Fin n → ℕ) (k : ℕ),
      S.sq k (monomDeg n e) (monomClass RP n e) =
        ∑ s : Finset (Fin n),
          if h : ∑ i ∈ s, 2 ^ (e i) = k then
            cohomologyCast (by rw [monomDeg_ite_add_one, h])
              (monomClass RP n (fun i => if i ∈ s then e i + 1 else e i))
          else 0
  | 0, e, k => by
    have huniq : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty s
    cases k with
    | zero =>
      rw [huniq, Finset.sum_singleton, dif_pos (by simp)]
      rw [hS.sq_zero (monomDeg 0 e) (monomClass RP 0 e)]
      have heq : (fun i : Fin 0 => if i ∈ (∅ : Finset (Fin 0)) then e i + 1 else e i) = e :=
        funext fun i => Fin.elim0 i
      generalize hE : (fun i : Fin 0 => if i ∈ (∅ : Finset (Fin 0)) then e i + 1 else e i) = E at heq ⊢
      subst heq; rfl
    | succ k =>
      rw [huniq, Finset.sum_singleton, dif_neg (by simp)]
      exact hS.sq_instability (k + 1) (monomClass RP 0 e) (by simp [monomDeg])
  | n + 1, e, k => by
    letI : TopologicalSpace RP.space := RP.top
    have hcast_sq : ∀ {p q : ℕ} (hpq : p = q) (u : SingCohomology (RPProd RP (n + 1)) p),
        S.sq k q (cohomologyCast hpq u) = cohomologyCast (by rw [hpq]) (S.sq k p u) := by
      intro p q hpq u; subst hpq; rfl
    change S.sq k (monomDeg (n + 1) e) (cohomologyCast (monomDeg_succ n e).symm _) = _
    rw [hcast_sq]
    erw [hS.sq_cartan]
    rw [map_sum]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        cohomologyCast (by rw [monomDeg_succ n e] :
            (2 ^ (e 0) + monomDeg n (Fin.tail e)) + k = monomDeg (n + 1) e + k)
          (if hi : i ≤ k then
            cohomologyCast (by omega : (2 ^ (e 0) + i) + (monomDeg n (Fin.tail e) + (k - i)) =
                (2 ^ (e 0) + monomDeg n (Fin.tail e)) + k)
              (cupProduct (2 ^ (e 0) + i) (monomDeg n (Fin.tail e) + (k - i))
                (S.sq i (2 ^ (e 0)) (cohomologyMap ContinuousMap.fst (2 ^ (e 0)) (cupPowOdd RP.x (2 ^ (e 0)))))
                (S.sq (k - i) (monomDeg n (Fin.tail e))
                  (cohomologyMap ContinuousMap.snd (monomDeg n (Fin.tail e)) (monomClass RP n (Fin.tail e)))))
          else 0) =
        if hi : i = 0 ∨ i = 2 ^ (e 0) then
          if hle : i ≤ k then
            ∑ s' : Finset (Fin n),
              if hs' : ∑ j ∈ s', 2 ^ (Fin.tail e j) = k - i then
                let s : Finset (Fin (n + 1)) :=
                  if i = 0 then s'.map (Fin.succEmb n) else insert 0 (s'.map (Fin.succEmb n))
                cohomologyCast (by
                  have hsum : ∑ j ∈ s, 2 ^ (e j) = k := by
                    by_cases hi0 : i = 0
                    · simp only [s, if_pos hi0, Finset.sum_map]
                      change ∑ j ∈ s', 2 ^ (Fin.tail e j) = k; omega
                    · have hi2 : i = 2 ^ (e 0) := hi.resolve_left hi0
                      have h0m : (0 : Fin (n + 1)) ∉ s'.map (Fin.succEmb n) := by
                        simp [Fin.succ_ne_zero]
                      simp only [s, if_neg hi0, Finset.sum_insert h0m, Finset.sum_map]
                      change 2 ^ (e 0) + ∑ j ∈ s', 2 ^ (Fin.tail e j) = k; omega
                  rw [monomDeg_ite_add_one, hsum])
                  (monomClass RP (n + 1) (fun j => if j ∈ s then e j + 1 else e j))
              else 0
          else 0
        else 0 := by
      intro i hi_mem
      have hle : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
      rw [dif_pos hle, hS.natural i ContinuousMap.fst, hS.natural (k - i) ContinuousMap.snd,
        hRP.sq (2 ^ (e 0)) i, choose_two_pow_zmod2]
      by_cases hi : i = 0 ∨ i = 2 ^ (e 0)
      · rw [if_pos hi, one_smul, dif_pos hi, dif_pos hle,
          sq_monomClass_subset hS hRP n (Fin.tail e) (k - i),
          map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        by_cases hs' : ∑ j ∈ s', 2 ^ (Fin.tail e j) = k - i
        · rw [dif_pos hs', dif_pos hs']
          let s : Finset (Fin (n + 1)) :=
            if i = 0 then s'.map (Fin.succEmb n) else insert 0 (s'.map (Fin.succEmb n))
          have htail_eq : Fin.tail (fun j : Fin (n + 1) => if j ∈ s then e j + 1 else e j) =
              (fun j : Fin n => if j ∈ s' then Fin.tail e j + 1 else Fin.tail e j) := by
            ext j; by_cases hi0 : i = 0 <;> simp [s, hi0, Fin.tail, Fin.succ_ne_zero]
          have h0_eq : 2 ^ (if (0 : Fin (n + 1)) ∈ s then e 0 + 1 else e 0) = 2 ^ (e 0) + i := by
            by_cases hi0 : i = 0
            · simp [s, hi0, Fin.succ_ne_zero]
            · have hi2 : i = 2 ^ (e 0) := hi.resolve_left hi0
              simp [s, hi0, hi2, pow_succ, mul_two]
          have hcast_cup : ∀ {a₁ a₂ b₁ b₂ c : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : a₂ + b₂ = c)
              (u : SingCohomology (RPProd RP (n + 1)) a₁) (v : SingCohomology (RPProd RP (n + 1)) b₁),
              cohomologyCast hc (cupProduct a₂ b₂ (cohomologyCast ha u) (cohomologyCast hb v)) =
                cohomologyCast (by omega : a₁ + b₁ = c) (cupProduct a₁ b₁ u v) := by
            intro a₁ a₂ b₁ b₂ c ha hb hc u v; subst ha; subst hb; subst hc; rfl
          have hcast_map : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
              (f : C(X, Y)) {a b : ℕ} (hab : a = b) (u : SingCohomology Y a),
              cohomologyMap f b (cohomologyCast hab u) = cohomologyCast hab (cohomologyMap f a u) := by
            intro X Y _ _ f a b hab u; subst hab; rfl
          rw [hcast_map ContinuousMap.snd]
          have hx_cast : cohomologyMap (ContinuousMap.fst : C(RPProd RP (n + 1), RP.space))
              (2 ^ (e 0) + i) (cupPowOdd RP.x (2 ^ (e 0) + i)) =
              cohomologyCast h0_eq
                (cohomologyMap (ContinuousMap.fst : C(RPProd RP (n + 1), RP.space))
                  (2 ^ (if (0 : Fin (n + 1)) ∈ s then e 0 + 1 else e 0))
                  (cupPowOdd RP.x (2 ^ (if (0 : Fin (n + 1)) ∈ s then e 0 + 1 else e 0)))) := by
            generalize hA : 2 ^ (if (0 : Fin (n + 1)) ∈ s then e 0 + 1 else e 0) = A at h0_eq ⊢
            subst h0_eq; rfl
          rw [hx_cast, cohomologyCast_trans]
          erw [hcast_cup]
          exact cohomologyCast_monomClass_succ rfl htail_eq.symm _ _
        · rw [dif_neg hs', dif_neg hs']; simp
      · rw [if_neg hi, zero_smul, dif_neg hi, map_zero, map_zero, LinearMap.zero_apply, map_zero, map_zero]
    erw [Finset.sum_congr rfl hterm]
    have hsplit_univ : ∑ s : Finset (Fin (n + 1)),
        (if h : ∑ j ∈ s, 2 ^ (e j) = k then
          cohomologyCast (by rw [monomDeg_ite_add_one, h])
            (monomClass RP (n + 1) (fun j => if j ∈ s then e j + 1 else e j))
        else 0) =
      (∑ s' : Finset (Fin n),
        if h : ∑ j ∈ s', 2 ^ (Fin.tail e j) = k then
          let s := s'.map (Fin.succEmb n)
          cohomologyCast (by
            have hsum : ∑ j ∈ s, 2 ^ (e j) = k := by simpa [s, Finset.sum_map, Fin.tail] using h
            rw [monomDeg_ite_add_one, hsum])
            (monomClass RP (n + 1) (fun j => if j ∈ s then e j + 1 else e j))
        else 0) +
      (if hle2 : 2 ^ (e 0) ≤ k then
        ∑ s' : Finset (Fin n),
          if h : ∑ j ∈ s', 2 ^ (Fin.tail e j) = k - 2 ^ (e 0) then
            let s := insert 0 (s'.map (Fin.succEmb n))
            cohomologyCast (by
              have h0m : (0 : Fin (n + 1)) ∉ s'.map (Fin.succEmb n) := by simp [Fin.succ_ne_zero]
              have hsum : ∑ j ∈ s, 2 ^ (e j) = k := by
                simp only [s, Finset.sum_insert h0m, Finset.sum_map]
                change 2 ^ (e 0) + ∑ j ∈ s', 2 ^ (Fin.tail e j) = k; omega
              rw [monomDeg_ite_add_one, hsum])
              (monomClass RP (n + 1) (fun j => if j ∈ s then e j + 1 else e j))
          else 0
      else 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin (n + 1))))
        (fun s => (0 : Fin (n + 1)) ∉ s)]
      congr 1
      · refine Finset.sum_bij (fun s _ => s.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h))
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro s₁ hs₁ s₂ hs₂ hpre
          have h01 : (0 : Fin (n + 1)) ∉ s₁ := (Finset.mem_filter.mp hs₁).2
          have h02 : (0 : Fin (n + 1)) ∉ s₂ := (Finset.mem_filter.mp hs₂).2
          ext j
          refine Fin.cases (by simp [h01, h02]) (fun k => by simpa using Finset.ext_iff.mp hpre k) j
        · intro s' _
          exact ⟨s'.map (Fin.succEmb n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.succ_ne_zero]⟩, by ext k; simp⟩
        · intro s hs
          have h0 : (0 : Fin (n + 1)) ∉ s := (Finset.mem_filter.mp hs).2
          have hseq : (s.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h)).map (Fin.succEmb n) = s := by
            ext j; refine Fin.cases (by simp [h0, Fin.succ_ne_zero]) (fun k => by simp) j
          have hsum_eq : ∑ j ∈ s.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h),
              2 ^ (Fin.tail e j) = ∑ j ∈ s, 2 ^ (e j) := by
            conv_rhs => rw [← hseq]
            simp [Finset.sum_map, Fin.tail]
          by_cases h : ∑ j ∈ s, 2 ^ (e j) = k
          · rw [dif_pos h, dif_pos (hsum_eq.trans h)]
            exact cohomologyCast_monomClass_eq (by ext j; simp [hseq]) _ _
          · rw [dif_neg h, dif_neg (by rw [hsum_eq]; exact h)]
      · by_cases hle2 : 2 ^ (e 0) ≤ k
        · rw [dif_pos hle2]
          refine Finset.sum_bij (fun s _ => s.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h))
            ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro s₁ hs₁ s₂ hs₂ hpre
            have h01 : (0 : Fin (n + 1)) ∈ s₁ := by simpa using (Finset.mem_filter.mp hs₁).2
            have h02 : (0 : Fin (n + 1)) ∈ s₂ := by simpa using (Finset.mem_filter.mp hs₂).2
            ext j
            refine Fin.cases (by simp [h01, h02]) (fun k => by simpa using Finset.ext_iff.mp hpre k) j
          · intro s' _
            exact ⟨insert 0 (s'.map (Fin.succEmb n)),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by ext k; simp [Fin.succ_ne_zero]⟩
          · intro s hs
            have h0 : (0 : Fin (n + 1)) ∈ s := by simpa using (Finset.mem_filter.mp hs).2
            have hseq : insert 0 ((s.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h)).map (Fin.succEmb n)) = s := by
              ext j; refine Fin.cases (by simp [h0]) (fun k => by simp [Fin.succ_ne_zero]) j
            have h0m : (0 : Fin (n + 1)) ∉ (s.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h)).map (Fin.succEmb n) := by
              simp [Fin.succ_ne_zero]
            have hsum_eq : ∑ j ∈ s, 2 ^ (e j) =
                2 ^ (e 0) + ∑ j ∈ s.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h),
                  2 ^ (Fin.tail e j) := by
              conv_lhs => rw [← hseq]
              rw [Finset.sum_insert h0m, Finset.sum_map]; rfl
            by_cases h : ∑ j ∈ s, 2 ^ (e j) = k
            · have h' : ∑ j ∈ s.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h),
                  2 ^ (Fin.tail e j) = k - 2 ^ (e 0) := by omega
              rw [dif_pos h, dif_pos h']
              exact cohomologyCast_monomClass_eq (by ext j; simp [hseq]) _ _
            · have h' : ¬ ∑ j ∈ s.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h),
                  2 ^ (Fin.tail e j) = k - 2 ^ (e 0) := by omega
              rw [dif_neg h, dif_neg h']
        · rw [dif_neg hle2]
          apply Finset.sum_eq_zero; intro s hs
          have h0 : (0 : Fin (n + 1)) ∈ s := by simpa using (Finset.mem_filter.mp hs).2
          have hge : 2 ^ (e 0) ≤ ∑ j ∈ s, 2 ^ (e j) :=
            Finset.single_le_sum (f := fun j => 2 ^ (e j)) (fun _ _ => Nat.zero_le _) h0
          rw [dif_neg (by omega)]
    rw [hsplit_univ]
    have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
    rw [← Finset.add_sum_erase _ _ h0_mem]
    congr 1
    · rw [dif_pos (Or.inl rfl), dif_pos (Nat.zero_le k)]
      refine Finset.sum_congr rfl fun s' _ => ?_
      by_cases h : ∑ j ∈ s', 2 ^ (Fin.tail e j) = k
      · rw [dif_pos (by omega), dif_pos h]
        exact cohomologyCast_monomClass_eq (by ext j; simp) _ _
      · rw [dif_neg (by omega), dif_neg h]
    · by_cases hle2 : 2 ^ (e 0) ≤ k
      · rw [dif_pos hle2]
        have h2_mem : 2 ^ (e 0) ∈ (Finset.range (k + 1)).erase 0 :=
          Finset.mem_erase.mpr ⟨Nat.ne_of_gt (Nat.two_pow_pos (e 0)), Finset.mem_range.mpr (by omega)⟩
        rw [← Finset.add_sum_erase _ _ h2_mem]
        rw [Finset.sum_eq_zero (fun x hx => by
          have hx1 := (Finset.mem_erase.mp hx).1
          have hx2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          rw [dif_neg (by tauto)]), add_zero]
        have hne0 : 2 ^ (e 0) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos (e 0))
        rw [dif_pos (Or.inr rfl), dif_pos hle2]
        refine Finset.sum_congr rfl fun s' _ => ?_
        by_cases h : ∑ j ∈ s', 2 ^ (Fin.tail e j) = k - 2 ^ (e 0)
        · rw [dif_pos h, dif_pos h]
          exact cohomologyCast_monomClass_eq (by ext j; simp [hne0]) _ _
        · rw [dif_neg h, dif_neg h]
      · rw [dif_neg hle2]
        apply Finset.sum_eq_zero; intro x hx
        have hx0 := (Finset.mem_erase.mp hx).1
        have hxk := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hx).2)
        rw [dif_neg (by omega)]

lemma sqList_monomClass_zero {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {RP : RealProjectiveSpaceData} (hRP : RealProjectiveSpaceAxioms S RP) (n : ℕ) :
    ∀ J : List ℕ,
      sqList S J n (cohomologyCast (by simp [monomDeg]) (monomClass RP n (fun _ => 0))) =
        ∑ e : Fin n → Fin (n + J.sum + 1),
          if h : monomDeg n (fun i => (e i).1) = n + J.sum then
            sqListCoeff n J (fun i => (e i).1) •
              cohomologyCast h (monomClass RP n (fun i => (e i).1))
          else 0
  | [] => by
    have hzero : (fun _ : Fin n => (0 : Fin (n + ([] : List ℕ).sum + 1))) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ hzero]
    have hrest : ∑ e ∈ Finset.univ.erase (fun _ : Fin n => (0 : Fin (n + ([] : List ℕ).sum + 1))),
        (if h : monomDeg n (fun i => (e i).1) = n + ([] : List ℕ).sum then
          sqListCoeff n [] (fun i => (e i).1) • cohomologyCast h (monomClass RP n (fun i => (e i).1))
        else 0) = 0 := by
      apply Finset.sum_eq_zero; intro e he
      have hne : (fun i : Fin n => (e i).1) ≠ (fun _ => 0) := fun h0 =>
        (Finset.mem_erase.mp he).1 (funext fun i => Fin.ext (congrFun h0 i))
      split_ifs
      · simp [sqListCoeff, hne]
      · rfl
    rw [hrest, add_zero, dif_pos (by simp [monomDeg])]
    simp [sqList, sqListCoeff, cohomologyCast_trans]
  | a :: rest => by
    simp only [sqList]
    rw [sqList_monomClass_zero hS hRP n rest, map_sum, map_sum]
    have hcast_sq : ∀ {p q : ℕ} (hpq : p = q) (u : SingCohomology (RPProd RP n) p),
        S.sq a q (cohomologyCast hpq u) = cohomologyCast (by rw [hpq]) (S.sq a p u) := by
      intro p q hpq u; subst hpq; rfl
    have hstep1 :
        ∑ d : Fin n → Fin (n + rest.sum + 1),
          cohomologyCast (by simp only [List.sum_cons]; omega : (n + rest.sum) + a = n + (a :: rest).sum)
            (S.sq a (n + rest.sum)
              (if h : monomDeg n (fun i => (d i).1) = n + rest.sum then
                sqListCoeff n rest (fun i => (d i).1) • cohomologyCast h (monomClass RP n (fun i => (d i).1))
              else 0)) =
        ∑ d : Fin n → Fin (n + rest.sum + 1), ∑ s : Finset (Fin n),
          if h : monomDeg n (fun i => (d i).1) = n + rest.sum ∧ ∑ i ∈ s, 2 ^ (d i).1 = a then
            sqListCoeff n rest (fun i => (d i).1) •
              cohomologyCast (by rw [monomDeg_ite_add_one, h.1, h.2]; simp only [List.sum_cons]; omega)
                (monomClass RP n (fun i => if i ∈ s then (d i).1 + 1 else (d i).1))
          else 0 := by
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : monomDeg n (fun i => (d i).1) = n + rest.sum
      · rw [dif_pos hd, map_smul, map_smul, hcast_sq hd, sq_monomClass_subset hS hRP n _ a,
          map_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : ∑ i ∈ s, 2 ^ (d i).1 = a
        · rw [dif_pos hs, dif_pos ⟨hd, hs⟩, cohomologyCast_trans, cohomologyCast_trans]
        · rw [dif_neg hs, dif_neg (fun h => hs h.2), map_zero, map_zero, smul_zero]
      · rw [dif_neg hd, map_zero, map_zero]
        symm; apply Finset.sum_eq_zero; intro s _; rw [dif_neg (fun h => hd h.1)]
    rw [hstep1]
    have hrhs :
        ∑ e : Fin n → Fin (n + (a :: rest).sum + 1),
          (if h : monomDeg n (fun i => (e i).1) = n + (a :: rest).sum then
            sqListCoeff n (a :: rest) (fun i => (e i).1) •
              cohomologyCast h (monomClass RP n (fun i => (e i).1))
          else 0) =
        ∑ e : Fin n → Fin (n + (a :: rest).sum + 1), ∑ s : Finset (Fin n),
          if h : monomDeg n (fun i => (e i).1) = n + (a :: rest).sum ∧
              (∀ i ∈ s, 1 ≤ (e i).1) ∧ ∑ i ∈ s, 2 ^ ((e i).1 - 1) = a then
            sqListCoeff n rest (fun i => if i ∈ s then (e i).1 - 1 else (e i).1) •
              cohomologyCast h.1 (monomClass RP n (fun i => (e i).1))
          else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : monomDeg n (fun i => (e i).1) = n + (a :: rest).sum
      · rw [dif_pos he]
        rw [show sqListCoeff n (a :: rest) (fun i => (e i).1) =
          ∑ s : Finset (Fin n),
            if (∀ i ∈ s, 1 ≤ (e i).1) ∧ ∑ i ∈ s, 2 ^ ((e i).1 - 1) = a then
              sqListCoeff n rest (fun i => if i ∈ s then (e i).1 - 1 else (e i).1)
            else 0 from rfl, Finset.sum_smul]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hcond : (∀ i ∈ s, 1 ≤ (e i).1) ∧ ∑ i ∈ s, 2 ^ ((e i).1 - 1) = a
        · rw [if_pos hcond, dif_pos ⟨he, hcond⟩]
        · rw [if_neg hcond, zero_smul, dif_neg (fun h => hcond h.2)]
      · rw [dif_neg he]
        symm; apply Finset.sum_eq_zero; intro s _; rw [dif_neg (fun h => he h.1)]
    rw [hrhs, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    rw [← Finset.sum_filter_of_ne (p := fun p : (Fin n → Fin (n + rest.sum + 1)) × Finset (Fin n) =>
      monomDeg n (fun i => (p.1 i).1) = n + rest.sum ∧ ∑ i ∈ p.2, 2 ^ (p.1 i).1 = a)
      (fun p _ hp => by by_contra h; exact hp (dif_neg h))]
    rw [← Finset.sum_filter_of_ne (p := fun p : (Fin n → Fin (n + (a :: rest).sum + 1)) × Finset (Fin n) =>
      monomDeg n (fun i => (p.1 i).1) = n + (a :: rest).sum ∧
        (∀ i ∈ p.2, 1 ≤ (p.1 i).1) ∧ ∑ i ∈ p.2, 2 ^ ((p.1 i).1 - 1) = a)
      (fun p _ hp => by by_contra h; exact hp (dif_neg h))]
    refine Finset.sum_bij
      (fun p hp =>
        have hcond := (Finset.mem_filter.mp hp).2
        (fun i => ⟨if i ∈ p.2 then (p.1 i).1 + 1 else (p.1 i).1, by
          have h1 : (p.1 i).1 < 2 ^ (p.1 i).1 := Nat.lt_two_pow_self
          have h2 : 2 ^ (p.1 i).1 ≤ monomDeg n (fun j => (p.1 j).1) :=
            Finset.single_le_sum (f := fun j => 2 ^ (p.1 j).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          by_cases his : i ∈ p.2
          · simp only [if_pos his, List.sum_cons]
            have h3 : 2 ^ (p.1 i).1 ≤ ∑ j ∈ p.2, 2 ^ (p.1 j).1 :=
              Finset.single_le_sum (f := fun j => 2 ^ (p.1 j).1) (fun _ _ => Nat.zero_le _) his
            omega
          · simp only [if_neg his, List.sum_cons]; omega⟩, p.2))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hcond := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun i hi => by simp [hi], ?_⟩
      · rw [monomDeg_ite_add_one, hcond.1, hcond.2]; simp only [List.sum_cons]; omega
      · trans ∑ i ∈ p.2, 2 ^ (p.1 i).1
        · exact Finset.sum_congr rfl fun i hi => by simp [hi]
        · exact hcond.2
    · rintro ⟨f₁, s₁⟩ _ ⟨f₂, s₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨hf, hs⟩; subst hs
      refine Prod.ext (funext fun i => Fin.ext ?_) rfl
      dsimp only
      have hfi := congrArg Fin.val (congrFun hf i)
      change (if i ∈ s₁ then (f₁ i).1 + 1 else (f₁ i).1) =
        (if i ∈ s₁ then (f₂ i).1 + 1 else (f₂ i).1) at hfi
      by_cases hi : i ∈ s₁ <;> simp [hi] at hfi <;> omega
    · intro q hq
      have hcond := (Finset.mem_filter.mp hq).2
      have hfun_q : (fun i : Fin n => (q.1 i).1) =
          (fun i => if i ∈ q.2 then (if i ∈ q.2 then (q.1 i).1 - 1 else (q.1 i).1) + 1
            else (if i ∈ q.2 then (q.1 i).1 - 1 else (q.1 i).1)) := by
        ext i; by_cases hi : i ∈ q.2
        · have := hcond.2.1 i hi; simp [hi]; omega
        · simp [hi]
      have hd_deg : monomDeg n (fun i => if i ∈ q.2 then (q.1 i).1 - 1 else (q.1 i).1) =
          n + rest.sum := by
        have h1 := hcond.1
        rw [hfun_q, monomDeg_ite_add_one] at h1
        have h2 : ∑ i ∈ q.2, 2 ^ (if i ∈ q.2 then (q.1 i).1 - 1 else (q.1 i).1) = a := by
          trans ∑ i ∈ q.2, 2 ^ ((q.1 i).1 - 1)
          · exact Finset.sum_congr rfl fun i hi => by simp [hi]
          · exact hcond.2.2
        simp only [List.sum_cons] at h1; omega
      refine ⟨(fun i => ⟨if i ∈ q.2 then (q.1 i).1 - 1 else (q.1 i).1, by
        have h1 : (if i ∈ q.2 then (q.1 i).1 - 1 else (q.1 i).1) <
            2 ^ (if i ∈ q.2 then (q.1 i).1 - 1 else (q.1 i).1) := Nat.lt_two_pow_self
        have h2 : 2 ^ (if i ∈ q.2 then (q.1 i).1 - 1 else (q.1 i).1) ≤
            monomDeg n (fun j => if j ∈ q.2 then (q.1 j).1 - 1 else (q.1 j).1) :=
          Finset.single_le_sum (f := fun j => 2 ^ (if j ∈ q.2 then (q.1 j).1 - 1 else (q.1 j).1))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega⟩, q.2), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_deg, ?_⟩
        trans ∑ i ∈ q.2, 2 ^ ((q.1 i).1 - 1)
        · exact Finset.sum_congr rfl fun i hi => by simp [hi]
        · exact hcond.2.2
      · refine Prod.ext (funext fun i => Fin.ext ?_) rfl
        by_cases hi : i ∈ q.2
        · have := hcond.2.1 i hi; simp [hi]; omega
        · simp [hi]
    · intro p hp
      have hcond := (Finset.mem_filter.mp hp).2
      have hdeg : monomDeg n (fun i => if i ∈ p.2 then (p.1 i).1 + 1 else (p.1 i).1) =
          n + (a :: rest).sum := by
        rw [monomDeg_ite_add_one, hcond.1, hcond.2]; simp only [List.sum_cons]; omega
      have hcond' : monomDeg n (fun i => if i ∈ p.2 then (p.1 i).1 + 1 else (p.1 i).1) =
          n + (a :: rest).sum ∧
          (∀ i ∈ p.2, 1 ≤ (if i ∈ p.2 then (p.1 i).1 + 1 else (p.1 i).1)) ∧
          ∑ i ∈ p.2, 2 ^ ((if i ∈ p.2 then (p.1 i).1 + 1 else (p.1 i).1) - 1) = a := by
        refine ⟨hdeg, fun i hi => by simp [hi], ?_⟩
        trans ∑ i ∈ p.2, 2 ^ (p.1 i).1
        · exact Finset.sum_congr rfl fun i hi => by simp [hi]
        · exact hcond.2
      rw [dif_pos hcond, dif_pos hcond']
      have hfun : (fun i : Fin n =>
          if i ∈ p.2 then (if i ∈ p.2 then (p.1 i).1 + 1 else (p.1 i).1) - 1
          else (if i ∈ p.2 then (p.1 i).1 + 1 else (p.1 i).1)) = (fun i => (p.1 i).1) := by
        ext i; by_cases hi : i ∈ p.2 <;> simp [hi]
      rw [hfun]

/-! ### 2. `2^p`-th Cup Powers of `sqList` via `GradedCoh` -/

lemma gradedCoh_pow_sqList_eq {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] {n d : ℕ} (I : List ℕ) (h : n + I.sum = d)
    (x : SingCohomology X n) :
    ∀ p : ℕ,
      (⟨d, cohomologyCast h (sqList S I n x)⟩ : GradedCoh X) ^ (2 ^ p) =
        ⟨n + (prependPow p d I).sum, sqList S (prependPow p d I) n x⟩
  | 0 => by
    rw [pow_zero, pow_one, gradedCoh_cohomologyCast]
    rfl
  | p + 1 => by
    rw [pow_succ, pow_mul, gradedCoh_pow_sqList_eq hS I h x p, sq]
    have hdeg_p : n + (prependPow p d I).sum = 2 ^ p * d := by
      rw [prependPow_sum]
      have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by norm_num)
      zify [h1]; linarith
    refine gradedCoh_eq_iff.mpr ⟨by
      change (n + (prependPow p d I).sum) + (n + (prependPow p d I).sum) =
        n + (prependPow (p + 1) d I).sum
      simp only [prependPow, List.sum_cons]; omega, ?_⟩
    change cohomologyCast _ (cupProduct (n + (prependPow p d I).sum) (n + (prependPow p d I).sum)
      (sqList S (prependPow p d I) n x) (sqList S (prependPow p d I) n x)) =
      sqList S ((2 ^ p * d) :: prependPow p d I) n x
    rw [← hS.sq_degree_eq_cup]
    simp only [sqList]
    have hsq_eq : ∀ {a b m q : ℕ} (hab : a = b) (ha : m + a = q) (hb : m + b = q)
        (u : SingCohomology X m),
        cohomologyCast ha (S.sq a m u) = cohomologyCast hb (S.sq b m u) := by
      intro a b m q hab ha hb u; subst hab; rfl
    exact hsq_eq hdeg_p _ _ _

lemma cupPow_sqList_eq {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] {n d : ℕ} (I : List ℕ) (h : n + I.sum = d)
    (x : SingCohomology X n) (p : ℕ) :
    cupPow (cohomologyCast h (sqList S I n x)) (2 ^ p) =
      cohomologyCast (by rw [prependPow_sum]; have := Nat.one_le_pow p 2 (by norm_num); zify [this]; linarith)
        (sqList S (prependPow p d I) n x) := by
  apply gradedCoh_val_eq
  rw [← gradedCoh_pow_eq, gradedCoh_pow_sqList_eq hS I h x p, gradedCoh_cohomologyCast]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.Steenrod.SqGen.LeadMonom
