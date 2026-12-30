import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Basic
import HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSplit
import HopfInvariantOne.Impl.MinimalResolution.Basic
import HopfInvariantOne.Impl.MinimalResolution.Main

/-!
# Adem right-multiplication matrix `M : AdemRightMulMatrix k` (`k ≥ 3`)

Constructs `AdemRightMulMatrixExists` for `M10M_SQFAM_COSET_SQUARING_CONG_ALG_MATRIX`:
for every `k ≥ 3` and `0 ≤ r ≤ k + 1`, expresses `Sq^{2^r} * Sq^{2^{k+1}}` in the
`2(k + 1)`-generator free `A`-module `C_0''` on degrees `degC0'' k`:
* For `r ≠ k` (`0 ≤ r < k` or `r = k + 1`), applies
  `MinimalResolution.Main.sq_pow_mul_sq_pow_mem_expandMod` directly.
* For `r = k`, applies `sq_adem` to `Sq^{2^k} * Sq^{2^{k+1}}`: the `c = 0` term is
  `Sq^{2^{k+1} + 2^k}` (via Lucas's theorem `C(2^{k+1} - 1, 2^k) ≡ 1 (mod 2)`),
  and the `c ≥ 1` terms expand through `Sq^{2^0}, ..., Sq^{2^k}` via
  `MinimalResolution.Basic.mul_sq_mem_expandMod`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Matrix.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongAlgSplit
open HopfInvariantOne.Impl.MinimalResolution.Basic
open HopfInvariantOne.Impl.MinimalResolution.Main

local notation "Sq" k:max => Specs.SteenrodAlgebra.sq k

private lemma poly_add_self (x : Polynomial (ZMod 2)) : x + x = 0 := by
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h _

private lemma X_add_one_pow_two_pow (i : ℕ) :
    (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ i) = Polynomial.X ^ (2 ^ i) + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, pow_two]
    let q : Polynomial (ZMod 2) := Polynomial.X ^ (2 ^ i)
    have h1 : (q + 1) * (q + 1) = q * q + (q + q) + 1 := by ring
    change (q + 1) * (q + 1) = Polynomial.X ^ (2 ^ i * 2) + 1
    rw [h1, poly_add_self q, add_zero]
    dsimp only [q]
    rw [← pow_add, mul_two]

private lemma choose_two_pow_cast_zmod2 {i k : ℕ} (hk0 : 0 < k) (hki : k < 2 ^ i) :
    (Nat.choose (2 ^ i) k : ZMod 2) = 0 := by
  have hcoeff := congrArg (fun p : Polynomial (ZMod 2) => p.coeff k) (X_add_one_pow_two_pow i)
  dsimp only at hcoeff
  rw [Polynomial.coeff_X_add_one_pow] at hcoeff
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one] at hcoeff
  have h1 : k ≠ 2 ^ i := Nat.ne_of_lt hki
  have h2 : k ≠ 0 := Nat.ne_of_gt hk0
  simp [h1, h2, h2.symm] at hcoeff
  exact hcoeff

private lemma choose_two_pow_sub_one_cast_zmod2 {i a : ℕ} (ha : a < 2 ^ i) :
    (Nat.choose (2 ^ i - 1) a : ZMod 2) = 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have ha_lt : a < 2 ^ i := Nat.lt_of_succ_lt ha
    have hprev : (Nat.choose (2 ^ i - 1) a : ZMod 2) = 1 := ih ha_lt
    have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hpascal : Nat.choose (2 ^ i) (a + 1) =
        Nat.choose (2 ^ i - 1) a + Nat.choose (2 ^ i - 1) (a + 1) := by
      have h : Nat.choose (2 ^ i - 1 + 1) (a + 1) =
          Nat.choose (2 ^ i - 1) a + Nat.choose (2 ^ i - 1) (a + 1) :=
        Nat.choose_succ_succ (2 ^ i - 1) a
      rwa [Nat.sub_add_cancel hpos] at h
    have hzero : (Nat.choose (2 ^ i) (a + 1) : ZMod 2) = 0 :=
      choose_two_pow_cast_zmod2 (Nat.succ_pos a) ha
    rw [hpascal, Nat.cast_add, hprev] at hzero
    have h1 : (Nat.choose (2 ^ i - 1) (a + 1) : ZMod 2) = -1 := eq_neg_of_add_eq_zero_right hzero
    simpa using h1

private lemma d1Free_eq_sum_range (k n : ℕ) {b : ℕ →₀ SteenrodAlgebra}
    (hb : ExpandData n (2 ^ k) b) :
    d1Free b = ∑ s ∈ Finset.range (k + 1), b s * Sq (2 ^ s) := by
  classical
  unfold d1Free
  simp only [Finsupp.lsum_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finsupp.sum]
  have hsub : b.support ⊆ Finset.range (k + 1) := by
    intro s hs
    rw [Finset.mem_range]
    by_contra hge
    push_neg at hge
    have hlt : 2 ^ k < 2 ^ s := Nat.pow_lt_pow_right (by omega) (by omega)
    exact Finsupp.mem_support_iff.mp hs (hb.vanishing s hlt)
  exact Finset.sum_subset hsub fun s _ hs => by
    rw [Finsupp.not_mem_support_iff.mp hs, zero_mul]

private lemma sum_fin_lower_clean (k : ℕ) (b : ℕ →₀ SteenrodAlgebra) :
    (∑ i : Fin (2 * (k + 1)),
      (if i.1 < k + 1 then b i.1 else 0) * Sq (degC0'' k i)) =
    ∑ s ∈ Finset.range (k + 1), b s * Sq (2 ^ s) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * (k + 1)) => i.1 < k + 1)]
  have hzero :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * (k + 1)) => ¬ i.1 < k + 1),
        (if i.1 < k + 1 then b i.1 else 0) * Sq (degC0'' k i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hni : ¬ i.1 < k + 1 := (Finset.mem_filter.mp hi).2
    simp [hni]
  rw [hzero, add_zero, ← Fin.sum_univ_eq_sum_range (fun s => b s * Sq (2 ^ s))]
  symm
  refine Finset.sum_nbij (fun s : Fin (k + 1) => (⟨s.1, by omega⟩ : Fin (2 * (k + 1))))
    ?_ ?_ ?_ ?_
  · intro s _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩
  · intro a _ c _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i hi
    have hlt : i.1 < k + 1 := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro s _
    simp [degC0'', s.2]

private lemma exists_row (k : ℕ) (r : Fin (k + 2)) :
    ∃ row : Fin (2 * (k + 1)) → SteenrodAlgebra,
      (∀ i : Fin (2 * (k + 1)),
        (2 ^ r.1 + 2 ^ (k + 1) < degC0'' k i → row i = 0) ∧
        row i ∈ steenrodDegreePiece (2 ^ r.1 + 2 ^ (k + 1) - degC0'' k i)) ∧
      Sq (2 ^ r.1) * Sq (2 ^ (k + 1)) =
        ∑ i : Fin (2 * (k + 1)), row i * Sq (degC0'' k i) := by
  by_cases hrk : r.1 = k
  · -- Case r = k: Sq^{2^k} * Sq^{2^{k+1}} = Sq^{2^{k+1} + 2^k} + (expandMod term)
    have hpowk : 0 < 2 ^ k := Nat.two_pow_pos k
    have hlt2 : 2 ^ k < 2 * 2 ^ (k + 1) := by
      have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    have hadem := sq_adem (a := 2 ^ k) (b := 2 ^ (k + 1)) hpowk hlt2
    rw [Finset.sum_range_succ'] at hadem
    simp only [Nat.sub_zero, Nat.mul_zero, sq_zero, mul_one] at hadem
    have hchoose : (Nat.choose (2 ^ (k + 1) - 1) (2 ^ k) : ZMod 2) = 1 :=
      choose_two_pow_sub_one_cast_zmod2
        (by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega)
    rw [hchoose, one_smul] at hadem
    have hrem_mem :
        (∑ c ∈ Finset.range (2 ^ k / 2),
          (Nat.choose (2 ^ (k + 1) - (c + 1) - 1) (2 ^ k - 2 * (c + 1)) : ZMod 2) •
            (Sq (2 ^ k + 2 ^ (k + 1) - (c + 1)) * Sq (c + 1))) ∈
          expandMod (2 ^ k + 2 ^ (k + 1)) (2 ^ k) := by
      refine Submodule.sum_mem _ fun c hc => ?_
      rw [Finset.mem_range] at hc
      refine Submodule.smul_mem _ _ ?_
      have hB : ∀ s : ℕ, 2 ^ s ≤ c + 1 → 2 ^ s ≤ 2 ^ k := by
        intro s hs
        calc 2 ^ s ≤ c + 1 := hs
          _ ≤ 2 ^ k / 2 := by omega
          _ ≤ 2 ^ k := Nat.div_le_self _ _
      have hsum : 2 ^ k + 2 ^ (k + 1) - (c + 1) + (c + 1) = 2 ^ k + 2 ^ (k + 1) := by omega
      have hrec := mul_sq_mem_expandMod (c + 1) (2 ^ k + 2 ^ (k + 1) - (c + 1)) (2 ^ k)
        (Nat.succ_pos c) hB (Sq (2 ^ k + 2 ^ (k + 1) - (c + 1))) (sq_mem_degreePiece _)
      rwa [hsum] at hrec
    obtain ⟨b, hb, hdb⟩ := mem_expandMod_iff.mp hrem_mem
    let idxTop : Fin (2 * (k + 1)) := ⟨2 * k + 1, by omega⟩
    refine ⟨fun i => if i.1 < k + 1 then b i.1 else if i = idxTop then 1 else 0, ?_, ?_⟩
    · intro i
      dsimp only
      rw [hrk]
      by_cases hi : i.1 < k + 1
      · have hdeg_i : degC0'' k i = 2 ^ i.1 := by simp [degC0'', hi]
        have hle : 2 ^ i.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        refine ⟨fun hlt => absurd hlt (by rw [hdeg_i]; omega), ?_⟩
        rw [if_pos hi, hdeg_i]
        exact hb.mem_piece i.1 hle
      · rw [if_neg hi]
        by_cases htop : i = idxTop
        · subst htop
          have hdeg_top : degC0'' k idxTop = 2 ^ (k + 1) + 2 ^ k := by
            dsimp [degC0'', idxTop]
            rw [if_neg (by omega), show 2 * k + 1 - (k + 1) = k by omega]
          refine ⟨fun hlt => absurd hlt (by rw [hdeg_top]; omega), ?_⟩
          rw [if_pos rfl, hdeg_top, show 2 ^ k + 2 ^ (k + 1) - (2 ^ (k + 1) + 2 ^ k) = 0 by omega]
          rw [← sq_zero]
          exact sq_mem_degreePiece 0
        · rw [if_neg htop]
          exact ⟨fun _ => rfl, Submodule.zero_mem _⟩
    · rw [hrk, hadem, ← hdb, d1Free_eq_sum_range k (2 ^ k + 2 ^ (k + 1)) hb,
        ← sum_fin_lower_clean k b]
      have hterm :
          ∀ i : Fin (2 * (k + 1)),
            (if i.1 < k + 1 then b i.1 else if i = idxTop then 1 else 0) * Sq (degC0'' k i) =
            (if i.1 < k + 1 then b i.1 else 0) * Sq (degC0'' k i) +
              (if i = idxTop then Sq (degC0'' k i) else 0) := by
        intro i
        by_cases hi : i.1 < k + 1
        · have hne : i ≠ idxTop := fun h => by
            have := congrArg Fin.val h; dsimp [idxTop] at this; omega
          simp [hi, hne]
        · by_cases htop : i = idxTop
          · rw [if_neg hi, if_pos htop, if_neg hi, if_pos htop, one_mul, zero_mul, zero_add]
          · simp [hi, htop]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hdeg_top : degC0'' k idxTop = 2 ^ k + 2 ^ (k + 1) := by
        dsimp [degC0'', idxTop]
        rw [if_neg (by omega), show 2 * k + 1 - (k + 1) = k by omega, add_comm]
      rw [hdeg_top]
  · -- Case r ≠ k (either r < k or r = k + 1): direct from sq_pow_mul_sq_pow_mem_expandMod
    have hmem : Sq (2 ^ r.1) * Sq (2 ^ (k + 1)) ∈
        expandMod (2 ^ r.1 + 2 ^ (k + 1)) (2 ^ k) := by
      have h := sq_pow_mul_sq_pow_mem_expandMod (i := r.1) (j := k + 1) (by omega) (by omega)
      simpa using h
    obtain ⟨b, hb, hdb⟩ := mem_expandMod_iff.mp hmem
    refine ⟨fun i => if i.1 < k + 1 then b i.1 else 0, ?_, ?_⟩
    · intro i
      dsimp only
      by_cases hi : i.1 < k + 1
      · have hdeg_i : degC0'' k i = 2 ^ i.1 := by simp [degC0'', hi]
        have hle : 2 ^ i.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have hle2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hle3 : 2 ^ i.1 ≤ 2 ^ r.1 + 2 ^ (k + 1) :=
          le_trans (le_trans hle hle2) (Nat.le_add_left _ _)
        refine ⟨fun hlt => absurd hlt (by rw [hdeg_i]; omega), ?_⟩
        rw [if_pos hi, hdeg_i]
        exact hb.mem_piece i.1 hle
      · rw [if_neg hi]
        exact ⟨fun _ => rfl, Submodule.zero_mem _⟩
    · rw [← hdb, d1Free_eq_sum_range k (2 ^ r.1 + 2 ^ (k + 1)) hb, sum_fin_lower_clean k b]

/-- Target declaration for `M10M_SQFAM_COSET_SQUARING_CONG_ALG_MATRIX`. -/
theorem ademRightMulMatrixExists : AdemRightMulMatrixExists := by
  intro k _hk
  classical
  refine ⟨{
    entry := fun r => Classical.choose (exists_row k r)
    hdeg := fun r => (Classical.choose_spec (exists_row k r)).1
    hadem := fun r => (Classical.choose_spec (exists_row k r)).2
  }⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Matrix.Basic
