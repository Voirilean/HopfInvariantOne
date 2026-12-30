import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.Alg.Cocycle

/-!
# Functional vanishing in `kerC0Submodule k N` for auxiliary degrees `< 3·2^k + 1`

Generalizes the cobar cycle evaluation and `Ext^{2, N}` vanishing argument to any degree
`2 ≤ N < 3·2^k + 1` avoiding even degrees, `2^(k+1) + 1`, `2^k + 1`, and `2^r + 1` (`2 ≤ r < k`).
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
    (hdeg_ne : ∀ i : Fin (2 * (k + 1)), degC0'' k i ≠ N)
    (φ : kerC0Submodule k N →ₗ[ZMod 2] ZMod 2)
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
    · have hgt : N < degC0'' k i := by have := hdeg_ne i; omega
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
      · have hgt : N < degC0'' k j := by have := hdeg_ne j; omega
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
            have hne := hdeg_ne i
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

private lemma sum_pair2_mCobarDiff1_cycle {k N : ℕ}
    (hdeg_ne : ∀ i : Fin (2 * (k + 1)), degC0'' k i ≠ N)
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
        have hne := hdeg_ne i
        have hnotlt : ¬ degC0'' k i < N := fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
        omega
      rw [(w.2.1 i).1 hgt, zero_mul]
  rw [hsum, pair1_zero_x]

private lemma jPairCocycle_mem_piece (k i l : ℕ) :
    jPairCocycle k i l ∈ mCochainPiece k 2 (2 ^ i + 2 ^ l) := by
  refine Submodule.subset_span ⟨0, 2 ^ i + 2 ^ l, mStarOne k, hPairCocycle i l, by omega,
    Submodule.subset_span ⟨0, rfl, rfl⟩, ?_, rfl⟩
  refine Submodule.subset_span ⟨2 ^ i, 2 ^ l, rfl, hCocycle i, ?_, xiOnePowTwo l,
    xiOnePowTwo_mem_milnorDegreePiece l, rfl⟩
  refine Submodule.subset_span ⟨0, 2 ^ i, by omega, (1 : ZMod 2), by simp [cobarDegreePiece],
    xiOnePowTwo i, xiOnePowTwo_mem_milnorDegreePiece i, rfl⟩

private lemma aux_degC0''_ne {k N : ℕ} (hN2 : 2 ≤ N)
    (hNotEven : ¬ Even N) (hneK1 : N ≠ 2 ^ (k + 1) + 1)
    (i : Fin (2 * (k + 1))) : degC0'' k i ≠ N := by
  intro heq
  unfold degC0'' at heq
  split_ifs at heq with hi
  · by_cases hi0 : i.1 = 0
    · rw [hi0] at heq; simp at heq; omega
    · apply hNotEven; rw [← heq]
      have : 2 ^ i.1 = 2 * 2 ^ (i.1 - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      rw [this]; exact even_two_mul _
  · by_cases hi0 : i.1 - (k + 1) = 0
    · rw [hi0] at heq; simp at heq; exact hneK1 heq.symm
    · apply hNotEven; rw [← heq]
      have h1 : Even (2 ^ (k + 1)) := by rw [Nat.pow_succ, mul_comm]; exact even_two_mul _
      have h2 : Even (2 ^ (i.1 - (k + 1))) := by
        have : 2 ^ (i.1 - (k + 1)) = 2 * 2 ^ (i.1 - (k + 1) - 1) := by
          rw [← Nat.pow_succ']; congr 1; omega
        rw [this]; exact even_two_mul _
      exact h1.add h2

private lemma aux_ext2Family_deg_ne {k N : ℕ} (hk : 3 ≤ k) (hNlt : N < 3 * 2 ^ k + 1)
    (hNotEven : ¬ Even N) (hneK : N ≠ 2 ^ k + 1)
    (hneR : ∀ r : ℕ, 2 ≤ r → r < k → N ≠ 2 ^ r + 1)
    (D : Theorem262Data (k + 1)) (hD : Theorem262Conditions (k + 1) D)
    (idx : Ext2Idx (k + 1)) :
    ∃ t : ℕ, t ≠ N ∧ ext2Family (k + 1) D idx ∈ mCochainPiece (k + 1) 2 t := by
  rcases idx with p | i | u
  · refine ⟨2 ^ p.1.1.1 + 2 ^ p.1.2.1, ?_, jPairCocycle_mem_piece (k + 1) p.1.1.1 p.1.2.1⟩
    intro heq
    by_cases hi0 : p.1.1.1 = 0
    · by_cases hl0 : p.1.2.1 = 0
      · apply hNotEven; rw [← heq, hi0, hl0]; decide
      · have hl2 : 2 ≤ p.1.2.1 := by have := p.2.2; omega
        by_cases hlk : p.1.2.1 < k
        · exact hneR p.1.2.1 hl2 hlk (by rw [← heq, hi0]; omega)
        · have hle : p.1.2.1 = k := by have := p.1.2.2; omega
          exact hneK (by rw [← heq, hi0, hle]; omega)
    · have hl0 : p.1.2.1 ≠ 0 := by have := p.2.1; omega
      apply hNotEven; rw [← heq]
      have h1 : Even (2 ^ p.1.1.1) := by
        have : 2 ^ p.1.1.1 = 2 * 2 ^ (p.1.1.1 - 1) := by rw [← Nat.pow_succ']; congr 1; omega
        rw [this]; exact even_two_mul _
      have h2 : Even (2 ^ p.1.2.1) := by
        have : 2 ^ p.1.2.1 = 2 * 2 ^ (p.1.2.1 - 1) := by rw [← Nat.pow_succ']; congr 1; omega
        rw [this]; exact even_two_mul _
      exact h1.add h2
  · refine ⟨2 ^ i.1.1 + 2 ^ (k + 1) + 2 ^ ((k + 1) - 1), ?_, hD.pre2_degree i⟩
    have hsub : (k + 1) - 1 = k := by omega
    have h1 : 1 ≤ 2 ^ i.1.1 := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hsub]; omega
  · refine ⟨2 ^ ((k + 1) - 2) + 2 ^ ((k + 1) + 1), ?_, hD.pre2'_degree⟩
    have h2 : 2 ^ ((k + 1) + 1) = 4 * 2 ^ k := by
      rw [show (k + 1) + 1 = k + 2 by omega, Nat.pow_succ, Nat.pow_succ]; ring
    have h1 : 1 ≤ 2 ^ ((k + 1) - 2) := Nat.one_le_two_pow
    have h8 : 8 ≤ 2 ^ k := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    intro heq
    rw [h2] at heq
    omega

theorem aux_kerC0_vanish {k : ℕ} (hk : 3 ≤ k) {M : AdemRightMulMatrix k}
    {P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2} (hP : MilnorPairingProps P)
    (sec : BarToC0Section k hk M P) (D : Theorem262Data (k + 1)) (hD : Theorem262Conditions (k + 1) D)
    (N : ℕ) (hN2 : 2 ≤ N) (hNlt : N < 3 * 2 ^ k + 1)
    (hNotEven : ¬ Even N) (hneK1 : N ≠ 2 ^ (k + 1) + 1) (hneK : N ≠ 2 ^ k + 1)
    (hneR : ∀ r : ℕ, 2 ≤ r → r < k → N ≠ 2 ^ r + 1)
    (φ : kerC0Submodule k N →ₗ[ZMod 2] ZMod 2)
    (hφ_dec : ∀ w ∈ decomposableKerSubmodule k N, φ w = 0) : φ = 0 := by
  have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; ring
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
  have hNle : N ≤ 2 ^ (k + 2) + 1 := by omega
  have hNlt3 : N < 3 * 2 ^ (k + 1) := by omega
  have hdeg_ne : ∀ i : Fin (2 * (k + 1)), degC0'' k i ≠ N := aux_degC0''_ne hN2 hNotEven hneK1
  obtain ⟨z, hz_cyc, hz_deg, hz_eval⟩ := exists_cocycle_for_functional hP sec hNle φ hφ_dec
  obtain ⟨μ, b, hspan⟩ := hD.span2 N hNlt3 z hz_cyc hz_deg
  ext w
  rw [LinearMap.zero_apply, eval_phi_on_cycle hP sec hN2 hNle hdeg_ne φ z hz_eval w]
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
      obtain ⟨t, htn, htmem⟩ := aux_ext2Family_deg_ne hk hNlt hNotEven hneK hneR D hD idx
      rw [pair2_eq_zero_of_mem_mCochainPiece_ne P hP (k + 1) t _ htmem 0
        (w.2.1 i).2 (sq_mem_degreePiece _) (by simp [mStarDeg]; omega), smul_zero]
    rw [hzero, zero_add]
  rw [Finset.sum_congr rfl hpair_eq]
  exact sum_pair2_mCobarDiff1_cycle hdeg_ne P hP b w

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.Alg
