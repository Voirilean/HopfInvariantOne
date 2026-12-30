import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidBase.CPProdBasis

/-!
# Diagonal Pullback Vanishing on `ℂP^∞ × ℂP^∞` When `4 ∣ N`

Proves `cp_prod_diag_zero_of_four_dvd`: if `4 ∣ N` and `T^*(z) = z + Sq^2(v)` in
`H^{2N + 2}(ℂP^∞ × ℂP^∞; ℤ₂)`, then `Δ^*(z) = 0`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidBase.CPProd

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.ActInj
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.CPProd

private lemma cupPowEven_cast_ne_zero {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) {a b : ℕ} (h : 2 * a = b) :
    cohomologyCast h (cupPowEven CP.y a) ≠ 0 := by
  subst h; exact hCP.pow_ne_zero a

private lemma eDeg_linear_indep {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (N : ℕ) (d : Fin (N + 2) → ZMod 2)
    (hsum : ∑ i : Fin (N + 2), d i • eDeg CP N i = 0) :
    ∀ i : Fin (N + 2), d i = 0 := by
  have hne : Nonempty CP.space := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have h0 : cupPowEven CP.y 0 = 0 := Subtype.ext (funext fun σ =>
      hemp.elim (σ ⟨fun _ => 1, by change ∑ _ : Fin 1, (1 : NNReal) = 1; simp⟩))
    exact hCP.pow_ne_zero 0 h0
  let x₀ : CP.space := Classical.choice hne
  let inl : C(CP.space, CP.space × CP.space) := (ContinuousMap.id _).prodMk (ContinuousMap.const _ x₀)
  have hinl : ∀ i : Fin (N + 2), cohomologyMap inl (2 * N + 2) (eDeg CP N i) =
      if i.1 = 0 then cupPowEven CP.y (N + 1) else 0 := by
    intro i; unfold eDeg crossProd; rw [cohomologyCast_natural, cupProduct_natural]
    have hc1 : cohomologyMap inl (2 * (N + 1 - i.1))
        (cohomologyMap ContinuousMap.fst (2 * (N + 1 - i.1)) (cupPowEven CP.y (N + 1 - i.1))) =
        cupPowEven CP.y (N + 1 - i.1) := by
      rw [← LinearMap.comp_apply, ← HopfInvariantOne.Impl.Cohomology.TwoCell.cohomologyMap_comp]
      change cohomologyMap (ContinuousMap.id _) _ _ = _
      rw [HopfInvariantOne.Impl.Cohomology.TwoCell.cohomologyMap_id]; rfl
    have hc2 : cohomologyMap inl (2 * i.1)
        (cohomologyMap ContinuousMap.snd (2 * i.1) (cupPowEven CP.y i.1)) =
        cohomologyMap (ContinuousMap.const CP.space x₀) (2 * i.1) (cupPowEven CP.y i.1) := by
      rw [← LinearMap.comp_apply, ← HopfInvariantOne.Impl.Cohomology.TwoCell.cohomologyMap_comp]; rfl
    rw [hc1, hc2]; by_cases hi : i.1 = 0
    · rw [if_pos hi]
      have hcast : ∀ (a : ℕ) (ha : a = 0),
          cohomologyCast (by omega : 2 * (N + 1 - a) + 2 * a = 2 * N + 2)
            (cupProduct (2 * (N + 1 - a)) (2 * a) (cupPowEven CP.y (N + 1 - a))
              (cohomologyMap (ContinuousMap.const CP.space x₀) (2 * a) (cupPowEven CP.y a))) =
          cupPowEven CP.y (N + 1) := by
        rintro a rfl
        change cohomologyCast _ (cupProduct (2 * (N + 1)) 0 (cupPowEven CP.y (N + 1))
          (cohomologyMap (ContinuousMap.const CP.space x₀) 0 (cohomologyOne CP.space))) = _
        rw [HopfInvariantOne.Impl.Cohomology.TwoCell.cohomologyMap_zero_cohomologyOne,
          (cupProduct_one CP.space (2 * (N + 1)) (cupPowEven CP.y (N + 1))).2]; rfl
      exact hcast i.1 hi
    · rw [if_neg hi, cohomologyMap_const_eq_zero x₀ (2 * i.1) (by omega), map_zero, map_zero]
  have hd0 : d ⟨0, by omega⟩ = 0 := by
    have h0 := congrArg (cohomologyMap inl (2 * N + 2)) hsum
    rw [map_zero, map_sum] at h0
    simp only [map_smul, hinl] at h0
    rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun i _ hi => by
      have : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      rw [if_neg this, smul_zero]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl] at h0
    exact (smul_eq_zero.mp h0).resolve_right (hCP.pow_ne_zero (N + 1))
  have hdlast : d ⟨N + 1, by omega⟩ = 0 := by
    have h0 := congrArg (fun z => cohomologyMap inl (2 * N + 2) (cohomologyMap (swapMap CP.space) (2 * N + 2) z)) hsum
    dsimp only at h0
    rw [map_zero, map_zero, map_sum, map_sum] at h0
    simp only [map_smul, cp_prod_swap_eDeg, hinl] at h0
    rw [Finset.sum_eq_single ⟨N + 1, by omega⟩ (fun i _ hi => by
      have : N + 1 - i.1 ≠ 0 := fun h => hi (Fin.ext (by have := i.2; dsimp only; omega))
      dsimp only; rw [if_neg this, smul_zero]) (fun h => absurd (Finset.mem_univ _) h)] at h0
    dsimp only at h0; rw [if_pos (by omega)] at h0
    exact (smul_eq_zero.mp h0).resolve_right (hCP.pow_ne_zero (N + 1))
  let S_idx : Finset ℕ := (Finset.univ : Finset (Fin N)).image (fun k => 2 * (k.1 + 1))
  let u : ∀ q : ℕ, SingCohomology CP.space (2 * N + 2 - q) := fun q =>
    if hq : q / 2 < N + 2 ∧ 2 * (q / 2) = q then
      d ⟨q / 2, hq.1⟩ • cohomologyCast (by omega : 2 * (N + 1 - q / 2) = 2 * N + 2 - q)
        (cupPowEven CP.y (N + 1 - q / 2))
    else 0
  let vq : ∀ q : ℕ, SingCohomology CP.space q := fun q =>
    if h : 2 * (q / 2) = q then cohomologyCast h (cupPowEven CP.y (q / 2)) else 0
  have hsum_mid : ∑ k : Fin N, d ⟨k.1 + 1, by omega⟩ • eDeg CP N ⟨k.1 + 1, by omega⟩ = 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hsum
    have h0' : d 0 = 0 := hd0
    have hl' : d (Fin.last N).succ = 0 := hdlast
    rw [h0', zero_smul, zero_add, hl', zero_smul, add_zero] at hsum
    exact hsum
  have hsum' : ∑ q ∈ S_idx, crossTerm (2 * N + 2) q (u q) (vq q) = 0 := by
    rw [Finset.sum_image (fun a _ b _ hab => by ext; omega), ← hsum_mid]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (2 * (k.1 + 1)) / 2 = k.1 + 1 := by omega
    have hk2 : 2 * ((2 * (k.1 + 1)) / 2) = 2 * (k.1 + 1) := by omega
    have hq_le : 2 * (k.1 + 1) ≤ 2 * N + 2 := by have := k.2; omega
    have hq_cond : (2 * (k.1 + 1)) / 2 < N + 2 ∧ 2 * ((2 * (k.1 + 1)) / 2) = 2 * (k.1 + 1) :=
      ⟨by have := k.2; omega, hk2⟩
    unfold crossTerm; rw [dif_pos hq_le]
    dsimp only [u, vq]; rw [dif_pos hq_cond, dif_pos hk2]
    simp only [map_smul, LinearMap.smul_apply]
    have hdk : d ⟨(2 * (k.1 + 1)) / 2, hq_cond.1⟩ = d ⟨k.1 + 1, by omega⟩ := by congr 1; ext; exact hk
    rw [hdk]; congr 1
    exact eDeg_eq_cast_gen CP N (2 * N + 2 - 2 * (k.1 + 1)) (2 * (k.1 + 1))
      (N + 1 - (2 * (k.1 + 1)) / 2) ((2 * (k.1 + 1)) / 2) ⟨k.1 + 1, by omega⟩
      (by dsimp only; omega) (by dsimp only; omega) (by have := k.2; omega) hk2 (by have := k.2; omega)
  have hall := crossTerm_sum_eq_zero (2 * N + 2) S_idx
    (by intro q hq; rcases Finset.mem_image.mp hq with ⟨k, _, rfl⟩; have := k.2; omega)
    u vq (by
      intro q hq h0
      rcases Finset.mem_image.mp hq with ⟨k, _, rfl⟩
      have hk2 : 2 * ((2 * (k.1 + 1)) / 2) = 2 * (k.1 + 1) := by omega
      dsimp only [vq] at h0; rw [dif_pos hk2] at h0
      exact cupPowEven_cast_ne_zero hCP hk2 h0) hsum'
  intro i
  by_cases hi0 : i.1 = 0
  · exact (show i = ⟨0, by omega⟩ from Fin.ext hi0) ▸ hd0
  · by_cases hil : i.1 = N + 1
    · exact (show i = ⟨N + 1, by omega⟩ from Fin.ext hil) ▸ hdlast
    · have hk_lt : i.1 - 1 < N := by have := i.2; omega
      have hqk := hall (2 * i.1) (Finset.mem_image.mpr ⟨⟨i.1 - 1, hk_lt⟩, Finset.mem_univ _, by dsimp only; omega⟩)
      have hq_cond : (2 * i.1) / 2 < N + 2 ∧ 2 * ((2 * i.1) / 2) = 2 * i.1 :=
        ⟨by have := i.2; omega, by omega⟩
      dsimp only [u] at hqk; rw [dif_pos hq_cond] at hqk
      have hdi : d ⟨(2 * i.1) / 2, hq_cond.1⟩ = d i := by congr 1; ext; dsimp only; omega
      rw [hdi] at hqk
      exact (smul_eq_zero.mp hqk).resolve_right (cupPowEven_cast_ne_zero hCP _)

/-- If `4 ∣ N` and `T^*(z) = z + Sq^2(v)` in `H^{2N + 2}(ℂP^∞ × ℂP^∞; ℤ₂)`, then `Δ^*(z) = 0`. -/
theorem cp_prod_diag_zero_of_four_dvd {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (N : ℕ) (hN4 : 4 ∣ N)
    (z : SingCohomology (CP.space × CP.space) (2 * N + 2))
    (v : SingCohomology (CP.space × CP.space) (2 * N))
    (hswap : cohomologyMap (swapMap CP.space) (2 * N + 2) z = z + S.sq 2 (2 * N) v) :
    cohomologyMap (diagMap CP.space) (2 * N + 2) z = 0 := by
  obtain ⟨K, rfl⟩ := hN4
  have hNeven : Even (4 * K) := ⟨2 * K, by omega⟩
  obtain ⟨c, rfl⟩ := cp_prod_even_repr hCP (4 * K) z
  obtain ⟨a, hv⟩ := cp_prod_sq2_even hS hCP (4 * K) hNeven v
  let sqCoeff : Fin (4 * K + 2) → ZMod 2 := fun i =>
    if h1 : 1 ≤ i.1 ∧ i.1 ≤ 4 * K then a ⟨(i.1 - 1) / 2, by omega⟩ else 0
  have hsq_eq :
      ∑ u : Fin ((4 * K) / 2),
        a u • (eDeg CP (4 * K) ⟨2 * u.1 + 1, by omega⟩ + eDeg CP (4 * K) ⟨2 * u.1 + 2, by omega⟩) =
      ∑ i : Fin (4 * K + 2), sqCoeff i • eDeg CP (4 * K) i := by
    have hsplit :
        ∑ u : Fin ((4 * K) / 2),
          (sqCoeff ⟨2 * u.1 + 1, by omega⟩ • eDeg CP (4 * K) ⟨2 * u.1 + 1, by omega⟩ +
           sqCoeff ⟨2 * u.1 + 2, by omega⟩ • eDeg CP (4 * K) ⟨2 * u.1 + 2, by omega⟩) =
        ∑ i : Fin (4 * K + 2), sqCoeff i • eDeg CP (4 * K) i := by
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (4 * K + 2) => 1 ≤ i.1 ∧ i.1 ≤ 4 * K)]
      have hnot : ∑ i ∈ Finset.univ.filter (fun i : Fin (4 * K + 2) => ¬(1 ≤ i.1 ∧ i.1 ≤ 4 * K)),
          sqCoeff i • eDeg CP (4 * K) i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hni := (Finset.mem_filter.mp hi).2
        simp [sqCoeff, hni]
      rw [hnot, add_zero]
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin (4 * K + 2) => i.1 % 2 = 1)]
      rw [Finset.sum_add_distrib]
      symm; congr 1
      · refine Finset.sum_bij (fun u _ => ⟨2 * u.1 + 1, by have := u.2; omega⟩) ?_ ?_ ?_ ?_
        · intro u _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := u.2; omega
        · intro u₁ _ u₂ _ h; ext; have := congrArg Fin.val h; dsimp only at this; omega
        · intro i hi
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          have h2 := (Finset.mem_filter.mp hi).2
          refine ⟨⟨(i.1 - 1) / 2, by omega⟩, Finset.mem_univ _, ?_⟩
          ext; dsimp only; omega
        · intro _ _; rfl
      · refine Finset.sum_bij (fun u _ => ⟨2 * u.1 + 2, by have := u.2; omega⟩) ?_ ?_ ?_ ?_
        · intro u _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := u.2; omega
        · intro u₁ _ u₂ _ h; ext; have := congrArg Fin.val h; dsimp only at this; omega
        · intro i hi
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          have h2 := (Finset.mem_filter.mp hi).2
          refine ⟨⟨(i.1 - 1) / 2, by omega⟩, Finset.mem_univ _, ?_⟩
          ext; dsimp only; omega
        · intro _ _; rfl
    rw [← hsplit]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : sqCoeff ⟨2 * u.1 + 1, by have := u.2; omega⟩ = a u := by
      simp only [sqCoeff, show 1 ≤ 2 * u.1 + 1 ∧ 2 * u.1 + 1 ≤ 4 * K by have := u.2; omega,
        and_self, ↓reduceDIte]
      congr 1; ext; dsimp only; omega
    have h2 : sqCoeff ⟨2 * u.1 + 2, by have := u.2; omega⟩ = a u := by
      simp only [sqCoeff, show 1 ≤ 2 * u.1 + 2 ∧ 2 * u.1 + 2 ≤ 4 * K by have := u.2; omega,
        and_self, ↓reduceDIte]
      congr 1; ext; dsimp only; omega
    rw [h1, h2, smul_add]
  have hT : cohomologyMap (swapMap CP.space) (2 * (4 * K) + 2)
      (∑ i : Fin (4 * K + 2), c i • eDeg CP (4 * K) i) =
      ∑ i : Fin (4 * K + 2), c ⟨4 * K + 1 - i.1, by omega⟩ • eDeg CP (4 * K) i := by
    rw [map_sum]
    simp only [map_smul, cp_prod_swap_eDeg]
    refine Finset.sum_nbij' (fun i : Fin (4 * K + 2) => ⟨4 * K + 1 - i.1, by omega⟩)
      (fun j : Fin (4 * K + 2) => ⟨4 * K + 1 - j.1, by omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun i _ => by ext; dsimp only; have := i.2; omega)
      (fun j _ => by ext; dsimp only; have := j.2; omega)
      (fun i _ => by
        have h_eq : (⟨4 * K + 1 - (4 * K + 1 - i.1), by omega⟩ : Fin (4 * K + 2)) = i := by
          ext; dsimp only; have := i.2; omega
        rw [h_eq])
  have hzero : ∑ i : Fin (4 * K + 2),
      (c ⟨4 * K + 1 - i.1, by omega⟩ + c i + sqCoeff i) • eDeg CP (4 * K) i = 0 := by
    have h2 : ∀ x : SingCohomology (CP.space × CP.space) (2 * (4 * K) + 2), x + x = 0 := fun x => by
      rw [← one_smul (ZMod 2) x, ← add_smul, show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
    rw [hT, hv, hsq_eq] at hswap
    have heq := h2 (∑ i : Fin (4 * K + 2), c i • eDeg CP (4 * K) i +
      ∑ i : Fin (4 * K + 2), sqCoeff i • eDeg CP (4 * K) i)
    nth_rw 1 [← hswap] at heq
    rw [← heq]
    simp only [add_smul, Finset.sum_add_distrib, add_assoc]
  have hcoeff := eDeg_linear_indep hCP (4 * K) _ hzero
  have htot : ∑ i : Fin (4 * K + 2), c i = 0 := by
    have hhalf_zero : ∑ j : Fin (2 * K + 1),
        (c ⟨4 * K + 1 - j.1, by omega⟩ + c ⟨j.1, by omega⟩ + sqCoeff ⟨j.1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun j _ => hcoeff ⟨j.1, by omega⟩
    have hsq_half : ∑ j : Fin (2 * K + 1), sqCoeff ⟨j.1, by omega⟩ = 0 := by
      have hsplit2 :
          sqCoeff ⟨0, by omega⟩ +
          ∑ u : Fin K, (sqCoeff ⟨2 * u.1 + 1, by omega⟩ + sqCoeff ⟨2 * u.1 + 2, by omega⟩) =
          ∑ j : Fin (2 * K + 1), sqCoeff ⟨j.1, by omega⟩ := by
        symm; rw [Fin.sum_univ_succ]; congr 1
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin (2 * K) => j.1 % 2 = 0)]
        rw [Finset.sum_add_distrib]
        symm; congr 1
        · refine Finset.sum_bij (fun u _ => ⟨2 * u.1, by have := u.2; omega⟩) ?_ ?_ ?_ ?_
          · intro u _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro u₁ _ u₂ _ h; ext; have := congrArg Fin.val h; dsimp only at this; omega
          · intro j hj
            have hmod := (Finset.mem_filter.mp hj).2
            refine ⟨⟨j.1 / 2, by have := j.2; omega⟩, Finset.mem_univ _, ?_⟩
            ext; dsimp only; omega
          · intro u _; congr 1
        · refine Finset.sum_bij (fun u _ => ⟨2 * u.1 + 1, by have := u.2; omega⟩) ?_ ?_ ?_ ?_
          · intro u _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro u₁ _ u₂ _ h; ext; have := congrArg Fin.val h; dsimp only at this; omega
          · intro j hj
            have hmod := (Finset.mem_filter.mp hj).2
            refine ⟨⟨j.1 / 2, by have := j.2; omega⟩, Finset.mem_univ _, ?_⟩
            ext; dsimp only; omega
          · intro u _; congr 1
      rw [← hsplit2]
      have h0 : sqCoeff ⟨0, by omega⟩ = 0 := by simp [sqCoeff]
      rw [h0, zero_add]
      refine Finset.sum_eq_zero fun u _ => ?_
      have h1 : sqCoeff ⟨2 * u.1 + 1, by have := u.2; omega⟩ = a ⟨u.1, by have := u.2; omega⟩ := by
        simp only [sqCoeff, show 1 ≤ 2 * u.1 + 1 ∧ 2 * u.1 + 1 ≤ 4 * K by have := u.2; omega,
          and_self, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
      have h2 : sqCoeff ⟨2 * u.1 + 2, by have := u.2; omega⟩ = a ⟨u.1, by have := u.2; omega⟩ := by
        simp only [sqCoeff, show 1 ≤ 2 * u.1 + 2 ∧ 2 * u.1 + 2 ≤ 4 * K by have := u.2; omega,
          and_self, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
      rw [h1, h2]
      exact CharTwo.add_self_eq_zero _
    have hsum_split :
        ∑ j : Fin (2 * K + 1), (c ⟨4 * K + 1 - j.1, by omega⟩ + c ⟨j.1, by omega⟩) =
        ∑ i : Fin (4 * K + 2), c i := by
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (4 * K + 2) => 2 * K + 1 ≤ i.1)]
      rw [Finset.sum_add_distrib]
      symm; congr 1
      · refine Finset.sum_bij (fun j _ => ⟨4 * K + 1 - j.1, by have := j.2; omega⟩) ?_ ?_ ?_ ?_
        · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := j.2; omega
        · intro j₁ _ j₂ _ h; ext; have := congrArg Fin.val h; dsimp only at this
          have := j₁.2; have := j₂.2; omega
        · intro i hi
          have hge := (Finset.mem_filter.mp hi).2
          refine ⟨⟨4 * K + 1 - i.1, by have := i.2; omega⟩, Finset.mem_univ _, ?_⟩
          ext; dsimp only; have := i.2; omega
        · intro _ _; rfl
      · refine Finset.sum_bij (fun j _ => ⟨j.1, by have := j.2; omega⟩) ?_ ?_ ?_ ?_
        · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := j.2; omega
        · intro j₁ _ j₂ _ h; ext; have := congrArg Fin.val h; dsimp only at this; exact this
        · intro i hi
          have hlt := (Finset.mem_filter.mp hi).2
          refine ⟨⟨i.1, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
        · intro _ _; rfl
    rw [← hsum_split]
    rw [Finset.sum_add_distrib] at hhalf_zero
    rw [hsq_half, add_zero] at hhalf_zero
    exact hhalf_zero
  rw [map_sum]
  simp only [map_smul, cp_prod_diag_eDeg, ← Finset.sum_smul, htot, zero_smul]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidBase.CPProd
