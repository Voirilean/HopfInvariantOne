import HopfInvariantOne.Specs.Chapter2ExtBundles
import HopfInvariantOne.Impl.ExtCobar.Main

/-!
# Spanning of `Ext_A^{1,t}(M(k), ℤ₂)` in dimensions `t < 3·2^k` (Adams 1960, Theorem 2.6.2)

Proves `Span1Statement k r` for all `k ≥ 2`, assuming `Basic k`, `Grading k`, and `r : RepData k`:
every homogeneous `1`-cocycle `z ∈ mCochainPiece k 1 t` (`t < 3 * 2 ^ k`) is cohomologous to a
`ZMod 2`-linear combination of `j^*(h_i)` (`0 ≤ i < k`) and `r.p1.pre1`.
-/

namespace HopfInvariantOne.Impl.Chapter2Ext.SpanOne

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.Chapter2ExtCorrected
open HopfInvariantOne.Specs.Chapter2ExtBundles
open HopfInvariantOne.Impl.ExtCobar.Main

private lemma add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h : x + x = ((2 : ZMod 2)) • x := by
    rw [show (2 : ZMod 2) = 1 + 1 by rfl, add_smul, one_smul]
  rw [h, show (2 : ZMod 2) = 0 by decide, zero_smul]

private lemma eq_of_add_eq_zero_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {x y : M} (h : x + y = 0) : x = y := by
  have h1 : x = x + (y + y) := by rw [add_self_zmod2, add_zero]
  rw [← add_assoc, h, zero_add] at h1
  exact h1

/-- Coordinate projection `M(k)* ⊗ F^s(A*) → F^s(A*)` onto the `idx`-th basis vector of `M(k)*`. -/
private noncomputable def coordProj (k s : ℕ) (idx : Fin 3) :
    MCochain k s →ₗ[ZMod 2] CobarTerm s :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun (f : MStar k) (w : CobarTerm s) => f idx • w)
      (fun f₁ f₂ w => by simp [Pi.add_apply, add_smul])
      (fun r f w => by simp [Pi.smul_apply, mul_smul])
      (fun f w₁ w₂ => by simp [smul_add])
      (fun r f w => by rw [smul_comm]))

private lemma coordProj_tmul (k s : ℕ) (idx : Fin 3) (f : MStar k) (w : CobarTerm s) :
    coordProj k s idx (f ⊗ₜ[ZMod 2] w) = f idx • w := rfl

private lemma coordProj_decomp (k s : ℕ) (w₀ w₁ w₂ : CobarTerm s) :
    coordProj k s 0 ((mStarOne k ⊗ₜ[ZMod 2] w₀) + (mStarTwo k ⊗ₜ[ZMod 2] w₁) +
        (mStarThree k ⊗ₜ[ZMod 2] w₂)) = w₀ ∧
    coordProj k s 1 ((mStarOne k ⊗ₜ[ZMod 2] w₀) + (mStarTwo k ⊗ₜ[ZMod 2] w₁) +
        (mStarThree k ⊗ₜ[ZMod 2] w₂)) = w₁ ∧
    coordProj k s 2 ((mStarOne k ⊗ₜ[ZMod 2] w₀) + (mStarTwo k ⊗ₜ[ZMod 2] w₁) +
        (mStarThree k ⊗ₜ[ZMod 2] w₂)) = w₂ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [map_add, coordProj_tmul, mStarOne, mStarTwo, mStarThree]

private lemma hCocycle_mem_cobarDegreePiece (i : ℕ) :
    hCocycle i ∈ cobarDegreePiece 1 (2 ^ i) := by
  have h1 : MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi 1) 1 := by
    have h := MvPolynomial.isWeightedHomogeneous_X (ZMod 2) milnorVarDeg (⟨1, by omega⟩ : ℕ+)
    have hdeg : milnorVarDeg ⟨1, by omega⟩ = 1 := by simp [milnorVarDeg]
    rw [hdeg] at h
    rwa [← xi_pos (by omega)] at h
  have hpow : xiOnePowTwo i ∈ augDegreePiece (2 ^ i) := by
    show (xiOnePowTwo i).1 ∈ milnorDegreePiece (2 ^ i)
    simpa [xiOnePowTwo] using h1.pow (2 ^ i)
  refine Submodule.subset_span
    ⟨0, 2 ^ i, by omega, (1 : ZMod 2), ?_, xiOnePowTwo i, hpow, rfl⟩
  simp [cobarDegreePiece]

private lemma hCocycle_isCocycle (i : ℕ) : cobarDiff 1 (hCocycle i) = 0 := by
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2) +
    ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo i)) : CobarTerm 2) = 0
  rw [milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero,
    TensorProduct.zero_tmul, add_zero]

private lemma hCocycle_ne_zero (i : ℕ) : hCocycle i ≠ 0 := by
  intro h
  have hcl : hClass i = 0 := by
    change toCobarClass 1 ⟨hCocycle i, hCocycle_isCocycle i⟩ = 0
    have hsub : (⟨hCocycle i, hCocycle_isCocycle i⟩ : LinearMap.ker (cobarDiff 1)) = 0 :=
      Subtype.ext h
    rw [hsub, map_zero]
  exact theorem_2_5_1_part1.1.ne_zero i hcl

private lemma toCobarClass1_injective : Function.Injective (toCobarClass 1) := by
  intro x y hxy
  change Submodule.Quotient.mk x = Submodule.Quotient.mk y at hxy
  rw [Submodule.Quotient.eq] at hxy
  rcases hxy with ⟨a, ha⟩
  have ha0 : cobarDiffToKer 0 a = 0 := by
    apply Subtype.ext
    change cobarDiff 0 a = 0
    rfl
  rw [ha0] at ha
  exact sub_eq_zero.mp ha.symm

private lemma cocycle1_eq_sum_hCocycle {w : CobarTerm 1} (hw : cobarDiff 1 w = 0) :
    ∃ (s : Finset ℕ) (c : ℕ → ZMod 2), w = ∑ i ∈ s, c i • hCocycle i := by
  have hmem : toCobarClass 1 ⟨w, hw⟩ ∈ Submodule.span (ZMod 2) (Set.range hClass) := by
    rw [theorem_2_5_1_part1.2]
    trivial
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  rcases hmem with ⟨g, hg⟩
  refine ⟨g.support, fun i => g i, ?_⟩
  let rhsKer : LinearMap.ker (cobarDiff 1) :=
    ∑ i ∈ g.support, g i • ⟨hCocycle i, hCocycle_isCocycle i⟩
  have hrhs : toCobarClass 1 rhsKer = toCobarClass 1 ⟨w, hw⟩ := by
    rw [map_sum]
    simpa [Finsupp.sum, hClass] using hg
  have heq := toCobarClass1_injective hrhs
  have hval : rhsKer.1 = w := congrArg Subtype.val heq
  rw [← hval]
  simp [rhsKer]

private lemma homog_cocycle1_classify {k d : ℕ} (hG : Grading k) {w : CobarTerm 1}
    (hw : cobarDiff 1 w = 0) (hd : w ∈ cobarDegreePiece 1 d) :
    w = 0 ∨ ∃ i : ℕ, d = 2 ^ i ∧ w = hCocycle i := by
  rcases cocycle1_eq_sum_hCocycle hw with ⟨s, c, hsum⟩
  rcases hG.cobarDecomp 1 with ⟨dec⟩
  letI := dec
  let P : ℕ → Submodule (ZMod 2) (CobarTerm 1) := fun t => cobarDegreePiece 1 t
  let term : ℕ → DirectSum ℕ (fun t => P t) := fun j =>
    DirectSum.of (fun t => P t) (2 ^ j)
      ⟨c j • hCocycle j, Submodule.smul_mem _ (c j) (hCocycle_mem_cobarDegreePiece j)⟩
  let f : DirectSum ℕ (fun t => P t) := ∑ j ∈ s, term j
  let g : DirectSum ℕ (fun t => P t) := DirectSum.of (fun t => P t) d ⟨w, hd⟩
  have hcoe_f : DirectSum.coeAddMonoidHom P f = w := by
    have h1 : ∀ t : Finset ℕ, DirectSum.coeAddMonoidHom P (∑ j ∈ t, term j) =
        ∑ j ∈ t, c j • hCocycle j := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact (DirectSum.coeAddMonoidHom P).map_zero
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, (DirectSum.coeAddMonoidHom P).map_add, ih]
        simp [term, DirectSum.coeAddMonoidHom_of]
    rw [h1 s, ← hsum]
  have hcoe_g : DirectSum.coeAddMonoidHom P g = w := by
    simp [g, DirectSum.coeAddMonoidHom_of]
  have hgf : g = f := by
    have h1 := congrArg dec.decompose' (hcoe_g.trans hcoe_f.symm)
    rwa [dec.right_inv, dec.right_inv] at h1
  have hfd : ∀ t : Finset ℕ,
      ((∑ j ∈ t, term j) d : CobarTerm 1) =
        ∑ j ∈ t, if 2 ^ j = d then c j • hCocycle j else 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, Submodule.coe_add, ih]
      congr 1
      by_cases h : 2 ^ a = d
      · subst h; simp [term, DirectSum.of_eq_same]
      · simp [term, DirectSum.of_eq_of_ne _ _ _ h, h]
  have hval : w = ∑ j ∈ s, if 2 ^ j = d then c j • hCocycle j else 0 := by
    have hgd : (g d : CobarTerm 1) = w := by simp [g, DirectSum.of_eq_same]
    rw [← hgd, hgf]
    exact hfd s
  by_cases hex : ∃ i ∈ s, 2 ^ i = d
  · rcases hex with ⟨i, hi, hid⟩
    have hsingle : w = c i • hCocycle i := by
      rw [hval, Finset.sum_eq_single i]
      · simp [hid]
      · intro j _ hji
        have hne : 2 ^ j ≠ d := by
          intro hjd
          exact hji (Nat.pow_right_injective (by omega : 1 < 2) (hjd.trans hid.symm))
        simp [hne]
      · intro hni; exact absurd hi hni
    have hc : c i = 0 ∨ c i = 1 := by
      generalize c i = x
      revert x; decide
    rcases hc with hc0 | hc1
    · left; rw [hsingle, hc0, zero_smul]
    · right; exact ⟨i, hid.symm, by rw [hsingle, hc1, one_smul]⟩
  · left
    push_neg at hex
    rw [hval]
    exact Finset.sum_eq_zero fun j hj => by simp [hex j hj]

private lemma cobarCup_h_ne_zero {i j : ℕ} (hij : i ≤ j) (hne : j ≠ i + 1) :
    cobarCup 1 1 (hClass i) (hClass j) ≠ 0 := by
  rw [← cobarCup_h_comm i j]
  intro hzero
  let p : { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≠ p.1 + 1 } := ⟨(i, j), hij, hne⟩
  have hli := (linearIndependent_iff'.mp theorem_2_5_1_part2.2.1) {p} (fun _ => (1 : ZMod 2))
    (by simp [p, hzero]) p (Finset.mem_singleton_self p)
  exact one_ne_zero hli

private lemma not_cobarDiff1_eq_hPair {i j : ℕ} (hij : i ≤ j) (hne : j ≠ i + 1)
    (w₀ : CobarTerm 1) :
    cobarDiff 1 w₀ + (hCocycle i ⊗ₜ[ZMod 2] xiOnePowTwo j) ≠ 0 := by
  intro h
  have hdiff : cobarDiff 1 w₀ = hCocycle i ⊗ₜ[ZMod 2] xiOnePowTwo j :=
    eq_of_add_eq_zero_zmod2 h
  have hcup : cobarCup 1 1 (hClass i) (hClass j) = 0 := by
    change Submodule.Quotient.mk _ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨w₀, Subtype.ext ?_⟩
    change cobarDiff 1 w₀ = cobarMul 1 1 (hCocycle i) (hCocycle j)
    rw [hdiff]
    change hCocycle i ⊗ₜ[ZMod 2] xiOnePowTwo j =
      ((1 : ZMod 2) • hCocycle i) ⊗ₜ[ZMod 2] xiOnePowTwo j
    rw [one_smul]
  exact cobarCup_h_ne_zero hij hne hcup

private lemma not_pow_two_between {k j : ℕ} (hjk : j < k) (i : ℕ) :
    2 ^ i ≠ 2 ^ k + 2 ^ j := by
  have hlt : 2 ^ j < 2 ^ k := Nat.pow_lt_pow_right (by omega : 1 < 2) hjk
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  intro h
  have hi_gt : k < i := by
    by_contra hle
    push_neg at hle
    have hpow : 2 ^ i ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hle
    omega
  have hpow2 : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi_gt
  rw [pow_succ] at hpow2
  omega

private lemma span_mStarOne {k t : ℕ} (hB : Basic k) (hG : Grading k) (r : RepData k)
    (ht : t < 3 * 2 ^ k) {w : CobarTerm 1} (hw : cobarDiff 1 w = 0)
    (hd : w ∈ cobarDegreePiece 1 t) :
    ∃ (μ : Ext1Idx k → ZMod 2) (b : MCochain k 0),
      mStarOne k ⊗ₜ[ZMod 2] w =
        (∑ x, μ x • ext1Family k (packData k r) x) + mCobarDiff k 0 b := by
  rcases homog_cocycle1_classify hG hw hd with rfl | ⟨i, rfl, rfl⟩
  · refine ⟨0, 0, ?_⟩
    simp
  · have hi_lt : i < k + 2 := by
      by_contra hge
      push_neg at hge
      have hpow : 2 ^ (k + 2) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
      rw [pow_succ, pow_succ] at hpow
      omega
    by_cases hik : i < k
    · refine ⟨fun x => if x = Sum.inl ⟨i, hik⟩ then 1 else 0, 0, ?_⟩
      simp [ext1Family, jHiCocycle, jStarCochain]
    · have hi_cases : i = k ∨ i = k + 1 := by omega
      rcases hi_cases with hik_eq | hik_eq
      · rw [hik_eq]
        refine ⟨0, mStarTwo k ⊗ₜ[ZMod 2] (1 : ZMod 2), ?_⟩
        rw [hB.diff_mStarTwo 0 (1 : ZMod 2)]
        have h0 : cobarDiff 0 (1 : ZMod 2) = 0 := rfl
        rw [h0, TensorProduct.tmul_zero, add_zero]
        simp [hCocycle]
      · rw [hik_eq]
        refine ⟨0, mStarThree k ⊗ₜ[ZMod 2] (1 : ZMod 2), ?_⟩
        rw [hB.diff_mStarThree 0 (1 : ZMod 2)]
        have h0 : cobarDiff 0 (1 : ZMod 2) = 0 := rfl
        rw [h0, TensorProduct.tmul_zero, add_zero]
        simp [hCocycle]

/-- Proof of `Span1Statement k r` for all `k ≥ 2` (Adams 1960, Theorem 2.6.2, pp. 51–52). -/
theorem span1 (k : ℕ) (hk : 2 ≤ k) (hB : Basic k) (hG : Grading k) (r : RepData k) :
    Span1Statement k r := by
  intro t ht z hz_coc hz_deg
  rcases hG.coord_mem_piece 1 t z hz_deg with ⟨w, hzw, hw0_deg, hw1_deg, hw2_deg, hw1_lt, hw2_lt⟩
  have hdiff_z :
      (mStarOne k ⊗ₜ[ZMod 2]
          (cobarDiff 1 (w 0) + (w 1 ⊗ₜ[ZMod 2] xiOnePowTwo k) +
            (w 2 ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1)))) +
      (mStarTwo k ⊗ₜ[ZMod 2] cobarDiff 1 (w 1)) +
      (mStarThree k ⊗ₜ[ZMod 2] cobarDiff 1 (w 2)) = 0 := by
    have hdz : mCobarDiff k 1 z = 0 := hz_coc
    rw [hzw, map_add, map_add, hB.diff_mStarOne, hB.diff_mStarTwo, hB.diff_mStarThree] at hdz
    rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
    rw [← hdz]
    abel
  have hproj := coordProj_decomp k 2
    (cobarDiff 1 (w 0) + (w 1 ⊗ₜ[ZMod 2] xiOnePowTwo k) +
      (w 2 ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1)))
    (cobarDiff 1 (w 1)) (cobarDiff 1 (w 2))
  have hw0_eq :
      cobarDiff 1 (w 0) + (w 1 ⊗ₜ[ZMod 2] xiOnePowTwo k) +
        (w 2 ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1)) = 0 := by
    rw [← hproj.1, hdiff_z, map_zero]
  have hw1_coc : cobarDiff 1 (w 1) = 0 := by
    rw [← hproj.2.1, hdiff_z, map_zero]
  have hw2_coc : cobarDiff 1 (w 2) = 0 := by
    rw [← hproj.2.2, hdiff_z, map_zero]
  -- Step 1: `w 2 = 0` because any nonzero `h_j^{(3)}` (`j < k`) has `δ(h_j^{(3)}) = h_j h_{k+1} ≠ 0`.
  have hw2_zero : w 2 = 0 := by
    rcases homog_cocycle1_classify hG hw2_coc hw2_deg with h0 | ⟨j, htj, hw2j⟩
    · exact h0
    · exfalso
      have ht_ge : 2 ^ (k + 1) ≤ t := by
        by_contra hlt
        push_neg at hlt
        exact hCocycle_ne_zero j (hw2j.symm.trans (hw2_lt hlt))
      have ht_eq : t = 2 ^ (k + 1) + 2 ^ j := by omega
      have hj_lt_k : j < k := by
        have hpow : 2 ^ j < 2 ^ k := by
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
          omega
        exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow
      have hw1_zero : w 1 = 0 := by
        rcases homog_cocycle1_classify hG hw1_coc hw1_deg with h0 | ⟨i, hti, _⟩
        · exact h0
        · exfalso
          have hsub : t - 2 ^ k = 2 ^ k + 2 ^ j := by
            have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
            omega
          exact not_pow_two_between hj_lt_k i (hti.symm.trans hsub)
      rw [hw1_zero, hw2j, TensorProduct.zero_tmul, add_zero] at hw0_eq
      exact not_cobarDiff1_eq_hPair (by omega) (by omega) (w 0) hw0_eq
  rw [hw2_zero, TensorProduct.zero_tmul, add_zero] at hw0_eq
  rw [hw2_zero, TensorProduct.tmul_zero, add_zero] at hzw
  -- Step 2: Classify `w 1`.
  rcases homog_cocycle1_classify hG hw1_coc hw1_deg with hw1_zero | ⟨i, hti, hw1i⟩
  · -- `w 1 = 0`: `z = m₁* ⊗ w 0` with `cobarDiff 1 (w 0) = 0`.
    rw [hw1_zero, TensorProduct.zero_tmul, add_zero] at hw0_eq
    rw [hw1_zero, TensorProduct.tmul_zero, add_zero] at hzw
    rw [hzw]
    exact span_mStarOne hB hG r ht hw0_eq hw0_deg
  · -- `w 1 = hCocycle i` with `t - 2 ^ k = 2 ^ i`.
    have ht_ge : 2 ^ k ≤ t := by
      by_contra hlt
      push_neg at hlt
      exact hCocycle_ne_zero i (hw1i.symm.trans (hw1_lt hlt))
    have ht_eq : t = 2 ^ k + 2 ^ i := by omega
    have hi_le : i ≤ k := by
      have hpow : 2 ^ i < 2 ^ (k + 1) := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        omega
      have : i < k + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow
      omega
    rw [hw1i] at hw0_eq
    have hi_eq : i = k - 1 := by
      by_contra hne
      exact not_cobarDiff1_eq_hPair hi_le (by omega) (w 0) hw0_eq
    subst hi_eq
    -- Subtract `r.p1.pre1` to cancel the `m₂*` component.
    let z' : MCochain k 1 := z + r.p1.pre1
    have hz'_coc : IsCocycle1 k z' := by
      change mCobarDiff k 1 (z + r.p1.pre1) = 0
      rw [map_add, hz_coc, r.p1.cocycle, add_zero]
    have hz'_deg : z' ∈ mCochainPiece k 1 t := by
      refine Submodule.add_mem _ hz_deg ?_
      rw [ht_eq]
      exact r.p1.degree
    rcases hG.coord_mem_piece 1 t z' hz'_deg with
      ⟨w', hzw', hw0'_deg, _, _, _, hw2'_lt⟩
    have ht_lt_2k1 : t < 2 ^ (k + 1) := by
      have hpow : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      omega
    have hw2'_zero : w' 2 = 0 := hw2'_lt ht_lt_2k1
    have hi2_z : i2StarCochain k 1 z = mStarTwo k ⊗ₜ[ZMod 2] hCocycle (k - 1) := by
      rw [hzw, hw1i, map_add, hB.i2Star_mStarTwo]
      have h1 : i2StarCochain k 1 (mStarOne k ⊗ₜ[ZMod 2] w 0) = 0 :=
        hB.i2Star_jStar 1 (w 0)
      rw [h1, zero_add]
    have hi2_z' : i2StarCochain k 1 z' = 0 := by
      change i2StarCochain k 1 (z + r.p1.pre1) = 0
      rw [map_add, hi2_z, r.p1.image, add_self_zmod2]
    have hw1'_zero : w' 1 = 0 := by
      have h2 : i2StarCochain k 1 z' = mStarTwo k ⊗ₜ[ZMod 2] w' 1 := by
        rw [hzw', hw2'_zero, TensorProduct.tmul_zero, add_zero, map_add, hB.i2Star_mStarTwo]
        have h1 : i2StarCochain k 1 (mStarOne k ⊗ₜ[ZMod 2] w' 0) = 0 :=
          hB.i2Star_jStar 1 (w' 0)
        rw [h1, zero_add]
      rw [hi2_z'] at h2
      have hp := congrArg (coordProj k 1 1) h2.symm
      rw [coordProj_tmul, map_zero] at hp
      simpa [mStarTwo] using hp
    have hz'_eq : z' = mStarOne k ⊗ₜ[ZMod 2] w' 0 := by
      rw [hzw', hw1'_zero, hw2'_zero, TensorProduct.tmul_zero, TensorProduct.tmul_zero,
        add_zero, add_zero]
    have hw0'_coc : cobarDiff 1 (w' 0) = 0 := by
      have hdz' : mCobarDiff k 1 z' = 0 := hz'_coc
      rw [hz'_eq, hB.diff_mStarOne] at hdz'
      have hp := congrArg (coordProj k 2 0) hdz'
      rw [coordProj_tmul, map_zero] at hp
      simpa [mStarOne] using hp
    rcases span_mStarOne hB hG r ht hw0'_coc hw0'_deg with ⟨μ', b', hspan'⟩
    refine ⟨fun x => μ' x + (if x = Sum.inr () then 1 else 0), b', ?_⟩
    have hz_recover : z = z' + r.p1.pre1 := by
      change z = (z + r.p1.pre1) + r.p1.pre1
      rw [add_assoc, add_self_zmod2, add_zero]
    rw [hz_recover, hz'_eq, hspan']
    have hsum_add :
        (∑ x : Ext1Idx k, (μ' x + (if x = Sum.inr () then 1 else 0)) •
            ext1Family k (packData k r) x) =
        (∑ x : Ext1Idx k, μ' x • ext1Family k (packData k r) x) + r.p1.pre1 := by
      simp only [add_smul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (Sum.inr ())]
      · simp [ext1Family, packData]
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_add]
    abel

end HopfInvariantOne.Impl.Chapter2Ext.SpanOne
