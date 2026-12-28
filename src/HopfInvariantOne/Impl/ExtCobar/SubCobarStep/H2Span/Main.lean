import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H2Span.KunnethNormalForm

/-!
# Inductive Step for `H²` Spanning of `Q_{n+1}` (`M2E5C4`, Adams 1960, Lemma 2.5.6(ii))

Proves `step_h2_span : AdamsStepH2Span`: for `n ≥ 1`, given `AdamsQnInvariant n`,
`AdamsTransgressiveCocycles`, and `AdamsQnRelations`, every 2-cocycle `z ∈ subCobar2 (n + 1)`
with `cobarDiff 2 z = 0` is cohomologous in `F*(A_{n+1}*)` to a finite sum of
`adamsH2Cocycle (n + 1) x` (`g_{n+1,i}` and `h_j h_i` with `i ≤ j`, `j ≠ i + 1`).
-/

namespace HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H2Span

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams
open HopfInvariantOne.Specs.SubCobarStepQn

/-! ### Section 1: `ZMod 2` sum algebra, leading terms, and differentials -/

private lemma sum_add_sum_z2 {α M : Type*} [DecidableEq α] [AddCommGroup M] [Module (ZMod 2) M]
    (s t : Finset α) (f : α → M) :
    (∑ x ∈ s, f x) + (∑ x ∈ t, f x) = ∑ x ∈ symmDiff s t, f x := by
  have h2 : ∀ x : M, x + x = 0 := fun x => by
    have : x + x = (1 + 1 : ZMod 2) • x := by rw [add_smul, one_smul]
    rw [this, show (1 + 1 : ZMod 2) = 0 by decide, zero_smul]
  have hs : s = (s \ t) ∪ (s ∩ t) := (Finset.sdiff_union_inter s t).symm
  have ht : t = (t \ s) ∪ (s ∩ t) := by rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter t s).symm
  have hsd : symmDiff s t = (s \ t) ∪ (t \ s) := symmDiff_def s t
  rw [hsd, Finset.sum_union disjoint_sdiff_sdiff]
  conv_lhs => rw [hs, Finset.sum_union (Finset.disjoint_sdiff_inter s t)]
  conv_lhs => rhs; rw [ht, Finset.sum_union (by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter t s)]
  have hrearr :
      ((∑ x ∈ s \ t, f x) + (∑ x ∈ s ∩ t, f x)) + ((∑ x ∈ t \ s, f x) + (∑ x ∈ s ∩ t, f x)) =
      ((∑ x ∈ s \ t, f x) + (∑ x ∈ t \ s, f x)) + ((∑ x ∈ s ∩ t, f x) + (∑ x ∈ s ∩ t, f x)) := by
    abel
  rw [hrearr, h2, add_zero]

private lemma cobarDiff2_cobarDiff1_eq_zero (u : CobarTerm 1) :
    cobarDiff 2 (cobarDiff 1 u) = 0 := by
  have h := cobarDiff_comp_cobarDiff 1
  exact LinearMap.congr_fun h u

private lemma cobarMul_two_one_tmul (x : CobarTerm 2) (a : milnorAugIdeal) :
    cobarMul 2 1 x ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) =
      (x ⊗ₜ[ZMod 2] a : CobarTerm 3) := by
  change (TensorProduct.map (cobarMul 2 0 x) LinearMap.id) ((1 : ZMod 2) ⊗ₜ[ZMod 2] a) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  change (1 : ZMod 2) • x ⊗ₜ[ZMod 2] a = _
  rw [one_smul]

private lemma xiSuccPowTwo_mem_augDegLe (n i : ℕ) :
    xiSuccPowTwo n i ∈ augDegLe n (2 ^ i) := by
  rw [mem_augDegLe]
  refine ⟨?_, ?_⟩
  · rw [mem_milnorSubalg_iff]
    intro d hd v hv
    change d ∈ (xi (n + 1) ^ (2 ^ i)).support at hd
    rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial,
      if_neg (one_ne_zero), Finset.mem_singleton] at hd
    subst hd
    by_cases hvn : v = vIdx n
    · subst hvn; exact le_rfl
    · exfalso; exact hv (Finsupp.single_eq_of_ne (Ne.symm hvn))
  · intro d hd
    change d ∈ (xi (n + 1) ^ (2 ^ i)).support at hd
    rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial,
      if_neg (one_ne_zero), Finset.mem_singleton] at hd
    subst hd
    simp

private lemma xiOnePowTwo_mem_augDegLe_zero {n : ℕ} (hn1 : 1 ≤ n) (i : ℕ) :
    xiOnePowTwo i ∈ augDegLe n 0 := by
  rw [mem_augDegLe, polyDegLe_zero_iff]
  rw [mem_milnorSubalg_iff]
  intro d hd v hv
  change d ∈ (xi 1 ^ (2 ^ i)).support at hd
  rw [xi_pos Nat.one_pos, show (⟨1, Nat.one_pos⟩ : ℕ+) = (1 : ℕ+) from rfl,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial,
    if_neg (one_ne_zero), Finset.mem_singleton] at hd
  subst hd
  by_cases hv1 : v = 1
  · subst hv1; exact hn1
  · exfalso; exact hv (Finsupp.single_eq_of_ne (Ne.symm hv1))

private lemma augDegProj_xiSuccPowTwo (n p m : ℕ) :
    augDegProj n p (xiSuccPowTwo n m) = if p = 2 ^ m then xiSuccPowTwo n m else 0 := by
  have hm : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have heq : xiSuccPowTwo n m = xiSuccPow n (2 ^ m) hm := by apply Subtype.ext; rfl
  rw [heq]
  apply Subtype.ext; ext d
  change MvPolynomial.coeff d (polyDegProj n p (xi (n + 1) ^ (2 ^ m))) = _
  rw [coeff_polyDegProj, xi_pos (Nat.succ_pos n),
    show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases hsing : Finsupp.single (vIdx n) (2 ^ m) = d
  · subst hsing
    rw [Finsupp.single_eq_same, if_pos rfl]
    split_ifs with h1 h2 h2
    · change 1 = MvPolynomial.coeff (Finsupp.single (vIdx n) (2 ^ m)) (xi (n + 1) ^ (2 ^ m))
      rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, if_pos rfl]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  · rw [if_neg hsing, ite_self]
    split_ifs
    · change 0 = MvPolynomial.coeff d (xi (n + 1) ^ (2 ^ m))
      rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, if_neg hsing]
    · simp

private lemma augDegProj_of_mem_augDegLe_zero {n p : ℕ} {a : milnorAugIdeal}
    (ha : a ∈ augDegLe n 0) :
    augDegProj n p a = if p = 0 then a else 0 := by
  by_cases hp : p = 0
  · subst hp; rw [if_pos rfl]
    apply Subtype.ext; ext d
    change MvPolynomial.coeff d (polyDegProj n 0 a.1) = MvPolynomial.coeff d a.1
    rw [coeff_polyDegProj]
    by_cases hd : d ∈ a.1.support
    · rw [if_pos (Nat.le_zero.mp ((mem_augDegLe.mp ha).2 d hd))]
    · rw [MvPolynomial.not_mem_support_iff.mp hd, ite_self]
  · rw [if_neg hp]
    apply Subtype.ext; ext d
    change MvPolynomial.coeff d (polyDegProj n p a.1) = 0
    rw [coeff_polyDegProj]
    split_ifs with h
    · by_contra hne
      have hd : d ∈ a.1.support := MvPolynomial.mem_support_iff.mpr hne
      have h0 := Nat.le_zero.mp ((mem_augDegLe.mp ha).2 d hd)
      omega
    · rfl

private lemma xiSuccHB_mem_and_top {n : ℕ} (hn1 : 1 ≤ n) (j i : ℕ) :
    xiSuccHB n j i ∈ cobar2Le n (2 ^ j) ∧
    cobar2DegProj n (2 ^ j) (xiSuccHB n j i) = xiSuccHB n j i := by
  refine ⟨Submodule.subset_span ⟨2 ^ j, 0, xiSuccPowTwo n j, xiOnePowTwo i,
      by omega, xiSuccPowTwo_mem_augDegLe n j, xiOnePowTwo_mem_augDegLe_zero hn1 i, rfl⟩, ?_⟩
  rw [xiSuccHB, cobar2DegProj_tmul, Finset.sum_eq_single (2 ^ j)]
  · rw [augDegProj_xiSuccPowTwo, if_pos rfl, Nat.sub_self,
      augDegProj_of_mem_augDegLe_zero (xiOnePowTwo_mem_augDegLe_zero hn1 i), if_pos rfl]
  · intro p _ hne
    rw [augDegProj_xiSuccPowTwo, if_neg hne, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot

private lemma cobarDiff2_xiSuccHB (n j i : ℕ) :
    cobarDiff 2 (xiSuccHB n j i) = gHCocycle n j i := by
  rw [xiSuccHB, gHCocycle, cobarMul_two_one_tmul]
  change (cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n j : CobarTerm 1) ⊗ₜ[ZMod 2]
      xiOnePowTwo i : CobarTerm 3) +
    (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n j) ⊗ₜ[ZMod 2]
        milnorBarComul (xiOnePowTwo i)) = _
  rw [milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero, add_zero]
  rfl

private lemma xiSuccPair_mem (n k j : ℕ) :
    xiSuccPair n k j ∈ cobar2Le n (2 ^ k + 2 ^ j) :=
  Submodule.subset_span ⟨2 ^ k, 2 ^ j, xiSuccPowTwo n k, xiSuccPowTwo n j,
    le_rfl, xiSuccPowTwo_mem_augDegLe n k, xiSuccPowTwo_mem_augDegLe n j, rfl⟩

private lemma cobarDiff2_xiSuccPair_mem {n k j : ℕ} (hn1 : 1 ≤ n)
    (htrans : AdamsTransgressiveCocycles) (hjk : j < k) :
    cobarDiff 2 (xiSuccPair n k j) ∈ cobar3Le n (2 ^ k) := by
  change (gCocycle n k ⊗ₜ[ZMod 2] xiSuccPowTwo n j : CobarTerm 3) +
    (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n k) ⊗ₜ[ZMod 2]
        milnorBarComul (xiSuccPowTwo n j)) ∈ cobar3Le n (2 ^ k)
  refine Submodule.add_mem _ ?_ ?_
  · have hg : gCocycle n k ∈ cobar2Le n 0 := by
      rw [cobar2Le_zero_eq_subCobar2]; exact htrans.g_mem n k hn1
    have hpow : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (le_of_lt hjk)
    refine Submodule.span_induction
      (p := fun w _ => (w ⊗ₜ[ZMod 2] xiSuccPowTwo n j : CobarTerm 3) ∈ cobar3Le n (2 ^ k))
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨p, q, a, b, hpq, ha, hb, rfl⟩
      exact Submodule.subset_span ⟨p, q, 2 ^ j, a, b, xiSuccPowTwo n j, by omega, ha, hb,
        xiSuccPowTwo_mem_augDegLe n j, rfl⟩
    · dsimp only; rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; dsimp only; rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ hx hy
    · intro r x _ hx; dsimp only; rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ r hx
  · have hg : gCocycle n j ∈ cobar2Le n 0 := by
      rw [cobar2Le_zero_eq_subCobar2]; exact htrans.g_mem n j hn1
    have hg_eq : (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiSuccPowTwo n j)) = gCocycle n j := by
      change _ = ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiSuccPowTwo n j : CobarTerm 2) +
        (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiSuccPowTwo n j))
      rw [TensorProduct.zero_tmul, zero_add]
    have hmap : ∀ w ∈ cobar2Le n 0,
        (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
          (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n k) ⊗ₜ[ZMod 2]
            (TensorProduct.lid (ZMod 2) (milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal)
              ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal) w))) ∈
        cobar3Le n (2 ^ k) := by
      intro w hw
      refine Submodule.span_induction
        (p := fun w _ =>
          (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
            (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n k) ⊗ₜ[ZMod 2]
              (TensorProduct.lid (ZMod 2) (milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal)
                ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal) w))) ∈
          cobar3Le n (2 ^ k)) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨p, q, a, b, hpq, ha, hb, rfl⟩
        rw [TensorProduct.assoc_tmul, TensorProduct.lid_tmul, one_smul,
          TensorProduct.assoc_symm_tmul]
        exact Submodule.subset_span ⟨2 ^ k, p, q, xiSuccPowTwo n k, a, b, by omega,
          xiSuccPowTwo_mem_augDegLe n k, ha, hb, rfl⟩
      · simp only [LinearEquiv.map_zero, TensorProduct.tmul_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        simp only [LinearEquiv.map_add, TensorProduct.tmul_add]
        exact Submodule.add_mem _ hx hy
      · intro r x _ hx
        simp only [LinearEquiv.map_smul, TensorProduct.tmul_smul]
        exact Submodule.smul_mem _ r hx
    have hbar_eq : milnorBarComul (xiSuccPowTwo n j) =
        TensorProduct.lid (ZMod 2) (milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal)
          ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal) (gCocycle n j)) := by
      rw [← hg_eq, LinearEquiv.apply_symm_apply, TensorProduct.lid_tmul, one_smul]
    rw [hbar_eq]
    exact hmap _ hg

private lemma finset_sum_pow_two_pow_tensor {ι : Type*} (s : Finset ι)
    (f : ι → MilnorDual ⊗[ZMod 2] MilnorDual) (i : ℕ) :
    (∑ m ∈ s, f m) ^ (2 ^ i) = ∑ m ∈ s, (f m) ^ (2 ^ i) := by
  classical
  have hadd : ∀ x y : MilnorDual ⊗[ZMod 2] MilnorDual,
      (x + y) ^ (2 ^ i) = x ^ (2 ^ i) + y ^ (2 ^ i) := by
    intro x y
    induction i with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ, pow_mul, pow_mul, pow_mul, ihk, pow_two, pow_two, pow_two,
        mul_add, add_mul, add_mul, mul_comm (y ^ (2 ^ k)) (x ^ (2 ^ k))]
      have h2 : ∀ z : MilnorDual ⊗[ZMod 2] MilnorDual, z + z = 0 := fun z => by
        have : z + z = (1 + 1 : ZMod 2) • z := by rw [add_smul, one_smul]
        rw [this, show (1 + 1 : ZMod 2) = 0 by decide, zero_smul]
      rw [add_assoc, ← add_assoc (x ^ (2 ^ k) * y ^ (2 ^ k)), h2, zero_add]
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zero_pow (pow_ne_zero i (by decide))]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

/-- Leading term of `gCocycle (n + 1) i`: lies in `cobar2Le n (2 ^ (i + 1))` with top part
`xiSuccHB n (i + 1) i`. -/
private lemma gCocycle_succ_mem_and_top {n : ℕ} (hn1 : 1 ≤ n) (i : ℕ) :
    gCocycle (n + 1) i ∈ cobar2Le n (2 ^ (i + 1)) ∧
    cobar2DegProj n (2 ^ (i + 1)) (gCocycle (n + 1) i) = xiSuccHB n (i + 1) i := by
  have hcom : milnorComul (xi (n + 2) ^ (2 ^ i)) =
      ∑ m ∈ Finset.range (n + 3),
        (xi (n + 2 - m) ^ (2 ^ (m + i))) ⊗ₜ[ZMod 2] (xi m ^ (2 ^ i)) := by
    rw [map_pow, xi_pos (by omega : 0 < n + 2)]
    simp only [milnorComul, MvPolynomial.aeval_X]
    rw [finset_sum_pow_two_pow_tensor]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.TensorProduct.tmul_pow, ← pow_mul, ← pow_add]
    rfl
  have hbar : milnorBarComul (xiSuccPowTwo (n + 1) i) =
      ∑ m ∈ Finset.range (n + 3),
        augProj (xi (n + 2 - m) ^ (2 ^ (m + i))) ⊗ₜ[ZMod 2] augProj (xi m ^ (2 ^ i)) := by
    unfold milnorBarComul
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, AlgHom.toLinearMap_apply]
    have hval : (xiSuccPowTwo (n + 1) i).1 = xi (n + 2) ^ (2 ^ i) := rfl
    rw [hval, hcom, map_sum]
    refine Finset.sum_congr rfl fun m _ => TensorProduct.map_tmul _ _ _ _
  have hg_sum : gCocycle (n + 1) i =
      ∑ m ∈ Finset.range (n + 3),
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProj (xi (n + 2 - m) ^ (2 ^ (m + i)))) ⊗ₜ[ZMod 2]
          augProj (xi m ^ (2 ^ i)) : CobarTerm 2) := by
    unfold gCocycle
    change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiSuccPowTwo (n + 1) i : CobarTerm 2) +
      (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiSuccPowTwo (n + 1) i)) = _
    rw [TensorProduct.zero_tmul, zero_add, hbar, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => TensorProduct.assoc_symm_tmul _ _ _
  have haug1 : augProj (1 : MilnorDual) = 0 := by
    apply Subtype.ext; change (1 : MilnorDual) - MvPolynomial.C (milnorCounit 1) = 0; simp
  have haug_xi : ∀ k e : ℕ, 1 ≤ k → 1 ≤ e →
      (augProj (xi k ^ e)).1 = xi k ^ e := fun k e hk he => by
    change xi k ^ e - MvPolynomial.C (milnorCounit (xi k ^ e)) = xi k ^ e
    rw [map_pow, xi_pos hk, milnorCounit_xi_pos, zero_pow (by omega), map_zero, sub_zero]
  have hxi_le_zero : ∀ k e : ℕ, 1 ≤ k → k ≤ n → 1 ≤ e →
      augProj (xi k ^ e) ∈ augDegLe n 0 := fun k e hk hkn he => by
    rw [mem_augDegLe, haug_xi k e hk he, polyDegLe_zero_iff, mem_milnorSubalg_iff]
    intro d hd v hv
    rw [xi_pos hk, MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial,
      if_neg one_ne_zero, Finset.mem_singleton] at hd
    subst hd
    by_cases hvk : v = ⟨k, hk⟩
    · subst hvk; exact hkn
    · exfalso; exact hv (Finsupp.single_eq_of_ne (Ne.symm hvk))
  have hm1_eq :
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProj (xi (n + 2 - 1) ^ (2 ^ (1 + i)))) ⊗ₜ[ZMod 2]
        augProj (xi 1 ^ (2 ^ i)) : CobarTerm 2) = xiSuccHB n (i + 1) i := by
    have ha : augProj (xi (n + 2 - 1) ^ (2 ^ (1 + i))) = xiSuccPowTwo n (i + 1) := by
      apply Subtype.ext
      rw [haug_xi (n + 2 - 1) (2 ^ (1 + i)) (by omega) Nat.one_le_two_pow]
      change xi (n + 1) ^ (2 ^ (1 + i)) = xi (n + 1) ^ (2 ^ (i + 1))
      rw [Nat.add_comm 1 i]
    have hb : augProj (xi 1 ^ (2 ^ i)) = xiOnePowTwo i := by
      apply Subtype.ext
      rw [haug_xi 1 (2 ^ i) Nat.one_pos Nat.one_le_two_pow]; rfl
    rw [ha, hb]; rfl
  have hterm : ∀ m ∈ Finset.range (n + 3),
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProj (xi (n + 2 - m) ^ (2 ^ (m + i)))) ⊗ₜ[ZMod 2]
        augProj (xi m ^ (2 ^ i)) : CobarTerm 2) ∈ cobar2Le n (2 ^ (i + 1)) ∧
      (m ≠ 1 → cobar2DegProj n (2 ^ (i + 1))
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProj (xi (n + 2 - m) ^ (2 ^ (m + i)))) ⊗ₜ[ZMod 2]
          augProj (xi m ^ (2 ^ i)) : CobarTerm 2) = 0) := by
    intro m hm
    rw [Finset.mem_range] at hm
    by_cases hm0 : m = 0
    · subst hm0
      rw [xi_zero, one_pow, haug1, TensorProduct.tmul_zero]
      exact ⟨Submodule.zero_mem _, fun _ => LinearMap.map_zero _⟩
    · by_cases hm_top : m = n + 2
      · subst hm_top
        rw [Nat.sub_self, xi_zero, one_pow, haug1, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
        exact ⟨Submodule.zero_mem _, fun _ => LinearMap.map_zero _⟩
      · by_cases hm1 : m = 1
        · subst hm1
          rw [hm1_eq]
          exact ⟨(xiSuccHB_mem_and_top hn1 (i + 1) i).1, fun h => absurd rfl h⟩
        · by_cases hmn1 : m = n + 1
          · subst hmn1
            have ha0 : augProj (xi (n + 2 - (n + 1)) ^ (2 ^ (n + 1 + i))) ∈ augDegLe n 0 :=
              hxi_le_zero (n + 2 - (n + 1)) (2 ^ (n + 1 + i)) (by omega) (by omega) Nat.one_le_two_pow
            have hb_eq : augProj (xi (n + 1) ^ (2 ^ i)) = xiSuccPowTwo n i := by
              apply Subtype.ext
              rw [haug_xi (n + 1) (2 ^ i) (Nat.succ_pos n) Nat.one_le_two_pow]; rfl
            rw [hb_eq]
            have hpow_lt : 2 ^ i < 2 ^ (i + 1) := by
              rw [pow_succ]; have : 1 ≤ 2 ^ i := Nat.one_le_two_pow; omega
            refine ⟨Submodule.subset_span ⟨0, 2 ^ i, _, xiSuccPowTwo n i, by omega, ha0,
                xiSuccPowTwo_mem_augDegLe n i, rfl⟩, fun _ => ?_⟩
            rw [cobar2DegProj_tmul]
            refine Finset.sum_eq_zero fun p hp => ?_
            rw [Finset.mem_range] at hp
            by_cases hp0 : p = 0
            · subst hp0
              rw [Nat.sub_zero, augDegProj_xiSuccPowTwo, if_neg (by omega), TensorProduct.tmul_zero]
            · rw [augDegProj_of_mem_augDegLe_zero ha0, if_neg hp0, TensorProduct.tmul_zero,
                TensorProduct.zero_tmul]
          · have ha0 : augProj (xi (n + 2 - m) ^ (2 ^ (m + i))) ∈ augDegLe n 0 :=
              hxi_le_zero (n + 2 - m) (2 ^ (m + i)) (by omega) (by omega) Nat.one_le_two_pow
            have hb0 : augProj (xi m ^ (2 ^ i)) ∈ augDegLe n 0 :=
              hxi_le_zero m (2 ^ i) (by omega) (by omega) Nat.one_le_two_pow
            have hpos : 1 ≤ 2 ^ (i + 1) := Nat.one_le_two_pow
            refine ⟨Submodule.subset_span ⟨0, 0, _, _, by omega, ha0, hb0, rfl⟩, fun _ => ?_⟩
            rw [cobar2DegProj_tmul]
            refine Finset.sum_eq_zero fun p hp => ?_
            rw [Finset.mem_range] at hp
            by_cases hp0 : p = 0
            · subst hp0
              rw [Nat.sub_zero, augDegProj_of_mem_augDegLe_zero hb0, if_neg (by omega),
                TensorProduct.tmul_zero]
            · rw [augDegProj_of_mem_augDegLe_zero ha0, if_neg hp0, TensorProduct.tmul_zero,
                TensorProduct.zero_tmul]
  rw [hg_sum]
  refine ⟨Submodule.sum_mem _ fun m hm => (hterm m hm).1, ?_⟩
  rw [map_sum, Finset.sum_eq_single 1]
  · rw [hm1_eq]; exact (xiSuccHB_mem_and_top hn1 (i + 1) i).2
  · intro m hm hne; exact (hterm m hm).2 hne
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma cobar2DegProj_eq_zero_of_lt {n D E : ℕ} {w : CobarTerm 2}
    (hw : w ∈ cobar2Le n E) (hED : E < D) :
    cobar2DegProj n D w = 0 := by
  refine Submodule.span_induction (p := fun w _ => cobar2DegProj n D w = 0) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨p, q, a, b, hpq, ha, hb, rfl⟩
    rw [cobar2DegProj_tmul]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_range] at hr
    by_cases hrp : p < r
    · have ha0 : augDegProj n r a = 0 := by
        apply Subtype.ext; ext d
        change MvPolynomial.coeff d (polyDegProj n r a.1) = 0
        rw [coeff_polyDegProj]
        split_ifs with hd
        · by_contra hne
          have hle := (mem_augDegLe.mp ha).2 d (MvPolynomial.mem_support_iff.mpr hne)
          omega
        · rfl
      rw [ha0, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
    · have hb0 : augDegProj n (D - r) b = 0 := by
        apply Subtype.ext; ext d
        change MvPolynomial.coeff d (polyDegProj n (D - r) b.1) = 0
        rw [coeff_polyDegProj]
        split_ifs with hd
        · by_contra hne
          have hle := (mem_augDegLe.mp hb).2 d (MvPolynomial.mem_support_iff.mpr hne)
          omega
        · rfl
      rw [hb0, TensorProduct.tmul_zero]
  · exact LinearMap.map_zero _
  · intro x y _ _ hx hy; rw [LinearMap.map_add, hx, hy, add_zero]
  · intro c x _ hx; rw [LinearMap.map_smul, hx, smul_zero]

/-- Leading term of `fWitness n i`: lies in `cobar2Le n (2 ^ (i + 1))` with top part
`xiSuccPair n i i`. -/
private lemma fWitness_mem_and_top {n : ℕ} (hn1 : 1 ≤ n)
    (htrans : AdamsTransgressiveCocycles) (i : ℕ) :
    fWitness n i ∈ cobar2Le n (2 ^ (i + 1)) ∧
    cobar2DegProj n (2 ^ (i + 1)) (fWitness n i) = xiSuccPair n i i := by
  have hpair_mem : xiSuccPair n i i ∈ cobar2Le n (2 ^ (i + 1)) := by
    have h := xiSuccPair_mem n i i
    rwa [show 2 ^ i + 2 ^ i = 2 ^ (i + 1) by ring] at h
  have hpair_top : cobar2DegProj n (2 ^ (i + 1)) (xiSuccPair n i i) = xiSuccPair n i i := by
    rw [cobar2DegProj_xiSuccPair, if_pos (by ring)]
  have hcup_mem : cobarCup1_21 (gCocycle n i) ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n i) ∈
      cobar2Le n (2 ^ i) := by
    have hg : gCocycle n i ∈ cobar2Le n 0 := by
      rw [cobar2Le_zero_eq_subCobar2]; exact htrans.g_mem n i hn1
    have hlid : TensorProduct.lid (ZMod 2) milnorAugIdeal
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n i) = xiSuccPowTwo n i := by
      rw [TensorProduct.lid_tmul, one_smul]
    unfold cobarCup1_21
    rw [hlid]
    refine Submodule.span_induction
      (p := fun w _ => cobarCup1Right (xiSuccPowTwo n i) w ∈ cobar2Le n (2 ^ i)) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨p, q, a, b, hpq, ha, hb, rfl⟩
      have hp0 : p = 0 := by omega
      have hq0 : q = 0 := by omega
      subst hp0; subst hq0
      unfold cobarCup1Right
      rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply, LinearMap.id_apply]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.subset_span ⟨2 ^ i, 0, augMul a (xiSuccPowTwo n i), b, by omega,
          by simpa using augMul_mem_augDegLe ha (xiSuccPowTwo_mem_augDegLe n i), hb, rfl⟩
      · exact Submodule.subset_span ⟨0, 2 ^ i, a, augMul b (xiSuccPowTwo n i), by omega,
          ha, by simpa using augMul_mem_augDegLe hb (xiSuccPowTwo_mem_augDegLe n i), rfl⟩
    · dsimp only; rw [LinearMap.map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; dsimp only; rw [LinearMap.map_add]; exact Submodule.add_mem _ hx hy
    · intro r x _ hx; dsimp only; rw [LinearMap.map_smul]; exact Submodule.smul_mem _ r hx
  have hpow_lt : 2 ^ i < 2 ^ (i + 1) := by
    rw [pow_succ]; have : 1 ≤ 2 ^ i := Nat.one_le_two_pow; omega
  have hcup_top : cobar2DegProj n (2 ^ (i + 1))
      (cobarCup1_21 (gCocycle n i) ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n i)) = 0 :=
    cobar2DegProj_eq_zero_of_lt hcup_mem hpow_lt
  unfold fWitness
  refine ⟨Submodule.add_mem _ hpair_mem (cobar2Le_mono (le_of_lt hpow_lt) hcup_mem), ?_⟩
  rw [LinearMap.map_add,
    show (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n i) ⊗ₜ[ZMod 2] xiSuccPowTwo n i : CobarTerm 2) =
      xiSuccPair n i i from rfl, hpair_top, hcup_top, add_zero]

/-! ### Section 2: Shuffle projection `psiProj n k` -/

/-- Shuffle projection `Ψ_k : CobarTerm 3 →ₗ[ZMod 2] CobarTerm 2` sending
`[x | y | z] ↦ coeffB(2^k, x)•[y_A|z_A] + coeffB(2^k, y)•[x_A|z_A] + coeffB(2^k, z)•[x_A|y_A]`. -/
private noncomputable def psiProj1 (n k : ℕ) : CobarTerm 3 →ₗ[ZMod 2] CobarTerm 2 :=
  TensorProduct.map
    (TensorProduct.map
      ((TensorProduct.lid (ZMod 2) (ZMod 2)).toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (coeffB n (2 ^ k)))
      (augProjA n))
    (augProjA n)

private noncomputable def psiProj2 (n k : ℕ) : CobarTerm 3 →ₗ[ZMod 2] CobarTerm 2 :=
  TensorProduct.map
    ((TensorProduct.rid (ZMod 2) (CobarTerm 1)).toLinearMap ∘ₗ
      TensorProduct.map
        (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (augProjA n))
        (coeffB n (2 ^ k)))
    (augProjA n)

private noncomputable def psiProj3 (n k : ℕ) : CobarTerm 3 →ₗ[ZMod 2] CobarTerm 2 :=
  (TensorProduct.rid (ZMod 2) (CobarTerm 2)).toLinearMap ∘ₗ
    TensorProduct.map
      (TensorProduct.map
        (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (augProjA n))
        (augProjA n))
      (coeffB n (2 ^ k))

private noncomputable def psiProj (n k : ℕ) : CobarTerm 3 →ₗ[ZMod 2] CobarTerm 2 :=
  psiProj1 n k + psiProj2 n k + psiProj3 n k

private lemma psiProj_tmul (n k : ℕ) (x y z : milnorAugIdeal) :
    psiProj n k ((((1 : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y) ⊗ₜ[ZMod 2] z : CobarTerm 3) =
      coeffB n (2 ^ k) x • (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjA n y) ⊗ₜ[ZMod 2] augProjA n z) +
      coeffB n (2 ^ k) y • (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjA n x) ⊗ₜ[ZMod 2] augProjA n z) +
      coeffB n (2 ^ k) z • (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjA n x) ⊗ₜ[ZMod 2] augProjA n y) := by
  have h1 : psiProj1 n k ((((1 : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y) ⊗ₜ[ZMod 2] z : CobarTerm 3) =
      coeffB n (2 ^ k) x • (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjA n y) ⊗ₜ[ZMod 2] augProjA n z) := by
    rw [psiProj1, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
      TensorProduct.map_tmul, LinearMap.id_apply]
    change (((TensorProduct.lid (ZMod 2) (ZMod 2)) (1 ⊗ₜ[ZMod 2] coeffB n (2 ^ k) x)) ⊗ₜ[ZMod 2]
        augProjA n y) ⊗ₜ[ZMod 2] augProjA n z = _
    rw [TensorProduct.lid_tmul, one_smul]
    have hsm : coeffB n (2 ^ k) x = coeffB n (2 ^ k) x • (1 : ZMod 2) := by
      rw [smul_eq_mul, mul_one]
    conv_lhs => rw [hsm]
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
  have h2 : psiProj2 n k ((((1 : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y) ⊗ₜ[ZMod 2] z : CobarTerm 3) =
      coeffB n (2 ^ k) y • (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjA n x) ⊗ₜ[ZMod 2] augProjA n z) := by
    rw [psiProj2, TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.map_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply]
    change ((TensorProduct.rid (ZMod 2) (CobarTerm 1))
        ((1 ⊗ₜ[ZMod 2] augProjA n x) ⊗ₜ[ZMod 2] coeffB n (2 ^ k) y)) ⊗ₜ[ZMod 2] augProjA n z = _
    rw [TensorProduct.rid_tmul]
    change (coeffB n (2 ^ k) y • ((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjA n x)) ⊗ₜ[ZMod 2] augProjA n z = _
    rw [← TensorProduct.smul_tmul']
  have h3 : psiProj3 n k ((((1 : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y) ⊗ₜ[ZMod 2] z : CobarTerm 3) =
      coeffB n (2 ^ k) z • (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjA n x) ⊗ₜ[ZMod 2] augProjA n y) := by
    rw [psiProj3, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply]
    change (TensorProduct.rid (ZMod 2) (CobarTerm 2))
        (((1 ⊗ₜ[ZMod 2] augProjA n x) ⊗ₜ[ZMod 2] augProjA n y) ⊗ₜ[ZMod 2] coeffB n (2 ^ k) z) = _
    rw [TensorProduct.rid_tmul]
  rw [psiProj, LinearMap.add_apply, LinearMap.add_apply, h1, h2, h3]

private lemma coeffB_eq_zero_of_mem_augDegLe_lt {n D p : ℕ} {a : milnorAugIdeal}
    (ha : a ∈ augDegLe n p) (hlt : p < D) : coeffB n D a = 0 := by
  change MvPolynomial.coeff (Finsupp.single (vIdx n) D) a.1 = 0
  by_contra hne
  have hd : Finsupp.single (vIdx n) D ∈ a.1.support := MvPolynomial.mem_support_iff.mpr hne
  have hle := (mem_augDegLe.mp ha).2 _ hd
  rw [Finsupp.single_eq_same] at hle
  omega

private lemma coeffB_xiSuccPowTwo_eq (n k j : ℕ) :
    coeffB n (2 ^ k) (xiSuccPowTwo n j) = if k = j then 1 else 0 := by
  change MvPolynomial.coeff (Finsupp.single (vIdx n) (2 ^ k)) (xi (n + 1) ^ (2 ^ j)) = _
  rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    have hp := congrArg (fun f : ℕ+ →₀ ℕ => f (vIdx n)) h1
    simp only [Finsupp.single_eq_same] at hp
    exact h2 (Nat.pow_right_injective (by omega : 1 < 2) hp.symm)
  · subst h2; exact absurd rfl h1
  · rfl

private lemma augProjA_xiSuccPowTwo_eq_zero (n j : ℕ) :
    augProjA n (xiSuccPowTwo n j) = 0 := by
  apply Subtype.ext; ext d
  rw [coeff_augProjA]
  change (if d (vIdx n) = 0 then MvPolynomial.coeff d (xi (n + 1) ^ (2 ^ j)) else 0) = 0
  rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  split_ifs with h1 h2
  · subst h2
    rw [Finsupp.single_eq_same] at h1
    exact absurd h1 (pow_ne_zero j (by decide))
  · rfl
  · rfl

private lemma psiProj_eq_zero_of_mem_subCobar3 {n k : ℕ} {w : CobarTerm 3}
    (hw : w ∈ subCobar3 n) : psiProj n k w = 0 := by
  rw [← cobar3Le_zero_eq_subCobar3] at hw
  refine Submodule.span_induction (p := fun w _ => psiProj n k w = 0) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨p, q, r, a, b, c, hpqr, ha, hb, hc, rfl⟩
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hp0; subst hq0; subst hr0
    have hpos : 0 < 2 ^ k := Nat.one_le_two_pow
    rw [psiProj_tmul, coeffB_eq_zero_of_mem_augDegLe_lt ha hpos,
      coeffB_eq_zero_of_mem_augDegLe_lt hb hpos,
      coeffB_eq_zero_of_mem_augDegLe_lt hc hpos,
      zero_smul, zero_smul, zero_smul, add_zero, add_zero]
  · exact LinearMap.map_zero _
  · intro x y _ _ hx hy; rw [LinearMap.map_add, hx, hy, add_zero]
  · intro r x _ hx; rw [LinearMap.map_smul, hx, smul_zero]

private lemma psiProj_cobarDiff2_xiSuccPair {n k j : ℕ} (hn1 : 1 ≤ n)
    (htrans : AdamsTransgressiveCocycles) (hjk : j < k) :
    psiProj n k (cobarDiff 2 (xiSuccPair n k j)) = gCocycle n j := by
  change psiProj n k ((gCocycle n k ⊗ₜ[ZMod 2] xiSuccPowTwo n j : CobarTerm 3) +
    (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n k) ⊗ₜ[ZMod 2]
        milnorBarComul (xiSuccPowTwo n j))) = gCocycle n j
  rw [LinearMap.map_add]
  have h1 : psiProj n k (gCocycle n k ⊗ₜ[ZMod 2] xiSuccPowTwo n j : CobarTerm 3) = 0 := by
    have hg : gCocycle n k ∈ cobar2Le n 0 := by
      rw [cobar2Le_zero_eq_subCobar2]; exact htrans.g_mem n k hn1
    refine Submodule.span_induction
      (p := fun w _ => psiProj n k (w ⊗ₜ[ZMod 2] xiSuccPowTwo n j : CobarTerm 3) = 0)
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨p, q, a, b, hpq, ha, hb, rfl⟩
      have hp0 : p = 0 := by omega
      have hq0 : q = 0 := by omega
      subst hp0; subst hq0
      have hpos : 0 < 2 ^ k := Nat.one_le_two_pow
      rw [psiProj_tmul, coeffB_eq_zero_of_mem_augDegLe_lt ha hpos,
        coeffB_eq_zero_of_mem_augDegLe_lt hb hpos,
        coeffB_xiSuccPowTwo_eq, if_neg (by omega),
        zero_smul, zero_smul, zero_smul, add_zero, add_zero]
    · dsimp only; rw [TensorProduct.zero_tmul, LinearMap.map_zero]
    · intro x y _ _ hx hy; dsimp only; rw [TensorProduct.add_tmul, LinearMap.map_add, hx, hy, add_zero]
    · intro r x _ hx; dsimp only; rw [← TensorProduct.smul_tmul', LinearMap.map_smul, hx, smul_zero]
  have h2 : psiProj n k
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n k) ⊗ₜ[ZMod 2]
          milnorBarComul (xiSuccPowTwo n j))) = gCocycle n j := by
    have hg : gCocycle n j ∈ cobar2Le n 0 := by
      rw [cobar2Le_zero_eq_subCobar2]; exact htrans.g_mem n j hn1
    have hg_eq : (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiSuccPowTwo n j)) = gCocycle n j := by
      change _ = ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiSuccPowTwo n j : CobarTerm 2) +
        (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiSuccPowTwo n j))
      rw [TensorProduct.zero_tmul, zero_add]
    have hbar_eq : milnorBarComul (xiSuccPowTwo n j) =
        TensorProduct.lid (ZMod 2) (milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal)
          ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal) (gCocycle n j)) := by
      rw [← hg_eq, LinearEquiv.apply_symm_apply, TensorProduct.lid_tmul, one_smul]
    rw [hbar_eq]
    refine Submodule.span_induction
      (p := fun w _ =>
        psiProj n k
          ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
            (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n k) ⊗ₜ[ZMod 2]
              (TensorProduct.lid (ZMod 2) (milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal)
                ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal) w)))) = w)
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨p, q, a, b, hpq, ha, hb, rfl⟩
      have hp0 : p = 0 := by omega
      have hq0 : q = 0 := by omega
      subst hp0; subst hq0
      have hpos : 0 < 2 ^ k := Nat.one_le_two_pow
      have hA : ∀ c : milnorAugIdeal, c ∈ augDegLe n 0 → augProjA n c = c := fun c hc => by
        apply Subtype.ext; ext d; rw [coeff_augProjA]
        by_cases hd : d ∈ c.1.support
        · rw [if_pos (Nat.le_zero.mp ((mem_augDegLe.mp hc).2 d hd))]
        · rw [MvPolynomial.not_mem_support_iff.mp hd, ite_self]
      rw [TensorProduct.assoc_tmul, TensorProduct.lid_tmul, one_smul,
        TensorProduct.assoc_symm_tmul, psiProj_tmul,
        coeffB_xiSuccPowTwo_eq, if_pos rfl, one_smul,
        coeffB_eq_zero_of_mem_augDegLe_lt ha hpos,
        coeffB_eq_zero_of_mem_augDegLe_lt hb hpos,
        zero_smul, zero_smul, add_zero, add_zero, hA a ha, hA b hb]
    · simp only [LinearEquiv.map_zero, TensorProduct.tmul_zero, LinearMap.map_zero]
    · intro x y _ _ hx hy
      simp only [LinearEquiv.map_add, TensorProduct.tmul_add, LinearMap.map_add, hx, hy]
    · intro r x _ hx
      simp only [LinearEquiv.map_smul, TensorProduct.tmul_smul, LinearMap.map_smul, hx]
  rw [h1, h2, zero_add]

private lemma psiProj_eq_psiProj_degProj (n k : ℕ) (w : CobarTerm 3) :
    psiProj n k w = psiProj n k (cobar3DegProj n (2 ^ k) w) := by
  have hcb : ∀ p (x : milnorAugIdeal),
      coeffB n (2 ^ k) (augDegProj n p x) = if p = 2 ^ k then coeffB n (2 ^ k) x else 0 := by
    intro p x
    change MvPolynomial.coeff (Finsupp.single (vIdx n) (2 ^ k)) (polyDegProj n p x.1) = _
    rw [coeff_polyDegProj, Finsupp.single_eq_same]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  have ha0 : ∀ p (x : milnorAugIdeal),
      augProjA n (augDegProj n p x) = if p = 0 then augProjA n x else 0 := by
    intro p x
    by_cases hp : p = 0
    · subst hp; rw [if_pos rfl]
      apply Subtype.ext; ext d
      rw [coeff_augProjA]
      change (if d (vIdx n) = 0 then MvPolynomial.coeff d (polyDegProj n 0 x.1) else 0) = _
      rw [coeff_polyDegProj, coeff_augProjA]
      split_ifs <;> rfl
    · rw [if_neg hp]
      apply Subtype.ext; ext d
      rw [coeff_augProjA]
      change (if d (vIdx n) = 0 then MvPolynomial.coeff d (polyDegProj n p x.1) else 0) = 0
      rw [coeff_polyDegProj]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) (Ne.symm hp)
      · rfl
      · rfl
  induction w using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | tmul u z =>
    induction u using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, LinearMap.map_zero]
    | tmul v y =>
      induction v using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, LinearMap.map_zero]
      | tmul r x =>
        have hr : (r : ZMod 2) = 0 ∨ (r : ZMod 2) = 1 := zmod2_eq_one_or_zero r
        rcases hr with hr0 | hr1
        · change psiProj n k ((((r : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y) ⊗ₜ[ZMod 2] z) =
            psiProj n k (cobar3DegProj n (2 ^ k) ((((r : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y) ⊗ₜ[ZMod 2] z))
          rw [hr0, TensorProduct.zero_tmul, TensorProduct.zero_tmul, TensorProduct.zero_tmul,
            LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero]
        · change psiProj n k ((((r : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y) ⊗ₜ[ZMod 2] z) =
            psiProj n k (cobar3DegProj n (2 ^ k) ((((r : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y) ⊗ₜ[ZMod 2] z))
          rw [hr1, cobar3DegProj_tmul, map_sum, psiProj_tmul]
          have hsum_step : ∀ p ∈ Finset.range (2 ^ k + 1),
              psiProj n k (cobar2DegProj n p (((1 : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y) ⊗ₜ[ZMod 2]
                augDegProj n (2 ^ k - p) z) =
              (if p = 2 ^ k then
                coeffB n (2 ^ k) x • (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjA n y) ⊗ₜ[ZMod 2] augProjA n z) +
                coeffB n (2 ^ k) y • (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjA n x) ⊗ₜ[ZMod 2] augProjA n z)
              else 0) +
              (if p = 0 then
                coeffB n (2 ^ k) z • (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjA n x) ⊗ₜ[ZMod 2] augProjA n y)
              else 0) := by
            intro p hp
            rw [Finset.mem_range] at hp
            rw [cobar2DegProj_tmul, TensorProduct.sum_tmul, map_sum]
            have hpos : 0 < 2 ^ k := Nat.one_le_two_pow
            by_cases hp_top : p = 2 ^ k
            · subst hp_top
              rw [if_pos rfl, if_neg (by omega), add_zero, Nat.sub_self]
              have hinner : ∑ q ∈ Finset.range (2 ^ k + 1),
                  psiProj n k ((((1 : ZMod 2) ⊗ₜ[ZMod 2] augDegProj n q x) ⊗ₜ[ZMod 2]
                    augDegProj n (2 ^ k - q) y) ⊗ₜ[ZMod 2] augDegProj n 0 z) =
                  (∑ q ∈ Finset.range (2 ^ k + 1),
                    if q = 2 ^ k then
                      coeffB n (2 ^ k) x • (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjA n y) ⊗ₜ[ZMod 2] augProjA n z)
                    else 0) +
                  (∑ q ∈ Finset.range (2 ^ k + 1),
                    if q = 0 then
                      coeffB n (2 ^ k) y • (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjA n x) ⊗ₜ[ZMod 2] augProjA n z)
                    else 0) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun q hq => ?_
                rw [Finset.mem_range] at hq
                rw [psiProj_tmul, hcb, hcb, hcb, if_neg (by omega : (0 : ℕ) ≠ 2 ^ k),
                  zero_smul, add_zero, ha0 0 z, if_pos rfl]
                by_cases hq_top : q = 2 ^ k
                · subst hq_top
                  simp [hpos.ne', hpos.ne, ha0]
                · by_cases hq0 : q = 0
                  · subst hq0
                    simp [hpos.ne', hpos.ne, ha0]
                  · have hsub_ne : 2 ^ k - q ≠ 2 ^ k := by omega
                    simp [hq_top, hq0, hsub_ne]
              rw [hinner, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega)),
                Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
            · by_cases hp0 : p = 0
              · subst hp0
                rw [if_neg (by omega), if_pos rfl, zero_add, Nat.sub_zero,
                  Finset.sum_range_one, Nat.sub_zero, psiProj_tmul, hcb, hcb, hcb,
                  if_neg (by omega : (0 : ℕ) ≠ 2 ^ k), if_neg (by omega : (0 : ℕ) ≠ 2 ^ k),
                  if_pos rfl, zero_smul, zero_smul, zero_add, zero_add, zero_add,
                  ha0 0 x, ha0 0 y, if_pos rfl, if_pos rfl]
              · rw [if_neg hp_top, if_neg hp0, add_zero]
                refine Finset.sum_eq_zero fun q hq => ?_
                rw [Finset.mem_range] at hq
                rw [psiProj_tmul, hcb, hcb, hcb, if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), zero_smul, zero_smul, zero_smul, add_zero, add_zero]
          rw [Finset.sum_congr rfl hsum_step, Finset.sum_add_distrib,
            Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega)),
            Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (Nat.succ_pos _))]
      | add v₁ v₂ hv₁ hv₂ =>
        simp only [TensorProduct.add_tmul, LinearMap.map_add, hv₁, hv₂]
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [TensorProduct.add_tmul, LinearMap.map_add, hu₁, hu₂]
  | add x y hx hy => simp only [LinearMap.map_add, hx, hy]

private lemma coeffB_augProj_mul_xiSucc {n k r : ℕ} {u : MilnorDual} (hu : u ∈ milnorSubalg n) :
    coeffB n (2 ^ k) (augProj (u * xi (n + 1) ^ r)) =
      if r = 2 ^ k then milnorCounit u else 0 := by
  change MvPolynomial.coeff (Finsupp.single (vIdx n) (2 ^ k))
      (u * xi (n + 1) ^ r - MvPolynomial.C (milnorCounit (u * xi (n + 1) ^ r))) = _
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_neg (by
    intro h
    have h0 := congrArg (fun f : ℕ+ →₀ ℕ => f (vIdx n)) h
    simp only [Finsupp.single_eq_same, Finsupp.zero_apply] at h0
    exact pow_ne_zero k (by decide) h0.symm), sub_zero]
  rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul]
  have hsingle : ∀ p ∈ Finset.antidiagonal (Finsupp.single (vIdx n) (2 ^ k)),
      MvPolynomial.coeff p.1 u * MvPolynomial.coeff p.2 (MvPolynomial.monomial (Finsupp.single (vIdx n) r) 1) =
      if p = (0, Finsupp.single (vIdx n) (2 ^ k)) ∧ r = 2 ^ k then milnorCounit u else 0 := by
    intro ⟨d₁, d₂⟩ hmem
    rw [Finset.mem_antidiagonal] at hmem
    rw [MvPolynomial.coeff_monomial]
    by_cases hd2 : Finsupp.single (vIdx n) r = d₂
    · subst hd2
      rw [if_pos rfl, mul_one]
      have hd1_zero : d₁ = 0 ∨ MvPolynomial.coeff d₁ u = 0 := by
        by_cases h1 : MvPolynomial.coeff d₁ u = 0
        · exact Or.inr h1
        · left
          have hsupp : d₁ ∈ u.support := MvPolynomial.mem_support_iff.mpr h1
          have hdeg0 : d₁ (vIdx n) = 0 := by
            by_contra hne
            have hle := (mem_milnorSubalg_iff n u).mp hu d₁ hsupp (vIdx n) hne
            have : (vIdx n : ℕ) = n + 1 := rfl
            omega
          ext v
          by_cases hv : v = vIdx n
          · subst hv; exact hdeg0
          · have hsum := congrArg (fun f : ℕ+ →₀ ℕ => f v) hmem
            simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hv), add_zero] at hsum
            exact hsum
      rcases hd1_zero with rfl | h0
      · rw [zero_add] at hmem
        have hr : r = 2 ^ k := by
          have := congrArg (fun f : ℕ+ →₀ ℕ => f (vIdx n)) hmem
          simpa only [Finsupp.single_eq_same] using this
        rw [if_pos ⟨by rw [hr], hr⟩, milnorCounit_eq_coeff_zero]
      · rw [h0]
        split_ifs with hc
        · rcases hc with ⟨hp, _⟩
          have hd1 : d₁ = 0 := (Prod.mk.inj hp).1
          rw [hd1] at h0; rw [milnorCounit_eq_coeff_zero, h0]
        · rfl
    · rw [if_neg hd2, mul_zero]
      split_ifs with hc
      · rcases hc with ⟨hp, hr⟩
        subst hr
        exact absurd (Prod.mk.inj hp).2.symm hd2
      · rfl
  rw [Finset.sum_congr rfl hsingle]
  by_cases hr : r = 2 ^ k
  · subst hr
    rw [if_pos rfl, Finset.sum_eq_single (0, Finsupp.single (vIdx n) (2 ^ k))]
    · rw [if_pos ⟨rfl, rfl⟩]
    · intro p _ hne; rw [if_neg (fun h => hne h.1)]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (zero_add _)) hnot
  · rw [if_neg hr]
    refine Finset.sum_eq_zero fun p _ => if_neg (fun h => hr h.2)

private lemma augProjA_augProj_mul_xiSucc {n s : ℕ} {v : MilnorDual} (hv : v ∈ milnorSubalg n) :
    augProjA n (augProj (v * xi (n + 1) ^ s)) = if s = 0 then augProj v else 0 := by
  by_cases hs : s = 0
  · subst hs; rw [if_pos rfl, pow_zero, mul_one]
    apply Subtype.ext; ext d; rw [coeff_augProjA]
    have hmem : (augProj v).1 ∈ polyDegLe n 0 :=
      (polyDegLe_zero_iff n _).mpr (Subalgebra.sub_mem _ hv (Subalgebra.algebraMap_mem _ _))
    by_cases hd : d ∈ (augProj v).1.support
    · rw [if_pos (Nat.le_zero.mp (hmem.2 d hd))]
    · rw [MvPolynomial.not_mem_support_iff.mp hd, ite_self]
  · rw [if_neg hs]
    apply Subtype.ext; ext d; rw [coeff_augProjA]
    change (if d (vIdx n) = 0 then MvPolynomial.coeff d
      (v * xi (n + 1) ^ s - MvPolynomial.C (milnorCounit (v * xi (n + 1) ^ s))) else 0) = 0
    split_ifs with hd0
    · rw [MvPolynomial.coeff_sub, map_mul, map_pow, xi_pos (Nat.succ_pos n), milnorCounit_xi_pos,
        zero_pow hs, mul_zero, map_zero, MvPolynomial.coeff_zero, sub_zero]
      rw [show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ⟨d₁, d₂⟩ hmem => ?_
      rw [Finset.mem_antidiagonal] at hmem
      rw [MvPolynomial.coeff_monomial]
      split_ifs with h2
      · exfalso
        rw [← h2] at hmem
        have hsum := congrArg (fun f : ℕ+ →₀ ℕ => f (vIdx n)) hmem
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, hd0] at hsum
        omega
      · exact mul_zero _
    · rfl

private lemma milnorComul_counit_left (p : MilnorDual) :
    (TensorProduct.lid (ZMod 2) MilnorDual)
      ((TensorProduct.map milnorCounit.toLinearMap LinearMap.id) (milnorComul p)) = p := by
  have h : ((Algebra.TensorProduct.lid (ZMod 2) MilnorDual).toAlgHom.comp
      ((Algebra.TensorProduct.map milnorCounit (AlgHom.id (ZMod 2) MilnorDual)).comp milnorComul)) =
      AlgHom.id (ZMod 2) MilnorDual := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, AlgHom.id_apply, milnorComul, MvPolynomial.aeval_X, map_sum,
      Algebra.TensorProduct.map_tmul]
    rw [Finset.sum_eq_single (k : ℕ)]
    · rw [Nat.sub_self, xi_zero, one_pow, map_one]
      change (Algebra.TensorProduct.lid (ZMod 2) MilnorDual) (1 ⊗ₜ[ZMod 2] xi ↑k) = _
      rw [Algebra.TensorProduct.lid_tmul, one_smul]
      exact xi_pos k.2
    · intro m hm hne
      rw [Finset.mem_range] at hm
      rw [xi_pos (by omega : 0 < (k : ℕ) - m), map_pow, milnorCounit_xi_pos,
        zero_pow (pow_ne_zero m (by decide))]
      change (Algebra.TensorProduct.lid (ZMod 2) MilnorDual) (0 ⊗ₜ[ZMod 2] xi m) = 0
      rw [Algebra.TensorProduct.lid_tmul, zero_smul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
  exact AlgHom.congr_fun h p

private lemma milnorComul_counit_right (p : MilnorDual) :
    (TensorProduct.rid (ZMod 2) MilnorDual)
      ((TensorProduct.map LinearMap.id milnorCounit.toLinearMap) (milnorComul p)) = p := by
  have h : ((Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) MilnorDual).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDual) milnorCounit).comp milnorComul)) =
      AlgHom.id (ZMod 2) MilnorDual := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, AlgHom.id_apply, milnorComul, MvPolynomial.aeval_X, map_sum,
      Algebra.TensorProduct.map_tmul]
    rw [Finset.sum_eq_single 0]
    · rw [Nat.sub_zero, pow_zero, pow_one, xi_zero, map_one]
      change (Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) MilnorDual) (xi ↑k ⊗ₜ[ZMod 2] 1) = _
      rw [Algebra.TensorProduct.rid_tmul, one_smul]
      exact xi_pos k.2
    · intro m hm hne
      rw [xi_pos (Nat.pos_of_ne_zero hne), milnorCounit_xi_pos]
      change (Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) MilnorDual)
        ((xi (↑k - m) ^ 2 ^ m) ⊗ₜ[ZMod 2] 0) = 0
      rw [Algebra.TensorProduct.rid_tmul, zero_smul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
  have hbridge : ∀ t : MilnorDual ⊗[ZMod 2] MilnorDual,
      (TensorProduct.rid (ZMod 2) MilnorDual)
        ((TensorProduct.map LinearMap.id milnorCounit.toLinearMap) t) =
      (Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) MilnorDual).toAlgHom
        ((Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDual) milnorCounit) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      rw [TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
        TensorProduct.rid_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      change milnorCounit v • u =
        (Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) MilnorDual) (u ⊗ₜ[ZMod 2] milnorCounit v)
      rw [Algebra.TensorProduct.rid_tmul]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [hbridge]
  exact AlgHom.congr_fun h p

private lemma coeffB_augProjA_grComul_L {n k r s : ℕ} {w : MilnorDual ⊗[ZMod 2] MilnorDual}
    (hw : w ∈ tensor2Le n 0) :
    (TensorProduct.lid (ZMod 2) milnorAugIdeal).toLinearMap
      (TensorProduct.map (coeffB n (2 ^ k)) (augProjA n)
        (TensorProduct.map augProj augProj
          (w * ((xi (n + 1) ^ r) ⊗ₜ[ZMod 2] (xi (n + 1) ^ s))))) =
    if r = 2 ^ k ∧ s = 0 then
      augProj ((TensorProduct.lid (ZMod 2) MilnorDual)
        (TensorProduct.map milnorCounit.toLinearMap LinearMap.id w))
    else 0 := by
  refine Submodule.span_induction
    (p := fun w _ =>
      (TensorProduct.lid (ZMod 2) milnorAugIdeal).toLinearMap
        (TensorProduct.map (coeffB n (2 ^ k)) (augProjA n)
          (TensorProduct.map augProj augProj
            (w * ((xi (n + 1) ^ r) ⊗ₜ[ZMod 2] (xi (n + 1) ^ s))))) =
      if r = 2 ^ k ∧ s = 0 then
        augProj ((TensorProduct.lid (ZMod 2) MilnorDual)
          (TensorProduct.map milnorCounit.toLinearMap LinearMap.id w))
      else 0) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨p, q, u, v, hpq, hu, hv, rfl⟩
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0; subst hq0
    have hu' : u ∈ milnorSubalg n := (polyDegLe_zero_iff n u).mp hu
    have hv' : v ∈ milnorSubalg n := (polyDegLe_zero_iff n v).mp hv
    rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      coeffB_augProj_mul_xiSucc hu', augProjA_augProj_mul_xiSucc hv']
    change (TensorProduct.lid (ZMod 2) milnorAugIdeal) _ = _
    by_cases h1 : r = 2 ^ k <;> by_cases h2 : s = 0
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, TensorProduct.lid_tmul,
        TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
        TensorProduct.lid_tmul, LinearMap.map_smul]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2),
        TensorProduct.tmul_zero, LinearEquiv.map_zero]
    · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 h.1),
        TensorProduct.zero_tmul, LinearEquiv.map_zero]
    · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 h.1),
        TensorProduct.zero_tmul, LinearEquiv.map_zero]
  · simp only [zero_mul, LinearMap.map_zero, LinearEquiv.map_zero, ite_self]
  · intro x y _ _ hx hy
    rw [add_mul, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add,
      LinearMap.map_add, LinearEquiv.map_add, LinearMap.map_add, hx, hy]
    split_ifs <;> simp
  · intro c x _ hx
    rw [smul_mul_assoc, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      LinearMap.map_smul, LinearEquiv.map_smul, LinearMap.map_smul, hx]
    split_ifs <;> simp

private lemma coeffB_augProjA_grComul_R {n k r s : ℕ} {w : MilnorDual ⊗[ZMod 2] MilnorDual}
    (hw : w ∈ tensor2Le n 0) :
    (TensorProduct.rid (ZMod 2) milnorAugIdeal).toLinearMap
      (TensorProduct.map (augProjA n) (coeffB n (2 ^ k))
        (TensorProduct.map augProj augProj
          (w * ((xi (n + 1) ^ r) ⊗ₜ[ZMod 2] (xi (n + 1) ^ s))))) =
    if r = 0 ∧ s = 2 ^ k then
      augProj ((TensorProduct.rid (ZMod 2) MilnorDual)
        (TensorProduct.map LinearMap.id milnorCounit.toLinearMap w))
    else 0 := by
  refine Submodule.span_induction
    (p := fun w _ =>
      (TensorProduct.rid (ZMod 2) milnorAugIdeal).toLinearMap
        (TensorProduct.map (augProjA n) (coeffB n (2 ^ k))
          (TensorProduct.map augProj augProj
            (w * ((xi (n + 1) ^ r) ⊗ₜ[ZMod 2] (xi (n + 1) ^ s))))) =
      if r = 0 ∧ s = 2 ^ k then
        augProj ((TensorProduct.rid (ZMod 2) MilnorDual)
          (TensorProduct.map LinearMap.id milnorCounit.toLinearMap w))
      else 0) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨p, q, u, v, hpq, hu, hv, rfl⟩
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0; subst hq0
    have hu' : u ∈ milnorSubalg n := (polyDegLe_zero_iff n u).mp hu
    have hv' : v ∈ milnorSubalg n := (polyDegLe_zero_iff n v).mp hv
    rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      augProjA_augProj_mul_xiSucc hu', coeffB_augProj_mul_xiSucc hv']
    change (TensorProduct.rid (ZMod 2) milnorAugIdeal) _ = _
    by_cases h1 : r = 0 <;> by_cases h2 : s = 2 ^ k
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, TensorProduct.rid_tmul,
        TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
        TensorProduct.rid_tmul, LinearMap.map_smul]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2),
        TensorProduct.tmul_zero, LinearEquiv.map_zero]
    · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 h.1),
        TensorProduct.zero_tmul, LinearEquiv.map_zero]
    · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 h.1),
        TensorProduct.zero_tmul, LinearEquiv.map_zero]
  · simp only [zero_mul, LinearMap.map_zero, LinearEquiv.map_zero, ite_self]
  · intro x y _ _ hx hy
    rw [add_mul, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add,
      LinearMap.map_add, LinearEquiv.map_add, LinearMap.map_add, hx, hy]
    split_ifs <;> simp
  · intro c x _ hx
    rw [smul_mul_assoc, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      LinearMap.map_smul, LinearEquiv.map_smul, LinearMap.map_smul, hx]
    split_ifs <;> simp

private lemma coeffB_augProjA_grComul_mon {n k : ℕ} (a : MilnorDual) (m : ℕ)
    (ha : a ∈ milnorSubalg n) :
    let t := TensorProduct.map augProj augProj (grComul n (a * xi (n + 1) ^ m))
    (TensorProduct.lid (ZMod 2) milnorAugIdeal).toLinearMap
      (TensorProduct.map (coeffB n (2 ^ k)) (augProjA n) t) +
    (TensorProduct.rid (ZMod 2) milnorAugIdeal).toLinearMap
      (TensorProduct.map (augProjA n) (coeffB n (2 ^ k)) t) = 0 := by
  dsimp only
  have hmul_cast : ∀ (u : MilnorDual ⊗[ZMod 2] MilnorDual) (c : ℕ),
      u * (c : MilnorDual ⊗[ZMod 2] MilnorDual) = c • u := fun u c => by
    rw [mul_comm, nsmul_eq_mul]
  rw [map_mul (grComul n), grComul_eq_milnorComul_of_mem_subalg ha,
    map_pow (grComul n), grComul_xi_succ, add_pow, Finset.mul_sum]
  simp only [map_sum]
  have hcom_mem : milnorComul a ∈ tensor2Le n 0 :=
    (milnorComul_mem_tensor2Le_and_top ((polyDegLe_zero_iff n a).mpr ha)).1
  have hterm_L : ∀ r ∈ Finset.range (m + 1),
      (TensorProduct.lid (ZMod 2) milnorAugIdeal).toLinearMap
        (TensorProduct.map (coeffB n (2 ^ k)) (augProjA n)
          (TensorProduct.map augProj augProj
            (milnorComul a * ((xi (n + 1) ⊗ₜ[ZMod 2] (1 : MilnorDual)) ^ r *
              ((1 : MilnorDual) ⊗ₜ[ZMod 2] xi (n + 1)) ^ (m - r) *
                (↑(Nat.choose m r) : MilnorDual ⊗[ZMod 2] MilnorDual))))) =
      if r = 2 ^ k ∧ m - r = 0 then augProj a else 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_pow, mul_one, one_mul,
      ← mul_assoc, hmul_cast, map_nsmul, map_nsmul, map_nsmul,
      coeffB_augProjA_grComul_L hcom_mem, milnorComul_counit_left]
    split_ifs with hcond
    · have hrm : r = m := by omega
      subst hrm; rw [Nat.choose_self, one_smul]
    · rw [smul_zero]
  have hterm_R : ∀ r ∈ Finset.range (m + 1),
      (TensorProduct.rid (ZMod 2) milnorAugIdeal).toLinearMap
        (TensorProduct.map (augProjA n) (coeffB n (2 ^ k))
          (TensorProduct.map augProj augProj
            (milnorComul a * ((xi (n + 1) ⊗ₜ[ZMod 2] (1 : MilnorDual)) ^ r *
              ((1 : MilnorDual) ⊗ₜ[ZMod 2] xi (n + 1)) ^ (m - r) *
                (↑(Nat.choose m r) : MilnorDual ⊗[ZMod 2] MilnorDual))))) =
      if r = 0 ∧ m - r = 2 ^ k then augProj a else 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_pow, mul_one, one_mul,
      ← mul_assoc, hmul_cast, map_nsmul, map_nsmul, map_nsmul,
      coeffB_augProjA_grComul_R hcom_mem, milnorComul_counit_right]
    split_ifs with hcond
    · rcases hcond with ⟨rfl, _⟩; rw [Nat.choose_zero_right, one_smul]
    · rw [smul_zero]
  rw [Finset.sum_congr rfl hterm_L, Finset.sum_congr rfl hterm_R]
  by_cases hm : m = 2 ^ k
  · subst hm
    rw [Finset.sum_eq_single (2 ^ k), Finset.sum_eq_single 0]
    · rw [if_pos ⟨rfl, Nat.sub_self _⟩, if_pos ⟨rfl, Nat.sub_zero _⟩]
      have : augProj a + augProj a = (1 + 1 : ZMod 2) • augProj a := by rw [add_smul, one_smul]
      rw [this, show (1 + 1 : ZMod 2) = 0 by decide, zero_smul]
    · intro r _ hr0; rw [if_neg (fun h => hr0 h.1)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
    · intro r _ hrk; rw [if_neg (fun h => hrk h.1)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro r hr; rw [Finset.mem_range] at hr; rw [if_neg (by omega)]
    · intro r hr; rw [Finset.mem_range] at hr; rw [if_neg (by omega)]

private lemma coeffB_augProjA_symm_grBarComul {n k : ℕ} {x : milnorAugIdeal}
    (hx : x.1 ∈ milnorSubalg (n + 1)) :
    (TensorProduct.lid (ZMod 2) milnorAugIdeal).toLinearMap
      (TensorProduct.map (coeffB n (2 ^ k)) (augProjA n) (grBarComul n x)) +
    (TensorProduct.rid (ZMod 2) milnorAugIdeal).toLinearMap
      (TensorProduct.map (augProjA n) (coeffB n (2 ^ k)) (grBarComul n x)) = 0 := by
  have hsum : x.1 = ∑ d ∈ x.1.support,
      MvPolynomial.coeff d x.1 •
        (MvPolynomial.monomial (d.erase (vIdx n)) 1 * xi (n + 1) ^ (d (vIdx n))) := by
    conv_lhs => rw [x.1.as_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [xi_pos (Nat.succ_pos n), show (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = vIdx n from rfl,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    congr 1
    congr 1
    ext v
    by_cases hv : v = vIdx n
    · subst hv; simp
    · simp [Finsupp.erase_ne hv, Finsupp.single_eq_of_ne (Ne.symm hv)]
  change (TensorProduct.lid (ZMod 2) milnorAugIdeal).toLinearMap
      (TensorProduct.map (coeffB n (2 ^ k)) (augProjA n)
        (TensorProduct.map augProj augProj (grComul n x.1))) +
    (TensorProduct.rid (ZMod 2) milnorAugIdeal).toLinearMap
      (TensorProduct.map (augProjA n) (coeffB n (2 ^ k))
        (TensorProduct.map augProj augProj (grComul n x.1))) = 0
  rw [hsum, map_sum (grComul n)]
  simp only [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [map_smul (grComul n)]
  simp only [LinearMap.map_smul, ← smul_add]
  have ha_mem : MvPolynomial.monomial (d.erase (vIdx n)) (1 : ZMod 2) ∈ milnorSubalg n := by
    rw [mem_milnorSubalg_iff]
    intro e he v hv
    rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at he
    subst he
    by_cases hvn : v = vIdx n
    · subst hvn; exfalso; exact hv Finsupp.erase_same
    · rw [Finsupp.erase_ne hvn] at hv
      have hle := (mem_milnorSubalg_iff (n + 1) x.1).mp hx d hd v hv
      have : (v : ℕ) ≠ n + 1 := fun h => hvn (Subtype.ext h)
      omega
  rw [coeffB_augProjA_grComul_mon _ _ ha_mem, smul_zero]

private lemma psiProj_grDiff2_mem_coboundary {n k : ℕ} {w : CobarTerm 2}
    (hw : w ∈ cobar2Le n (2 ^ k)) :
    psiProj n k (grDiff2 n w) ∈ (cobarDiff 1) '' (subCobar1 n : Set (CobarTerm 1)) := by
  let hsub : Submodule (ZMod 2) (CobarTerm 2) :=
    Submodule.map (cobarDiff 1) (subCobar1 n)
  suffices h : psiProj n k (grDiff2 n w) ∈ hsub by
    rcases Submodule.mem_map.mp h with ⟨u, hu, heq⟩
    exact ⟨u, hu, heq⟩
  refine Submodule.span_induction (p := fun w _ => psiProj n k (grDiff2 n w) ∈ hsub)
    ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨p, q, a, b, hpq, ha, hb, rfl⟩
    rw [grDiff2_eq_left_add_right, LinearMap.map_add]
    refine Submodule.add_mem _ ?_ ?_
    · -- `grDiff2Left n ((1 ⊗ₜ a) ⊗ₜ b) = (grDiff1 n (1 ⊗ₜ a)) ⊗ₜ b`
      have hleft : ∀ t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal,
          psiProj n k (((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
            ((1 : ZMod 2) ⊗ₜ[ZMod 2] t)) ⊗ₜ[ZMod 2] b : CobarTerm 3) =
          (((1 : ZMod 2) ⊗ₜ[ZMod 2]
            ((TensorProduct.lid (ZMod 2) milnorAugIdeal).toLinearMap
              (TensorProduct.map (coeffB n (2 ^ k)) (augProjA n) t) +
             (TensorProduct.rid (ZMod 2) milnorAugIdeal).toLinearMap
              (TensorProduct.map (augProjA n) (coeffB n (2 ^ k)) t))) ⊗ₜ[ZMod 2]
            augProjA n b : CobarTerm 2) +
          coeffB n (2 ^ k) b •
            ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
              ((1 : ZMod 2) ⊗ₜ[ZMod 2] TensorProduct.map (augProjA n) (augProjA n) t)) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero =>
          simp only [TensorProduct.tmul_zero, LinearEquiv.map_zero, TensorProduct.zero_tmul,
            LinearMap.map_zero, add_zero, smul_zero]
        | tmul x y =>
          rw [TensorProduct.assoc_symm_tmul, psiProj_tmul, TensorProduct.map_tmul,
            TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul]
          change _ = (((1 : ZMod 2) ⊗ₜ[ZMod 2]
              ((TensorProduct.lid (ZMod 2) milnorAugIdeal) (coeffB n (2 ^ k) x ⊗ₜ[ZMod 2] augProjA n y) +
               (TensorProduct.rid (ZMod 2) milnorAugIdeal) (augProjA n x ⊗ₜ[ZMod 2] coeffB n (2 ^ k) y))) ⊗ₜ[ZMod 2]
              augProjA n b) + _
          rw [TensorProduct.lid_tmul, TensorProduct.rid_tmul, TensorProduct.tmul_add,
            TensorProduct.add_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
            ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
        | add t₁ t₂ h₁ h₂ =>
          simp only [TensorProduct.tmul_add, LinearEquiv.map_add, TensorProduct.add_tmul,
            LinearMap.map_add, smul_add, h₁, h₂]
          abel
      change psiProj n k (((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] grBarComul n a)) ⊗ₜ[ZMod 2] b : CobarTerm 3) ∈ hsub
      rw [hleft, coeffB_augProjA_symm_grBarComul (mem_augDegLe.mp ha).1,
        TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add]
      by_cases hq : q < 2 ^ k
      · rw [coeffB_eq_zero_of_mem_augDegLe_lt hb hq, zero_smul]; exact Submodule.zero_mem _
      · have hp0 : p = 0 := by omega
        subst hp0
        have ha_sub : a.1 ∈ milnorSubalg n := (polyDegLe_zero_iff n a.1).mp (mem_augDegLe.mp ha)
        have hA_a : augProjA n a = a := by
          apply Subtype.ext; ext d; rw [coeff_augProjA]
          by_cases hd : d ∈ a.1.support
          · rw [if_pos (Nat.le_zero.mp ((mem_augDegLe.mp ha).2 d hd))]
          · rw [MvPolynomial.not_mem_support_iff.mp hd, ite_self]
        have hcom_a : TensorProduct.map (augProjA n) (augProjA n) (grBarComul n a) =
            milnorBarComul a := by
          conv_lhs => rw [← hA_a]
          rw [show TensorProduct.map (augProjA n) (augProjA n) (grBarComul n (augProjA n a)) =
              grBarComul n (augProjA n a) from grBarComul_projA (mem_augDegLe.mp ha).1, hA_a]
          change TensorProduct.map augProj augProj (grComul n a.1) =
            TensorProduct.map augProj augProj (milnorComul a.1)
          rw [grComul_eq_milnorComul_of_mem_subalg ha_sub]
        rw [hcom_a]
        refine Submodule.smul_mem _ _ (Submodule.mem_map.mpr ⟨(1 : ZMod 2) ⊗ₜ[ZMod 2] a,
          Submodule.subset_span ⟨a, ha_sub, rfl⟩, ?_⟩)
        change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] a : CobarTerm 2) +
          (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
            ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul a) = _
        rw [TensorProduct.zero_tmul, zero_add]
    · -- `grDiff2Right n ((1 ⊗ₜ a) ⊗ₜ b)`
      have hright : ∀ t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal,
          psiProj n k ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
            (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] t)) =
          coeffB n (2 ^ k) a •
            ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
              ((1 : ZMod 2) ⊗ₜ[ZMod 2] TensorProduct.map (augProjA n) (augProjA n) t)) +
          (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjA n a) ⊗ₜ[ZMod 2]
            ((TensorProduct.lid (ZMod 2) milnorAugIdeal).toLinearMap
              (TensorProduct.map (coeffB n (2 ^ k)) (augProjA n) t) +
             (TensorProduct.rid (ZMod 2) milnorAugIdeal).toLinearMap
              (TensorProduct.map (augProjA n) (coeffB n (2 ^ k)) t)) : CobarTerm 2) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero =>
          simp only [TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero,
            add_zero, smul_zero]
        | tmul x y =>
          rw [TensorProduct.assoc_symm_tmul, psiProj_tmul, TensorProduct.map_tmul,
            TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul]
          change _ = _ + (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProjA n a) ⊗ₜ[ZMod 2]
              ((TensorProduct.lid (ZMod 2) milnorAugIdeal) (coeffB n (2 ^ k) x ⊗ₜ[ZMod 2] augProjA n y) +
               (TensorProduct.rid (ZMod 2) milnorAugIdeal) (augProjA n x ⊗ₜ[ZMod 2] coeffB n (2 ^ k) y)))
          rw [TensorProduct.lid_tmul, TensorProduct.rid_tmul, TensorProduct.tmul_add,
            TensorProduct.tmul_smul, TensorProduct.tmul_smul, add_assoc]
        | add t₁ t₂ h₁ h₂ =>
          simp only [TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add,
            smul_add, h₁, h₂]
          abel
      change psiProj n k ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] grBarComul n b)) ∈ hsub
      rw [hright, coeffB_augProjA_symm_grBarComul (mem_augDegLe.mp hb).1,
        TensorProduct.tmul_zero, add_zero]
      by_cases hp : p < 2 ^ k
      · rw [coeffB_eq_zero_of_mem_augDegLe_lt ha hp, zero_smul]; exact Submodule.zero_mem _
      · have hq0 : q = 0 := by omega
        subst hq0
        have hb_sub : b.1 ∈ milnorSubalg n := (polyDegLe_zero_iff n b.1).mp (mem_augDegLe.mp hb)
        have hA_b : augProjA n b = b := by
          apply Subtype.ext; ext d; rw [coeff_augProjA]
          by_cases hd : d ∈ b.1.support
          · rw [if_pos (Nat.le_zero.mp ((mem_augDegLe.mp hb).2 d hd))]
          · rw [MvPolynomial.not_mem_support_iff.mp hd, ite_self]
        have hcom_b : TensorProduct.map (augProjA n) (augProjA n) (grBarComul n b) =
            milnorBarComul b := by
          conv_lhs => rw [← hA_b]
          rw [show TensorProduct.map (augProjA n) (augProjA n) (grBarComul n (augProjA n b)) =
              grBarComul n (augProjA n b) from grBarComul_projA (mem_augDegLe.mp hb).1, hA_b]
          change TensorProduct.map augProj augProj (grComul n b.1) =
            TensorProduct.map augProj augProj (milnorComul b.1)
          rw [grComul_eq_milnorComul_of_mem_subalg hb_sub]
        rw [hcom_b]
        refine Submodule.smul_mem _ _ (Submodule.mem_map.mpr ⟨(1 : ZMod 2) ⊗ₜ[ZMod 2] b,
          Submodule.subset_span ⟨b, hb_sub, rfl⟩, ?_⟩)
        change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] b : CobarTerm 2) +
          (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
            ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul b) = _
        rw [TensorProduct.zero_tmul, zero_add]
  · simp only [LinearMap.map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; simp only [LinearMap.map_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; simp only [LinearMap.map_smul]; exact Submodule.smul_mem _ r hx

private lemma psiProj_cobarDiff2_mem_coboundary {n k : ℕ} {r : CobarTerm 2}
    (hr : r ∈ cobar2Le n (2 ^ k)) :
    psiProj n k (cobarDiff 2 r) ∈ (cobarDiff 1) '' (subCobar1 n : Set (CobarTerm 1)) := by
  rw [psiProj_eq_psiProj_degProj, (cobarDiff2_mem_and_top hr).2]
  exact psiProj_grDiff2_mem_coboundary (cobar2DegProj_mem_cobar2Le hr)

/-! ### Section 3: Downward peeling and ruling out strict pairs `ξ_{n+1}^{2^k} | ξ_{n+1}^{2^j}` -/

private lemma cobar3DegProj_eq_zero_of_lt {n D E : ℕ} {w : CobarTerm 3}
    (hw : w ∈ cobar3Le n E) (hED : E < D) : cobar3DegProj n D w = 0 := by
  refine Submodule.span_induction (p := fun w _ => cobar3DegProj n D w = 0) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨p, q, r, a, b, c, hpqr, ha, hb, hc, rfl⟩
    rw [cobar3DegProj_tmul]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [Finset.mem_range] at ht
    by_cases hlt : r < D - t
    · have hc0 : augDegProj n (D - t) c = 0 := by
        apply Subtype.ext; ext d
        change MvPolynomial.coeff d (polyDegProj n (D - t) c.1) = 0
        rw [coeff_polyDegProj]
        split_ifs with hd
        · by_contra hne
          have hle := (mem_augDegLe.mp hc).2 d (MvPolynomial.mem_support_iff.mpr hne)
          omega
        · rfl
      rw [hc0, TensorProduct.tmul_zero]
    · have h2 : cobar2DegProj n t (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) = 0 :=
        cobar2DegProj_eq_zero_of_lt
          (Submodule.subset_span ⟨p, q, a, b, le_rfl, ha, hb, rfl⟩) (by omega)
      rw [h2, TensorProduct.zero_tmul]
  · exact LinearMap.map_zero _
  · intro x y _ _ hx hy; rw [LinearMap.map_add, hx, hy, add_zero]
  · intro c x _ hx; rw [LinearMap.map_smul, hx, smul_zero]

/-- Peel any `r ∈ cobar2Le n D` with `2^k ≤ D < 2^(k+1)` and `cobarDiff 2 r ∈ cobar3Le n (2^k)`
down to degree `≤ 2^k`, tracking only strict pairs `xiSuccPair n k b` (`b < k`) and terms
whose `cobarDiff 2` lands in `subCobar3 n`. -/
private lemma peel_to_pow2 {n k : ℕ} (hn1 : 1 ≤ n) (hn : AdamsQnInvariant n)
    (htrans : AdamsTransgressiveCocycles) :
    ∀ d : ℕ, 2 ^ k + d < 2 ^ (k + 1) →
      ∀ r ∈ cobar2Le n (2 ^ k + d), cobarDiff 2 r ∈ cobar3Le n (2 ^ k) →
        ∃ (r' : CobarTerm 2) (S : Finset ℕ),
          r' ∈ cobar2Le n (2 ^ k) ∧
          (∀ b ∈ S, b < k ∧ 2 ^ b ≤ d) ∧
          cobarDiff 2 (r + r' + ∑ b ∈ S, xiSuccPair n k b) ∈ subCobar3 n := by
  intro d
  induction d with
  | zero =>
    intro _ r hr _
    refine ⟨r, ∅, by simpa using hr, by simp, ?_⟩
    rw [Finset.sum_empty, add_zero, add_self_z2, LinearMap.map_zero]
    exact Submodule.zero_mem _
  | succ d ih =>
    intro hlt r hr hdiff
    have hD_pos : 1 ≤ 2 ^ k + (d + 1) := by omega
    have htop_gr : grDiff2 n (cobar2DegProj n (2 ^ k + (d + 1)) r) = 0 := by
      rw [← (cobarDiff2_mem_and_top hr).2]
      exact cobar3DegProj_eq_zero_of_lt hdiff (by omega)
    rcases kunneth_h2_normal_form hn1 hn hD_pos (cobar2DegProj_mem_cobar2Le hr)
        (cobar2DegProj_idem n _ r) htop_gr with
      ⟨u, sBA, sBB, hu_mem, hu_hom, hsBA_deg, hsBB_deg, hr_top⟩
    -- Build peeling terms for `sBA` (either `gCocycle (n+1)` or `xiSuccHB`) and `sBB` (either `fWitness` or `xiSuccPair n k b`)
    let peelBA : CobarTerm 2 := ∑ p ∈ sBA,
      if p.1 = p.2 + 1 then gCocycle (n + 1) p.2 else xiSuccHB n p.1 p.2
    let sBB_diag : Finset (ℕ × ℕ) := sBB.filter (fun p => p.1 = p.2)
    let sBB_strict : Finset (ℕ × ℕ) := sBB.filter (fun p => p.1 ≠ p.2)
    let peelBB_diag : CobarTerm 2 := ∑ p ∈ sBB_diag, fWitness n p.1
    let S_here : Finset ℕ := sBB_strict.image Prod.snd
    have hstrict_fst : ∀ p ∈ sBB_strict, p.1 = k ∧ p.2 < k := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rcases hsBB_deg p hp.1 with ⟨hle, hsum⟩
      have hlt_p : p.2 < p.1 := lt_of_le_of_ne hle (Ne.symm hp.2)
      have ha_le : p.1 ≤ k := by
        by_contra hgt
        push_neg at hgt
        have : 2 ^ (k + 1) ≤ 2 ^ p.1 := Nat.pow_le_pow_right (by omega) hgt
        have : 1 ≤ 2 ^ p.2 := Nat.one_le_two_pow
        omega
      have ha_ge : k ≤ p.1 := by
        by_contra hlt'
        push_neg at hlt'
        have h1 : 2 ^ p.1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ p.2 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hk_pos : 1 ≤ k := by omega
        have hpow : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
          have : k = (k - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ]
          ring
        omega
      have h1 : p.1 = k := le_antisymm ha_le ha_ge
      exact ⟨h1, h1 ▸ hlt_p⟩
    have hpeelBA_mem : peelBA ∈ cobar2Le n (2 ^ k + (d + 1)) := by
      refine Submodule.sum_mem _ fun p hp => ?_
      have hdeg := hsBA_deg p hp
      split_ifs with heq
      · have h := (gCocycle_succ_mem_and_top hn1 p.2).1
        rwa [← heq, hdeg] at h
      · have h := (xiSuccHB_mem_and_top hn1 p.1 p.2).1
        rwa [hdeg] at h
    have hpeelBA_top : cobar2DegProj n (2 ^ k + (d + 1)) peelBA =
        ∑ p ∈ sBA, xiSuccHB n p.1 p.2 := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hdeg := hsBA_deg p hp
      split_ifs with heq
      · have h := (gCocycle_succ_mem_and_top hn1 p.2).2
        rw [← hdeg, heq]; exact h
      · have h := (xiSuccHB_mem_and_top hn1 p.1 p.2).2
        rw [← hdeg]; exact h
    have hpeelBA_diff : cobarDiff 2 peelBA ∈ subCobar3 n := by
      rw [map_sum]
      refine Submodule.sum_mem _ fun p _ => ?_
      split_ifs with heq
      · rw [htrans.g_cocycle (n + 1) p.2]; exact Submodule.zero_mem _
      · rw [cobarDiff2_xiSuccHB]; exact htrans.gH_mem n p.1 p.2 hn1
    have hpeelBB_diag_mem : peelBB_diag ∈ cobar2Le n (2 ^ k + (d + 1)) := by
      refine Submodule.sum_mem _ fun p hp => ?_
      rw [Finset.mem_filter] at hp
      have hdeg := (hsBB_deg p hp.1).2
      have h2 : 2 ^ (p.1 + 1) = 2 ^ k + (d + 1) := by
        rw [pow_succ, ← hp.2] at *; omega
      have h := (fWitness_mem_and_top hn1 htrans p.1).1
      rwa [h2] at h
    have hpeelBB_diag_top : cobar2DegProj n (2 ^ k + (d + 1)) peelBB_diag =
        ∑ p ∈ sBB_diag, xiSuccPair n p.1 p.2 := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_filter] at hp
      have hdeg := (hsBB_deg p hp.1).2
      have h2 : 2 ^ (p.1 + 1) = 2 ^ k + (d + 1) := by
        rw [pow_succ, ← hp.2] at *; omega
      rw [← h2, (fWitness_mem_and_top hn1 htrans p.1).2, hp.2]
    have hpeelBB_diag_diff : cobarDiff 2 peelBB_diag ∈ subCobar3 n := by
      rw [map_sum]
      refine Submodule.sum_mem _ fun p _ => htrans.f_mem n p.1 hn1
    have hstrict_sum : ∑ b ∈ S_here, xiSuccPair n k b =
        ∑ p ∈ sBB_strict, xiSuccPair n p.1 p.2 := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [(hstrict_fst p hp).1]
      · intro p₁ hp₁ p₂ hp₂ heq
        ext
        · exact (hstrict_fst p₁ hp₁).1.trans (hstrict_fst p₂ hp₂).1.symm
        · exact heq
    have hstrict_mem : (∑ b ∈ S_here, xiSuccPair n k b) ∈ cobar2Le n (2 ^ k + (d + 1)) := by
      rw [hstrict_sum]
      refine Submodule.sum_mem _ fun p hp => ?_
      have hdeg := (hsBB_deg p (Finset.mem_filter.mp hp).1).2
      have h := xiSuccPair_mem n p.1 p.2
      rwa [hdeg] at h
    have hstrict_top : cobar2DegProj n (2 ^ k + (d + 1)) (∑ b ∈ S_here, xiSuccPair n k b) =
        ∑ p ∈ sBB_strict, xiSuccPair n p.1 p.2 := by
      rw [hstrict_sum, map_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [cobar2DegProj_xiSuccPair, if_pos (hsBB_deg p (Finset.mem_filter.mp hp).1).2]
    have hstrict_diff : cobarDiff 2 (∑ b ∈ S_here, xiSuccPair n k b) ∈ cobar3Le n (2 ^ k) := by
      rw [map_sum]
      refine Submodule.sum_mem _ fun b hb => ?_
      rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
      exact cobarDiff2_xiSuccPair_mem hn1 htrans (hstrict_fst p hp).2
    let r_next : CobarTerm 2 :=
      r + peelBA + peelBB_diag + (∑ b ∈ S_here, xiSuccPair n k b) + cobarDiff 1 u
    have hdu := cobarDiff1_mem_and_top hu_mem
    rw [hu_hom] at hdu
    have hr_next_le : r_next ∈ cobar2Le n (2 ^ k + (d + 1)) :=
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ hr hpeelBA_mem) hpeelBB_diag_mem) hstrict_mem) hdu.1
    have hr_next_top : cobar2DegProj n (2 ^ k + (d + 1)) r_next = 0 := by
      dsimp only [r_next]
      rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add,
        hpeelBA_top, hpeelBB_diag_top, hstrict_top, hdu.2, hr_top]
      have hsBB_split : (∑ p ∈ sBB, xiSuccPair n p.1 p.2) =
          (∑ p ∈ sBB_diag, xiSuccPair n p.1 p.2) + (∑ p ∈ sBB_strict, xiSuccPair n p.1 p.2) :=
        (Finset.sum_filter_add_sum_filter_not sBB (fun p : ℕ × ℕ => p.1 = p.2)
          (fun p => xiSuccPair n p.1 p.2)).symm
      rw [hsBB_split]
      have hrearr :
          (((∑ p ∈ sBA, xiSuccHB n p.1 p.2) +
            ((∑ p ∈ sBB_diag, xiSuccPair n p.1 p.2) + (∑ p ∈ sBB_strict, xiSuccPair n p.1 p.2)) +
            grDiff1 n u) + (∑ p ∈ sBA, xiSuccHB n p.1 p.2) +
            (∑ p ∈ sBB_diag, xiSuccPair n p.1 p.2) +
            (∑ p ∈ sBB_strict, xiSuccPair n p.1 p.2) + grDiff1 n u) =
          ((∑ p ∈ sBA, xiSuccHB n p.1 p.2) + (∑ p ∈ sBA, xiSuccHB n p.1 p.2)) +
          ((∑ p ∈ sBB_diag, xiSuccPair n p.1 p.2) + (∑ p ∈ sBB_diag, xiSuccPair n p.1 p.2)) +
          ((∑ p ∈ sBB_strict, xiSuccPair n p.1 p.2) + (∑ p ∈ sBB_strict, xiSuccPair n p.1 p.2)) +
          (grDiff1 n u + grDiff1 n u) := by abel
      rw [hrearr]
      simp only [add_self_z2, add_zero]
    have hr_next_mem : r_next ∈ cobar2Le n (2 ^ k + d) := by
      have hr_le' : r_next ∈ cobar2Le n ((2 ^ k + d) + 1) := by rwa [Nat.add_assoc]
      have hr_top' : cobar2DegProj n ((2 ^ k + d) + 1) r_next = 0 := by rwa [Nat.add_assoc]
      have hsub := sub_cobar2DegProj_mem_cobar2Le_pred (D := 2 ^ k + d) hr_le'
      rwa [hr_top', sub_zero] at hsub
    have hr_next_diff : cobarDiff 2 r_next ∈ cobar3Le n (2 ^ k) := by
      dsimp only [r_next]
      rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add,
        cobarDiff2_cobarDiff1_eq_zero, add_zero]
      have hsub_le : subCobar3 n ≤ cobar3Le n (2 ^ k) := by
        rw [← cobar3Le_zero_eq_subCobar3]; exact cobar3Le_mono (Nat.zero_le _)
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ hdiff (hsub_le hpeelBA_diff))
        (hsub_le hpeelBB_diag_diff)) hstrict_diff
    rcases ih (by omega) r_next hr_next_mem hr_next_diff with ⟨r', S', hr'_mem, hS'_lt, hdiff'⟩
    refine ⟨r', symmDiff S_here S', hr'_mem, ?_, ?_⟩
    · intro b hb
      rw [Finset.mem_symmDiff] at hb
      rcases hb with ⟨hb1, _⟩ | ⟨hb2, _⟩
      · rcases Finset.mem_image.mp hb1 with ⟨p, hp, rfl⟩
        have hst := hstrict_fst p hp
        have hdeg := (hsBB_deg p (Finset.mem_filter.mp hp).1).2
        rw [hst.1] at hdeg
        exact ⟨hst.2, by omega⟩
      · rcases hS'_lt b hb2 with ⟨hlt_b, hle_b⟩
        exact ⟨hlt_b, by omega⟩
    · rw [← sum_add_sum_z2]
      have heq : r + r' + ((∑ b ∈ S_here, xiSuccPair n k b) + (∑ b ∈ S', xiSuccPair n k b)) =
          (r_next + r' + ∑ b ∈ S', xiSuccPair n k b) + peelBA + peelBB_diag + cobarDiff 1 u := by
        dsimp only [r_next]
        have h1 : (r + peelBA + peelBB_diag + (∑ b ∈ S_here, xiSuccPair n k b) + cobarDiff 1 u +
            r' + ∑ b ∈ S', xiSuccPair n k b) + peelBA + peelBB_diag + cobarDiff 1 u =
            (r + r' + ((∑ b ∈ S_here, xiSuccPair n k b) + ∑ b ∈ S', xiSuccPair n k b)) +
            (peelBA + peelBA) + (peelBB_diag + peelBB_diag) + (cobarDiff 1 u + cobarDiff 1 u) := by
          abel
        rw [h1, add_self_z2, add_self_z2, add_self_z2, add_zero, add_zero, add_zero]
      rw [heq, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add,
        cobarDiff2_cobarDiff1_eq_zero, add_zero]
      exact Submodule.add_mem _ (Submodule.add_mem _ hdiff' hpeelBA_diff) hpeelBB_diag_diff

/-- No strict pair `(k, j)` with `j < k` can appear in the top-degree `kunneth_h2_normal_form`
of `r ∈ cobar2Le n D` when `cobarDiff 2 r ∈ subCobar3 n`. -/
private lemma no_strict_pair {n D : ℕ} (hn1 : 1 ≤ n) (hn : AdamsQnInvariant n)
    (htrans : AdamsTransgressiveCocycles) {r : CobarTerm 2}
    (hr : r ∈ cobar2Le n D) (hdiff : cobarDiff 2 r ∈ subCobar3 n)
    {u : CobarTerm 1} {sBA sBB : Finset (ℕ × ℕ)}
    (hu_mem : u ∈ cobar1Le n D) (hu_hom : cobar1DegProj n D u = u)
    (hsBA_deg : ∀ p ∈ sBA, 2 ^ p.1 = D)
    (hsBB_deg : ∀ p ∈ sBB, p.2 ≤ p.1 ∧ 2 ^ p.1 + 2 ^ p.2 = D)
    (hr_top : cobar2DegProj n D r =
      (∑ p ∈ sBA, xiSuccHB n p.1 p.2) + (∑ p ∈ sBB, xiSuccPair n p.1 p.2) + grDiff1 n u) :
    ∀ p ∈ sBB, p.1 = p.2 := by
  classical
  intro ⟨k, j⟩ hkj
  by_contra hne
  rcases hsBB_deg (k, j) hkj with ⟨hle, hsum⟩
  dsimp only at hle hsum
  have hjk : j < k := lt_of_le_of_ne hle (Ne.symm hne)
  -- Since `D = 2^k + 2^j` with `j < k`, `D` is NOT a power of 2, so `sBA = ∅` and `sBB = {(k, j)}`!
  have hD_lt : D < 2 ^ (k + 1) := by
    have : 2 ^ j < 2 ^ k := Nat.pow_lt_pow_right (by omega) hjk
    rw [pow_succ]; omega
  have hsBA_empty : sBA = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro p hp
    have hpow := hsBA_deg p hp
    have hlt_p : 2 ^ k < 2 ^ p.1 := by
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega
    have hk_lt : k < p.1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt_p
    have hge : 2 ^ (k + 1) ≤ 2 ^ p.1 := Nat.pow_le_pow_right (by omega) hk_lt
    omega
  have hsBB_eq : sBB = {(k, j)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro hab
      rcases hsBB_deg (a, b) hab with ⟨hab_le, hab_sum⟩
      dsimp only at hab_le hab_sum
      have hne_ab : a ≠ b := by
        intro heq; subst heq
        have h2 : 2 ^ (a + 1) = D := by rw [pow_succ]; omega
        have hlt_a : 2 ^ k < 2 ^ (a + 1) := by
          have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega
        have : k < a + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt_a
        have : 2 ^ (k + 1) ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by omega) this
        omega
      have hab_lt : b < a := lt_of_le_of_ne hab_le (Ne.symm hne_ab)
      have ha_le : a ≤ k := by
        by_contra hgt; push_neg at hgt
        have : 2 ^ (k + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hgt
        have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
        omega
      have ha_ge : k ≤ a := by
        by_contra hlt'; push_neg at hlt'
        have h1 : 2 ^ a ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ b ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hk1 : 1 ≤ k := by omega
        have hpow : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
          have : k = (k - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ]
          ring
        have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        omega
      have ha : a = k := le_antisymm ha_le ha_ge
      subst ha
      have hb_pow : 2 ^ b = 2 ^ j := by omega
      exact ⟨rfl, Nat.pow_right_injective (by omega : 1 < 2) hb_pow⟩
    · rintro ⟨rfl, rfl⟩; exact hkj
  -- Peel `xiSuccPair n k j` and `cobarDiff 1 u`, leaving `r₁ ∈ cobar2Le n (D - 1)`
  let r₁ : CobarTerm 2 := r + xiSuccPair n k j + cobarDiff 1 u
  have hdu := cobarDiff1_mem_and_top hu_mem
  rw [hu_hom] at hdu
  have hr₁_le : r₁ ∈ cobar2Le n D :=
    Submodule.add_mem _ (Submodule.add_mem _ hr (by rw [← hsum]; exact xiSuccPair_mem n k j)) hdu.1
  have hr₁_top : cobar2DegProj n D r₁ = 0 := by
    dsimp only [r₁]
    rw [LinearMap.map_add, LinearMap.map_add, hr_top, hsBA_empty, hsBB_eq,
      Finset.sum_empty, zero_add, Finset.sum_singleton, cobar2DegProj_xiSuccPair,
      if_pos hsum, hdu.2]
    have hrearr : (xiSuccPair n k j + grDiff1 n u) + xiSuccPair n k j + grDiff1 n u =
        (xiSuccPair n k j + xiSuccPair n k j) + (grDiff1 n u + grDiff1 n u) := by abel
    rw [hrearr, add_self_z2, add_self_z2, add_zero]
  have hd_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hr₁_mem : r₁ ∈ cobar2Le n (2 ^ k + (2 ^ j - 1)) := by
    have hD_eq : D = (2 ^ k + (2 ^ j - 1)) + 1 := by omega
    rw [hD_eq] at hr₁_le hr₁_top
    have hsub := sub_cobar2DegProj_mem_cobar2Le_pred hr₁_le
    rwa [hr₁_top, sub_zero] at hsub
  have hr₁_diff : cobarDiff 2 r₁ ∈ cobar3Le n (2 ^ k) := by
    dsimp only [r₁]
    rw [LinearMap.map_add, LinearMap.map_add, cobarDiff2_cobarDiff1_eq_zero, add_zero]
    have hsub_le : subCobar3 n ≤ cobar3Le n (2 ^ k) := by
      rw [← cobar3Le_zero_eq_subCobar3]; exact cobar3Le_mono (Nat.zero_le _)
    exact Submodule.add_mem _ (hsub_le hdiff) (cobarDiff2_xiSuccPair_mem hn1 htrans hjk)
  -- Peel `r₁` down to `≤ 2^k` via `peel_to_pow2`
  rcases peel_to_pow2 hn1 hn htrans (2 ^ j - 1) (by omega) r₁ hr₁_mem hr₁_diff with
    ⟨r', S', hr'_mem, hS'_lt, hdiff'⟩
  have hj_not_mem : j ∉ S' := fun hj_in => by
    have hle := (hS'_lt j hj_in).2
    omega
  let S_tot : Finset ℕ := insert j S'
  have hS_tot_lt : ∀ b ∈ S_tot, b < k := by
    intro b hb
    rw [Finset.mem_insert] at hb
    rcases hb with rfl | hb'
    · exact hjk
    · exact (hS'_lt b hb').1
  have hdiff_tot : cobarDiff 2 (r' + ∑ b ∈ S_tot, xiSuccPair n k b) ∈ subCobar3 n := by
    have hsum_ins : ∑ b ∈ S_tot, xiSuccPair n k b =
        xiSuccPair n k j + ∑ b ∈ S', xiSuccPair n k b := Finset.sum_insert hj_not_mem
    have heq : cobarDiff 2 (r' + ∑ b ∈ S_tot, xiSuccPair n k b) =
        cobarDiff 2 (r₁ + r' + ∑ b ∈ S', xiSuccPair n k b) + cobarDiff 2 r := by
      rw [hsum_ins]
      dsimp only [r₁]
      simp only [LinearMap.map_add]
      rw [cobarDiff2_cobarDiff1_eq_zero, add_zero]
      have hrearr :
          (cobarDiff 2 r + cobarDiff 2 (xiSuccPair n k j) + cobarDiff 2 r' +
            cobarDiff 2 (∑ b ∈ S', xiSuccPair n k b)) + cobarDiff 2 r =
          (cobarDiff 2 r' + (cobarDiff 2 (xiSuccPair n k j) +
            cobarDiff 2 (∑ b ∈ S', xiSuccPair n k b))) + (cobarDiff 2 r + cobarDiff 2 r) := by
        abel
      rw [hrearr, add_self_z2, add_zero]
    rw [heq]
    exact Submodule.add_mem _ hdiff' hdiff
  -- Apply `psiProj n k`: kills `subCobar3 n`, maps `cobarDiff 2 r'` to a coboundary, and maps `xiSuccPair n k b` to `gCocycle n b`!
  have hpsi0 : psiProj n k (cobarDiff 2 (r' + ∑ b ∈ S_tot, xiSuccPair n k b)) = 0 :=
    psiProj_eq_zero_of_mem_subCobar3 hdiff_tot
  rw [LinearMap.map_add, LinearMap.map_add, map_sum, map_sum] at hpsi0
  have hpsi_sum : ∑ b ∈ S_tot, psiProj n k (cobarDiff 2 (xiSuccPair n k b)) =
      ∑ b ∈ S_tot, gCocycle n b :=
    Finset.sum_congr rfl fun b hb => psiProj_cobarDiff2_xiSuccPair hn1 htrans (hS_tot_lt b hb)
  rw [hpsi_sum] at hpsi0
  have hsum_eq : ∑ b ∈ S_tot, gCocycle n b = psiProj n k (cobarDiff 2 r') := by
    have h1 := congrArg (· + psiProj n k (cobarDiff 2 r')) hpsi0
    dsimp only at h1
    rw [zero_add] at h1
    have hrearr : (psiProj n k (cobarDiff 2 r') + ∑ b ∈ S_tot, gCocycle n b) +
        psiProj n k (cobarDiff 2 r') =
        (∑ b ∈ S_tot, gCocycle n b) + (psiProj n k (cobarDiff 2 r') +
          psiProj n k (cobarDiff 2 r')) := by abel
    rw [hrearr, add_self_z2, add_zero] at h1
    exact h1
  have hmem_cb : (∑ x ∈ S_tot.image AdamsH2Idx.g, adamsH2Cocycle n x) ∈
      (cobarDiff 1) '' (subCobar1 n : Set (CobarTerm 1)) := by
    rw [Finset.sum_image (fun a _ b _ h => AdamsH2Idx.g.inj h)]
    change (∑ b ∈ S_tot, gCocycle n b) ∈ _
    rw [hsum_eq]
    exact psiProj_cobarDiff2_mem_coboundary hr'_mem
  have hne_img : (S_tot.image AdamsH2Idx.g).Nonempty :=
    ⟨AdamsH2Idx.g j, Finset.mem_image.mpr ⟨j, Finset.mem_insert_self j S', rfl⟩⟩
  exact hn.h2_indep (S_tot.image AdamsH2Idx.g) hne_img hmem_cb

/-- Main downward induction: peel any `r ∈ cobar2Le n D` with `cobarDiff 2 r ∈ subCobar3 n`
into `gCocycle (n + 1)`, `fWitness n`, `xiSuccHB n` (`j ≠ i + 1`), `cobarDiff 1 u`, and `r₀ ∈ subCobar2 n`. -/
private lemma peel_to_zero {n : ℕ} (hn1 : 1 ≤ n) (hn : AdamsQnInvariant n)
    (htrans : AdamsTransgressiveCocycles) :
    ∀ D : ℕ, ∀ r ∈ cobar2Le n D, cobarDiff 2 r ∈ subCobar3 n →
      ∃ (sG sF : Finset ℕ) (sGH : Finset (ℕ × ℕ)) (u : CobarTerm 1) (r₀ : CobarTerm 2),
        (∀ p ∈ sGH, p.1 ≠ p.2 + 1) ∧
        u ∈ subCobar1 (n + 1) ∧
        r₀ ∈ subCobar2 n ∧
        r = (∑ i ∈ sG, gCocycle (n + 1) i) +
            (∑ i ∈ sF, fWitness n i) +
            (∑ p ∈ sGH, xiSuccHB n p.1 p.2) +
            cobarDiff 1 u + r₀ := by
  intro D
  induction D with
  | zero =>
    intro r hr _
    rw [cobar2Le_zero_eq_subCobar2] at hr
    refine ⟨∅, ∅, ∅, 0, r, by simp, Submodule.zero_mem _, hr, ?_⟩
    simp [LinearMap.map_zero]
  | succ D ih =>
    intro r hr hdiff
    have htop_gr : grDiff2 n (cobar2DegProj n (D + 1) r) = 0 := by
      rw [← (cobarDiff2_mem_and_top hr).2]
      have hdiff0 : cobarDiff 2 r ∈ cobar3Le n 0 := by
        rw [cobar3Le_zero_eq_subCobar3]; exact hdiff
      exact cobar3DegProj_eq_zero_of_lt hdiff0 (Nat.succ_pos D)
    rcases kunneth_h2_normal_form hn1 hn (Nat.succ_pos D) (cobar2DegProj_mem_cobar2Le hr)
        (cobar2DegProj_idem n (D + 1) r) htop_gr with
      ⟨u, sBA, sBB, hu_mem, hu_hom, hsBA_deg, hsBB_deg, hr_top⟩
    have hdiag : ∀ p ∈ sBB, p.1 = p.2 :=
      no_strict_pair hn1 hn htrans hr hdiff hu_mem hu_hom hsBA_deg hsBB_deg hr_top
    let sBA_g : Finset (ℕ × ℕ) := sBA.filter (fun p => p.1 = p.2 + 1)
    let sBA_gh : Finset (ℕ × ℕ) := sBA.filter (fun p => p.1 ≠ p.2 + 1)
    let sG_here : Finset ℕ := sBA_g.image Prod.snd
    let sF_here : Finset ℕ := sBB.image Prod.fst
    have hG_sum : ∑ i ∈ sG_here, gCocycle (n + 1) i =
        ∑ p ∈ sBA_g, gCocycle (n + 1) p.2 := by
      rw [Finset.sum_image]
      intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter] at hp₁ hp₂
      ext
      · rw [hp₁.2, hp₂.2, heq]
      · exact heq
    have hF_sum : ∑ i ∈ sF_here, fWitness n i =
        ∑ p ∈ sBB, fWitness n p.1 := by
      rw [Finset.sum_image]
      intro p₁ hp₁ p₂ hp₂ heq
      ext
      · exact heq
      · rw [← hdiag p₁ hp₁, ← hdiag p₂ hp₂, heq]
    have hG_mem : (∑ i ∈ sG_here, gCocycle (n + 1) i) ∈ cobar2Le n (D + 1) := by
      rw [hG_sum]
      refine Submodule.sum_mem _ fun p hp => ?_
      rw [Finset.mem_filter] at hp
      have hdeg : 2 ^ p.1 = D + 1 := hsBA_deg p hp.1
      have h := (gCocycle_succ_mem_and_top hn1 p.2).1
      rwa [← hp.2, hdeg] at h
    have hG_top : cobar2DegProj n (D + 1) (∑ i ∈ sG_here, gCocycle (n + 1) i) =
        ∑ p ∈ sBA_g, xiSuccHB n p.1 p.2 := by
      rw [hG_sum, map_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_filter] at hp
      have hdeg : 2 ^ p.1 = D + 1 := hsBA_deg p hp.1
      rw [← hdeg, hp.2]
      exact (gCocycle_succ_mem_and_top hn1 p.2).2
    have hGH_mem : (∑ p ∈ sBA_gh, xiSuccHB n p.1 p.2) ∈ cobar2Le n (D + 1) := by
      refine Submodule.sum_mem _ fun p hp => ?_
      have hdeg : 2 ^ p.1 = D + 1 := hsBA_deg p (Finset.mem_filter.mp hp).1
      have h := (xiSuccHB_mem_and_top hn1 p.1 p.2).1
      rwa [hdeg] at h
    have hGH_top : cobar2DegProj n (D + 1) (∑ p ∈ sBA_gh, xiSuccHB n p.1 p.2) =
        ∑ p ∈ sBA_gh, xiSuccHB n p.1 p.2 := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hdeg : 2 ^ p.1 = D + 1 := hsBA_deg p (Finset.mem_filter.mp hp).1
      rw [← hdeg]
      exact (xiSuccHB_mem_and_top hn1 p.1 p.2).2
    have hF_mem : (∑ i ∈ sF_here, fWitness n i) ∈ cobar2Le n (D + 1) := by
      rw [hF_sum]
      refine Submodule.sum_mem _ fun p hp => ?_
      have hdeg := (hsBB_deg p hp).2
      have h2 : 2 ^ (p.1 + 1) = D + 1 := by
        rw [pow_succ, ← hdiag p hp] at *; omega
      have h := (fWitness_mem_and_top hn1 htrans p.1).1
      rwa [h2] at h
    have hF_top : cobar2DegProj n (D + 1) (∑ i ∈ sF_here, fWitness n i) =
        ∑ p ∈ sBB, xiSuccPair n p.1 p.2 := by
      rw [hF_sum, map_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hdeg := (hsBB_deg p hp).2
      have h2 : 2 ^ (p.1 + 1) = D + 1 := by
        rw [pow_succ, ← hdiag p hp] at *; omega
      rw [← h2, (fWitness_mem_and_top hn1 htrans p.1).2, hdiag p hp]
    let r_next : CobarTerm 2 :=
      r + (∑ i ∈ sG_here, gCocycle (n + 1) i) + (∑ i ∈ sF_here, fWitness n i) +
        (∑ p ∈ sBA_gh, xiSuccHB n p.1 p.2) + cobarDiff 1 u
    have hdu := cobarDiff1_mem_and_top hu_mem
    rw [hu_hom] at hdu
    have hr_next_le : r_next ∈ cobar2Le n (D + 1) :=
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ hr hG_mem) hF_mem) hGH_mem) hdu.1
    have hr_next_top : cobar2DegProj n (D + 1) r_next = 0 := by
      dsimp only [r_next]
      rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add,
        hG_top, hF_top, hGH_top, hdu.2, hr_top]
      have hsBA_split : (∑ p ∈ sBA, xiSuccHB n p.1 p.2) =
          (∑ p ∈ sBA_g, xiSuccHB n p.1 p.2) + (∑ p ∈ sBA_gh, xiSuccHB n p.1 p.2) :=
        (Finset.sum_filter_add_sum_filter_not sBA (fun p : ℕ × ℕ => p.1 = p.2 + 1)
          (fun p => xiSuccHB n p.1 p.2)).symm
      rw [hsBA_split]
      have hrearr :
          ((((∑ p ∈ sBA_g, xiSuccHB n p.1 p.2) + (∑ p ∈ sBA_gh, xiSuccHB n p.1 p.2)) +
            (∑ p ∈ sBB, xiSuccPair n p.1 p.2) + grDiff1 n u) +
            (∑ p ∈ sBA_g, xiSuccHB n p.1 p.2) +
            (∑ p ∈ sBB, xiSuccPair n p.1 p.2) +
            (∑ p ∈ sBA_gh, xiSuccHB n p.1 p.2) + grDiff1 n u) =
          ((∑ p ∈ sBA_g, xiSuccHB n p.1 p.2) + (∑ p ∈ sBA_g, xiSuccHB n p.1 p.2)) +
          ((∑ p ∈ sBA_gh, xiSuccHB n p.1 p.2) + (∑ p ∈ sBA_gh, xiSuccHB n p.1 p.2)) +
          ((∑ p ∈ sBB, xiSuccPair n p.1 p.2) + (∑ p ∈ sBB, xiSuccPair n p.1 p.2)) +
          (grDiff1 n u + grDiff1 n u) := by abel
      rw [hrearr]
      simp only [add_self_z2, add_zero]
    have hr_next_mem : r_next ∈ cobar2Le n D := by
      have hsub := sub_cobar2DegProj_mem_cobar2Le_pred hr_next_le
      rwa [hr_next_top, sub_zero] at hsub
    have hr_next_diff : cobarDiff 2 r_next ∈ subCobar3 n := by
      dsimp only [r_next]
      rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add,
        cobarDiff2_cobarDiff1_eq_zero, add_zero, map_sum, map_sum, map_sum]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hdiff ?_) ?_) ?_
      · refine Submodule.sum_mem _ fun i _ => ?_
        rw [htrans.g_cocycle (n + 1) i]; exact Submodule.zero_mem _
      · refine Submodule.sum_mem _ fun i _ => htrans.f_mem n i hn1
      · refine Submodule.sum_mem _ fun p _ => ?_
        rw [cobarDiff2_xiSuccHB]; exact htrans.gH_mem n p.1 p.2 hn1
    rcases ih r_next hr_next_mem hr_next_diff with
      ⟨sG', sF', sGH', u', r₀, hsGH'_ne, hu'_mem, hr₀_mem, hr_next_eq⟩
    refine ⟨symmDiff sG_here sG', symmDiff sF_here sF', symmDiff sBA_gh sGH',
      u + u', r₀, ?_, Submodule.add_mem _ (cobar1Le_le_subCobar1_succ n (D + 1) hu_mem) hu'_mem,
      hr₀_mem, ?_⟩
    · intro p hp
      rw [Finset.mem_symmDiff] at hp
      rcases hp with ⟨hp1, _⟩ | ⟨hp2, _⟩
      · exact (Finset.mem_filter.mp hp1).2
      · exact hsGH'_ne p hp2
    · rw [← sum_add_sum_z2, ← sum_add_sum_z2, ← sum_add_sum_z2, LinearMap.map_add]
      have hr_back : r = r_next + (∑ i ∈ sG_here, gCocycle (n + 1) i) +
          (∑ i ∈ sF_here, fWitness n i) + (∑ p ∈ sBA_gh, xiSuccHB n p.1 p.2) + cobarDiff 1 u := by
        dsimp only [r_next]
        have h1 :
            (r + (∑ i ∈ sG_here, gCocycle (n + 1) i) + (∑ i ∈ sF_here, fWitness n i) +
              (∑ p ∈ sBA_gh, xiSuccHB n p.1 p.2) + cobarDiff 1 u) +
            (∑ i ∈ sG_here, gCocycle (n + 1) i) + (∑ i ∈ sF_here, fWitness n i) +
            (∑ p ∈ sBA_gh, xiSuccHB n p.1 p.2) + cobarDiff 1 u =
            r + ((∑ i ∈ sG_here, gCocycle (n + 1) i) + (∑ i ∈ sG_here, gCocycle (n + 1) i)) +
            ((∑ i ∈ sF_here, fWitness n i) + (∑ i ∈ sF_here, fWitness n i)) +
            ((∑ p ∈ sBA_gh, xiSuccHB n p.1 p.2) + (∑ p ∈ sBA_gh, xiSuccHB n p.1 p.2)) +
            (cobarDiff 1 u + cobarDiff 1 u) := by abel
        rw [h1, add_self_z2, add_self_z2, add_self_z2, add_self_z2,
          add_zero, add_zero, add_zero, add_zero]
      rw [hr_back, hr_next_eq]
      abel

/-! ### Section 4: Main theorem `step_h2_span` -/

/-- **Inductive step for `H²` spanning of `Q_{n+1}`** (Adams 1960, Lemma 2.5.6(ii), p. 48). -/
theorem step_h2_span : AdamsStepH2Span := by
  classical
  intro n hn1 hn htrans _hrel z hz hdz
  rcases exists_cobar2Le_of_mem_subCobar2 hz with ⟨D, hzD⟩
  have hdz_sub : cobarDiff 2 z ∈ subCobar3 n := by
    rw [hdz]; exact Submodule.zero_mem _
  rcases peel_to_zero hn1 hn htrans D z hzD hdz_sub with
    ⟨sG, sF, sGH, u, r₀, hsGH_ne, hu_mem, hr₀_mem, hz_eq⟩
  -- Apply `cobarDiff 2` and use `hn.h3_indep` to force `sF = ∅` and `sGH = ∅`
  have hdiff_eq : (∑ i ∈ sF, fCocycle n i) + (∑ p ∈ sGH, gHCocycle n p.1 p.2) = cobarDiff 2 r₀ := by
    have h1 := congrArg (cobarDiff 2) hz_eq
    rw [hdz, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add,
      map_sum, map_sum, map_sum, cobarDiff2_cobarDiff1_eq_zero, add_zero] at h1
    have hG0 : ∑ i ∈ sG, cobarDiff 2 (gCocycle (n + 1) i) = 0 :=
      Finset.sum_eq_zero fun i _ => htrans.g_cocycle (n + 1) i
    have hGH_eq : ∑ p ∈ sGH, cobarDiff 2 (xiSuccHB n p.1 p.2) =
        ∑ p ∈ sGH, gHCocycle n p.1 p.2 :=
      Finset.sum_congr rfl fun p _ => cobarDiff2_xiSuccHB n p.1 p.2
    rw [hG0, zero_add, hGH_eq] at h1
    have h2 := congrArg (· + cobarDiff 2 r₀) h1
    dsimp only at h2
    rw [zero_add, add_assoc, add_self_z2, add_zero] at h2
    exact h2.symm
  let S₃_f : Finset AdamsH3Idx := sF.image AdamsH3Idx.f
  let S₃_gh : Finset AdamsH3Idx :=
    sGH.attach.image (fun p => AdamsH3Idx.gh p.1.1 p.1.2 (hsGH_ne p.1 p.2))
  have hdisj3 : Disjoint S₃_f S₃_gh := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨p, _, heq⟩
    cases heq
  have hS₃_sum : ∑ x ∈ S₃_f ∪ S₃_gh, adamsH3Cocycle n x = cobarDiff 2 r₀ := by
    rw [Finset.sum_union hdisj3, ← hdiff_eq]
    congr 1
    · rw [Finset.sum_image (fun a _ b _ h => AdamsH3Idx.f.inj h)]
      rfl
    · rw [Finset.sum_image]
      · exact Finset.sum_attach sGH (fun p => gHCocycle n p.1 p.2)
      · intro ⟨a, ha⟩ _ ⟨b, hb⟩ _ h
        injection h with h1 h2
        exact Subtype.ext (Prod.ext h1 h2)
  have hS₃_empty : S₃_f ∪ S₃_gh = ∅ := by
    by_contra hne
    exact hn.h3_indep (S₃_f ∪ S₃_gh) (Finset.nonempty_iff_ne_empty.mpr hne)
      ⟨r₀, hr₀_mem, hS₃_sum.symm⟩
  have hsF_empty : sF = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro i hi
    have hmem : AdamsH3Idx.f i ∈ S₃_f ∪ S₃_gh :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    rw [hS₃_empty] at hmem
    exact Finset.not_mem_empty _ hmem
  have hsGH_empty : sGH = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro p hp
    have hmem : AdamsH3Idx.gh p.1 p.2 (hsGH_ne p hp) ∈ S₃_f ∪ S₃_gh :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)
    rw [hS₃_empty] at hmem
    exact Finset.not_mem_empty _ hmem
  -- Hence `cobarDiff 2 r₀ = 0`, so apply `hn.h2_span` to `r₀`
  have hr₀_cocycle : cobarDiff 2 r₀ = 0 := by
    rw [← hdiff_eq, hsF_empty, hsGH_empty, Finset.sum_empty, Finset.sum_empty, add_zero]
  rcases hn.h2_span r₀ hr₀_mem hr₀_cocycle with ⟨s₀, u₀, hu₀_mem, hr₀_eq⟩
  -- Split `s₀` into `.g` terms (which become coboundaries in `subCobar1 (n + 1)`) and `.hh` terms
  let isG : AdamsH2Idx → Bool
    | .g _ => true
    | .hh _ _ _ _ => false
  let s₀_g : Finset AdamsH2Idx := s₀.filter (fun x => isG x = true)
  let s₀_hh : Finset AdamsH2Idx := s₀.filter (fun x => isG x = false)
  have hs₀_split : ∑ x ∈ s₀, adamsH2Cocycle n x =
      (∑ x ∈ s₀_g, adamsH2Cocycle n x) + (∑ x ∈ s₀_hh, adamsH2Cocycle n x) := by
    have h := (Finset.sum_filter_add_sum_filter_not s₀ (fun x => isG x = true)
      (fun x => adamsH2Cocycle n x)).symm
    rw [h]
    congr 1
    refine Finset.sum_congr (by ext x; simp [s₀_hh]) fun _ _ => rfl
  let gWitness : AdamsH2Idx → CobarTerm 1
    | .g i => ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n i : CobarTerm 1)
    | .hh _ _ _ _ => 0
  have hgWit_mem : (∑ x ∈ s₀_g, gWitness x) ∈ subCobar1 (n + 1) := by
    refine Submodule.sum_mem _ fun x _ => ?_
    cases x with
    | g i =>
      exact Submodule.subset_span ⟨xiSuccPowTwo n i,
        (mem_augDegLe.mp (xiSuccPowTwo_mem_augDegLe n i)).1, rfl⟩
    | hh _ _ _ _ => exact Submodule.zero_mem _
  have hgWit_diff : cobarDiff 1 (∑ x ∈ s₀_g, gWitness x) = ∑ x ∈ s₀_g, adamsH2Cocycle n x := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter] at hx
    cases x with
    | g i => rfl
    | hh _ _ _ _ => simp [isG] at hx
  have hhh_eq : ∑ x ∈ s₀_hh, adamsH2Cocycle n x = ∑ x ∈ s₀_hh, adamsH2Cocycle (n + 1) x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter] at hx
    cases x with
    | g _ => simp [isG] at hx
    | hh _ _ _ _ => rfl
  have hdisj_final : Disjoint (sG.image AdamsH2Idx.g) s₀_hh := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
    rw [Finset.mem_filter] at hx2
    simp [isG] at hx2
  have hu₀_succ : u₀ ∈ subCobar1 (n + 1) := by
    have hle : subCobar1 n ≤ subCobar1 (n + 1) := by
      rw [← cobar1Le_zero_eq_subCobar1]
      exact cobar1Le_le_subCobar1_succ n 0
    exact hle hu₀_mem
  refine ⟨(sG.image AdamsH2Idx.g) ∪ s₀_hh,
    u + (∑ x ∈ s₀_g, gWitness x) + u₀,
    Submodule.add_mem _ (Submodule.add_mem _ hu_mem hgWit_mem) hu₀_succ, ?_⟩
  rw [Finset.sum_union hdisj_final,
    Finset.sum_image (fun a _ b _ h => AdamsH2Idx.g.inj h),
    LinearMap.map_add, LinearMap.map_add, hgWit_diff, ← hhh_eq]
  rw [hz_eq, hsF_empty, hsGH_empty, Finset.sum_empty, Finset.sum_empty,
    add_zero, add_zero, hr₀_eq, hs₀_split]
  change (∑ i ∈ sG, gCocycle (n + 1) i) + cobarDiff 1 u +
      (((∑ x ∈ s₀_g, adamsH2Cocycle n x) + (∑ x ∈ s₀_hh, adamsH2Cocycle n x)) +
        cobarDiff 1 u₀) =
    ((∑ i ∈ sG, gCocycle (n + 1) i) + (∑ x ∈ s₀_hh, adamsH2Cocycle n x)) +
      (cobarDiff 1 u + (∑ x ∈ s₀_g, adamsH2Cocycle n x) + cobarDiff 1 u₀)
  abel

end HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H2Span

