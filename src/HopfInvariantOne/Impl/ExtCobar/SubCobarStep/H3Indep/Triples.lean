import HopfInvariantOne.Specs.SubCobarStepQn
import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep.Descent
import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep.NoGH

/-!
# Stage 3b (`E₂^{0,3}`): Triple-product independence in `H³(Q_{n+1})`

Given that all `.f i` terms and all surviving `.gh j i hne` terms (`2 ≤ n ∨ i ≠ j + 1`)
have been eliminated by Stages 1 and 2, this module finishes the proof of `AdamsStepH3Indep`
using `Descent.subCobar2_descent` and (for `n = 1`) the polynomial functional `phi3` on `Q₁`.
-/

open scoped TensorProduct

namespace HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep.Triples

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams
open HopfInvariantOne.Specs.SubCobarStepQn
open HopfInvariantOne.Specs.TripleIndex
open HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep.NoGH

private lemma add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by rw [one_smul]
    _ = ((1 : ZMod 2) + (1 : ZMod 2)) • x := (add_smul _ _ _).symm
    _ = (2 : ZMod 2) • x := by norm_num
    _ = 0 := by rw [h2, zero_smul]

private lemma zmod2_cancel6 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (a₁ a₂ a₃ a₄ a₅ a₆ : M) :
    (a₁ + a₂) + (a₃ + a₂ + a₅ + a₄) + (a₁ + a₃ + a₄ + a₆) = a₅ + a₆ := by
  have h1 := add_self_zmod2 a₁
  have h2 := add_self_zmod2 a₂
  have h3 := add_self_zmod2 a₃
  have h4 := add_self_zmod2 a₄
  calc (a₁ + a₂) + (a₃ + a₂ + a₅ + a₄) + (a₁ + a₃ + a₄ + a₆)
      = (a₁ + a₁) + (a₂ + a₂) + (a₃ + a₃) + (a₄ + a₄) + (a₅ + a₆) := by abel
    _ = a₅ + a₆ := by rw [h1, h2, h3, h4]; simp

/-! ### Polynomial functional `phi3` on `CobarTerm 3` vanishing on `cobarDiff 2 (subCobar2 1)` -/

private noncomputable def polyToH :
    Polynomial (ZMod 2) →ₗ[ZMod 2] MvPolynomial ℕ (ZMod 2) where
  toFun p :=
    ∑ m ∈ p.support,
      if m = 2 ^ m.log2 ∧ 1 ≤ m then
        (p.coeff m) • (MvPolynomial.X m.log2 : MvPolynomial ℕ (ZMod 2))
      else 0
  map_add' f g := by
    classical
    dsimp only
    have hsub : ∀ p : Polynomial (ZMod 2), ∀ S : Finset ℕ, p.support ⊆ S →
        (∑ m ∈ p.support,
          if m = 2 ^ m.log2 ∧ 1 ≤ m then
            (p.coeff m) • (MvPolynomial.X m.log2 : MvPolynomial ℕ (ZMod 2))
          else 0) =
        ∑ m ∈ S,
          if m = 2 ^ m.log2 ∧ 1 ≤ m then
            (p.coeff m) • (MvPolynomial.X m.log2 : MvPolynomial ℕ (ZMod 2))
          else 0 := by
      intro p S hS
      refine Finset.sum_subset hS ?_
      intro m _ hm
      have hc : p.coeff m = 0 := Polynomial.not_mem_support_iff.mp hm
      simp [hc]
    rw [hsub (f + g) (f.support ∪ g.support) Polynomial.support_add,
      hsub f (f.support ∪ g.support) Finset.subset_union_left,
      hsub g (f.support ∪ g.support) Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> simp [add_smul]
  map_smul' r f := by
    classical
    dsimp only
    simp only [RingHom.id_apply, Finset.smul_sum]
    have hsub : (r • f).support ⊆ f.support := Polynomial.support_smul r f
    rw [Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro m _
      split_ifs
      · rw [Polynomial.coeff_smul, smul_assoc]
      · rw [smul_zero]
    · intro m _ hm
      have hc : (r • f).coeff m = 0 := Polynomial.not_mem_support_iff.mp hm
      simp [hc]

private noncomputable def piH : milnorAugIdeal →ₗ[ZMod 2] MvPolynomial ℕ (ZMod 2) :=
  polyToH.comp ((projVar 1).toLinearMap.comp milnorAugIdeal.subtype)

private lemma projVar_one_xi_one : projVar 1 (xi 1) = Polynomial.X := by
  rw [xi_pos Nat.one_pos]
  dsimp only [projVar]
  rw [MvPolynomial.aeval_X]
  simp

private lemma piH_xiOnePowTwo (i : ℕ) :
    piH (xiOnePowTwo i) = MvPolynomial.X i := by
  simp only [piH, LinearMap.comp_apply, Submodule.coe_subtype, AlgHom.toLinearMap_apply,
    xiOnePowTwo, map_pow, projVar_one_xi_one, polyToH, LinearMap.coe_mk, AddHom.coe_mk]
  have hsupp : ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ i)).support = {2 ^ i} := by
    rw [← Polynomial.monomial_one_right_eq_X_pow]
    exact Polynomial.support_monomial (2 ^ i) (one_ne_zero : (1 : ZMod 2) ≠ 0)
  rw [hsupp, Finset.sum_singleton, Nat.log2_two_pow,
    if_pos ⟨rfl, Nat.one_le_two_pow⟩, Polynomial.coeff_X_pow_self, one_smul]

private noncomputable def mulPiH :
    TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal →ₗ[ZMod 2] MvPolynomial ℕ (ZMod 2) :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun u v => piH u * piH v)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp))

private lemma mulPiH_tmul (u v : milnorAugIdeal) :
    mulPiH (u ⊗ₜ[ZMod 2] v) = piH u * piH v := by
  dsimp only [mulPiH]
  erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]

private noncomputable def phi2 : CobarTerm 2 →ₗ[ZMod 2] MvPolynomial ℕ (ZMod 2) :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun u v => piH (TensorProduct.lid (ZMod 2) milnorAugIdeal u) * piH v)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp))

private noncomputable def phi3 : CobarTerm 3 →ₗ[ZMod 2] MvPolynomial ℕ (ZMod 2) :=
  TensorProduct.lift
    (LinearMap.mk₂ (ZMod 2) (fun u v => phi2 u * piH v)
      (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp))

private lemma phi2_tmul (a b : milnorAugIdeal) :
    phi2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) = piH a * piH b := by
  dsimp only [phi2]
  erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, TensorProduct.lid_tmul]
  rw [one_smul]

private lemma phi3_tmul (a b c : milnorAugIdeal) :
    phi3 ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c : CobarTerm 3) =
      piH a * piH b * piH c := by
  dsimp only [phi3]
  erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  rw [phi2_tmul]

private lemma augProj_one_eq_zero : augProj (1 : MilnorDual) = 0 := by
  apply Subtype.ext
  change (1 : MilnorDual) - algebraMap (ZMod 2) MilnorDual (milnorCounit 1) = 0
  rw [map_one, map_one, sub_self]

private lemma augProj_subtype_eq (a : milnorAugIdeal) : augProj a.1 = a := by
  apply Subtype.ext
  change a.1 - algebraMap (ZMod 2) MilnorDual (milnorCounit a.1) = a.1
  rw [show milnorCounit a.1 = 0 from a.2, map_zero, sub_zero]

private lemma mul_piH_milnorBarComul_xi1_pow (m : ℕ) :
    mulPiH (milnorBarComul (augProj (xi 1 ^ m))) = 0 := by
  have hcomul1 : milnorComul (xi 1) = xi 1 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] xi 1 := by
    rw [xi_pos Nat.one_pos, milnorComul, MvPolynomial.aeval_X]
    simp only [PNat.mk_coe, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    simp [xi_zero, xi_pos Nat.one_pos]
  have hbar : milnorBarComul (augProj (xi 1 ^ m)) =
      ∑ k ∈ Finset.Ico 1 m,
        (Nat.choose m k : ZMod 2) •
          (augProj (xi 1 ^ k) ⊗ₜ[ZMod 2] augProj (xi 1 ^ (m - k))) := by
    have hdef : milnorBarComul (augProj (xi 1 ^ m)) =
        (TensorProduct.map augProj augProj) (milnorComul (augProj (xi 1 ^ m)).1) := rfl
    rw [hdef]
    by_cases hm0 : m = 0
    · subst hm0; simp [augProj_one_eq_zero]
    · have hc0 : milnorCounit (xi 1 ^ m) = 0 := by
        rw [map_pow, xi_pos Nat.one_pos, milnorCounit, MvPolynomial.aeval_X]
        exact zero_pow hm0
      have hval : (augProj (xi 1 ^ m)).1 = xi 1 ^ m := by
        change xi 1 ^ m - algebraMap (ZMod 2) MilnorDual (milnorCounit (xi 1 ^ m)) = xi 1 ^ m
        rw [hc0, map_zero, sub_zero]
      rw [hval, map_pow, hcomul1]
      have hcomm : Commute (xi 1 ⊗ₜ[ZMod 2] (1 : MilnorDual)) ((1 : MilnorDual) ⊗ₜ[ZMod 2] xi 1) := by
        simp only [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hcomm.add_pow, map_sum]
      have hsplit : Finset.range (m + 1) = insert 0 (insert m (Finset.Ico 1 m)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      have h0 : (TensorProduct.map augProj augProj)
          ((xi 1 ⊗ₜ[ZMod 2] (1 : MilnorDual)) ^ 0 * ((1 : MilnorDual) ⊗ₜ[ZMod 2] xi 1) ^ (m - 0) *
            ↑(m.choose 0)) = 0 := by
        rw [pow_zero, one_mul, Algebra.TensorProduct.tmul_pow, one_pow, Nat.choose_zero_right,
          Nat.cast_one, mul_one, TensorProduct.map_tmul, augProj_one_eq_zero,
          TensorProduct.zero_tmul]
      have hm : (TensorProduct.map augProj augProj)
          ((xi 1 ⊗ₜ[ZMod 2] (1 : MilnorDual)) ^ m * ((1 : MilnorDual) ⊗ₜ[ZMod 2] xi 1) ^ (m - m) *
            ↑(m.choose m)) = 0 := by
        rw [Nat.sub_self, pow_zero, mul_one, Algebra.TensorProduct.tmul_pow, one_pow,
          Nat.choose_self, Nat.cast_one, mul_one, TensorProduct.map_tmul, augProj_one_eq_zero,
          TensorProduct.tmul_zero]
      rw [h0, hm, zero_add, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
        one_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod 2), map_smul, TensorProduct.map_tmul]
  rw [hbar, map_sum]
  let f : ℕ → MvPolynomial ℕ (ZMod 2) := fun k =>
    (Nat.choose m k : ZMod 2) • (piH (augProj (xi 1 ^ k)) * piH (augProj (xi 1 ^ (m - k))))
  have hsum_eq : (∑ k ∈ Finset.Ico 1 m,
      mulPiH ((Nat.choose m k : ZMod 2) •
        (augProj (xi 1 ^ k) ⊗ₜ[ZMod 2] augProj (xi 1 ^ (m - k))))) =
      ∑ k ∈ Finset.Ico 1 m, f k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, mulPiH_tmul]
  rw [hsum_eq]
  have hsym : ∀ k ∈ Finset.Ico 1 m, f k = f (m - k) := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    dsimp only [f]
    rw [Nat.choose_symm (by omega), show m - (m - k) = k by omega, mul_comm]
  have hmid : ∀ k ∈ Finset.Ico 1 m, k = m - k → f k = 0 := by
    intro k hk hkeq
    simp only [Finset.mem_Ico] at hk
    dsimp only [f]
    have hm2k : m = 2 * k := by omega
    have h2k : Nat.choose (2 * k) k = 2 * Nat.choose (2 * k - 1) (k - 1) := by
      have h := Nat.succ_mul_choose_eq (2 * k - 1) (k - 1)
      simp only [Nat.succ_eq_add_one] at h
      rw [show 2 * k - 1 + 1 = 2 * k by omega, show k - 1 + 1 = k by omega] at h
      have hmul : k * Nat.choose (2 * k) k = k * (2 * Nat.choose (2 * k - 1) (k - 1)) := by
        linarith
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    rw [hm2k, h2k, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul, zero_smul]
  let sLt := (Finset.Ico 1 m).filter (fun k => k < m - k)
  let sEq := (Finset.Ico 1 m).filter (fun k => k = m - k)
  let sGt := (Finset.Ico 1 m).filter (fun k => m - k < k)
  have hpart : Finset.Ico 1 m = (sLt ∪ sEq) ∪ sGt := by
    ext k; simp only [sLt, sEq, sGt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hk
      rcases lt_trichotomy k (m - k) with h | h | h
      · exact Or.inl (Or.inl ⟨hk, h⟩)
      · exact Or.inl (Or.inr ⟨hk, h⟩)
      · exact Or.inr ⟨hk, h⟩
    · rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk
  have hd1 : Disjoint sLt sEq := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [sLt, sEq, Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint (sLt ∪ sEq) sGt := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [sLt, sEq, sGt, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
  have hEq0 : ∑ k ∈ sEq, f k = 0 :=
    Finset.sum_eq_zero (fun k hk => hmid k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2)
  have hGtEq : ∑ k ∈ sGt, f k = ∑ k ∈ sLt, f k := by
    refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [sGt, sLt, Finset.mem_filter, Finset.mem_Ico] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      simp only [sGt, Finset.mem_filter, Finset.mem_Ico] at hk₁ hk₂; omega
    · intro k hk
      simp only [sGt, sLt, Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      exact ⟨m - k, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · intro k hk; exact hsym k (Finset.mem_filter.mp hk).1
  rw [hEq0, add_zero, hGtEq, add_self_zmod2]

private lemma mul_piH_milnorBarComul_eq_zero {a : milnorAugIdeal} (ha : a.1 ∈ milnorSubalg 1) :
    mulPiH (milnorBarComul a) = 0 := by
  have ha_eq : a = ∑ t ∈ a.1.support, MvPolynomial.coeff t a.1 • augProj (xi 1 ^ (t 1)) := by
    conv_lhs => rw [← augProj_subtype_eq a, MvPolynomial.as_sum a.1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    conv_lhs => rw [← mul_one (MvPolynomial.coeff t a.1), ← smul_eq_mul, ← MvPolynomial.smul_monomial, map_smul]
    congr 2
    have hts : t = Finsupp.single 1 (t 1) := by
      ext k
      by_cases hk : k = 1
      · subst hk; simp
      · have hgt : 1 < (k : ℕ) := by
          have : 0 < (k : ℕ) := k.pos
          have : (k : ℕ) ≠ 1 := fun h => hk (Subtype.ext h)
          omega
        have hk0 : t k = 0 := by
          have hmem : ∀ s ∈ a.1.support, ∀ j : ℕ+, 1 < (j : ℕ) → s j = 0 := by
            rw [milnorSubalg] at ha
            refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
            · rintro _ ⟨j, hj1, hj2, rfl⟩ s hs l hl
              have hjpos : 0 < j := by omega
              rw [xi_pos hjpos, MvPolynomial.support_X, Finset.mem_singleton] at hs
              subst hs
              have hne : (⟨j, hjpos⟩ : ℕ+) ≠ l := by intro h; subst h; simp at hl; omega
              exact Finsupp.single_eq_of_ne hne
            · intro r s hs l _
              by_contra hne
              have hs0 : s ≠ 0 := fun h => by subst h; exact hne rfl
              exact (MvPolynomial.mem_support_iff.mp hs) (by
                change MvPolynomial.coeff s (MvPolynomial.C r) = 0
                rw [MvPolynomial.coeff_C, if_neg (Ne.symm hs0)])
            · intro x y _ _ ix iy s hs l hl
              rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
              · exact ix s h l hl
              · exact iy s h l hl
            · intro x y _ _ ix iy s hs l hl
              rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs) with ⟨t₁, h1, t₂, h2, rfl⟩
              simp [ix t₁ h1 l hl, iy t₂ h2 l hl]
          exact hmem t ht k hgt
        simp [hk0, Finsupp.single_eq_of_ne (Ne.symm hk)]
    rw [xi_pos Nat.one_pos, MvPolynomial.X_pow_eq_monomial,
      show (⟨1, Nat.one_pos⟩ : ℕ+) = 1 from rfl, ← hts]
  rw [ha_eq, map_sum, map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [map_smul, map_smul, mul_piH_milnorBarComul_xi1_pow, smul_zero]

private lemma phi2_cobarDiff1 {u : CobarTerm 1} (hu : u ∈ subCobar1 1) :
    phi2 (cobarDiff 1 u) = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩
    change phi2 (((0 : CobarTerm 1) ⊗ₜ[ZMod 2] a : CobarTerm 2) +
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm 2)) = 0
    rw [TensorProduct.zero_tmul, zero_add]
    have hlink : ∀ t : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal,
        phi2 ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          ((1 : ZMod 2) ⊗ₜ[ZMod 2] t)) = mulPiH t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => rw [TensorProduct.tmul_zero, LinearEquiv.map_zero, map_zero, map_zero]
      | tmul b c => rw [TensorProduct.assoc_symm_tmul, phi2_tmul, mulPiH_tmul]
      | add t₁ t₂ ih₁ ih₂ =>
        rw [TensorProduct.tmul_add, LinearEquiv.map_add, map_add, map_add, ih₁, ih₂]
    rw [hlink]
    exact mul_piH_milnorBarComul_eq_zero ha
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add, map_add, ihx, ihy, add_zero]
  | smul r x _ ihx => rw [map_smul, map_smul, ihx, smul_zero]

private lemma phi3_cobarDiff2 {z : CobarTerm 2} (hz : z ∈ subCobar2 1) :
    phi3 (cobarDiff 2 z) = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨a, b, ha, hb, rfl⟩
    change phi3
      (((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1)) ⊗ₜ[ZMod 2] b : CobarTerm 3) +
        ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
          (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] milnorBarComul b) : CobarTerm 3)) = 0
    rw [map_add]
    have h1 : phi3 ((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1)) ⊗ₜ[ZMod 2] b) = 0 := by
      have hl : phi3 ((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1)) ⊗ₜ[ZMod 2] b) =
          phi2 (cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1)) * piH b := by
        dsimp only [phi3]
        erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      rw [hl, phi2_cobarDiff1 (Submodule.subset_span ⟨a, ha, rfl⟩), zero_mul]
    have h2 : phi3
        ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
          (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] milnorBarComul b)) = 0 := by
      have hlink : ∀ t : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal,
          phi3 ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
            (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] t)) = piH a * mulPiH t := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => rw [TensorProduct.tmul_zero, LinearEquiv.map_zero, map_zero, map_zero, mul_zero]
        | tmul c d => rw [TensorProduct.assoc_symm_tmul, phi3_tmul, mulPiH_tmul, mul_assoc]
        | add t₁ t₂ ih₁ ih₂ =>
          rw [TensorProduct.tmul_add, LinearEquiv.map_add, map_add, map_add, mul_add, ih₁, ih₂]
      rw [hlink, mul_piH_milnorBarComul_eq_zero hb, mul_zero]
    rw [h1, h2, add_zero]
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add, map_add, ihx, ihy, add_zero]
  | smul r x _ ihx => rw [map_smul, map_smul, ihx, smul_zero]

/-! ### Explicit evaluation of `phi3` on `Q₁` cocycles -/

private lemma add_pow_two_pow_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (x y : R) (k : ℕ) : (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, pow_mul, pow_mul]
    have h2 : (2 : R) = 0 := by
      have : (2 : R) = algebraMap (ZMod 2) R 2 := by rw [map_ofNat]
      rw [this, show (2 : ZMod 2) = 0 by decide, map_zero]
    calc (x ^ (2 ^ k) + y ^ (2 ^ k)) ^ 2
        = (x ^ (2 ^ k)) ^ 2 + (y ^ (2 ^ k)) ^ 2 + 2 * (x ^ (2 ^ k) * y ^ (2 ^ k)) := by ring
      _ = (x ^ (2 ^ k)) ^ 2 + (y ^ (2 ^ k)) ^ 2 := by rw [h2, zero_mul, add_zero]

private lemma milnorComul_xi1PowTwo (k : ℕ) :
    milnorComul (xiOnePowTwo k).1 =
      (xiOnePowTwo k).1 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xiOnePowTwo k).1 := by
  change milnorComul (xi 1 ^ (2 ^ k)) = _
  rw [map_pow]
  have hxi1 : milnorComul (xi 1) = xi 1 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] xi 1 := by
    rw [xi_pos Nat.one_pos, milnorComul, MvPolynomial.aeval_X]
    simp only [PNat.mk_coe, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    simp [xi_zero, xi_pos Nat.one_pos]
  rw [hxi1, add_pow_two_pow_zmod2, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, one_pow]
  rfl

private lemma milnorBarComul_xi1PowTwo (k : ℕ) :
    milnorBarComul (xiOnePowTwo k) = 0 := by
  change (TensorProduct.map augProj augProj) (milnorComul (xiOnePowTwo k).1) = 0
  rw [milnorComul_xi1PowTwo, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
    augProj_one_eq_zero, TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]

private lemma milnorComul_xi2PowTwo (i : ℕ) :
    milnorComul (xiSuccPowTwo 1 i).1 =
      (xiSuccPowTwo 1 i).1 ⊗ₜ[ZMod 2] 1 +
      (xiOnePowTwo (i + 1)).1 ⊗ₜ[ZMod 2] (xiOnePowTwo i).1 +
      1 ⊗ₜ[ZMod 2] (xiSuccPowTwo 1 i).1 := by
  change milnorComul (xi 2 ^ (2 ^ i)) = _
  rw [map_pow]
  have hxi2_eq : xi 2 = MvPolynomial.X (⟨2, by omega⟩ : ℕ+) := xi_pos (by omega)
  have hxi2 : milnorComul (xi 2) =
      xi 2 ⊗ₜ[ZMod 2] 1 + (xi 1 ^ 2) ⊗ₜ[ZMod 2] xi 1 + 1 ⊗ₜ[ZMod 2] xi 2 := by
    rw [hxi2_eq]
    simp only [milnorComul, MvPolynomial.aeval_X, PNat.mk_coe, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    simp [xi_zero, hxi2_eq]
  rw [hxi2, add_pow_two_pow_zmod2, add_pow_two_pow_zmod2,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, one_pow, ← pow_mul]
  have hexp : 2 * 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ, mul_comm]
  rw [hexp]; rfl

private lemma milnorBarComul_xi2PowTwo (i : ℕ) :
    milnorBarComul (xiSuccPowTwo 1 i) = xiOnePowTwo (i + 1) ⊗ₜ[ZMod 2] xiOnePowTwo i := by
  change (TensorProduct.map augProj augProj) (milnorComul (xiSuccPowTwo 1 i).1) = _
  rw [milnorComul_xi2PowTwo, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
    TensorProduct.map_tmul, augProj_one_eq_zero]
  simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add, add_zero]
  congr 1
  · exact augProj_subtype_eq (xiOnePowTwo (i + 1))
  · exact augProj_subtype_eq (xiOnePowTwo i)

private lemma gCocycle_one_eq (i : ℕ) : gCocycle 1 i = hPairCocycle i (i + 1) := by
  rw [gCocycle, hPairCocycle]
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiSuccPowTwo 1 i : CobarTerm 2) +
    ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiSuccPowTwo 1 i)) : CobarTerm 2) = _
  rw [TensorProduct.zero_tmul, zero_add, milnorBarComul_xi2PowTwo, TensorProduct.assoc_symm_tmul]

private lemma augMul_eq_augProj_mul (a b : milnorAugIdeal) :
    augMul a b = augProj (a.1 * b.1) := (augProj_subtype_eq (augMul a b)).symm

private lemma milnorBarComul_augMul_xi2PowTwo (i k : ℕ) :
    milnorBarComul (augMul (xiOnePowTwo k) (xiSuccPowTwo 1 i)) =
      xiOnePowTwo k ⊗ₜ[ZMod 2] xiSuccPowTwo 1 i +
      xiSuccPowTwo 1 i ⊗ₜ[ZMod 2] xiOnePowTwo k +
      augMul (xiOnePowTwo k) (xiOnePowTwo (i + 1)) ⊗ₜ[ZMod 2] xiOnePowTwo i +
      xiOnePowTwo (i + 1) ⊗ₜ[ZMod 2] augMul (xiOnePowTwo k) (xiOnePowTwo i) := by
  change (TensorProduct.map augProj augProj)
    (milnorComul ((xiOnePowTwo k).1 * (xiSuccPowTwo 1 i).1)) = _
  rw [map_mul, milnorComul_xi1PowTwo, milnorComul_xi2PowTwo]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, map_add,
    TensorProduct.map_tmul, augProj_one_eq_zero, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
    zero_add, add_zero]
  rw [augProj_subtype_eq, augProj_subtype_eq, augProj_subtype_eq, augProj_subtype_eq,
    ← augMul_eq_augProj_mul, ← augMul_eq_augProj_mul]
  abel

private lemma fCocycle_one_eq (i : ℕ) :
    fCocycle 1 i = hTripleCocycle i i (i + 2) + hTripleCocycle (i + 1) (i + 1) (i + 1) := by
  rw [fCocycle, fWitness, map_add]
  set x2 := xiSuccPowTwo 1 i
  set y0 := xiOnePowTwo i
  set y1 := xiOnePowTwo (i + 1)
  set y2 := xiOnePowTwo (i + 2)
  have hmul_y0_y0 : augMul y0 y0 = y1 := by
    apply Subtype.ext
    change xi 1 ^ (2 ^ i) * xi 1 ^ (2 ^ i) = xi 1 ^ (2 ^ (i + 1))
    rw [← pow_add, show 2 ^ i + 2 ^ i = 2 ^ (i + 1) by rw [pow_succ]; omega]
  have hmul_y1_y1 : augMul y1 y1 = y2 := by
    apply Subtype.ext
    change xi 1 ^ (2 ^ (i + 1)) * xi 1 ^ (2 ^ (i + 1)) = xi 1 ^ (2 ^ (i + 2))
    rw [← pow_add, show 2 ^ (i + 1) + 2 ^ (i + 1) = 2 ^ (i + 2) by ring]
  have hmul_comm : augMul y0 y1 = augMul y1 y0 := by
    apply Subtype.ext; exact mul_comm y0.1 y1.1
  have hbar_x2 : milnorBarComul x2 = y1 ⊗ₜ[ZMod 2] y0 := milnorBarComul_xi2PowTwo i
  have hbar_mul : ∀ k : ℕ, milnorBarComul (augMul (xiOnePowTwo k) x2) =
      xiOnePowTwo k ⊗ₜ[ZMod 2] x2 + x2 ⊗ₜ[ZMod 2] xiOnePowTwo k +
      augMul (xiOnePowTwo k) y1 ⊗ₜ[ZMod 2] y0 + y1 ⊗ₜ[ZMod 2] augMul (xiOnePowTwo k) y0 :=
    fun k => milnorBarComul_augMul_xi2PowTwo i k
  have hcup_eq : cobarCup1Right x2 (gCocycle 1 i) =
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] augMul y1 x2) ⊗ₜ[ZMod 2] y0 : CobarTerm 2) +
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] y1) ⊗ₜ[ZMod 2] augMul y0 x2 : CobarTerm 2) := by
    rw [gCocycle_one_eq, hPairCocycle, cobarCup1Right]
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.flip_apply]
    rfl
  rw [cobarCup1_21, TensorProduct.lid_tmul, one_smul, hcup_eq, map_add]
  have hd1_x2 : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] x2 : CobarTerm 1) =
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] y1) ⊗ₜ[ZMod 2] y0 : CobarTerm 2) := by
    change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] x2 : CobarTerm 2) +
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul x2) : CobarTerm 2) = _
    rw [TensorProduct.zero_tmul, zero_add, hbar_x2, TensorProduct.assoc_symm_tmul]
  have hd1_y1 : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] y1 : CobarTerm 1) = 0 := by
    change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] y1 : CobarTerm 2) +
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul y1) : CobarTerm 2) = 0
    rw [TensorProduct.zero_tmul, zero_add, milnorBarComul_xi1PowTwo, TensorProduct.tmul_zero,
      LinearEquiv.map_zero]
  have hd1_y1x2 : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] augMul y1 x2 : CobarTerm 1) =
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] y1) ⊗ₜ[ZMod 2] x2 : CobarTerm 2) +
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] x2) ⊗ₜ[ZMod 2] y1 : CobarTerm 2) +
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] y2) ⊗ₜ[ZMod 2] y0 : CobarTerm 2) +
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] y1) ⊗ₜ[ZMod 2] augMul y1 y0 : CobarTerm 2) := by
    change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] augMul y1 x2 : CobarTerm 2) +
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (augMul y1 x2)) : CobarTerm 2) = _
    rw [TensorProduct.zero_tmul, zero_add, hbar_mul (i + 1), hmul_y1_y1]
    rw [TensorProduct.tmul_add, TensorProduct.tmul_add, TensorProduct.tmul_add,
      LinearEquiv.map_add, LinearEquiv.map_add, LinearEquiv.map_add,
      TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul,
      TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul]
  let T (a b c : milnorAugIdeal) : CobarTerm 3 :=
    ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c : CobarTerm 3)
  have ht1 : cobarDiff 2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] x2) ⊗ₜ[ZMod 2] x2 : CobarTerm 2) =
      T y1 y0 x2 + T x2 y1 y0 := by
    change ((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] x2 : CobarTerm 1)) ⊗ₜ[ZMod 2] x2 : CobarTerm 3) +
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] x2) ⊗ₜ[ZMod 2] milnorBarComul x2) : CobarTerm 3) = _
    rw [hd1_x2, hbar_x2, TensorProduct.assoc_symm_tmul]
  have ht2 : cobarDiff 2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] augMul y1 x2) ⊗ₜ[ZMod 2] y0 : CobarTerm 2) =
      T y1 x2 y0 + T x2 y1 y0 + T y2 y0 y0 + T y1 (augMul y1 y0) y0 := by
    change ((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] augMul y1 x2 : CobarTerm 1)) ⊗ₜ[ZMod 2] y0 : CobarTerm 3) +
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] augMul y1 x2) ⊗ₜ[ZMod 2] milnorBarComul y0) : CobarTerm 3) = _
    rw [hd1_y1x2, milnorBarComul_xi1PowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero,
      add_zero, TensorProduct.add_tmul, TensorProduct.add_tmul, TensorProduct.add_tmul]
  have ht3 : cobarDiff 2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] y1) ⊗ₜ[ZMod 2] augMul y0 x2 : CobarTerm 2) =
      T y1 y0 x2 + T y1 x2 y0 + T y1 (augMul y1 y0) y0 + T y1 y1 y1 := by
    let u1 : CobarTerm 1 := (1 : ZMod 2) ⊗ₜ[ZMod 2] y1
    change ((cobarDiff 1 u1) ⊗ₜ[ZMod 2] augMul y0 x2 : CobarTerm 3) +
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (u1 ⊗ₜ[ZMod 2] milnorBarComul (augMul y0 x2)) : CobarTerm 3) = _
    rw [hd1_y1, TensorProduct.zero_tmul, zero_add, hbar_mul i, hmul_comm, hmul_y0_y0]
    rw [TensorProduct.tmul_add, TensorProduct.tmul_add, TensorProduct.tmul_add,
      LinearEquiv.map_add, LinearEquiv.map_add, LinearEquiv.map_add,
      TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul,
      TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul]
  rw [ht1, ht2, ht3]
  exact zmod2_cancel6 (T y1 y0 x2) (T x2 y1 y0) (T y1 x2 y0) (T y1 (augMul y1 y0) y0)
    (T y2 y0 y0) (T y1 y1 y1)

private noncomputable def mon3 (a b c : ℕ) : ℕ →₀ ℕ :=
  Finsupp.single c 1 + Finsupp.single b 1 + Finsupp.single a 1

private lemma phi3_hTripleCocycle (a b c : ℕ) :
    phi3 (hTripleCocycle a b c) = MvPolynomial.monomial (mon3 a b c) 1 := by
  rw [hTripleCocycle, phi3_tmul, piH_xiOnePowTwo, piH_xiOnePowTwo, piH_xiOnePowTwo]
  simp [mon3, MvPolynomial.X, MvPolynomial.monomial_mul]

private lemma phi3_gHCocycle (j i : ℕ) :
    phi3 (gHCocycle 1 j i) = MvPolynomial.monomial (mon3 i j (j + 1)) 1 := by
  have h : gHCocycle 1 j i = hTripleCocycle i j (j + 1) := by
    dsimp only [gHCocycle, hTripleCocycle, cobarMul]
    rw [gCocycle_one_eq, hPairCocycle]
    erw [TensorProduct.map_tmul]
    simp
  rw [h, phi3_hTripleCocycle]

private lemma phi3_fCocycle (i : ℕ) :
    phi3 (fCocycle 1 i) =
      MvPolynomial.monomial (mon3 i i (i + 2)) 1 +
      MvPolynomial.monomial (mon3 (i + 1) (i + 1) (i + 1)) 1 := by
  rw [fCocycle_one_eq, map_add, phi3_hTripleCocycle, phi3_hTripleCocycle]

private lemma mon3_eval (a b c k : ℕ) :
    mon3 a b c k = (if c = k then 1 else 0) + (if b = k then 1 else 0) + (if a = k then 1 else 0) := by
  simp [mon3, Finsupp.single_apply]

private lemma mon3_pos_iff (a b c k : ℕ) :
    0 < mon3 a b c k ↔ k = a ∨ k = b ∨ k = c := by
  rw [mon3_eval]
  by_cases hc : c = k <;> by_cases hb : b = k <;> by_cases ha : a = k <;> (simp_all; try omega)

private lemma mon3_mem_of_eq {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h : mon3 a₁ b₁ c₁ = mon3 a₂ b₂ c₂) (k : ℕ) :
    (k = a₁ ∨ k = b₁ ∨ k = c₁) ↔ (k = a₂ ∨ k = b₂ ∨ k = c₂) := by
  rw [← mon3_pos_iff, ← mon3_pos_iff, h]

private lemma mon3_weighted_sum (a b c : ℕ) :
    (mon3 a b c).sum (fun k v => v * k) = c + b + a := by
  unfold mon3
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring),
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
  simp

private lemma mon3_sorted_eq {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h1a : a₁ ≤ b₁) (h1b : b₁ ≤ c₁) (h2a : a₂ ≤ b₂) (h2b : b₂ ≤ c₂)
    (heq : mon3 a₁ b₁ c₁ = mon3 a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have ha1 := (mon3_mem_of_eq heq a₁).mp (Or.inl rfl)
  have hc1 := (mon3_mem_of_eq heq c₁).mp (Or.inr (Or.inr rfl))
  have ha2 := (mon3_mem_of_eq heq a₂).mpr (Or.inl rfl)
  have hc2 := (mon3_mem_of_eq heq c₂).mpr (Or.inr (Or.inr rfl))
  have hsum : c₁ + b₁ + a₁ = c₂ + b₂ + a₂ := by
    rw [← mon3_weighted_sum, ← mon3_weighted_sum, heq]
  omega

/-! ### Stage 3b main theorem -/

theorem step_h3_triples :
    ∀ n : ℕ, 1 ≤ n →
      AdamsQnInvariant n → AdamsTransgressiveCocycles → AdamsQnRelations →
      ∀ s : Finset AdamsH3Idx, s.Nonempty → ∀ w ∈ subCobar2 (n + 1),
        (∀ i : ℕ, AdamsH3Idx.f i ∉ s) →
        (∀ j i : ℕ, ∀ hne : j ≠ i + 1, (2 ≤ n ∨ i ≠ j + 1) → AdamsH3Idx.gh j i hne ∉ s) →
        ∑ x ∈ s, adamsH3Cocycle (n + 1) x = cobarDiff 2 w →
        False := by
  classical
  intro n hn hQn hTrans hRel s hs w hw hnoF hnoGH heq
  rcases eq_or_lt_of_le hn with rfl | hn2
  · -- Case n = 1: s consists only of `.triple t` and `.gh j (j + 1) hne`.
    let isTriple : AdamsH3Idx → Bool := fun x => match x with | .triple _ => true | _ => false
    let isGH : AdamsH3Idx → Bool := fun x => match x with | .gh _ _ _ => true | _ => false
    let ghJ : AdamsH3Idx → ℕ := fun x => match x with | .gh j _ _ => j | _ => 0
    let sT := s.filter (fun x => isTriple x)
    let sGH := s.filter (fun x => isGH x)
    have hdisj_s : Disjoint sT sGH := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [sT, sGH, Finset.mem_filter] at h1 h2
      cases x <;> simp [isTriple, isGH] at h1 h2
    have hunion_s : s = sT ∪ sGH := by
      ext x
      simp only [sT, sGH, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        cases x with
        | f i => exact absurd hx (hnoF i)
        | gh j i hne => exact Or.inr ⟨hx, rfl⟩
        | triple t => exact Or.inl ⟨hx, rfl⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hsGH_eq : ∀ x ∈ sGH, ∃ (j : ℕ) (hne : j ≠ j + 1 + 1), x = .gh j (j + 1) hne := by
      intro x hx
      simp only [sGH, Finset.mem_filter] at hx
      cases x with
      | f i => simp [isGH] at hx
      | triple t => simp [isGH] at hx
      | gh j i hne =>
        by_cases hi : i = j + 1
        · subst hi; exact ⟨j, hne, rfl⟩
        · exact absurd hx.1 (hnoGH j i hne (Or.inr hi))
    have hsGH_inj : ∀ x₁ ∈ sGH, ∀ x₂ ∈ sGH, ghJ x₁ = ghJ x₂ → x₁ = x₂ := by
      intro x₁ h1 x₂ h2 hj
      rcases hsGH_eq x₁ h1 with ⟨j₁, hne₁, rfl⟩
      rcases hsGH_eq x₂ h2 with ⟨j₂, hne₂, rfl⟩
      dsimp only [ghJ] at hj
      subst hj; rfl
    have hchoose : ∀ x ∈ sGH, ∃ u ∈ subCobar2 2,
        adamsH3Cocycle 2 x + hTripleCocycle (ghJ x) (ghJ x + 2) (ghJ x + 2) = cobarDiff 2 u := by
      intro x hx
      rcases hsGH_eq x hx with ⟨j, hne, rfl⟩
      exact hRel.g2_h_eq_triple j
    let uGH : CobarTerm 2 := ∑ x ∈ sGH, if hx : x ∈ sGH then (hchoose x hx).choose else 0
    have huGH_mem : uGH ∈ subCobar2 2 := by
      refine Submodule.sum_mem _ fun x hx => ?_
      rw [dif_pos hx]
      exact (hchoose x hx).choose_spec.1
    have huGH_diff : cobarDiff 2 uGH =
        (∑ x ∈ sGH, adamsH3Cocycle 2 x) +
        (∑ x ∈ sGH, hTripleCocycle (ghJ x) (ghJ x + 2) (ghJ x + 2)) := by
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [dif_pos hx]
      exact (hchoose x hx).choose_spec.2.symm
    have hsT_same : ∑ x ∈ sT, adamsH3Cocycle 2 x = ∑ x ∈ sT, adamsH3Cocycle 1 x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [sT, Finset.mem_filter] at hx
      cases x with
      | f _ => simp [isTriple] at hx
      | gh _ _ _ => simp [isTriple] at hx
      | triple t => rfl
    have hcomb : (∑ x ∈ sT, adamsH3Cocycle 1 x) +
        (∑ x ∈ sGH, hTripleCocycle (ghJ x) (ghJ x + 2) (ghJ x + 2)) =
        cobarDiff 2 (w + uGH) := by
      rw [map_add, ← heq, hunion_s, Finset.sum_union hdisj_s, hsT_same, huGH_diff]
      have hcancel := add_self_zmod2 (∑ x ∈ sGH, adamsH3Cocycle 2 x)
      calc (∑ x ∈ sT, adamsH3Cocycle 1 x) + ∑ x ∈ sGH, hTripleCocycle (ghJ x) (ghJ x + 2) (ghJ x + 2)
          = ((∑ x ∈ sT, adamsH3Cocycle 1 x) + ∑ x ∈ sGH, hTripleCocycle (ghJ x) (ghJ x + 2) (ghJ x + 2)) +
              ((∑ x ∈ sGH, adamsH3Cocycle 2 x) + ∑ x ∈ sGH, adamsH3Cocycle 2 x) := by
                rw [hcancel, add_zero]
        _ = (∑ x ∈ sT, adamsH3Cocycle 1 x) + ∑ x ∈ sGH, adamsH3Cocycle 2 x +
              ((∑ x ∈ sGH, adamsH3Cocycle 2 x) + ∑ x ∈ sGH, hTripleCocycle (ghJ x) (ghJ x + 2) (ghJ x + 2)) := by
                abel
    have hdiff_mem : cobarDiff 2 (w + uGH) ∈ subCobar3 1 := by
      rw [← hcomb]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun x hx => ?_) (Submodule.sum_mem _ fun x _ => ?_)
      · simp only [sT, Finset.mem_filter] at hx
        cases x with
        | f _ => simp [isTriple] at hx
        | gh _ _ _ => simp [isTriple] at hx
        | triple t => exact hTrans.hTriple_mem 1 t (le_refl 1)
      · have hxi1 : ∀ k : ℕ, (xiOnePowTwo k).1 ∈ milnorSubalg 1 := fun k => by
          rw [milnorSubalg]
          exact Subalgebra.pow_mem _ (Algebra.subset_adjoin
            (show xi 1 ∈ {p | ∃ i, 1 ≤ i ∧ i ≤ 1 ∧ p = xi i} from ⟨1, le_refl 1, le_refl 1, rfl⟩)) _
        exact Submodule.subset_span
          ⟨xiOnePowTwo (ghJ x + 2), xiOnePowTwo (ghJ x + 2), xiOnePowTwo (ghJ x),
            hxi1 _, hxi1 _, hxi1 _, rfl⟩
    rcases Descent.subCobar2_descent (le_refl 1) hQn hTrans
        (Submodule.add_mem _ hw huGH_mem) hdiff_mem with
      ⟨w₀, hw₀, S, hS_no_triple, hdesc⟩
    by_cases hsGH_empty : sGH = ∅
    · have hsT_ne : sT.Nonempty := by
        rw [hunion_s, hsGH_empty, Finset.union_empty] at hs; exact hs
      have hdisj_TS : Disjoint sT S := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        simp only [sT, Finset.mem_filter] at h1
        cases x with
        | f _ => simp [isTriple] at h1
        | gh _ _ _ => simp [isTriple] at h1
        | triple t => exact hS_no_triple (.triple t) h2 t rfl
      rw [hsGH_empty, Finset.sum_empty, add_zero, hdesc] at hcomb
      have hsum_union : ∑ x ∈ sT ∪ S, adamsH3Cocycle 1 x = cobarDiff 2 w₀ := by
        rw [Finset.sum_union hdisj_TS, hcomb, add_assoc, add_self_zmod2, add_zero]
      exact hQn.h3_indep (sT ∪ S) (hsT_ne.mono Finset.subset_union_left)
        ⟨w₀, hw₀, hsum_union.symm⟩
    · rcases Finset.nonempty_iff_ne_empty.mpr hsGH_empty with ⟨x₀, hx₀⟩
      let j₀ := ghJ x₀
      let target := mon3 j₀ (j₀ + 2) (j₀ + 2)
      have hphi_eq : phi3 ((∑ x ∈ sT, adamsH3Cocycle 1 x) +
          (∑ x ∈ sGH, hTripleCocycle (ghJ x) (ghJ x + 2) (ghJ x + 2)) +
          (∑ x ∈ S, adamsH3Cocycle 1 x)) = 0 := by
        rw [hcomb, hdesc, add_assoc, add_self_zmod2, add_zero, phi3_cobarDiff2 hw₀]
      have hcoeff_eq := congrArg (MvPolynomial.coeff target) hphi_eq
      rw [map_add, map_add, map_sum, map_sum, map_sum,
        MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_zero] at hcoeff_eq
      have hsumT : ∑ x ∈ sT, MvPolynomial.coeff target (phi3 (adamsH3Cocycle 1 x)) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [sT, Finset.mem_filter] at hx
        cases x with
        | f _ => simp [isTriple] at hx
        | gh _ _ _ => simp [isTriple] at hx
        | triple t =>
          rcases t with ⟨⟨a, b, c⟩, hab, hbc, _, _, hnot⟩
          rw [adamsH3Cocycle, phi3_hTripleCocycle, MvPolynomial.coeff_monomial, if_neg]
          intro h
          have ⟨ha, hb, hc⟩ := mon3_sorted_eq hab hbc (by omega) (le_refl _) h
          exact hnot.2 ⟨by omega, by omega⟩
      have hsumS : ∑ x ∈ S, MvPolynomial.coeff target (phi3 (adamsH3Cocycle 1 x)) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        cases x with
        | triple t => exact absurd rfl (hS_no_triple (.triple t) hx t)
        | f i =>
          rw [adamsH3Cocycle, phi3_fCocycle, MvPolynomial.coeff_add,
            MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, if_neg, if_neg, add_zero]
          · intro h
            have ⟨h1, _, h3⟩ := mon3_sorted_eq (le_refl _) (le_refl _) (by omega) (le_refl _) h
            omega
          · intro h
            have ⟨h1, h2, _⟩ := mon3_sorted_eq (le_refl _) (by omega) (by omega) (le_refl _) h
            omega
        | gh j i _ =>
          rw [adamsH3Cocycle, phi3_gHCocycle, MvPolynomial.coeff_monomial, if_neg]
          intro h
          have hj := (mon3_mem_of_eq h j).mp (Or.inr (Or.inl rfl))
          have hj1 := (mon3_mem_of_eq h (j + 1)).mp (Or.inr (Or.inr rfl))
          omega
      have hsumGH : ∑ x ∈ sGH, MvPolynomial.coeff target
          (phi3 (hTripleCocycle (ghJ x) (ghJ x + 2) (ghJ x + 2))) = 1 := by
        rw [Finset.sum_eq_single x₀]
        · rw [phi3_hTripleCocycle, MvPolynomial.coeff_monomial, if_pos rfl]
        · intro x hx hne
          rw [phi3_hTripleCocycle, MvPolynomial.coeff_monomial, if_neg]
          intro h
          have ⟨hj, _, _⟩ := mon3_sorted_eq (by omega) (le_refl _) (by omega) (le_refl _) h
          exact hne (hsGH_inj x hx x₀ hx₀ hj)
        · intro hnot; exact absurd hx₀ hnot
      rw [hsumT, hsumGH, hsumS, zero_add, add_zero] at hcoeff_eq
      exact one_ne_zero hcoeff_eq
  · -- Case 2 ≤ n: every x ∈ s is `.triple t`.
    have honly_triple : ∀ x ∈ s, ∃ t : TripleIdx, x = .triple t := by
      intro x hx
      cases x with
      | f i => exact absurd hx (hnoF i)
      | gh j i hne => exact absurd hx (hnoGH j i hne (Or.inl (by omega)))
      | triple t => exact ⟨t, rfl⟩
    have hsame : ∑ x ∈ s, adamsH3Cocycle (n + 1) x = ∑ x ∈ s, adamsH3Cocycle n x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rcases honly_triple x hx with ⟨t, rfl⟩
      rfl
    have hdiff_mem : cobarDiff 2 w ∈ subCobar3 n := by
      rw [← heq, hsame]
      refine Submodule.sum_mem _ fun x hx => ?_
      rcases honly_triple x hx with ⟨t, rfl⟩
      exact hTrans.hTriple_mem n t hn
    rcases Descent.subCobar2_descent hn hQn hTrans hw hdiff_mem with
      ⟨w₀, hw₀, S, hS_no_triple, hdesc⟩
    have hdisj : Disjoint s S := by
      rw [Finset.disjoint_left]
      intro x hxs hxS
      rcases honly_triple x hxs with ⟨t, rfl⟩
      exact hS_no_triple (.triple t) hxS t rfl
    have hsum_union : ∑ x ∈ s ∪ S, adamsH3Cocycle n x = cobarDiff 2 w₀ := by
      rw [Finset.sum_union hdisj, ← hsame, heq, hdesc, add_assoc, add_self_zmod2, add_zero]
    exact hQn.h3_indep (s ∪ S) (hs.mono Finset.subset_union_left) ⟨w₀, hw₀, hsum_union.symm⟩

end HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep.Triples
