import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Specs.SubCobarStepQn
import HopfInvariantOne.Impl.ExtCobar.SubCobarBaseQ1
import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H1H2Indep.DegreeCoeff
import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H1H2Indep.Main
import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep.NoGH

/-!
# Stage 3a of Card `M2E5C5`: `ξ_{n+1}`-Degree Descent on `subCobar2 (n + 1)`

Proves the key descent theorem `subCobar2_descent`:
given `1 ≤ n`, `hQn : AdamsQnInvariant n`, `hTrans : AdamsTransgressiveCocycles`, and
`w ∈ subCobar2 (n + 1)` with `cobarDiff 2 w ∈ subCobar3 n`, there exist `w₀ ∈ subCobar2 n`
and a finite set `S : Finset AdamsH3Idx` containing only `.f i` and `.gh j i hne` (no `.triple t`)
such that
`cobarDiff 2 w = cobarDiff 2 w₀ + ∑ x ∈ S, adamsH3Cocycle n x`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep.Descent

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams
open HopfInvariantOne.Specs.SubCobarStepQn
open HopfInvariantOne.Specs.TripleIndex
open HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H1H2Indep

/-! ### Basic `ZMod 2` and `MilnorDual` helpers -/

private lemma add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h : x + x = ((2 : ZMod 2)) • x := by
    rw [show (2 : ZMod 2) = 1 + 1 by rfl, add_smul, one_smul]
  rw [h, show (2 : ZMod 2) = 0 by decide, zero_smul]

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma xi_mem_milnorSubalg {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    xi k ∈ milnorSubalg n :=
  Algebra.subset_adjoin ⟨k, hk, hkn, rfl⟩

private lemma xiOnePowTwo_mem_milnorSubalg {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    (xiOnePowTwo i).1 ∈ milnorSubalg n :=
  Subalgebra.pow_mem _ (xi_mem_milnorSubalg (le_refl 1) hn) _

private lemma xiSuccPowTwo_mem_milnorSubalg (n k : ℕ) :
    (xiSuccPowTwo n k).1 ∈ milnorSubalg (n + 1) :=
  Subalgebra.pow_mem _ (xi_mem_milnorSubalg (Nat.succ_pos n) le_rfl) _

private lemma cobarDiff2_cobarDiff1 (u : CobarTerm 1) :
    cobarDiff 2 (cobarDiff 1 u) = 0 :=
  LinearMap.congr_fun (cobarDiff_comp_cobarDiff 1) u

private lemma cobarDiff1_tmul (u : milnorAugIdeal) :
    cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] u : CobarTerm 1) =
      (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul u) := by
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] u : CobarTerm 2) + _ = _
  rw [TensorProduct.zero_tmul, zero_add, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply]
  rfl

private lemma cobarDiff1_mem_subCobar2 {n : ℕ} {u : CobarTerm 1} (hu : u ∈ subCobar1 n) :
    cobarDiff 1 u ∈ subCobar2 n := by
  have hmilnor : ∀ p : MilnorDual, p ∈ milnorSubalg n →
      milnorComul p ∈ Submodule.span (ZMod 2)
        { t : MilnorDual ⊗[ZMod 2] MilnorDual |
            ∃ x y : MilnorDual, x ∈ milnorSubalg n ∧ y ∈ milnorSubalg n ∧ t = x ⊗ₜ[ZMod 2] y } := by
    intro p hp
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨k, hk1, hkn, rfl⟩
      rw [xi_pos (by omega), milnorComul, MvPolynomial.aeval_X]
      refine Submodule.sum_mem _ fun r hr => ?_
      have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      refine Submodule.subset_span ⟨xi (k - r) ^ (2 ^ r), xi r, ?_, ?_, rfl⟩
      · by_cases hkr : k - r = 0
        · rw [hkr, xi_zero, one_pow]; exact Subalgebra.one_mem _
        · exact Subalgebra.pow_mem _ (xi_mem_milnorSubalg (by omega) (by omega)) _
      · by_cases hr0 : r = 0
        · rw [hr0, xi_zero]; exact Subalgebra.one_mem _
        · exact xi_mem_milnorSubalg (by omega) (by omega)
    · intro c
      rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
      exact Submodule.subset_span ⟨algebraMap (ZMod 2) MilnorDual c, 1,
        Subalgebra.algebraMap_mem _ _, Subalgebra.one_mem _, rfl⟩
    · intro x y _ _ ihx ihy
      rw [map_add]; exact Submodule.add_mem _ ihx ihy
    · intro x y _ _ ihx ihy
      rw [map_mul]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ihx
      · rintro _ ⟨a, b, ha, hb, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ihy
        · rintro _ ⟨c, d, hc, hd, rfl⟩
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          exact Submodule.subset_span ⟨a * c, b * d, Subalgebra.mul_mem _ ha hc,
            Subalgebra.mul_mem _ hb hd, rfl⟩
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro u₁ u₂ _ _ i1 i2; rw [mul_add]; exact Submodule.add_mem _ i1 i2
        · intro r u₁ _ i1; rw [mul_smul_comm]; exact Submodule.smul_mem _ r i1
      · rw [zero_mul]; exact Submodule.zero_mem _
      · intro u₁ u₂ _ _ i1 i2; rw [add_mul]; exact Submodule.add_mem _ i1 i2
      · intro r u₁ _ i1; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r i1
  have haug : ∀ p : MilnorDual, p ∈ milnorSubalg n → (augProj p).1 ∈ milnorSubalg n := by
    intro p hp
    change p - algebraMap (ZMod 2) MilnorDual (milnorCounit p) ∈ milnorSubalg n
    exact Subalgebra.sub_mem _ hp (Subalgebra.algebraMap_mem _ _)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨a, ha, rfl⟩
    rw [cobarDiff1_tmul, milnorBarComul, LinearMap.comp_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, AlgHom.toLinearMap_apply]
    have hcom := hmilnor a.1 ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hcom
    · rintro _ ⟨x, y, hx, hy, rfl⟩
      rw [TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul]
      exact Submodule.subset_span ⟨augProj x, augProj y, haug x hx, haug y hy, rfl⟩
    · rw [map_zero, TensorProduct.tmul_zero, LinearEquiv.map_zero]; exact Submodule.zero_mem _
    · intro u₁ u₂ _ _ i1 i2
      rw [map_add, TensorProduct.tmul_add, LinearEquiv.map_add]; exact Submodule.add_mem _ i1 i2
    · intro r u₁ _ i1
      rw [map_smul, TensorProduct.tmul_smul, LinearEquiv.map_smul]; exact Submodule.smul_mem _ r i1
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ ihx ihy; rw [map_add]; exact Submodule.add_mem _ ihx ihy
  · intro r x _ ihx; rw [map_smul]; exact Submodule.smul_mem _ r ihx

/-! ### Left counit identity `comulCoeff 0 t (milnorComul p) = coeff t p` -/

private lemma comulCoeff_zero_left (t : ℕ+ →₀ ℕ) (p : MilnorDual) :
    comulCoeff 0 t (milnorComul p) = MvPolynomial.coeff t p := by
  let collapse : TensorProduct (ZMod 2) MilnorDual MilnorDual →ₐ[ZMod 2] MilnorDual :=
    Algebra.TensorProduct.lift
      ((Algebra.ofId (ZMod 2) MilnorDual).comp milnorCounit)
      (AlgHom.id (ZMod 2) MilnorDual)
      (fun _ _ => Commute.all _ _)
  have hcounit : collapse.comp milnorComul = AlgHom.id (ZMod 2) MilnorDual := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, AlgHom.id_apply, milnorComul, MvPolynomial.aeval_X, map_sum,
      collapse, Algebra.TensorProduct.lift_tmul, AlgHom.toLinearMap_apply]
    rw [Finset.sum_eq_single (k : ℕ)]
    · simp [xi_zero, xi_pos k.pos]; rfl
    · intro r hr hne
      have hrlt : r < (k : ℕ) := by
        have := Finset.mem_range.mp hr; omega
      have hsub : 0 < (k : ℕ) - r := by omega
      rw [map_pow, xi_pos hsub, milnorCounit_xi_pos,
        zero_pow (pow_ne_zero r (by decide : (2 : ℕ) ≠ 0)), map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  have hp : collapse (milnorComul p) = p := AlgHom.congr_fun hcounit p
  have haux : ∀ u : TensorProduct (ZMod 2) MilnorDual MilnorDual,
      comulCoeff 0 t u = MvPolynomial.coeff t (collapse u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
        simp only [comulCoeff_tmul, collapse, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
          AlgHom.comp_apply, Algebra.ofId_apply, coeff_zero_eq_milnorCounit]
        change milnorCounit x * MvPolynomial.coeff t y =
          MvPolynomial.coeff t (MvPolynomial.C (milnorCounit x) * y)
        rw [MvPolynomial.coeff_C_mul]
    | add u₁ u₂ ih₁ ih₂ =>
        simp only [map_add, MvPolynomial.coeff_add, ih₁, ih₂]
  rw [haux, hp]

/-! ### 3-fold coefficient functional `tensorCoeff3` and `cobarDiff 2` formula -/

noncomputable def tensorCoeff3 (s₁ s₂ s₃ : ℕ+ →₀ ℕ) : CobarTerm 3 →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
    (fun u c => tensorCoeff s₁ s₂ u * MvPolynomial.coeff s₃ c.1)
    (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp [mul_add])
    (fun _ _ _ => by simp; ring))

@[simp]
lemma tensorCoeff3_tmul (s₁ s₂ s₃ : ℕ+ →₀ ℕ) (a b c : milnorAugIdeal) :
    tensorCoeff3 s₁ s₂ s₃ ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c : CobarTerm 3) =
      MvPolynomial.coeff s₁ a.1 * MvPolynomial.coeff s₂ b.1 * MvPolynomial.coeff s₃ c.1 := by
  rw [tensorCoeff3, TensorProduct.lift.tmul, LinearMap.mk₂_apply, tensorCoeff_tmul]

lemma tensorCoeff3_cobarDiff2 {s₁ s₂ s₃ : ℕ+ →₀ ℕ} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hs₃ : s₃ ≠ 0)
    (a b : milnorAugIdeal) :
    tensorCoeff3 s₁ s₂ s₃ (cobarDiff 2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2)) =
      comulCoeff s₁ s₂ (milnorComul a.1) * MvPolynomial.coeff s₃ b.1 +
      MvPolynomial.coeff s₁ a.1 * comulCoeff s₂ s₃ (milnorComul b.1) := by
  change tensorCoeff3 s₁ s₂ s₃
      (((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1)) ⊗ₜ[ZMod 2] b : CobarTerm 3) +
        ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
          (((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) ⊗ₜ[ZMod 2]
            ((TensorProduct.map augProj augProj) (milnorComul b.1))) : CobarTerm 3)) = _
  rw [map_add]
  congr 1
  · rw [tensorCoeff3, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      tensorCoeff_cobarDiff1 hs₁ hs₂]
  · generalize milnorComul b.1 = u
    induction u using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, TensorProduct.tmul_zero, LinearEquiv.map_zero, map_zero, map_zero, mul_zero]
    | tmul x y =>
      rw [TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul, tensorCoeff3_tmul,
        comulCoeff_tmul, coeff_augProj_of_ne_zero hs₂, coeff_augProj_of_ne_zero hs₃, mul_assoc]
    | add u₁ u₂ ih₁ ih₂ =>
      rw [map_add, TensorProduct.tmul_add, LinearEquiv.map_add, map_add, map_add, mul_add, ih₁, ih₂]

lemma tensorCoeff3_eq_zero_of_mem_subCobar3 {n : ℕ} {z : CobarTerm 3} (hz : z ∈ subCobar3 n)
    {s₁ s₂ s₃ : ℕ+ →₀ ℕ}
    (hpos : 1 ≤ s₁ ⟨n + 1, Nat.succ_pos n⟩ + s₂ ⟨n + 1, Nat.succ_pos n⟩ + s₃ ⟨n + 1, Nat.succ_pos n⟩) :
    tensorCoeff3 s₁ s₂ s₃ z = 0 := by
  let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  change 1 ≤ s₁ m + s₂ m + s₃ m at hpos
  have hgt : n < (m : ℕ) := Nat.lt_succ_self n
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a, b, c, ha, hb, hc, rfl⟩
    rw [tensorCoeff3_tmul]
    by_cases h1 : 1 ≤ s₁ m
    · have h0 : MvPolynomial.coeff s₁ a.1 = 0 := by
        by_contra hne
        have := (mem_milnorSubalg_iff n a.1).mp ha s₁ (MvPolynomial.mem_support_iff.mpr hne) m hgt
        omega
      rw [h0, zero_mul, zero_mul]
    · by_cases h2 : 1 ≤ s₂ m
      · have h0 : MvPolynomial.coeff s₂ b.1 = 0 := by
          by_contra hne
          have := (mem_milnorSubalg_iff n b.1).mp hb s₂ (MvPolynomial.mem_support_iff.mpr hne) m hgt
          omega
        rw [h0, mul_zero, zero_mul]
      · have h3 : 1 ≤ s₃ m := by omega
        have h0 : MvPolynomial.coeff s₃ c.1 = 0 := by
          by_contra hne
          have := (mem_milnorSubalg_iff n c.1).mp hc s₃ (MvPolynomial.mem_support_iff.mpr hne) m hgt
          omega
        rw [h0, mul_zero]
  · simp
  · intro x y _ _ ihx ihy; simp [ihx, ihy]
  · intro r x _ ihx; simp [ihx]

/-! ### Monomial basis reconstruction for `subCobar2 (n + 1)` -/

private noncomputable def monAug (s : ℕ+ →₀ ℕ) : milnorAugIdeal :=
  augProj (MvPolynomial.monomial s (1 : ZMod 2))

private lemma monAug_mem_milnorSubalg {n : ℕ} {s : ℕ+ →₀ ℕ}
    (hs : ∀ k : ℕ+, n < (k : ℕ) → s k = 0) :
    (monAug s).1 ∈ milnorSubalg n := by
  have hmon : MvPolynomial.monomial s (1 : ZMod 2) ∈ milnorSubalg n := by
    rw [mem_milnorSubalg_iff]
    intro t ht k hk
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at ht
    split_ifs at ht with hts
    · subst hts; exact hs k hk
    · exact absurd rfl ht
  change MvPolynomial.monomial s (1 : ZMod 2) -
    algebraMap (ZMod 2) MilnorDual (milnorCounit (MvPolynomial.monomial s 1)) ∈ milnorSubalg n
  exact Subalgebra.sub_mem _ hmon (Subalgebra.algebraMap_mem _ _)

private lemma augProj_eq_sum_monAug (a : milnorAugIdeal) :
    a = ∑ s ∈ a.1.support, (MvPolynomial.coeff s a.1) • monAug s := by
  have h1 : a = augProj a.1 := (augProj_subtype a).symm
  conv_lhs => rw [h1, a.1.as_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsmul : MvPolynomial.monomial s (MvPolynomial.coeff s a.1) =
      (MvPolynomial.coeff s a.1) • MvPolynomial.monomial s (1 : ZMod 2) := by
    ext t; simp [MvPolynomial.coeff_monomial]
  rw [hsmul, map_smul, monAug]

private lemma coeff_monAug {s t : ℕ+ →₀ ℕ} (ht : t ≠ 0) :
    MvPolynomial.coeff t (monAug s).1 = if s = t then 1 else 0 := by
  rw [monAug, coeff_augProj_of_ne_zero ht, MvPolynomial.coeff_monomial]

private lemma milnorComul_monAug {s : ℕ+ →₀ ℕ} (hs : s ≠ 0) :
    milnorComul (monAug s).1 = milnorComul (MvPolynomial.monomial s (1 : ZMod 2)) := by
  have hc : milnorCounit (MvPolynomial.monomial s (1 : ZMod 2)) = 0 := by
    rw [← coeff_zero_eq_milnorCounit, MvPolynomial.coeff_monomial, if_neg hs]
  change milnorComul (MvPolynomial.monomial s 1 -
    algebraMap (ZMod 2) MilnorDual (milnorCounit (MvPolynomial.monomial s 1))) = _
  rw [hc, map_zero, sub_zero]

private lemma exists_decomp_of_mem_subCobar2 {n : ℕ} {w : CobarTerm 2} (hw : w ∈ subCobar2 (n + 1)) :
    ∃ S : Finset (ℕ+ →₀ ℕ),
      (∀ s ∈ S, s ≠ 0 ∧ ∀ k : ℕ+, n + 1 < (k : ℕ) → s k = 0) ∧
      w = ∑ s₁ ∈ S, ∑ s₂ ∈ S,
            (tensorCoeff s₁ s₂ w) • (((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug s₁) ⊗ₜ[ZMod 2] monAug s₂ : CobarTerm 2) ∧
      (∀ s₁ s₂ : ℕ+ →₀ ℕ, tensorCoeff s₁ s₂ w ≠ 0 → s₁ ∈ S ∧ s₂ ∈ S) := by
  classical
  have hex : ∃ S : Finset (ℕ+ →₀ ℕ),
      (∀ s ∈ S, s ≠ 0 ∧ ∀ k : ℕ+, n + 1 < (k : ℕ) → s k = 0) ∧
      w ∈ Submodule.span (ZMod 2)
        { x : CobarTerm 2 | ∃ s₁ ∈ S, ∃ s₂ ∈ S,
            x = (((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug s₁) ⊗ₜ[ZMod 2] monAug s₂ : CobarTerm 2) } := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨a, b, ha, hb, rfl⟩
      refine ⟨a.1.support ∪ b.1.support, ?_, ?_⟩
      · intro s hs
        rcases Finset.mem_union.mp hs with hsa | hsb
        · refine ⟨?_, (mem_milnorSubalg_iff (n + 1) a.1).mp ha s hsa⟩
          intro hs0; subst hs0
          exact (MvPolynomial.mem_support_iff.mp hsa) (by rw [coeff_zero_eq_milnorCounit]; exact a.2)
        · refine ⟨?_, (mem_milnorSubalg_iff (n + 1) b.1).mp hb s hsb⟩
          intro hs0; subst hs0
          exact (MvPolynomial.mem_support_iff.mp hsb) (by rw [coeff_zero_eq_milnorCounit]; exact b.2)
      · rw [show (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) =
            (((1 : ZMod 2) ⊗ₜ[ZMod 2] (∑ s ∈ a.1.support, MvPolynomial.coeff s a.1 • monAug s)) ⊗ₜ[ZMod 2]
              (∑ s ∈ b.1.support, MvPolynomial.coeff s b.1 • monAug s)) by
          rw [← augProj_eq_sum_monAug a, ← augProj_eq_sum_monAug b]]
        rw [TensorProduct.tmul_sum]
        refine Submodule.sum_mem _ fun s₂ hs₂ => ?_
        rw [TensorProduct.tmul_sum, TensorProduct.sum_tmul]
        refine Submodule.sum_mem _ fun s₁ hs₁ => ?_
        rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.subset_span ⟨s₁, Finset.mem_union_left _ hs₁,
            s₂, Finset.mem_union_right _ hs₂, rfl⟩))
    · exact ⟨∅, by simp, Submodule.zero_mem _⟩
    · rintro x y _ _ ⟨S₁, hS₁, hx⟩ ⟨S₂, hS₂, hy⟩
      refine ⟨S₁ ∪ S₂, ?_, Submodule.add_mem _ (Submodule.span_mono ?_ hx) (Submodule.span_mono ?_ hy)⟩
      · intro s hs; rcases Finset.mem_union.mp hs with h | h; exact hS₁ s h; exact hS₂ s h
      · rintro _ ⟨s₁, h1, s₂, h2, rfl⟩
        exact ⟨s₁, Finset.mem_union_left _ h1, s₂, Finset.mem_union_left _ h2, rfl⟩
      · rintro _ ⟨s₁, h1, s₂, h2, rfl⟩
        exact ⟨s₁, Finset.mem_union_right _ h1, s₂, Finset.mem_union_right _ h2, rfl⟩
    · rintro r x _ ⟨S, hS, hx⟩
      exact ⟨S, hS, Submodule.smul_mem _ r hx⟩
  rcases hex with ⟨S, hS, hwS⟩
  have hrec : ∀ z, z ∈ Submodule.span (ZMod 2)
      { x : CobarTerm 2 | ∃ s₁ ∈ S, ∃ s₂ ∈ S,
          x = (((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug s₁) ⊗ₜ[ZMod 2] monAug s₂ : CobarTerm 2) } →
      z = ∑ s₁ ∈ S, ∑ s₂ ∈ S,
            (tensorCoeff s₁ s₂ z) • (((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug s₁) ⊗ₜ[ZMod 2] monAug s₂ : CobarTerm 2) := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩
      rw [Finset.sum_eq_single t₁]
      · rw [Finset.sum_eq_single t₂]
        · rw [tensorCoeff_tmul, coeff_monAug (hS t₁ ht₁).1, coeff_monAug (hS t₂ ht₂).1,
            if_pos rfl, if_pos rfl, mul_one, one_smul]
        · intro s₂ hs₂ hne
          rw [tensorCoeff_tmul, coeff_monAug (hS s₂ hs₂).1, if_neg (Ne.symm hne), mul_zero, zero_smul]
        · intro h; exact absurd ht₂ h
      · intro s₁ hs₁ hne
        apply Finset.sum_eq_zero
        intro s₂ _
        rw [tensorCoeff_tmul, coeff_monAug (hS s₁ hs₁).1, if_neg (Ne.symm hne), zero_mul, zero_smul]
      · intro h; exact absurd ht₁ h
    · simp
    · intro x y _ _ ihx ihy
      conv_lhs => rw [ihx, ihy]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      rw [map_add, add_smul]
    · intro r x _ ihx
      conv_lhs => rw [ihx]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      rw [map_smul, smul_eq_mul, mul_smul]
  have hw_eq := hrec w hwS
  refine ⟨S, hS, hw_eq, ?_⟩
  intro s₁ s₂ hne
  by_contra hnot
  apply hne
  rw [hw_eq, map_sum]
  apply Finset.sum_eq_zero
  intro t₁ ht₁
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro t₂ ht₂
  rw [map_smul, smul_eq_mul, tensorCoeff_tmul]
  by_cases hs1 : s₁ = 0
  · subst hs1
    rw [coeff_zero_eq_milnorCounit, show milnorCounit (monAug t₁).1 = 0 from (monAug t₁).2, zero_mul, mul_zero]
  · by_cases hs2 : s₂ = 0
    · subst hs2
      rw [coeff_zero_eq_milnorCounit, show milnorCounit (monAug t₂).1 = 0 from (monAug t₂).2, mul_zero, mul_zero]
    · rw [coeff_monAug hs1, coeff_monAug hs2]
      split_ifs with h1 h2
      · subst h1; subst h2; exact absurd ⟨ht₁, ht₂⟩ hnot
      · simp
      · simp
      · simp

private lemma mem_subCobar2_of_tensorCoeff_zero {n : ℕ} {w : CobarTerm 2}
    (hw : w ∈ subCobar2 (n + 1))
    (h0 : ∀ s₁ s₂ : ℕ+ →₀ ℕ,
      0 < s₁ ⟨n + 1, Nat.succ_pos n⟩ + s₂ ⟨n + 1, Nat.succ_pos n⟩ → tensorCoeff s₁ s₂ w = 0) :
    w ∈ subCobar2 n := by
  rcases exists_decomp_of_mem_subCobar2 hw with ⟨S, hS, hw_eq, _⟩
  rw [hw_eq]
  refine Submodule.sum_mem _ fun s₁ hs₁ => Submodule.sum_mem _ fun s₂ hs₂ => ?_
  by_cases hpos : 0 < s₁ ⟨n + 1, Nat.succ_pos n⟩ + s₂ ⟨n + 1, Nat.succ_pos n⟩
  · rw [h0 s₁ s₂ hpos, zero_smul]; exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨monAug s₁, monAug s₂, ?_, ?_, rfl⟩)
    · apply monAug_mem_milnorSubalg
      intro k hk
      by_cases hkeq : (k : ℕ) = n + 1
      · have hkm : k = ⟨n + 1, Nat.succ_pos n⟩ := Subtype.ext hkeq
        rw [hkm]; omega
      · exact (hS s₁ hs₁).2 k (by omega)
    · apply monAug_mem_milnorSubalg
      intro k hk
      by_cases hkeq : (k : ℕ) = n + 1
      · have hkm : k = ⟨n + 1, Nat.succ_pos n⟩ := Subtype.ext hkeq
        rw [hkm]; omega
      · exact (hS s₂ hs₂).2 k (by omega)

/-! ### Leading-degree `comulCoeff` on monomials -/

private lemma comulCoeff_monomial_lt {n : ℕ} {t s₁ s₂ : ℕ+ →₀ ℕ}
    (ht : ∀ k : ℕ+, n + 1 < (k : ℕ) → t k = 0)
    (hlt : t ⟨n + 1, Nat.succ_pos n⟩ < s₁ ⟨n + 1, Nat.succ_pos n⟩ + s₂ ⟨n + 1, Nat.succ_pos n⟩) :
    comulCoeff s₁ s₂ (milnorComul (MvPolynomial.monomial t (1 : ZMod 2))) = 0 := by
  have hmem : MvPolynomial.monomial t (1 : ZMod 2) ∈ milnorSubalg (n + 1) := by
    rw [mem_milnorSubalg_iff]
    intro r hr k hk
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hr
    split_ifs at hr with hrt
    · subst hrt; exact ht k hk
    · exact absurd rfl hr
  have hdeg : milnorComul (MvPolynomial.monomial t (1 : ZMod 2)) ∈
      mDegLe ⟨n + 1, Nat.succ_pos n⟩ (t ⟨n + 1, Nat.succ_pos n⟩) := by
    apply milnorComul_mem_mDegLe_of_support n (t ⟨n + 1, Nat.succ_pos n⟩) hmem
    intro r hr
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hr
    split_ifs at hr with hrt
    · subst hrt; exact le_rfl
    · exact absurd rfl hr
  exact comulCoeff_eq_zero_of_mem_mDegLe hdeg hlt

private lemma comulCoeff_monomial_eq {n : ℕ} {t s₁ s₂ : ℕ+ →₀ ℕ}
    (ht : ∀ k : ℕ+, n + 1 < (k : ℕ) → t k = 0)
    (heq : s₁ ⟨n + 1, Nat.succ_pos n⟩ + s₂ ⟨n + 1, Nat.succ_pos n⟩ = t ⟨n + 1, Nat.succ_pos n⟩) :
    comulCoeff s₁ s₂ (milnorComul (MvPolynomial.monomial t (1 : ZMod 2))) =
      (Nat.choose (t ⟨n + 1, Nat.succ_pos n⟩) (s₁ ⟨n + 1, Nat.succ_pos n⟩) : ZMod 2) *
        comulCoeff (s₁.erase ⟨n + 1, Nat.succ_pos n⟩) (s₂.erase ⟨n + 1, Nat.succ_pos n⟩)
          (milnorComul (MvPolynomial.monomial (t.erase ⟨n + 1, Nat.succ_pos n⟩) (1 : ZMod 2))) := by
  let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  have hmem : MvPolynomial.monomial t (1 : ZMod 2) ∈ milnorSubalg (n + 1) := by
    rw [mem_milnorSubalg_iff]
    intro r hr k hk
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hr
    split_ifs at hr with hrt
    · subst hrt; exact ht k hk
    · exact absurd rfl hr
  have hsupp : (MvPolynomial.monomial t (1 : ZMod 2)).support = {t} := by
    simp [MvPolynomial.support_monomial]
  have hdeg : degM m (MvPolynomial.monomial t (1 : ZMod 2)) = t m := by
    simp [degM, hsupp]
  have htop : pTop m (t m) (MvPolynomial.monomial t (1 : ZMod 2)) =
      MvPolynomial.monomial (t.erase m) (1 : ZMod 2) := by
    simp [pTop, hsupp, MvPolynomial.coeff_monomial, Finset.filter_singleton]
  have h := comulCoeff_top_eq n hmem (by rw [hdeg]; exact heq)
  rw [hdeg, htop] at h
  exact h

/-! ### Top-degree `tensorCoeff3 (cobarDiff 2 w)` extraction -/

private lemma tensorCoeff3_cobarDiff2_top {n D : ℕ} {w : CobarTerm 2}
    (_hw : w ∈ subCobar2 (n + 1))
    (hD : ∀ s₁ s₂ : ℕ+ →₀ ℕ,
      D < s₁ ⟨n + 1, Nat.succ_pos n⟩ + s₂ ⟨n + 1, Nat.succ_pos n⟩ → tensorCoeff s₁ s₂ w = 0)
    {s₁ s₂ s₃ : ℕ+ →₀ ℕ} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hs₃ : s₃ ≠ 0)
    (hsum : s₁ ⟨n + 1, Nat.succ_pos n⟩ + s₂ ⟨n + 1, Nat.succ_pos n⟩ + s₃ ⟨n + 1, Nat.succ_pos n⟩ = D)
    {S : Finset (ℕ+ →₀ ℕ)}
    (hS : ∀ s ∈ S, s ≠ 0 ∧ ∀ k : ℕ+, n + 1 < (k : ℕ) → s k = 0)
    (hw_eq : w = ∑ t₁ ∈ S, ∑ t₂ ∈ S,
      (tensorCoeff t₁ t₂ w) • (((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug t₁) ⊗ₜ[ZMod 2] monAug t₂ : CobarTerm 2)) :
    tensorCoeff3 s₁ s₂ s₃ (cobarDiff 2 w) =
      (Nat.choose (s₁ ⟨n + 1, Nat.succ_pos n⟩ + s₂ ⟨n + 1, Nat.succ_pos n⟩)
          (s₁ ⟨n + 1, Nat.succ_pos n⟩) : ZMod 2) *
        (∑ t₁ ∈ S, if t₁ ⟨n + 1, Nat.succ_pos n⟩ = s₁ ⟨n + 1, Nat.succ_pos n⟩ + s₂ ⟨n + 1, Nat.succ_pos n⟩ then
          tensorCoeff t₁ s₃ w *
            comulCoeff (s₁.erase ⟨n + 1, Nat.succ_pos n⟩) (s₂.erase ⟨n + 1, Nat.succ_pos n⟩)
              (milnorComul (MvPolynomial.monomial (t₁.erase ⟨n + 1, Nat.succ_pos n⟩) 1))
        else 0) +
      (Nat.choose (s₂ ⟨n + 1, Nat.succ_pos n⟩ + s₃ ⟨n + 1, Nat.succ_pos n⟩)
          (s₂ ⟨n + 1, Nat.succ_pos n⟩) : ZMod 2) *
        (∑ t₂ ∈ S, if t₂ ⟨n + 1, Nat.succ_pos n⟩ = s₂ ⟨n + 1, Nat.succ_pos n⟩ + s₃ ⟨n + 1, Nat.succ_pos n⟩ then
          tensorCoeff s₁ t₂ w *
            comulCoeff (s₂.erase ⟨n + 1, Nat.succ_pos n⟩) (s₃.erase ⟨n + 1, Nat.succ_pos n⟩)
              (milnorComul (MvPolynomial.monomial (t₂.erase ⟨n + 1, Nat.succ_pos n⟩) 1))
        else 0) := by
  let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  change s₁ m + s₂ m + s₃ m = D at hsum
  change ∀ a b : ℕ+ →₀ ℕ, D < a m + b m → tensorCoeff a b w = 0 at hD
  have h1 : tensorCoeff3 s₁ s₂ s₃ (cobarDiff 2 w) =
      ∑ t₁ ∈ S, ∑ t₂ ∈ S, tensorCoeff t₁ t₂ w *
        (comulCoeff s₁ s₂ (milnorComul (MvPolynomial.monomial t₁ 1)) * (if t₂ = s₃ then 1 else 0) +
         (if t₁ = s₁ then 1 else 0) * comulCoeff s₂ s₃ (milnorComul (MvPolynomial.monomial t₂ 1))) := by
    conv_lhs => rw [hw_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun t₂ ht₂ => ?_
    rw [map_smul, map_smul, smul_eq_mul, tensorCoeff3_cobarDiff2 hs₁ hs₂ hs₃,
      milnorComul_monAug (hS t₁ ht₁).1, milnorComul_monAug (hS t₂ ht₂).1,
      coeff_monAug hs₁, coeff_monAug hs₃]
  rw [h1]
  have hsplit : (∑ t₁ ∈ S, ∑ t₂ ∈ S, tensorCoeff t₁ t₂ w *
        (comulCoeff s₁ s₂ (milnorComul (MvPolynomial.monomial t₁ 1)) * (if t₂ = s₃ then 1 else 0) +
         (if t₁ = s₁ then 1 else 0) * comulCoeff s₂ s₃ (milnorComul (MvPolynomial.monomial t₂ 1)))) =
      (∑ t₁ ∈ S, ∑ t₂ ∈ S, tensorCoeff t₁ t₂ w *
        (comulCoeff s₁ s₂ (milnorComul (MvPolynomial.monomial t₁ 1)) * (if t₂ = s₃ then 1 else 0))) +
      (∑ t₁ ∈ S, ∑ t₂ ∈ S, tensorCoeff t₁ t₂ w *
        ((if t₁ = s₁ then 1 else 0) * comulCoeff s₂ s₃ (milnorComul (MvPolynomial.monomial t₂ 1)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t₂ _ => mul_add _ _ _
  rw [hsplit]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
    have hinner : (∑ t₂ ∈ S, tensorCoeff t₁ t₂ w *
          (comulCoeff s₁ s₂ (milnorComul (MvPolynomial.monomial t₁ 1)) * (if t₂ = s₃ then 1 else 0))) =
        tensorCoeff t₁ s₃ w * comulCoeff s₁ s₂ (milnorComul (MvPolynomial.monomial t₁ 1)) := by
      by_cases hs3S : s₃ ∈ S
      · rw [Finset.sum_eq_single s₃]
        · simp
        · intro t₂ _ hne; simp [hne]
        · intro h; exact absurd hs3S h
      · have h0 : tensorCoeff t₁ s₃ w = 0 := by
          rw [hw_eq, map_sum]
          apply Finset.sum_eq_zero; intro a ha
          rw [map_sum]; apply Finset.sum_eq_zero; intro b hb
          rw [map_smul, smul_eq_mul, tensorCoeff_tmul, coeff_monAug hs₃,
            if_neg (fun h => hs3S (by rwa [← h])), mul_zero, mul_zero]
        rw [h0, zero_mul]
        apply Finset.sum_eq_zero; intro t₂ ht₂
        rw [if_neg (fun h => hs3S (by rwa [← h])), mul_zero, mul_zero]
    rw [hinner]
    by_cases hteq : t₁ m = s₁ m + s₂ m
    · rw [if_pos hteq, comulCoeff_monomial_eq (hS t₁ ht₁).2 hteq.symm, hteq]
      ring
    · rw [if_neg hteq, mul_zero]
      by_cases hlt : t₁ m < s₁ m + s₂ m
      · rw [comulCoeff_monomial_lt (hS t₁ ht₁).2 hlt, mul_zero]
      · rw [hD t₁ s₃ (by omega), zero_mul]
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₂ ht₂ => ?_
    have hinner : (∑ t₁ ∈ S, tensorCoeff t₁ t₂ w *
          ((if t₁ = s₁ then 1 else 0) * comulCoeff s₂ s₃ (milnorComul (MvPolynomial.monomial t₂ 1)))) =
        tensorCoeff s₁ t₂ w * comulCoeff s₂ s₃ (milnorComul (MvPolynomial.monomial t₂ 1)) := by
      by_cases hs1S : s₁ ∈ S
      · rw [Finset.sum_eq_single s₁]
        · simp
        · intro t₁ _ hne; simp [hne]
        · intro h; exact absurd hs1S h
      · have h0 : tensorCoeff s₁ t₂ w = 0 := by
          rw [hw_eq, map_sum]
          apply Finset.sum_eq_zero; intro a ha
          rw [map_sum]; apply Finset.sum_eq_zero; intro b hb
          rw [map_smul, smul_eq_mul, tensorCoeff_tmul, coeff_monAug hs₁,
            if_neg (fun h => hs1S (by rwa [← h])), zero_mul, mul_zero]
        rw [h0, zero_mul]
        apply Finset.sum_eq_zero; intro t₁ ht₁
        rw [if_neg (fun h => hs1S (by rwa [← h])), zero_mul, mul_zero]
    rw [hinner]
    by_cases hteq : t₂ m = s₂ m + s₃ m
    · rw [if_pos hteq, comulCoeff_monomial_eq (hS t₂ ht₂).2 hteq.symm, hteq]
      ring
    · rw [if_neg hteq, mul_zero]
      by_cases hlt : t₂ m < s₂ m + s₃ m
      · rw [comulCoeff_monomial_lt (hS t₂ ht₂).2 hlt, mul_zero]
      · rw [hD s₁ t₂ (by omega), zero_mul]

/-! ### Symmetry `c(2^a, 2^b) = c(2^b, 2^a)` via `NoGH.piSym` and `NoGH.psiSym` -/

private lemma projVar_monomial (r : ℕ+) (s : ℕ+ →₀ ℕ) :
    NoGH.projVar r (MvPolynomial.monomial s (1 : ZMod 2)) =
      if s.erase r = 0 then (Polynomial.X : Polynomial (ZMod 2)) ^ (s r) else 0 := by
  rw [MvPolynomial.monomial_eq, map_mul, map_one, map_one, one_mul, Finsupp.prod, map_prod]
  by_cases her : s.erase r = 0
  · rw [if_pos her]
    by_cases hsr : s r = 0
    · have hs0 : s = 0 := by
        ext k; by_cases hkr : k = r
        · subst hkr; exact hsr
        · have := congrArg (fun f => f k) her; simpa [Finsupp.erase_ne hkr] using this
      subst hs0; simp
    · have hsupp : s.support = {r} := by
        ext k; simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
        constructor
        · intro hk; by_contra hne
          have := congrArg (fun f => f k) her
          simp [Finsupp.erase_ne hne] at this
          exact hk this
        · rintro rfl; exact hsr
      rw [hsupp, Finset.prod_singleton, map_pow, NoGH.projVar, MvPolynomial.aeval_X, if_pos rfl]
  · rw [if_neg her]
    obtain ⟨k, hk⟩ : ∃ k, (s.erase r) k ≠ 0 := by
      by_contra hall; push_neg at hall; exact her (Finsupp.ext hall)
    have hkr : k ≠ r := by
      intro h; subst h; simp at hk
    have hsk : s k ≠ 0 := by rwa [Finsupp.erase_ne hkr] at hk
    refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hsk) ?_
    rw [map_pow, NoGH.projVar, MvPolynomial.aeval_X, if_neg hkr, zero_pow hsk]

private lemma alpha_monAug (n k : ℕ) (s : ℕ+ →₀ ℕ) :
    NoGH.alpha n k (monAug s) = if s = Finsupp.single ⟨n + 1, Nat.succ_pos n⟩ (2 ^ k) then 1 else 0 := by
  let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  rw [monAug, NoGH.alpha_augProj, projVar_monomial]
  by_cases her : s.erase m = 0
  · rw [if_pos her, Polynomial.coeff_X_pow]
    by_cases hsm : s m = 2 ^ k
    · have hseq : s = Finsupp.single m (2 ^ k) := by
        ext j; by_cases hjm : j = m
        · subst hjm; simp [hsm]
        · have := congrArg (fun f => f j) her
          simp [Finsupp.erase_ne hjm] at this
          simp [this, Finsupp.single_eq_of_ne (Ne.symm hjm)]
      rw [if_pos hsm.symm, if_pos hseq]
    · have hsne : s ≠ Finsupp.single m (2 ^ k) := by
        intro h; apply hsm; have := congrArg (fun f => f m) h; simpa using this
      rw [if_neg (Ne.symm hsm), if_neg hsne]
  · rw [if_neg her, Polynomial.coeff_zero]
    have hsne : s ≠ Finsupp.single m (2 ^ k) := by
      intro h; apply her; rw [h]; ext j
      by_cases hjm : j = m
      · subst hjm; simp
      · simp [Finsupp.erase_ne hjm, Finsupp.single_eq_of_ne (Ne.symm hjm)]
    rw [if_neg hsne]

private lemma alpha_mem_milnorSubalg_zero {n k : ℕ} {a : milnorAugIdeal}
    (ha : a.1 ∈ milnorSubalg n) :
    NoGH.alpha n k a = 0 := by
  have h := augProj_eq_sum_monAug a
  rw [h, map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul, smul_eq_mul, alpha_monAug, if_neg, mul_zero]
  intro heq
  have hsm := (mem_milnorSubalg_iff n a.1).mp ha s hs ⟨n + 1, Nat.succ_pos n⟩ (Nat.lt_succ_self n)
  rw [heq] at hsm
  simp at hsm

private lemma piSym_eq_zero_of_mem_subCobar3 {n k : ℕ} {z : CobarTerm 3} (hz : z ∈ subCobar3 n) :
    NoGH.piSym n k z = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a, b, c, ha, hb, hc, rfl⟩
    rw [NoGH.piSym_tmul, alpha_mem_milnorSubalg_zero ha, alpha_mem_milnorSubalg_zero hb,
      alpha_mem_milnorSubalg_zero hc]
    simp
  · simp
  · intro x y _ _ ihx ihy; simp [ihx, ihy]
  · intro r x _ ihx; simp [ihx]

private lemma sym_pow_two_eq {n : ℕ} (hn : 1 ≤ n)
    (hQn : AdamsQnInvariant n) (hTrans : AdamsTransgressiveCocycles)
    {w : CobarTerm 2} (hw : w ∈ subCobar2 (n + 1)) (hdiff : cobarDiff 2 w ∈ subCobar3 n)
    (a b : ℕ) :
    tensorCoeff (Finsupp.single ⟨n + 1, Nat.succ_pos n⟩ (2 ^ a))
      (Finsupp.single ⟨n + 1, Nat.succ_pos n⟩ (2 ^ b)) w =
    tensorCoeff (Finsupp.single ⟨n + 1, Nat.succ_pos n⟩ (2 ^ b))
      (Finsupp.single ⟨n + 1, Nat.succ_pos n⟩ (2 ^ a)) w := by
  let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  have hcoc : cobarDiff 1 (NoGH.psiSym n b w) = 0 := by
    rw [← NoGH.piSym_cobarDiff2 hw, piSym_eq_zero_of_mem_subCobar3 hdiff]
  rcases (H1H2Indep.step_h1_h2_indep n hn hQn hTrans).1
      (NoGH.psiSym n b w) (NoGH.psiSym_mem_subCobar1 hw) hcoc with ⟨I, hI⟩
  have hR : NoGH.alpha n a (TensorProduct.lid (ZMod 2) milnorAugIdeal (NoGH.psiSym n b w)) = 0 := by
    change NoGH.alpha n a ((TensorProduct.lid (ZMod 2) milnorAugIdeal).toLinearMap (NoGH.psiSym n b w)) = 0
    rw [hI, map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    change NoGH.alpha n a (TensorProduct.lid (ZMod 2) milnorAugIdeal ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i)) = 0
    rw [TensorProduct.lid_tmul, one_smul, NoGH.alpha_xiOnePowTwo hn]
  rcases exists_decomp_of_mem_subCobar2 hw with ⟨S, _, hw_eq, hmemS⟩
  have hL : NoGH.alpha n a (TensorProduct.lid (ZMod 2) milnorAugIdeal (NoGH.psiSym n b w)) =
      tensorCoeff (Finsupp.single m (2 ^ a)) (Finsupp.single m (2 ^ b)) w +
      tensorCoeff (Finsupp.single m (2 ^ b)) (Finsupp.single m (2 ^ a)) w := by
    have haux : NoGH.alpha n a (TensorProduct.lid (ZMod 2) milnorAugIdeal (NoGH.psiSym n b w)) =
        ∑ s₁ ∈ S, ∑ s₂ ∈ S, tensorCoeff s₁ s₂ w *
          ((if s₂ = Finsupp.single m (2 ^ b) then 1 else 0) *
            (if s₁ = Finsupp.single m (2 ^ a) then 1 else 0) +
           (if s₁ = Finsupp.single m (2 ^ b) then 1 else 0) *
            (if s₂ = Finsupp.single m (2 ^ a) then 1 else 0)) := by
      change NoGH.alpha n a ((TensorProduct.lid (ZMod 2) milnorAugIdeal).toLinearMap (NoGH.psiSym n b w)) = _
      conv_lhs => rw [hw_eq, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      rw [map_smul, map_smul, map_smul, smul_eq_mul, NoGH.psiSym_tmul, map_add, map_add,
        map_smul, map_smul, map_smul, map_smul]
      change tensorCoeff s₁ s₂ w *
        (NoGH.alpha n b (monAug s₂) * NoGH.alpha n a (TensorProduct.lid (ZMod 2) milnorAugIdeal ((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug s₁)) +
         NoGH.alpha n b (monAug s₁) * NoGH.alpha n a (TensorProduct.lid (ZMod 2) milnorAugIdeal ((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug s₂))) = _
      rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul, one_smul,
        alpha_monAug, alpha_monAug, alpha_monAug, alpha_monAug]
    rw [haux]
    have hsplit : (∑ s₁ ∈ S, ∑ s₂ ∈ S, tensorCoeff s₁ s₂ w *
          ((if s₂ = Finsupp.single m (2 ^ b) then 1 else 0) *
            (if s₁ = Finsupp.single m (2 ^ a) then 1 else 0) +
           (if s₁ = Finsupp.single m (2 ^ b) then 1 else 0) *
            (if s₂ = Finsupp.single m (2 ^ a) then 1 else 0))) =
        (∑ s₁ ∈ S, ∑ s₂ ∈ S, tensorCoeff s₁ s₂ w *
          ((if s₂ = Finsupp.single m (2 ^ b) then 1 else 0) *
            (if s₁ = Finsupp.single m (2 ^ a) then 1 else 0))) +
        (∑ s₁ ∈ S, ∑ s₂ ∈ S, tensorCoeff s₁ s₂ w *
          ((if s₁ = Finsupp.single m (2 ^ b) then 1 else 0) *
            (if s₂ = Finsupp.single m (2 ^ a) then 1 else 0))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s₂ _ => mul_add _ _ _
    rw [hsplit]
    congr 1
    · by_cases h1 : Finsupp.single m (2 ^ a) ∈ S ∧ Finsupp.single m (2 ^ b) ∈ S
      · rw [Finset.sum_eq_single (Finsupp.single m (2 ^ a))]
        · rw [Finset.sum_eq_single (Finsupp.single m (2 ^ b))]
          · simp
          · intro s₂ _ hne; simp [hne]
          · intro h; exact absurd h1.2 h
        · intro s₁ _ hne; apply Finset.sum_eq_zero; intro s₂ _; simp [hne]
        · intro h; exact absurd h1.1 h
      · have h0 : tensorCoeff (Finsupp.single m (2 ^ a)) (Finsupp.single m (2 ^ b)) w = 0 := by
          by_contra hne; exact h1 (hmemS _ _ hne)
        rw [h0]
        apply Finset.sum_eq_zero; intro s₁ hs₁
        apply Finset.sum_eq_zero; intro s₂ hs₂
        split_ifs with h2 h3
        · exact absurd ⟨h3 ▸ hs₁, h2 ▸ hs₂⟩ h1
        · simp
        · simp
        · simp
    · by_cases h1 : Finsupp.single m (2 ^ b) ∈ S ∧ Finsupp.single m (2 ^ a) ∈ S
      · rw [Finset.sum_eq_single (Finsupp.single m (2 ^ b))]
        · rw [Finset.sum_eq_single (Finsupp.single m (2 ^ a))]
          · simp
          · intro s₂ _ hne; simp [hne]
          · intro h; exact absurd h1.2 h
        · intro s₁ _ hne; apply Finset.sum_eq_zero; intro s₂ _; simp [hne]
        · intro h; exact absurd h1.1 h
      · have h0 : tensorCoeff (Finsupp.single m (2 ^ b)) (Finsupp.single m (2 ^ a)) w = 0 := by
          by_contra hne; exact h1 (hmemS _ _ hne)
        rw [h0]
        apply Finset.sum_eq_zero; intro s₁ hs₁
        apply Finset.sum_eq_zero; intro s₂ hs₂
        split_ifs with h2 h3
        · exact absurd ⟨h2 ▸ hs₁, h3 ▸ hs₂⟩ h1
        · simp
        · simp
        · simp
  rw [hL] at hR
  exact zmod2_eq_of_add_eq_zero hR

/-! ### `gHCocycle n (i + 1) i` reduction to `gHCocycle n i (n + 1 + i)` mod `δ²(subCobar2 n)` -/

private noncomputable def leftMulCobar2 (c : milnorAugIdeal) : CobarTerm 2 →ₗ[ZMod 2] CobarTerm 3 :=
  TensorProduct.map
    (TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
      (fun r a => (((r ⊗ₜ[ZMod 2] c) ⊗ₜ[ZMod 2] a) : CobarTerm 2))
      (fun r₁ r₂ a => by simp [TensorProduct.add_tmul])
      (fun r₁ r₂ a => by simp [TensorProduct.smul_tmul'])
      (fun r a₁ a₂ => by simp [TensorProduct.tmul_add])
      (fun r₁ r₂ a => by simp [TensorProduct.tmul_smul])))
    LinearMap.id

private lemma leftMulCobar2_tmul (c a b : milnorAugIdeal) :
    leftMulCobar2 c (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) =
      ((((1 : ZMod 2) ⊗ₜ[ZMod 2] c) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 3) := by
  rw [leftMulCobar2, TensorProduct.map_tmul, LinearMap.id_apply]
  erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]

private noncomputable def cobarCup1Right3 (c : milnorAugIdeal) : CobarTerm 3 →ₗ[ZMod 2] CobarTerm 3 :=
  TensorProduct.map (cobarCup1Right c) LinearMap.id +
  TensorProduct.map LinearMap.id (augMul.flip c)

private lemma cobarCup1Right_tmul (c a b : milnorAugIdeal) :
    cobarCup1Right c (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) =
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] augMul a c) ⊗ₜ[ZMod 2] b : CobarTerm 2) +
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] augMul b c : CobarTerm 2) := by
  rw [cobarCup1Right, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
    TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply, LinearMap.id_apply,
    LinearMap.flip_apply, LinearMap.flip_apply]

private lemma cobarCup1Right3_tmul (c a b d : milnorAugIdeal) :
    cobarCup1Right3 c ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] d : CobarTerm 3) =
      ((((1 : ZMod 2) ⊗ₜ[ZMod 2] augMul a c) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] d : CobarTerm 3) +
      ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] augMul b c) ⊗ₜ[ZMod 2] d : CobarTerm 3) +
      ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] augMul d c : CobarTerm 3) := by
  rw [cobarCup1Right3, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
    cobarCup1Right_tmul, TensorProduct.add_tmul, LinearMap.id_apply, LinearMap.id_apply]
  rfl

private lemma augProj_mul_aug (x : MilnorDual) (c : milnorAugIdeal) :
    augProj (x * c.1) = augMul (augProj x) c + milnorCounit x • c := by
  apply Subtype.ext
  have hc : milnorCounit c.1 = 0 := c.2
  change x * c.1 - algebraMap (ZMod 2) MilnorDual (milnorCounit (x * c.1)) =
    (x - algebraMap (ZMod 2) MilnorDual (milnorCounit x)) * c.1 + milnorCounit x • c.1
  rw [map_mul, hc, mul_zero, map_zero, sub_zero, sub_mul, Algebra.smul_def, sub_add_cancel]

set_option maxHeartbeats 800000 in
private lemma milnorBarComul_augMul_prim (a c : milnorAugIdeal)
    (hc : milnorComul c.1 = c.1 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] c.1) :
    milnorBarComul (augMul a c) =
      c ⊗ₜ[ZMod 2] a + a ⊗ₜ[ZMod 2] c +
      (TensorProduct.map (augMul.flip c) LinearMap.id) (milnorBarComul a) +
      (TensorProduct.map LinearMap.id (augMul.flip c)) (milnorBarComul a) := by
  change (TensorProduct.map augProj augProj) (milnorComul (a.1 * c.1)) = _
  rw [map_mul, hc, mul_add, map_add]
  let cL : MilnorDual ⊗[ZMod 2] MilnorDual →ₗ[ZMod 2] milnorAugIdeal :=
    TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
      (fun x y => milnorCounit x • augProj y)
      (fun x₁ x₂ y => by simp [add_smul])
      (fun r x y => by simp [mul_smul])
      (fun x y₁ y₂ => by simp [smul_add])
      (fun r x y => by dsimp only; rw [map_smul, smul_comm]))
  let cR : MilnorDual ⊗[ZMod 2] MilnorDual →ₗ[ZMod 2] milnorAugIdeal :=
    TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
      (fun x y => milnorCounit y • augProj x)
      (fun x₁ x₂ y => by simp [smul_add])
      (fun r x y => by dsimp only; rw [map_smul, smul_comm])
      (fun x y₁ y₂ => by simp [add_smul])
      (fun r x y => by simp [mul_smul]))
  have hsmul : ∀ (r : ZMod 2) (x y : milnorAugIdeal),
      (r • x) ⊗ₜ[ZMod 2] y = x ⊗ₜ[ZMod 2] (r • y) := fun r x y => by fin_cases r <;> simp
  have h1 : ∀ u : MilnorDual ⊗[ZMod 2] MilnorDual,
      (TensorProduct.map augProj augProj) (u * (c.1 ⊗ₜ[ZMod 2] 1)) =
        (TensorProduct.map (augMul.flip c) LinearMap.id) ((TensorProduct.map augProj augProj) u) +
        c ⊗ₜ[ZMod 2] cL u := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, TensorProduct.map_tmul,
        TensorProduct.map_tmul, TensorProduct.map_tmul, augProj_mul_aug, TensorProduct.add_tmul]
      congr 1
      erw [TensorProduct.lift.tmul]
      exact hsmul (milnorCounit x) c (augProj y)
    | add u₁ u₂ ih₁ ih₂ =>
      rw [add_mul, map_add, map_add, map_add, map_add, TensorProduct.tmul_add, ih₁, ih₂]; abel
  have h2 : ∀ u : MilnorDual ⊗[ZMod 2] MilnorDual,
      (TensorProduct.map augProj augProj) (u * (1 ⊗ₜ[ZMod 2] c.1)) =
        (TensorProduct.map LinearMap.id (augMul.flip c)) ((TensorProduct.map augProj augProj) u) +
        cR u ⊗ₜ[ZMod 2] c := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, TensorProduct.map_tmul,
        TensorProduct.map_tmul, TensorProduct.map_tmul, augProj_mul_aug, TensorProduct.tmul_add]
      congr 1
      erw [TensorProduct.lift.tmul]
      exact (hsmul (milnorCounit y) (augProj x) c).symm
    | add u₁ u₂ ih₁ ih₂ =>
      rw [add_mul, map_add, map_add, map_add, map_add, TensorProduct.add_tmul, ih₁, ih₂]; abel
  have hcL : cL (milnorComul a.1) = a := by
    apply Subtype.ext; apply MvPolynomial.ext; intro t
    by_cases ht : t = 0
    · subst ht
      rw [coeff_zero_eq_milnorCounit, coeff_zero_eq_milnorCounit,
        show milnorCounit (cL _).1 = 0 from (cL _).2, show milnorCounit a.1 = 0 from a.2]
    · have haux : ∀ u : MilnorDual ⊗[ZMod 2] MilnorDual,
          MvPolynomial.coeff t (cL u).1 = comulCoeff 0 t u := by
        intro u; induction u using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero, Submodule.coe_zero, MvPolynomial.coeff_zero]
        | tmul x y =>
          erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
          rw [comulCoeff_tmul, coeff_zero_eq_milnorCounit]
          change MvPolynomial.coeff t (milnorCounit x • (augProj y).1) = _
          rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_augProj_of_ne_zero ht]
        | add u₁ u₂ ih₁ ih₂ =>
          rw [map_add, map_add, Submodule.coe_add, MvPolynomial.coeff_add, ih₁, ih₂]
      rw [haux, comulCoeff_zero_left]
  have hcR : cR (milnorComul a.1) = a := by
    apply Subtype.ext; apply MvPolynomial.ext; intro t
    by_cases ht : t = 0
    · subst ht
      rw [coeff_zero_eq_milnorCounit, coeff_zero_eq_milnorCounit,
        show milnorCounit (cR _).1 = 0 from (cR _).2, show milnorCounit a.1 = 0 from a.2]
    · have haux : ∀ u : MilnorDual ⊗[ZMod 2] MilnorDual,
          MvPolynomial.coeff t (cR u).1 = comulCoeff t 0 u := by
        intro u; induction u using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero, Submodule.coe_zero, MvPolynomial.coeff_zero]
        | tmul x y =>
          erw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
          rw [comulCoeff_tmul, coeff_zero_eq_milnorCounit]
          change MvPolynomial.coeff t (milnorCounit y • (augProj x).1) = _
          rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_augProj_of_ne_zero ht, mul_comm]
        | add u₁ u₂ ih₁ ih₂ =>
          rw [map_add, map_add, Submodule.coe_add, MvPolynomial.coeff_add, ih₁, ih₂]
      rw [haux, comulCoeff_zero_right]
  rw [h1, h2, hcL, hcR]
  change _ = c ⊗ₜ[ZMod 2] a + a ⊗ₜ[ZMod 2] c +
    (TensorProduct.map (augMul.flip c) LinearMap.id) ((TensorProduct.map augProj augProj) (milnorComul a.1)) +
    (TensorProduct.map LinearMap.id (augMul.flip c)) ((TensorProduct.map augProj augProj) (milnorComul a.1))
  abel

set_option maxHeartbeats 800000 in
private lemma cobarDiff2_cobarCup1Right_prim (c : milnorAugIdeal)
    (hc : milnorComul c.1 = c.1 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] c.1) (z : CobarTerm 2) :
    cobarDiff 2 (cobarCup1Right c z) =
      (z ⊗ₜ[ZMod 2] c : CobarTerm 3) + leftMulCobar2 c z + cobarCup1Right3 c (cobarDiff 2 z) := by
  have hpure : ∀ a b : milnorAugIdeal,
      cobarDiff 2 (cobarCup1Right c (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2)) =
        ((((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c : CobarTerm 3) +
        leftMulCobar2 c (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) +
        cobarCup1Right3 c (cobarDiff 2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2)) := by
    intro a b
    rw [cobarCup1Right_tmul, map_add, leftMulCobar2_tmul]
    let assoc1 := (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
    let assoc2 := (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
    have hL_aux : ∀ (v : milnorAugIdeal) (t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal),
        cobarCup1Right3 c ((assoc1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] t)) ⊗ₜ[ZMod 2] v : CobarTerm 3) =
          ((assoc1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] (TensorProduct.map (augMul.flip c) LinearMap.id t))) ⊗ₜ[ZMod 2] v) +
          ((assoc1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] (TensorProduct.map LinearMap.id (augMul.flip c) t))) ⊗ₜ[ZMod 2] v) +
          ((assoc1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] t)) ⊗ₜ[ZMod 2] augMul v c) := by
      intro v t
      induction t using TensorProduct.induction_on with
      | zero =>
        rw [map_zero, map_zero, TensorProduct.tmul_zero, LinearEquiv.map_zero,
          TensorProduct.zero_tmul, TensorProduct.zero_tmul, map_zero, add_zero, add_zero]
      | tmul x y =>
        have h1 : assoc1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] (x ⊗ₜ[ZMod 2] y)) = ((1 : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y :=
          TensorProduct.assoc_symm_tmul (1 : ZMod 2) x y
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul, h1,
          TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul, cobarCup1Right3_tmul]
        rfl
      | add t₁ t₂ ih₁ ih₂ =>
        rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, TensorProduct.tmul_add,
          LinearEquiv.map_add, LinearEquiv.map_add, LinearEquiv.map_add,
          TensorProduct.add_tmul, TensorProduct.add_tmul, TensorProduct.add_tmul,
          TensorProduct.add_tmul, map_add, ih₁, ih₂]; abel
    have hR_aux : ∀ (u : milnorAugIdeal) (t : milnorAugIdeal ⊗[ZMod 2] milnorAugIdeal),
        cobarCup1Right3 c (assoc2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] u : CobarTerm 1) ⊗ₜ[ZMod 2] t)) =
          assoc2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] augMul u c : CobarTerm 1) ⊗ₜ[ZMod 2] t) +
          assoc2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] u : CobarTerm 1) ⊗ₜ[ZMod 2]
            (TensorProduct.map (augMul.flip c) LinearMap.id t)) +
          assoc2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] u : CobarTerm 1) ⊗ₜ[ZMod 2]
            (TensorProduct.map LinearMap.id (augMul.flip c) t)) := by
      intro u t
      induction t using TensorProduct.induction_on with
      | zero =>
        rw [map_zero, map_zero, TensorProduct.tmul_zero, TensorProduct.tmul_zero,
          LinearEquiv.map_zero, map_zero, add_zero, add_zero]
      | tmul x y =>
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul,
          TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul,
          TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul, cobarCup1Right3_tmul]
        rfl
      | add t₁ t₂ ih₁ ih₂ =>
        rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add,
          TensorProduct.tmul_add, TensorProduct.tmul_add,
          LinearEquiv.map_add, LinearEquiv.map_add, LinearEquiv.map_add, LinearEquiv.map_add,
          map_add, ih₁, ih₂]; abel
    have hd2 : ∀ x y : milnorAugIdeal,
        cobarDiff 2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] x) ⊗ₜ[ZMod 2] y : CobarTerm 2) =
          ((assoc1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul x)) ⊗ₜ[ZMod 2] y : CobarTerm 3) +
          assoc2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] x : CobarTerm 1) ⊗ₜ[ZMod 2] milnorBarComul y) := by
      intro x y
      change ((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] x : CobarTerm 1)) ⊗ₜ[ZMod 2] y : CobarTerm 3) + _ = _
      rw [cobarDiff1_tmul]; rfl
    rw [hd2, hd2, hd2, map_add, hL_aux, hR_aux,
      milnorBarComul_augMul_prim a c hc, milnorBarComul_augMul_prim b c hc]
    dsimp only [assoc1, assoc2]
    simp only [TensorProduct.tmul_add, LinearEquiv.map_add, TensorProduct.add_tmul,
      TensorProduct.assoc_symm_tmul]
    have h_alg : ∀ (L X A1 A2 B0 A0 R B1 B2 : CobarTerm 3),
        X + X = 0 →
        (((L + X + A1 + A2) + B0) + (A0 + (X + R + B1 + B2))) =
        R + L + ((A1 + A2 + A0) + (B0 + B1 + B2)) := by
      intro L X A1 A2 B0 A0 R B1 B2 hX
      have : (((L + X + A1 + A2) + B0) + (A0 + (X + R + B1 + B2))) =
          (X + X) + (R + L + ((A1 + A2 + A0) + (B0 + B1 + B2))) := by abel
      rw [this, hX, zero_add]
    exact h_alg _ _ _ _ _ _ _ _ _ (add_self_zmod2 _)
  induction z using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero, TensorProduct.zero_tmul, add_zero]
  | tmul u b =>
    rw [cobarTerm1_eq_one_tmul u]
    exact hpure (TensorProduct.lid (ZMod 2) milnorAugIdeal u) b
  | add z₁ z₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, map_add, map_add, TensorProduct.add_tmul, ih₁, ih₂]; abel

private lemma tensor_add_pow_two (x y : TensorProduct (ZMod 2) MilnorDual MilnorDual) (m : ℕ) :
    (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [pow_succ, pow_mul, ihm, pow_mul, pow_mul]
    have h2 : (2 : TensorProduct (ZMod 2) MilnorDual MilnorDual) = 0 := by
      have : (2 : TensorProduct (ZMod 2) MilnorDual MilnorDual) = algebraMap (ZMod 2) _ 2 := by rw [map_ofNat]
      rw [this, show (2 : ZMod 2) = 0 by decide, map_zero]
    calc (x ^ (2 ^ m) + y ^ (2 ^ m)) ^ 2
        = (x ^ (2 ^ m)) ^ 2 + (y ^ (2 ^ m)) ^ 2 + 2 * (x ^ (2 ^ m) * y ^ (2 ^ m)) := by ring
      _ = (x ^ (2 ^ m)) ^ 2 + (y ^ (2 ^ m)) ^ 2 := by rw [h2, zero_mul, add_zero]

private lemma tensor_sum_pow_two {ι : Type*} (s : Finset ι)
    (f : ι → TensorProduct (ZMod 2) MilnorDual MilnorDual) (k : ℕ) :
    (∑ j ∈ s, f j) ^ (2 ^ k) = ∑ j ∈ s, (f j) ^ (2 ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero k (by decide : (2 : ℕ) ≠ 0))]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact tensor_add_pow_two _ _ k

set_option maxHeartbeats 800000 in
private lemma milnorBarComul_xiSuccPowTwo_succ (n i : ℕ) :
    milnorBarComul (xiSuccPowTwo (n + 1) i) =
      ∑ r ∈ Finset.Ico 1 (n + 2),
        augProj (xi (n + 2 - r) ^ (2 ^ (r + i))) ⊗ₜ[ZMod 2] augProj (xi r ^ (2 ^ i)) := by
  have hdef : milnorBarComul (xiSuccPowTwo (n + 1) i) =
      (TensorProduct.map augProj augProj) (milnorComul (xi (n + 2) ^ (2 ^ i))) := rfl
  rw [hdef, map_pow, xi_pos (Nat.succ_pos (n + 1)), milnorComul, MvPolynomial.aeval_X]
  simp only [PNat.mk_coe]
  rw [tensor_sum_pow_two, map_sum]
  have hsplit : Finset.range (n + 2 + 1) = insert 0 (insert (n + 2) (Finset.Ico 1 (n + 2))) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have h0 : (TensorProduct.map augProj augProj)
      (((xi (n + 2 - 0) ^ 2 ^ 0) ⊗ₜ[ZMod 2] xi 0) ^ (2 ^ i)) = 0 := by
    rw [Algebra.TensorProduct.tmul_pow, xi_zero, one_pow, TensorProduct.map_tmul, augProj_one,
      TensorProduct.tmul_zero]
  have htop : (TensorProduct.map augProj augProj)
      (((xi (n + 2 - (n + 2)) ^ 2 ^ (n + 2)) ⊗ₜ[ZMod 2] xi (n + 2)) ^ (2 ^ i)) = 0 := by
    rw [Algebra.TensorProduct.tmul_pow, Nat.sub_self, xi_zero, one_pow, one_pow,
      TensorProduct.map_tmul, augProj_one, TensorProduct.zero_tmul]
  rw [h0, htop, zero_add, zero_add]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Algebra.TensorProduct.tmul_pow, ← pow_mul, ← pow_add, TensorProduct.map_tmul]

private lemma gCocycle_one_eq (i : ℕ) : gCocycle 1 i = hPairCocycle i (i + 1) := by
  rw [gCocycle, cobarDiff1_tmul, hPairCocycle]
  have hbar1 : milnorBarComul (xiSuccPowTwo 1 i) = xiOnePowTwo (i + 1) ⊗ₜ[ZMod 2] xiOnePowTwo i := by
    have h := milnorBarComul_xiSuccPowTwo_succ 0 i
    rw [show Finset.Ico 1 (0 + 2) = {1} by decide, Finset.sum_singleton] at h
    rw [h]
    congr 1
    · rw [show 0 + 2 - 1 = 1 by decide, show 1 + i = i + 1 by omega]
      exact augProj_subtype (xiOnePowTwo (i + 1))
    · exact augProj_subtype (xiOnePowTwo i)
  rw [hbar1, TensorProduct.assoc_symm_tmul]

private lemma milnorComul_xiOnePowTwo (k : ℕ) :
    milnorComul (xiOnePowTwo k).1 =
      (xiOnePowTwo k).1 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xiOnePowTwo k).1 := by
  have hpow : ∀ (x y : TensorProduct (ZMod 2) MilnorDual MilnorDual) (m : ℕ),
      (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m) := by
    intro x y m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_mul, ih, pow_mul, pow_mul]
      have h2 : (2 : TensorProduct (ZMod 2) MilnorDual MilnorDual) = 0 := by
        have : (2 : TensorProduct (ZMod 2) MilnorDual MilnorDual) =
            algebraMap (ZMod 2) _ 2 := by rw [map_ofNat]
        rw [this, show (2 : ZMod 2) = 0 by decide, map_zero]
      calc (x ^ (2 ^ m) + y ^ (2 ^ m)) ^ 2
          = (x ^ (2 ^ m)) ^ 2 + (y ^ (2 ^ m)) ^ 2 + 2 * (x ^ (2 ^ m) * y ^ (2 ^ m)) := by ring
        _ = (x ^ (2 ^ m)) ^ 2 + (y ^ (2 ^ m)) ^ 2 := by rw [h2, zero_mul, add_zero]
  change milnorComul (xi 1 ^ (2 ^ k)) = _
  rw [map_pow, milnorComul_xi_one, hpow,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]
  rfl

private lemma cobarMul_two_one (u : CobarTerm 2) (v : milnorAugIdeal) :
    cobarMul 2 1 u ((1 : ZMod 2) ⊗ₜ[ZMod 2] v : CobarTerm 1) = (u ⊗ₜ[ZMod 2] v : CobarTerm 3) := by
  change TensorProduct.map (TensorProduct.rid (ZMod 2) (CobarTerm 2)).toLinearMap LinearMap.id
    ((u ⊗ₜ[ZMod 2] (1 : ZMod 2)) ⊗ₜ[ZMod 2] v) = (u ⊗ₜ[ZMod 2] v : CobarTerm 3)
  rw [TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul, one_smul,
    LinearMap.id_apply]

private lemma cobarCup1Right_mem_subCobar2 {n : ℕ} {c : milnorAugIdeal} (hc : c.1 ∈ milnorSubalg n)
    {z : CobarTerm 2} (hz : z ∈ subCobar2 n) :
    cobarCup1Right c z ∈ subCobar2 n := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    rw [cobarCup1Right_tmul]
    exact Submodule.add_mem _
      (Submodule.subset_span ⟨augMul a c, b, Subalgebra.mul_mem _ ha hc, hb, rfl⟩)
      (Submodule.subset_span ⟨a, augMul b c, ha, Subalgebra.mul_mem _ hb hc, rfl⟩)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ ihx ihy; rw [map_add]; exact Submodule.add_mem _ ihx ihy
  · intro r x _ ihx; rw [map_smul]; exact Submodule.smul_mem _ r ihx

set_option maxHeartbeats 800000 in
private lemma gHCocycle_adj_eq {n : ℕ} (hn : 1 ≤ n) (hTrans : AdamsTransgressiveCocycles) (i : ℕ) :
    ∃ u ∈ subCobar2 n,
      gHCocycle n (i + 1) i + gHCocycle n i (n + 1 + i) = cobarDiff 2 u := by
  -- From g_{n+1, i} = [ξ_{n+1}^{2^{i+1}} | ξ_1^{2^i}] + [ξ_1^{2^{n+1+i}} | ξ_{n+1}^{2^i}] + u_mid
  -- with u_mid ∈ subCobar2 n and δ²(g_{n+1, i}) = 0.
  have hbar := milnorBarComul_xiSuccPowTwo_succ n i
  let assoc1 := (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
  have hg_sum : gCocycle (n + 1) i =
      ∑ r ∈ Finset.Ico 1 (n + 2),
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProj (xi (n + 2 - r) ^ (2 ^ (r + i)))) ⊗ₜ[ZMod 2]
          augProj (xi r ^ (2 ^ i)) : CobarTerm 2) := by
    rw [gCocycle, cobarDiff1_tmul, hbar, TensorProduct.tmul_sum]
    rw [← LinearEquiv.coe_toLinearMap, map_sum]
    refine Finset.sum_congr rfl fun r _ => by
      rw [LinearEquiv.coe_toLinearMap]; exact TensorProduct.assoc_symm_tmul (1 : ZMod 2) _ _
  have hIco : Finset.Ico 1 (n + 2) = insert 1 (insert (n + 1) (Finset.Ico 2 (n + 1))) := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have h1_not : (1 : ℕ) ∉ insert (n + 1) (Finset.Ico 2 (n + 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  have hn1_not : (n + 1 : ℕ) ∉ Finset.Ico 2 (n + 1) := by
    simp only [Finset.mem_Ico]; omega
  rw [hIco, Finset.sum_insert h1_not, Finset.sum_insert hn1_not] at hg_sum
  have haug_xi : ∀ (k e : ℕ) (hk : 1 ≤ k),
      augProj (xi k ^ (2 ^ e)) = xiSuccPowTwo (k - 1) e := by
    intro k e hk
    apply Subtype.ext
    have hkeq : k - 1 + 1 = k := by omega
    change xi k ^ (2 ^ e) - algebraMap (ZMod 2) MilnorDual (milnorCounit (xi k ^ (2 ^ e))) =
      xi (k - 1 + 1) ^ (2 ^ e)
    rw [hkeq, map_pow, xi_pos (by omega), milnorCounit_xi_pos,
      zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)), map_zero, sub_zero]
  let u_mid : CobarTerm 2 := ∑ r ∈ Finset.Ico 2 (n + 1),
    (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProj (xi (n + 2 - r) ^ (2 ^ (r + i)))) ⊗ₜ[ZMod 2]
      augProj (xi r ^ (2 ^ i)) : CobarTerm 2)
  have hu_mid_mem : u_mid ∈ subCobar2 n := by
    refine Submodule.sum_mem _ fun r hr => ?_
    rw [Finset.mem_Ico] at hr
    refine Submodule.subset_span ⟨_, _, ?_, ?_, rfl⟩
    · rw [haug_xi (n + 2 - r) (r + i) (by omega)]
      exact Subalgebra.pow_mem _ (xi_mem_milnorSubalg (by omega) (by omega)) _
    · rw [haug_xi r i (by omega)]
      exact Subalgebra.pow_mem _ (xi_mem_milnorSubalg (by omega) (by omega)) _
  have hterm1 : (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProj (xi (n + 2 - 1) ^ (2 ^ (1 + i)))) ⊗ₜ[ZMod 2]
        augProj (xi 1 ^ (2 ^ i)) : CobarTerm 2) =
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n (i + 1)) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2) := by
    rw [show n + 2 - 1 = n + 1 by omega, show 1 + i = i + 1 by omega,
      haug_xi (n + 1) (i + 1) (by omega), haug_xi 1 i (le_refl 1)]
    rfl
  have hterm2 : (((1 : ZMod 2) ⊗ₜ[ZMod 2] augProj (xi (n + 2 - (n + 1)) ^ (2 ^ (n + 1 + i)))) ⊗ₜ[ZMod 2]
        augProj (xi (n + 1) ^ (2 ^ i)) : CobarTerm 2) =
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo (n + 1 + i)) ⊗ₜ[ZMod 2] xiSuccPowTwo n i : CobarTerm 2) := by
    rw [show n + 2 - (n + 1) = 1 by omega,
      haug_xi 1 (n + 1 + i) (le_refl 1), haug_xi (n + 1) i (by omega)]
    rfl
  have hd_t1 : cobarDiff 2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n (i + 1)) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2) =
      gHCocycle n (i + 1) i := by
    change ((gCocycle n (i + 1)) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 3) +
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n (i + 1)) ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo i))) = _
    rw [milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero, add_zero,
      gHCocycle, cobarMul_two_one]
  have hd_t2 : cobarDiff 2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo (n + 1 + i)) ⊗ₜ[ZMod 2] xiSuccPowTwo n i : CobarTerm 2) =
      leftMulCobar2 (xiOnePowTwo (n + 1 + i)) (gCocycle n i) := by
    have h1_zero : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo (n + 1 + i) : CobarTerm 1) = 0 := by
      rw [cobarDiff1_tmul, milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero]
    change ((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo (n + 1 + i) : CobarTerm 1)) ⊗ₜ[ZMod 2]
        xiSuccPowTwo n i : CobarTerm 3) +
      ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo (n + 1 + i)) ⊗ₜ[ZMod 2] milnorBarComul (xiSuccPowTwo n i))) = _
    rw [h1_zero, TensorProduct.zero_tmul, zero_add, gCocycle, cobarDiff1_tmul]
    generalize milnorBarComul (xiSuccPowTwo n i) = t
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero, LinearEquiv.map_zero,
        LinearEquiv.map_zero, map_zero]
    | tmul x y =>
      rw [TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul, leftMulCobar2_tmul]
    | add t₁ t₂ ih₁ ih₂ =>
      rw [TensorProduct.tmul_add, TensorProduct.tmul_add, LinearEquiv.map_add, LinearEquiv.map_add,
        map_add, ih₁, ih₂]
  have hcoc := hTrans.g_cocycle (n + 1) i
  rw [hg_sum, hterm1, hterm2, map_add, map_add, hd_t1, hd_t2] at hcoc
  change gHCocycle n (i + 1) i +
    (leftMulCobar2 (xiOnePowTwo (n + 1 + i)) (gCocycle n i) + cobarDiff 2 u_mid) = 0 at hcoc
  have hcup := cobarDiff2_cobarCup1Right_prim (xiOnePowTwo (n + 1 + i))
    (milnorComul_xiOnePowTwo (n + 1 + i)) (gCocycle n i)
  rw [hTrans.g_cocycle n i, map_zero, add_zero, ← cobarMul_two_one, ← gHCocycle] at hcup
  refine ⟨u_mid + cobarCup1Right (xiOnePowTwo (n + 1 + i)) (gCocycle n i),
    Submodule.add_mem _ hu_mid_mem
      (cobarCup1Right_mem_subCobar2 (xiOnePowTwo_mem_milnorSubalg hn _) (hTrans.g_mem n i hn)), ?_⟩
  rw [map_add, hcup]
  have hcancel1 : leftMulCobar2 (xiOnePowTwo (n + 1 + i)) (gCocycle n i) +
      leftMulCobar2 (xiOnePowTwo (n + 1 + i)) (gCocycle n i) = 0 := add_self_zmod2 _
  have hcancel2 : cobarDiff 2 u_mid + cobarDiff 2 u_mid = 0 := add_self_zmod2 _
  calc gHCocycle n (i + 1) i + gHCocycle n i (n + 1 + i)
      = (gHCocycle n (i + 1) i + (leftMulCobar2 (xiOnePowTwo (n + 1 + i)) (gCocycle n i) + cobarDiff 2 u_mid)) +
        (cobarDiff 2 u_mid + (gHCocycle n i (n + 1 + i) + leftMulCobar2 (xiOnePowTwo (n + 1 + i)) (gCocycle n i))) := by
          have : (gHCocycle n (i + 1) i + (leftMulCobar2 (xiOnePowTwo (n + 1 + i)) (gCocycle n i) + cobarDiff 2 u_mid)) +
              (cobarDiff 2 u_mid + (gHCocycle n i (n + 1 + i) + leftMulCobar2 (xiOnePowTwo (n + 1 + i)) (gCocycle n i))) =
              gHCocycle n (i + 1) i + gHCocycle n i (n + 1 + i) +
              (leftMulCobar2 (xiOnePowTwo (n + 1 + i)) (gCocycle n i) + leftMulCobar2 (xiOnePowTwo (n + 1 + i)) (gCocycle n i)) +
              (cobarDiff 2 u_mid + cobarDiff 2 u_mid) := by abel
          rw [this, hcancel1, hcancel2, add_zero, add_zero]
    _ = cobarDiff 2 u_mid + (gHCocycle n i (n + 1 + i) + leftMulCobar2 (xiOnePowTwo (n + 1 + i)) (gCocycle n i)) := by
          rw [hcoc, zero_add]

/-! ### Degree-`D` pure polynomial 2-cocycle classification via `SubCobarBaseQ1.theorem_base_q1.h2_span` -/

set_option maxHeartbeats 800000 in
open Classical in
private lemma pure_poly_cocycle_decomp {D : ℕ} (hD : 2 ≤ D) (c : ℕ → ℕ → ZMod 2)
    (hcoc : ∀ p q r : ℕ, 0 < p → 0 < q → 0 < r → p + q + r = D →
      (Nat.choose (p + q) p : ZMod 2) * c (p + q) r +
      (Nat.choose (q + r) q : ZMod 2) * c p (q + r) = 0)
    (hsym : ∀ a b : ℕ, a < b → 2 ^ a + 2 ^ b = D → c (2 ^ a) (2 ^ b) = c (2 ^ b) (2 ^ a)) :
    ∃ (lam mu : ZMod 2), ∀ p q : ℕ, 0 < p → 0 < q → p + q = D →
      c p q = lam * (Nat.choose D p : ZMod 2) +
        (if ∃ k : ℕ, p = 2 ^ k ∧ q = 2 ^ k then mu else 0) := by
  let z1 : CobarTerm 2 := ∑ p ∈ Finset.Ioo 0 D,
    (c p (D - p)) • (((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 p)) ⊗ₜ[ZMod 2]
      monAug (Finsupp.single 1 (D - p)) : CobarTerm 2)
  have hz1_mem : z1 ∈ subCobar2 1 := by
    refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, _, monAug_mem_milnorSubalg (fun k hk => by
          have hne : (1 : ℕ+) ≠ k := by intro h; rw [← h] at hk; simp at hk
          exact Finsupp.single_eq_of_ne hne),
        monAug_mem_milnorSubalg (fun k hk => by
          have hne : (1 : ℕ+) ≠ k := by intro h; rw [← h] at hk; simp at hk
          exact Finsupp.single_eq_of_ne hne), rfl⟩)
  -- Show cobarDiff 2 z1 = 0 by showing tensorCoeff3 vanishes everywhere on z1, or direct computation!
  have hcomul_xi1_pow : ∀ k : ℕ, 0 < k →
      milnorBarComul (monAug (Finsupp.single 1 k)) =
        ∑ r ∈ Finset.Ioo 0 k, (Nat.choose k r : ZMod 2) •
          (monAug (Finsupp.single 1 r) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 (k - r))) := by
    intro k hk
    have hne : Finsupp.single (1 : ℕ+) k ≠ 0 := by
      intro h; have := congrArg (fun f => f 1) h; simp at this; omega
    have hmon : MvPolynomial.monomial (Finsupp.single (1 : ℕ+) k) (1 : ZMod 2) = xi 1 ^ k := by
      rw [xi_pos Nat.one_pos, MvPolynomial.X_pow_eq_monomial]; rfl
    change (TensorProduct.map augProj augProj) (milnorComul (monAug (Finsupp.single 1 k)).1) = _
    rw [milnorComul_monAug hne, hmon, map_pow, milnorComul_xi_one, add_pow, map_sum]
    have hrange : Finset.range (k + 1) = insert 0 (insert k (Finset.Ioo 0 k)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
    rw [hrange, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    have h0 : (TensorProduct.map augProj augProj)
        ((xi 1 ⊗ₜ[ZMod 2] (1 : MilnorDual)) ^ 0 * ((1 : MilnorDual) ⊗ₜ[ZMod 2] xi 1) ^ (k - 0) *
          (Nat.choose k 0 : TensorProduct (ZMod 2) MilnorDual MilnorDual)) = 0 := by
      rw [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Algebra.TensorProduct.tmul_pow, one_pow, TensorProduct.map_tmul, augProj_one,
        TensorProduct.zero_tmul]
    have hk' : (TensorProduct.map augProj augProj)
        ((xi 1 ⊗ₜ[ZMod 2] (1 : MilnorDual)) ^ k * ((1 : MilnorDual) ⊗ₜ[ZMod 2] xi 1) ^ (k - k) *
          (Nat.choose k k : TensorProduct (ZMod 2) MilnorDual MilnorDual)) = 0 := by
      rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
        Algebra.TensorProduct.tmul_pow, one_pow, TensorProduct.map_tmul, augProj_one,
        TensorProduct.tmul_zero]
    rw [h0, hk', zero_add, zero_add]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hnat : ∀ (c : ℕ) (x : TensorProduct (ZMod 2) MilnorDual MilnorDual),
        x * (c : TensorProduct (ZMod 2) MilnorDual MilnorDual) = (c : ZMod 2) • x := by
      intro c x; rw [mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
    rw [hnat, map_smul, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      one_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      TensorProduct.map_tmul]
    have h1' : xi 1 ^ r = MvPolynomial.monomial (Finsupp.single (1 : ℕ+) r) (1 : ZMod 2) := by
      rw [xi_pos Nat.one_pos, MvPolynomial.X_pow_eq_monomial]; rfl
    have h2' : xi 1 ^ (k - r) = MvPolynomial.monomial (Finsupp.single (1 : ℕ+) (k - r)) (1 : ZMod 2) := by
      rw [xi_pos Nat.one_pos, MvPolynomial.X_pow_eq_monomial]; rfl
    rw [h1', h2']; rfl
  have hz1_coc : cobarDiff 2 z1 = 0 := by
    let assoc1 := (TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
    let assoc2 := (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
    have hd2 : ∀ p ∈ Finset.Ioo 0 D,
        cobarDiff 2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 p)) ⊗ₜ[ZMod 2]
          monAug (Finsupp.single 1 (D - p)) : CobarTerm 2) =
        (∑ r ∈ Finset.Ioo 0 p, (Nat.choose p r : ZMod 2) •
          ((((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 r)) ⊗ₜ[ZMod 2]
            monAug (Finsupp.single 1 (p - r))) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 (D - p)) : CobarTerm 3)) +
        (∑ r ∈ Finset.Ioo 0 (D - p), (Nat.choose (D - p) r : ZMod 2) •
          ((((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 p)) ⊗ₜ[ZMod 2]
            monAug (Finsupp.single 1 r)) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 (D - p - r)) : CobarTerm 3)) := by
      intro p hp
      rw [Finset.mem_Ioo] at hp
      change ((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 p) : CobarTerm 1)) ⊗ₜ[ZMod 2]
          monAug (Finsupp.single 1 (D - p)) : CobarTerm 3) +
        (assoc2 (((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 p) : CobarTerm 1) ⊗ₜ[ZMod 2]
          milnorBarComul (monAug (Finsupp.single 1 (D - p))))) = _
      rw [cobarDiff1_tmul, hcomul_xi1_pow p hp.1, hcomul_xi1_pow (D - p) (by omega)]
      congr 1
      · rw [TensorProduct.tmul_sum]
        erw [map_sum assoc1.toLinearMap]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [TensorProduct.tmul_smul, map_smul, TensorProduct.smul_tmul',
          LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul]
      · rw [TensorProduct.tmul_sum]
        erw [map_sum assoc2.toLinearMap]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [TensorProduct.tmul_smul, map_smul, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul]
    rw [map_sum]
    have hrew : (∑ p ∈ Finset.Ioo 0 D, cobarDiff 2 ((c p (D - p)) •
          (((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 p)) ⊗ₜ[ZMod 2]
            monAug (Finsupp.single 1 (D - p)) : CobarTerm 2))) =
        (∑ p ∈ Finset.Ioo 0 D, ∑ r ∈ Finset.Ioo 0 p,
          (c p (D - p) * (Nat.choose p r : ZMod 2)) •
            ((((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 r)) ⊗ₜ[ZMod 2]
              monAug (Finsupp.single 1 (p - r))) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 (D - p)) : CobarTerm 3)) +
        (∑ p ∈ Finset.Ioo 0 D, ∑ r ∈ Finset.Ioo 0 (D - p),
          (c p (D - p) * (Nat.choose (D - p) r : ZMod 2)) •
            ((((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 p)) ⊗ₜ[ZMod 2]
              monAug (Finsupp.single 1 r)) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 (D - p - r)) : CobarTerm 3)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [map_smul, hd2 p hp, smul_add, Finset.smul_sum, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => by rw [mul_smul]
      · refine Finset.sum_congr rfl fun r _ => by rw [mul_smul]
    rw [hrew, Finset.sum_sigma', Finset.sum_sigma']
    -- Reindex first sum by (r, p - r) and second sum by (p, r) onto pairs (a, b) with 0 < a, 0 < b, a + b < D
    let T : Finset (ℕ × ℕ) := (Finset.Ioo 0 D ×ˢ Finset.Ioo 0 D).filter (fun ab => ab.1 + ab.2 < D)
    have hL : (∑ x ∈ (Finset.Ioo 0 D).sigma (fun p => Finset.Ioo 0 p),
        (c x.1 (D - x.1) * (Nat.choose x.1 x.2 : ZMod 2)) •
          ((((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 x.2)) ⊗ₜ[ZMod 2]
            monAug (Finsupp.single 1 (x.1 - x.2))) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 (D - x.1)) : CobarTerm 3)) =
        ∑ ab ∈ T, (c (ab.1 + ab.2) (D - (ab.1 + ab.2)) * (Nat.choose (ab.1 + ab.2) ab.1 : ZMod 2)) •
          ((((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 ab.1)) ⊗ₜ[ZMod 2]
            monAug (Finsupp.single 1 ab.2)) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 (D - (ab.1 + ab.2))) : CobarTerm 3) := by
      refine Finset.sum_bij (fun x _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_sigma, Finset.mem_Ioo, T, Finset.mem_filter, Finset.mem_product] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_sigma, Finset.mem_Ioo] at hx₁ hx₂
        simp only [Prod.mk.injEq] at heq
        exact Sigma.ext (by omega) (heq_of_eq heq.1)
      · intro ab hab
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo] at hab
        refine ⟨⟨ab.1 + ab.2, ab.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_Ioo]; omega
        · dsimp only; exact Prod.ext rfl (by omega)
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_Ioo] at hx
        rw [show x.2 + (x.1 - x.2) = x.1 by omega]
    have hR : (∑ x ∈ (Finset.Ioo 0 D).sigma (fun p => Finset.Ioo 0 (D - p)),
        (c x.1 (D - x.1) * (Nat.choose (D - x.1) x.2 : ZMod 2)) •
          ((((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 x.1)) ⊗ₜ[ZMod 2]
            monAug (Finsupp.single 1 x.2)) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 (D - x.1 - x.2)) : CobarTerm 3)) =
        ∑ ab ∈ T, (c ab.1 (D - ab.1) * (Nat.choose (D - ab.1) ab.2 : ZMod 2)) •
          ((((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 ab.1)) ⊗ₜ[ZMod 2]
            monAug (Finsupp.single 1 ab.2)) ⊗ₜ[ZMod 2] monAug (Finsupp.single 1 (D - (ab.1 + ab.2))) : CobarTerm 3) := by
      refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_sigma, Finset.mem_Ioo, T, Finset.mem_filter, Finset.mem_product] at hx ⊢; omega
      · intro x₁ _ x₂ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Sigma.ext heq.1 (heq_of_eq heq.2)
      · intro ab hab
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo] at hab
        refine ⟨⟨ab.1, ab.2⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_Ioo]; omega
      · intro x _; rw [Nat.sub_sub]
    rw [hL, hR, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro ab hab
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo] at hab
    rcases hab with ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, habD⟩
    rw [← add_smul]
    have hzero := hcoc ab.1 ab.2 (D - (ab.1 + ab.2)) ha1 hb1 (by omega) (by omega)
    rw [show ab.2 + (D - (ab.1 + ab.2)) = D - ab.1 by omega] at hzero
    rw [mul_comm (c (ab.1 + ab.2) _), mul_comm (c ab.1 _), hzero, zero_smul]
  -- Apply theorem_base_q1.h2_span to z1!
  rcases SubCobarBaseQ1.theorem_base_q1.h2_span z1 hz1_mem hz1_coc with ⟨sQ1, uQ1, huQ1, hspan⟩
  let lam : ZMod 2 := MvPolynomial.coeff (Finsupp.single 1 D) (TensorProduct.lid (ZMod 2) milnorAugIdeal uQ1).1
  let mu : ZMod 2 :=
    if h : ∃ k : ℕ, 2 ^ k + 2 ^ k = D then
      c (2 ^ h.choose) (2 ^ h.choose)
    else 0
  -- First compute tensorCoeff (single 1 p) (single 1 q) on both sides of hspan
  have hcoeff_eq : ∀ p q : ℕ, 0 < p → 0 < q → p + q = D →
      c p q = (∑ x ∈ sQ1, tensorCoeff (Finsupp.single 1 p) (Finsupp.single 1 q) (adamsH2Cocycle 1 x)) +
        lam * (Nat.choose D p : ZMod 2) := by
    intro p q hp hq hpq
    have hp_ne : Finsupp.single (1 : ℕ+) p ≠ 0 := by intro h; have := congrArg (fun f => f 1) h; simp at this; omega
    have hq_ne : Finsupp.single (1 : ℕ+) q ≠ 0 := by intro h; have := congrArg (fun f => f 1) h; simp at this; omega
    have hL : tensorCoeff (Finsupp.single 1 p) (Finsupp.single 1 q) z1 = c p q := by
      rw [map_sum, Finset.sum_eq_single p]
      · rw [map_smul, smul_eq_mul, tensorCoeff_tmul, coeff_monAug hp_ne, coeff_monAug hq_ne,
          if_pos rfl, show D - p = q by omega, if_pos rfl, mul_one, mul_one]
      · intro r _ hne
        rw [map_smul, smul_eq_mul, tensorCoeff_tmul, coeff_monAug hp_ne,
          if_neg (fun h => hne (by have := congrArg (fun f => f 1) h; simpa using this)),
          zero_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_Ioo.mpr ⟨hp, by omega⟩) h
    have hR_u : tensorCoeff (Finsupp.single 1 p) (Finsupp.single 1 q) (cobarDiff 1 uQ1) =
        lam * (Nat.choose D p : ZMod 2) := by
      have hu_mem : (TensorProduct.lid (ZMod 2) milnorAugIdeal uQ1).1 ∈ milnorSubalg 1 :=
        (subCobar1_mem_iff 1 uQ1).mp huQ1
      rw [cobarTerm1_eq_one_tmul uQ1, tensorCoeff_cobarDiff1 hp_ne hq_ne]
      let a := TensorProduct.lid (ZMod 2) milnorAugIdeal uQ1
      have hpa : a.1 = ∑ s ∈ a.1.support, MvPolynomial.monomial s (MvPolynomial.coeff s a.1) := a.1.as_sum
      conv_lhs => rw [hpa, map_sum, map_sum]
      have hterm : ∀ s ∈ a.1.support,
          comulCoeff (Finsupp.single 1 p) (Finsupp.single 1 q)
            (milnorComul (MvPolynomial.monomial s (MvPolynomial.coeff s a.1))) =
          if s = Finsupp.single 1 D then (MvPolynomial.coeff s a.1) * (Nat.choose D p : ZMod 2) else 0 := by
        intro s hs
        have hsm : s = Finsupp.single 1 (s 1) := by
          ext k; by_cases hk1 : k = 1
          · subst hk1; simp
          · have hk1' : (k : ℕ) ≠ 1 := fun h => hk1 (Subtype.ext h)
            have hkpos : 0 < (k : ℕ) := k.pos
            have hkgt : 1 < (k : ℕ) := by omega
            rw [(mem_milnorSubalg_iff 1 a.1).mp hu_mem s hs k hkgt, Finsupp.single_eq_of_ne (Ne.symm hk1)]
        have hsmul : MvPolynomial.monomial s (MvPolynomial.coeff s a.1) =
            (MvPolynomial.coeff s a.1) • (xi 1 ^ (s 1)) := by
          rw [hsm, xi_pos Nat.one_pos, MvPolynomial.X_pow_eq_monomial]
          ext t; simp [MvPolynomial.coeff_monomial]
        rw [hsmul, map_smul, map_smul, smul_eq_mul, map_pow, milnorComul_xi_one, add_pow, map_sum]
        by_cases hsD : s 1 = D
        · have hseq : s = Finsupp.single 1 D := by rw [hsm, hsD]
          rw [if_pos hseq]
          congr 1
          rw [Finset.sum_eq_single p]
          · have hnat : ∀ (c : ℕ) (x : TensorProduct (ZMod 2) MilnorDual MilnorDual),
                x * (c : TensorProduct (ZMod 2) MilnorDual MilnorDual) = (c : ZMod 2) • x := by
              intro c x; rw [mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
            have h1p : (⟨1, Nat.one_pos⟩ : ℕ+) = 1 := rfl
            rw [hnat, map_smul, smul_eq_mul, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
              one_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, comulCoeff_tmul,
              xi_pos Nat.one_pos, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, h1p, hsD, show D - p = q by omega,
              if_pos rfl, if_pos rfl, mul_one, mul_one]
          · intro r _ hne
            have hnat : ∀ (c : ℕ) (x : TensorProduct (ZMod 2) MilnorDual MilnorDual),
                x * (c : TensorProduct (ZMod 2) MilnorDual MilnorDual) = (c : ZMod 2) • x := by
              intro c x; rw [mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
            rw [hnat, map_smul, smul_eq_mul, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
              one_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, comulCoeff_tmul,
              xi_pos Nat.one_pos, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
              if_neg (fun h => hne (by have := congrArg (fun f => f 1) h; simpa using this)),
              zero_mul, mul_zero]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · have hsne : s ≠ Finsupp.single 1 D := by
            intro h; apply hsD; rw [h]; simp
          rw [if_neg hsne]
          have hsum0 : (∑ r ∈ Finset.range (s 1 + 1),
              comulCoeff (Finsupp.single 1 p) (Finsupp.single 1 q)
                ((xi 1 ⊗ₜ[ZMod 2] (1 : MilnorDual)) ^ r * ((1 : MilnorDual) ⊗ₜ[ZMod 2] xi 1) ^ (s 1 - r) *
                  (Nat.choose (s 1) r : TensorProduct (ZMod 2) MilnorDual MilnorDual))) = 0 := by
            apply Finset.sum_eq_zero; intro r hr
            have hnat : ∀ (c : ℕ) (x : TensorProduct (ZMod 2) MilnorDual MilnorDual),
                x * (c : TensorProduct (ZMod 2) MilnorDual MilnorDual) = (c : ZMod 2) • x := by
              intro c x; rw [mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
            have h1p : (⟨1, Nat.one_pos⟩ : ℕ+) = 1 := rfl
            rw [hnat, map_smul, smul_eq_mul, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
              one_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, comulCoeff_tmul,
              xi_pos Nat.one_pos, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, h1p]
            by_cases hrp : r = p
            · subst hrp
              have hne2 : Finsupp.single (1 : ℕ+) (s 1 - r) ≠ Finsupp.single 1 q := by
                intro h; apply hsD; have := congrArg (fun f => f 1) h; simp at this
                have := Finset.mem_range.mp hr; omega
              rw [if_neg hne2, mul_zero, mul_zero]
            · have hne1 : Finsupp.single (1 : ℕ+) r ≠ Finsupp.single 1 p := by
                intro h; apply hrp; have := congrArg (fun f => f 1) h; simpa using this
              rw [if_neg hne1, zero_mul, mul_zero]
          rw [hsum0, mul_zero]
      rw [Finset.sum_congr rfl hterm]
      by_cases hD_supp : Finsupp.single 1 D ∈ a.1.support
      · rw [Finset.sum_eq_single (Finsupp.single 1 D), if_pos rfl]
        · intro s _ hne; rw [if_neg hne]
        · intro h; exact absurd hD_supp h
      · have hlam0 : lam = 0 := MvPolynomial.not_mem_support_iff.mp hD_supp
        rw [hlam0, zero_mul]
        apply Finset.sum_eq_zero; intro s hs
        rw [if_neg (fun h => hD_supp (by rwa [← h]))]
    have htot := congrArg (tensorCoeff (Finsupp.single 1 p) (Finsupp.single 1 q)) hspan
    rw [hL, map_add, map_sum, hR_u] at htot
    exact htot
  -- Now evaluate tensorCoeff (single 1 p) (single 1 q) on adamsH2Cocycle 1 x!
  have hQ1_eval : ∀ (p q : ℕ) (x : AdamsH2Idx),
      tensorCoeff (Finsupp.single 1 p) (Finsupp.single 1 q) (adamsH2Cocycle 1 x) =
        match x with
        | .g i => if p = 2 ^ (i + 1) ∧ q = 2 ^ i then 1 else 0
        | .hh i j _ _ => if p = 2 ^ j ∧ q = 2 ^ i then 1 else 0 := by
    intro p q x
    have hcoeff_xi1 : ∀ (r a : ℕ),
        MvPolynomial.coeff (Finsupp.single 1 r) (xiOnePowTwo a).1 = if r = 2 ^ a then 1 else 0 := by
      intro r a
      change MvPolynomial.coeff (Finsupp.single 1 r) (xi 1 ^ (2 ^ a)) = _
      have h1p : (⟨1, Nat.one_pos⟩ : ℕ+) = 1 := rfl
      rw [xi_pos Nat.one_pos, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, h1p]
      by_cases h : r = 2 ^ a
      · rw [if_pos (by rw [h]), if_pos h]
      · rw [if_neg (fun heq => h (by have := congrArg (fun f => f 1) heq; simpa using this.symm)),
          if_neg h]
    cases x with
    | g i =>
      dsimp only [adamsH2Cocycle]
      rw [gCocycle_one_eq, hPairCocycle, tensorCoeff_tmul, hcoeff_xi1, hcoeff_xi1]
      by_cases h1 : p = 2 ^ (i + 1) <;> by_cases h2 : q = 2 ^ i <;> simp [h1, h2]
    | hh i j _ _ =>
      dsimp only [adamsH2Cocycle]
      rw [hPairCocycle, tensorCoeff_tmul, hcoeff_xi1, hcoeff_xi1]
      by_cases h1 : p = 2 ^ j <;> by_cases h2 : q = 2 ^ i <;> simp [h1, h2]
  -- Show no x ∈ sQ1 with i < j and 2^i + 2^j = D can exist (using hsym!)
  have hno_strict : ∀ p q : ℕ, 0 < p → 0 < q → p + q = D →
      (¬ ∃ k : ℕ, p = 2 ^ k ∧ q = 2 ^ k) →
      (∑ x ∈ sQ1, tensorCoeff (Finsupp.single 1 p) (Finsupp.single 1 q) (adamsH2Cocycle 1 x)) = 0 := by
    intro p q hp hq hpq hnot_eq
    by_cases hp_lt : p < q
    · apply Finset.sum_eq_zero; intro x _
      rw [hQ1_eval]
      cases x with
      | g i =>
        dsimp only; rw [if_neg]
        rintro ⟨rfl, rfl⟩
        have : 2 ^ i < 2 ^ (i + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self i)
        omega
      | hh i j hle _ =>
        dsimp only; rw [if_neg]
        rintro ⟨rfl, rfl⟩
        have : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) hle
        omega
    · by_cases hpeq : p = q
      · apply Finset.sum_eq_zero; intro x _
        rw [hQ1_eval]
        cases x with
        | g i =>
          dsimp only; rw [if_neg]; rintro ⟨rfl, rfl⟩
          have : 2 ^ i < 2 ^ (i + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self i)
          omega
        | hh i j _ _ =>
          dsimp only; rw [if_neg]; rintro ⟨rfl, rfl⟩
          have : i = j := Nat.pow_right_injective (by decide : 1 < 2) hpeq.symm
          subst this; exact hnot_eq ⟨i, rfl, rfl⟩
      · -- q < p: if p = 2^b and q = 2^a with a < b, use hsym a b!
        have hqlt : q < p := by omega
        by_cases hpow : ∃ a b : ℕ, a < b ∧ p = 2 ^ b ∧ q = 2 ^ a
        · rcases hpow with ⟨a, b, hab, rfl, rfl⟩
          have h1 := hcoeff_eq (2 ^ b) (2 ^ a) hp hq hpq
          have h2 := hcoeff_eq (2 ^ a) (2 ^ b) hq hp (by omega)
          have h0 : (∑ x ∈ sQ1, tensorCoeff (Finsupp.single 1 (2 ^ a)) (Finsupp.single 1 (2 ^ b)) (adamsH2Cocycle 1 x)) = 0 := by
            apply Finset.sum_eq_zero; intro x _
            rw [hQ1_eval]
            cases x with
            | g i =>
              dsimp only; rw [if_neg]; rintro ⟨h1', h2'⟩
              have : 2 ^ i < 2 ^ (i + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self i)
              omega
            | hh i j hle _ =>
              dsimp only; rw [if_neg]; rintro ⟨h1', h2'⟩
              have : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) hle
              omega
          rw [h0, zero_add] at h2
          have hch_eq : Nat.choose D (2 ^ b) = Nat.choose D (2 ^ a) := by
            rw [show 2 ^ a = D - 2 ^ b by omega]
            exact (Nat.choose_symm (by omega)).symm
          have hsym_ab := hsym a b hab (by omega)
          rw [← hsym_ab, h2, hch_eq] at h1
          have hcancel := add_self_zmod2 (lam * (Nat.choose D (2 ^ a) : ZMod 2))
          calc (∑ x ∈ sQ1, tensorCoeff (Finsupp.single 1 (2 ^ b)) (Finsupp.single 1 (2 ^ a)) (adamsH2Cocycle 1 x))
              = (∑ x ∈ sQ1, tensorCoeff (Finsupp.single 1 (2 ^ b)) (Finsupp.single 1 (2 ^ a)) (adamsH2Cocycle 1 x)) +
                (lam * (Nat.choose D (2 ^ a) : ZMod 2) + lam * (Nat.choose D (2 ^ a) : ZMod 2)) := by
                  rw [hcancel, add_zero]
            _ = ((∑ x ∈ sQ1, tensorCoeff (Finsupp.single 1 (2 ^ b)) (Finsupp.single 1 (2 ^ a)) (adamsH2Cocycle 1 x)) +
                lam * (Nat.choose D (2 ^ a) : ZMod 2)) + lam * (Nat.choose D (2 ^ a) : ZMod 2) := by abel
            _ = lam * (Nat.choose D (2 ^ a) : ZMod 2) + lam * (Nat.choose D (2 ^ a) : ZMod 2) := by rw [← h1]
            _ = 0 := hcancel
        · apply Finset.sum_eq_zero; intro x _
          rw [hQ1_eval]
          cases x with
          | g i =>
            dsimp only; rw [if_neg]; rintro ⟨rfl, rfl⟩
            exact hpow ⟨i, i + 1, Nat.lt_succ_self i, rfl, rfl⟩
          | hh i j hle _ =>
            dsimp only; rw [if_neg]; rintro ⟨rfl, rfl⟩
            have hlt : i < j := by
              by_contra hge
              have : i = j := by omega
              subst this; omega
            exact hpow ⟨i, j, hlt, rfl, rfl⟩
  refine ⟨lam, mu, ?_⟩
  intro p q hp hq hpq
  by_cases heq2 : ∃ k : ℕ, p = 2 ^ k ∧ q = 2 ^ k
  · rcases heq2 with ⟨k, rfl, rfl⟩
    rw [if_pos ⟨k, rfl, rfl⟩]
    have hD2 : ∃ k' : ℕ, 2 ^ k' + 2 ^ k' = D := ⟨k, hpq⟩
    have hmu : mu = c (2 ^ k) (2 ^ k) := by
      dsimp only [mu]
      rw [dif_pos hD2]
      have hk_eq : hD2.choose = k := by
        have h1 : 2 ^ (hD2.choose + 1) = 2 ^ (k + 1) := by
          have := hD2.choose_spec
          rw [pow_succ, pow_succ]; omega
        have := Nat.pow_right_injective (by decide : 1 < 2) h1
        omega
      rw [hk_eq]
    have hch0 : (Nat.choose D (2 ^ k) : ZMod 2) = 0 := by
      rw [show D = 2 * 2 ^ k by omega]
      have h2k : Nat.choose (2 * 2 ^ k) (2 ^ k) = 2 * Nat.choose (2 * 2 ^ k - 1) (2 ^ k - 1) := by
        have hpos : 0 < 2 ^ k := pow_pos (by decide) k
        have h := Nat.succ_mul_choose_eq (2 * 2 ^ k - 1) (2 ^ k - 1)
        simp only [Nat.succ_eq_add_one] at h
        rw [show 2 * 2 ^ k - 1 + 1 = 2 * 2 ^ k by omega,
          show 2 ^ k - 1 + 1 = 2 ^ k by omega] at h
        have hmul : 2 ^ k * Nat.choose (2 * 2 ^ k) (2 ^ k) =
            2 ^ k * (2 * Nat.choose (2 * 2 ^ k - 1) (2 ^ k - 1)) := by
          linarith
        exact Nat.eq_of_mul_eq_mul_left hpos hmul
      rw [h2k, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
    rw [hmu, hch0, mul_zero, zero_add]
  · rw [if_neg heq2, add_zero, hcoeff_eq p q hp hq hpq, hno_strict p q hp hq hpq heq2, zero_add]

/-! ### Top-degree `fWitness n k` coefficient formula -/

private lemma fWitness_mem_subCobar2 {n : ℕ} (hn : 1 ≤ n) (hTrans : AdamsTransgressiveCocycles) (k : ℕ) :
    fWitness n k ∈ subCobar2 (n + 1) := by
  rw [fWitness]
  refine Submodule.add_mem _
    (Submodule.subset_span ⟨_, _, xiSuccPowTwo_mem_milnorSubalg n k, xiSuccPowTwo_mem_milnorSubalg n k, rfl⟩)
    ?_
  rw [cobarCup1_21, TensorProduct.lid_tmul, one_smul]
  have hg_sub : gCocycle n k ∈ subCobar2 (n + 1) := by
    refine Submodule.span_mono ?_ (hTrans.g_mem n k hn)
    rintro _ ⟨a, b, ha, hb, rfl⟩
    refine ⟨a, b, ?_, ?_, rfl⟩
    · rw [mem_milnorSubalg_iff] at ha ⊢
      intro s hs j hj; exact ha s hs j (by omega)
    · rw [mem_milnorSubalg_iff] at hb ⊢
      intro s hs j hj; exact hb s hs j (by omega)
  exact cobarCup1Right_mem_subCobar2 (xiSuccPowTwo_mem_milnorSubalg n k) hg_sub

private lemma tensorCoeff_fWitness_ge {n : ℕ} (hn : 1 ≤ n) (hTrans : AdamsTransgressiveCocycles)
    (k : ℕ) {s₁ s₂ : ℕ+ →₀ ℕ}
    (hge : 2 ^ (k + 1) ≤ s₁ ⟨n + 1, Nat.succ_pos n⟩ + s₂ ⟨n + 1, Nat.succ_pos n⟩) :
    tensorCoeff s₁ s₂ (fWitness n k) =
      if s₁ = Finsupp.single ⟨n + 1, Nat.succ_pos n⟩ (2 ^ k) ∧
         s₂ = Finsupp.single ⟨n + 1, Nat.succ_pos n⟩ (2 ^ k) then 1 else 0 := by
  let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  change 2 ^ (k + 1) ≤ s₁ m + s₂ m at hge
  rw [fWitness, map_add, cobarCup1_21, TensorProduct.lid_tmul, one_smul]
  have hcup_zero : tensorCoeff s₁ s₂ (cobarCup1Right (xiSuccPowTwo n k) (gCocycle n k)) = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (hTrans.g_mem n k hn)
    · rintro _ ⟨a, b, ha, hb, rfl⟩
      rw [cobarCup1Right_tmul, map_add, tensorCoeff_tmul, tensorCoeff_tmul]
      have h1 : MvPolynomial.coeff s₂ b.1 = 0 ∨ MvPolynomial.coeff s₁ (augMul a (xiSuccPowTwo n k)).1 = 0 := by
        by_cases hs2m : 0 < s₂ m
        · left; by_contra hne
          have := (mem_milnorSubalg_iff n b.1).mp hb s₂ (MvPolynomial.mem_support_iff.mpr hne) m (Nat.lt_succ_self n)
          omega
        · right; by_contra hne
          change MvPolynomial.coeff s₁ (a.1 * xi (n + 1) ^ (2 ^ k)) ≠ 0 at hne
          rw [xi_pos (Nat.succ_pos n), MvPolynomial.X_pow_eq_monomial] at hne
          rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hne)) with
            ⟨t₁, ht₁, t₂, ht₂, hsum⟩
          have ht1m := (mem_milnorSubalg_iff n a.1).mp ha t₁ ht₁ m (Nat.lt_succ_self n)
          rw [MvPolynomial.support_monomial, if_neg (by decide : (1 : ZMod 2) ≠ 0), Finset.mem_singleton] at ht₂
          subst ht₂
          have hm' : (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = m := rfl
          have hs1m : s₁ m = 2 ^ k := by rw [← hsum, hm']; simp [ht1m]
          have : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
          have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
          omega
      have h2 : MvPolynomial.coeff s₁ a.1 = 0 ∨ MvPolynomial.coeff s₂ (augMul b (xiSuccPowTwo n k)).1 = 0 := by
        by_cases hs1m : 0 < s₁ m
        · left; by_contra hne
          have := (mem_milnorSubalg_iff n a.1).mp ha s₁ (MvPolynomial.mem_support_iff.mpr hne) m (Nat.lt_succ_self n)
          omega
        · right; by_contra hne
          change MvPolynomial.coeff s₂ (b.1 * xi (n + 1) ^ (2 ^ k)) ≠ 0 at hne
          rw [xi_pos (Nat.succ_pos n), MvPolynomial.X_pow_eq_monomial] at hne
          rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hne)) with
            ⟨t₁, ht₁, t₂, ht₂, hsum⟩
          have ht1m := (mem_milnorSubalg_iff n b.1).mp hb t₁ ht₁ m (Nat.lt_succ_self n)
          rw [MvPolynomial.support_monomial, if_neg (by decide : (1 : ZMod 2) ≠ 0), Finset.mem_singleton] at ht₂
          subst ht₂
          have hm' : (⟨n.succ, Nat.succ_pos n⟩ : ℕ+) = m := rfl
          have hs2m : s₂ m = 2 ^ k := by rw [← hsum, hm']; simp [ht1m]
          have : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
          have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
          omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
    · simp
    · intro x y _ _ ihx ihy; simp [ihx, ihy]
    · intro r x _ ihx; simp [ihx]
  rw [hcup_zero, add_zero, tensorCoeff_tmul]
  have hxi : (xiSuccPowTwo n k).1 = MvPolynomial.monomial (Finsupp.single m (2 ^ k)) (1 : ZMod 2) := by
    change xi (n + 1) ^ (2 ^ k) = _
    rw [xi_pos (Nat.succ_pos n), MvPolynomial.X_pow_eq_monomial]
  rw [hxi, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  dsimp only [m]
  by_cases h1 : s₁ = Finsupp.single ⟨n + 1, Nat.succ_pos n⟩ (2 ^ k) <;>
    by_cases h2 : s₂ = Finsupp.single ⟨n + 1, Nat.succ_pos n⟩ (2 ^ k) <;>
    simp [eq_comm, h1, h2]

/-! ### Main Descent Theorem (`subCobar2_descent`) -/

/-- Helper: adding a single `adamsH3Cocycle n x` (with `x ≠ .triple t`) into a `Finset AdamsH3Idx`
modulo `ZMod 2` (symmetric difference). -/
private lemma add_h3_symmDiff {n : ℕ} (S : Finset AdamsH3Idx)
    (hS : ∀ x ∈ S, ∀ t, x ≠ .triple t) (x₀ : AdamsH3Idx) (hx₀ : ∀ t, x₀ ≠ .triple t) :
    ∃ S' : Finset AdamsH3Idx,
      (∀ x ∈ S', ∀ t, x ≠ .triple t) ∧
      (∑ x ∈ S, adamsH3Cocycle n x) + adamsH3Cocycle n x₀ = ∑ x ∈ S', adamsH3Cocycle n x := by
  classical
  by_cases hmem : x₀ ∈ S
  · refine ⟨S.erase x₀, fun x hx => hS x (Finset.mem_of_mem_erase hx), ?_⟩
    rw [← Finset.add_sum_erase S (adamsH3Cocycle n) hmem]
    calc adamsH3Cocycle n x₀ + ∑ x ∈ S.erase x₀, adamsH3Cocycle n x + adamsH3Cocycle n x₀
        = (adamsH3Cocycle n x₀ + adamsH3Cocycle n x₀) + ∑ x ∈ S.erase x₀, adamsH3Cocycle n x := by abel
      _ = ∑ x ∈ S.erase x₀, adamsH3Cocycle n x := by rw [add_self_zmod2, zero_add]
  · refine ⟨insert x₀ S, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact hx₀
      · exact hS x h
    · rw [Finset.sum_insert hmem, add_comm]

private lemma add_h3_finset_symmDiff {n : ℕ} (S₁ S₂ : Finset AdamsH3Idx)
    (hS₁ : ∀ x ∈ S₁, ∀ t, x ≠ .triple t) (hS₂ : ∀ x ∈ S₂, ∀ t, x ≠ .triple t) :
    ∃ S' : Finset AdamsH3Idx,
      (∀ x ∈ S', ∀ t, x ≠ .triple t) ∧
      (∑ x ∈ S₁, adamsH3Cocycle n x) + (∑ x ∈ S₂, adamsH3Cocycle n x) =
        ∑ x ∈ S', adamsH3Cocycle n x := by
  classical
  induction S₂ using Finset.induction_on with
  | empty => exact ⟨S₁, hS₁, by simp⟩
  | @insert a s ha ih =>
    rcases ih (fun x hx => hS₂ x (Finset.mem_insert_of_mem hx)) with ⟨S_mid, hS_mid, hmid⟩
    rcases add_h3_symmDiff (n := n) S_mid hS_mid a (hS₂ a (Finset.mem_insert_self a s)) with
      ⟨S', hS', heq⟩
    refine ⟨S', hS', ?_⟩
    rw [Finset.sum_insert ha]
    calc (∑ x ∈ S₁, adamsH3Cocycle n x) + (adamsH3Cocycle n a + ∑ x ∈ s, adamsH3Cocycle n x)
        = ((∑ x ∈ S₁, adamsH3Cocycle n x) + ∑ x ∈ s, adamsH3Cocycle n x) + adamsH3Cocycle n a := by abel
      _ = (∑ x ∈ S_mid, adamsH3Cocycle n x) + adamsH3Cocycle n a := by rw [hmid]
      _ = ∑ x ∈ S', adamsH3Cocycle n x := heq

set_option maxHeartbeats 1600000 in
/-- Core induction on `D`: any `w ∈ subCobar2 (n + 1)` of `ξ_{n+1}`-degree `≤ D` with
`cobarDiff 2 w ∈ subCobar3 n` has `cobarDiff 2 w = cobarDiff 2 w₀ + ∑ x ∈ S, adamsH3Cocycle n x`
for some `w₀ ∈ subCobar2 n` and `S` containing only `.f` and `.gh` indices. -/
private lemma subCobar2_descent_aux {n : ℕ} (hn : 1 ≤ n)
    (hQn : AdamsQnInvariant n) (hTrans : AdamsTransgressiveCocycles) :
    ∀ D : ℕ, ∀ w ∈ subCobar2 (n + 1),
      (∀ s₁ s₂ : ℕ+ →₀ ℕ,
        D < s₁ ⟨n + 1, Nat.succ_pos n⟩ + s₂ ⟨n + 1, Nat.succ_pos n⟩ → tensorCoeff s₁ s₂ w = 0) →
      cobarDiff 2 w ∈ subCobar3 n →
      ∃ w₀ ∈ subCobar2 n, ∃ S : Finset AdamsH3Idx,
        (∀ x ∈ S, ∀ t, x ≠ .triple t) ∧
        cobarDiff 2 w = cobarDiff 2 w₀ + ∑ x ∈ S, adamsH3Cocycle n x := by
  classical
  let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  intro D
  induction D with
  | zero =>
    intro w hw hD _
    exact ⟨w, mem_subCobar2_of_tensorCoeff_zero hw hD, ∅, by simp, by simp⟩
  | succ D' ih =>
    intro w hw hD hdiff
    let D := D' + 1
    change ∀ s₁ s₂ : ℕ+ →₀ ℕ, D < s₁ m + s₂ m → tensorCoeff s₁ s₂ w = 0 at hD
    rcases exists_decomp_of_mem_subCobar2 hw with ⟨S, hS, hw_eq, hmemS⟩
    -- Step 1: Kill s₁ m = 0, s₂ = single m D by adding cobarDiff 1 [u₁]
    let S0 := S.filter (fun s => s m = 0)
    let u₁ : milnorAugIdeal :=
      ∑ t ∈ S0, (tensorCoeff t (Finsupp.single m D) w) • monAug (t + Finsupp.single m D)
    have hu₁_mem : ((1 : ZMod 2) ⊗ₜ[ZMod 2] u₁ : CobarTerm 1) ∈ subCobar1 (n + 1) := by
      refine Submodule.subset_span ⟨u₁, ?_, rfl⟩
      dsimp only [u₁]
      rw [Submodule.coe_sum]
      refine Subalgebra.sum_mem _ fun t ht => ?_
      rw [Submodule.coe_smul]
      refine Subalgebra.smul_mem _ ?_ _
      apply monAug_mem_milnorSubalg
      intro k hk
      have hkm : k ≠ m := by intro h; subst h; dsimp [m] at hk; omega
      simp [(hS t (Finset.mem_filter.mp ht).1).2 k hk, Finsupp.single_eq_of_ne (Ne.symm hkm)]
    let w₁ : CobarTerm 2 := w + cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] u₁ : CobarTerm 1)
    have hw₁_mem : w₁ ∈ subCobar2 (n + 1) :=
      Submodule.add_mem _ hw (cobarDiff1_mem_subCobar2 hu₁_mem)
    have hw₁_diff : cobarDiff 2 w₁ = cobarDiff 2 w := by
      rw [map_add, cobarDiff2_cobarDiff1, add_zero]
    have hw₁_D : ∀ s₁ s₂ : ℕ+ →₀ ℕ, D < s₁ m + s₂ m → tensorCoeff s₁ s₂ w₁ = 0 := by
      intro s₁ s₂ hgt
      rw [map_add, hD s₁ s₂ hgt, zero_add]
      by_cases hs1 : s₁ = 0
      · subst hs1
        have : ∀ z : CobarTerm 2, tensorCoeff 0 s₂ z = 0 := fun z => by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul u b =>
            rw [cobarTerm1_eq_one_tmul u, tensorCoeff_tmul, coeff_zero_eq_milnorCounit,
              show milnorCounit (TensorProduct.lid (ZMod 2) milnorAugIdeal u).1 = 0 from
                (TensorProduct.lid (ZMod 2) milnorAugIdeal u).2, zero_mul]
          | add x y ix iy => simp [ix, iy]
        exact this _
      · by_cases hs2 : s₂ = 0
        · subst hs2
          have : ∀ z : CobarTerm 2, tensorCoeff s₁ 0 z = 0 := fun z => by
            induction z using TensorProduct.induction_on with
            | zero => simp
            | tmul u b =>
              rw [cobarTerm1_eq_one_tmul u, tensorCoeff_tmul, coeff_zero_eq_milnorCounit,
                show milnorCounit b.1 = 0 from b.2, mul_zero]
            | add x y ix iy => simp [ix, iy]
          exact this _
        · rw [tensorCoeff_cobarDiff1 hs1 hs2]
          dsimp only [u₁]
          rw [Submodule.coe_sum, map_sum, map_sum]
          apply Finset.sum_eq_zero; intro t ht
          have htne : t + Finsupp.single m D ≠ 0 := by
            intro h; have := congrArg (fun f => f m) h; simp [D] at this
          rw [Submodule.coe_smul, map_smul, map_smul, smul_eq_mul, milnorComul_monAug htne]
          have htm : (t + Finsupp.single m D) m = D := by
            simp [(Finset.mem_filter.mp ht).2]
          rw [comulCoeff_monomial_lt (n := n) (fun k hk => by
              have hkm : k ≠ m := by intro h; subst h; dsimp [m] at hk; omega
              simp [(hS t (Finset.mem_filter.mp ht).1).2 k hk, Finsupp.single_eq_of_ne (Ne.symm hkm)])
            (by change (t + Finsupp.single m D) m < s₁ m + s₂ m; omega), mul_zero]
    have hstep1 : ∀ s₁ : ℕ+ →₀ ℕ, s₁ m = 0 → tensorCoeff s₁ (Finsupp.single m D) w₁ = 0 := by
      intro s₁ hs1m
      by_cases hs1 : s₁ = 0
      · subst hs1
        have : ∀ z : CobarTerm 2, tensorCoeff 0 (Finsupp.single m D) z = 0 := fun z => by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul u b =>
            rw [cobarTerm1_eq_one_tmul u, tensorCoeff_tmul, coeff_zero_eq_milnorCounit,
              show milnorCounit (TensorProduct.lid (ZMod 2) milnorAugIdeal u).1 = 0 from
                (TensorProduct.lid (ZMod 2) milnorAugIdeal u).2, zero_mul]
          | add x y ix iy => simp [ix, iy]
        exact this _
      · have hs2_ne : Finsupp.single m D ≠ 0 := by
          intro h; have := congrArg (fun f => f m) h; simp [D] at this
        rw [map_add, tensorCoeff_cobarDiff1 hs1 hs2_ne]
        dsimp only [u₁]
        rw [Submodule.coe_sum, map_sum, map_sum]
        have hterm : ∀ t ∈ S0,
            comulCoeff s₁ (Finsupp.single m D) (milnorComul (((tensorCoeff t (Finsupp.single m D) w) •
              monAug (t + Finsupp.single m D)).1)) =
            if t = s₁ then tensorCoeff t (Finsupp.single m D) w else 0 := by
          intro t ht
          have htne : t + Finsupp.single m D ≠ 0 := by
            intro h; have := congrArg (fun f => f m) h; simp [D] at this
          have htm0 : t m = 0 := (Finset.mem_filter.mp ht).2
          rw [Submodule.coe_smul, map_smul, map_smul, smul_eq_mul, milnorComul_monAug htne,
            comulCoeff_monomial_eq (n := n) (fun k hk => by
              have hkm : k ≠ m := by intro h; subst h; dsimp [m] at hk; omega
              simp [(hS t (Finset.mem_filter.mp ht).1).2 k hk, Finsupp.single_eq_of_ne (Ne.symm hkm)])
              (by change s₁ m + (Finsupp.single m D) m = (t + Finsupp.single m D) m; simp [hs1m, htm0])]
          have her1 : s₁.erase m = s₁ := by
            ext k; by_cases hkm : k = m
            · subst hkm; simp [hs1m]
            · simp [Finsupp.erase_ne hkm]
          have her2 : (Finsupp.single m D).erase m = 0 := by
            ext k; by_cases hkm : k = m
            · subst hkm; simp
            · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
          have hert : (t + Finsupp.single m D).erase m = t := by
            ext k; by_cases hkm : k = m
            · subst hkm; simp [htm0]
            · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
          rw [hs1m, Nat.choose_zero_right, Nat.cast_one, one_mul, her1, her2, hert,
            comulCoeff_zero_right, MvPolynomial.coeff_monomial]
          by_cases hts : t = s₁ <;> simp [hts]
        rw [Finset.sum_congr rfl hterm]
        by_cases hs1_in : s₁ ∈ S0
        · rw [Finset.sum_eq_single s₁, if_pos rfl]
          · exact add_self_zmod2 _
          · intro t _ hne; rw [if_neg hne]
          · intro h; exact absurd hs1_in h
        · have hw0 : tensorCoeff s₁ (Finsupp.single m D) w = 0 := by
            by_contra hne
            exact hs1_in (Finset.mem_filter.mpr ⟨(hmemS _ _ hne).1, hs1m⟩)
          rw [hw0, zero_add]
          apply Finset.sum_eq_zero; intro t ht
          rw [if_neg (fun h => hs1_in (by rwa [← h]))]
    -- Decompose w₁
    rcases exists_decomp_of_mem_subCobar2 hw₁_mem with ⟨S₁, hS₁, hw₁_eq, hmemS₁⟩
    have hw₁_diff3 : ∀ s₁ s₂ s₃ : ℕ+ →₀ ℕ,
        s₁ ≠ 0 → s₂ ≠ 0 → s₃ ≠ 0 → s₁ m + s₂ m + s₃ m = D →
        tensorCoeff3 s₁ s₂ s₃ (cobarDiff 2 w₁) = 0 := by
      intro s₁ s₂ s₃ _ _ _ hsum
      rw [hw₁_diff]
      exact tensorCoeff3_eq_zero_of_mem_subCobar3 hdiff (by change 1 ≤ s₁ m + s₂ m + s₃ m; omega)
    -- Helper: simplify top-degree sum when comulCoeff is (t, 0) or (0, t)
    have hsum_er_right : ∀ (a : ℕ+ →₀ ℕ) (k : ℕ) (f : (ℕ+ →₀ ℕ) → ZMod 2),
        a m = 0 →
        (∑ t ∈ S₁, if t m = k then
            f t * comulCoeff a 0 (milnorComul (MvPolynomial.monomial (t.erase m) 1))
          else 0) =
        if a + Finsupp.single m k ∈ S₁ then f (a + Finsupp.single m k) else 0 := by
      intro a k f ham
      have hterm : ∀ t ∈ S₁,
          (if t m = k then f t * comulCoeff a 0 (milnorComul (MvPolynomial.monomial (t.erase m) 1)) else 0) =
          if t = a + Finsupp.single m k then f t else 0 := by
        intro t _
        rw [comulCoeff_zero_right, MvPolynomial.coeff_monomial]
        by_cases htm : t m = k
        · rw [if_pos htm]
          by_cases heq : t.erase m = a
          · have ht_eq : t = a + Finsupp.single m k := by
              ext j; by_cases hjm : j = m
              · subst hjm; simp [htm, ham]
              · have := congrArg (fun g => g j) heq
                simp [Finsupp.erase_ne hjm] at this
                simp [this, Finsupp.single_eq_of_ne (Ne.symm hjm)]
            rw [if_pos heq, mul_one, if_pos ht_eq]
          · have ht_ne : t ≠ a + Finsupp.single m k := by
              intro h; apply heq; rw [h]; ext j; by_cases hjm : j = m
              · subst hjm; simp [ham]
              · simp [Finsupp.erase_ne hjm, Finsupp.single_eq_of_ne (Ne.symm hjm)]
            rw [if_neg heq, mul_zero, if_neg ht_ne]
        · rw [if_neg htm, if_neg]
          intro h; apply htm; rw [h]; simp [ham]
      rw [Finset.sum_congr rfl hterm]
      by_cases hmem : a + Finsupp.single m k ∈ S₁
      · rw [if_pos hmem, Finset.sum_eq_single (a + Finsupp.single m k), if_pos rfl]
        · intro t _ hne; rw [if_neg hne]
        · intro h; exact absurd hmem h
      · rw [if_neg hmem]
        apply Finset.sum_eq_zero; intro t ht; rw [if_neg (fun h => hmem (by rwa [← h]))]
    have hsum_er_left : ∀ (b : ℕ+ →₀ ℕ) (k : ℕ) (f : (ℕ+ →₀ ℕ) → ZMod 2),
        b m = 0 →
        (∑ t ∈ S₁, if t m = k then
            f t * comulCoeff 0 b (milnorComul (MvPolynomial.monomial (t.erase m) 1))
          else 0) =
        if b + Finsupp.single m k ∈ S₁ then f (b + Finsupp.single m k) else 0 := by
      intro b k f hbm
      have hterm : ∀ t ∈ S₁,
          (if t m = k then f t * comulCoeff 0 b (milnorComul (MvPolynomial.monomial (t.erase m) 1)) else 0) =
          if t = b + Finsupp.single m k then f t else 0 := by
        intro t _
        rw [comulCoeff_zero_left, MvPolynomial.coeff_monomial]
        by_cases htm : t m = k
        · rw [if_pos htm]
          by_cases heq : t.erase m = b
          · have ht_eq : t = b + Finsupp.single m k := by
              ext j; by_cases hjm : j = m
              · subst hjm; simp [htm, hbm]
              · have := congrArg (fun g => g j) heq
                simp [Finsupp.erase_ne hjm] at this
                simp [this, Finsupp.single_eq_of_ne (Ne.symm hjm)]
            rw [if_pos heq, mul_one, if_pos ht_eq]
          · have ht_ne : t ≠ b + Finsupp.single m k := by
              intro h; apply heq; rw [h]; ext j; by_cases hjm : j = m
              · subst hjm; simp [hbm]
              · simp [Finsupp.erase_ne hjm, Finsupp.single_eq_of_ne (Ne.symm hjm)]
            rw [if_neg heq, mul_zero, if_neg ht_ne]
        · rw [if_neg htm, if_neg]
          intro h; apply htm; rw [h]; simp [hbm]
      rw [Finset.sum_congr rfl hterm]
      by_cases hmem : b + Finsupp.single m k ∈ S₁
      · rw [if_pos hmem, Finset.sum_eq_single (b + Finsupp.single m k), if_pos rfl]
        · intro t _ hne; rw [if_neg hne]
        · intro h; exact absurd hmem h
      · rw [if_neg hmem]
        apply Finset.sum_eq_zero; intro t ht; rw [if_neg (fun h => hmem (by rwa [← h]))]
    -- Step 2: Show ∀ s₁ s₂, s₁ m = 0 → s₂ m = D → tensorCoeff s₁ s₂ w₁ = 0
    have hstep2 : ∀ s₁ s₂ : ℕ+ →₀ ℕ, s₁ m = 0 → s₂ m = D → tensorCoeff s₁ s₂ w₁ = 0 := by
      intro s₁ s₂ hs1m hs2m
      by_cases hs1 : s₁ = 0
      · subst hs1; by_contra hne; exact (hS₁ 0 (hmemS₁ _ _ hne).1).1 rfl
      by_cases her : s₂.erase m = 0
      · have hs2_eq : s₂ = Finsupp.single m D := by
          ext k; by_cases hkm : k = m
          · subst hkm; simp [hs2m]
          · have := congrArg (fun f => f k) her
            simp [Finsupp.erase_ne hkm] at this
            simp [this, Finsupp.single_eq_of_ne (Ne.symm hkm)]
        rw [hs2_eq]; exact hstep1 s₁ hs1m
      · have h0 := hw₁_diff3 s₁ (s₂.erase m) (Finsupp.single m D) hs1 her
          (by intro h; have := congrArg (fun f => f m) h; simp [D] at this)
          (by simp [hs1m])
        rw [tensorCoeff3_cobarDiff2_top hw₁_mem hw₁_D hs1 her
          (by intro h; have := congrArg (fun f => f m) h; simp [D] at this)
          (by change s₁ m + (s₂.erase m) m + (Finsupp.single m D) m = D; simp [hs1m]) hS₁ hw₁_eq] at h0
        have hL0 : (∑ t₁ ∈ S₁, if t₁ m = s₁ m + (s₂.erase m) m then
            tensorCoeff t₁ (Finsupp.single m D) w₁ *
              comulCoeff (s₁.erase m) ((s₂.erase m).erase m)
                (milnorComul (MvPolynomial.monomial (t₁.erase m) 1)) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro t₁ _
          split_ifs with ht1m
          · rw [hs1m, Finsupp.erase_same, add_zero] at ht1m
            rw [hstep1 t₁ ht1m, zero_mul]
          · rfl
        rw [hL0, mul_zero, zero_add] at h0
        have heq2 : s₂.erase m + Finsupp.single m D = s₂ := by
          ext k; by_cases hkm : k = m
          · subst hkm; simp [hs2m]
          · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
        have her_m : (s₂.erase m).erase m = s₂.erase m := by
          ext k; by_cases hkm : k = m <;> simp [Finsupp.erase_ne, hkm]
        have hsing_er : (Finsupp.single m D).erase m = 0 := by
          ext k; by_cases hkm : k = m
          · subst hkm; simp
          · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
        have hm : (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) = m := rfl
        simp only [hm, Finsupp.erase_same, Finsupp.single_eq_same, zero_add, Nat.choose_zero_right,
          Nat.cast_one, one_mul, her_m, hsing_er] at h0
        rw [hsum_er_right (s₂.erase m) D (fun t₂ => tensorCoeff s₁ t₂ w₁) (Finsupp.erase_same),
          heq2] at h0
        by_cases hmem : s₂ ∈ S₁
        · rwa [if_pos hmem] at h0
        · by_contra hne; exact hmem (hmemS₁ _ _ hne).2
    -- Step 3a: For s₁ m > 0, s₁ m + s₂ m = D, s₁.erase m ≠ 0 → tensorCoeff s₁ s₂ w₁ = 0
    have hstep3a : ∀ s₁ s₂ : ℕ+ →₀ ℕ, 0 < s₁ m → s₁ m + s₂ m = D → s₁.erase m ≠ 0 →
        tensorCoeff s₁ s₂ w₁ = 0 := by
      intro s₁ s₂ hs1m hsum her1
      by_cases hs2 : s₂ = 0
      · subst hs2; by_contra hne; exact (hS₁ 0 (hmemS₁ _ _ hne).2).1 rfl
      have hsing_ne : Finsupp.single m (s₁ m) ≠ 0 := by
        intro h; have := congrArg (fun f => f m) h; simp at this; omega
      have h0 := hw₁_diff3 (s₁.erase m) (Finsupp.single m (s₁ m)) s₂ her1 hsing_ne hs2
        (by simp [hsum])
      rw [tensorCoeff3_cobarDiff2_top hw₁_mem hw₁_D her1 hsing_ne hs2
        (by change (s₁.erase m) m + (Finsupp.single m (s₁ m)) m + s₂ m = D; simp [hsum]) hS₁ hw₁_eq] at h0
      have hR0 : (∑ t₂ ∈ S₁, if t₂ m = (Finsupp.single m (s₁ m)) m + s₂ m then
          tensorCoeff (s₁.erase m) t₂ w₁ *
            comulCoeff ((Finsupp.single m (s₁ m)).erase m) (s₂.erase m)
              (milnorComul (MvPolynomial.monomial (t₂.erase m) 1)) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro t₂ _
        split_ifs with ht2m
        · rw [Finsupp.single_eq_same, hsum] at ht2m
          rw [hstep2 (s₁.erase m) t₂ Finsupp.erase_same ht2m, zero_mul]
        · rfl
      rw [hR0, mul_zero, add_zero] at h0
      have heq1 : s₁.erase m + Finsupp.single m (s₁ m) = s₁ := by
        ext k; by_cases hkm : k = m
        · subst hkm; simp
        · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
      have her_m : (s₁.erase m).erase m = s₁.erase m := by
        ext k; by_cases hkm : k = m <;> simp [Finsupp.erase_ne, hkm]
      have hsing_er : (Finsupp.single m (s₁ m)).erase m = 0 := by
        ext k; by_cases hkm : k = m
        · subst hkm; simp
        · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
      have hm : (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) = m := rfl
      simp only [hm, Finsupp.erase_same, Finsupp.single_eq_same, zero_add, Nat.choose_zero_right,
        Nat.cast_one, one_mul, her_m, hsing_er] at h0
      rw [hsum_er_right (s₁.erase m) (s₁ m) (fun t₁ => tensorCoeff t₁ s₂ w₁) Finsupp.erase_same,
        heq1] at h0
      by_cases hmem : s₁ ∈ S₁
      · rwa [if_pos hmem] at h0
      · by_contra hne; exact hmem (hmemS₁ _ _ hne).1
    -- Step 3b: For s₁ m > 0, s₂ m > 0, s₁ m + s₂ m = D, s₂.erase m ≠ 0 → tensorCoeff s₁ s₂ w₁ = 0
    have hstep3b : ∀ s₁ s₂ : ℕ+ →₀ ℕ, 0 < s₁ m → 0 < s₂ m → s₁ m + s₂ m = D → s₂.erase m ≠ 0 →
        tensorCoeff s₁ s₂ w₁ = 0 := by
      intro s₁ s₂ hs1m hs2m hsum her2
      by_cases her1 : s₁.erase m ≠ 0
      · exact hstep3a s₁ s₂ hs1m hsum her1
      push_neg at her1
      have hs1_ne : s₁ ≠ 0 := by intro h; rw [h] at hs1m; simp at hs1m
      have hsing_ne : Finsupp.single m (s₂ m) ≠ 0 := by
        intro h; have := congrArg (fun f => f m) h; simp at this; omega
      have h0 := hw₁_diff3 s₁ (s₂.erase m) (Finsupp.single m (s₂ m)) hs1_ne her2 hsing_ne
        (by simp [hsum])
      rw [tensorCoeff3_cobarDiff2_top hw₁_mem hw₁_D hs1_ne her2 hsing_ne
        (by change s₁ m + (s₂.erase m) m + (Finsupp.single m (s₂ m)) m = D; simp [hsum]) hS₁ hw₁_eq] at h0
      have hL0 : (∑ t₁ ∈ S₁, if t₁ m = s₁ m + (s₂.erase m) m then
          tensorCoeff t₁ (Finsupp.single m (s₂ m)) w₁ *
            comulCoeff (s₁.erase m) ((s₂.erase m).erase m)
              (milnorComul (MvPolynomial.monomial (t₁.erase m) 1)) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro t₁ _
        split_ifs with ht1m
        · rw [Finsupp.erase_same, add_zero] at ht1m
          by_cases ht1er : t₁.erase m = 0
          · rw [her1, ht1er, comulCoeff_zero_left, MvPolynomial.coeff_monomial,
              if_neg (by intro h; exact her2 (by simpa [Finsupp.erase_idem] using h.symm)), mul_zero]
          · rw [hstep3a t₁ (Finsupp.single m (s₂ m)) (by omega) (by simp [ht1m, hsum]) ht1er, zero_mul]
        · rfl
      rw [hL0, mul_zero, zero_add] at h0
      have heq2 : s₂.erase m + Finsupp.single m (s₂ m) = s₂ := by
        ext k; by_cases hkm : k = m
        · subst hkm; simp
        · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
      have her_m : (s₂.erase m).erase m = s₂.erase m := by
        ext k; by_cases hkm : k = m <;> simp [Finsupp.erase_ne, hkm]
      have hsing_er : (Finsupp.single m (s₂ m)).erase m = 0 := by
        ext k; by_cases hkm : k = m
        · subst hkm; simp
        · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
      have hm : (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) = m := rfl
      simp only [hm, Finsupp.erase_same, Finsupp.single_eq_same, zero_add, Nat.choose_zero_right,
        Nat.cast_one, one_mul, her_m, hsing_er] at h0
      rw [hsum_er_right (s₂.erase m) (s₂ m) (fun t₂ => tensorCoeff s₁ t₂ w₁) Finsupp.erase_same,
        heq2] at h0
      by_cases hmem : s₂ ∈ S₁
      · rwa [if_pos hmem] at h0
      · by_contra hne; exact hmem (hmemS₁ _ _ hne).2
    -- Step 4: Analyze s₁ = single m D, s₂ m = 0
    let S1_0 := S₁.filter (fun s => s m = 0)
    let v : milnorAugIdeal :=
      ∑ s₂ ∈ S1_0, (tensorCoeff (Finsupp.single m D) s₂ w₁) • monAug s₂
    have hv_mem : ((1 : ZMod 2) ⊗ₜ[ZMod 2] v : CobarTerm 1) ∈ subCobar1 n := by
      refine Submodule.subset_span ⟨v, ?_, rfl⟩
      dsimp only [v]
      rw [Submodule.coe_sum]
      refine Subalgebra.sum_mem _ fun s₂ hs₂ => ?_
      rw [Submodule.coe_smul]
      refine Subalgebra.smul_mem _ ?_ _
      apply monAug_mem_milnorSubalg
      intro k hk
      by_cases hkeq : (k : ℕ) = n + 1
      · have hkm : k = m := Subtype.ext hkeq
        rw [hkm]; exact (Finset.mem_filter.mp hs₂).2
      · exact (hS₁ s₂ (Finset.mem_filter.mp hs₂).1).2 k (by omega)
    have hv_coc : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] v : CobarTerm 1) = 0 := by
      -- Show every tensorCoeff s₂ s₃ vanishes!
      have hv_tc : ∀ s₂ s₃ : ℕ+ →₀ ℕ,
          tensorCoeff s₂ s₃ (cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] v : CobarTerm 1)) = 0 := by
        intro s₂ s₃
        by_cases hs2 : s₂ = 0
        · subst hs2
          have : ∀ z : CobarTerm 2, tensorCoeff 0 s₃ z = 0 := fun z => by
            induction z using TensorProduct.induction_on with
            | zero => simp
            | tmul u b =>
              rw [cobarTerm1_eq_one_tmul u, tensorCoeff_tmul, coeff_zero_eq_milnorCounit,
                show milnorCounit (TensorProduct.lid (ZMod 2) milnorAugIdeal u).1 = 0 from
                  (TensorProduct.lid (ZMod 2) milnorAugIdeal u).2, zero_mul]
            | add x y ix iy => simp [ix, iy]
          exact this _
        by_cases hs3 : s₃ = 0
        · subst hs3
          have : ∀ z : CobarTerm 2, tensorCoeff s₂ 0 z = 0 := fun z => by
            induction z using TensorProduct.induction_on with
            | zero => simp
            | tmul u b =>
              rw [cobarTerm1_eq_one_tmul u, tensorCoeff_tmul, coeff_zero_eq_milnorCounit,
                show milnorCounit b.1 = 0 from b.2, mul_zero]
            | add x y ix iy => simp [ix, iy]
          exact this _
        by_cases hpos : 0 < s₂ m + s₃ m
        · have hsub2 : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] v : CobarTerm 1) ∈ subCobar2 n :=
            cobarDiff1_mem_subCobar2 hv_mem
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hsub2
          · rintro _ ⟨a, b, ha, hb, rfl⟩
            rw [tensorCoeff_tmul]
            by_cases h2m : 0 < s₂ m
            · have : MvPolynomial.coeff s₂ a.1 = 0 := by
                by_contra hne
                have := (mem_milnorSubalg_iff n a.1).mp ha s₂ (MvPolynomial.mem_support_iff.mpr hne) m (Nat.lt_succ_self n)
                omega
              rw [this, zero_mul]
            · have h3m : 0 < s₃ m := by omega
              have : MvPolynomial.coeff s₃ b.1 = 0 := by
                by_contra hne
                have := (mem_milnorSubalg_iff n b.1).mp hb s₃ (MvPolynomial.mem_support_iff.mpr hne) m (Nat.lt_succ_self n)
                omega
              rw [this, mul_zero]
          · simp
          · intro x y _ _ ix iy; simp [ix, iy]
          · intro r x _ ix; simp [ix]
        · have hs2m : s₂ m = 0 := by omega
          have hs3m : s₃ m = 0 := by omega
          have hsing_ne : Finsupp.single m D ≠ 0 := by
            intro h; have := congrArg (fun f => f m) h; simp [D] at this
          have h0 := hw₁_diff3 (Finsupp.single m D) s₂ s₃ hsing_ne hs2 hs3 (by simp [hs2m, hs3m])
          rw [tensorCoeff3_cobarDiff2_top hw₁_mem hw₁_D hsing_ne hs2 hs3
            (by change (Finsupp.single m D) m + s₂ m + s₃ m = D; simp [hs2m, hs3m]) hS₁ hw₁_eq] at h0
          have hL0 : (∑ t₁ ∈ S₁, if t₁ m = (Finsupp.single m D) m + s₂ m then
              tensorCoeff t₁ s₃ w₁ *
                comulCoeff ((Finsupp.single m D).erase m) (s₂.erase m)
                  (milnorComul (MvPolynomial.monomial (t₁.erase m) 1)) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro t₁ _
            split_ifs with ht1m
            · rw [Finsupp.single_eq_same, hs2m, add_zero] at ht1m
              by_cases ht1er : t₁.erase m = 0
              · have hsing_er : (Finsupp.single m D).erase m = 0 := by
                  ext k; by_cases hkm : k = m
                  · subst hkm; simp
                  · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
                have hs2_er : s₂.erase m = s₂ := by
                  ext k; by_cases hkm : k = m
                  · subst hkm; simp [hs2m]
                  · simp [Finsupp.erase_ne hkm]
                rw [hsing_er, hs2_er, ht1er, comulCoeff_zero_left, MvPolynomial.coeff_monomial,
                  if_neg (Ne.symm hs2), mul_zero]
              · rw [hstep3a t₁ s₃ (by omega) (by omega) ht1er, zero_mul]
            · rfl
          rw [hL0, mul_zero, zero_add] at h0
          have hm : (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) = m := rfl
          simp only [hm] at h0
          rw [tensorCoeff_cobarDiff1 hs2 hs3]
          dsimp only [v]
          rw [Submodule.coe_sum, map_sum, map_sum]
          have hR_eq : (∑ t₂ ∈ S1_0, comulCoeff s₂ s₃ (milnorComul (((tensorCoeff (Finsupp.single m D) t₂ w₁) • monAug t₂).1))) =
              (Nat.choose (s₂ m + s₃ m) (s₂ m) : ZMod 2) *
                (∑ t₂ ∈ S₁, if t₂ m = s₂ m + s₃ m then
                  tensorCoeff (Finsupp.single m D) t₂ w₁ *
                    comulCoeff (s₂.erase m) (s₃.erase m)
                      (milnorComul (MvPolynomial.monomial (t₂.erase m) 1)) else 0) := by
            have hs2_er : s₂.erase m = s₂ := by
              ext k; by_cases hkm : k = m
              · subst hkm; simp [hs2m]
              · simp [Finsupp.erase_ne hkm]
            have hs3_er : s₃.erase m = s₃ := by
              ext k; by_cases hkm : k = m
              · subst hkm; simp [hs3m]
              · simp [Finsupp.erase_ne hkm]
            rw [hs2m, hs3m, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, hs2_er, hs3_er,
              Finset.sum_filter]
            refine Finset.sum_congr rfl fun t₂ ht₂ => ?_
            split_ifs with ht2m
            · have ht2_er : t₂.erase m = t₂ := by
                ext k; by_cases hkm : k = m
                · subst hkm; simp [ht2m]
                · simp [Finsupp.erase_ne hkm]
              rw [Submodule.coe_smul, map_smul, map_smul, smul_eq_mul, milnorComul_monAug (hS₁ t₂ ht₂).1, ht2_er]
            · rfl
          rw [hR_eq, h0]
      have hsub2 : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] v : CobarTerm 1) ∈ subCobar2 (n + 1) := by
        refine Submodule.span_mono ?_ (cobarDiff1_mem_subCobar2 hv_mem)
        rintro _ ⟨a, b, ha, hb, rfl⟩
        exact ⟨a, b, (mem_milnorSubalg_iff (n + 1) _).mpr (fun s hs k hk =>
          (mem_milnorSubalg_iff n _).mp ha s hs k (by omega)),
          (mem_milnorSubalg_iff (n + 1) _).mpr (fun s hs k hk =>
          (mem_milnorSubalg_iff n _).mp hb s hs k (by omega)), rfl⟩
      rcases exists_decomp_of_mem_subCobar2 hsub2 with ⟨Sv, _, hveq, _⟩
      rw [hveq]
      apply Finset.sum_eq_zero; intro s₁ _
      apply Finset.sum_eq_zero; intro s₂ _
      rw [hv_tc s₁ s₂, zero_smul]
    -- Apply hQn.h1_span to v!
    rcases hQn.h1_span ((1 : ZMod 2) ⊗ₜ[ZMod 2] v : CobarTerm 1) hv_mem hv_coc with ⟨I, hI⟩
    have hv_eq_I : v = ∑ i ∈ I, xiOnePowTwo i := by
      have h := congrArg (TensorProduct.lid (ZMod 2) milnorAugIdeal).toLinearMap hI
      rw [map_sum] at h
      change TensorProduct.lid (ZMod 2) milnorAugIdeal ((1 : ZMod 2) ⊗ₜ[ZMod 2] v) = _ at h
      rw [TensorProduct.lid_tmul, one_smul] at h
      rw [h]
      refine Finset.sum_congr rfl fun i _ => by
        change TensorProduct.lid (ZMod 2) milnorAugIdeal ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i) = _
        rw [TensorProduct.lid_tmul, one_smul]
    have hcoeff_v : ∀ s₂ : ℕ+ →₀ ℕ, s₂ m = 0 →
        tensorCoeff (Finsupp.single m D) s₂ w₁ =
          if ∃ i ∈ I, s₂ = Finsupp.single 1 (2 ^ i) then 1 else 0 := by
      intro s₂ hs2m
      by_cases hs2 : s₂ = 0
      · subst hs2
        rw [if_neg]
        · by_contra hne; exact (hS₁ 0 (hmemS₁ _ _ hne).2).1 rfl
        · rintro ⟨i, _, hi⟩; have := congrArg (fun f => f 1) hi; simp at this
          exact (Nat.pow_pos (by decide : 0 < 2)).ne this
      · have hL : MvPolynomial.coeff s₂ v.1 = tensorCoeff (Finsupp.single m D) s₂ w₁ := by
          dsimp only [v]
          rw [Submodule.coe_sum, MvPolynomial.coeff_sum]
          have hterm : ∀ t₂ ∈ S1_0,
              MvPolynomial.coeff s₂ (((tensorCoeff (Finsupp.single m D) t₂ w₁) • monAug t₂).1) =
              if t₂ = s₂ then tensorCoeff (Finsupp.single m D) t₂ w₁ else 0 := by
            intro t₂ _
            rw [Submodule.coe_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_monAug hs2]
            split_ifs <;> simp
          rw [Finset.sum_congr rfl hterm]
          by_cases hmem : s₂ ∈ S1_0
          · rw [Finset.sum_eq_single s₂, if_pos rfl]
            · intro t₂ _ hne; rw [if_neg hne]
            · intro h; exact absurd hmem h
          · rw [Finset.sum_eq_zero (fun t₂ ht₂ => if_neg (fun h => hmem (by rwa [← h])))]
            symm; by_contra hne
            exact hmem (Finset.mem_filter.mpr ⟨(hmemS₁ _ _ hne).2, hs2m⟩)
        rw [← hL, hv_eq_I, Submodule.coe_sum, MvPolynomial.coeff_sum]
        have hterm : ∀ i ∈ I, MvPolynomial.coeff s₂ (xiOnePowTwo i).1 =
            if s₂ = Finsupp.single 1 (2 ^ i) then 1 else 0 := by
          intro i _
          change MvPolynomial.coeff s₂ (xi 1 ^ (2 ^ i)) = _
          have h1p : (⟨1, Nat.one_pos⟩ : ℕ+) = 1 := rfl
          rw [xi_pos Nat.one_pos, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, h1p]
          exact if_congr eq_comm rfl rfl
        rw [Finset.sum_congr rfl hterm]
        by_cases hex : ∃ i ∈ I, s₂ = Finsupp.single 1 (2 ^ i)
        · rcases hex with ⟨i₀, hi₀, hs2eq⟩
          rw [if_pos ⟨i₀, hi₀, hs2eq⟩, Finset.sum_eq_single i₀, if_pos hs2eq]
          · intro i _ hne
            rw [if_neg]; intro h; apply hne
            have h1 := hs2eq.symm.trans h
            have h2 := congrArg (fun f => f 1) h1
            simp only [Finsupp.single_eq_same] at h2
            exact (Nat.pow_right_injective (by decide : 1 < 2) h2).symm
          · intro h; exact absurd hi₀ h
        · rw [if_neg hex]
          apply Finset.sum_eq_zero; intro i hi
          rw [if_neg (fun h => hex ⟨i, hi, h⟩)]
    -- If I is nonempty, then D = 2^j for some j, and we subtract ∑_{i ∈ I} [X^{2^j} | ξ₁^{2^i}]
    have hstep4 : ∃ (w₂ : CobarTerm 2) (w_gh : CobarTerm 2) (S_gh : Finset AdamsH3Idx),
        w₂ ∈ subCobar2 (n + 1) ∧
        w_gh ∈ subCobar2 n ∧
        (∀ x ∈ S_gh, ∀ t, x ≠ .triple t) ∧
        cobarDiff 2 w₁ = cobarDiff 2 w₂ + cobarDiff 2 w_gh + ∑ x ∈ S_gh, adamsH3Cocycle n x ∧
        (∀ s₁ s₂ : ℕ+ →₀ ℕ, D < s₁ m + s₂ m → tensorCoeff s₁ s₂ w₂ = 0) ∧
        (∀ s₁ s₂ : ℕ+ →₀ ℕ, s₁ m + s₂ m = D →
          (s₁ m = 0 ∨ s₂ m = 0 ∨ s₁.erase m ≠ 0 ∨ s₂.erase m ≠ 0) →
          tensorCoeff s₁ s₂ w₂ = 0) := by
      by_cases hIne : I.Nonempty
      · rcases hIne with ⟨i₀, hi₀⟩
        have hD_pow : ∃ j : ℕ, D = 2 ^ j := by
          by_contra hnot
          rcases exists_odd_choose_of_not_pow_two D (by omega) hnot with ⟨p, hp0, hplt, hch⟩
          have hp_ne : Finsupp.single m p ≠ 0 := by intro h; have := congrArg (fun f => f m) h; simp at this; omega
          have hq_ne : Finsupp.single m (D - p) ≠ 0 := by intro h; have := congrArg (fun f => f m) h; simp at this; omega
          have hi0_ne : Finsupp.single (1 : ℕ+) (2 ^ i₀) ≠ 0 := by intro h; have := congrArg (fun f => f 1) h; simp at this
          have hne1m : (1 : ℕ+) ≠ m := by intro h; have := congrArg PNat.val h; dsimp [m] at this; omega
          have hi0_m : (Finsupp.single (1 : ℕ+) (2 ^ i₀)) m = 0 := Finsupp.single_eq_of_ne hne1m
          have h0 := hw₁_diff3 (Finsupp.single m p) (Finsupp.single m (D - p))
            (Finsupp.single 1 (2 ^ i₀)) hp_ne hq_ne hi0_ne (by simp [hi0_m]; omega)
          rw [tensorCoeff3_cobarDiff2_top hw₁_mem hw₁_D hp_ne hq_ne hi0_ne
            (by change (Finsupp.single m p) m + (Finsupp.single m (D - p)) m + (Finsupp.single 1 (2 ^ i₀)) m = D
                simp [hi0_m]; omega) hS₁ hw₁_eq] at h0
          have hm : (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) = m := rfl
          simp only [hm] at h0
          have hR0 : (∑ t₂ ∈ S₁, if t₂ m = (Finsupp.single m (D - p)) m + (Finsupp.single 1 (2 ^ i₀)) m then
              tensorCoeff (Finsupp.single m p) t₂ w₁ *
                comulCoeff ((Finsupp.single m (D - p)).erase m) ((Finsupp.single 1 (2 ^ i₀)).erase m)
                  (milnorComul (MvPolynomial.monomial (t₂.erase m) 1)) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro t₂ _
            split_ifs with ht2m
            · rw [Finsupp.single_eq_same, hi0_m, add_zero] at ht2m
              by_cases ht2er : t₂.erase m = 0
              · have hsing_er : (Finsupp.single m (D - p)).erase m = 0 := by
                  ext k; by_cases hkm : k = m
                  · subst hkm; simp
                  · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
                have hi0_er : (Finsupp.single (1 : ℕ+) (2 ^ i₀)).erase m = Finsupp.single 1 (2 ^ i₀) := by
                  ext k; by_cases hkm : k = m
                  · subst hkm; simp [hi0_m]
                  · simp [Finsupp.erase_ne hkm]
                rw [hsing_er, hi0_er, ht2er, comulCoeff_zero_left, MvPolynomial.coeff_monomial,
                  if_neg (Ne.symm hi0_ne), mul_zero]
              · rw [hstep3b (Finsupp.single m p) t₂ (by simp [hp0]) (by omega)
                  (by simp; omega) ht2er, zero_mul]
            · rfl
          rw [hR0, mul_zero, add_zero] at h0
          have hL_eq : (∑ t₁ ∈ S₁, if t₁ m = (Finsupp.single m p) m + (Finsupp.single m (D - p)) m then
              tensorCoeff t₁ (Finsupp.single 1 (2 ^ i₀)) w₁ *
                comulCoeff ((Finsupp.single m p).erase m) ((Finsupp.single m (D - p)).erase m)
                  (milnorComul (MvPolynomial.monomial (t₁.erase m) 1)) else 0) = 1 := by
            have hsing1_er : (Finsupp.single m p).erase m = 0 := by
              ext k; by_cases hkm : k = m
              · subst hkm; simp
              · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
            have hsing2_er : (Finsupp.single m (D - p)).erase m = 0 := by
              ext k; by_cases hkm : k = m
              · subst hkm; simp
              · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
            simp only [Finsupp.single_eq_same, show p + (D - p) = D by omega, hsing1_er, hsing2_er]
            rw [hsum_er_right 0 D (fun t₁ => tensorCoeff t₁ (Finsupp.single 1 (2 ^ i₀)) w₁) rfl,
              zero_add]
            have hval := hcoeff_v (Finsupp.single 1 (2 ^ i₀)) hi0_m
            rw [if_pos ⟨i₀, hi₀, rfl⟩] at hval
            have hmem : Finsupp.single m D ∈ S₁ := (hmemS₁ _ _ (by rw [hval]; decide)).1
            rw [if_pos hmem, hval]
          rw [hL_eq, Finsupp.single_eq_same, Finsupp.single_eq_same,
            show p + (D - p) = D by omega, hch, mul_one] at h0
          exact one_ne_zero h0
        rcases hD_pow with ⟨j, hDj⟩
        let sub_gh : CobarTerm 2 := ∑ i ∈ I,
          (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n j) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2)
        have hsub_gh_mem : sub_gh ∈ subCobar2 (n + 1) :=
          Submodule.sum_mem _ fun i _ => Submodule.subset_span
            ⟨_, _, xiSuccPowTwo_mem_milnorSubalg n j, xiOnePowTwo_mem_milnorSubalg (by omega) i, rfl⟩
        have hsub_gh_diff : cobarDiff 2 sub_gh = ∑ i ∈ I, gHCocycle n j i := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          change ((gCocycle n j) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 3) +
            ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
              (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n j) ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo i))) = _
          rw [milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero, add_zero,
            gHCocycle, cobarMul_two_one]
        -- Convert ∑ i ∈ I, gHCocycle n j i into cobarDiff 2 w_gh + ∑ x ∈ S_gh, adamsH3Cocycle n x
        have hconv_all : ∀ J : Finset ℕ, ∃ w_gh ∈ subCobar2 n, ∃ S_gh : Finset AdamsH3Idx,
            (∀ x ∈ S_gh, ∀ t, x ≠ .triple t) ∧
            (∑ i ∈ J, gHCocycle n j i) = cobarDiff 2 w_gh + ∑ x ∈ S_gh, adamsH3Cocycle n x := by
          intro J
          induction J using Finset.induction_on with
          | empty => exact ⟨0, Submodule.zero_mem _, ∅, by simp, by simp⟩
          | @insert i s hi ihI =>
            rcases ihI with ⟨w_s, hw_s, S_s, hS_s, heq_s⟩
            rw [Finset.sum_insert hi, heq_s]
            by_cases hji : j = i + 1
            · subst hji
              rcases gHCocycle_adj_eq hn hTrans i with ⟨u_adj, hu_adj, hadj⟩
              rcases add_h3_symmDiff (n := n) S_s hS_s (.gh i (n + 1 + i) (by omega))
                (fun t h => by cases h) with ⟨S', hS', hS'_eq⟩
              refine ⟨w_s + u_adj, Submodule.add_mem _ hw_s hu_adj, S', hS', ?_⟩
              rw [map_add, ← hadj, ← hS'_eq]
              have hc := add_self_zmod2 (gHCocycle n i (n + 1 + i))
              calc gHCocycle n (i + 1) i + (cobarDiff 2 w_s + ∑ x ∈ S_s, adamsH3Cocycle n x)
                  = cobarDiff 2 w_s + (gHCocycle n (i + 1) i + gHCocycle n i (n + 1 + i)) +
                    ((∑ x ∈ S_s, adamsH3Cocycle n x) + gHCocycle n i (n + 1 + i)) := by
                      have : cobarDiff 2 w_s + (gHCocycle n (i + 1) i + gHCocycle n i (n + 1 + i)) +
                          ((∑ x ∈ S_s, adamsH3Cocycle n x) + gHCocycle n i (n + 1 + i)) =
                          gHCocycle n (i + 1) i + (cobarDiff 2 w_s + ∑ x ∈ S_s, adamsH3Cocycle n x) +
                          (gHCocycle n i (n + 1 + i) + gHCocycle n i (n + 1 + i)) := by abel
                      rw [this, hc, add_zero]
                _ = cobarDiff 2 w_s + (gHCocycle n (i + 1) i + gHCocycle n i (n + 1 + i)) +
                    ((∑ x ∈ S_s, adamsH3Cocycle n x) + adamsH3Cocycle n (.gh i (n + 1 + i) (by omega))) := rfl
            · rcases add_h3_symmDiff (n := n) S_s hS_s (.gh j i hji) (fun t h => by cases h) with
                ⟨S', hS', hS'_eq⟩
              refine ⟨w_s, hw_s, S', hS', ?_⟩
              rw [← hS'_eq]; change _ = cobarDiff 2 w_s + ((∑ x ∈ S_s, adamsH3Cocycle n x) + gHCocycle n j i)
              abel
        rcases hconv_all I with ⟨w_gh, hw_gh, S_gh, hS_gh, hconv_eq⟩
        have hsub_tc : ∀ s₁ s₂ : ℕ+ →₀ ℕ,
            tensorCoeff s₁ s₂ sub_gh =
              if s₁ = Finsupp.single m D ∧ ∃ i ∈ I, s₂ = Finsupp.single 1 (2 ^ i) then 1 else 0 := by
          intro s₁ s₂
          rw [map_sum]
          have hxi_j : (xiSuccPowTwo n j).1 = MvPolynomial.monomial (Finsupp.single m D) (1 : ZMod 2) := by
            change xi (n + 1) ^ (2 ^ j) = _
            rw [← hDj, xi_pos (Nat.succ_pos n), MvPolynomial.X_pow_eq_monomial]
          have hterm : ∀ i ∈ I,
              tensorCoeff s₁ s₂ (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiSuccPowTwo n j) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2) =
              if s₁ = Finsupp.single m D ∧ s₂ = Finsupp.single 1 (2 ^ i) then 1 else 0 := by
            intro i _
            rw [tensorCoeff_tmul, hxi_j, MvPolynomial.coeff_monomial]
            change (if Finsupp.single m D = s₁ then 1 else 0) * MvPolynomial.coeff s₂ (xi 1 ^ (2 ^ i)) = _
            rw [xi_pos Nat.one_pos, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
            by_cases h1 : s₁ = Finsupp.single m D <;> by_cases h2 : s₂ = Finsupp.single 1 (2 ^ i) <;>
              simp [eq_comm, h1, h2]
          rw [Finset.sum_congr rfl hterm]
          by_cases hcond : s₁ = Finsupp.single m D ∧ ∃ i ∈ I, s₂ = Finsupp.single 1 (2 ^ i)
          · rcases hcond with ⟨hs1eq, i₁, hi₁, hs2eq⟩
            rw [if_pos ⟨hs1eq, i₁, hi₁, hs2eq⟩, Finset.sum_eq_single i₁, if_pos ⟨hs1eq, hs2eq⟩]
            · intro i _ hne
              rw [if_neg]; rintro ⟨_, h2⟩; apply hne
              have := congrArg (fun f => f 1) (hs2eq.symm.trans h2)
              simp only [Finsupp.single_eq_same] at this
              exact (Nat.pow_right_injective (by decide : 1 < 2) this).symm
            · intro h; exact absurd hi₁ h
          · rw [if_neg hcond]
            apply Finset.sum_eq_zero; intro i hi
            rw [if_neg]; rintro ⟨h1, h2⟩; exact hcond ⟨h1, i, hi, h2⟩
        refine ⟨w₁ + sub_gh, w_gh, S_gh, Submodule.add_mem _ hw₁_mem hsub_gh_mem, hw_gh, hS_gh, ?_, ?_, ?_⟩
        · rw [map_add (cobarDiff 2) w₁ sub_gh, hsub_gh_diff, hconv_eq]
          have hc := add_self_zmod2 (cobarDiff 2 w_gh + ∑ x ∈ S_gh, adamsH3Cocycle n x)
          calc cobarDiff 2 w₁
              = cobarDiff 2 w₁ + ((cobarDiff 2 w_gh + ∑ x ∈ S_gh, adamsH3Cocycle n x) +
                  (cobarDiff 2 w_gh + ∑ x ∈ S_gh, adamsH3Cocycle n x)) := by rw [hc, add_zero]
            _ = _ := by abel
        · intro s₁ s₂ hgt
          rw [map_add, hw₁_D s₁ s₂ hgt, zero_add, hsub_tc, if_neg]
          rintro ⟨rfl, i, _, rfl⟩
          have hne1m : (1 : ℕ+) ≠ m := by intro h; have := congrArg PNat.val h; dsimp [m] at this; omega
          simp [Finsupp.single_eq_of_ne hne1m] at hgt
        · intro s₁ s₂ hsum hcond
          rw [map_add, hsub_tc]
          rcases hcond with h1 | h2 | h3 | h4
          · rw [hstep2 s₁ s₂ h1 (by omega), zero_add, if_neg]
            rintro ⟨rfl, _⟩; simp [D] at h1
          · by_cases her1 : s₁.erase m ≠ 0
            · rw [hstep3a s₁ s₂ (by omega) hsum her1, zero_add, if_neg]
              rintro ⟨rfl, _⟩; apply her1; ext k; by_cases hkm : k = m
              · subst hkm; simp
              · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
            · push_neg at her1
              have hs1_eq : s₁ = Finsupp.single m D := by
                ext k; by_cases hkm : k = m
                · subst hkm; simp; omega
                · have := congrArg (fun f => f k) her1
                  simp [Finsupp.erase_ne hkm] at this
                  simp [this, Finsupp.single_eq_of_ne (Ne.symm hkm)]
              rw [hs1_eq, hcoeff_v s₂ h2]
              by_cases hex : ∃ i ∈ I, s₂ = Finsupp.single 1 (2 ^ i)
              · rw [if_pos hex, if_pos ⟨rfl, hex⟩]; exact add_self_zmod2 _
              · rw [if_neg hex, if_neg (fun h => hex h.2), add_zero]
          · by_cases hs1m : 0 < s₁ m
            · rw [hstep3a s₁ s₂ hs1m hsum h3, zero_add, if_neg]
              rintro ⟨rfl, _⟩; apply h3; ext k; by_cases hkm : k = m
              · subst hkm; simp
              · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
            · rw [hstep2 s₁ s₂ (by omega) (by omega), zero_add, if_neg]
              rintro ⟨rfl, _⟩; simp [D] at hs1m
          · by_cases hs1m : 0 < s₁ m
            · by_cases hs2m : 0 < s₂ m
              · rw [hstep3b s₁ s₂ hs1m hs2m hsum h4, zero_add, if_neg]
                rintro ⟨_, i, _, rfl⟩
                have hne1m : (1 : ℕ+) ≠ m := by intro h; have := congrArg PNat.val h; dsimp [m] at this; omega
                simp [Finsupp.single_eq_of_ne hne1m] at hs2m
              · by_cases her1 : s₁.erase m ≠ 0
                · rw [hstep3a s₁ s₂ hs1m hsum her1, zero_add, if_neg]
                  rintro ⟨rfl, _⟩; apply her1; ext k; by_cases hkm : k = m
                  · subst hkm; simp
                  · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
                · push_neg at her1
                  have hs1_eq : s₁ = Finsupp.single m D := by
                    ext k; by_cases hkm : k = m
                    · subst hkm; simp; omega
                    · have := congrArg (fun f => f k) her1
                      simp [Finsupp.erase_ne hkm] at this
                      simp [this, Finsupp.single_eq_of_ne (Ne.symm hkm)]
                  rw [hs1_eq, hcoeff_v s₂ (by omega)]
                  by_cases hex : ∃ i ∈ I, s₂ = Finsupp.single 1 (2 ^ i)
                  · rw [if_pos hex, if_pos ⟨rfl, hex⟩]; exact add_self_zmod2 _
                  · rw [if_neg hex, if_neg (fun h => hex h.2), add_zero]
            · rw [hstep2 s₁ s₂ (by omega) (by omega), zero_add, if_neg]
              rintro ⟨rfl, _⟩; simp [D] at hs1m
      · -- I = ∅: w₁ already has v = 0!
        have hI_empty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hIne
        refine ⟨w₁, 0, ∅, hw₁_mem, Submodule.zero_mem _, by simp, by simp, hw₁_D, ?_⟩
        intro s₁ s₂ hsum hcond
        rcases hcond with h1 | h2 | h3 | h4
        · exact hstep2 s₁ s₂ h1 (by omega)
        · by_cases her1 : s₁.erase m ≠ 0
          · exact hstep3a s₁ s₂ (by omega) hsum her1
          · push_neg at her1
            have hs1_eq : s₁ = Finsupp.single m D := by
              ext k; by_cases hkm : k = m
              · subst hkm; simp; omega
              · have := congrArg (fun f => f k) her1
                simp [Finsupp.erase_ne hkm] at this
                simp [this, Finsupp.single_eq_of_ne (Ne.symm hkm)]
            rw [hs1_eq, hcoeff_v s₂ h2, hI_empty]; simp
        · by_cases hs1m : 0 < s₁ m
          · exact hstep3a s₁ s₂ hs1m hsum h3
          · exact hstep2 s₁ s₂ (by omega) (by omega)
        · by_cases hs1m : 0 < s₁ m
          · by_cases hs2m : 0 < s₂ m
            · exact hstep3b s₁ s₂ hs1m hs2m hsum h4
            · by_cases her1 : s₁.erase m ≠ 0
              · exact hstep3a s₁ s₂ hs1m hsum her1
              · push_neg at her1
                have hs1_eq : s₁ = Finsupp.single m D := by
                  ext k; by_cases hkm : k = m
                  · subst hkm; simp; omega
                  · have := congrArg (fun f => f k) her1
                    simp [Finsupp.erase_ne hkm] at this
                    simp [this, Finsupp.single_eq_of_ne (Ne.symm hkm)]
                rw [hs1_eq, hcoeff_v s₂ (by omega), hI_empty]; simp
          · exact hstep2 s₁ s₂ (by omega) (by omega)
    rcases hstep4 with ⟨w₂, w_gh, S_gh, hw₂_mem, hw_gh_mem, hS_gh, hw₂_diff_eq, hw₂_D, hw₂_pure⟩
    -- Note cobarDiff 2 w₂ ∈ subCobar3 n!
    have hw₂_diff_mem : cobarDiff 2 w₂ ∈ subCobar3 n := by
      have h1 : cobarDiff 2 w₂ = cobarDiff 2 w₁ + cobarDiff 2 w_gh + ∑ x ∈ S_gh, adamsH3Cocycle n x := by
        rw [hw₂_diff_eq]
        have hc := add_self_zmod2 (cobarDiff 2 w_gh + ∑ x ∈ S_gh, adamsH3Cocycle n x)
        calc cobarDiff 2 w₂
            = cobarDiff 2 w₂ + ((cobarDiff 2 w_gh + ∑ x ∈ S_gh, adamsH3Cocycle n x) +
                (cobarDiff 2 w_gh + ∑ x ∈ S_gh, adamsH3Cocycle n x)) := by rw [hc, add_zero]
          _ = _ := by abel
      rw [h1, hw₁_diff]
      refine Submodule.add_mem _ (Submodule.add_mem _ hdiff ?_) ?_
      · -- cobarDiff 2 w_gh ∈ subCobar3 n
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw_gh_mem
        · rintro _ ⟨a, b, ha, hb, rfl⟩
          change ((cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1)) ⊗ₜ[ZMod 2] b : CobarTerm 3) +
            ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
              (((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) ⊗ₜ[ZMod 2] milnorBarComul b)) ∈ subCobar3 n
          refine Submodule.add_mem _ ?_ ?_
          · have hda : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) ∈ subCobar2 n :=
              cobarDiff1_mem_subCobar2 (Submodule.subset_span ⟨a, ha, rfl⟩)
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hda
            · rintro _ ⟨x, y, hx, hy, rfl⟩
              exact Submodule.subset_span ⟨x, y, b, hx, hy, hb, rfl⟩
            · rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
            · intro u₁ u₂ _ _ i1 i2; rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ i1 i2
            · intro r u₁ _ i1; rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ r i1
          · have hdb : cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] b : CobarTerm 1) ∈ subCobar2 n :=
              cobarDiff1_mem_subCobar2 (Submodule.subset_span ⟨b, hb, rfl⟩)
            have hleft : ∀ u ∈ subCobar2 n, leftMulCobar2 a u ∈ subCobar3 n := by
              intro u hu
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
              · rintro _ ⟨x, y, hx, hy, rfl⟩
                rw [leftMulCobar2_tmul]
                exact Submodule.subset_span ⟨a, x, y, ha, hx, hy, rfl⟩
              · rw [map_zero]; exact Submodule.zero_mem _
              · intro u₁ u₂ _ _ i1 i2; rw [map_add]; exact Submodule.add_mem _ i1 i2
              · intro r u₁ _ i1; rw [map_smul]; exact Submodule.smul_mem _ r i1
            have heq_left : (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
                (((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) ⊗ₜ[ZMod 2] milnorBarComul b) =
                leftMulCobar2 a (cobarDiff 1 ((1 : ZMod 2) ⊗ₜ[ZMod 2] b : CobarTerm 1)) := by
              rw [cobarDiff1_tmul]
              generalize milnorBarComul b = t
              induction t using TensorProduct.induction_on with
              | zero =>
                rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero,
                  LinearEquiv.map_zero, LinearEquiv.map_zero, map_zero]
              | tmul x y =>
                rw [TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul, leftMulCobar2_tmul]
              | add t₁ t₂ i1 i2 =>
                rw [TensorProduct.tmul_add, TensorProduct.tmul_add, LinearEquiv.map_add,
                  LinearEquiv.map_add, map_add, i1, i2]
            rw [heq_left]; exact hleft _ hdb
        · rw [map_zero]; exact Submodule.zero_mem _
        · intro x y _ _ ix iy; rw [map_add]; exact Submodule.add_mem _ ix iy
        · intro r x _ ix; rw [map_smul]; exact Submodule.smul_mem _ r ix
      · refine Submodule.sum_mem _ fun x hx => ?_
        cases x with
        | f i => exact hTrans.f_mem n i hn
        | gh j i _ => exact hTrans.gH_mem n j i hn
        | triple t => exact absurd rfl (hS_gh (.triple t) hx t)
    -- Step 5: Kill pure [X^p | X^q] (p + q = D)
    have hstep5 : ∃ w₃ ∈ subCobar2 (n + 1), ∃ S_f : Finset AdamsH3Idx,
        (∀ x ∈ S_f, ∀ t, x ≠ .triple t) ∧
        cobarDiff 2 w₂ = cobarDiff 2 w₃ + ∑ x ∈ S_f, adamsH3Cocycle n x ∧
        (∀ s₁ s₂ : ℕ+ →₀ ℕ, D' < s₁ m + s₂ m → tensorCoeff s₁ s₂ w₃ = 0) := by
      by_cases hD1 : D = 1
      · refine ⟨w₂, hw₂_mem, ∅, by simp, by simp, ?_⟩
        intro s₁ s₂ hgt
        by_cases heqD : s₁ m + s₂ m = D
        · exact hw₂_pure s₁ s₂ heqD (by omega)
        · exact hw₂_D s₁ s₂ (by omega)
      · have hD2 : 2 ≤ D := by omega
        rcases exists_decomp_of_mem_subCobar2 hw₂_mem with ⟨S₂, hS₂, hw₂_eq, hmemS₂⟩
        let c : ℕ → ℕ → ZMod 2 := fun p q => tensorCoeff (Finsupp.single m p) (Finsupp.single m q) w₂
        have hcoc_c : ∀ p q r : ℕ, 0 < p → 0 < q → 0 < r → p + q + r = D →
            (Nat.choose (p + q) p : ZMod 2) * c (p + q) r +
            (Nat.choose (q + r) q : ZMod 2) * c p (q + r) = 0 := by
          intro p q r hp hq hr hpqr
          have hp_ne : Finsupp.single m p ≠ 0 := by intro h; have := congrArg (fun f => f m) h; simp at this; omega
          have hq_ne : Finsupp.single m q ≠ 0 := by intro h; have := congrArg (fun f => f m) h; simp at this; omega
          have hr_ne : Finsupp.single m r ≠ 0 := by intro h; have := congrArg (fun f => f m) h; simp at this; omega
          have h0 : tensorCoeff3 (Finsupp.single m p) (Finsupp.single m q) (Finsupp.single m r)
              (cobarDiff 2 w₂) = 0 :=
            tensorCoeff3_eq_zero_of_mem_subCobar3 hw₂_diff_mem
              (by change 1 ≤ (Finsupp.single m p) m + (Finsupp.single m q) m + (Finsupp.single m r) m; simp; omega)
          rw [tensorCoeff3_cobarDiff2_top hw₂_mem hw₂_D hp_ne hq_ne hr_ne
            (by change (Finsupp.single m p) m + (Finsupp.single m q) m + (Finsupp.single m r) m = D; simp; omega)
            hS₂ hw₂_eq] at h0
          have her_sing : ∀ k : ℕ, (Finsupp.single m k).erase m = 0 := fun k => by
            ext j; by_cases hjm : j = m
            · subst hjm; simp
            · simp [Finsupp.erase_ne hjm, Finsupp.single_eq_of_ne (Ne.symm hjm)]
          have hsum_0 : ∀ (k : ℕ) (f : (ℕ+ →₀ ℕ) → ZMod 2),
              (∑ t ∈ S₂, if t m = k then
                  f t * comulCoeff 0 0 (milnorComul (MvPolynomial.monomial (t.erase m) 1)) else 0) =
              if Finsupp.single m k ∈ S₂ then f (Finsupp.single m k) else 0 := by
            intro k f
            have hterm : ∀ t ∈ S₂,
                (if t m = k then f t * comulCoeff 0 0 (milnorComul (MvPolynomial.monomial (t.erase m) 1)) else 0) =
                if t = Finsupp.single m k then f t else 0 := by
              intro t _
              rw [comulCoeff_zero_right, MvPolynomial.coeff_monomial]
              by_cases htm : t m = k
              · rw [if_pos htm]
                by_cases her : t.erase m = 0
                · have hteq : t = Finsupp.single m k := by
                    ext j; by_cases hjm : j = m
                    · subst hjm; simp [htm]
                    · have := congrArg (fun g => g j) her
                      simp [Finsupp.erase_ne hjm] at this
                      simp [this, Finsupp.single_eq_of_ne (Ne.symm hjm)]
                  rw [if_pos her, mul_one, if_pos hteq]
                · have htne : t ≠ Finsupp.single m k := by
                    intro h; apply her; rw [h]; exact her_sing k
                  rw [if_neg her, mul_zero, if_neg htne]
              · rw [if_neg htm, if_neg (fun h => htm (by rw [h]; simp))]
            rw [Finset.sum_congr rfl hterm]
            by_cases hmem : Finsupp.single m k ∈ S₂
            · rw [if_pos hmem, Finset.sum_eq_single (Finsupp.single m k), if_pos rfl]
              · intro t _ hne; rw [if_neg hne]
              · intro h; exact absurd hmem h
            · rw [if_neg hmem]
              apply Finset.sum_eq_zero; intro t ht; rw [if_neg (fun h => hmem (by rwa [← h]))]
          have hm : (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) = m := rfl
          simp only [hm, Finsupp.single_eq_same, her_sing] at h0
          rw [hsum_0 (p + q) (fun t₁ => tensorCoeff t₁ (Finsupp.single m r) w₂),
            hsum_0 (q + r) (fun t₂ => tensorCoeff (Finsupp.single m p) t₂ w₂)] at h0
          have h1 : (if Finsupp.single m (p + q) ∈ S₂ then c (p + q) r else 0) = c (p + q) r := by
            split_ifs with hmem
            · rfl
            · symm; by_contra hne; exact hmem (hmemS₂ _ _ hne).1
          have h2 : (if Finsupp.single m (q + r) ∈ S₂ then c p (q + r) else 0) = c p (q + r) := by
            split_ifs with hmem
            · rfl
            · symm; by_contra hne; exact hmem (hmemS₂ _ _ hne).2
          rw [h1, h2] at h0
          exact h0
        have hsym_c : ∀ a b : ℕ, a < b → 2 ^ a + 2 ^ b = D → c (2 ^ a) (2 ^ b) = c (2 ^ b) (2 ^ a) :=
          fun a b _ _ => sym_pow_two_eq hn hQn hTrans hw₂_mem hw₂_diff_mem a b
        rcases pure_poly_cocycle_decomp hD2 c hcoc_c hsym_c with ⟨lam, mu, hdecomp_c⟩
        -- Subtract lam • cobarDiff 1 [X^D] and (if D = 2^{k+1}) mu • fWitness n k
        let u_D : CobarTerm 1 := lam • ((1 : ZMod 2) ⊗ₜ[ZMod 2] monAug (Finsupp.single m D) : CobarTerm 1)
        have hu_D_mem : u_D ∈ subCobar1 (n + 1) :=
          Submodule.smul_mem _ lam (Submodule.subset_span ⟨_, monAug_mem_milnorSubalg (fun k hk => by
            have hkm : k ≠ m := by intro h; subst h; dsimp [m] at hk; omega
            exact Finsupp.single_eq_of_ne (Ne.symm hkm)), rfl⟩)
        have htc_uD : ∀ s₁ s₂ : ℕ+ →₀ ℕ, D ≤ s₁ m + s₂ m →
            tensorCoeff s₁ s₂ (cobarDiff 1 u_D) =
              if s₁ m + s₂ m = D ∧ 0 < s₁ m ∧ 0 < s₂ m ∧ s₁.erase m = 0 ∧ s₂.erase m = 0 then
                lam * (Nat.choose D (s₁ m) : ZMod 2)
              else 0 := by
          intro s₁ s₂ hge
          rw [map_smul, map_smul, smul_eq_mul]
          by_cases hs1 : s₁ = 0
          · subst hs1
            have : ∀ z : CobarTerm 2, tensorCoeff 0 s₂ z = 0 := fun z => by
              induction z using TensorProduct.induction_on with
              | zero => simp
              | tmul u b =>
                rw [cobarTerm1_eq_one_tmul u, tensorCoeff_tmul, coeff_zero_eq_milnorCounit,
                  show milnorCounit (TensorProduct.lid (ZMod 2) milnorAugIdeal u).1 = 0 from
                    (TensorProduct.lid (ZMod 2) milnorAugIdeal u).2, zero_mul]
              | add x y ix iy => simp [ix, iy]
            rw [this, mul_zero, if_neg]; rintro ⟨_, h1, _⟩; simp at h1
          by_cases hs2 : s₂ = 0
          · subst hs2
            have : ∀ z : CobarTerm 2, tensorCoeff s₁ 0 z = 0 := fun z => by
              induction z using TensorProduct.induction_on with
              | zero => simp
              | tmul u b =>
                rw [cobarTerm1_eq_one_tmul u, tensorCoeff_tmul, coeff_zero_eq_milnorCounit,
                  show milnorCounit b.1 = 0 from b.2, mul_zero]
              | add x y ix iy => simp [ix, iy]
            rw [this, mul_zero, if_neg]; rintro ⟨_, _, h2, _⟩; simp at h2
          rw [tensorCoeff_cobarDiff1 hs1 hs2]
          have hsing_ne : Finsupp.single m D ≠ 0 := by intro h; have := congrArg (fun f => f m) h; simp [D] at this
          rw [milnorComul_monAug hsing_ne]
          by_cases hsumD : s₁ m + s₂ m = D
          · rw [comulCoeff_monomial_eq (n := n) (fun k hk => by
                have hkm : k ≠ m := by intro h; subst h; dsimp [m] at hk; omega
                exact Finsupp.single_eq_of_ne (Ne.symm hkm))
                (by change s₁ m + s₂ m = (Finsupp.single m D) m; rw [Finsupp.single_eq_same]; exact hsumD)]
            have hsing_er : (Finsupp.single m D).erase m = 0 := by
              ext k; by_cases hkm : k = m
              · subst hkm; simp
              · simp [Finsupp.erase_ne hkm, Finsupp.single_eq_of_ne (Ne.symm hkm)]
            rw [Finsupp.single_eq_same, hsing_er,
              show MvPolynomial.monomial (0 : ℕ+ →₀ ℕ) (1 : ZMod 2) = 1 from rfl,
              map_one, Algebra.TensorProduct.one_def, comulCoeff_tmul,
              show (1 : MilnorDual) = MvPolynomial.monomial 0 (1 : ZMod 2) from rfl,
              MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
            by_cases her1 : s₁.erase m = 0 <;> by_cases her2 : s₂.erase m = 0
            · have hs1m : 0 < s₁ m := by
                by_contra h0; apply hs1; ext k; by_cases hkm : k = m
                · subst hkm; simp; omega
                · have := congrArg (fun f => f k) her1; simpa [Finsupp.erase_ne hkm] using this
              have hs2m : 0 < s₂ m := by
                by_contra h0; apply hs2; ext k; by_cases hkm : k = m
                · subst hkm; simp; omega
                · have := congrArg (fun f => f k) her2; simpa [Finsupp.erase_ne hkm] using this
              rw [if_pos her1.symm, if_pos her2.symm, mul_one, mul_one,
                if_pos ⟨hsumD, hs1m, hs2m, her1, her2⟩]
            · rw [if_neg (Ne.symm her2), mul_zero, mul_zero, mul_zero, if_neg]
              rintro ⟨_, _, _, _, h⟩; exact her2 h
            · rw [if_neg (Ne.symm her1), zero_mul, mul_zero, mul_zero, if_neg]
              rintro ⟨_, _, _, h, _⟩; exact her1 h
            · rw [if_neg (Ne.symm her1), zero_mul, mul_zero, mul_zero, if_neg]
              rintro ⟨_, _, _, h, _⟩; exact her1 h
          · rw [comulCoeff_monomial_lt (n := n) (fun k hk => by
                have hkm : k ≠ m := by intro h; subst h; dsimp [m] at hk; omega
                exact Finsupp.single_eq_of_ne (Ne.symm hkm))
                (by change (Finsupp.single m D) m < s₁ m + s₂ m; rw [Finsupp.single_eq_same]; omega), mul_zero, if_neg]
            rintro ⟨h, _⟩; exact hsumD h
        by_cases hD_even_pow : ∃ k : ℕ, 2 ^ (k + 1) = D
        · rcases hD_even_pow with ⟨k, hkD⟩
          let w₃ := w₂ + cobarDiff 1 u_D + mu • fWitness n k
          have hw₃_mem : w₃ ∈ subCobar2 (n + 1) :=
            Submodule.add_mem _ (Submodule.add_mem _ hw₂_mem (cobarDiff1_mem_subCobar2 hu_D_mem))
              (Submodule.smul_mem _ mu (fWitness_mem_subCobar2 hn hTrans k))
          let S_f : Finset AdamsH3Idx := if mu = 1 then {.f k} else ∅
          have hS_f : ∀ x ∈ S_f, ∀ t, x ≠ .triple t := by
            intro x hx t; dsimp only [S_f] at hx
            split_ifs at hx
            · simp only [Finset.mem_singleton] at hx; rw [hx]; intro h; cases h
            · simp at hx
          refine ⟨w₃, hw₃_mem, S_f, hS_f, ?_, ?_⟩
          · rw [map_add, map_add, cobarDiff2_cobarDiff1, add_zero, map_smul]
            change cobarDiff 2 w₂ = cobarDiff 2 w₂ + mu • fCocycle n k + ∑ x ∈ S_f, adamsH3Cocycle n x
            fin_cases mu
            · simp [S_f]
            · have hmu1 : (⟨1, by decide⟩ : ZMod 2) = 1 := rfl
              simp only [S_f, hmu1, ↓reduceIte, Finset.sum_singleton, one_smul, adamsH3Cocycle]
              rw [add_assoc, add_self_zmod2, add_zero]
          · intro s₁ s₂ hgt
            have hge : D ≤ s₁ m + s₂ m := by omega
            simp only [w₃, map_add, map_smul, smul_eq_mul]
            rw [htc_uD s₁ s₂ hge, tensorCoeff_fWitness_ge hn hTrans k (by dsimp only [m] at hge; omega)]
            by_cases hsumD : s₁ m + s₂ m = D
            · by_cases hpure : 0 < s₁ m ∧ 0 < s₂ m ∧ s₁.erase m = 0 ∧ s₂.erase m = 0
              · rcases hpure with ⟨hs1m, hs2m, her1, her2⟩
                have hs1_eq : s₁ = Finsupp.single m (s₁ m) := by
                  ext j; by_cases hjm : j = m
                  · subst hjm; simp
                  · have := congrArg (fun f => f j) her1
                    simp [Finsupp.erase_ne hjm] at this
                    simp [this, Finsupp.single_eq_of_ne (Ne.symm hjm)]
                have hs2_eq : s₂ = Finsupp.single m (s₂ m) := by
                  ext j; by_cases hjm : j = m
                  · subst hjm; simp
                  · have := congrArg (fun f => f j) her2
                    simp [Finsupp.erase_ne hjm] at this
                    simp [this, Finsupp.single_eq_of_ne (Ne.symm hjm)]
                rw [if_pos ⟨hsumD, hs1m, hs2m, her1, her2⟩]
                have hc_val : tensorCoeff s₁ s₂ w₂ = c (s₁ m) (s₂ m) := by
                  conv_lhs => rw [hs1_eq, hs2_eq]
                rw [hc_val, hdecomp_c (s₁ m) (s₂ m) hs1m hs2m hsumD]
                have hiff : (∃ k' : ℕ, s₁ m = 2 ^ k' ∧ s₂ m = 2 ^ k') ↔
                    (s₁ = Finsupp.single m (2 ^ k) ∧ s₂ = Finsupp.single m (2 ^ k)) := by
                  constructor
                  · rintro ⟨k', h1, h2⟩
                    have hkk : k' = k := by
                      have : 2 ^ (k' + 1) = 2 ^ (k + 1) := by rw [pow_succ, pow_succ]; omega
                      have := Nat.pow_right_injective (by decide : 1 < 2) this; omega
                    subst hkk; exact ⟨by rw [hs1_eq, h1], by rw [hs2_eq, h2]⟩
                  · rintro ⟨h1, h2⟩
                    exact ⟨k, by rw [h1]; simp, by rw [h2]; simp⟩
                by_cases hmid : s₁ = Finsupp.single m (2 ^ k) ∧ s₂ = Finsupp.single m (2 ^ k)
                · rw [if_pos (hiff.mpr hmid), if_pos hmid, mul_one]
                  have h1 := add_self_zmod2 (lam * (Nat.choose D (s₁ m) : ZMod 2))
                  have h2 := add_self_zmod2 mu
                  calc lam * (Nat.choose D (s₁ m) : ZMod 2) + mu + lam * (Nat.choose D (s₁ m) : ZMod 2) + mu
                      = (lam * (Nat.choose D (s₁ m) : ZMod 2) + lam * (Nat.choose D (s₁ m) : ZMod 2)) + (mu + mu) := by abel
                    _ = 0 := by rw [h1, h2, add_zero]
                · rw [if_neg (fun h => hmid (hiff.mp h)), if_neg hmid, mul_zero, add_zero, add_zero]
                  exact add_self_zmod2 _
              · rw [if_neg (fun h => hpure h.2), add_zero]
                have hcond : s₁ m = 0 ∨ s₂ m = 0 ∨ s₁.erase m ≠ 0 ∨ s₂.erase m ≠ 0 := by
                  by_contra hall; push_neg at hall
                  exact hpure ⟨by omega, by omega, hall.2.2.1, hall.2.2.2⟩
                rw [hw₂_pure s₁ s₂ hsumD hcond, zero_add, if_neg, mul_zero]
                rintro ⟨rfl, rfl⟩
                apply hpure
                refine ⟨by dsimp only [m]; simp, by dsimp only [m]; simp, ?_, ?_⟩ <;>
                · ext j; by_cases hjm : j = m
                  · subst hjm; simp
                  · dsimp only [m] at hjm ⊢; simp [Finsupp.erase_ne hjm, Finsupp.single_eq_of_ne (Ne.symm hjm)]
            · rw [hw₂_D s₁ s₂ (by omega), if_neg (fun h => hsumD h.1), add_zero, zero_add, if_neg, mul_zero]
              rintro ⟨rfl, rfl⟩; apply hsumD
              dsimp only [m]; simp only [Finsupp.single_eq_same]; rw [← hkD, pow_succ]; omega
        · -- D is not a power of 2: just subtract cobarDiff 1 u_D!
          let w₃ := w₂ + cobarDiff 1 u_D
          have hw₃_mem : w₃ ∈ subCobar2 (n + 1) :=
            Submodule.add_mem _ hw₂_mem (cobarDiff1_mem_subCobar2 hu_D_mem)
          refine ⟨w₃, hw₃_mem, ∅, by simp, by rw [map_add, cobarDiff2_cobarDiff1, add_zero, Finset.sum_empty, add_zero], ?_⟩
          intro s₁ s₂ hgt
          have hge : D ≤ s₁ m + s₂ m := by omega
          rw [map_add, htc_uD s₁ s₂ hge]
          by_cases hsumD : s₁ m + s₂ m = D
          · by_cases hpure : 0 < s₁ m ∧ 0 < s₂ m ∧ s₁.erase m = 0 ∧ s₂.erase m = 0
            · rcases hpure with ⟨hs1m, hs2m, her1, her2⟩
              have hs1_eq : s₁ = Finsupp.single m (s₁ m) := by
                ext j; by_cases hjm : j = m
                · subst hjm; simp
                · have := congrArg (fun f => f j) her1
                  simp [Finsupp.erase_ne hjm] at this
                  simp [this, Finsupp.single_eq_of_ne (Ne.symm hjm)]
              have hs2_eq : s₂ = Finsupp.single m (s₂ m) := by
                ext j; by_cases hjm : j = m
                · subst hjm; simp
                · have := congrArg (fun f => f j) her2
                  simp [Finsupp.erase_ne hjm] at this
                  simp [this, Finsupp.single_eq_of_ne (Ne.symm hjm)]
              rw [if_pos ⟨hsumD, hs1m, hs2m, her1, her2⟩]
              have hc_val : tensorCoeff s₁ s₂ w₂ = c (s₁ m) (s₂ m) := by
                conv_lhs => rw [hs1_eq, hs2_eq]
              rw [hc_val, hdecomp_c (s₁ m) (s₂ m) hs1m hs2m hsumD, if_neg, add_zero]
              · exact add_self_zmod2 _
              · rintro ⟨k, h1, h2⟩
                exact hD_even_pow ⟨k, by rw [pow_succ]; omega⟩
            · rw [if_neg (fun h => hpure h.2), add_zero]
              have hcond : s₁ m = 0 ∨ s₂ m = 0 ∨ s₁.erase m ≠ 0 ∨ s₂.erase m ≠ 0 := by
                by_contra hall; push_neg at hall
                exact hpure ⟨by omega, by omega, hall.2.2.1, hall.2.2.2⟩
              exact hw₂_pure s₁ s₂ hsumD hcond
          · rw [hw₂_D s₁ s₂ (by omega), if_neg (fun h => hsumD h.1), add_zero]
    rcases hstep5 with ⟨w₃, hw₃_mem, S_f, hS_f, hw₃_diff_eq, hw₃_D'⟩
    have hw₃_diff_mem : cobarDiff 2 w₃ ∈ subCobar3 n := by
      have h1 : cobarDiff 2 w₃ = cobarDiff 2 w₂ + ∑ x ∈ S_f, adamsH3Cocycle n x := by
        rw [hw₃_diff_eq, add_assoc, add_self_zmod2, add_zero]
      rw [h1]
      refine Submodule.add_mem _ hw₂_diff_mem (Submodule.sum_mem _ fun x hx => ?_)
      cases x with
      | f i => exact hTrans.f_mem n i hn
      | gh j i _ => exact hTrans.gH_mem n j i hn
      | triple t => exact absurd rfl (hS_f (.triple t) hx t)
    rcases ih w₃ hw₃_mem hw₃_D' hw₃_diff_mem with ⟨w₀, hw₀_mem, S_ih, hS_ih, hih_eq⟩
    rcases add_h3_finset_symmDiff (n := n) S_ih S_f hS_ih hS_f with ⟨S_mid, hS_mid, hmid_eq⟩
    rcases add_h3_finset_symmDiff (n := n) S_mid S_gh hS_mid hS_gh with ⟨S_tot, hS_tot, htot_eq⟩
    refine ⟨w₀ + w_gh, Submodule.add_mem _ hw₀_mem hw_gh_mem, S_tot, hS_tot, ?_⟩
    rw [← hw₁_diff, hw₂_diff_eq, hw₃_diff_eq, hih_eq, map_add, ← htot_eq, ← hmid_eq]
    abel

/-- Main descent theorem for Stage 3: any `w ∈ subCobar2 (n + 1)` with `cobarDiff 2 w ∈ subCobar3 n`
satisfies `cobarDiff 2 w = cobarDiff 2 w₀ + ∑ x ∈ S, adamsH3Cocycle n x` for some `w₀ ∈ subCobar2 n`
and `S : Finset AdamsH3Idx` containing no `.triple t`. -/
theorem subCobar2_descent {n : ℕ} (hn : 1 ≤ n)
    (hQn : AdamsQnInvariant n) (hTrans : AdamsTransgressiveCocycles)
    {w : CobarTerm 2} (hw : w ∈ subCobar2 (n + 1)) (hdiff : cobarDiff 2 w ∈ subCobar3 n) :
    ∃ w₀ ∈ subCobar2 n, ∃ S : Finset AdamsH3Idx,
      (∀ x ∈ S, ∀ t, x ≠ .triple t) ∧
      cobarDiff 2 w = cobarDiff 2 w₀ + ∑ x ∈ S, adamsH3Cocycle n x := by
  let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  rcases exists_decomp_of_mem_subCobar2 hw with ⟨S, _, _, hmemS⟩
  let D : ℕ := S.sup (fun s => s m) + S.sup (fun s => s m)
  apply subCobar2_descent_aux hn hQn hTrans D w hw _ hdiff
  intro s₁ s₂ hgt
  change D < s₁ m + s₂ m at hgt
  by_contra hne
  rcases hmemS s₁ s₂ hne with ⟨h1, h2⟩
  have hle1 : s₁ m ≤ S.sup (fun s => s m) := Finset.le_sup (f := fun s => s m) h1
  have hle2 : s₂ m ≤ S.sup (fun s => s m) := Finset.le_sup (f := fun s => s m) h2
  omega

end HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep.Descent
