import HopfInvariantOne.Specs.Chapter2ExtBundles

/-!
# Elementary cochain calculus of the coefficient cobar complex `C^*(M(k)*)`

This file proves the interface bundle `HopfInvariantOne.Specs.Chapter2ExtBundles.Basic`
for every `k ≥ 2`, i.e. the elementary cochain calculus of the coefficient cobar complex
`C^*(M(k)*) = M(k)* ⊗ F(A*)` of Adams 1960, §2.2 (p. 33) and §2.6 (p. 51):

* the coefficient differential `d` of `C^*(M(k)*)` squares to zero
  (`diff_comp_diff`), using the primitivity of `ξ₁^{2^k}`, `ξ₁^{2^{k+1}}`
  (`milnorBarComul_xiOnePowTwo`) and `cobarDiff_comp_cobarDiff`;
* `d` and the cobar differential `δ` of `F(A*)` preserve the internal-degree pieces
  (`diff_mem_piece`, `cobarDiff_mem_piece`), the latter requiring the gradedness of the
  Milnor coproduct `φ*` with respect to the weights `deg ξ_i = 2^i - 1`;
* `j*` is a cochain map, `i₂*` and `i₃*` intertwine `d` with `id ⊗ δ` on the image complex,
  both kill the `j*`-cochains and all `0`-coboundaries;
* the explicit differential formulas on `m₁* ⊗ w`, `m₂* ⊗ w`, `m₃* ⊗ w`, and the fact that
  `i₂*` (resp. `i₃*`) fixes the `m₂* ⊗ w` (resp. `m₃* ⊗ w`);
* the families `j^*(h_i)` and `j^*(h_i h_l)` consist of cocycles.
-/

namespace HopfInvariantOne.Impl.Chapter2Ext.Basic

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.Chapter2Ext

/-! ### A characteristic-`2` helper -/

private theorem add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (z : M) :
    z + z = 0 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : ZMod 2) • z = 0 := by rw [h2z, zero_smul]
  rwa [two_smul] at h2

/-! ### The differential on pure tensors -/

/-- The coefficient cobar differential on a pure tensor `f ⊗ w`: the coaction term
`Σ f(i) · m₁* ⊗ (w ⊗ ξ₁^{2^{k_i}})` plus the cobar differential on the `F(A*)`-factor. -/
theorem mCobarDiff_tmul (k s : ℕ) (f : MStar k) (w : CobarTerm s) :
    mCobarDiff k s (f ⊗ₜ[ZMod 2] w) =
      f 1 • (mStarOne k ⊗ₜ[ZMod 2] (w ⊗ₜ[ZMod 2] xiOnePowTwo k)) +
        f 2 • (mStarOne k ⊗ₜ[ZMod 2] (w ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1))) +
        (f ⊗ₜ[ZMod 2] cobarDiff s w) := by
  change mCoactionTerm k s (f ⊗ₜ[ZMod 2] w) +
      (TensorProduct.map LinearMap.id (cobarDiff s)) (f ⊗ₜ[ZMod 2] w) = _
  rw [TensorProduct.map_tmul]
  change (f 1 • coactionTermAux k s k + f 2 • coactionTermAux k s (k + 1)) w + _ = _
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
  rfl

theorem i2Star_tmul (k s : ℕ) (f : MStar k) (w : CobarTerm s) :
    i2StarCochain k s (f ⊗ₜ[ZMod 2] w) = f 1 • (mStarTwo k ⊗ₜ[ZMod 2] w) := by
  simp [i2StarCochain, TensorProduct.map_tmul, TensorProduct.smul_tmul]

theorem i3Star_tmul (k s : ℕ) (f : MStar k) (w : CobarTerm s) :
    i3StarCochain k s (f ⊗ₜ[ZMod 2] w) = f 2 • (mStarThree k ⊗ₜ[ZMod 2] w) := by
  simp [i3StarCochain, TensorProduct.map_tmul, TensorProduct.smul_tmul]

theorem jStar_apply (k s : ℕ) (w : CobarTerm s) :
    jStarCochain k s w = mStarOne k ⊗ₜ[ZMod 2] w := rfl

/-- Primitivity of `ξ₁^{2^i}`: the cobar differential of `w ⊗ ξ₁^{2^i}` only differentiates
the `F^s(A*)`-factor. -/
theorem cobarDiff_tmul_xiOnePowTwo (s i : ℕ) (w : CobarTerm s) :
    cobarDiff (s + 1) (w ⊗ₜ[ZMod 2] xiOnePowTwo i) =
      (cobarDiff s w) ⊗ₜ[ZMod 2] xiOnePowTwo i := by
  have h : cobarDiff (s + 1) (w ⊗ₜ[ZMod 2] xiOnePowTwo i) =
      ((cobarDiff s w) ⊗ₜ[ZMod 2] (xiOnePowTwo i : milnorAugIdeal) : CobarTerm (s + 2)) +
      ((TensorProduct.assoc (ZMod 2) (CobarTerm s) milnorAugIdeal milnorAugIdeal).symm
        (w ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo i)) : CobarTerm (s + 2)) := rfl
  rw [h, milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero, add_zero]

theorem cobarDiff_hCocycle (i : ℕ) : cobarDiff 1 (hCocycle i) = 0 := by
  have h : cobarDiff 1 (hCocycle i) =
      ((cobarDiff 0 (1 : ZMod 2)) ⊗ₜ[ZMod 2] (xiOnePowTwo i : milnorAugIdeal) : CobarTerm 2) +
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo i)) : CobarTerm 2) := rfl
  rw [h, milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero, add_zero]
  change (0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiOnePowTwo i = 0
  exact TensorProduct.zero_tmul _ _

theorem cobarDiff_hPairCocycle (i l : ℕ) : cobarDiff 2 (hPairCocycle i l) = 0 := by
  have h := cobarDiff_cobarMul 1 1 (hCocycle i) (hCocycle l)
  rw [cobarDiff_hCocycle i, cobarDiff_hCocycle l] at h
  simp only [LinearMap.map_zero, LinearMap.zero_apply, LinearEquiv.map_zero, add_zero] at h
  exact h

/-! ### The explicit differential formulas on the dual basis -/

theorem diff_mStarOne (k s : ℕ) (w : CobarTerm s) :
    mCobarDiff k s (mStarOne k ⊗ₜ[ZMod 2] w) = mStarOne k ⊗ₜ[ZMod 2] cobarDiff s w := by
  rw [mCobarDiff_tmul]
  simp [mStarOne]

theorem diff_mStarTwo (k s : ℕ) (w : CobarTerm s) :
    mCobarDiff k s (mStarTwo k ⊗ₜ[ZMod 2] w) =
      (mStarOne k ⊗ₜ[ZMod 2] (w ⊗ₜ[ZMod 2] xiOnePowTwo k)) +
        (mStarTwo k ⊗ₜ[ZMod 2] cobarDiff s w) := by
  rw [mCobarDiff_tmul]
  simp [mStarTwo]

theorem diff_mStarThree (k s : ℕ) (w : CobarTerm s) :
    mCobarDiff k s (mStarThree k ⊗ₜ[ZMod 2] w) =
      (mStarOne k ⊗ₜ[ZMod 2] (w ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1))) +
        (mStarThree k ⊗ₜ[ZMod 2] cobarDiff s w) := by
  rw [mCobarDiff_tmul]
  simp [mStarThree]

/-! ### `d² = 0` in the coefficient cobar complex -/

theorem diff_comp_diff (k : ℕ) : ∀ (s : ℕ) (z : MCochain k s),
    mCobarDiff k (s + 1) (mCobarDiff k s z) = 0 := by
  intro s z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [LinearMap.map_add, LinearMap.map_add, hx, hy]; rfl
  | tmul f w =>
      have hz : cobarDiff (s + 1) (cobarDiff s w) = 0 :=
        LinearMap.congr_fun (cobarDiff_comp_cobarDiff s) w
      rw [mCobarDiff_tmul, LinearMap.map_add, LinearMap.map_add, LinearMap.map_smul,
        LinearMap.map_smul, diff_mStarOne, diff_mStarOne]
      rw [mCobarDiff_tmul, hz, TensorProduct.tmul_zero]
      rw [cobarDiff_tmul_xiOnePowTwo, cobarDiff_tmul_xiOnePowTwo, add_zero]
      exact add_self_zmod2 _

/-! ### Degree pieces of `A*`, `Ā*` and the gradedness of the Milnor coproduct -/

/-- `ξ_m` is weighted-homogeneous of degree `2 ^ m - 1`. -/
theorem xi_mem_milnorDegreePiece (m : ℕ) : xi m ∈ milnorDegreePiece (2 ^ m - 1) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [xi_zero]
    exact MvPolynomial.isWeightedHomogeneous_one (ZMod 2) milnorVarDeg
  · rw [xi_pos hm]
    have h := MvPolynomial.isWeightedHomogeneous_X (ZMod 2) milnorVarDeg (⟨m, hm⟩ : ℕ+)
    rwa [show milnorVarDeg (⟨m, hm⟩ : ℕ+) = 2 ^ m - 1 from rfl] at h

/-- `ξ₁^{2^i} ∈ Ā*` lies in internal degree `2 ^ i`. -/
theorem xiOnePowTwo_mem_augDegreePiece (i : ℕ) : xiOnePowTwo i ∈ augDegreePiece (2 ^ i) := by
  show (xiOnePowTwo i).1 ∈ milnorDegreePiece (2 ^ i)
  have h1 : MvPolynomial.IsWeightedHomogeneous milnorVarDeg (xi 1) (2 ^ 1 - 1) :=
    xi_mem_milnorDegreePiece 1
  have h2 := MvPolynomial.IsWeightedHomogeneous.pow h1 (2 ^ i)
  simpa using h2

private theorem milnorCounit_monomial_eq_zero {d : ℕ+ →₀ ℕ} {c : ZMod 2}
    (h : ∃ x ∈ d.support, 1 ≤ d x) :
    milnorCounit (MvPolynomial.monomial d c) = 0 := by
  rw [MvPolynomial.monomial_eq, map_mul]
  obtain ⟨x, hx, hdx⟩ := h
  have hprod : milnorCounit (d.prod fun n e => (MvPolynomial.X n : MilnorDual) ^ e) = 0 := by
    rw [show (d.prod fun n e => (MvPolynomial.X n : MilnorDual) ^ e) =
        ∏ y ∈ d.support, (MvPolynomial.X y : MilnorDual) ^ (d y) from rfl, map_prod]
    refine Finset.prod_eq_zero (i := x) hx ?_
    rw [map_pow, milnorCounit_xi_pos, zero_pow]
    omega
  rw [hprod, mul_zero]

private theorem milnorCounit_eq_zero_of_pos {n : ℕ} {p : MilnorDual}
    (hp : MvPolynomial.IsWeightedHomogeneous milnorVarDeg p n) (hn : 1 ≤ n) :
    milnorCounit p = 0 := by
  rw [MvPolynomial.as_sum p, map_sum]
  refine Finset.sum_eq_zero ?_
  intro d hd
  refine milnorCounit_monomial_eq_zero ?_
  have hcoeff : MvPolynomial.coeff d p ≠ 0 := by
    rw [MvPolynomial.mem_support_iff] at hd
    exact hd
  have hw : d.weight milnorVarDeg = n := hp hcoeff
  by_contra hcon
  push_neg at hcon
  have hz : ∀ x ∈ d.support, d x * milnorVarDeg x = 0 := by
    intro x hx'
    have hlt : d x < 1 := hcon x hx'
    have hzero : d x = 0 := by omega
    rw [hzero, zero_mul]
  have hzero : d.weight milnorVarDeg = 0 := by
    show (∑ x ∈ d.support, d x * milnorVarDeg x) = 0
    exact Finset.sum_eq_zero hz
  omega

/-- `augProj : A* → Ā*` preserves the internal degree. -/
theorem augProj_mem_augDegreePiece {i : ℕ} {p : MilnorDual}
    (hp : p ∈ milnorDegreePiece i) : augProj p ∈ augDegreePiece i := by
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    have h1 : (algebraMap (ZMod 2) MilnorDual (milnorCounit p)) ∈ milnorDegreePiece 0 :=
      MvPolynomial.isWeightedHomogeneous_C milnorVarDeg (milnorCounit p)
    show (p - algebraMap (ZMod 2) MilnorDual (milnorCounit p)) ∈ milnorDegreePiece 0
    exact Submodule.sub_mem _ hp h1
  · have hc : milnorCounit p = 0 := milnorCounit_eq_zero_of_pos hp hi
    show (p - algebraMap (ZMod 2) MilnorDual (milnorCounit p)) ∈ milnorDegreePiece i
    rw [hc, map_zero, sub_zero]
    exact hp

/-- The bidegree-`n` piece of `A* ⊗ A*`, spanned by the pure tensors `p ⊗ q` with
`deg p + deg q = n`. -/
noncomputable def milnorTensorPiece (n : ℕ) :
    Submodule (ZMod 2) (TensorProduct (ZMod 2) MilnorDual MilnorDual) :=
  Submodule.span (ZMod 2)
    { u | ∃ i j : ℕ, i + j = n ∧ ∃ p ∈ milnorDegreePiece i, ∃ q ∈ milnorDegreePiece j,
      u = p ⊗ₜ[ZMod 2] q }

/-- The bidegree-`n` piece of `Ā* ⊗ Ā*`. -/
noncomputable def augTensorPiece (n : ℕ) :
    Submodule (ZMod 2) (TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal) :=
  Submodule.span (ZMod 2)
    { u | ∃ i j : ℕ, i + j = n ∧ ∃ b ∈ augDegreePiece i, ∃ c ∈ augDegreePiece j,
      u = b ⊗ₜ[ZMod 2] c }

theorem one_mem_milnorTensorPiece :
    (1 : TensorProduct (ZMod 2) MilnorDual MilnorDual) ∈ milnorTensorPiece 0 := by
  refine Submodule.subset_span ⟨0, 0, rfl, 1, ?_, 1, ?_, ?_⟩
  · exact MvPolynomial.isWeightedHomogeneous_one (ZMod 2) milnorVarDeg
  · exact MvPolynomial.isWeightedHomogeneous_one (ZMod 2) milnorVarDeg
  · exact Algebra.TensorProduct.one_def.symm

theorem milnorTensorPiece_mul {i j : ℕ} {u v : TensorProduct (ZMod 2) MilnorDual MilnorDual}
    (hu : u ∈ milnorTensorPiece i) (hv : v ∈ milnorTensorPiece j) :
    u * v ∈ milnorTensorPiece (i + j) := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
      induction hu using Submodule.span_induction with
      | mem x hx =>
          obtain ⟨i₁, i₂, hi, p, hp, q, hq, rfl⟩ := hx
          obtain ⟨j₁, j₂, hj, r, hr, s, hs, rfl⟩ := hy
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          refine Submodule.subset_span ⟨i₁ + j₁, i₂ + j₂, by omega, p * r, ?_, q * s, ?_, rfl⟩
          · exact MvPolynomial.IsWeightedHomogeneous.mul hp hr
          · exact MvPolynomial.IsWeightedHomogeneous.mul hq hs
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c x _ ih =>
          rw [smul_mul_assoc]
          exact Submodule.smul_mem _ _ ih
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c y _ ih =>
      rw [mul_comm u (c • y), smul_mul_assoc, mul_comm y u]
      exact Submodule.smul_mem _ _ ih

/-- The Milnor coproduct of a generator `ξ_x` is bidegree-homogeneous of total degree
`deg ξ_x = 2 ^ x - 1`. -/
theorem milnorComul_X_mem (x : ℕ+) :
    milnorComul (MvPolynomial.X x) ∈ milnorTensorPiece (milnorVarDeg x) := by
  have harith : ∀ i : ℕ, i ≤ (x : ℕ) →
      2 ^ i * (2 ^ ((x : ℕ) - i) - 1) + (2 ^ i - 1) = 2 ^ (x : ℕ) - 1 := by
    intro i _
    have hpow : 2 ^ i * 2 ^ ((x : ℕ) - i) = 2 ^ (x : ℕ) := by
      rw [← pow_add]
      congr 1
      omega
    have hle : (2 : ℕ) ^ i ≤ 2 ^ (x : ℕ) := Nat.pow_le_pow_right (by omega) (by omega)
    have hB : 1 ≤ (2 : ℕ) ^ i := Nat.one_le_pow _ _ (by omega)
    rw [Nat.mul_sub, mul_one, hpow, ← Nat.add_sub_assoc hB, Nat.sub_add_cancel hle]
  have h : milnorComul (MvPolynomial.X x) =
      ∑ i ∈ Finset.range ((x : ℕ) + 1),
        ((xi ((x : ℕ) - i)) ^ (2 ^ i)) ⊗ₜ[ZMod 2] (xi i) := by
    simp only [milnorComul, MvPolynomial.aeval_X, PNat.mk_coe]
  rw [h]
  refine Submodule.sum_mem _ ?_
  intro i hi
  rw [Finset.mem_range] at hi
  refine Submodule.subset_span ⟨2 ^ i * (2 ^ ((x : ℕ) - i) - 1), 2 ^ i - 1, ?_,
    (xi ((x : ℕ) - i)) ^ (2 ^ i), ?_, xi i, ?_, rfl⟩
  · show (2 ^ i * (2 ^ ((x : ℕ) - i) - 1) + (2 ^ i - 1)) = milnorVarDeg x
    exact harith i (by omega)
  · exact MvPolynomial.IsWeightedHomogeneous.pow (xi_mem_milnorDegreePiece ((x : ℕ) - i)) (2 ^ i)
  · exact xi_mem_milnorDegreePiece i

theorem milnorComul_X_pow_mem (x : ℕ+) (e : ℕ) :
    milnorComul ((MvPolynomial.X x : MilnorDual) ^ e) ∈ milnorTensorPiece (e * milnorVarDeg x) := by
  induction e with
  | zero =>
      rw [pow_zero, map_one]
      simpa using one_mem_milnorTensorPiece
  | succ e ih =>
      rw [pow_succ, map_mul, Nat.add_mul, one_mul]
      exact milnorTensorPiece_mul ih (milnorComul_X_mem x)

private theorem prod_mem_milnorTensorPiece {ι : Type*} (s : Finset ι)
    (u : ι → TensorProduct (ZMod 2) MilnorDual MilnorDual) (d : ι → ℕ)
    (h : ∀ x ∈ s, u x ∈ milnorTensorPiece (d x)) :
    (∏ x ∈ s, u x) ∈ milnorTensorPiece (∑ x ∈ s, d x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_milnorTensorPiece
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      refine milnorTensorPiece_mul (h a (Finset.mem_insert_self a s)) ?_
      refine ih ?_
      intro x hx
      exact h x (Finset.mem_insert_of_mem hx)

theorem milnorComul_monomial_mem (d : ℕ+ →₀ ℕ) (c : ZMod 2) :
    milnorComul (MvPolynomial.monomial d c) ∈ milnorTensorPiece (d.weight milnorVarDeg) := by
  have hmono : MvPolynomial.monomial d c =
      c • (d.prod fun n e => (MvPolynomial.X n : MilnorDual) ^ e) := by
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.monomial_eq]
  rw [hmono, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hprod : (d.prod fun n e => (MvPolynomial.X n : MilnorDual) ^ e) =
      ∏ x ∈ d.support, (MvPolynomial.X x : MilnorDual) ^ (d x) := rfl
  have hmap : milnorComul (∏ x ∈ d.support, (MvPolynomial.X x : MilnorDual) ^ (d x)) =
      ∏ x ∈ d.support, milnorComul ((MvPolynomial.X x : MilnorDual) ^ (d x)) :=
    map_prod milnorComul _ _
  rw [hprod, hmap]
  refine prod_mem_milnorTensorPiece d.support _ _ ?_
  intro x _
  exact milnorComul_X_pow_mem x (d x)

/-- The Milnor coproduct `φ*` preserves the internal grading: the coproduct of an element of
internal degree `n` is a sum of pure tensors of bidegrees adding up to `n`. -/
theorem milnorComul_mem_milnorTensorPiece {n : ℕ} {p : MilnorDual}
    (hp : MvPolynomial.IsWeightedHomogeneous milnorVarDeg p n) :
    milnorComul p ∈ milnorTensorPiece n := by
  rw [MvPolynomial.as_sum p, map_sum]
  refine Submodule.sum_mem _ ?_
  intro d hd
  have hcoeff : MvPolynomial.coeff d p ≠ 0 := by
    rw [MvPolynomial.mem_support_iff] at hd
    exact hd
  have hw : d.weight milnorVarDeg = n := hp hcoeff
  rw [← hw]
  exact milnorComul_monomial_mem d (MvPolynomial.coeff d p)

private theorem map_augProj_mem (j : ℕ) {u : TensorProduct (ZMod 2) MilnorDual MilnorDual}
    (hu : u ∈ milnorTensorPiece j) :
    (TensorProduct.map augProj augProj) u ∈ augTensorPiece j := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i₁, i₂, hi, p, hp, q, hq, rfl⟩ := hx
      rw [TensorProduct.map_tmul]
      exact Submodule.subset_span ⟨i₁, i₂, hi, augProj p, augProj_mem_augDegreePiece hp,
        augProj q, augProj_mem_augDegreePiece hq, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

/-- The reduced coproduct `φ̄*` of an element of internal degree `j` is a sum of pure tensors
of bidegrees adding up to `j`. -/
theorem milnorBarComul_mem_augTensorPiece {j : ℕ} {b : milnorAugIdeal}
    (hb : b ∈ augDegreePiece j) : milnorBarComul b ∈ augTensorPiece j := by
  have h1 : milnorComul (b : MilnorDual) ∈ milnorTensorPiece j :=
    milnorComul_mem_milnorTensorPiece hb
  have h2 : milnorBarComul b =
      (TensorProduct.map augProj augProj) (milnorComul (b : MilnorDual)) := rfl
  rw [h2]
  exact map_augProj_mem j h1

/-! ### The cobar differential preserves the internal degree -/

/-- If a linear map `L` sends the generators of `augTensorPiece j` into a submodule `P`, then
it sends all of `augTensorPiece j` into `P`. -/
private theorem augTensorPiece_map {X : Type*} [AddCommGroup X] [Module (ZMod 2) X]
    {j : ℕ} {P : Submodule (ZMod 2) X}
    (L : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal →ₗ[ZMod 2] X)
    (hgen : ∀ (j₁ j₂ : ℕ), j₁ + j₂ = j → ∀ b₁ ∈ augDegreePiece j₁, ∀ b₂ ∈ augDegreePiece j₂,
      L (b₁ ⊗ₜ[ZMod 2] b₂) ∈ P)
    {u : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal} (hu : u ∈ augTensorPiece j) :
    L u ∈ P := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨j₁, j₂, hjj, b₁, hb₁, b₂, hb₂, rfl⟩ := hv
      exact hgen j₁ j₂ hjj b₁ hb₁ b₂ hb₂
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add v₁ v₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c v _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

/-- Reassociating `a ⊗ (b₁ ⊗ b₂)` into `(a ⊗ b₁) ⊗ b₂` sends the bidegree pieces into
the corresponding internal-degree piece of the cobar complex. -/
private theorem assoc_symm_mem_cobarDegreePiece {s i j t : ℕ} (hij : i + j = t)
    {a : CobarTerm s} (ha : a ∈ cobarDegreePiece s i)
    {u : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal} (hu : u ∈ augTensorPiece j) :
    (TensorProduct.assoc (ZMod 2) (CobarTerm s) milnorAugIdeal milnorAugIdeal).symm
      (a ⊗ₜ[ZMod 2] u) ∈ cobarDegreePiece (s + 2) t := by
  have hgen : ∀ (j₁ j₂ : ℕ), j₁ + j₂ = j → ∀ b₁ ∈ augDegreePiece j₁, ∀ b₂ ∈ augDegreePiece j₂,
      ((TensorProduct.assoc (ZMod 2) (CobarTerm s) milnorAugIdeal milnorAugIdeal).symm.toLinearMap.comp
        (TensorProduct.mk (ZMod 2) (CobarTerm s)
          (TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal) a)) (b₁ ⊗ₜ[ZMod 2] b₂) ∈
        cobarDegreePiece (s + 2) t := by
    intro j₁ j₂ hjj b₁ hb₁ b₂ hb₂
    have hL : ((TensorProduct.assoc (ZMod 2) (CobarTerm s) milnorAugIdeal milnorAugIdeal).symm.toLinearMap.comp
        (TensorProduct.mk (ZMod 2) (CobarTerm s)
          (TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal) a)) (b₁ ⊗ₜ[ZMod 2] b₂) =
        (TensorProduct.assoc (ZMod 2) (CobarTerm s) milnorAugIdeal milnorAugIdeal).symm
          (a ⊗ₜ[ZMod 2] (b₁ ⊗ₜ[ZMod 2] b₂)) := rfl
    rw [hL, TensorProduct.assoc_symm_tmul]
    exact Submodule.subset_span ⟨i + j₁, j₂, by omega, a ⊗ₜ[ZMod 2] (b₁ : milnorAugIdeal),
      Submodule.subset_span ⟨i, j₁, rfl, a, ha, b₁, hb₁, rfl⟩, b₂, hb₂, rfl⟩
  have h := augTensorPiece_map
    ((TensorProduct.assoc (ZMod 2) (CobarTerm s) milnorAugIdeal milnorAugIdeal).symm.toLinearMap.comp
      (TensorProduct.mk (ZMod 2) (CobarTerm s)
        (TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal) a)) hgen hu
  have hLu : ((TensorProduct.assoc (ZMod 2) (CobarTerm s) milnorAugIdeal milnorAugIdeal).symm.toLinearMap.comp
      (TensorProduct.mk (ZMod 2) (CobarTerm s)
        (TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal) a)) u =
      (TensorProduct.assoc (ZMod 2) (CobarTerm s) milnorAugIdeal milnorAugIdeal).symm
        (a ⊗ₜ[ZMod 2] u) := rfl
  rw [hLu] at h
  exact h

/-- The cobar differential `δ : F^s(A*) → F^{s+1}(A*)` preserves the internal-degree pieces
(Adams 1960, §2.2, p. 33). -/
theorem cobarDiff_mem_cobarDegreePiece (s : ℕ) : ∀ (t : ℕ) {w : CobarTerm s},
    w ∈ cobarDegreePiece s t → cobarDiff s w ∈ cobarDegreePiece (s + 1) t := by
  induction s with
  | zero =>
      intro t w _hw
      have h : cobarDiff 0 w = 0 := rfl
      rw [h]
      exact Submodule.zero_mem _
  | succ s ih =>
      intro t
      have key : ∀ (i j : ℕ), i + j = t → ∀ a ∈ cobarDegreePiece s i, ∀ b ∈ augDegreePiece j,
          cobarDiff (s + 1) (a ⊗ₜ[ZMod 2] (b : milnorAugIdeal)) ∈ cobarDegreePiece (s + 2) t := by
        intro i j hij a ha b hb
        have hstep : cobarDiff (s + 1) (a ⊗ₜ[ZMod 2] (b : milnorAugIdeal)) =
            ((cobarDiff s a) ⊗ₜ[ZMod 2] (b : milnorAugIdeal) : CobarTerm (s + 2)) +
            ((TensorProduct.assoc (ZMod 2) (CobarTerm s) milnorAugIdeal milnorAugIdeal).symm
              (a ⊗ₜ[ZMod 2] (milnorBarComul b)) : CobarTerm (s + 2)) := rfl
        rw [hstep]
        refine Submodule.add_mem _ ?_ ?_
        · exact Submodule.subset_span ⟨i, j, hij, cobarDiff s a, ih i ha, b, hb, rfl⟩
        · exact assoc_symm_mem_cobarDegreePiece hij ha (milnorBarComul_mem_augTensorPiece hb)
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
          obtain ⟨i, j, hij, a, ha, b, hb, rfl⟩ := hx
          exact key i j hij a ha b hb
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-! ### Degree pieces of `M(k)*` -/

theorem mStarOne_mem_mStarPiece (k : ℕ) : mStarOne k ∈ mStarPiece k 0 :=
  Submodule.subset_span ⟨0, rfl, rfl⟩

theorem mStarTwo_mem_mStarPiece (k : ℕ) : mStarTwo k ∈ mStarPiece k (2 ^ k) := by
  refine Submodule.subset_span ⟨1, ?_, rfl⟩
  simp [mStarDeg]

theorem mStarThree_mem_mStarPiece (k : ℕ) : mStarThree k ∈ mStarPiece k (2 ^ (k + 1)) := by
  refine Submodule.subset_span ⟨2, ?_, rfl⟩
  simp [mStarDeg]

/-- If `f ∈ M(k)*` is homogeneous of internal degree `i ≠ 2 ^ k`, then its `m₂*`-coordinate
vanishes. -/
theorem mStarPiece_eval_one (k i : ℕ) {f : MStar k} (hf : f ∈ mStarPiece k i)
    (h : i ≠ 2 ^ k) : f 1 = 0 := by
  let p : Submodule (ZMod 2) (MStar k) :=
    { carrier := { g : MStar k | g 1 = 0 }
      add_mem' := by
        intro a b ha hb
        change a 1 = 0 at ha
        change b 1 = 0 at hb
        change a 1 + b 1 = 0
        rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := by
        intro r a ha
        change a 1 = 0 at ha
        change (r • a) 1 = 0
        rw [Pi.smul_apply, ha, smul_zero] }
  have hle : mStarPiece k i ≤ p := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨idx, hdeg, rfl⟩
    change (if (1 : Fin 3) = idx then (1 : ZMod 2) else 0) = 0
    have hidx : idx ≠ (1 : Fin 3) := by
      intro hidx
      subst hidx
      have h2 : mStarDeg k (1 : Fin 3) = 2 ^ k := by simp [mStarDeg]
      rw [h2] at hdeg
      exact h hdeg.symm
    simp [Ne.symm hidx]
  exact hle hf

/-- If `f ∈ M(k)*` is homogeneous of internal degree `i ≠ 2 ^ (k+1)`, then its `m₃*`-coordinate
vanishes. -/
theorem mStarPiece_eval_two (k i : ℕ) {f : MStar k} (hf : f ∈ mStarPiece k i)
    (h : i ≠ 2 ^ (k + 1)) : f 2 = 0 := by
  let p : Submodule (ZMod 2) (MStar k) :=
    { carrier := { g : MStar k | g 2 = 0 }
      add_mem' := by
        intro a b ha hb
        change a 2 = 0 at ha
        change b 2 = 0 at hb
        change a 2 + b 2 = 0
        rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := by
        intro r a ha
        change a 2 = 0 at ha
        change (r • a) 2 = 0
        rw [Pi.smul_apply, ha, smul_zero] }
  have hle : mStarPiece k i ≤ p := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨idx, hdeg, rfl⟩
    change (if (2 : Fin 3) = idx then (1 : ZMod 2) else 0) = 0
    have hidx : idx ≠ (2 : Fin 3) := by
      intro hidx
      subst hidx
      have h2 : mStarDeg k (2 : Fin 3) = 2 ^ (k + 1) := by simp [mStarDeg]
      rw [h2] at hdeg
      exact h hdeg.symm
    simp [Ne.symm hidx]
  exact hle hf

/-- The coefficient cobar differential `d` preserves the internal-degree pieces of
`C^*(M(k)*)`. -/
theorem mCobarDiff_mem_mCochainPiece (k : ℕ) (s t : ℕ) {z : MCochain k s}
    (hz : z ∈ mCochainPiece k s t) : mCobarDiff k s z ∈ mCochainPiece k (s + 1) t := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, j, f, w, hij, hf, hw, rfl⟩ := hx
      have hw' := cobarDiff_mem_cobarDegreePiece s j hw
      rw [mCobarDiff_tmul]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · by_cases hi : i = 2 ^ k
        · subst hi
          refine Submodule.smul_mem _ _ (Submodule.subset_span
            ⟨0, j + 2 ^ k, mStarOne k, (w ⊗ₜ[ZMod 2] xiOnePowTwo k : CobarTerm (s + 1)),
              by omega, mStarOne_mem_mStarPiece k,
              Submodule.subset_span ⟨j, 2 ^ k, rfl, w, hw, xiOnePowTwo k,
                xiOnePowTwo_mem_augDegreePiece k, rfl⟩, rfl⟩)
        · rw [mStarPiece_eval_one k i hf hi, zero_smul]
          exact Submodule.zero_mem _
      · by_cases hi : i = 2 ^ (k + 1)
        · subst hi
          refine Submodule.smul_mem _ _ (Submodule.subset_span
            ⟨0, j + 2 ^ (k + 1), mStarOne k,
              (w ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1) : CobarTerm (s + 1)),
              by omega, mStarOne_mem_mStarPiece k,
              Submodule.subset_span ⟨j, 2 ^ (k + 1), rfl, w, hw, xiOnePowTwo (k + 1),
                xiOnePowTwo_mem_augDegreePiece (k + 1), rfl⟩, rfl⟩)
        · rw [mStarPiece_eval_two k i hf hi, zero_smul]
          exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨i, j, f, cobarDiff s w, hij, hf, hw', rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-! ### The structure maps `j*`, `i₂*`, `i₃*` -/

theorem jStar_diff (k s : ℕ) (w : CobarTerm s) :
    mCobarDiff k s (jStarCochain k s w) = jStarCochain k (s + 1) (cobarDiff s w) := by
  rw [jStar_apply, diff_mStarOne]
  rfl

theorem i2Star_diff (k : ℕ) : ∀ (s : ℕ) (z : MCochain k s),
    i2StarCochain k (s + 1) (mCobarDiff k s z) =
      TensorProduct.map LinearMap.id (cobarDiff s) (i2StarCochain k s z) := by
  intro s z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
      rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, hx, hy, ← LinearMap.map_add]
  | tmul f w =>
      rw [mCobarDiff_tmul, LinearMap.map_add, LinearMap.map_add, LinearMap.map_smul,
        LinearMap.map_smul, i2Star_tmul, i2Star_tmul, i2Star_tmul, i2Star_tmul,
        LinearMap.map_smul, TensorProduct.map_tmul, LinearMap.id_apply]
      simp [mStarOne]

theorem i3Star_diff (k : ℕ) : ∀ (s : ℕ) (z : MCochain k s),
    i3StarCochain k (s + 1) (mCobarDiff k s z) =
      TensorProduct.map LinearMap.id (cobarDiff s) (i3StarCochain k s z) := by
  intro s z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
      rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, hx, hy, ← LinearMap.map_add]
  | tmul f w =>
      rw [mCobarDiff_tmul, LinearMap.map_add, LinearMap.map_add, LinearMap.map_smul,
        LinearMap.map_smul, i3Star_tmul, i3Star_tmul, i3Star_tmul, i3Star_tmul,
        LinearMap.map_smul, TensorProduct.map_tmul, LinearMap.id_apply]
      simp [mStarOne]

theorem i2Star_jStar (k s : ℕ) (w : CobarTerm s) :
    i2StarCochain k s (jStarCochain k s w) = 0 := by
  rw [jStar_apply, i2Star_tmul]
  simp [mStarOne]

theorem i3Star_jStar (k s : ℕ) (w : CobarTerm s) :
    i3StarCochain k s (jStarCochain k s w) = 0 := by
  rw [jStar_apply, i3Star_tmul]
  simp [mStarOne]

theorem i2Star_diff_zero (k : ℕ) (b : MCochain k 0) :
    i2StarCochain k 1 (mCobarDiff k 0 b) = 0 := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [LinearMap.map_add, LinearMap.map_add, hx, hy, add_zero]
  | tmul f c =>
      have hdc : cobarDiff 0 (c : CobarTerm 0) = 0 := rfl
      rw [mCobarDiff_tmul, LinearMap.map_add, LinearMap.map_add, LinearMap.map_smul,
        LinearMap.map_smul, hdc, TensorProduct.tmul_zero, LinearMap.map_zero,
        i2Star_tmul, i2Star_tmul]
      simp [mStarOne]

theorem i3Star_diff_zero (k : ℕ) (b : MCochain k 0) :
    i3StarCochain k 1 (mCobarDiff k 0 b) = 0 := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [LinearMap.map_add, LinearMap.map_add, hx, hy, add_zero]
  | tmul f c =>
      have hdc : cobarDiff 0 (c : CobarTerm 0) = 0 := rfl
      rw [mCobarDiff_tmul, LinearMap.map_add, LinearMap.map_add, LinearMap.map_smul,
        LinearMap.map_smul, hdc, TensorProduct.tmul_zero, LinearMap.map_zero,
        i3Star_tmul, i3Star_tmul]
      simp [mStarOne]

theorem i2Star_mStarTwo (k s : ℕ) (w : CobarTerm s) :
    i2StarCochain k s (mStarTwo k ⊗ₜ[ZMod 2] w) = mStarTwo k ⊗ₜ[ZMod 2] w := by
  rw [i2Star_tmul]
  simp [mStarTwo]

theorem i3Star_mStarThree (k s : ℕ) (w : CobarTerm s) :
    i3StarCochain k s (mStarThree k ⊗ₜ[ZMod 2] w) = mStarThree k ⊗ₜ[ZMod 2] w := by
  rw [i3Star_tmul]
  simp [mStarThree]

/-! ### The cocycle families -/

theorem jHi_cocycle (k : ℕ) (i : Fin k) : IsCocycle1 k (jHiCocycle k (i : ℕ)) := by
  show mCobarDiff k 1 (jStarCochain k 1 (hCocycle (i : ℕ))) = 0
  rw [jStar_apply, diff_mStarOne, cobarDiff_hCocycle, TensorProduct.tmul_zero]

theorem jPair_cocycle (k : ℕ) (p : Ext2PairIdx k) :
    IsCocycle2 k (jPairCocycle k (p.1.1 : ℕ) (p.1.2 : ℕ)) := by
  show mCobarDiff k 2 (jStarCochain k 2 (hPairCocycle (p.1.1 : ℕ) (p.1.2 : ℕ))) = 0
  rw [jStar_apply, diff_mStarOne, cobarDiff_hPairCocycle, TensorProduct.tmul_zero]

/-! ### The interface bundle -/

/-- The elementary cochain calculus of the coefficient cobar complex `C^*(M(k)*)`
(Adams 1960, §2.2 p. 33 and §2.6 p. 51), for every `k`. -/
def basic (k : ℕ) (_hk : 2 ≤ k) : HopfInvariantOne.Specs.Chapter2ExtBundles.Basic k where
  diff_comp_diff := diff_comp_diff k
  diff_mem_piece := mCobarDiff_mem_mCochainPiece k
  cobarDiff_mem_piece := cobarDiff_mem_cobarDegreePiece
  jStar_diff := jStar_diff k
  i2Star_diff := i2Star_diff k
  i3Star_diff := i3Star_diff k
  i2Star_jStar := i2Star_jStar k
  i3Star_jStar := i3Star_jStar k
  i2Star_diff_zero := i2Star_diff_zero k
  i3Star_diff_zero := i3Star_diff_zero k
  jHi_cocycle := jHi_cocycle k
  jPair_cocycle := jPair_cocycle k
  diff_mStarOne := diff_mStarOne k
  diff_mStarTwo := diff_mStarTwo k
  diff_mStarThree := diff_mStarThree k
  i2Star_mStarTwo := i2Star_mStarTwo k
  i3Star_mStarThree := i3Star_mStarThree k

end HopfInvariantOne.Impl.Chapter2Ext.Basic
