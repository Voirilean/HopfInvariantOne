import HopfInvariantOne.Specs.Chapter2ExtBundles
import HopfInvariantOne.Specs.SpanTwoBundle
import HopfInvariantOne.Impl.Chapter2Ext.SpanTwoH2
import HopfInvariantOne.Impl.Chapter2Ext.SpanTwoH3
import HopfInvariantOne.Impl.ExtCobar.Main

/-!
# Spanning of `Ext_A^{2,t}(M(k), ℤ₂)` in dimensions `t < 3·2^k` (Adams 1960, Theorem 2.6.2)

Proof of `Span2Statement k r` for all `k ≥ 2`, assuming `Basic k`, `Grading k`, `r : RepData k`,
and the two cohomological input statements `H2SpanStatement k` and `H3KernelStatement k`
(of `Specs/SpanTwoBundle.lean`, proved in the sibling cards `M8G1` and `M8G2`).

The argument follows Adams 1960, Theorem 2.6.2 (pp. 51–52): decompose a homogeneous
`2`-cocycle `z ∈ C^*(M(k)*)` of internal degree `t < 3·2^k` along the basis
`(m₁*, m₂*, m₃*)`; reduce the `m₂*` and `m₃*` components using graded spanning of `H²(A)`
and the `H³(A)` kernel computation; kill the `m₃*`-component of the resulting combination of
`i₂*`-preimage representatives by a coboundary `d(m₃* ⊗ b)`; then span the remaining
`m₁*`-component by `j^*(h_i h_l)` (`l ≤ k-1`) and the two `j^*`-coboundaries
`j^*(h_i h_k) = d(m₂* ⊗ h_i (1))`, `j^*(h_i h_{k+1}) = d(m₃* ⊗ h_i (1))`.
-/

namespace HopfInvariantOne.Impl.Chapter2Ext.SpanTwo

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.Chapter2ExtBundles
open HopfInvariantOne.Specs.SpanTwoBundle
open HopfInvariantOne.Impl.ExtCobar.Main

/-! ### Elementary characteristic-2 linear algebra -/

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

/-! ### Coordinate projections and differentials on `C^s(M(k)*)` -/

noncomputable def coord (k s : ℕ) (j : Fin 3) : MCochain k s →ₗ[ZMod 2] CobarTerm s :=
  TensorProduct.lift
    { toFun := fun f => f j • LinearMap.id
      map_add' := fun f g => by ext w; simp [Pi.add_apply, add_smul]
      map_smul' := fun r f => by ext w; simp [Pi.smul_apply, mul_smul] }

@[simp]
lemma coord_tmul (k s : ℕ) (j : Fin 3) (f : MStar k) (w : CobarTerm s) :
    coord k s j (f ⊗ₜ[ZMod 2] w) = f j • w := rfl

@[simp] lemma mStarOne_apply_zero (k : ℕ) : mStarOne k 0 = 1 := by
  unfold mStarOne; decide
@[simp] lemma mStarOne_apply_one (k : ℕ) : mStarOne k 1 = 0 := by
  unfold mStarOne; decide
@[simp] lemma mStarOne_apply_two (k : ℕ) : mStarOne k 2 = 0 := by
  unfold mStarOne; decide
@[simp] lemma mStarTwo_apply_zero (k : ℕ) : mStarTwo k 0 = 0 := by
  unfold mStarTwo; decide
@[simp] lemma mStarTwo_apply_one (k : ℕ) : mStarTwo k 1 = 1 := by
  unfold mStarTwo; decide
@[simp] lemma mStarTwo_apply_two (k : ℕ) : mStarTwo k 2 = 0 := by
  unfold mStarTwo; decide
@[simp] lemma mStarThree_apply_zero (k : ℕ) : mStarThree k 0 = 0 := by
  unfold mStarThree; decide
@[simp] lemma mStarThree_apply_one (k : ℕ) : mStarThree k 1 = 0 := by
  unfold mStarThree; decide
@[simp] lemma mStarThree_apply_two (k : ℕ) : mStarThree k 2 = 1 := by
  unfold mStarThree; decide

@[simp] lemma coord_mStarOne_zero (k s : ℕ) (w : CobarTerm s) :
    coord k s 0 (mStarOne k ⊗ₜ[ZMod 2] w) = w := by rw [coord_tmul]; simp [mStarOne]
@[simp] lemma coord_mStarOne_one (k s : ℕ) (w : CobarTerm s) :
    coord k s 1 (mStarOne k ⊗ₜ[ZMod 2] w) = 0 := by rw [coord_tmul]; simp [mStarOne]
@[simp] lemma coord_mStarOne_two (k s : ℕ) (w : CobarTerm s) :
    coord k s 2 (mStarOne k ⊗ₜ[ZMod 2] w) = 0 := by rw [coord_tmul]; simp [mStarOne]
@[simp] lemma coord_mStarTwo_zero (k s : ℕ) (w : CobarTerm s) :
    coord k s 0 (mStarTwo k ⊗ₜ[ZMod 2] w) = 0 := by rw [coord_tmul]; simp [mStarTwo]
@[simp] lemma coord_mStarTwo_one (k s : ℕ) (w : CobarTerm s) :
    coord k s 1 (mStarTwo k ⊗ₜ[ZMod 2] w) = w := by rw [coord_tmul]; simp [mStarTwo]
@[simp] lemma coord_mStarTwo_two (k s : ℕ) (w : CobarTerm s) :
    coord k s 2 (mStarTwo k ⊗ₜ[ZMod 2] w) = 0 := by rw [coord_tmul]; simp [mStarTwo]
@[simp] lemma coord_mStarThree_zero (k s : ℕ) (w : CobarTerm s) :
    coord k s 0 (mStarThree k ⊗ₜ[ZMod 2] w) = 0 := by rw [coord_tmul]; simp [mStarThree]
@[simp] lemma coord_mStarThree_one (k s : ℕ) (w : CobarTerm s) :
    coord k s 1 (mStarThree k ⊗ₜ[ZMod 2] w) = 0 := by rw [coord_tmul]; simp [mStarThree]
@[simp] lemma coord_mStarThree_two (k s : ℕ) (w : CobarTerm s) :
    coord k s 2 (mStarThree k ⊗ₜ[ZMod 2] w) = w := by rw [coord_tmul]; simp [mStarThree]

private lemma coord_sum_zero (k s : ℕ) (a b c : CobarTerm s) :
    coord k s 0 (mStarOne k ⊗ₜ[ZMod 2] a + mStarTwo k ⊗ₜ[ZMod 2] b +
      mStarThree k ⊗ₜ[ZMod 2] c) = a := by
  rw [map_add, map_add, coord_mStarOne_zero, coord_mStarTwo_zero, coord_mStarThree_zero,
    add_zero, add_zero]

private lemma coord_sum_one (k s : ℕ) (a b c : CobarTerm s) :
    coord k s 1 (mStarOne k ⊗ₜ[ZMod 2] a + mStarTwo k ⊗ₜ[ZMod 2] b +
      mStarThree k ⊗ₜ[ZMod 2] c) = b := by
  rw [map_add, map_add, coord_mStarOne_one, coord_mStarTwo_one, coord_mStarThree_one,
    zero_add, add_zero]

private lemma coord_sum_two (k s : ℕ) (a b c : CobarTerm s) :
    coord k s 2 (mStarOne k ⊗ₜ[ZMod 2] a + mStarTwo k ⊗ₜ[ZMod 2] b +
      mStarThree k ⊗ₜ[ZMod 2] c) = c := by
  rw [map_add, map_add, coord_mStarOne_two, coord_mStarTwo_two, coord_mStarThree_two,
    zero_add, zero_add]

private lemma coord_two_zero (k s : ℕ) (a b : CobarTerm s) :
    coord k s 0 (mStarTwo k ⊗ₜ[ZMod 2] a + mStarThree k ⊗ₜ[ZMod 2] b) = 0 := by
  rw [map_add, coord_mStarTwo_zero, coord_mStarThree_zero, add_zero]

private lemma coord_two_one (k s : ℕ) (a b : CobarTerm s) :
    coord k s 1 (mStarTwo k ⊗ₜ[ZMod 2] a + mStarThree k ⊗ₜ[ZMod 2] b) = a := by
  rw [map_add, coord_mStarTwo_one, coord_mStarThree_one, add_zero]

private lemma coord_two_two (k s : ℕ) (a b : CobarTerm s) :
    coord k s 2 (mStarTwo k ⊗ₜ[ZMod 2] a + mStarThree k ⊗ₜ[ZMod 2] b) = b := by
  rw [map_add, coord_mStarTwo_two, coord_mStarThree_two, zero_add]

private lemma mStar_decomp (k : ℕ) (f : MStar k) :
    f = f 0 • mStarOne k + f 1 • mStarTwo k + f 2 • mStarThree k := by
  funext j
  fin_cases j <;> simp [mStarOne, mStarTwo, mStarThree]

private lemma mCochain_decomp (k s : ℕ) (z : MCochain k s) :
    z = (mStarOne k ⊗ₜ[ZMod 2] coord k s 0 z) +
        (mStarTwo k ⊗ₜ[ZMod 2] coord k s 1 z) +
        (mStarThree k ⊗ₜ[ZMod 2] coord k s 2 z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f w =>
    conv_lhs => rw [mStar_decomp k f]
    simp only [TensorProduct.add_tmul, TensorProduct.smul_tmul, coord_tmul]
  | add x y ihx ihy =>
    simp only [map_add, TensorProduct.tmul_add]
    conv_lhs => rw [ihx, ihy]
    abel

private lemma coord_zero_diff (k s : ℕ) (hB : Basic k) (b : MCochain k s) :
    coord k (s + 1) 0 (mCobarDiff k s b) =
      cobarDiff s (coord k s 0 b) +
      (coord k s 1 b ⊗ₜ[ZMod 2] xiOnePowTwo k) +
      (coord k s 2 b ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1)) := by
  conv_lhs => rw [mCochain_decomp k s b]
  simp only [map_add, hB.diff_mStarOne, hB.diff_mStarTwo, hB.diff_mStarThree,
    coord_mStarOne_zero, coord_mStarTwo_zero, coord_mStarThree_zero, add_zero]
  erw [coord_mStarOne_zero, coord_mStarOne_zero]

private lemma coord_one_diff (k s : ℕ) (hB : Basic k) (b : MCochain k s) :
    coord k (s + 1) 1 (mCobarDiff k s b) = cobarDiff s (coord k s 1 b) := by
  conv_lhs => rw [mCochain_decomp k s b]
  simp only [map_add, hB.diff_mStarOne, hB.diff_mStarTwo, hB.diff_mStarThree,
    coord_mStarOne_one, coord_mStarTwo_one, coord_mStarThree_one, zero_add, add_zero]
  erw [coord_mStarOne_one, coord_mStarOne_one]
  simp

private lemma coord_two_diff (k s : ℕ) (hB : Basic k) (b : MCochain k s) :
    coord k (s + 1) 2 (mCobarDiff k s b) = cobarDiff s (coord k s 2 b) := by
  conv_lhs => rw [mCochain_decomp k s b]
  simp only [map_add, hB.diff_mStarOne, hB.diff_mStarTwo, hB.diff_mStarThree,
    coord_mStarOne_two, coord_mStarTwo_two, coord_mStarThree_two, zero_add, add_zero]
  erw [coord_mStarOne_two, coord_mStarOne_two]
  simp

private lemma coord_zero_i2Star (k s : ℕ) (z : MCochain k s) :
    coord k s 0 (i2StarCochain k s z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f w =>
    change coord k s 0 ((f 1 • mStarTwo k) ⊗ₜ[ZMod 2] w) = 0
    rw [coord_tmul]
    simp [mStarTwo]
  | add x y ihx ihy => simp [map_add, ihx, ihy]

private lemma coord_one_i2Star (k s : ℕ) (z : MCochain k s) :
    coord k s 1 (i2StarCochain k s z) = coord k s 1 z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f w =>
    change coord k s 1 ((f 1 • mStarTwo k) ⊗ₜ[ZMod 2] w) = f 1 • w
    rw [coord_tmul]
    simp [mStarTwo]
  | add x y ihx ihy => simp [map_add, ihx, ihy]

private lemma coord_two_i2Star (k s : ℕ) (z : MCochain k s) :
    coord k s 2 (i2StarCochain k s z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f w =>
    change coord k s 2 ((f 1 • mStarTwo k) ⊗ₜ[ZMod 2] w) = 0
    rw [coord_tmul]
    simp [mStarTwo]
  | add x y ihx ihy => simp [map_add, ihx, ihy]

private lemma jStar_apply (k s : ℕ) (w : CobarTerm s) :
    jStarCochain k s w = mStarOne k ⊗ₜ[ZMod 2] w := by
  simp [jStarCochain]

private lemma hCocycle_diff (i : ℕ) : cobarDiff 1 (hCocycle i) = 0 := by
  change (((cobarDiff 0 (1 : ZMod 2)) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2) +
      ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo i)) : CobarTerm 2)) = 0
  rw [milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero, add_zero]
  change (0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiOnePowTwo i = 0
  exact TensorProduct.zero_tmul _ _

private lemma hPairCocycle_tmul (i j : ℕ) :
    hPairCocycle i j = hCocycle i ⊗ₜ[ZMod 2] xiOnePowTwo j := rfl

private lemma mStarOne_mem_mStarPiece (k : ℕ) : mStarOne k ∈ mStarPiece k 0 := by
  refine Submodule.subset_span ⟨0, by simp [mStarDeg], rfl⟩

private lemma mStarTwo_mem_mStarPiece (k : ℕ) : mStarTwo k ∈ mStarPiece k (2 ^ k) := by
  refine Submodule.subset_span ⟨1, ?_, rfl⟩
  simp [mStarDeg]

private lemma mStarThree_mem_mStarPiece (k : ℕ) : mStarThree k ∈ mStarPiece k (2 ^ (k + 1)) := by
  refine Submodule.subset_span ⟨2, ?_, rfl⟩
  simp [mStarDeg]

private lemma mCochain_tmul_mem_piece {k s i j : ℕ} {f : MStar k} {w : CobarTerm s}
    (hf : f ∈ mStarPiece k i) (hw : w ∈ cobarDegreePiece s j) :
    f ⊗ₜ[ZMod 2] w ∈ mCochainPiece k s (i + j) :=
  Submodule.subset_span ⟨i, j, f, w, rfl, hf, hw, rfl⟩


/-! ### Vanishing of low-degree cobar pieces -/

private lemma milnorCounit_eq_coeff_zero' (p : MilnorDual) :
    milnorCounit p = MvPolynomial.coeff 0 p := by
  have hring : milnorCounit.toRingHom = MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [milnorCounit]
    · intro k; simp [milnorCounit]
  have h := RingHom.congr_fun hring p
  simpa [MvPolynomial.constantCoeff_eq] using h

private lemma augDegreePiece_zero : augDegreePiece 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hxdeg : MvPolynomial.IsWeightedHomogeneous milnorVarDeg x.1 0 := by
    have h := hx
    rw [augDegreePiece] at h
    exact (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mp h
  have hxC : x.1 = MvPolynomial.C (MvPolynomial.coeff 0 x.1) := by
    ext d
    rw [MvPolynomial.coeff_C]
    by_cases hd : d = 0
    · subst hd; simp
    · rw [if_neg (fun h => hd h.symm)]
      by_contra hne
      have hw := hxdeg hne
      obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hd
      have hds : d s ≠ 0 := Finsupp.mem_support_iff.mp hs
      have hwpos : milnorVarDeg s ≠ 0 := by
        show 2 ^ (s : ℕ) - 1 ≠ 0
        have h1 : 1 ≤ (s : ℕ) := s.2
        have h2 : 2 ≤ 2 ^ (s : ℕ) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (s : ℕ) := Nat.pow_le_pow_right (by decide) h1
        omega
      have hle := Finsupp.le_weight (w := milnorVarDeg) hwpos d
      have hd1 : 1 ≤ d s := Nat.pos_of_ne_zero hds
      omega
  have hc0 : MvPolynomial.coeff 0 x.1 = 0 := by
    have h1 : milnorCounit x.1 = MvPolynomial.coeff 0 x.1 := milnorCounit_eq_coeff_zero' x.1
    rw [← h1]; exact x.2
  have hxzero : x.1 = 0 := by rw [hxC, hc0, map_zero]
  exact Subtype.ext hxzero

private lemma cobarDegreePiece_one_zero : cobarDegreePiece 1 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  refine Submodule.span_induction (p := fun z _ => z = 0) ?_ ?_ ?_ ?_ hz
  · rintro x ⟨i, j, hij, a, ha, b, hb, rfl⟩
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj
    have hb0 : b = 0 := by
      have h' : b ∈ (⊥ : Submodule (ZMod 2) milnorAugIdeal) := by
        rwa [← augDegreePiece_zero]
      simpa using h'
    rw [hb0, TensorProduct.tmul_zero]
  · rfl
  · intro x y _ _ hx hy; rw [hx, hy, add_zero]
  · intro r x _ hx; rw [hx, smul_zero]

private lemma cobarDegreePiece_two_zero : cobarDegreePiece 2 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  refine Submodule.span_induction (p := fun z _ => z = 0) ?_ ?_ ?_ ?_ hz
  · rintro x ⟨i, j, hij, a, ha, b, hb, rfl⟩
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj
    have ha0 : a = 0 := by
      have h' : a ∈ (⊥ : Submodule (ZMod 2) (CobarTerm 1)) := by
        rwa [← cobarDegreePiece_one_zero]
      simpa using h'
    rw [ha0, TensorProduct.zero_tmul]
  · rfl
  · intro x y _ _ hx hy; rw [hx, hy, add_zero]
  · intro r x _ hx; rw [hx, smul_zero]

private lemma cobarDiff_two_tmul_prim (b : CobarTerm 1) (m : ℕ) :
    cobarDiff 2 (b ⊗ₜ[ZMod 2] xiOnePowTwo m) =
      cobarDiff 1 b ⊗ₜ[ZMod 2] xiOnePowTwo m := by
  change (TensorProduct.map (cobarDiff 1) (LinearMap.id : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal) :
        CobarTerm 2 →ₗ[ZMod 2] CobarTerm 3) (b ⊗ₜ[ZMod 2] xiOnePowTwo m) +
      (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm.toLinearMap
        ((TensorProduct.map (LinearMap.id : CobarTerm 1 →ₗ[ZMod 2] CobarTerm 1) milnorBarComul :
            CobarTerm 2 →ₗ[ZMod 2] TensorProduct (ZMod 2) (CobarTerm 1)
              (TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal))
          (b ⊗ₜ[ZMod 2] xiOnePowTwo m)) = _
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul, milnorBarComul_xiOnePowTwo,
    TensorProduct.tmul_zero, map_zero, add_zero]
  rfl

private lemma cobarDiff_two_add_tmul_prim (b : CobarTerm 2) (c : CobarTerm 1) (m : ℕ) :
    cobarDiff 2 (b + c ⊗ₜ[ZMod 2] xiOnePowTwo m) =
      cobarDiff 2 b + cobarDiff 1 c ⊗ₜ[ZMod 2] xiOnePowTwo m := by
  rw [map_add, cobarDiff_two_tmul_prim]

/-! ### The `hpair` linear combination of `h_i h_l` cocycles -/

private noncomputable def hpair (c : AdmPair →₀ ZMod 2) : CobarTerm 2 :=
  c.sum (fun p r => r • hPairCocycle p.1.1 p.1.2)

private lemma hpair_zero : hpair 0 = 0 := rfl

private lemma hpair_eq_sum_support (c : AdmPair →₀ ZMod 2) :
    hpair c = ∑ p ∈ c.support, c p • hPairCocycle p.1.1 p.1.2 := rfl

set_option maxHeartbeats 2000000 in
/-- Main conditional theorem: the two cohomological statements `H2SpanStatement` and
`H3KernelStatement` imply `Span2Statement`. -/
theorem span2_of (k : ℕ) (hk : 2 ≤ k) (hB : Basic k) (hG : Grading k) (r : RepData k)
    (h2span : H2SpanStatement k) (h3ker : H3KernelStatement k) :
    Span2Statement k r := by
  classical
  intro t ht z hz_coc hz_deg
  obtain ⟨w, hzw, hw0_deg, hw1_deg, hw2_deg, hw1_lt, hw2_lt⟩ := hG.coord_mem_piece 2 t z hz_deg
  -- 1. Cocycle condition in coordinates.
  have hdiff_z :
      (mStarOne k ⊗ₜ[ZMod 2]
          (cobarDiff 2 (w 0) + (w 1 ⊗ₜ[ZMod 2] xiOnePowTwo k) +
            (w 2 ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1)))) +
      (mStarTwo k ⊗ₜ[ZMod 2] cobarDiff 2 (w 1)) +
      (mStarThree k ⊗ₜ[ZMod 2] cobarDiff 2 (w 2)) = 0 := by
    have hdz : mCobarDiff k 2 z = 0 := hz_coc
    rw [hzw, map_add, map_add, hB.diff_mStarOne, hB.diff_mStarTwo, hB.diff_mStarThree] at hdz
    rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
    rw [← hdz]
    abel
  have hw0_eq : cobarDiff 2 (w 0) + (w 1 ⊗ₜ[ZMod 2] xiOnePowTwo k) +
      (w 2 ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1)) = 0 := by
    have h := congrArg (coord k 3 0) hdiff_z
    rw [coord_sum_zero] at h
    exact h
  have hw1_coc : cobarDiff 2 (w 1) = 0 := by
    have h := congrArg (coord k 3 1) hdiff_z
    rw [coord_sum_one] at h
    exact h
  have hw2_coc : cobarDiff 2 (w 2) = 0 := by
    have h := congrArg (coord k 3 2) hdiff_z
    rw [coord_sum_two] at h
    exact h
  -- 2. Graded `H²` decompositions of the `m₂*` and `m₃*` coordinates.
  have hw1_dec : ∃ (c : AdmPair →₀ ZMod 2) (b1 : CobarTerm 1),
      (∀ p ∈ c.support, 2 ^ p.1.1 + 2 ^ p.1.2 = t - 2 ^ k) ∧
      w 1 = hpair c + cobarDiff 1 b1 ∧
      mStarTwo k ⊗ₜ[ZMod 2] b1 ∈ mCochainPiece k 1 t := by
    by_cases hlt : t < 2 ^ k
    · refine ⟨0, 0, by simp, ?_, by simp⟩
      rw [hw1_lt hlt, hpair_zero, map_zero, add_zero]
    · push_neg at hlt
      obtain ⟨c, b1, hwt, hbdeg, hweq⟩ := h2span hB hG (t - 2 ^ k) (w 1) hw1_deg hw1_coc
      refine ⟨c, b1, hwt, hweq, ?_⟩
      have hmem := mCochain_tmul_mem_piece (k := k) (s := 1) (mStarTwo_mem_mStarPiece k) hbdeg
      have h2 : 2 ^ k + (t - 2 ^ k) = t := by omega
      rwa [h2] at hmem
  have hw2_dec : ∃ (d : AdmPair →₀ ZMod 2) (b2 : CobarTerm 1),
      (∀ p ∈ d.support, 2 ^ p.1.1 + 2 ^ p.1.2 = t - 2 ^ (k + 1)) ∧
      w 2 = hpair d + cobarDiff 1 b2 ∧
      mStarThree k ⊗ₜ[ZMod 2] b2 ∈ mCochainPiece k 1 t := by
    by_cases hlt : t < 2 ^ (k + 1)
    · refine ⟨0, 0, by simp, ?_, by simp⟩
      rw [hw2_lt hlt, hpair_zero, map_zero, add_zero]
    · push_neg at hlt
      obtain ⟨d, b2, hwt, hbdeg, hweq⟩ := h2span hB hG (t - 2 ^ (k + 1)) (w 2) hw2_deg hw2_coc
      refine ⟨d, b2, hwt, hweq, ?_⟩
      have hmem := mCochain_tmul_mem_piece (k := k) (s := 1) (mStarThree_mem_mStarPiece k) hbdeg
      have h2 : 2 ^ (k + 1) + (t - 2 ^ (k + 1)) = t := by omega
      rwa [h2] at hmem
  obtain ⟨c, b1, hc_wt, hw1_eq, hB1_mem⟩ := hw1_dec
  obtain ⟨d, b2, hd_wt, hw2_eq, hB2_mem⟩ := hw2_dec
  have hp1 : ∀ p ∈ c.support, 2 ^ p.1.1 + 2 ^ p.1.2 = t - 2 ^ k := hc_wt
  have hp2 : ∀ p ∈ d.support, 2 ^ p.1.1 + 2 ^ p.1.2 = t - 2 ^ (k + 1) := hd_wt
  -- 3. Adjust `z` by the coboundary `d(m₂* ⊗ b1 + m₃* ⊗ b2)`.
  let B : MCochain k 1 := mStarTwo k ⊗ₜ[ZMod 2] b1 + mStarThree k ⊗ₜ[ZMod 2] b2
  have hB_mem : B ∈ mCochainPiece k 1 t := Submodule.add_mem _ hB1_mem hB2_mem
  let z' : MCochain k 2 := z + mCobarDiff k 1 B
  have hz'_coc : IsCocycle2 k z' := by
    change mCobarDiff k 2 (z + mCobarDiff k 1 B) = 0
    rw [map_add, hz_coc, hB.diff_comp_diff 1 B, add_zero]
  have hz'_deg : z' ∈ mCochainPiece k 2 t := by
    exact Submodule.add_mem _ hz_deg (hB.diff_mem_piece 1 t hB_mem)
  have hz_eq : z = z' + mCobarDiff k 1 B := by
    simp only [z']
    rw [add_assoc, add_self_zmod2, add_zero]
  -- 4. Coordinates of `z'`.
  have hB0 : coord k 1 0 B = 0 := coord_two_zero k 1 b1 b2
  have hB1 : coord k 1 1 B = b1 := coord_two_one k 1 b1 b2
  have hB2 : coord k 1 2 B = b2 := coord_two_two k 1 b1 b2
  have hcoord0_z' : coord k 2 0 z' =
      w 0 + (b1 ⊗ₜ[ZMod 2] xiOnePowTwo k) + (b2 ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1)) := by
    have h0 : coord k 2 0 z = w 0 := by
      rw [hzw, coord_sum_zero]
    calc coord k 2 0 z' = coord k 2 0 z + coord k 2 0 (mCobarDiff k 1 B) := by
          rw [show z' = z + mCobarDiff k 1 B from rfl, map_add]
      _ = w 0 + (cobarDiff 1 (coord k 1 0 B) +
            (coord k 1 1 B ⊗ₜ[ZMod 2] xiOnePowTwo k) +
            (coord k 1 2 B ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1))) := by
          rw [h0, coord_zero_diff k 1 hB B]
      _ = w 0 + (b1 ⊗ₜ[ZMod 2] xiOnePowTwo k) + (b2 ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1)) := by
          rw [hB0, hB1, hB2, map_zero, zero_add]
          abel
  have hcoord1_z' : coord k 2 1 z' = hpair c := by
    have h1 : coord k 2 1 z = w 1 := by
      rw [hzw, coord_sum_one]
    have hdB := coord_one_diff k 1 hB B
    rw [hB1] at hdB
    calc coord k 2 1 z' = coord k 2 1 z + coord k 2 1 (mCobarDiff k 1 B) := by
          rw [show z' = z + mCobarDiff k 1 B from rfl, map_add]
      _ = w 1 + cobarDiff 1 b1 := by rw [h1, hdB]
      _ = (hpair c + cobarDiff 1 b1) + cobarDiff 1 b1 := by rw [hw1_eq]
      _ = hpair c := by rw [add_assoc, add_self_zmod2, add_zero]
  have hcoord2_z' : coord k 2 2 z' = hpair d := by
    have h2 : coord k 2 2 z = w 2 := by
      rw [hzw, coord_sum_two]
    have hdB := coord_two_diff k 1 hB B
    rw [hB2] at hdB
    calc coord k 2 2 z' = coord k 2 2 z + coord k 2 2 (mCobarDiff k 1 B) := by
          rw [show z' = z + mCobarDiff k 1 B from rfl, map_add]
      _ = w 2 + cobarDiff 1 b2 := by rw [h2, hdB]
      _ = (hpair d + cobarDiff 1 b2) + cobarDiff 1 b2 := by rw [hw2_eq]
      _ = hpair d := by rw [add_assoc, add_self_zmod2, add_zero]
  -- 5. The cocycle condition for `z'` as an equation in `F³(A*)`.
  have hδu : cobarDiff 2 (coord k 2 0 z') =
      hpair c ⊗ₜ[ZMod 2] xiOnePowTwo k + hpair d ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1) := by
    have h := coord_zero_diff k 2 hB z'
    rw [show mCobarDiff k 2 z' = 0 from hz'_coc, map_zero] at h
    rw [hcoord1_z', hcoord2_z'] at h
    have h3 : cobarDiff 2 (coord k 2 0 z') + hpair c ⊗ₜ[ZMod 2] xiOnePowTwo k +
        hpair d ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1) = 0 := h.symm
    have h2 : cobarDiff 2 (coord k 2 0 z') +
        (hpair c ⊗ₜ[ZMod 2] xiOnePowTwo k + hpair d ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1)) = 0 := by
      rw [← add_assoc]; exact h3
    exact eq_of_add_eq_zero_zmod2 h2
  -- 6. Apply the `H³` kernel computation.
  have hsX : t - 2 ^ k < 2 ^ (k + 1) := by
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    omega
  have hsY : t - 2 ^ (k + 1) < 2 ^ k := by
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    omega
  obtain ⟨hd0, hcsupp⟩ := h3ker (t - 2 ^ k) (t - 2 ^ (k + 1)) hsX hsY c d
    (coord k 2 0 z') hp1 hp2 hδu
  have hY0 : hpair d = 0 := by rw [hd0]; exact hpair_zero
  -- 7. Recover the surviving `m₂*` coefficients from `c`.
  let q' : AdmPair := ⟨(k - 2, k), by omega, by omega⟩
  let a : Ext2PreIdx k → ZMod 2 := fun i => c ⟨((i : ℕ), k - 1), by omega, by omega⟩
  let a' : ZMod 2 := c q'
  have hX0 : hpair c = (∑ i : Ext2PreIdx k, a i • hPairCocycle (i : ℕ) (k - 1)) +
      a' • hPairCocycle (k - 2) k := by
    rw [hpair_eq_sum_support c]
    have hsplit : ∑ p ∈ c.support, c p • hPairCocycle p.1.1 p.1.2 =
        (∑ p ∈ c.support.filter (fun p => p.1.2 = k - 1),
            c p • hPairCocycle p.1.1 p.1.2) +
        (∑ p ∈ c.support.filter (fun p => p.1.2 ≠ k - 1),
            c p • hPairCocycle p.1.1 p.1.2) := by
      rw [← Finset.sum_filter_add_sum_filter_not c.support (fun p => p.1.2 = k - 1)
        (fun p => c p • hPairCocycle p.1.1 p.1.2)]
    rw [hsplit]
    congr 1
    · -- low part: pairs with second index `k - 1`
      let emb : Ext2PreIdx k → AdmPair := fun i =>
        ⟨((i : ℕ), k - 1), by omega, by omega⟩
      have hemb_inj : Function.Injective emb := by
        intro i j hij
        apply Subtype.ext; apply Fin.ext
        have := congrArg (fun p : AdmPair => p.1.1) hij
        simpa [emb] using this
      have hRHS : (∑ i : Ext2PreIdx k, a i • hPairCocycle (i : ℕ) (k - 1)) =
          ∑ i ∈ (Finset.univ.filter (fun i : Ext2PreIdx k => emb i ∈ c.support)),
            c (emb i) • hPairCocycle (emb i).1.1 (emb i).1.2 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : emb i ∈ c.support
        · simp [hi, a, emb]
        · have hc0 : c (emb i) = 0 := Finsupp.not_mem_support_iff.mp hi
          have hpair_eq : (⟨((i : ℕ), k - 1), by omega, by omega⟩ : AdmPair) = emb i := by
            apply Subtype.ext; rfl
          have hai : a i = 0 := by
            show c ⟨((i : ℕ), k - 1), by omega, by omega⟩ = 0
            rw [hpair_eq, hc0]
          simp [hi, hai]
      rw [hRHS]
      refine (Finset.sum_bij (fun i _ => emb i) ?_ ?_ ?_ ?_).symm
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨hi, rfl⟩
      · intro i _ j _ hij
        exact hemb_inj hij
      · intro p hp
        simp only [Finset.mem_filter] at hp
        obtain ⟨hp_mem, hp2⟩ := hp
        have hpk : p.1.1 ≠ k - 2 := by
          intro heq
          rcases hcsupp p hp_mem with h | h
          · omega
          · omega
        have hplt : p.1.1 < k := by
          have h1 := p.2.1
          omega
        let i : Ext2PreIdx k := ⟨⟨p.1.1, hplt⟩, hpk⟩
        refine ⟨i, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have : emb i = p := by
            apply Subtype.ext
            apply Prod.ext
            · rfl
            · exact hp2.symm
          rw [this]
          exact hp_mem
        · apply Subtype.ext
          apply Prod.ext
          · rfl
          · exact hp2.symm
      · intro i _
        rfl
    · -- high part: only `p = (k - 2, k)` survives
      have hsub : c.support.filter (fun p => p.1.2 ≠ k - 1) ⊆ {q'} := by
        intro p hp
        simp only [Finset.mem_filter] at hp
        obtain ⟨hp_mem, hpne⟩ := hp
        rcases hcsupp p hp_mem with h | h
        · exact absurd h hpne
        · simp only [Finset.mem_singleton]
          apply Subtype.ext
          apply Prod.ext
          · exact h.1
          · exact h.2
      by_cases hq : q' ∈ c.support
      · have hfeq : c.support.filter (fun p => p.1.2 ≠ k - 1) = {q'} := by
          refine Finset.Subset.antisymm hsub ?_
          intro x hx
          simp only [Finset.mem_singleton] at hx
          subst hx
          simp only [Finset.mem_filter]
          exact ⟨hq, by dsimp [q']; omega⟩
        rw [hfeq, Finset.sum_singleton]
      · have hempty : c.support.filter (fun p => p.1.2 ≠ k - 1) = ∅ := by
          rw [Finset.eq_empty_iff_forall_not_mem]
          intro p hp
          have hp' := hsub hp
          simp only [Finset.mem_singleton] at hp'
          exact hq (hp' ▸ (Finset.mem_filter.mp hp).1)
        rw [hempty, Finset.sum_empty]
        have hc0 : c q' = 0 := Finsupp.not_mem_support_iff.mp hq
        simp [a', hc0]
  -- 8. The corresponding combination of representative cocycles.
  have ha_wt : ∀ i : Ext2PreIdx k, a i ≠ 0 → 2 ^ (i : ℕ) + 2 ^ (k - 1) = t - 2 ^ k := by
    intro i hi
    have hmem : (⟨((i : ℕ), k - 1), by omega, by omega⟩ : AdmPair) ∈ c.support := by
      by_contra h
      exact hi (by simp [a, Finsupp.not_mem_support_iff.mp h])
    exact hc_wt _ hmem
  have ha'_wt : a' ≠ 0 → 2 ^ (k - 2) + 2 ^ k = t - 2 ^ k := by
    intro h
    have hmem : q' ∈ c.support := by
      by_contra hh
      exact h (by simp [a', q', Finsupp.not_mem_support_iff.mp hh])
    exact hc_wt _ hmem
  let S : MCochain k 2 := (∑ i : Ext2PreIdx k, a i • r.p2.pre2 i) + a' • r.p3.pre2'
  have hS_mem : S ∈ mCochainPiece k 2 t := by
    refine Submodule.add_mem _ (Submodule.sum_mem _ ?_) ?_
    · intro i _
      by_cases hai : a i = 0
      · rw [hai, zero_smul]; exact Submodule.zero_mem _
      · have hwt := ha_wt i hai
        have hge : 2 ^ k ≤ t := by
          have hpos : 0 < 2 ^ (i : ℕ) + 2 ^ (k - 1) := by positivity
          by_contra hlt
          push_neg at hlt
          rw [Nat.sub_eq_zero_of_le (le_of_lt hlt)] at hwt
          omega
        have ht_eq : t = 2 ^ (i : ℕ) + 2 ^ k + 2 ^ (k - 1) := by omega
        rw [ht_eq]
        exact Submodule.smul_mem _ _ (r.p2.degree i)
    · by_cases ha' : a' = 0
      · rw [ha', zero_smul]; exact Submodule.zero_mem _
      · have hwt := ha'_wt ha'
        have hge : 2 ^ k ≤ t := by
          have hpos : 0 < 2 ^ (k - 2) + 2 ^ k := by positivity
          by_contra hlt
          push_neg at hlt
          rw [Nat.sub_eq_zero_of_le (le_of_lt hlt)] at hwt
          omega
        have hpp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
        have ht_eq : t = 2 ^ (k - 2) + 2 ^ (k + 1) := by omega
        rw [ht_eq]
        exact Submodule.smul_mem _ _ (r.p3.degree)


  -- 8. Coordinates of `S`.
  have hcoord1_S : coord k 2 1 S =
      (∑ i : Ext2PreIdx k, a i • hPairCocycle (i : ℕ) (k - 1)) +
        a' • hPairCocycle (k - 2) k := by
    have h1 : ∀ i : Ext2PreIdx k,
        coord k 2 1 (r.p2.pre2 i) = hPairCocycle (i : ℕ) (k - 1) := by
      intro i
      rw [← coord_one_i2Star k 2 (r.p2.pre2 i), r.p2.image i, coord_mStarTwo_one]
    have h2 : coord k 2 1 r.p3.pre2' = hPairCocycle (k - 2) k := by
      rw [← coord_one_i2Star k 2 r.p3.pre2', r.p3.image, coord_mStarTwo_one]
    change coord k 2 1 ((∑ i : Ext2PreIdx k, a i • r.p2.pre2 i) + a' • r.p3.pre2') = _
    rw [map_add]
    simp only [map_sum, map_smul, h1, h2]
  have hS_coc : mCobarDiff k 2 S = 0 := by
    change mCobarDiff k 2 ((∑ i : Ext2PreIdx k, a i • r.p2.pre2 i) + a' • r.p3.pre2') = 0
    rw [map_add, map_sum]
    have hsum : (∑ i : Ext2PreIdx k, mCobarDiff k 2 (a i • r.p2.pre2 i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul, show mCobarDiff k 2 (r.p2.pre2 i) = 0 from r.p2.cocycle i, smul_zero]
    rw [hsum, map_smul, show mCobarDiff k 2 r.p3.pre2' = 0 from r.p3.cocycle, smul_zero,
      zero_add]
  -- 9. The `m₃*`-coordinate `V` of `S` is a coboundary.
  let V : CobarTerm 2 := coord k 2 2 S
  have hV_deg : V ∈ cobarDegreePiece 2 (t - 2 ^ (k + 1)) := by
    obtain ⟨w1, hzw1, _, _, hw12, _, _⟩ := hG.coord_mem_piece 2 t S hS_mem
    have hc := congrArg (coord k 2 2) hzw1
    rw [coord_sum_two] at hc
    have hc' : V = w1 2 := hc
    rw [hc']
    exact hw12
  have hV_coc : cobarDiff 2 V = 0 := by
    have h := congrArg (coord k 3 2) hS_coc
    rw [coord_two_diff k 2 hB S, map_zero] at h
    exact h
  obtain ⟨f, bV, hf_wt, hbV_deg, hV_eq⟩ := h2span hB hG (t - 2 ^ (k + 1)) V hV_deg hV_coc
  have hz'S_coc : mCobarDiff k 2 (z' + S) = 0 := by
    rw [map_add, show mCobarDiff k 2 z' = 0 from hz'_coc, hS_coc, add_zero]
  have hz'S_2 : coord k 2 2 (z' + S) = V := by
    rw [map_add, hcoord2_z', hY0, zero_add]
  have hδuV : cobarDiff 2 (coord k 2 0 (z' + S)) = V ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1) := by
    have h := coord_zero_diff k 2 hB (z' + S)
    rw [show mCobarDiff k 2 (z' + S) = 0 from hz'S_coc, map_zero] at h
    have h1 : coord k 2 1 (z' + S) = 0 := by
      rw [map_add, hcoord1_z', hcoord1_S, hX0, add_self_zmod2]
    rw [h1, hz'S_2] at h
    simp only [TensorProduct.zero_tmul, add_zero] at h
    exact eq_of_add_eq_zero_zmod2 h.symm
  have hsumf : V + cobarDiff 1 bV = f.sum (fun p r => r • hPairCocycle p.1.1 p.1.2) := by
    have h1 : V + cobarDiff 1 bV = hpair f := by
      rw [hV_eq, add_assoc, add_self_zmod2, add_zero]
      rfl
    exact h1
  have hpair0 : (0 : AdmPair →₀ ZMod 2).sum (fun p r => r • hPairCocycle p.1.1 p.1.2) = 0 :=
    hpair_zero
  have hf_zero : f = 0 := by
    have hzero_wt : ∀ p ∈ (0 : AdmPair →₀ ZMod 2).support,
        2 ^ p.1.1 + 2 ^ p.1.2 = 0 := by simp
    have hEq : cobarDiff 2 (coord k 2 0 (z' + S) + bV ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1)) =
        (0 : AdmPair →₀ ZMod 2).sum (fun p r => r • hPairCocycle p.1.1 p.1.2) ⊗ₜ[ZMod 2]
            xiOnePowTwo k +
          f.sum (fun p r => r • hPairCocycle p.1.1 p.1.2) ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1) := by
      rw [cobarDiff_two_add_tmul_prim, hδuV, hpair0, TensorProduct.zero_tmul, zero_add,
        ← TensorProduct.add_tmul, hsumf]
    obtain ⟨hf0, _⟩ := h3ker 0 (t - 2 ^ (k + 1)) (by positivity) hsY (0 : AdmPair →₀ ZMod 2) f
      (coord k 2 0 (z' + S) + bV ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1)) hzero_wt hf_wt hEq
    exact hf0
  have hV_eq' : V = cobarDiff 1 bV := by
    have h := hV_eq
    rw [hf_zero] at h
    rw [hpair0, zero_add] at h
    exact h
  have hV_zero_of_lt : t < 2 ^ (k + 1) → V = 0 := by
    intro hlt
    have hsub : t - 2 ^ (k + 1) = 0 := Nat.sub_eq_zero_of_le (le_of_lt hlt)
    have hmem : V ∈ cobarDegreePiece 2 0 := by rwa [hsub] at hV_deg
    have h := hmem
    rw [cobarDegreePiece_two_zero] at h
    exact (Submodule.mem_bot (ZMod 2)).mp h
  -- choose a primitive of `V` with good degree
  let bV' : CobarTerm 1 := if t < 2 ^ (k + 1) then 0 else bV
  have hbV'_diff : cobarDiff 1 bV' = V := by
    dsimp only [bV']
    split_ifs with hlt
    · rw [map_zero, hV_zero_of_lt hlt]
    · exact hV_eq'.symm
  have hbV'_mem : mStarThree k ⊗ₜ[ZMod 2] bV' ∈ mCochainPiece k 1 t := by
    dsimp only [bV']
    split_ifs with hlt
    · rw [show (0 : CobarTerm 1) = (0 : CobarTerm 1) from rfl, TensorProduct.tmul_zero]
      exact Submodule.zero_mem _
    · push_neg at hlt
      have hmem := mCochain_tmul_mem_piece (k := k) (s := 1) (mStarThree_mem_mStarPiece k) hbV_deg
      have h2 : 2 ^ (k + 1) + (t - 2 ^ (k + 1)) = t := by omega
      rwa [h2] at hmem
  -- 10. Correct `S` by the coboundary `d(m₃* ⊗ bV')`.
  let S' : MCochain k 2 := S + mCobarDiff k 1 (mStarThree k ⊗ₜ[ZMod 2] bV')
  have hδbV_mem : mCobarDiff k 1 (mStarThree k ⊗ₜ[ZMod 2] bV') ∈ mCochainPiece k 2 t :=
    hB.diff_mem_piece 1 t hbV'_mem
  have hS'_mem : S' ∈ mCochainPiece k 2 t := Submodule.add_mem _ hS_mem hδbV_mem
  have hS'_coc : mCobarDiff k 2 S' = 0 := by
    rw [show S' = S + mCobarDiff k 1 (mStarThree k ⊗ₜ[ZMod 2] bV') from rfl, map_add, hS_coc,
      hB.diff_comp_diff 1 (mStarThree k ⊗ₜ[ZMod 2] bV'), add_zero]
  have hz'S'_coc : mCobarDiff k 2 (z' + S') = 0 := by
    rw [map_add, show mCobarDiff k 2 z' = 0 from hz'_coc, hS'_coc, add_zero]
  have hz'S'_1 : coord k 2 1 (z' + S') = 0 := by
    have hS'1 : coord k 2 1 S' = coord k 2 1 S := by
      show coord k 2 1 (S + mCobarDiff k 1 (mStarThree k ⊗ₜ[ZMod 2] bV')) = coord k 2 1 S
      rw [map_add, coord_one_diff k 1 hB (mStarThree k ⊗ₜ[ZMod 2] bV'), coord_mStarThree_one,
        map_zero, add_zero]
    rw [map_add, hcoord1_z', hS'1, hcoord1_S, hX0, add_self_zmod2]
  have hz'S'_2 : coord k 2 2 (z' + S') = 0 := by
    have hS'2 : coord k 2 2 S' = 0 := by
      show coord k 2 2 (S + mCobarDiff k 1 (mStarThree k ⊗ₜ[ZMod 2] bV')) = 0
      rw [map_add, coord_two_diff k 1 hB (mStarThree k ⊗ₜ[ZMod 2] bV'), coord_mStarThree_two]
      show coord k 2 2 S + cobarDiff 1 bV' = 0
      rw [show coord k 2 2 S = V from rfl, hbV'_diff, add_self_zmod2]
    rw [map_add, hcoord2_z', hS'2, hY0, add_zero]
  let w'' : CobarTerm 2 := coord k 2 0 (z' + S')
  have hz'S'_eq : z' + S' = mStarOne k ⊗ₜ[ZMod 2] w'' := by
    have h := mCochain_decomp k 2 (z' + S')
    rw [hz'S'_1, hz'S'_2] at h
    rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero, add_zero] at h
    exact h
  have hw''_deg : w'' ∈ cobarDegreePiece 2 t := by
    obtain ⟨w1, hzw1, hw10, _, _, _, _⟩ :=
      hG.coord_mem_piece 2 t (z' + S') (Submodule.add_mem _ hz'_deg hS'_mem)
    have hc := congrArg (coord k 2 0) hzw1
    rw [coord_sum_zero] at hc
    have hc' : w'' = w1 0 := hc
    rw [hc']
    exact hw10
  have hw''_coc : cobarDiff 2 w'' = 0 := by
    rw [hz'S'_eq, hB.diff_mStarOne] at hz'S'_coc
    have hc := congrArg (coord k 3 0) hz'S'_coc
    rw [coord_mStarOne_zero, map_zero] at hc
    exact hc
  -- 11. Graded spanning of the remaining `m₁*`-component.
  obtain ⟨e, b0, he_wt, hb0_deg, hw''_eq⟩ := h2span hB hG t w'' hw''_deg hw''_coc
  have he_le : ∀ p ∈ e.support, p.1.2 ≤ k + 1 := by
    intro p hp
    have hpw := he_wt p hp
    have hple : 2 ^ p.1.2 ≤ t := by
      rw [← hpw]
      exact Nat.le_add_left _ _
    have hlt : 2 ^ p.1.2 < 2 ^ (k + 2) := by
      have h3 : 3 * 2 ^ k < 4 * 2 ^ k :=
        Nat.mul_lt_mul_of_pos_right (by decide : 3 < 4) (by positivity)
      have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
      have h2 : 2 ^ p.1.2 ≤ t := hple
      omega
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
    omega
  let highSupp : Finset AdmPair := e.support.filter (fun p => ¬ p.1.2 ≤ k - 1)
  let corr : AdmPair → MCochain k 1 := fun p =>
    if p.1.2 = k then mStarTwo k ⊗ₜ[ZMod 2] hCocycle p.1.1
    else if p.1.2 = k + 1 then mStarThree k ⊗ₜ[ZMod 2] hCocycle p.1.1 else 0
  let bHigh : MCochain k 1 := ∑ p ∈ highSupp, e p • corr p
  have hJ_sum : ∀ (c : AdmPair →₀ ZMod 2),
      mStarOne k ⊗ₜ[ZMod 2] (c.sum (fun p r => r • hPairCocycle p.1.1 p.1.2)) =
        ∑ p ∈ c.support, c p • (mStarOne k ⊗ₜ[ZMod 2] hPairCocycle p.1.1 p.1.2) := by
    intro c
    show mStarOne k ⊗ₜ[ZMod 2] (∑ p ∈ c.support, c p • hPairCocycle p.1.1 p.1.2) = _
    rw [TensorProduct.tmul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [TensorProduct.tmul_smul]
  have hcorr_one : ∀ p ∈ highSupp,
      mStarOne k ⊗ₜ[ZMod 2] hPairCocycle p.1.1 p.1.2 = mCobarDiff k 1 (corr p) := by
    intro p hp
    simp only [highSupp, Finset.mem_filter] at hp
    obtain ⟨hp_mem, hp_gt⟩ := hp
    push_neg at hp_gt
    have hle := he_le p hp_mem
    have hcases : p.1.2 = k ∨ p.1.2 = k + 1 := by omega
    rcases hcases with hk1 | hk1
    · have hcorr : corr p = mStarTwo k ⊗ₜ[ZMod 2] hCocycle p.1.1 := by
        dsimp only [corr]; rw [if_pos hk1]
      have hh : hPairCocycle p.1.1 p.1.2 = hCocycle p.1.1 ⊗ₜ[ZMod 2] xiOnePowTwo k := by
        rw [← hk1]; rfl
      rw [hcorr, hB.diff_mStarTwo 1 (hCocycle p.1.1), hCocycle_diff, TensorProduct.tmul_zero,
        add_zero, hh]
    · have hcorr : corr p = mStarThree k ⊗ₜ[ZMod 2] hCocycle p.1.1 := by
        dsimp only [corr]; rw [if_neg (by omega), if_pos hk1]
      have hh : hPairCocycle p.1.1 p.1.2 = hCocycle p.1.1 ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1) := by
        rw [← hk1]; rfl
      rw [hcorr, hB.diff_mStarThree 1 (hCocycle p.1.1), hCocycle_diff, TensorProduct.tmul_zero,
        add_zero, hh]
  have hHigh_eq : ∑ p ∈ highSupp,
        e p • (mStarOne k ⊗ₜ[ZMod 2] hPairCocycle p.1.1 p.1.2) = mCobarDiff k 1 bHigh := by
    dsimp only [bHigh]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [map_smul, hcorr_one p hp]
  let emb2 : Ext2PairIdx k → AdmPair := fun q =>
    ⟨((q.1.1 : ℕ), (q.1.2 : ℕ)), Fin.le_def.mp q.2.1, q.2.2⟩
  have hemb2_inj : Function.Injective emb2 := by
    intro q1 q2 h
    apply Subtype.ext; apply Prod.ext
    · apply Fin.ext; exact congrArg (fun p : AdmPair => p.1.1) h
    · apply Fin.ext; exact congrArg (fun p : AdmPair => p.1.2) h
  let μ : Ext2Idx k → ZMod 2 := fun idx =>
    match idx with
    | Sum.inl q => e (emb2 q)
    | Sum.inr (Sum.inl i) => a i
    | Sum.inr (Sum.inr _) => a'
  have hLow_eq : ∑ p ∈ e.support.filter (fun p => p.1.2 ≤ k - 1),
        e p • (mStarOne k ⊗ₜ[ZMod 2] hPairCocycle p.1.1 p.1.2) =
      ∑ q : Ext2PairIdx k, μ (Sum.inl q) • ext2Family k (packData k r) (Sum.inl q) := by
    have hR : ∀ q : Ext2PairIdx k, ext2Family k (packData k r) (Sum.inl q) =
        mStarOne k ⊗ₜ[ZMod 2] hPairCocycle (q.1.1 : ℕ) (q.1.2 : ℕ) := by
      intro q
      simp [ext2Family, jPairCocycle, jStarCochain]
    simp only [hR]
    have hRHS : (∑ q : Ext2PairIdx k, μ (Sum.inl q) •
          (mStarOne k ⊗ₜ[ZMod 2] hPairCocycle (q.1.1 : ℕ) (q.1.2 : ℕ))) =
        ∑ q ∈ Finset.univ.filter (fun q : Ext2PairIdx k => emb2 q ∈ e.support),
          e (emb2 q) • (mStarOne k ⊗ₜ[ZMod 2] hPairCocycle (emb2 q).1.1 (emb2 q).1.2) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq : emb2 q ∈ e.support
      · simp only [hq, if_true, μ, emb2]
      · have he0 : e (emb2 q) = 0 := Finsupp.not_mem_support_iff.mp hq
        simp only [hq, if_false, μ]
        rw [he0, zero_smul]
    rw [hRHS]
    refine (Finset.sum_bij (fun q _ => emb2 q) ?_ ?_ ?_ ?_).symm
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact ⟨hq, Nat.le_sub_one_of_lt q.1.2.isLt⟩
    · intro q1 _ q2 _ h
      exact hemb2_inj h
    · intro p hp
      simp only [Finset.mem_filter] at hp
      obtain ⟨hp_mem, hp2⟩ := hp
      have hp1lt : p.1.1 < k := by have := p.2.1; omega
      have hp2lt : p.1.2 < k := by omega
      let q : Ext2PairIdx k :=
        ⟨(⟨p.1.1, hp1lt⟩, ⟨p.1.2, hp2lt⟩), Fin.le_def.mpr p.2.1, p.2.2⟩
      refine ⟨q, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : emb2 q = p := by
          apply Subtype.ext; apply Prod.ext <;> rfl
        rw [heq]; exact hp_mem
      · apply Subtype.ext; apply Prod.ext <;> rfl
    · intro q _
      rfl
  have hsplit_e : (∑ p ∈ e.support, e p • (mStarOne k ⊗ₜ[ZMod 2] hPairCocycle p.1.1 p.1.2)) =
      (∑ p ∈ e.support.filter (fun p => p.1.2 ≤ k - 1),
          e p • (mStarOne k ⊗ₜ[ZMod 2] hPairCocycle p.1.1 p.1.2)) +
      ∑ p ∈ highSupp, e p • (mStarOne k ⊗ₜ[ZMod 2] hPairCocycle p.1.1 p.1.2) := by
    have h := Finset.sum_filter_add_sum_filter_not e.support (fun p => p.1.2 ≤ k - 1)
      (fun p => e p • (mStarOne k ⊗ₜ[ZMod 2] hPairCocycle p.1.1 p.1.2))
    exact h.symm
  have hm1_diff : mStarOne k ⊗ₜ[ZMod 2] cobarDiff 1 b0 =
      mCobarDiff k 1 (mStarOne k ⊗ₜ[ZMod 2] b0) := by
    have h := hB.jStar_diff 1 b0
    rw [jStar_apply, jStar_apply] at h
    exact h.symm
  have hmuniv : (∑ idx : Ext2Idx k, μ idx • ext2Family k (packData k r) idx) =
      (∑ q : Ext2PairIdx k, μ (Sum.inl q) • ext2Family k (packData k r) (Sum.inl q)) + S := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique]
    rfl
  -- 12. Assemble everything.
  have hz_decomp : z = mStarOne k ⊗ₜ[ZMod 2] w'' + S + mCobarDiff k 1 B +
      mCobarDiff k 1 (mStarThree k ⊗ₜ[ZMod 2] bV') := by
    have h1 : z' = mStarOne k ⊗ₜ[ZMod 2] w'' + S' := by
      calc z' = (z' + S') + S' := by rw [add_assoc, add_self_zmod2, add_zero]
        _ = mStarOne k ⊗ₜ[ZMod 2] w'' + S' := by rw [hz'S'_eq]
    have h2 : S' = S + mCobarDiff k 1 (mStarThree k ⊗ₜ[ZMod 2] bV') := rfl
    rw [hz_eq, h1, h2]
    abel
  have hm1_w'' : mStarOne k ⊗ₜ[ZMod 2] w'' =
      ((∑ q : Ext2PairIdx k, μ (Sum.inl q) • ext2Family k (packData k r) (Sum.inl q)) +
        mCobarDiff k 1 bHigh) + mCobarDiff k 1 (mStarOne k ⊗ₜ[ZMod 2] b0) := by
    rw [hw''_eq, TensorProduct.tmul_add, hm1_diff, hJ_sum e, hsplit_e, hLow_eq, hHigh_eq]
  refine ⟨μ, bHigh + (mStarOne k ⊗ₜ[ZMod 2] b0) + B +
      (mStarThree k ⊗ₜ[ZMod 2] bV'), ?_⟩
  have hbc : mCobarDiff k 1 (bHigh + (mStarOne k ⊗ₜ[ZMod 2] b0) + B +
      (mStarThree k ⊗ₜ[ZMod 2] bV')) =
      mCobarDiff k 1 bHigh + mCobarDiff k 1 (mStarOne k ⊗ₜ[ZMod 2] b0) +
        mCobarDiff k 1 B + mCobarDiff k 1 (mStarThree k ⊗ₜ[ZMod 2] bV') := by
    rw [map_add, map_add, map_add]
  rw [hbc, hz_decomp, hm1_w'', hmuniv]
  abel

/-- Spanning of `Ext_A^{2,t}(M(k), ℤ₂)` in dimensions `t < 3·2^k` (Adams 1960,
Theorem 2.6.2, pp. 51–52), conditional on the two cohomological input statements. -/
theorem span2 (k : ℕ) (hk : 2 ≤ k) (hB : Basic k) (hG : Grading k) (r : RepData k) :
    Span2Statement k r :=
  span2_of k hk hB hG r (SpanTwoH2.h2SpanStatement k hk) (SpanTwoH3.h3KernelStatement k hk)

end HopfInvariantOne.Impl.Chapter2Ext.SpanTwo
