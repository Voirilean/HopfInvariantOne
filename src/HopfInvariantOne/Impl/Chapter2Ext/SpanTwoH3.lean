import HopfInvariantOne.Specs.SpanTwoBundle
import HopfInvariantOne.Specs.TripleIndex
import HopfInvariantOne.Impl.ExtCobar.Main
import HopfInvariantOne.Impl.ExtCobar.TripleCocycleRep
import HopfInvariantOne.Impl.Chapter2Ext.NullPair
import HopfInvariantOne.Impl.Chapter2Ext.NullTriple

/-!
# `H³(A)` kernel computation for the `M₂*`/`M₃*` summands of `C^*(M(k)*)` (M8G2)

Proves `HopfInvariantOne.Specs.SpanTwoBundle.H3KernelStatement k` for `k ≥ 2`
(Adams 1960, Theorem 2.5.1(3) relations pp. 45–46 and the kernel computation of the
exact sequence of p. 52).
-/

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.TripleIndex
open HopfInvariantOne.Specs.SpanTwoBundle
open HopfInvariantOne.Impl.ExtCobar.Main
open HopfInvariantOne.Impl.Chapter2Ext.NullPair
open HopfInvariantOne.Impl.Chapter2Ext.NullTriple

set_option maxHeartbeats 800000

namespace HopfInvariantOne.Impl.Chapter2Ext.SpanTwoH3

noncomputable def word (a b c : ℕ) : CobarTerm 3 :=
  hPairCocycle a b ⊗ₜ[ZMod 2] xiOnePowTwo c

private lemma hPairCocycle_eq (a b : ℕ) :
    hPairCocycle a b =
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo a) ⊗ₜ[ZMod 2] xiOnePowTwo b : CobarTerm 2) := by
  change ((1 : ZMod 2) • ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo a : CobarTerm 1)) ⊗ₜ[ZMod 2]
      xiOnePowTwo b = _
  rw [one_smul]

private lemma word_eq_hTripleCocycle (a b c : ℕ) :
    word a b c = HopfInvariantOne.Specs.SubCobarAdams.hTripleCocycle c b a := by
  unfold word HopfInvariantOne.Specs.SubCobarAdams.hTripleCocycle
  rw [hPairCocycle_eq]

private lemma word_isCocycle (a b c : ℕ) : cobarDiff 3 (word a b c) = 0 := by
  rw [word_eq_hTripleCocycle]
  exact HopfInvariantOne.Specs.SubCobarAdams.hTripleCocycle_isCocycle c b a

private lemma hCocycle_diff (i : ℕ) : cobarDiff 1 (hCocycle i) = 0 := by
  change (((cobarDiff 0 (1 : ZMod 2)) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2) +
    ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo i)) : CobarTerm 2)) = 0
  rw [milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero, add_zero]
  change (0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiOnePowTwo i = 0
  exact TensorProduct.zero_tmul _ _

private lemma hPairCocycle_diff (i j : ℕ) : cobarDiff 2 (hPairCocycle i j) = 0 := by
  have h : hPairCocycle i j = (hCocycle i ⊗ₜ[ZMod 2] xiOnePowTwo j : CobarTerm 2) :=
    hPairCocycle_eq i j
  rw [h]
  change (cobarDiff 1 (hCocycle i)) ⊗ₜ[ZMod 2] xiOnePowTwo j +
    (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
      (hCocycle i ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo j)) = 0
  rw [hCocycle_diff, milnorBarComul_xiOnePowTwo, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    LinearEquiv.map_zero, add_zero]

private lemma add_pow_two_pow_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (x y : R) : ∀ m : ℕ, (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, pow_mul, add_pow_two_pow_zmod2 x y m, pow_mul, pow_mul]
      have h2 : (2 : R) = 0 := by
        have h' : (2 : R) = algebraMap (ZMod 2) R 2 := by rw [map_ofNat]
        rw [h', show (2 : ZMod 2) = 0 by decide, map_zero]
      have hsq : ∀ x y : R, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
        have : (x + y) ^ 2 = x ^ 2 + y ^ 2 + (2 : R) * (x * y) := by ring
        rw [this, h2, zero_mul, add_zero]
      exact hsq _ _

private lemma milnorComul_xiOnePowTwo (m : ℕ) :
    milnorComul (xiOnePowTwo m).1 =
      (xiOnePowTwo m).1 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xiOnePowTwo m).1 := by
  change milnorComul (xi 1 ^ (2 ^ m)) =
    (xi 1 ^ (2 ^ m)) ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xi 1 ^ (2 ^ m))
  rw [map_pow, milnorComul_xi_one, add_pow_two_pow_zmod2]
  simp only [Algebra.TensorProduct.tmul_pow, one_pow]

private lemma milnorBarComul_augMul_xi1 (i j : ℕ) :
    milnorBarComul (HopfInvariantOne.Specs.SubCobarAdams.augMul (xiOnePowTwo i) (xiOnePowTwo j)) =
      xiOnePowTwo i ⊗ₜ[ZMod 2] xiOnePowTwo j +
      xiOnePowTwo j ⊗ₜ[ZMod 2] xiOnePowTwo i := by
  simp only [milnorBarComul, LinearMap.comp_apply, Submodule.coe_subtype, AlgHom.toLinearMap_apply]
  change (TensorProduct.map augProj augProj)
    (milnorComul ((xiOnePowTwo i).1 * (xiOnePowTwo j).1)) = _
  rw [map_mul, milnorComul_xiOnePowTwo i, milnorComul_xiOnePowTwo j]
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    map_add, TensorProduct.map_tmul, augProj_one, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, zero_add, add_zero, augProj_subtype]
  abel

private noncomputable def swapPrim (a b : ℕ) : CobarTerm 1 :=
  (1 : ZMod 2) ⊗ₜ[ZMod 2] HopfInvariantOne.Specs.SubCobarAdams.augMul
    (xiOnePowTwo a) (xiOnePowTwo b)

private lemma cobarDiff_one_swapPrim (a b : ℕ) :
    cobarDiff 1 (swapPrim a b) = hPairCocycle a b + hPairCocycle b a := by
  unfold swapPrim
  change ((0 : CobarTerm 1) ⊗ₜ[ZMod 2] HopfInvariantOne.Specs.SubCobarAdams.augMul
      (xiOnePowTwo a) (xiOnePowTwo b) : CobarTerm 2) +
    ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul
        (HopfInvariantOne.Specs.SubCobarAdams.augMul (xiOnePowTwo a) (xiOnePowTwo b))) :
      CobarTerm 2) = _
  rw [TensorProduct.zero_tmul, zero_add, milnorBarComul_augMul_xi1, TensorProduct.tmul_add]
  rw [LinearEquiv.map_add]
  simp only [TensorProduct.assoc_symm_tmul]
  rw [hPairCocycle_eq a b, hPairCocycle_eq b a]

private lemma cobarDiff_two_tmul (u : CobarTerm 1) (z : milnorAugIdeal) :
    cobarDiff 2 (u ⊗ₜ[ZMod 2] z) =
      (cobarDiff 1 u) ⊗ₜ[ZMod 2] z +
      (TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
        (u ⊗ₜ[ZMod 2] milnorBarComul z) := rfl

private lemma cobarDiff_two_swap12 (a b c : ℕ) :
    cobarDiff 2 (swapPrim a b ⊗ₜ[ZMod 2] xiOnePowTwo c) =
      word a b c + word b a c := by
  rw [cobarDiff_two_tmul, cobarDiff_one_swapPrim, milnorBarComul_xiOnePowTwo]
  simp only [TensorProduct.tmul_zero, LinearEquiv.map_zero]
  rw [TensorProduct.add_tmul]
  rfl

private lemma cobarDiff_two_swap23 (a b c : ℕ) :
    cobarDiff 2 (hCocycle a ⊗ₜ[ZMod 2]
      HopfInvariantOne.Specs.SubCobarAdams.augMul (xiOnePowTwo b) (xiOnePowTwo c)) =
      word a b c + word a c b := by
  rw [cobarDiff_two_tmul, hCocycle_diff, TensorProduct.zero_tmul, zero_add,
    milnorBarComul_augMul_xi1, TensorProduct.tmul_add]
  rw [LinearEquiv.map_add]
  simp only [TensorProduct.assoc_symm_tmul]
  have h1 : hCocycle a ⊗ₜ[ZMod 2] xiOnePowTwo b = hPairCocycle a b :=
    (hPairCocycle_eq a b).symm
  have h2 : hCocycle a ⊗ₜ[ZMod 2] xiOnePowTwo c = hPairCocycle a c :=
    (hPairCocycle_eq a c).symm
  rw [h1, h2]
  rfl

private lemma add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : ZMod 2) • x = 0 := by rw [h2z, zero_smul]
  rwa [two_smul] at h2

private lemma neg_eq_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    -x = x := (eq_neg_of_add_eq_zero_left (add_self_zmod2 x)).symm

private lemma sub_eq_add_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self_zmod2]

private lemma toCobarClass3_eq_of_word_swap12 (a b c : ℕ) :
    toCobarClass 3 ⟨word a b c, word_isCocycle a b c⟩ =
      toCobarClass 3 ⟨word b a c, word_isCocycle b a c⟩ := by
  have hrel := cobarDiff_two_swap12 a b c
  change Submodule.Quotient.mk (⟨word a b c, word_isCocycle a b c⟩ : LinearMap.ker (cobarDiff 3)) =
    Submodule.Quotient.mk ⟨word b a c, word_isCocycle b a c⟩
  rw [Submodule.Quotient.eq]
  refine ⟨swapPrim a b ⊗ₜ[ZMod 2] xiOnePowTwo c, ?_⟩
  apply Subtype.ext
  change cobarDiff 2 (swapPrim a b ⊗ₜ[ZMod 2] xiOnePowTwo c) = word a b c - word b a c
  rw [sub_eq_add_zmod2, ← hrel]

private lemma toCobarClass3_eq_of_word_swap23 (a b c : ℕ) :
    toCobarClass 3 ⟨word a b c, word_isCocycle a b c⟩ =
      toCobarClass 3 ⟨word a c b, word_isCocycle a c b⟩ := by
  have hrel := cobarDiff_two_swap23 a b c
  change Submodule.Quotient.mk (⟨word a b c, word_isCocycle a b c⟩ : LinearMap.ker (cobarDiff 3)) =
    Submodule.Quotient.mk ⟨word a c b, word_isCocycle a c b⟩
  rw [Submodule.Quotient.eq]
  refine ⟨hCocycle a ⊗ₜ[ZMod 2]
      HopfInvariantOne.Specs.SubCobarAdams.augMul (xiOnePowTwo b) (xiOnePowTwo c), ?_⟩
  apply Subtype.ext
  change cobarDiff 2 (hCocycle a ⊗ₜ[ZMod 2]
      HopfInvariantOne.Specs.SubCobarAdams.augMul (xiOnePowTwo b) (xiOnePowTwo c)) =
    word a b c - word a c b
  rw [sub_eq_add_zmod2, ← hrel]

private lemma toCobarClass_word_rev (a b c : ℕ) :
    toCobarClass 3 ⟨word a b c, word_isCocycle a b c⟩ =
      toCobarClass 3 ⟨word c b a, word_isCocycle c b a⟩ := by
  rw [toCobarClass3_eq_of_word_swap12 a b c]
  rw [toCobarClass3_eq_of_word_swap23 b a c]
  rw [toCobarClass3_eq_of_word_swap12 b c a]

private lemma toCobarClass_word_cyclic (a b c : ℕ) :
    toCobarClass 3 ⟨word a b c, word_isCocycle a b c⟩ =
      toCobarClass 3 ⟨word b c a, word_isCocycle b c a⟩ := by
  rw [toCobarClass3_eq_of_word_swap12 a b c]
  rw [toCobarClass3_eq_of_word_swap23 b a c]

private lemma toCobarClass_word_tripleClass (t : TripleIdx) :
    toCobarClass 3 ⟨word t.1.1 t.1.2.1 t.1.2.2,
        word_isCocycle t.1.1 t.1.2.1 t.1.2.2⟩ = tripleClass t := by
  rw [toCobarClass_word_rev t.1.1 t.1.2.1 t.1.2.2]
  have hw : word t.1.2.2 t.1.2.1 t.1.1 =
      HopfInvariantOne.Specs.SubCobarAdams.hTripleCocycle t.1.1 t.1.2.1 t.1.2.2 :=
    word_eq_hTripleCocycle t.1.2.2 t.1.2.1 t.1.1
  rw [show (⟨word t.1.2.2 t.1.2.1 t.1.1, word_isCocycle t.1.2.2 t.1.2.1 t.1.1⟩ :
      LinearMap.ker (cobarDiff 3)) =
    ⟨HopfInvariantOne.Specs.SubCobarAdams.hTripleCocycle t.1.1 t.1.2.1 t.1.2.2,
      HopfInvariantOne.Specs.SubCobarAdams.hTripleCocycle_isCocycle t.1.1 t.1.2.1 t.1.2.2⟩
    from Subtype.ext hw]
  exact (HopfInvariantOne.Impl.ExtCobar.TripleCocycleRep.theorem_tripleCocycleRep t).symm

private lemma cobarMul_one_two_hPair (c b a : ℕ) :
    cobarMul 1 2 (hCocycle c) (hPairCocycle b a) = word c b a := by
  rw [hPairCocycle_eq b a]
  change (cobarMul 1 1 (hCocycle c) ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo b)) ⊗ₜ[ZMod 2]
      xiOnePowTwo a = _
  rw [show cobarMul 1 1 (hCocycle c) ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo b) =
      hCocycle c ⊗ₜ[ZMod 2] xiOnePowTwo b from by
    change ((1 : ZMod 2) • hCocycle c) ⊗ₜ[ZMod 2] xiOnePowTwo b = _
    rw [one_smul]]
  rw [show hCocycle c ⊗ₜ[ZMod 2] xiOnePowTwo b = hPairCocycle c b from
    (hPairCocycle_eq c b).symm]
  unfold word
  rfl

private lemma cobarCup_triple_eq (a b c : ℕ) :
    cobarCup 1 2 (hClass c) (cobarCup 1 1 (hClass b) (hClass a)) =
      toCobarClass 3 ⟨word c b a, word_isCocycle c b a⟩ := by
  have h1 : hClass c = toCobarClass 1 ⟨hCocycle c, hCocycle_diff c⟩ := rfl
  have h2 : cobarCup 1 1 (hClass b) (hClass a) =
      toCobarClass 2 ⟨hPairCocycle b a, hPairCocycle_diff b a⟩ := rfl
  rw [h1, h2]
  rfl


/-! ### Relations and vanishing of individual word classes -/

private lemma allowedTriple_diag (m : ℕ) : AllowedTriple (m, m, m) := by
  unfold AllowedTriple
  dsimp only
  omega

/-- Adams 1960, Theorem 2.5.1(3) relation `h_{i+2} h_i² = h_{i+1}³`:
the word class of `(i, i, i+2)` equals `tripleClass (i+1, i+1, i+1)`. -/
private lemma toCobarClass_word_rel1 (i : ℕ) :
    toCobarClass 3 ⟨word i i (i + 2), word_isCocycle i i (i + 2)⟩ =
      tripleClass ⟨(i + 1, i + 1, i + 1), allowedTriple_diag (i + 1)⟩ := by
  rw [toCobarClass_word_rev i i (i + 2)]
  have hL : toCobarClass 3 ⟨word (i + 2) i i, word_isCocycle (i + 2) i i⟩ =
      cobarCup 1 2 (hClass (i + 2)) (cobarCup 1 1 (hClass i) (hClass i)) :=
    (cobarCup_triple_eq i i (i + 2)).symm
  rw [hL, theorem_2_5_1_part3.1 i, cobarCup_triple_eq (i + 1) (i + 1) (i + 1)]
  exact toCobarClass_word_tripleClass ⟨(i + 1, i + 1, i + 1), allowedTriple_diag (i + 1)⟩

/-- Vanishing of a word class in the presence of a 2-cochain primitive. -/
private lemma toCobarClass3_eq_zero_of_diff {w : CobarTerm 3}
    (hw : cobarDiff 3 w = 0) (u : CobarTerm 2) (hu : cobarDiff 2 u = w) :
    toCobarClass 3 ⟨w, hw⟩ = 0 := by
  change Submodule.Quotient.mk (⟨w, hw⟩ : LinearMap.ker (cobarDiff 3)) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨u, Subtype.ext hu⟩

/-- Adams 1960, Theorem 2.5.1(2): the word `(a, k-1, k)` is a coboundary. -/
private lemma toCobarClass_word_pred_eq_zero (k : ℕ) (hk : 2 ≤ k) (a : ℕ) :
    toCobarClass 3 ⟨word a (k - 1) k, word_isCocycle a (k - 1) k⟩ = 0 := by
  rw [toCobarClass_word_cyclic a (k - 1) k]
  refine toCobarClass3_eq_zero_of_diff _ ((nullPairData k hk).wPair ⊗ₜ[ZMod 2] xiOnePowTwo a) ?_
  rw [cobarDiff_two_tmul, (nullPairData k hk).wPair_diff, milnorBarComul_xiOnePowTwo]
  simp only [TensorProduct.tmul_zero, LinearEquiv.map_zero, add_zero]
  rfl

/-- Adams 1960, Theorem 2.5.1(3): the word `(k-2, k, k)` is a coboundary. -/
private lemma toCobarClass_word_k2_eq_zero (k : ℕ) (hk : 2 ≤ k) :
    toCobarClass 3 ⟨word (k - 2) k k, word_isCocycle (k - 2) k k⟩ = 0 := by
  refine toCobarClass3_eq_zero_of_diff _ (nullTripleData k hk).wTriple ?_
  rw [(nullTripleData k hk).wTriple_diff]
  rw [show cobarMul 2 1 (hPairCocycle (k - 2) k) (hCocycle k) = word (k - 2) k k from by
    rw [show cobarMul 2 1 (hPairCocycle (k - 2) k) (hCocycle k) =
        hPairCocycle (k - 2) k ⊗ₜ[ZMod 2] xiOnePowTwo k from by
      change ((1 : ZMod 2) • hPairCocycle (k - 2) k) ⊗ₜ[ZMod 2] xiOnePowTwo k = _
      rw [one_smul]]
    rfl]

/-! ### Admissible triple indices produced by the weight bounds -/

private lemma allowedTriple_A {a b k : ℕ} (h1 : a ≤ b) (h2 : b ≤ k - 2) (h3 : b ≠ a + 1)
    (h4 : ¬ (a = k - 2 ∧ b = k - 2)) : AllowedTriple (a, b, k) := by
  unfold AllowedTriple
  dsimp only
  refine ⟨h1, by omega, h3, by omega, ?_, ?_⟩
  · rintro ⟨hba, hka⟩
    exact h4 ⟨by omega, by omega⟩
  · rintro ⟨hba, hka⟩; omega

private lemma allowedTriple_E {a k : ℕ} (hk : 2 ≤ k) (h : a ≤ k - 3) (hne : a ≠ k - 2) :
    AllowedTriple (a, k, k) := by
  unfold AllowedTriple
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
  · rintro ⟨h1, h2⟩; omega
  · rintro ⟨h1, h2⟩; exact hne (by omega)

private lemma allowedTriple_F {a b k : ℕ} (hk : 2 ≤ k) (h1 : a ≤ b) (h2 : b ≤ k - 2)
    (h3 : b ≠ a + 1) : AllowedTriple (a, b, k + 1) := by
  unfold AllowedTriple
  dsimp only
  refine ⟨h1, le_trans h2 (le_trans (Nat.sub_le k 2) (Nat.le_succ k)), h3, by omega, ?_, ?_⟩
  · rintro ⟨hba, hka⟩; omega
  · rintro ⟨hba, hka⟩; omega

private lemma allowedTriple_H {a k : ℕ} (hk : 2 ≤ k) (h : a ≤ k - 3) (hne1 : a ≠ k - 1)
    (hne2 : a ≠ k - 2) : AllowedTriple (a, k - 1, k + 1) := by
  unfold AllowedTriple
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
  · rintro ⟨h1, h2⟩; exact hne1 (by omega)
  · rintro ⟨h1, h2⟩; omega

/-- The surviving triple index (if any) produced by the `M₂*`-summand word `(a, b, k)`. -/
private noncomputable def tripleOfX (k a b : ℕ) : Option TripleIdx :=
  if _hk : 2 ≤ k then
    if hA : a ≤ b ∧ b ≤ k - 2 ∧ b ≠ a + 1 ∧ ¬ (a = k - 2 ∧ b = k - 2) then
      some ⟨(a, b, k), allowedTriple_A hA.1 hA.2.1 hA.2.2.1 hA.2.2.2⟩
    else if _hB : a = k - 2 ∧ b = k - 2 then
      some ⟨(k - 1, k - 1, k - 1), allowedTriple_diag (k - 1)⟩
    else if _hC : b = k - 1 then
      none
    else if _hD : b = k ∧ a = k - 2 then
      none
    else if hE : b = k ∧ a ≤ k - 3 ∧ a ≠ k - 2 then
      some ⟨(a, k, k), allowedTriple_E _hk hE.2.1 hE.2.2⟩
    else none
  else none

private lemma tripleOfX_A {k a b : ℕ} (hk : 2 ≤ k) (hab : a ≤ b) (hb : b ≤ k - 2) (hne : b ≠ a + 1)
    (hnot : ¬ (a = k - 2 ∧ b = k - 2)) :
    tripleOfX k a b = some ⟨(a, b, k), allowedTriple_A hab hb hne hnot⟩ := by
  unfold tripleOfX
  rw [dif_pos hk, dif_pos ⟨hab, hb, hne, hnot⟩]

private lemma tripleOfX_B {k a b : ℕ} (hk : 2 ≤ k) (h : a = k - 2 ∧ b = k - 2) :
    tripleOfX k a b = some ⟨(k - 1, k - 1, k - 1), allowedTriple_diag (k - 1)⟩ := by
  unfold tripleOfX
  have hA : ¬ (a ≤ b ∧ b ≤ k - 2 ∧ b ≠ a + 1 ∧ ¬ (a = k - 2 ∧ b = k - 2)) := by
    intro h'; exact h'.2.2.2 h
  rw [dif_pos hk, dif_neg hA, dif_pos h]

private lemma tripleOfX_C {k a b : ℕ} (hk : 2 ≤ k) (hb : b = k - 1) :
    tripleOfX k a b = none := by
  unfold tripleOfX
  have hA : ¬ (a ≤ b ∧ b ≤ k - 2 ∧ b ≠ a + 1 ∧ ¬ (a = k - 2 ∧ b = k - 2)) := by
    intro h'; have := h'.2.1; omega
  have hB : ¬ (a = k - 2 ∧ b = k - 2) := by
    intro h'; obtain ⟨h1, h2⟩ := h'; omega
  rw [dif_pos hk, dif_neg hA, dif_neg hB, dif_pos hb]

private lemma tripleOfX_D {k a b : ℕ} (hk : 2 ≤ k) (hb : b = k) (ha : a = k - 2) :
    tripleOfX k a b = none := by
  unfold tripleOfX
  have hA : ¬ (a ≤ b ∧ b ≤ k - 2 ∧ b ≠ a + 1 ∧ ¬ (a = k - 2 ∧ b = k - 2)) := by
    intro h'; have := h'.2.1; omega
  have hB : ¬ (a = k - 2 ∧ b = k - 2) := by
    intro h'; obtain ⟨h1, h2⟩ := h'; omega
  have hC : ¬ (b = k - 1) := by omega
  rw [dif_pos hk, dif_neg hA, dif_neg hB, dif_neg hC, dif_pos ⟨hb, ha⟩]

private lemma tripleOfX_E {k a b : ℕ} (hk : 2 ≤ k) (hb : b = k) (ha : a ≤ k - 3)
    (hne : a ≠ k - 2) :
    tripleOfX k a b = some ⟨(a, k, k), allowedTriple_E hk ha hne⟩ := by
  unfold tripleOfX
  have hA : ¬ (a ≤ b ∧ b ≤ k - 2 ∧ b ≠ a + 1 ∧ ¬ (a = k - 2 ∧ b = k - 2)) := by
    intro h'; have := h'.2.1; omega
  have hB : ¬ (a = k - 2 ∧ b = k - 2) := by
    intro h'; obtain ⟨h1, h2⟩ := h'; omega
  have hC : ¬ (b = k - 1) := by omega
  have hD : ¬ (b = k ∧ a = k - 2) := by
    intro h'; obtain ⟨h1, h2⟩ := h'; exact hne h2
  rw [dif_pos hk, dif_neg hA, dif_neg hB, dif_neg hC, dif_neg hD,
    dif_pos ⟨hb, ha, hne⟩]

/-- The surviving triple index (if any) produced by the `M₃*`-summand word `(a, b, k+1)`. -/
private noncomputable def tripleOfY (k a b : ℕ) : Option TripleIdx :=
  if _hk : 2 ≤ k then
    if hF : a ≤ b ∧ b ≤ k - 2 ∧ b ≠ a + 1 then
      some ⟨(a, b, k + 1), allowedTriple_F _hk hF.1 hF.2.1 hF.2.2⟩
    else if hG : a = k - 1 ∧ b = k - 1 then
      some ⟨(k, k, k), allowedTriple_diag k⟩
    else if hH : a ≤ k - 3 ∧ b = k - 1 ∧ a ≠ k - 2 then
      some ⟨(a, k - 1, k + 1),
        allowedTriple_H _hk hH.1 (fun h => hG ⟨h, hH.2.1⟩) hH.2.2⟩
    else none
  else none

private lemma tripleOfY_F {k a b : ℕ} (hk : 2 ≤ k) (hab : a ≤ b) (hb : b ≤ k - 2) (hne : b ≠ a + 1) :
    tripleOfY k a b = some ⟨(a, b, k + 1), allowedTriple_F hk hab hb hne⟩ := by
  unfold tripleOfY
  rw [dif_pos hk, dif_pos ⟨hab, hb, hne⟩]

private lemma tripleOfY_G {k a b : ℕ} (hk : 2 ≤ k) (ha : a = k - 1) (hb : b = k - 1) :
    tripleOfY k a b = some ⟨(k, k, k), allowedTriple_diag k⟩ := by
  unfold tripleOfY
  have hF : ¬ (a ≤ b ∧ b ≤ k - 2 ∧ b ≠ a + 1) := by
    intro h'; have := h'.2.1; omega
  rw [dif_pos hk, dif_neg hF, dif_pos ⟨ha, hb⟩]

private lemma tripleOfY_H {k a b : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 3) (hb : b = k - 1)
    (hne1 : a ≠ k - 1) (hne2 : a ≠ k - 2) :
    tripleOfY k a b = some ⟨(a, k - 1, k + 1), allowedTriple_H hk ha hne1 hne2⟩ := by
  unfold tripleOfY
  have hF : ¬ (a ≤ b ∧ b ≤ k - 2 ∧ b ≠ a + 1) := by
    intro h'; have := h'.2.1; omega
  have hG : ¬ (a = k - 1 ∧ b = k - 1) := by
    intro h'; obtain ⟨h1, h2⟩ := h'; exact hne1 h1
  rw [dif_pos hk, dif_neg hF, dif_neg hG, dif_pos ⟨ha, hb, hne2⟩]

/-- Class of an `M₂*`-summand word `(a, b, k)` with `b ≤ k` in terms of `tripleOfX`. -/
private lemma class_word_X (k a b : ℕ) (hk : 2 ≤ k) (hab : a ≤ b) (hne : b ≠ a + 1)
    (hbk : b ≤ k) (hnotkk : ¬ (a = k ∧ b = k)) :
    toCobarClass 3 ⟨word a b k, word_isCocycle a b k⟩ =
      (tripleOfX k a b).elim 0 (fun t => tripleClass t) := by
  by_cases h1 : b ≤ k - 2
  · by_cases h2 : a = k - 2 ∧ b = k - 2
    · rw [tripleOfX_B hk h2]
      simp only [Option.elim]
      have ha : a = k - 2 := h2.1
      have hb : b = k - 2 := h2.2
      subst a
      subst b
      have h := toCobarClass_word_rel1 (k - 2)
      have hk2 : k - 2 + 2 = k := by omega
      have hk1 : k - 2 + 1 = k - 1 := by omega
      simpa [hk2, hk1] using h
    · rw [tripleOfX_A hk hab h1 hne h2]
      simp only [Option.elim]
      exact toCobarClass_word_tripleClass ⟨(a, b, k), allowedTriple_A hab h1 hne h2⟩
  · have hbk' : b = k - 1 ∨ b = k := by omega
    rcases hbk' with hb | hb
    · rw [tripleOfX_C hk hb]
      simp only [Option.elim]
      subst b
      exact toCobarClass_word_pred_eq_zero k hk a
    · have ha_ne : a ≠ k - 1 := by
        intro h; exact hne (by omega)
      have ha_ne_k : a ≠ k := by
        intro h; exact hnotkk ⟨h, hb⟩
      have ha_le : a ≤ k - 2 := by omega
      by_cases h2 : a = k - 2
      · rw [tripleOfX_D hk hb h2]
        simp only [Option.elim]
        subst a
        subst b
        exact toCobarClass_word_k2_eq_zero k hk
      · have ha3 : a ≤ k - 3 := by omega
        rw [tripleOfX_E hk hb ha3 h2]
        simp only [Option.elim]
        subst b
        exact toCobarClass_word_tripleClass ⟨(a, k, k), allowedTriple_E hk ha3 h2⟩

/-- Class of an `M₃*`-summand word `(a, b, k+1)` with `b ≤ k-1` in terms of `tripleOfY`. -/
private lemma class_word_Y (k a b : ℕ) (hk : 2 ≤ k) (hab : a ≤ b) (hne : b ≠ a + 1)
    (hbk : b ≤ k - 1) :
    toCobarClass 3 ⟨word a b (k + 1), word_isCocycle a b (k + 1)⟩ =
      (tripleOfY k a b).elim 0 (fun t => tripleClass t) := by
  by_cases h1 : b ≤ k - 2
  · rw [tripleOfY_F hk hab h1 hne]
    simp only [Option.elim]
    exact toCobarClass_word_tripleClass ⟨(a, b, k + 1), allowedTriple_F hk hab h1 hne⟩
  · have hb : b = k - 1 := by omega
    by_cases h2 : a = k - 1
    · rw [tripleOfY_G hk h2 hb]
      simp only [Option.elim]
      subst a
      subst b
      have h := toCobarClass_word_rel1 (k - 1)
      have hk1 : k - 1 + 2 = k + 1 := by omega
      have hk0 : k - 1 + 1 = k := by omega
      simpa [hk1, hk0] using h
    · have ha3 : a ≤ k - 3 := by omega
      have hne2 : a ≠ k - 2 := by
        intro h; exact hne (by omega)
      rw [tripleOfY_H hk ha3 hb h2 hne2]
      simp only [Option.elim]
      subst b
      exact toCobarClass_word_tripleClass ⟨(a, k - 1, k + 1), allowedTriple_H hk ha3 h2 hne2⟩


/-! ### Assembly of the kernel computation -/

private lemma finsupp_sum_tmul_word (c : AdmPair →₀ ZMod 2) (k : ℕ) :
    c.sum (fun p r => r • hPairCocycle p.1.1 p.1.2) ⊗ₜ[ZMod 2] xiOnePowTwo k =
      c.sum (fun p r => r • word p.1.1 p.1.2 k) := by
  rw [Finsupp.sum, Finsupp.sum, TensorProduct.sum_tmul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← TensorProduct.smul_tmul']
  rfl

private lemma cobarDiff_finsupp_word_sum (c : AdmPair →₀ ZMod 2) (k : ℕ) :
    cobarDiff 3 (c.sum (fun p r => r • word p.1.1 p.1.2 k)) = 0 := by
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero (fun p hp => by rw [map_smul, word_isCocycle, smul_zero])

private lemma toCobarClass_word_sum (c : AdmPair →₀ ZMod 2) (k : ℕ) :
    toCobarClass 3
        ⟨c.sum (fun p r => r • word p.1.1 p.1.2 k), cobarDiff_finsupp_word_sum c k⟩ =
      c.sum (fun p r => r • toCobarClass 3
        ⟨word p.1.1 p.1.2 k, word_isCocycle p.1.1 p.1.2 k⟩) := by
  have hker : (⟨c.sum (fun p r => r • word p.1.1 p.1.2 k),
      cobarDiff_finsupp_word_sum c k⟩ : LinearMap.ker (cobarDiff 3)) =
      c.sum (fun p r => r • (⟨word p.1.1 p.1.2 k,
        word_isCocycle p.1.1 p.1.2 k⟩ : LinearMap.ker (cobarDiff 3))) := by
    apply Subtype.ext
    simp only [Finsupp.sum, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul]
  rw [hker]
  simp only [Finsupp.sum, map_sum, map_smul]


private lemma tripleOfX_some_cases {k a b : ℕ} (hk : 2 ≤ k)
    (h : (tripleOfX k a b).isSome) :
    (a ≤ b ∧ b ≤ k - 2 ∧ b ≠ a + 1 ∧ ¬ (a = k - 2 ∧ b = k - 2)) ∨
      (a = k - 2 ∧ b = k - 2) ∨
      (b = k ∧ a ≤ k - 3 ∧ a ≠ k - 2) := by
  rcases Option.isSome_iff_exists.mp h with ⟨t, ht⟩
  unfold tripleOfX at ht
  rw [dif_pos hk] at ht
  by_cases hA : a ≤ b ∧ b ≤ k - 2 ∧ b ≠ a + 1 ∧ ¬ (a = k - 2 ∧ b = k - 2)
  · exact Or.inl hA
  rw [dif_neg hA] at ht
  by_cases hB : a = k - 2 ∧ b = k - 2
  · exact Or.inr (Or.inl hB)
  rw [dif_neg hB] at ht
  by_cases hC : b = k - 1
  · rw [dif_pos hC] at ht; simp at ht
  rw [dif_neg hC] at ht
  by_cases hD : b = k ∧ a = k - 2
  · rw [dif_pos hD] at ht; simp at ht
  rw [dif_neg hD] at ht
  by_cases hE : b = k ∧ a ≤ k - 3 ∧ a ≠ k - 2
  · exact Or.inr (Or.inr hE)
  · rw [dif_neg hE] at ht; simp at ht

private lemma tripleOfY_some_cases {k a b : ℕ} (hk : 2 ≤ k)
    (h : (tripleOfY k a b).isSome) :
    (a ≤ b ∧ b ≤ k - 2 ∧ b ≠ a + 1) ∨
      (a = k - 1 ∧ b = k - 1) ∨
      (a ≤ k - 3 ∧ b = k - 1 ∧ a ≠ k - 1 ∧ a ≠ k - 2) := by
  rcases Option.isSome_iff_exists.mp h with ⟨t, ht⟩
  unfold tripleOfY at ht
  rw [dif_pos hk] at ht
  by_cases hF : a ≤ b ∧ b ≤ k - 2 ∧ b ≠ a + 1
  · exact Or.inl hF
  rw [dif_neg hF] at ht
  by_cases hG : a = k - 1 ∧ b = k - 1
  · exact Or.inr (Or.inl hG)
  rw [dif_neg hG] at ht
  by_cases hH : a ≤ k - 3 ∧ b = k - 1 ∧ a ≠ k - 2
  · refine Or.inr (Or.inr ⟨hH.1, hH.2.1, ?_, hH.2.2⟩)
    intro ha1
    exact hG ⟨ha1, hH.2.1⟩
  · rw [dif_neg hH] at ht; simp at ht

private lemma tripleOfX_inj_some {k a b a' b' : ℕ} (hk : 2 ≤ k)
    (h : tripleOfX k a b = tripleOfX k a' b')
    (hx : (tripleOfX k a b).isSome) : a = a' ∧ b = b' := by
  have hx' : (tripleOfX k a' b').isSome := by rw [← h]; exact hx
  have h1 := tripleOfX_some_cases hk hx
  have h2 := tripleOfX_some_cases hk hx'
  rcases h1 with hA1 | hB1 | hE1
  · rw [tripleOfX_A hk hA1.1 hA1.2.1 hA1.2.2.1 hA1.2.2.2] at h
    rcases h2 with hA2 | hB2 | hE2
    · rw [tripleOfX_A hk hA2.1 hA2.2.1 hA2.2.2.1 hA2.2.2.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      exact ⟨hv.1, hv.2.1⟩
    · rw [tripleOfX_B hk hB2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega
    · rw [tripleOfX_E hk hE2.1 hE2.2.1 hE2.2.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega
  · rw [tripleOfX_B hk hB1] at h
    rcases h2 with hA2 | hB2 | hE2
    · rw [tripleOfX_A hk hA2.1 hA2.2.1 hA2.2.2.1 hA2.2.2.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega
    · rw [tripleOfX_B hk hB2] at h
      omega
    · rw [tripleOfX_E hk hE2.1 hE2.2.1 hE2.2.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega
  · rw [tripleOfX_E hk hE1.1 hE1.2.1 hE1.2.2] at h
    rcases h2 with hA2 | hB2 | hE2
    · rw [tripleOfX_A hk hA2.1 hA2.2.1 hA2.2.2.1 hA2.2.2.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega
    · rw [tripleOfX_B hk hB2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega
    · rw [tripleOfX_E hk hE2.1 hE2.2.1 hE2.2.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      exact ⟨hv.1, by omega⟩

private lemma tripleOfY_inj_some {k a b a' b' : ℕ} (hk : 2 ≤ k)
    (h : tripleOfY k a b = tripleOfY k a' b')
    (hx : (tripleOfY k a b).isSome) : a = a' ∧ b = b' := by
  have hx' : (tripleOfY k a' b').isSome := by rw [← h]; exact hx
  have h1 := tripleOfY_some_cases hk hx
  have h2 := tripleOfY_some_cases hk hx'
  rcases h1 with hF1 | hG1 | hH1
  · rw [tripleOfY_F hk hF1.1 hF1.2.1 hF1.2.2] at h
    rcases h2 with hF2 | hG2 | hH2
    · rw [tripleOfY_F hk hF2.1 hF2.2.1 hF2.2.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      exact ⟨hv.1, hv.2.1⟩
    · rw [tripleOfY_G hk hG2.1 hG2.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega
    · rw [tripleOfY_H hk hH2.1 hH2.2.1 hH2.2.2.1 hH2.2.2.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega
  · rw [tripleOfY_G hk hG1.1 hG1.2] at h
    rcases h2 with hF2 | hG2 | hH2
    · rw [tripleOfY_F hk hF2.1 hF2.2.1 hF2.2.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega
    · rw [tripleOfY_G hk hG2.1 hG2.2] at h
      omega
    · rw [tripleOfY_H hk hH2.1 hH2.2.1 hH2.2.2.1 hH2.2.2.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega
  · rw [tripleOfY_H hk hH1.1 hH1.2.1 hH1.2.2.1 hH1.2.2.2] at h
    rcases h2 with hF2 | hG2 | hH2
    · rw [tripleOfY_F hk hF2.1 hF2.2.1 hF2.2.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega
    · rw [tripleOfY_G hk hG2.1 hG2.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega
    · rw [tripleOfY_H hk hH2.1 hH2.2.1 hH2.2.2.1 hH2.2.2.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      exact ⟨hv.1, by omega⟩

private lemma tripleOfX_ne_tripleOfY {k a b a' b' : ℕ} (hk : 2 ≤ k)
    (hx : (tripleOfX k a b).isSome) (hy : (tripleOfY k a' b').isSome)
    (h : tripleOfX k a b = tripleOfY k a' b') : False := by
  have h1 := tripleOfX_some_cases hk hx
  have h2 := tripleOfY_some_cases hk hy
  rcases h1 with hA | hB | hE
  · rw [tripleOfX_A hk hA.1 hA.2.1 hA.2.2.1 hA.2.2.2] at h
    rcases h2 with hF | hG | hH
    · rw [tripleOfY_F hk hF.1 hF.2.1 hF.2.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega
    · rw [tripleOfY_G hk hG.1 hG.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega
    · rw [tripleOfY_H hk hH.1 hH.2.1 hH.2.2.1 hH.2.2.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega
  · rw [tripleOfX_B hk hB] at h
    rcases h2 with hF | hG | hH
    · rw [tripleOfY_F hk hF.1 hF.2.1 hF.2.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega
    · rw [tripleOfY_G hk hG.1 hG.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega
    · rw [tripleOfY_H hk hH.1 hH.2.1 hH.2.2.1 hH.2.2.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega
  · rw [tripleOfX_E hk hE.1 hE.2.1 hE.2.2] at h
    rcases h2 with hF | hG | hH
    · rw [tripleOfY_F hk hF.1 hF.2.1 hF.2.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega
    · rw [tripleOfY_G hk hG.1 hG.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega
    · rw [tripleOfY_H hk hH.1 hH.2.1 hH.2.2.1 hH.2.2.2] at h
      simp only [Option.some.injEq] at h
      have hv := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hv
      omega


private noncomputable def muOfX (k : ℕ) (c : AdmPair →₀ ZMod 2) : TripleIdx →₀ ZMod 2 :=
  c.sum (fun p r =>
    match tripleOfX k p.1.1 p.1.2 with
    | some t => Finsupp.single t r
    | none => 0)

private noncomputable def muOfY (k : ℕ) (d : AdmPair →₀ ZMod 2) : TripleIdx →₀ ZMod 2 :=
  d.sum (fun p r =>
    match tripleOfY k p.1.1 p.1.2 with
    | some t => Finsupp.single t r
    | none => 0)

private lemma muOfX_sum (k : ℕ) (c : AdmPair →₀ ZMod 2) :
    (muOfX k c).sum (fun t r => r • tripleClass t) =
      c.sum (fun p r => r • (tripleOfX k p.1.1 p.1.2).elim 0 (fun t => tripleClass t)) := by
  unfold muOfX
  rw [Finsupp.sum_sum_index
    (h := fun (t : TripleIdx) (x : ZMod 2) => x • tripleClass t)
    (by intro t; simp) (by intro t b1 b2; exact add_smul b1 b2 (tripleClass t))]
  apply Finsupp.sum_congr
  intro p hp
  cases h : tripleOfX k p.1.1 p.1.2 with
  | none => simp [h]
  | some t =>
      simp only [h, Option.elim]
      rw [Finsupp.sum_single_index (by simp)]

private lemma muOfY_sum (k : ℕ) (d : AdmPair →₀ ZMod 2) :
    (muOfY k d).sum (fun t r => r • tripleClass t) =
      d.sum (fun p r => r • (tripleOfY k p.1.1 p.1.2).elim 0 (fun t => tripleClass t)) := by
  unfold muOfY
  rw [Finsupp.sum_sum_index
    (h := fun (t : TripleIdx) (x : ZMod 2) => x • tripleClass t)
    (by intro t; simp) (by intro t b1 b2; exact add_smul b1 b2 (tripleClass t))]
  apply Finsupp.sum_congr
  intro p hp
  cases h : tripleOfY k p.1.1 p.1.2 with
  | none => simp [h]
  | some t =>
      simp only [h, Option.elim]
      rw [Finsupp.sum_single_index (by simp)]

private lemma mu_add_sum (k : ℕ) (c d : AdmPair →₀ ZMod 2) :
    (muOfX k c + muOfY k d).sum (fun t r => r • tripleClass t) =
      (muOfX k c).sum (fun t r => r • tripleClass t) +
        (muOfY k d).sum (fun t r => r • tripleClass t) := by
  rw [Finsupp.sum_add_index]
  · intro t ht; simp
  · intro t ht b1 b2; rw [add_smul]

private lemma linearIndependent_tripleClass :
    LinearIndependent (ZMod 2) tripleClass :=
  HopfInvariantOne.Impl.ExtCobar.Main.theorem_2_5_1_part3.2.2.1

private lemma mu_eq_zero_of_sum_eq_zero (μ : TripleIdx →₀ ZMod 2)
    (h : μ.sum (fun t r => r • tripleClass t) = 0) : μ = 0 := by
  classical
  have h' := (linearIndependent_iff').mp linearIndependent_tripleClass μ.support
    (fun t => μ t) (by simpa [Finsupp.sum] using h)
  ext t
  by_cases ht : t ∈ μ.support
  · exact h' t ht
  · exact Finsupp.not_mem_support_iff.mp ht


private lemma tripleOfY_isSome {k a b : ℕ} (hk : 2 ≤ k) (hab : a ≤ b) (hne : b ≠ a + 1)
    (hb : b ≤ k - 1) : (tripleOfY k a b).isSome := by
  by_cases h1 : b ≤ k - 2
  · rw [tripleOfY_F hk hab h1 hne]; rfl
  · have hb' : b = k - 1 := by omega
    by_cases h2 : a = k - 1
    · rw [tripleOfY_G hk h2 hb']; rfl
    · have ha3 : a ≤ k - 3 := by omega
      have hne2 : a ≠ k - 2 := by
        intro h; exact hne (by omega)
      rw [tripleOfY_H hk ha3 hb' h2 hne2]; rfl

private lemma weight_le_of_lt {a b k s : ℕ} (hs : 2 ^ a + 2 ^ b = s)
    (hlt : s < 2 ^ (k + 1)) : b ≤ k := by
  have h1 : 2 ^ b < 2 ^ (k + 1) := by
    have hle : 2 ^ b ≤ 2 ^ a + 2 ^ b := Nat.le_add_left _ _
    have hlt' : 2 ^ a + 2 ^ b < 2 ^ (k + 1) := by rw [hs]; exact hlt
    exact lt_of_le_of_lt hle hlt'
  have h2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
  omega

private lemma weight_le_pred_of_lt {a b k s : ℕ} (hs : 2 ^ a + 2 ^ b = s)
    (hlt : s < 2 ^ k) : b ≤ k - 1 := by
  have h1 : 2 ^ b < 2 ^ k := by
    have hle : 2 ^ b ≤ 2 ^ a + 2 ^ b := Nat.le_add_left _ _
    have hlt' : 2 ^ a + 2 ^ b < 2 ^ k := by rw [hs]; exact hlt
    exact lt_of_le_of_lt hle hlt'
  have h2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
  omega

private lemma weight_not_both_top {a b k s : ℕ} (hs : 2 ^ a + 2 ^ b = s)
    (hlt : s < 2 ^ (k + 1)) : ¬ (a = k ∧ b = k) := by
  rintro ⟨ha, hb⟩
  have h2 : 2 ^ a + 2 ^ b = 2 ^ (k + 1) := by
    rw [ha, hb, pow_succ]
    ring
  rw [hs] at h2
  omega

private lemma muOfX_apply (k : ℕ) (c : AdmPair →₀ ZMod 2) (t : TripleIdx) :
    muOfX k c t =
      ∑ p ∈ c.support,
        (match tripleOfX k p.1.1 p.1.2 with
          | some t' => if t = t' then c p else 0
          | none => 0) := by
  unfold muOfX
  rw [Finsupp.sum_apply]
  rw [Finsupp.sum]
  apply Finset.sum_congr rfl
  intro p hp
  cases h : tripleOfX k p.1.1 p.1.2 with
  | none => simp
  | some t' => simp [h, Finsupp.single_apply, eq_comm]

private lemma muOfY_apply (k : ℕ) (d : AdmPair →₀ ZMod 2) (t : TripleIdx) :
    muOfY k d t =
      ∑ p ∈ d.support,
        (match tripleOfY k p.1.1 p.1.2 with
          | some t' => if t = t' then d p else 0
          | none => 0) := by
  unfold muOfY
  rw [Finsupp.sum_apply]
  rw [Finsupp.sum]
  apply Finset.sum_congr rfl
  intro p hp
  cases h : tripleOfY k p.1.1 p.1.2 with
  | none => simp
  | some t' => simp [h, Finsupp.single_apply, eq_comm]

private lemma muOfX_apply_eq_of_unique (k : ℕ) (c : AdmPair →₀ ZMod 2) {p : AdmPair}
    (hp : p ∈ c.support) {t : TripleIdx} (ht : tripleOfX k p.1.1 p.1.2 = some t)
    (huniq : ∀ p' ∈ c.support, tripleOfX k p'.1.1 p'.1.2 = some t → p' = p) :
    muOfX k c t = c p := by
  rw [muOfX_apply, Finset.sum_eq_single p]
  · simp [ht]
  · intro p' hp' hne
    have hne' : tripleOfX k p'.1.1 p'.1.2 ≠ some t := by
      intro h'; exact hne (huniq p' hp' h')
    cases h' : tripleOfX k p'.1.1 p'.1.2 with
    | none => simp
    | some t'' =>
        have hne'' : ¬ (t = t'') := by
          intro he; exact hne' (by rw [h', he])
        simp [h', hne'']
  · intro hpnot; exact absurd hp hpnot

private lemma muOfY_apply_eq_of_unique (k : ℕ) (d : AdmPair →₀ ZMod 2) {p : AdmPair}
    (hp : p ∈ d.support) {t : TripleIdx} (ht : tripleOfY k p.1.1 p.1.2 = some t)
    (huniq : ∀ p' ∈ d.support, tripleOfY k p'.1.1 p'.1.2 = some t → p' = p) :
    muOfY k d t = d p := by
  rw [muOfY_apply, Finset.sum_eq_single p]
  · simp [ht]
  · intro p' hp' hne
    have hne' : tripleOfY k p'.1.1 p'.1.2 ≠ some t := by
      intro h'; exact hne (huniq p' hp' h')
    cases h' : tripleOfY k p'.1.1 p'.1.2 with
    | none => simp
    | some t'' =>
        have hne'' : ¬ (t = t'') := by
          intro he; exact hne' (by rw [h', he])
        simp [h', hne'']
  · intro hpnot; exact absurd hp hpnot

private lemma muOfX_apply_eq_zero_of_no_preimage (k : ℕ) (c : AdmPair →₀ ZMod 2)
    (t : TripleIdx)
    (h : ∀ p ∈ c.support, tripleOfX k p.1.1 p.1.2 ≠ some t) :
    muOfX k c t = 0 := by
  rw [muOfX_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have hne := h p hp
  cases h' : tripleOfX k p.1.1 p.1.2 with
  | none => simp
  | some t' =>
      have hne' : ¬ (t = t') := by
        intro he; exact hne (by rw [h', he])
      simp [h', hne']

private lemma muOfY_apply_eq_zero_of_no_preimage (k : ℕ) (d : AdmPair →₀ ZMod 2)
    (t : TripleIdx)
    (h : ∀ p ∈ d.support, tripleOfY k p.1.1 p.1.2 ≠ some t) :
    muOfY k d t = 0 := by
  rw [muOfY_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have hne := h p hp
  cases h' : tripleOfY k p.1.1 p.1.2 with
  | none => simp
  | some t' =>
      have hne' : ¬ (t = t') := by
        intro he; exact hne (by rw [h', he])
      simp [h', hne']


private lemma toCobarClass_WX (k : ℕ) (hk : 2 ≤ k) (c : AdmPair →₀ ZMod 2)
    (sX : ℕ) (hsX : sX < 2 ^ (k + 1))
    (hc : ∀ p ∈ c.support, 2 ^ p.1.1 + 2 ^ p.1.2 = sX) :
    toCobarClass 3 ⟨c.sum (fun p r => r • word p.1.1 p.1.2 k),
        cobarDiff_finsupp_word_sum c k⟩ =
      c.sum (fun p r => r • (tripleOfX k p.1.1 p.1.2).elim 0 (fun t => tripleClass t)) := by
  rw [toCobarClass_word_sum c k]
  apply Finsupp.sum_congr
  intro p hp
  have hb : p.1.2 ≤ k := weight_le_of_lt (hc p hp) hsX
  have hnotkk : ¬ (p.1.1 = k ∧ p.1.2 = k) := weight_not_both_top (hc p hp) hsX
  rw [class_word_X k p.1.1 p.1.2 hk p.2.1 p.2.2 hb hnotkk]

private lemma toCobarClass_WY (k : ℕ) (hk : 2 ≤ k) (d : AdmPair →₀ ZMod 2)
    (sY : ℕ) (hsY : sY < 2 ^ k)
    (hd : ∀ p ∈ d.support, 2 ^ p.1.1 + 2 ^ p.1.2 = sY) :
    toCobarClass 3 ⟨d.sum (fun p r => r • word p.1.1 p.1.2 (k + 1)),
        cobarDiff_finsupp_word_sum d (k + 1)⟩ =
      d.sum (fun p r => r • (tripleOfY k p.1.1 p.1.2).elim 0 (fun t => tripleClass t)) := by
  rw [toCobarClass_word_sum d (k + 1)]
  apply Finsupp.sum_congr
  intro p hp
  have hb : p.1.2 ≤ k - 1 := weight_le_pred_of_lt (hd p hp) hsY
  rw [class_word_Y k p.1.1 p.1.2 hk p.2.1 p.2.2 hb]

theorem h3KernelStatement (k : ℕ) (hk : 2 ≤ k) : H3KernelStatement k := by
  intro sX sY hsX hsY c d u hc hd hdiff
  classical
  have hdiff_words : cobarDiff 2 u =
      c.sum (fun p r => r • word p.1.1 p.1.2 k) +
      d.sum (fun p r => r • word p.1.1 p.1.2 (k + 1)) := by
    rw [hdiff, finsupp_sum_tmul_word c k, finsupp_sum_tmul_word d (k + 1)]
  have hdiffW : cobarDiff 3
      (c.sum (fun p r => r • word p.1.1 p.1.2 k) +
       d.sum (fun p r => r • word p.1.1 p.1.2 (k + 1))) = 0 := by
    rw [← hdiff_words]
    exact LinearMap.congr_fun (cobarDiff_comp_cobarDiff 2) u
  have hzero : toCobarClass 3
      ⟨c.sum (fun p r => r • word p.1.1 p.1.2 k) +
       d.sum (fun p r => r • word p.1.1 p.1.2 (k + 1)), hdiffW⟩ = 0 :=
    toCobarClass3_eq_zero_of_diff hdiffW u hdiff_words
  have hkereq : (⟨c.sum (fun p r => r • word p.1.1 p.1.2 k) +
        d.sum (fun p r => r • word p.1.1 p.1.2 (k + 1)), hdiffW⟩ :
        LinearMap.ker (cobarDiff 3)) =
      (⟨c.sum (fun p r => r • word p.1.1 p.1.2 k),
        cobarDiff_finsupp_word_sum c k⟩ : LinearMap.ker (cobarDiff 3)) +
      ⟨d.sum (fun p r => r • word p.1.1 p.1.2 (k + 1)),
        cobarDiff_finsupp_word_sum d (k + 1)⟩ := by
    apply Subtype.ext
    rfl
  have hrel0 :
      c.sum (fun p r => r • (tripleOfX k p.1.1 p.1.2).elim 0 (fun t => tripleClass t)) +
      d.sum (fun p r => r • (tripleOfY k p.1.1 p.1.2).elim 0 (fun t => tripleClass t)) = 0 := by
    have h := hzero
    rw [hkereq, map_add, toCobarClass_WX k hk c sX hsX hc,
      toCobarClass_WY k hk d sY hsY hd] at h
    exact h
  have hrel_mu : (muOfX k c + muOfY k d).sum (fun t r => r • tripleClass t) = 0 := by
    rw [mu_add_sum, muOfX_sum, muOfY_sum]
    exact hrel0
  have hmu : muOfX k c + muOfY k d = 0 := mu_eq_zero_of_sum_eq_zero _ hrel_mu
  have hmu_apply : ∀ t : TripleIdx, muOfX k c t + muOfY k d t = 0 := by
    intro t
    have h := congrArg (fun μ : TripleIdx →₀ ZMod 2 => μ t) hmu
    simpa [Finsupp.add_apply] using h
  have hd_zero : ∀ q ∈ d.support, d q = 0 := by
    intro q hq
    have hb : q.1.2 ≤ k - 1 := weight_le_pred_of_lt (hd q hq) hsY
    have hsome : (tripleOfY k q.1.1 q.1.2).isSome :=
      tripleOfY_isSome hk q.2.1 q.2.2 hb
    rcases Option.isSome_iff_exists.mp hsome with ⟨t, ht⟩
    have hYq : muOfY k d t = d q := by
      apply muOfY_apply_eq_of_unique k d hq ht
      intro q' hq' hq't
      have heq : tripleOfY k q'.1.1 q'.1.2 = tripleOfY k q.1.1 q.1.2 := by
        rw [hq't, ht]
      have hpair := tripleOfY_inj_some hk heq (by rw [hq't]; exact Option.isSome_some)
      exact Subtype.ext (Prod.ext hpair.1 hpair.2)
    have hX0 : muOfX k c t = 0 := by
      apply muOfX_apply_eq_zero_of_no_preimage k c t
      intro p hp hpt
      have hxsome : (tripleOfX k p.1.1 p.1.2).isSome := by rw [hpt]; exact Option.isSome_some
      have hysome : (tripleOfY k q.1.1 q.1.2).isSome := by rw [ht]; exact Option.isSome_some
      have heq : tripleOfX k p.1.1 p.1.2 = tripleOfY k q.1.1 q.1.2 := by rw [hpt, ht]
      exact (tripleOfX_ne_tripleOfY hk hxsome hysome heq).elim
    have htot := hmu_apply t
    rw [hX0, hYq, zero_add] at htot
    exact htot
  have hd0 : d = 0 := by
    apply Finsupp.ext
    intro q
    by_cases hq : q ∈ d.support
    · exact hd_zero q hq
    · exact Finsupp.not_mem_support_iff.mp hq
  refine ⟨hd0, ?_⟩
  intro p hp
  have hb : p.1.2 ≤ k := weight_le_of_lt (hc p hp) hsX
  have hnotkk : ¬ (p.1.1 = k ∧ p.1.2 = k) := weight_not_both_top (hc p hp) hsX
  by_cases hsome : (tripleOfX k p.1.1 p.1.2).isSome
  · exfalso
    rcases Option.isSome_iff_exists.mp hsome with ⟨t, ht⟩
    have hXp : muOfX k c t = c p := by
      apply muOfX_apply_eq_of_unique k c hp ht
      intro p' hp' hp't
      have heq : tripleOfX k p'.1.1 p'.1.2 = tripleOfX k p.1.1 p.1.2 := by rw [hp't, ht]
      have hpair := tripleOfX_inj_some hk heq (by rw [hp't]; exact Option.isSome_some)
      exact Subtype.ext (Prod.ext hpair.1 hpair.2)
    have hY0 : muOfY k d t = 0 := by
      apply muOfY_apply_eq_zero_of_no_preimage k d t
      intro q hq hqt
      have hxsome : (tripleOfX k p.1.1 p.1.2).isSome := by rw [ht]; exact Option.isSome_some
      have hysome : (tripleOfY k q.1.1 q.1.2).isSome := by rw [hqt]; exact Option.isSome_some
      have heq : tripleOfX k p.1.1 p.1.2 = tripleOfY k q.1.1 q.1.2 := by rw [ht, hqt]
      exact (tripleOfX_ne_tripleOfY hk hxsome hysome heq).elim
    have htot := hmu_apply t
    rw [hXp, hY0, add_zero] at htot
    exact (Finsupp.mem_support_iff.mp hp) htot
  · have hnone : tripleOfX k p.1.1 p.1.2 = none := by
      cases h : tripleOfX k p.1.1 p.1.2 with
      | none => rfl
      | some t => exfalso; exact hsome (by rw [h]; rfl)
    by_cases hbk : p.1.2 = k - 1
    · exact Or.inl hbk
    · right
      have hb2 : ¬ p.1.2 ≤ k - 2 := by
        intro hle
        by_cases h2 : p.1.1 = k - 2 ∧ p.1.2 = k - 2
        · have h := tripleOfX_B hk h2
          rw [h] at hnone; simp at hnone
        · have h := tripleOfX_A hk p.2.1 hle p.2.2 h2
          rw [h] at hnone; simp at hnone
      have hbk_eq : p.1.2 = k := by omega
      have ha_ne1 : p.1.1 ≠ k - 1 := by
        intro h; exact p.2.2 (by omega)
      have ha_ne_k : p.1.1 ≠ k := by
        intro h; exact hnotkk ⟨h, hbk_eq⟩
      have ha_le : p.1.1 ≤ k - 2 := by omega
      by_cases h2 : p.1.1 = k - 2
      · exact ⟨h2, hbk_eq⟩
      · exfalso
        have ha3 : p.1.1 ≤ k - 3 := by omega
        have h := tripleOfX_E hk hbk_eq ha3 h2
        rw [h] at hnone; simp at hnone

end HopfInvariantOne.Impl.Chapter2Ext.SpanTwoH3
