import HopfInvariantOne.Specs.Chapter2ExtBundles
import HopfInvariantOne.Impl.ExtCobar.Main

/-!
# Linear independence of the `Ext¹` and `Ext²` bases modulo coboundaries (Adams 1960, Theorem 2.6.2)

Proves `IndependenceStatement k r` (`Indep1Statement k r ∧ Indep2Statement k r`) for all `k ≥ 2`,
given `Basic k`, `Grading k`, and `RepData k`:
* For `Ext¹`: projecting onto the `m₂*`-coordinate kills all `j*`-classes and all `0`-coboundaries,
  forcing the coefficient of `pre1` to vanish; projecting onto `m₁*` then reduces to linear
  independence of `h_0, ..., h_{k-1}, h_k, h_{k+1}` in `H¹(A)` (`theorem_2_5_1_part1`).
* For `Ext²`: projecting onto `m₂*` reduces the `i₂*`-preimage coefficients to linear independence
  of `{h_i h_{k-1} | i < k, i ≠ k-2} ∪ {h_{k-2} h_k}` in `H²(A)` (`theorem_2_5_1_part2`). Once
  those vanish, the `m₂*`- and `m₃*`-components of the `1`-cochain primitive `b` are `1`-cocycles
  in `F¹(A*)`, hence linear combinations of `h_j`; projecting onto `m₁*` then expresses the
  `j*`-combination modulo coboundaries in the span of `{h_j h_k, h_j h_{k+1}}`, all of whose
  nonzero basis pairs have second index `≥ k`, disjoint from `Ext2PairIdx k` (second index `< k`).
-/

namespace HopfInvariantOne.Impl.Chapter2Ext.Independence

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.Chapter2ExtCorrected
open HopfInvariantOne.Specs.Chapter2ExtBundles
open HopfInvariantOne.Impl.ExtCobar.Main

private lemma add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : ZMod 2) • x = 0 := by rw [h2z, zero_smul]
  rwa [two_smul] at h2

private lemma neg_eq_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    -x = x :=
  (eq_neg_of_add_eq_zero_left (add_self_zmod2 x)).symm

private lemma eq_iff_add_eq_zero_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (x y : M) : x = y ↔ x + y = 0 := by
  constructor
  · intro h; subst h; exact add_self_zmod2 x
  · intro h
    have hx := eq_neg_of_add_eq_zero_left h
    rwa [neg_eq_self_zmod2] at hx

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

/-- Coordinate projection `MCochain k s →ₗ[ZMod 2] CobarTerm s` reading the `j`-th basis
component (`m₁*, m₂*, m₃*`) of `M(k)*`. -/
private noncomputable def coord (k s : ℕ) (j : Fin 3) : MCochain k s →ₗ[ZMod 2] CobarTerm s :=
  TensorProduct.lift
    { toFun := fun f => f j • LinearMap.id
      map_add' := fun f g => by ext w; simp [Pi.add_apply, add_smul]
      map_smul' := fun r f => by ext w; simp [Pi.smul_apply, mul_smul] }

@[simp]
private lemma coord_tmul (k s : ℕ) (j : Fin 3) (f : MStar k) (w : CobarTerm s) :
    coord k s j (f ⊗ₜ[ZMod 2] w) = f j • w := rfl

private lemma coord_mStarOne_zero (k s : ℕ) (w : CobarTerm s) :
    coord k s 0 (mStarOne k ⊗ₜ[ZMod 2] w) = w := by simp [mStarOne]

private lemma coord_mStarOne_one (k s : ℕ) (w : CobarTerm s) :
    coord k s 1 (mStarOne k ⊗ₜ[ZMod 2] w) = 0 := by simp [mStarOne]

private lemma coord_mStarOne_two (k s : ℕ) (w : CobarTerm s) :
    coord k s 2 (mStarOne k ⊗ₜ[ZMod 2] w) = 0 := by simp [mStarOne]

private lemma coord_mStarTwo_zero (k s : ℕ) (w : CobarTerm s) :
    coord k s 0 (mStarTwo k ⊗ₜ[ZMod 2] w) = 0 := by simp [mStarTwo]

private lemma coord_mStarTwo_one (k s : ℕ) (w : CobarTerm s) :
    coord k s 1 (mStarTwo k ⊗ₜ[ZMod 2] w) = w := by simp [mStarTwo]

private lemma coord_mStarTwo_two (k s : ℕ) (w : CobarTerm s) :
    coord k s 2 (mStarTwo k ⊗ₜ[ZMod 2] w) = 0 := by simp [mStarTwo]

private lemma coord_mStarThree_zero (k s : ℕ) (w : CobarTerm s) :
    coord k s 0 (mStarThree k ⊗ₜ[ZMod 2] w) = 0 := by simp [mStarThree]

private lemma coord_mStarThree_one (k s : ℕ) (w : CobarTerm s) :
    coord k s 1 (mStarThree k ⊗ₜ[ZMod 2] w) = 0 := by simp [mStarThree]

private lemma coord_mStarThree_two (k s : ℕ) (w : CobarTerm s) :
    coord k s 2 (mStarThree k ⊗ₜ[ZMod 2] w) = w := by simp [mStarThree]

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

private lemma coord_one_i2Star (k s : ℕ) (z : MCochain k s) :
    coord k s 1 (i2StarCochain k s z) = coord k s 1 z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f w =>
    change coord k s 1 ((f 1 • mStarTwo k) ⊗ₜ[ZMod 2] w) = f 1 • w
    rw [TensorProduct.smul_tmul, coord_mStarTwo_one]
  | add x y ihx ihy => simp [map_add, ihx, ihy]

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

/-! ### Bridging cobar cochains and `CobarCohomology` -/

private lemma cobarDiff_hCocycle (i : ℕ) : cobarDiff 1 (hCocycle i) = 0 := by
  change (((cobarDiff 0 (1 : ZMod 2)) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2) +
    ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo i)) : CobarTerm 2)) = 0
  rw [milnorBarComul_xiOnePowTwo, TensorProduct.tmul_zero, LinearEquiv.map_zero, add_zero]
  change (0 : CobarTerm 1) ⊗ₜ[ZMod 2] xiOnePowTwo i = 0
  exact TensorProduct.zero_tmul _ _

private noncomputable def hCocycleKer (i : ℕ) : LinearMap.ker (cobarDiff 1) :=
  ⟨hCocycle i, cobarDiff_hCocycle i⟩

private lemma toCobarClass_hCocycleKer (i : ℕ) :
    toCobarClass 1 (hCocycleKer i) = hClass i := rfl

private lemma toCobarClass_one_injective : Function.Injective (toCobarClass 1) := by
  intro x y hxy
  have hsub : toCobarClass 1 (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  change Submodule.Quotient.mk (x - y) = 0 at hsub
  rw [Submodule.Quotient.mk_eq_zero] at hsub
  rcases hsub with ⟨a, ha⟩
  have h0 : (cobarDiffToKer 0 a).1 = 0 := rfl
  have hxy0 : (x - y).1 = 0 := by rw [← ha, h0]
  exact sub_eq_zero.mp (Subtype.ext hxy0)

private lemma ker_cobarDiff_one_eq_sum_hCocycle (w : CobarTerm 1) (hw : cobarDiff 1 w = 0) :
    ∃ c : ℕ →₀ ZMod 2, w = c.sum (fun j r => r • hCocycle j) := by
  have hmem : toCobarClass 1 ⟨w, hw⟩ ∈ Submodule.span (ZMod 2) (Set.range hClass) := by
    rw [theorem_2_5_1_part1.2]; trivial
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  rcases hmem with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  let u : LinearMap.ker (cobarDiff 1) := c.sum (fun j r => r • hCocycleKer j)
  have hu : toCobarClass 1 u = toCobarClass 1 ⟨w, hw⟩ := by
    rw [← hc]
    simp only [u, Finsupp.sum, map_sum, map_smul]
    rfl
  have heq : u = ⟨w, hw⟩ := toCobarClass_one_injective hu
  have hval := congrArg Subtype.val heq
  simpa only [u, Finsupp.sum, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, hCocycleKer]
    using hval.symm

private lemma hCocycle_tmul_xiOnePowTwo (i j : ℕ) :
    (hCocycle i ⊗ₜ[ZMod 2] xiOnePowTwo j : CobarTerm 2) = hPairCocycle i j := by
  change (hCocycle i ⊗ₜ[ZMod 2] xiOnePowTwo j : CobarTerm 2) =
    ((1 : ZMod 2) • hCocycle i) ⊗ₜ[ZMod 2] xiOnePowTwo j
  rw [one_smul]

private lemma cobarDiff_hPairCocycle (i j : ℕ) : cobarDiff 2 (hPairCocycle i j) = 0 := by
  rw [← hCocycle_tmul_xiOnePowTwo]
  change ((cobarDiff 1 (hCocycle i)) ⊗ₜ[ZMod 2] xiOnePowTwo j : CobarTerm 3) +
    ((TensorProduct.assoc (ZMod 2) (CobarTerm 1) milnorAugIdeal milnorAugIdeal).symm
      (hCocycle i ⊗ₜ[ZMod 2] milnorBarComul (xiOnePowTwo j)) : CobarTerm 3) = 0
  rw [cobarDiff_hCocycle, milnorBarComul_xiOnePowTwo, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, LinearEquiv.map_zero, add_zero]

private noncomputable def hPairCocycleKer (i j : ℕ) : LinearMap.ker (cobarDiff 2) :=
  ⟨hPairCocycle i j, cobarDiff_hPairCocycle i j⟩

private lemma toCobarClass_hPairCocycleKer (i j : ℕ) :
    toCobarClass 2 (hPairCocycleKer i j) = cobarCup 1 1 (hClass i) (hClass j) := rfl

/-! ### `H²(A)` basis coordinates -/

private abbrev AdmPair : Type := { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≠ p.1 + 1 }

private noncomputable def pairBasis (p : AdmPair) : CobarCohomology 2 :=
  cobarCup 1 1 (hClass p.1.2) (hClass p.1.1)

private noncomputable def pairFinsupp (a b : ℕ) : AdmPair →₀ ZMod 2 :=
  if h : max a b ≠ min a b + 1 then
    Finsupp.single ⟨(min a b, max a b), min_le_max, h⟩ 1
  else
    0

private lemma linearCombination_pairFinsupp (a b : ℕ) :
    Finsupp.linearCombination (ZMod 2) pairBasis (pairFinsupp a b) =
      cobarCup 1 1 (hClass a) (hClass b) := by
  unfold pairFinsupp
  split_ifs with h
  · rw [Finsupp.linearCombination_single, one_smul]
    dsimp only [pairBasis]
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab, cobarCup_h_comm]
    · rw [min_eq_right hba, max_eq_left hba]
  · push_neg at h
    rw [map_zero]
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab] at h
      rw [h, cobarCup_h_comm, cobarCup_h_succ_h]
    · rw [min_eq_right hba, max_eq_left hba] at h
      rw [h, cobarCup_h_succ_h]

private lemma pairFinsupp_apply_eq_zero_of_lt_max {a b : ℕ} {q : AdmPair} (hq : q.1.2 < max a b) :
    pairFinsupp a b q = 0 := by
  unfold pairFinsupp
  split_ifs with h
  · apply Finsupp.single_eq_of_ne
    intro heq
    have h2 : max a b = q.1.2 := congrArg (fun x : AdmPair => x.1.2) heq
    omega
  · rfl

private lemma pairFinsupp_of_adm (p : AdmPair) :
    pairFinsupp p.1.1 p.1.2 = Finsupp.single p 1 := by
  unfold pairFinsupp
  have hmin : min p.1.1 p.1.2 = p.1.1 := min_eq_left p.2.1
  have hmax : max p.1.1 p.1.2 = p.1.2 := max_eq_right p.2.1
  have hne : max p.1.1 p.1.2 ≠ min p.1.1 p.1.2 + 1 := by rw [hmin, hmax]; exact p.2.2
  rw [dif_pos hne]
  congr 1
  apply Subtype.ext
  ext <;> simp [hmin, hmax]

/-! ### Part 1: `Indep1Statement` -/

private theorem indep1 (k : ℕ) (_hk : 2 ≤ k) (hB : Basic k) (r : RepData k) :
    Indep1Statement k r := by
  intro μ ⟨b, hb⟩
  have hμ_inr : μ (Sum.inr ()) = 0 := by
    have h1 := congrArg (coord k 1 1) hb
    rw [coord_one_diff k 0 hB b] at h1
    have hzero : cobarDiff 0 (coord k 0 1 b) = 0 := rfl
    rw [hzero, map_sum, Fintype.sum_sum_type] at h1
    have hj : ∑ i : Fin k, coord k 1 1 (μ (Sum.inl i) • ext1Family k (packData k r) (Sum.inl i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      change coord k 1 1 (μ (Sum.inl i) • (mStarOne k ⊗ₜ[ZMod 2] hCocycle (i : ℕ))) = 0
      rw [map_smul, coord_mStarOne_one, smul_zero]
    rw [hj] at h1
    simp only [zero_add, Fintype.sum_unique] at h1
    change (0 : CobarTerm 1) = coord k 1 1 (μ (Sum.inr ()) • r.p1.pre1) at h1
    rw [map_smul, ← coord_one_i2Star k 1 r.p1.pre1, r.p1.image, coord_mStarTwo_one] at h1
    have hker : μ (Sum.inr ()) • hClass (k - 1) = 0 := by
      have hsub : μ (Sum.inr ()) • hCocycleKer (k - 1) = 0 :=
        Subtype.ext h1.symm
      rw [← toCobarClass_hCocycleKer, ← map_smul, hsub, map_zero]
    have hne : hClass (k - 1) ≠ 0 := theorem_2_5_1_part1.1.ne_zero (k - 1)
    by_contra hne0
    rw [zmod2_eq_one_of_ne_zero hne0, one_smul] at hker
    exact hne hker
  have h0 := congrArg (coord k 1 0) hb
  rw [coord_zero_diff k 0 hB b] at h0
  have hzero0 : cobarDiff 0 (coord k 0 0 b) = 0 := rfl
  rw [hzero0] at h0
  simp only [zero_add] at h0
  have h1_eq : (coord k 0 1 b ⊗ₜ[ZMod 2] xiOnePowTwo k : CobarTerm 1) =
      (coord k 0 1 b) • hCocycle k := by
    change (coord k 0 1 b ⊗ₜ[ZMod 2] xiOnePowTwo k : CobarTerm 1) =
      (coord k 0 1 b) • ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo k)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have h2_eq : (coord k 0 2 b ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1) : CobarTerm 1) =
      (coord k 0 2 b) • hCocycle (k + 1) := by
    change (coord k 0 2 b ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1) : CobarTerm 1) =
      (coord k 0 2 b) • ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1))
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h1_eq, h2_eq, map_sum, Fintype.sum_sum_type] at h0
  simp only [Fintype.sum_unique, map_smul] at h0
  rw [hμ_inr, zero_smul, add_zero] at h0
  have hsum_j : ∀ i : Fin k, coord k 1 0 (ext1Family k (packData k r) (Sum.inl i)) = hCocycle (i : ℕ) := by
    intro i
    exact coord_mStarOne_zero k 1 (hCocycle (i : ℕ))
  simp only [hsum_j] at h0
  let f : ℕ →₀ ZMod 2 :=
    (∑ i : Fin k, Finsupp.single (i : ℕ) (μ (Sum.inl i))) +
    Finsupp.single k (coord k 0 1 b) +
    Finsupp.single (k + 1) (coord k 0 2 b)
  have hf_zero : Finsupp.linearCombination (ZMod 2) hClass f = 0 := by
    simp only [f, map_add, map_sum, Finsupp.linearCombination_single]
    have hker_eq : (∑ i : Fin k, μ (Sum.inl i) • hCocycleKer (i : ℕ)) +
        coord k 0 1 b • hCocycleKer k + coord k 0 2 b • hCocycleKer (k + 1) = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul,
        ZeroMemClass.coe_zero, hCocycleKer]
      rw [add_assoc, ← h0, add_self_zmod2]
    have hcl := congrArg (toCobarClass 1) hker_eq
    simpa only [map_add, map_sum, map_smul, map_zero, toCobarClass_hCocycleKer] using hcl
  have hf : f = 0 := (linearIndependent_iff.mp theorem_2_5_1_part1.1) f hf_zero
  intro idx
  rcases idx with i | u
  · have hfi := congrArg (fun g : ℕ →₀ ZMod 2 => g (i : ℕ)) hf
    simp only [f, Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.zero_apply] at hfi
    have hk_ne : k ≠ (i : ℕ) := by omega
    have hk1_ne : k + 1 ≠ (i : ℕ) := by omega
    rw [Finsupp.single_eq_of_ne hk_ne, Finsupp.single_eq_of_ne hk1_ne, add_zero, add_zero] at hfi
    rw [Finset.sum_eq_single i] at hfi
    · simpa only [Finsupp.single_eq_same] using hfi
    · intro j _ hji
      exact Finsupp.single_eq_of_ne (fun h => hji (Fin.ext h))
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · cases u; exact hμ_inr

/-! ### Part 2: `Indep2Statement` -/

private theorem indep2 (k : ℕ) (hk : 2 ≤ k) (hB : Basic k) (r : RepData k) :
    Indep2Statement k r := by
  intro μ ⟨b, hb⟩
  -- Step 1: Project onto `m₂*` to kill all `inr` coefficients.
  have h1 := congrArg (coord k 2 1) hb
  rw [coord_one_diff k 1 hB b, map_sum, Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
  simp only [Fintype.sum_unique] at h1
  have hj1 : ∑ p : Ext2PairIdx k,
      coord k 2 1 (μ (Sum.inl p) • ext2Family k (packData k r) (Sum.inl p)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    change coord k 2 1 (μ (Sum.inl p) • (mStarOne k ⊗ₜ[ZMod 2] hPairCocycle p.1.1 p.1.2)) = 0
    rw [map_smul, coord_mStarOne_one, smul_zero]
  have hpre2_1 : ∀ i : Ext2PreIdx k,
      coord k 2 1 (μ (Sum.inr (Sum.inl i)) • ext2Family k (packData k r) (Sum.inr (Sum.inl i))) =
        μ (Sum.inr (Sum.inl i)) • hPairCocycle (i : ℕ) (k - 1) := by
    intro i
    change coord k 2 1 (μ (Sum.inr (Sum.inl i)) • r.p2.pre2 i) = _
    rw [map_smul, ← coord_one_i2Star k 2 (r.p2.pre2 i), r.p2.image i, coord_mStarTwo_one]
  have hpre2'_1 :
      coord k 2 1 (μ (Sum.inr (Sum.inr ())) • ext2Family k (packData k r) (Sum.inr (Sum.inr ()))) =
        μ (Sum.inr (Sum.inr ())) • hPairCocycle (k - 2) k := by
    change coord k 2 1 (μ (Sum.inr (Sum.inr ())) • r.p3.pre2') = _
    rw [map_smul, ← coord_one_i2Star k 2 r.p3.pre2', r.p3.image, coord_mStarTwo_one]
  rw [hj1, zero_add, hpre2'_1] at h1
  simp only [hpre2_1] at h1
  -- Pass to `CobarCohomology 2`: LHS is a coboundary, hence zero in cohomology.
  have hcoh1 :
      (∑ i : Ext2PreIdx k, μ (Sum.inr (Sum.inl i)) • cobarCup 1 1 (hClass (i : ℕ)) (hClass (k - 1))) +
        μ (Sum.inr (Sum.inr ())) • cobarCup 1 1 (hClass (k - 2)) (hClass k) = 0 := by
    let rhsKer : LinearMap.ker (cobarDiff 2) :=
      (∑ i : Ext2PreIdx k, μ (Sum.inr (Sum.inl i)) • hPairCocycleKer (i : ℕ) (k - 1)) +
        μ (Sum.inr (Sum.inr ())) • hPairCocycleKer (k - 2) k
    have hrhs_eq : cobarDiffToKer 1 (coord k 1 1 b) = rhsKer := by
      apply Subtype.ext
      simp only [cobarDiffToKer, LinearMap.coe_mk, AddHom.coe_mk, rhsKer,
        Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, hPairCocycleKer]
      exact h1
    have hq : toCobarClass 2 rhsKer = 0 := by
      rw [← hrhs_eq]
      change Submodule.Quotient.mk (cobarDiffToKer 1 (coord k 1 1 b)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨coord k 1 1 b, rfl⟩
    simpa only [rhsKer, map_add, map_sum, map_smul, toCobarClass_hPairCocycleKer] using hq
  let f1 : AdmPair →₀ ZMod 2 :=
    (∑ i : Ext2PreIdx k, μ (Sum.inr (Sum.inl i)) • pairFinsupp (i : ℕ) (k - 1)) +
      μ (Sum.inr (Sum.inr ())) • pairFinsupp (k - 2) k
  have hf1_zero : Finsupp.linearCombination (ZMod 2) pairBasis f1 = 0 := by
    simp only [f1, map_add, map_sum, map_smul, linearCombination_pairFinsupp]
    exact hcoh1
  have hf1 : f1 = 0 := (linearIndependent_iff.mp theorem_2_5_1_part2.2.1) f1 hf1_zero
  have hμ_pre2' : μ (Sum.inr (Sum.inr ())) = 0 := by
    let q' : AdmPair := ⟨(k - 2, k), by omega, by omega⟩
    have hq' := congrArg (fun g : AdmPair →₀ ZMod 2 => g q') hf1
    simp only [f1, Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply,
      Finsupp.zero_apply, smul_eq_mul] at hq'
    have hsum0 : ∑ i : Ext2PreIdx k, μ (Sum.inr (Sum.inl i)) * pairFinsupp (i : ℕ) (k - 1) q' = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hi : (i : ℕ) ≤ k - 1 := by omega
      have hne : (i : ℕ) ≠ k - 2 := i.2
      let qi : AdmPair := ⟨((i : ℕ), k - 1), hi, by omega⟩
      have hp : pairFinsupp (i : ℕ) (k - 1) = Finsupp.single qi 1 := pairFinsupp_of_adm qi
      rw [hp, Finsupp.single_eq_of_ne]
      · simp
      · intro heq
        have h2 : k - 1 = k := congrArg (fun x : AdmPair => x.1.2) heq
        omega
    have hp' : pairFinsupp (k - 2) k = Finsupp.single q' 1 := pairFinsupp_of_adm q'
    rw [hsum0, zero_add, hp', Finsupp.single_eq_same, mul_one] at hq'
    exact hq'
  have hμ_pre2 : ∀ i : Ext2PreIdx k, μ (Sum.inr (Sum.inl i)) = 0 := by
    intro i
    have hi : (i : ℕ) ≤ k - 1 := by omega
    have hne : (i : ℕ) ≠ k - 2 := i.2
    let qi : AdmPair := ⟨((i : ℕ), k - 1), hi, by omega⟩
    have hqi := congrArg (fun g : AdmPair →₀ ZMod 2 => g qi) hf1
    simp only [f1, Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply,
      Finsupp.zero_apply, smul_eq_mul] at hqi
    rw [hμ_pre2', zero_mul, add_zero] at hqi
    rw [Finset.sum_eq_single i] at hqi
    · have hp : pairFinsupp (i : ℕ) (k - 1) = Finsupp.single qi 1 := pairFinsupp_of_adm qi
      rw [hp, Finsupp.single_eq_same, mul_one] at hqi
      exact hqi
    · intro j _ hji
      have hj : (j : ℕ) ≤ k - 1 := by omega
      have hjne : (j : ℕ) ≠ k - 2 := j.2
      let qj : AdmPair := ⟨((j : ℕ), k - 1), hj, by omega⟩
      have hp : pairFinsupp (j : ℕ) (k - 1) = Finsupp.single qj 1 := pairFinsupp_of_adm qj
      rw [hp, Finsupp.single_eq_of_ne]
      · simp
      · intro heq
        have h1eq : (j : ℕ) = (i : ℕ) := congrArg (fun x : AdmPair => x.1.1) heq
        exact hji (Subtype.ext (Fin.ext h1eq))
    · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
  -- Step 2: Now all `inr` terms vanish, so `b₁ = coord 1 b` and `b₂ = coord 2 b` are 1-cocycles.
  have hb_simp : mCobarDiff k 1 b =
      ∑ p : Ext2PairIdx k, μ (Sum.inl p) • (mStarOne k ⊗ₜ[ZMod 2] hPairCocycle p.1.1 p.1.2) := by
    rw [hb, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique]
    have hpre2_zero : ∑ i : Ext2PreIdx k,
        μ (Sum.inr (Sum.inl i)) • ext2Family k (packData k r) (Sum.inr (Sum.inl i)) = 0 := by
      apply Finset.sum_eq_zero; intro i _; rw [hμ_pre2 i, zero_smul]
    rw [hpre2_zero, hμ_pre2', zero_smul, add_zero, add_zero]
    rfl
  have hb1_cocycle : cobarDiff 1 (coord k 1 1 b) = 0 := by
    rw [← coord_one_diff k 1 hB b, hb_simp, map_sum]
    apply Finset.sum_eq_zero; intro p _
    rw [map_smul, coord_mStarOne_one, smul_zero]
  have hb2_cocycle : cobarDiff 1 (coord k 1 2 b) = 0 := by
    rw [← coord_two_diff k 1 hB b, hb_simp, map_sum]
    apply Finset.sum_eq_zero; intro p _
    rw [map_smul, coord_mStarOne_two, smul_zero]
  rcases ker_cobarDiff_one_eq_sum_hCocycle (coord k 1 1 b) hb1_cocycle with ⟨c₁, hc₁⟩
  rcases ker_cobarDiff_one_eq_sum_hCocycle (coord k 1 2 b) hb2_cocycle with ⟨c₂, hc₂⟩
  -- Step 3: Project onto `m₁*` and pass to `H²(A)`.
  have h0 := congrArg (coord k 2 0) hb_simp
  rw [coord_zero_diff k 1 hB b, map_sum] at h0
  simp only [map_smul] at h0
  have h0_rhs : ∑ x : Ext2PairIdx k,
      μ (Sum.inl x) • coord k 2 0 (mStarOne k ⊗ₜ[ZMod 2] hPairCocycle x.1.1 x.1.2) =
      ∑ x : Ext2PairIdx k, μ (Sum.inl x) • hPairCocycle x.1.1 x.1.2 := by
    apply Finset.sum_congr rfl; intro x _
    rw [coord_mStarOne_zero]
  rw [h0_rhs] at h0
  have htmul1 : (coord k 1 1 b ⊗ₜ[ZMod 2] xiOnePowTwo k : CobarTerm 2) =
      c₁.sum (fun j s => s • hPairCocycle j k) := by
    rw [hc₁, Finsupp.sum, TensorProduct.sum_tmul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← TensorProduct.smul_tmul', hCocycle_tmul_xiOnePowTwo]
  have htmul2 : (coord k 1 2 b ⊗ₜ[ZMod 2] xiOnePowTwo (k + 1) : CobarTerm 2) =
      c₂.sum (fun j s => s • hPairCocycle j (k + 1)) := by
    rw [hc₂, Finsupp.sum, TensorProduct.sum_tmul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← TensorProduct.smul_tmul', hCocycle_tmul_xiOnePowTwo]
  rw [htmul1, htmul2] at h0
  have hcoh0 :
      (∑ p : Ext2PairIdx k, μ (Sum.inl p) • cobarCup 1 1 (hClass p.1.1) (hClass p.1.2)) +
      c₁.sum (fun j s => s • cobarCup 1 1 (hClass j) (hClass k)) +
      c₂.sum (fun j s => s • cobarCup 1 1 (hClass j) (hClass (k + 1))) = 0 := by
    let lhsKer : LinearMap.ker (cobarDiff 2) :=
      (∑ p : Ext2PairIdx k, μ (Sum.inl p) • hPairCocycleKer p.1.1 p.1.2) +
      c₁.sum (fun j s => s • hPairCocycleKer j k) +
      c₂.sum (fun j s => s • hPairCocycleKer j (k + 1))
    have hlhs_eq : cobarDiffToKer 1 (coord k 1 0 b) = lhsKer := by
      apply Subtype.ext
      simp only [cobarDiffToKer, LinearMap.coe_mk, AddHom.coe_mk, lhsKer, Finsupp.sum,
        Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, hPairCocycleKer]
      rw [eq_iff_add_eq_zero_zmod2]
      calc cobarDiff 1 (coord k 1 0 b) +
            ((∑ p : Ext2PairIdx k, μ (Sum.inl p) • hPairCocycle p.1.1 p.1.2) +
              (∑ j ∈ c₁.support, c₁ j • hPairCocycle j k) +
              (∑ j ∈ c₂.support, c₂ j • hPairCocycle j (k + 1)))
          = (cobarDiff 1 (coord k 1 0 b) +
              c₁.sum (fun j s => s • hPairCocycle j k) +
              c₂.sum (fun j s => s • hPairCocycle j (k + 1))) +
              (∑ p : Ext2PairIdx k, μ (Sum.inl p) • hPairCocycle p.1.1 p.1.2) := by
              simp only [Finsupp.sum]; abel
        _ = (∑ p : Ext2PairIdx k, μ (Sum.inl p) • hPairCocycle p.1.1 p.1.2) +
              (∑ p : Ext2PairIdx k, μ (Sum.inl p) • hPairCocycle p.1.1 p.1.2) := by rw [h0]
        _ = 0 := add_self_zmod2 _
    have hq : toCobarClass 2 lhsKer = 0 := by
      rw [← hlhs_eq]
      change Submodule.Quotient.mk (cobarDiffToKer 1 (coord k 1 0 b)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨coord k 1 0 b, rfl⟩
    simpa only [lhsKer, Finsupp.sum, map_add, map_sum, map_smul, toCobarClass_hPairCocycleKer] using hq
  let f0 : AdmPair →₀ ZMod 2 :=
    (∑ p : Ext2PairIdx k, μ (Sum.inl p) • pairFinsupp p.1.1 p.1.2) +
    c₁.sum (fun j s => s • pairFinsupp j k) +
    c₂.sum (fun j s => s • pairFinsupp j (k + 1))
  have hf0_zero : Finsupp.linearCombination (ZMod 2) pairBasis f0 = 0 := by
    simp only [f0, Finsupp.sum, map_add, map_sum, map_smul, linearCombination_pairFinsupp]
    exact hcoh0
  have hf0 : f0 = 0 := (linearIndependent_iff.mp theorem_2_5_1_part2.2.1) f0 hf0_zero
  intro idx
  rcases idx with p | (i | u)
  · let qp : AdmPair := ⟨(p.1.1, p.1.2), p.2.1, p.2.2⟩
    have hqp := congrArg (fun g : AdmPair →₀ ZMod 2 => g qp) hf0
    simp only [f0, Finsupp.sum, Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply,
      Finsupp.zero_apply, smul_eq_mul] at hqp
    have hc1_zero : ∑ j ∈ c₁.support, c₁ j * pairFinsupp j k qp = 0 := by
      apply Finset.sum_eq_zero; intro j _
      rw [pairFinsupp_apply_eq_zero_of_lt_max (by dsimp [qp]; have := p.1.2.2; omega), mul_zero]
    have hc2_zero : ∑ j ∈ c₂.support, c₂ j * pairFinsupp j (k + 1) qp = 0 := by
      apply Finset.sum_eq_zero; intro j _
      rw [pairFinsupp_apply_eq_zero_of_lt_max (by dsimp [qp]; have := p.1.2.2; omega), mul_zero]
    rw [hc1_zero, hc2_zero, add_zero, add_zero] at hqp
    rw [Finset.sum_eq_single p] at hqp
    · have hp : pairFinsupp p.1.1 p.1.2 = Finsupp.single qp 1 := pairFinsupp_of_adm qp
      rw [hp, Finsupp.single_eq_same, mul_one] at hqp
      exact hqp
    · intro p' _ hp'p
      let qp' : AdmPair := ⟨(p'.1.1, p'.1.2), p'.2.1, p'.2.2⟩
      have hp' : pairFinsupp p'.1.1 p'.1.2 = Finsupp.single qp' 1 := pairFinsupp_of_adm qp'
      rw [hp', Finsupp.single_eq_of_ne]
      · simp
      · intro heq
        have h1eq : (p'.1.1 : ℕ) = (p.1.1 : ℕ) := congrArg (fun x : AdmPair => x.1.1) heq
        have h2eq : (p'.1.2 : ℕ) = (p.1.2 : ℕ) := congrArg (fun x : AdmPair => x.1.2) heq
        exact hp'p (Subtype.ext (Prod.ext (Fin.ext h1eq) (Fin.ext h2eq)))
    · intro hp_mem; exact absurd (Finset.mem_univ p) hp_mem
  · exact hμ_pre2 i
  · cases u; exact hμ_pre2'

/-- Linear independence of the `Ext¹` and `Ext²` bases modulo coboundaries
(Adams 1960, Theorem 2.6.2, pp. 51–52). -/
theorem indep (k : ℕ) (hk : 2 ≤ k) (hB : Basic k) (_hG : Grading k) (r : RepData k) :
    IndependenceStatement k r :=
  ⟨indep1 k hk hB r, indep2 k hk hB r⟩

end HopfInvariantOne.Impl.Chapter2Ext.Independence
