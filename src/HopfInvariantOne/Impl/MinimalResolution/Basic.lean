import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Basic
import HopfInvariantOne.Specs.Chapter2Ext
import HopfInvariantOne.Impl.SteenrodMilnor.Grading
import HopfInvariantOne.Impl.SteenrodMilnor.AdemDecomposable

/-!
# Expansions of products through powers of two (card `M7`)

This file provides the algebraic engine for Adams (1960), §2.2 and §4.2 (pp. 87–89):
every product `w * Sq^m` with `m ≥ 1` can be rewritten as a finite sum
`∑_r b_r Sq^{2^r}` whose right-hand factors `Sq^{2^r}` satisfy `2^r ≤ m`, with
`b_r ∈ A_{deg w + m - 2^r}`.  This is the "generation of the augmentation ideal"
step (2) of the construction of the cycles `z_{i,j}` of the partial minimal
resolution of `ℤ₂` over the mod 2 Steenrod algebra.

## Main declarations

* `ExpandData n B b`: bookkeeping for a cycle candidate `b : ℕ →₀ A`;
* `expandMod n B`: the submodule of `A` of elements `x` of the form `d1Free b` with
  `ExpandData n B b`;
* `mul_sq_mem_expandMod`: the expansion theorem (`w * Sq^m ∈ expandMod (k+m) B`
  whenever every power of two `≤ m` is `≤ B`);
* `steenrodAugmentation_eq_zero_of_pos`: the augmentation `ε : A → ℤ₂` vanishes on
  every piece `A_n` with `n ≥ 1`.
-/

namespace HopfInvariantOne.Impl.MinimalResolution.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.Chapter2Ext

/-- The mod 2 Steenrod square `Sq^k ∈ A` (local notation avoiding the clash with
Mathlib's `sq : a ^ 2 = a * a`). -/
local notation "Sq" k:max => Specs.SteenrodAlgebra.sq k

/-! ### Bookkeeping for cycle candidates -/

/-- Bookkeeping for a cycle candidate `b : ℕ →₀ A` of internal degree `n`: the
coefficient `b r` lies in the internal degree `n - 2^r` piece whenever `2^r ≤ B`,
and vanishes when `2^r > B`. -/
structure ExpandData (n B : ℕ) (b : ℕ →₀ SteenrodAlgebra) : Prop where
  /-- The coefficient `b r` lies in internal degree `n - 2^r` whenever `2^r ≤ B`. -/
  mem_piece : ∀ r : ℕ, 2 ^ r ≤ B → b r ∈ steenrodDegreePiece (n - 2 ^ r)
  /-- The coefficient `b r` vanishes when `2^r > B`. -/
  vanishing : ∀ r : ℕ, B < 2 ^ r → b r = 0

/-- `d1Free` applied to a single coefficient: `d1Free (single r y) = y * Sq^{2^r}`. -/
theorem d1Free_single (r : ℕ) (y : SteenrodAlgebra) :
    d1Free (Finsupp.single r y) = y * Sq (2 ^ r) := by
  simp [d1Free, Finsupp.lsum_single]

/-- The submodule of `A` consisting of the elements `x` of the form `x = d1Free b`
for a cycle candidate `b : ℕ →₀ A` with `ExpandData n B b`, i.e. of the elements
`x = ∑_r b_r Sq^{2^r}` with `b_r ∈ A_{n - 2^r}` for `2^r ≤ B` and `b_r = 0`
for `2^r > B`. -/
noncomputable def expandMod (n B : ℕ) : Submodule (ZMod 2) SteenrodAlgebra where
  carrier := { x | ∃ b : ℕ →₀ SteenrodAlgebra, ExpandData n B b ∧ d1Free b = x }
  add_mem' := by
    intro x y hx hy
    obtain ⟨b, hb, rfl⟩ := hx
    obtain ⟨c, hc, rfl⟩ := hy
    refine ⟨b + c, ⟨fun r hr => Submodule.add_mem _ (hb.1 r hr) (hc.1 r hr), ?_⟩,
      map_add d1Free b c⟩
    intro r hr
    simp [Finsupp.add_apply, hb.2 r hr, hc.2 r hr]
  zero_mem' := ⟨0, ⟨fun _ _ => Submodule.zero_mem _, fun _ _ => rfl⟩, map_zero d1Free⟩
  smul_mem' := by
    intro μ x hx
    obtain ⟨b, hb, rfl⟩ := hx
    refine ⟨μ • b, ⟨fun r hr => Submodule.smul_mem _ μ (hb.1 r hr), ?_⟩,
      map_smul d1Free μ b⟩
    intro r hr
    simp [Finsupp.smul_apply, hb.2 r hr]

theorem single_apply_self (j : ℕ) (y : SteenrodAlgebra) : (Finsupp.single j y) j = y := by
  simp

theorem single_apply_ne {j r : ℕ} (h : j ≠ r) (y : SteenrodAlgebra) :
    (Finsupp.single j y) r = 0 := by
  rw [Finsupp.single_apply]
  split_ifs with h2
  · exfalso; omega
  · rfl

theorem mem_expandMod_iff {n B : ℕ} {x : SteenrodAlgebra} :
    x ∈ expandMod n B ↔ ∃ b : ℕ →₀ SteenrodAlgebra, ExpandData n B b ∧ d1Free b = x :=
  Iff.rfl

/-- A single term `y * Sq^{2^r}` with `y ∈ A_{n - 2^r}` and `2^r ≤ B` lies in `expandMod n B`. -/
theorem mul_sq_pow_mem_expandMod {n B r : ℕ} (hrB : 2 ^ r ≤ B)
    {y : SteenrodAlgebra} (hy : y ∈ steenrodDegreePiece (n - 2 ^ r)) :
    y * Sq (2 ^ r) ∈ expandMod n B := by
  refine ⟨Finsupp.single r y, ⟨?_, ?_⟩, d1Free_single r y⟩
  · intro r' hr'
    by_cases h : r = r'
    · subst h; simpa using hy
    · simp [Finsupp.single_apply, h]
  · intro r' hr'
    by_cases h : r = r'
    · subst h; exact absurd (lt_of_le_of_lt hrB hr') (Nat.lt_irrefl _)
    · simp [Finsupp.single_apply, h]

/-! ### The expansion theorem -/

/-- **Expansion theorem** (generation of the augmentation ideal in each internal degree,
Adams 1960, §2.2 and §4.2).  If `m ≥ 1` and every power of two `2^r ≤ m` satisfies
`2^r ≤ B`, then for every `w ∈ A_k` the product `w * Sq^m` lies in `expandMod (k + m) B`,
i.e. it can be written as `∑_r b_r Sq^{2^r}` with `2^r ≤ B` and `b_r ∈ A_{k + m - 2^r}`.

The proof is by strong induction on `m`: if `m` is a power of two there is nothing to
do, and otherwise `Sq^m` is decomposable (Adams 1960, §1.2), so `Sq^m = ∑ y_i Sq^{b_i}`
with `1 ≤ b_i < m`, and the induction hypothesis applies to the products
`(w y_i) Sq^{b_i}`. -/
theorem mul_sq_mem_expandMod : ∀ (m k B : ℕ), 1 ≤ m → (∀ r : ℕ, 2 ^ r ≤ m → 2 ^ r ≤ B) →
    ∀ w : SteenrodAlgebra, w ∈ steenrodDegreePiece k →
      w * Sq m ∈ expandMod (k + m) B := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro k B hm hB w hw
    by_cases hpow : ∃ r : ℕ, m = 2 ^ r
    · obtain ⟨r, rfl⟩ := hpow
      have hkr : k + 2 ^ r - 2 ^ r = k := by omega
      have hy : w ∈ steenrodDegreePiece (k + 2 ^ r - 2 ^ r) := by rw [hkr]; exact hw
      simpa [hkr] using mul_sq_pow_mem_expandMod (n := k + 2 ^ r) (B := B) (r := r)
        (hB r le_rfl) hy
    · push_neg at hpow
      have hdecomp :=
        HopfInvariantOne.Impl.SteenrodMilnor.AdemDecomposable.sq_mem_decomposable_of_not_pow_two
          m hm hpow
      have hle : steenrodDecomposable m ≤
          Submodule.comap (LinearMap.mulLeft (ZMod 2) w) (expandMod (k + m) B) := by
        rw [steenrodDecomposable, Submodule.span_le]
        rintro x ⟨a, b, ha, hb, hab, y, hy, rfl⟩
        show w * (y * Sq b) ∈ expandMod (k + m) B
        rw [← mul_assoc]
        have hwy : w * y ∈ steenrodDegreePiece (k + a) :=
          HopfInvariantOne.Impl.SteenrodMilnor.Grading.steenrodDegreePiece_mul_mem k a hw hy
        have hrec := ih b (by omega) (k + a) B hb
          (fun r hr => hB r (le_trans hr (by omega))) (w * y) hwy
        rwa [show k + a + b = k + m from by omega] at hrec
      exact hle hdecomp

/-! ### The augmentation vanishes in positive degrees -/

private lemma list_sum_eq_zero_of_all_zero {I : List ℕ} (h : ∀ m ∈ I, m = 0) : I.sum = 0 := by
  induction I with
  | nil => rfl
  | cons m I ih =>
    have hm : m = 0 := h m (List.mem_cons_self m I)
    have hI : ∀ x ∈ I, x = 0 := fun x hx => h x (List.mem_cons_of_mem m hx)
    simp [hm, ih hI]

private lemma exists_pos_of_sum_pos {I : List ℕ} (h : 0 < I.sum) : ∃ m ∈ I, 0 < m := by
  by_contra hcon
  push_neg at hcon
  exact absurd (list_sum_eq_zero_of_all_zero fun m hm => Nat.eq_zero_of_le_zero (hcon m hm))
    (Nat.pos_iff_ne_zero.mp h)

private lemma sqMonomial_cons (m : ℕ) (I : List ℕ) :
    sqMonomial (m :: I) = Sq m * sqMonomial I := by
  simp [sqMonomial, List.prod_cons]

private lemma steenrodAugmentation_sqMonomial {I : List ℕ} (hI : ∃ m ∈ I, 0 < m) :
    steenrodAugmentation (sqMonomial I) = 0 := by
  induction I with
  | nil => obtain ⟨m, hm, _⟩ := hI; cases hm
  | cons m I ih =>
    by_cases hm : 0 < m
    · rw [sqMonomial_cons, map_mul]
      simp [steenrodAugmentation_sq, Nat.ne_of_gt hm]
    · have hI' : ∃ m' ∈ I, 0 < m' := by
        obtain ⟨m', hm'm, hm'pos⟩ := hI
        refine ⟨m', ?_, hm'pos⟩
        rcases List.mem_cons.1 hm'm with h | h
        · exact absurd (h ▸ hm'pos) hm
        · exact h
      rw [sqMonomial_cons, map_mul, ih hI', mul_zero]

/-- The augmentation `ε : A → ℤ₂` vanishes on every piece `A_n` with `n ≥ 1`
(Adams 1960, §1.2, p. 21). -/
theorem steenrodAugmentation_eq_zero_of_pos {n : ℕ} (hn : 0 < n) {x : SteenrodAlgebra}
    (hx : x ∈ steenrodDegreePiece n) : steenrodAugmentation x = 0 := by
  have hle : steenrodDegreePiece n ≤ LinearMap.ker steenrodAugmentation.toLinearMap := by
    rw [steenrodDegreePiece, Submodule.span_le]
    rintro x ⟨I, hIsum, rfl⟩
    rw [← hIsum] at hn
    exact steenrodAugmentation_sqMonomial (exists_pos_of_sum_pos hn)
  exact hle hx

end HopfInvariantOne.Impl.MinimalResolution.Basic
