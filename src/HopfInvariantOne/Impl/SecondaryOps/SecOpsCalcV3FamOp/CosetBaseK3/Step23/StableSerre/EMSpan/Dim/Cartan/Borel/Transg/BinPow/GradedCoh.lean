import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
import HopfInvariantOne.Impl.Cohomology.Main

/-!
# Graded Commutative Monoid Structure & Binary Expansion

Provides:
1. A `CommMonoid` structure on `GradedCoh X := Σ d, SingCohomology X d` via the mod 2 cup product,
   linking `^ e` to `cupPow` and `List.prod` / `Finset.prod` to `cupProdList`.
2. The unique binary expansion bijection `bitSet : ℕ → Finset ℕ`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.BinPow.GradedCoh

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
open HopfInvariantOne.Impl.Cohomology.Main

structure GradedCoh (X : Type) [TopologicalSpace X] where
  deg : ℕ
  val : SingCohomology X deg

lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

lemma cohomologyCast_rfl {X : Type} [TopologicalSpace X] {a : ℕ}
    (x : SingCohomology X a) :
    cohomologyCast (rfl : a = a) x = x := rfl

lemma gradedCoh_eq_iff {X : Type} [TopologicalSpace X]
    {a b : GradedCoh X} :
    a = b ↔ ∃ h : a.deg = b.deg, cohomologyCast h a.val = b.val := by
  cases a with
  | mk da xa =>
    cases b with
    | mk db xb =>
      dsimp only
      constructor
      · intro h; cases h; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; subst h1; simpa [cohomologyCast_rfl] using h2

lemma gradedCoh_val_eq {X : Type} [TopologicalSpace X] {d : ℕ}
    {x y : SingCohomology X d} (h : (⟨d, x⟩ : GradedCoh X) = ⟨d, y⟩) : x = y := by
  rcases gradedCoh_eq_iff.mp h with ⟨_, h'⟩
  simpa [cohomologyCast_rfl] using h'

lemma gradedCoh_cohomologyCast {X : Type} [TopologicalSpace X] {m k : ℕ}
    (h : m = k) (x : SingCohomology X m) :
    (⟨k, cohomologyCast h x⟩ : GradedCoh X) = ⟨m, x⟩ :=
  (gradedCoh_eq_iff.mpr ⟨h, rfl⟩).symm

private noncomputable def gradedOne (X : Type) [TopologicalSpace X] : GradedCoh X :=
  ⟨0, cohomologyOne X⟩

private noncomputable def gradedMul {X : Type} [TopologicalSpace X]
    (a b : GradedCoh X) : GradedCoh X :=
  ⟨a.deg + b.deg, cupProduct a.deg b.deg a.val b.val⟩

private lemma gradedMul_assoc {X : Type} [TopologicalSpace X]
    (a b c : GradedCoh X) :
    gradedMul (gradedMul a b) c = gradedMul a (gradedMul b c) := by
  refine gradedCoh_eq_iff.mpr ⟨Nat.add_assoc a.deg b.deg c.deg, ?_⟩
  dsimp only [gradedMul]
  rw [cupProduct_assoc, cohomologyCast_trans, cohomologyCast_rfl]

private lemma gradedOne_mul {X : Type} [TopologicalSpace X] (a : GradedCoh X) :
    gradedMul (gradedOne X) a = a := by
  refine gradedCoh_eq_iff.mpr ⟨Nat.zero_add a.deg, ?_⟩
  dsimp only [gradedMul, gradedOne]
  rw [(cupProduct_one X a.deg a.val).1, cohomologyCast_trans, cohomologyCast_rfl]

private lemma gradedMul_one {X : Type} [TopologicalSpace X] (a : GradedCoh X) :
    gradedMul a (gradedOne X) = a := by
  refine gradedCoh_eq_iff.mpr ⟨Nat.add_zero a.deg, ?_⟩
  dsimp only [gradedMul, gradedOne]
  rw [(cupProduct_one X a.deg a.val).2]
  rfl

private lemma gradedMul_comm {X : Type} [TopologicalSpace X] (a b : GradedCoh X) :
    gradedMul a b = gradedMul b a := by
  refine gradedCoh_eq_iff.mpr ⟨Nat.add_comm a.deg b.deg, ?_⟩
  dsimp only [gradedMul]
  rw [cupProduct_comm, cohomologyCast_trans, cohomologyCast_rfl]

noncomputable instance instCommMonoidGradedCoh (X : Type) [TopologicalSpace X] :
    CommMonoid (GradedCoh X) where
  one := gradedOne X
  mul := gradedMul
  mul_assoc := gradedMul_assoc
  one_mul := gradedOne_mul
  mul_one := gradedMul_one
  mul_comm := gradedMul_comm

lemma gradedCoh_pow_eq {X : Type} [TopologicalSpace X] {d : ℕ}
    (x : SingCohomology X d) :
    ∀ e : ℕ, (⟨d, x⟩ : GradedCoh X) ^ e = ⟨e * d, cupPow x e⟩
  | 0 => by
    refine gradedCoh_eq_iff.mpr ⟨(Nat.zero_mul d).symm, ?_⟩
    rfl
  | e + 1 => by
    rw [pow_succ, gradedCoh_pow_eq x e]
    refine gradedCoh_eq_iff.mpr ⟨(Nat.succ_mul e d).symm, ?_⟩
    rfl

lemma gradedCoh_list_prod_eq {X : Type} [TopologicalSpace X] :
    ∀ l : List (Σ d : ℕ, SingCohomology X d),
      (l.map (fun p => (⟨p.1, p.2⟩ : GradedCoh X))).prod =
        ⟨(l.map Sigma.fst).sum, cupProdList l⟩
  | [] => rfl
  | ⟨d, x⟩ :: xs => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, cupProdList]
    rw [gradedCoh_list_prod_eq xs]
    rfl

lemma gradedCoh_sort_prod_eq {X : Type} [TopologicalSpace X] {α : Type*}
    (r : α → α → Prop) [DecidableRel r] [IsTrans α r] [IsAntisymm α r] [IsTotal α r]
    (s : Finset α) (f : α → GradedCoh X) :
    ((s.sort r).map f).prod = ∏ x ∈ s, f x := by
  have h : ((s.sort r : List α) : Multiset α) = s.val := Finset.sort_eq r s
  calc ((s.sort r).map f).prod
      = (((s.sort r).map f : List (GradedCoh X)) : Multiset (GradedCoh X)).prod :=
          (Multiset.prod_coe _).symm
    _ = (((s.sort r : List α) : Multiset α).map f).prod := by rw [Multiset.map_coe]
    _ = (s.val.map f).prod := by rw [h]
    _ = ∏ x ∈ s, f x := rfl

/-! ### Binary Expansion Bijection -/

def bitSet : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 =>
    let prev := (bitSet ((n + 1) / 2)).image (· + 1)
    if (n + 1) % 2 = 1 then insert 0 prev else prev

lemma sum_pow_two_bitSet (n : ℕ) : ∑ r ∈ bitSet n, 2 ^ r = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [bitSet]
    | succ m =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have hprev : ∑ r ∈ (bitSet ((m + 1) / 2)).image (· + 1), 2 ^ r = 2 * ((m + 1) / 2) := by
        rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
        calc ∑ r ∈ bitSet ((m + 1) / 2), 2 ^ (r + 1)
            = ∑ r ∈ bitSet ((m + 1) / 2), 2 * 2 ^ r :=
                Finset.sum_congr rfl (fun r _ => by ring)
          _ = 2 * ∑ r ∈ bitSet ((m + 1) / 2), 2 ^ r := (Finset.mul_sum _ _ _).symm
          _ = 2 * ((m + 1) / 2) := by rw [ih _ hlt]
      have h0 : 0 ∉ (bitSet ((m + 1) / 2)).image (· + 1) := by simp
      unfold bitSet
      split_ifs with hmod
      · rw [Finset.sum_insert h0, hprev]; omega
      · rw [hprev]; omega

lemma bitSet_sum_pow_two (S : Finset ℕ) : bitSet (∑ r ∈ S, 2 ^ r) = S := by
  generalize hM : ∑ r ∈ S, 2 ^ r = M
  induction M using Nat.strong_induction_on generalizing S with
  | h M ih =>
    let S' : Finset ℕ := (S.erase 0).image (· - 1)
    have hS'_img : S'.image (· + 1) = S.erase 0 := by
      ext x
      simp only [S', Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨y, ⟨z, ⟨hz0, hzS⟩, rfl⟩, rfl⟩
        exact ⟨by omega, by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hz0)]⟩
      · rintro ⟨hx0, hxS⟩
        exact ⟨x - 1, ⟨x, ⟨hx0, hxS⟩, rfl⟩, Nat.sub_add_cancel (Nat.pos_of_ne_zero hx0)⟩
    have hsum_erase : ∑ r ∈ S.erase 0, 2 ^ r = 2 * ∑ r ∈ S', 2 ^ r := by
      rw [← hS'_img, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
      calc ∑ r ∈ S', 2 ^ (r + 1)
          = ∑ r ∈ S', 2 * 2 ^ r := Finset.sum_congr rfl (fun r _ => by ring)
        _ = 2 * ∑ r ∈ S', 2 ^ r := (Finset.mul_sum _ _ _).symm
    by_cases h0 : 0 ∈ S
    · have hM_eq : M = 1 + 2 * ∑ r ∈ S', 2 ^ r := by
        rw [← hM, ← Finset.add_sum_erase S (fun r => 2 ^ r) h0, hsum_erase]; simp
      cases M with
      | zero => omega
      | succ m =>
        have hmod : (m + 1) % 2 = 1 := by omega
        have hdiv : (m + 1) / 2 = ∑ r ∈ S', 2 ^ r := by omega
        have hlt : (m + 1) / 2 < m + 1 := by omega
        unfold bitSet
        rw [if_pos hmod, ih _ hlt S' hdiv.symm, hS'_img, Finset.insert_erase h0]
    · have herase : S.erase 0 = S := Finset.erase_eq_of_not_mem h0
      have hM_eq : M = 2 * ∑ r ∈ S', 2 ^ r := by
        rw [← hM, ← herase, hsum_erase]
      cases M with
      | zero =>
        have hS'_empty : S' = ∅ := by
          by_contra hne
          obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hpos : 0 < ∑ x ∈ S', 2 ^ x :=
            Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨r, hr, Nat.two_pow_pos r⟩
          omega
        have hS_empty : S = ∅ := by
          rw [← herase, ← hS'_img, hS'_empty]; simp
        simp [bitSet, hS_empty]
      | succ m =>
        have hmod : ¬ (m + 1) % 2 = 1 := by omega
        have hdiv : (m + 1) / 2 = ∑ r ∈ S', 2 ^ r := by omega
        have hlt : (m + 1) / 2 < m + 1 := by omega
        unfold bitSet
        rw [if_neg hmod, ih _ hlt S' hdiv.symm, hS'_img, herase]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.BinPow.GradedCoh
