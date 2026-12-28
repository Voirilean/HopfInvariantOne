import HopfInvariantOne.Specs.CartanWordChains

/-!
# Join boundary formula for the disjoint-union convolution of `F₂`-chains

This module proves `HopfInvariantOne.Specs.CartanWordChains.JoinBoundaryStatement`,
the chain-level join boundary formula

`∂(p ∗ q) = ∂p ∗ q + p ∗ ∂q + ε(p)·q + p·ε(q)`

over `F₂` for normalized chains `p`, `q` on the full `(M-1)`-simplex
(`p ∅ = q ∅ = 0`), where

* `(p ∗ q)(U) = ∑_{A ⊆ U} p A * q (U \ A)` is the disjoint-union convolution
  (`conv`, the simplicial join of McClure–Smith),
* `(∂c)(U) = ∑_{x ∉ U} c (U ∪ {x})` for `U ≠ ∅` and `(∂c)(∅) = 0` (`bdry`),
* `ε(c) = ∑_x c {x}` is the augmentation (`aug`).

This is the join boundary formula `∂(a ∗ b) = ∂a ∗ b + a ∗ ∂b + ε(a) b + a ε(b)` of
Brumfiel–Medina-Mardones–Morgan (`arXiv:2006.09354`, §1.1.5), the chain-level input to
McClure–Smith (`arXiv:math/0106024`, Proposition 2.18).

## Proof outline

The reduced boundary `bdry` is the unreduced boundary `rawBdry c U = ∑_{x ∉ U} c (U ∪ {x})`
with its value at `U = ∅` (which equals `aug c`) replaced by `0`
(`bdry_eq_rawBdry_add`). The unreduced boundary is a derivation for the join
(`rawBdry_conv`), because a pair of disjoint simplices `(A, B)` has
`∂(A ∗ B) = ∂A ∗ B + A ∗ ∂B`. In the expansion, the pairs `(A, B)` whose intersection has
size one are produced twice and cancel modulo `2` (`hF` in `rawBdry_conv`); the terms
`ε(p)·q` and `p·ε(q)` compensate for the removed empty-simplex values (`conv_bdry_left`,
`conv_bdry_right`). Normality of `p` and `q` kills the remaining `U = ∅` component.
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary

open HopfInvariantOne.Specs.CartanWordChains
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

/-! ### Elementary arithmetic and finset lemmas -/

private lemma add_self_eq_zero_zmod2 (a : ZMod 2) : a + a = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc a + a = (2 : ZMod 2) * a := by ring
    _ = 0 := by rw [h2, zero_mul]

private lemma finset_insert_sdiff {α : Type*} [DecidableEq α] {U A : Finset α} {x : α}
    (hx : x ∉ U) (hA : A ⊆ U) : insert x U \ A = insert x (U \ A) := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_insert]
  constructor
  · rintro ⟨hy | hy, hyA⟩
    · exact Or.inl hy
    · exact Or.inr ⟨hy, hyA⟩
  · rintro (rfl | ⟨hyU, hyA⟩)
    · exact ⟨Or.inl rfl, fun h => hx (hA h)⟩
    · exact ⟨Or.inr hyU, hyA⟩

private lemma finset_insert_sdiff_insert {α : Type*} [DecidableEq α] {U A : Finset α} {x : α}
    (hx : x ∉ U) : insert x U \ insert x A = U \ A := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_insert]
  constructor
  · rintro ⟨hy, hnot⟩
    rcases hy with rfl | hyU
    · exact absurd (Or.inl rfl) hnot
    · exact ⟨hyU, fun hyA => hnot (Or.inr hyA)⟩
  · rintro ⟨hyU, hyA⟩
    refine ⟨Or.inr hyU, ?_⟩
    rintro (rfl | h)
    · exact hx hyU
    · exact hyA h

private lemma finset_sdiff_sdiff {α : Type*} [DecidableEq α] {U A : Finset α} (hA : A ⊆ U) :
    U \ (U \ A) = A := by
  ext y
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨hyU, h⟩
    by_contra hyA
    exact h ⟨hyU, hyA⟩
  · intro hyA
    exact ⟨hA hyA, fun h => h.2 hyA⟩

private lemma finset_insert_sdiff_erase {α : Type*} [DecidableEq α] {U A : Finset α} {y : α}
    (hyU : y ∈ U) (hyA : y ∈ A) : insert y (U \ A) = U \ A.erase y := by
  ext z
  simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨hzU, hzA⟩)
    · exact ⟨hyU, fun h => h.1 rfl⟩
    · exact ⟨hzU, fun h => hzA h.2⟩
  · rintro ⟨hzU, hnot⟩
    by_cases hzy : z = y
    · exact Or.inl hzy
    · exact Or.inr ⟨hzU, fun hzA => hnot ⟨hzy, hzA⟩⟩

private lemma finset_mem_erase_powerset {α : Type*} [DecidableEq α] {U A : Finset α} {y : α} :
    A ∈ (U.erase y).powerset ↔ A ∈ U.powerset ∧ y ∉ A := by
  simp only [Finset.mem_powerset]
  constructor
  · intro hA
    refine ⟨fun z hz => Finset.mem_of_mem_erase (hA hz), fun hyA => ?_⟩
    exact (Finset.mem_erase.mp (hA hyA)).1 rfl
  · rintro ⟨hAU, hyA⟩ z hz
    exact Finset.mem_erase.mpr ⟨fun h => hyA (h ▸ hz), hAU hz⟩

/-- Splitting a sum over the complement of `A` when `A ⊆ U`. -/
private lemma sum_notMem_split {α : Type*} [Fintype α] [DecidableEq α] {R : Type*}
    [AddCommMonoid R] {A U : Finset α} (hAU : A ⊆ U) (f : α → R) :
    ∑ y : α, (if y ∈ A then (0 : R) else f y)
      = ∑ x : α, (if x ∈ U then (0 : R) else f x) + ∑ y ∈ U \ A, f y := by
  have hsplit : (∑ y ∈ U \ A, f y) = ∑ y : α, (if y ∈ U \ A then f y else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro y _
  by_cases hyA : y ∈ A
  · have hyU : y ∈ U := hAU hyA
    have h1 : y ∉ U \ A := fun h => (Finset.mem_sdiff.mp h).2 hyA
    simp [hyA, hyU, h1]
  · by_cases hyU : y ∈ U
    · have h1 : y ∈ U \ A := Finset.mem_sdiff.mpr ⟨hyU, hyA⟩
      simp [hyA, hyU, h1]
    · have h1 : y ∉ U \ A := fun h => hyU ((Finset.mem_sdiff.mp h).1)
      simp [hyA, hyU, h1]

/-- `U \ A = ∅` forces `A = U` for `A ⊆ U`. -/
private lemma sdiff_empty_imp_eq {α : Type*} [DecidableEq α] {U A : Finset α} (hA : A ⊆ U)
    (h : U \ A = ∅) : A = U := by
  rw [Finset.sdiff_eq_empty_iff_subset] at h
  exact Finset.Subset.antisymm hA h


/-! ### The unreduced boundary and its Leibniz rule -/

/-- Unreduced boundary operator: `(∂c)(U) = ∑_{x ∉ U} c (insert x U)` for every `U`,
including `U = ∅` (where it computes the augmentation `aug c`). -/
def rawBdry {M : ℕ} (c : Chain M) : Chain M :=
  fun U => ∑ x : Fin M, if x ∈ U then 0 else c (insert x U)

lemma rawBdry_empty {M : ℕ} (c : Chain M) : rawBdry c ∅ = aug c := by
  simp [rawBdry, aug]

lemma bdry_eq_rawBdry_add {M : ℕ} (c : Chain M) (U : Finset (Fin M)) :
    bdry c U = rawBdry c U + (if U = ∅ then aug c else 0) := by
  by_cases hU : U = ∅
  · subst hU
    have h2 : rawBdry c ∅ = aug c := rawBdry_empty c
    have h1 : bdry c ∅ = 0 := by simp [bdry]
    rw [h1, h2, if_pos rfl]
    exact (add_self_eq_zero_zmod2 (aug c)).symm
  · have h1 : bdry c U = rawBdry c U := by simp [bdry, rawBdry, hU]
    rw [h1, if_neg hU, add_zero]

lemma conv_bdry_left {M : ℕ} (p q : Chain M) (U : Finset (Fin M)) :
    conv (bdry p) q U = conv (rawBdry p) q U + aug p * q U := by
  have h1 : conv (bdry p) q U = ∑ A ∈ U.powerset, bdry p A * q (U \ A) := by rw [conv]
  have h2 : conv (rawBdry p) q U = ∑ A ∈ U.powerset, rawBdry p A * q (U \ A) := by rw [conv]
  rw [h1, h2]
  have hsplit : ∑ A ∈ U.powerset, bdry p A * q (U \ A)
      = ∑ A ∈ U.powerset,
          (rawBdry p A * q (U \ A) + (if A = ∅ then aug p else 0) * q (U \ A)) := by
    refine Finset.sum_congr rfl ?_
    intro A _
    rw [bdry_eq_rawBdry_add, add_mul]
  rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro b _ hb
    rw [if_neg hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset U)) h

lemma conv_bdry_right {M : ℕ} (p q : Chain M) (U : Finset (Fin M)) :
    conv p (bdry q) U = conv p (rawBdry q) U + p U * aug q := by
  have h1 : conv p (bdry q) U = ∑ A ∈ U.powerset, p A * bdry q (U \ A) := by rw [conv]
  have h2 : conv p (rawBdry q) U = ∑ A ∈ U.powerset, p A * rawBdry q (U \ A) := by rw [conv]
  rw [h1, h2]
  have hsplit : ∑ A ∈ U.powerset, p A * bdry q (U \ A)
      = ∑ A ∈ U.powerset,
          (p A * rawBdry q (U \ A) + p A * (if U \ A = ∅ then aug q else 0)) := by
    refine Finset.sum_congr rfl ?_
    intro A _
    rw [bdry_eq_rawBdry_add, mul_add]
  rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single U]
  · rw [Finset.sdiff_self]
    simp
  · intro b hb hbne
    have hbU : b ⊆ U := Finset.mem_powerset.mp hb
    have hne : U \ b ≠ ∅ := fun h => hbne (sdiff_empty_imp_eq hbU h)
    rw [if_neg hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl U)) h


private lemma finset_sum_mul {ι R : Type*} [NonUnitalNonAssocSemiring R] (s : Finset ι)
    (f : ι → R) (a : R) : (∑ x ∈ s, f x) * a = ∑ x ∈ s, f x * a := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro x s hx ih
    rw [Finset.sum_insert hx, Finset.sum_insert hx, add_mul, ih]

private lemma finset_mul_sum {ι R : Type*} [NonUnitalNonAssocSemiring R] (s : Finset ι)
    (f : ι → R) (a : R) : a * (∑ x ∈ s, f x) = ∑ x ∈ s, a * f x := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro x s hx ih
    rw [Finset.sum_insert hx, Finset.sum_insert hx, mul_add, ih]

lemma rawBdry_conv_step {M : ℕ} (p q : Chain M) (U : Finset (Fin M)) (x : Fin M) (hx : x ∉ U) :
    conv p q (insert x U)
      = (∑ A ∈ U.powerset, p A * q (insert x (U \ A)))
        + (∑ A ∈ U.powerset, p (insert x A) * q (U \ A)) := by
  have h1 : conv p q (insert x U) = ∑ A ∈ (insert x U).powerset, p A * q (insert x U \ A) := by
    rw [conv]
  rw [h1, Finset.sum_powerset_insert hx]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro A hA
    rw [finset_insert_sdiff hx (Finset.mem_powerset.mp hA)]
  · refine Finset.sum_congr rfl ?_
    intro A _
    rw [finset_insert_sdiff_insert hx]

/-- Leibniz rule for the unreduced boundary: `∂(p ∗ q) = ∂p ∗ q + p ∗ ∂q`. -/
lemma rawBdry_conv {M : ℕ} (p q : Chain M) :
    rawBdry (conv p q) = conv (rawBdry p) q + conv p (rawBdry q) := by
  funext U
  have hL : rawBdry (conv p q) U
      = (∑ x : Fin M, (if x ∈ U then (0 : ZMod 2)
            else ∑ A ∈ U.powerset, p A * q (insert x (U \ A))))
        + (∑ x : Fin M, (if x ∈ U then (0 : ZMod 2)
            else ∑ A ∈ U.powerset, p (insert x A) * q (U \ A))) := by
    have h0 : rawBdry (conv p q) U
        = ∑ x : Fin M, (if x ∈ U then (0 : ZMod 2) else conv p q (insert x U)) := by
      rw [rawBdry]
    rw [h0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro x _
    by_cases hx : x ∈ U
    · simp [hx]
    · rw [if_neg hx, if_neg hx, if_neg hx]
      exact rawBdry_conv_step p q U x hx
  have hR1 : conv (rawBdry p) q U
      = (∑ x : Fin M, (if x ∈ U then (0 : ZMod 2)
            else ∑ A ∈ U.powerset, p (insert x A) * q (U \ A)))
        + (∑ A ∈ U.powerset, ∑ y ∈ U \ A, p (insert y A) * q (U \ A)) := by
    have h0 : conv (rawBdry p) q U = ∑ A ∈ U.powerset, rawBdry p A * q (U \ A) := by
      rw [conv]
    have hstep : ∀ A ∈ U.powerset, rawBdry p A * q (U \ A)
        = ((∑ x : Fin M, (if x ∈ U then (0 : ZMod 2) else p (insert x A)))
            + ∑ y ∈ U \ A, p (insert y A)) * q (U \ A) := by
      intro A hA
      rw [rawBdry, sum_notMem_split (Finset.mem_powerset.mp hA) (fun y => p (insert y A))]
    have hsplit : ∑ A ∈ U.powerset, rawBdry p A * q (U \ A)
        = (∑ A ∈ U.powerset, (∑ x : Fin M, (if x ∈ U then (0 : ZMod 2) else p (insert x A)))
              * q (U \ A))
          + (∑ A ∈ U.powerset, (∑ y ∈ U \ A, p (insert y A)) * q (U \ A)) := by
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro A _
      rw [add_mul]
    rw [h0, hsplit]
    congr 1
    · have hA : ∑ A ∈ U.powerset, (∑ x : Fin M, (if x ∈ U then (0 : ZMod 2) else p (insert x A)))
              * q (U \ A)
          = ∑ A ∈ U.powerset, ∑ x : Fin M,
              (if x ∈ U then (0 : ZMod 2) else p (insert x A) * q (U \ A)) := by
        refine Finset.sum_congr rfl ?_
        intro A _
        rw [finset_sum_mul]
        refine Finset.sum_congr rfl ?_
        intro x _
        by_cases hx : x ∈ U <;> simp [hx]
      rw [hA, Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro x _
      by_cases hx : x ∈ U <;> simp [hx]
    · refine Finset.sum_congr rfl ?_
      intro A _
      rw [finset_sum_mul]
  have hR2 : conv p (rawBdry q) U
      = (∑ x : Fin M, (if x ∈ U then (0 : ZMod 2)
            else ∑ A ∈ U.powerset, p A * q (insert x (U \ A))))
        + (∑ A ∈ U.powerset, ∑ y ∈ A, p A * q (insert y (U \ A))) := by
    have h0 : conv p (rawBdry q) U = ∑ A ∈ U.powerset, p A * rawBdry q (U \ A) := by
      rw [conv]
    have hstep : ∀ A ∈ U.powerset, p A * rawBdry q (U \ A)
        = p A * ((∑ x : Fin M, (if x ∈ U then (0 : ZMod 2) else q (insert x (U \ A))))
            + ∑ y ∈ A, q (insert y (U \ A))) := by
      intro A hA
      have hAU : A ⊆ U := Finset.mem_powerset.mp hA
      rw [rawBdry, sum_notMem_split (A := U \ A) (U := U) Finset.sdiff_subset
        (fun y => q (insert y (U \ A))), finset_sdiff_sdiff hAU]
    have hsplit : ∑ A ∈ U.powerset, p A * rawBdry q (U \ A)
        = (∑ A ∈ U.powerset, p A * ∑ x : Fin M, (if x ∈ U then (0 : ZMod 2)
              else q (insert x (U \ A))))
          + (∑ A ∈ U.powerset, p A * ∑ y ∈ A, q (insert y (U \ A))) := by
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro A _
      rw [mul_add]
    rw [h0, hsplit]
    congr 1
    · have hA : ∑ A ∈ U.powerset, p A * ∑ x : Fin M, (if x ∈ U then (0 : ZMod 2)
              else q (insert x (U \ A)))
          = ∑ A ∈ U.powerset, ∑ x : Fin M,
              (if x ∈ U then (0 : ZMod 2) else p A * q (insert x (U \ A))) := by
        refine Finset.sum_congr rfl ?_
        intro A _
        rw [finset_mul_sum]
        refine Finset.sum_congr rfl ?_
        intro x _
        by_cases hx : x ∈ U <;> simp [hx]
      rw [hA, Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro x _
      by_cases hx : x ∈ U <;> simp [hx]
    · refine Finset.sum_congr rfl ?_
      intro A _
      rw [finset_mul_sum]
  have hF : (∑ A ∈ U.powerset, ∑ y ∈ U \ A, p (insert y A) * q (U \ A))
      = ∑ A ∈ U.powerset, ∑ y ∈ A, p A * q (insert y (U \ A)) := by
    have e1 : (∑ A ∈ U.powerset, ∑ y ∈ U \ A, p (insert y A) * q (U \ A))
        = ∑ y ∈ U, ∑ A ∈ (U.erase y).powerset, p (insert y A) * q (U \ A) := by
      rw [Finset.sum_comm' (s := U.powerset) (t := fun A => U \ A) (t' := U)
        (s' := fun y => (U.erase y).powerset) ?_]
      intro A y
      rw [finset_mem_erase_powerset, Finset.mem_sdiff]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, h3⟩
    have e2 : (∑ A ∈ U.powerset, ∑ y ∈ A, p A * q (insert y (U \ A)))
        = ∑ y ∈ U, ∑ A ∈ (U.erase y).powerset, p (insert y A) * q (U \ A) := by
      rw [Finset.sum_comm' (s := U.powerset) (t := fun A => A) (t' := U)
        (s' := fun y => U.powerset.filter (fun A => y ∈ A)) ?_]
      · refine Finset.sum_congr rfl ?_
        intro y hyU
        refine Finset.sum_nbij (fun A => A.erase y) ?_ ?_ ?_ ?_
        · intro A hA
          simp only [Finset.mem_filter, Finset.mem_powerset] at hA
          rw [finset_mem_erase_powerset, Finset.mem_powerset]
          refine ⟨fun z hz => hA.1 (Finset.mem_of_mem_erase hz), fun h => ?_⟩
          exact (Finset.mem_erase.mp h).1 rfl
        · intro A₁ hA₁ A₂ hA₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hA₁ hA₂
          have heq' : A₁.erase y = A₂.erase y := heq
          rw [← Finset.insert_erase hA₁.2, ← Finset.insert_erase hA₂.2, heq']
        · intro C hC
          simp only [Finset.mem_coe] at hC
          rw [finset_mem_erase_powerset] at hC
          rw [Set.mem_image]
          refine ⟨insert y C, ?_, Finset.erase_insert hC.2⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨fun z hz => ?_, Finset.mem_insert_self y C⟩
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hyU
          · exact Finset.mem_powerset.mp hC.1 hz
        · intro A hA
          simp only [Finset.mem_coe, Finset.mem_filter] at hA
          dsimp only
          have herase : (insert y (A.erase y)).erase y = A.erase y := by
            rw [Finset.erase_insert]
            simp
          rw [← Finset.insert_erase hA.2,
            finset_insert_sdiff_erase (A := insert y (A.erase y)) hyU (Finset.mem_insert_self y _),
            herase]
      · intro A y
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_sdiff]
        constructor
        · rintro ⟨hAU, hyA⟩; exact ⟨⟨hAU, hyA⟩, hAU hyA⟩
        · rintro ⟨⟨hAU, hyA⟩, _⟩; exact ⟨hAU, hyA⟩
    rw [e1, e2]
  simp only [Pi.add_apply]
  rw [hL, hR1, hR2, hF]
  have hkey : ((∑ x : Fin M, (if x ∈ U then (0 : ZMod 2)
          else ∑ A ∈ U.powerset, p (insert x A) * q (U \ A)))
        + (∑ A ∈ U.powerset, ∑ y ∈ A, p A * q (insert y (U \ A))))
      + ((∑ x : Fin M, (if x ∈ U then (0 : ZMod 2)
          else ∑ A ∈ U.powerset, p A * q (insert x (U \ A))))
        + (∑ A ∈ U.powerset, ∑ y ∈ A, p A * q (insert y (U \ A))))
      = (∑ x : Fin M, (if x ∈ U then (0 : ZMod 2)
          else ∑ A ∈ U.powerset, p A * q (insert x (U \ A))))
        + (∑ x : Fin M, (if x ∈ U then (0 : ZMod 2)
          else ∑ A ∈ U.powerset, p (insert x A) * q (U \ A))) := by
    set F2 := ∑ A ∈ U.powerset, ∑ y ∈ A, p A * q (insert y (U \ A)) with hF2
    set P1 := ∑ x : Fin M, (if x ∈ U then (0 : ZMod 2)
          else ∑ A ∈ U.powerset, p A * q (insert x (U \ A))) with hP1
    set P2 := ∑ x : Fin M, (if x ∈ U then (0 : ZMod 2)
          else ∑ A ∈ U.powerset, p (insert x A) * q (U \ A)) with hP2
    have h1 : F2 + F2 = 0 := add_self_eq_zero_zmod2 F2
    calc (P2 + F2) + (P1 + F2) = P1 + P2 + (F2 + F2) := by ring
      _ = P1 + P2 := by rw [h1, add_zero]
  exact hkey.symm

/-- **Join boundary formula**: `∂(p ∗ q) = ∂p ∗ q + p ∗ ∂q + ε(p)·q + p·ε(q)` over `F₂`. -/
theorem join_boundary : JoinBoundaryStatement := by
  intro M p q hp hq
  funext U
  by_cases hU : U = ∅
  · subst hU
    have hb : bdry (conv p q) ∅ = 0 := by simp [bdry]
    have hbp : bdry p ∅ = 0 := by simp [bdry]
    have hbq : bdry q ∅ = 0 := by simp [bdry]
    have h1 : conv (bdry p) q ∅ = 0 := by
      have hc : conv (bdry p) q ∅
          = ∑ A ∈ (∅ : Finset (Fin M)).powerset, bdry p A * q (∅ \ A) := by rw [conv]
      rw [hc, Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_empty, hbp, zero_mul]
    have h2 : conv p (bdry q) ∅ = 0 := by
      have hc : conv p (bdry q) ∅
          = ∑ A ∈ (∅ : Finset (Fin M)).powerset, p A * bdry q (∅ \ A) := by rw [conv]
      rw [hc, Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_empty, hbq, mul_zero]
    have hp' : p ∅ = 0 := hp
    have hq' : q ∅ = 0 := hq
    simp only [Pi.add_apply]
    rw [hb, h1, h2, hq', hp']
    ring
  · have hbd : bdry (conv p q) U = rawBdry (conv p q) U := by
      rw [bdry_eq_rawBdry_add, if_neg hU, add_zero]
    simp only [Pi.add_apply]
    rw [hbd, rawBdry_conv, conv_bdry_left p q U, conv_bdry_right p q U]
    have h1 : aug p * q U + aug p * q U = 0 := add_self_eq_zero_zmod2 _
    have h2 : p U * aug q + p U * aug q = 0 := add_self_eq_zero_zmod2 _
    set P1 := conv (rawBdry p) q U with hP1
    set P2 := conv p (rawBdry q) U with hP2
    calc P1 + P2
        = (P1 + P2) + (aug p * q U + aug p * q U) + (p U * aug q + p U * aug q) := by
          rw [h1, h2]; ring
      _ = (P1 + aug p * q U) + (P2 + p U * aug q) + aug p * q U + p U * aug q := by ring

end

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary
