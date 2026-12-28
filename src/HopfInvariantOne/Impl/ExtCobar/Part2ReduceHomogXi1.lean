import HopfInvariantOne.Specs.CobarPart2
import HopfInvariantOne.Specs.SubCobarAdams

/-!
# Inclusion `F²(A₁*) ⊆ pureXi1Pair` (`M2D3ABA`)

Proves that every `2`-cochain in `subCobar2 1 = F²(A₁*)`, where `A₁* = ℤ₂[ξ₁]`,
lies in `pureXi1Pair = span { [ξ₁^{m+1} | ξ₁^{n+1}] }`.
-/

open scoped TensorProduct

namespace HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomogXi1

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.CobarPart2
open HopfInvariantOne.Specs.SubCobarAdams

/-- Span of powers `ξ₁^k` (`k : ℕ`) inside `MilnorDual`. -/
private noncomputable def xi1PowSpan : Submodule (ZMod 2) MilnorDual :=
  Submodule.span (ZMod 2) (Set.range (fun k : ℕ => xi 1 ^ k))

private lemma xi1PowSpan_mul {x y : MilnorDual}
    (hx : x ∈ xi1PowSpan) (hy : y ∈ xi1PowSpan) : x * y ∈ xi1PowSpan := by
  refine Submodule.span_induction (p := fun x _ => x * y ∈ xi1PowSpan) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨m, rfl⟩
    refine Submodule.span_induction (p := fun y _ => xi 1 ^ m * y ∈ xi1PowSpan) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨n, rfl⟩
      rw [← pow_add]
      exact Submodule.subset_span ⟨m + n, rfl⟩
    · simp
    · intro y₁ y₂ _ _ ih₁ ih₂
      rw [mul_add]
      exact Submodule.add_mem _ ih₁ ih₂
    · intro r y _ ih
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r ih
  · simp
  · intro x₁ x₂ _ _ ih₁ ih₂
    rw [add_mul]
    exact Submodule.add_mem _ ih₁ ih₂
  · intro r x _ ih
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r ih

private lemma milnorSubalg_one_le_xi1PowSpan {p : MilnorDual}
    (hp : p ∈ milnorSubalg 1) : p ∈ xi1PowSpan := by
  unfold milnorSubalg at hp
  refine Algebra.adjoin_induction (p := fun x _ => x ∈ xi1PowSpan) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨i, hi1, hi2, rfl⟩
    have hi : i = 1 := by omega
    subst hi
    exact Submodule.subset_span ⟨1, pow_one (xi 1)⟩
  · intro r
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, pow_zero (xi 1)⟩)
  · intro x y _ _ hx hy
    exact Submodule.add_mem _ hx hy
  · intro x y _ _ hx hy
    exact xi1PowSpan_mul hx hy

/-- Span of `xi1Pow m = ξ₁^{m+1}` (`m : ℕ`) inside `milnorAugIdeal`. -/
private noncomputable def augXi1Span : Submodule (ZMod 2) milnorAugIdeal :=
  Submodule.span (ZMod 2) (Set.range xi1Pow)

private lemma augProj_mem_augXi1Span {p : MilnorDual} (hp : p ∈ xi1PowSpan) :
    augProj p ∈ augXi1Span := by
  refine Submodule.span_induction (p := fun x _ => augProj x ∈ augXi1Span) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨k, rfl⟩
    dsimp only
    cases k with
    | zero =>
      rw [pow_zero, augProj_one]
      exact Submodule.zero_mem _
    | succ m =>
      have h : augProj (xi 1 ^ (m + 1)) = xi1Pow m := augProj_subtype (xi1Pow m)
      rw [h]
      exact Submodule.subset_span ⟨m, rfl⟩
  · dsimp only
    rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ ihx ihy
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  · intro r x _ ih
    rw [map_smul]
    exact Submodule.smul_mem _ r ih

private lemma mem_augXi1Span_of_mem_milnorSubalg_one {a : milnorAugIdeal}
    (ha : a.1 ∈ milnorSubalg 1) : a ∈ augXi1Span := by
  rw [← augProj_subtype a]
  exact augProj_mem_augXi1Span (milnorSubalg_one_le_xi1PowSpan ha)

private lemma tmul_mem_pureXi1Pair {a b : milnorAugIdeal}
    (ha : a ∈ augXi1Span) (hb : b ∈ augXi1Span) :
    (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) ∈ pureXi1Pair := by
  refine Submodule.span_induction
    (p := fun a _ => (((1 : ZMod 2) ⊗ₜ[ZMod 2] a) ⊗ₜ[ZMod 2] b : CobarTerm 2) ∈ pureXi1Pair)
    ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨m, rfl⟩
    refine Submodule.span_induction
      (p := fun b _ =>
        (((1 : ZMod 2) ⊗ₜ[ZMod 2] xi1Pow m) ⊗ₜ[ZMod 2] b : CobarTerm 2) ∈ pureXi1Pair)
      ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨n, rfl⟩
      exact Submodule.subset_span ⟨(m, n), rfl⟩
    · dsimp only
      rw [TensorProduct.tmul_zero]
      exact Submodule.zero_mem _
    · intro b₁ b₂ _ _ ih₁ ih₂
      dsimp only at ih₁ ih₂ ⊢
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ ih₁ ih₂
    · intro r b _ ih
      dsimp only at ih ⊢
      rw [TensorProduct.tmul_smul]
      exact Submodule.smul_mem _ r ih
  · dsimp only
    rw [TensorProduct.tmul_zero, TensorProduct.zero_tmul]
    exact Submodule.zero_mem _
  · intro a₁ a₂ _ _ ih₁ ih₂
    dsimp only at ih₁ ih₂ ⊢
    rw [TensorProduct.tmul_add, TensorProduct.add_tmul]
    exact Submodule.add_mem _ ih₁ ih₂
  · intro r a _ ih
    dsimp only at ih ⊢
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    exact Submodule.smul_mem _ r ih

/-- Every `2`-cochain in `subCobar2 1 = F²(A₁*)` belongs to `pureXi1Pair`. -/
theorem subCobar2_one_le_pureXi1Pair :
    ∀ z : CobarTerm 2, z ∈ subCobar2 1 → z ∈ pureXi1Pair := by
  intro z hz
  refine Submodule.span_induction (p := fun z _ => z ∈ pureXi1Pair) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    exact tmul_mem_pureXi1Pair
      (mem_augXi1Span_of_mem_milnorSubalg_one ha)
      (mem_augXi1Span_of_mem_milnorSubalg_one hb)
  · exact Submodule.zero_mem _
  · intro z₁ z₂ _ _ ih₁ ih₂
    exact Submodule.add_mem _ ih₁ ih₂
  · intro r z _ ih
    exact Submodule.smul_mem _ r ih

end HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomogXi1
