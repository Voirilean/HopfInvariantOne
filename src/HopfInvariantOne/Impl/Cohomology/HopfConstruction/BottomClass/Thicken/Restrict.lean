import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken.Vanish
import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.SingularCohomology

/-!
# Restriction of relative cochains and the "killing" lemmas

For subspaces `A ⊆ B ⊆ X` there is a short exact sequence of cochain complexes

`0 → C^*(X, B; ℤ₂) → C^*(X, A; ℤ₂) → C^*(B, A; ℤ₂) → 0`,

whose last map `relRestrict` restricts a relative cochain of `(X, A)` to the subspace `B`.
Using the vanishing of `H^*(B, A; ℤ₂)` proved in
`HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken.Vanish`, any relative
cocycle of `(X, A)` can be killed on `B` by subtracting a relative coboundary: these are the
two "killing" lemmas `relCochain_sub_of_subsingleton` (degree `0`) and
`relCochain_sub_succ_of_subsingleton` (positive degrees), which drive the proof that
`H^*(X, B; ℤ₂) ≃ H^*(X, A; ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Impl.Cohomology.PairLES
open scoped Classical

variable {X : Type} [TopologicalSpace X] {A B : Set X}

/-- Monotonicity of relative cochains in the subspace: `C^n(X, B) ⊆ C^n(X, A)` for `A ⊆ B`. -/
lemma relSingCochain_mono (hAB : A ⊆ B) (n : ℕ) :
    RelSingCochain X B n ≤ RelSingCochain X A n := by
  intro φ hφ σ hσ
  exact hφ σ (hσ.trans hAB)

/-- Inclusion of relative cochains `C^n(X, B; ℤ₂) ↪ C^n(X, A; ℤ₂)`. -/
def relCochainIncl (hAB : A ⊆ B) (n : ℕ) :
    RelSingCochain X B n →ₗ[ZMod 2] RelSingCochain X A n :=
  Submodule.inclusion (relSingCochain_mono hAB n)

lemma relCochainIncl_apply (hAB : A ⊆ B) (n : ℕ) (φ : RelSingCochain X B n)
    (τ : SingSimplex X n) : (relCochainIncl hAB n φ).1 τ = φ.1 τ := rfl

lemma relCochainIncl_injective (hAB : A ⊆ B) (n : ℕ) :
    Function.Injective (relCochainIncl hAB n) :=
  Submodule.inclusion_injective (relSingCochain_mono hAB n)

lemma relCochainIncl_relCoboundary (hAB : A ⊆ B) (n : ℕ) (φ : RelSingCochain X B n) :
    relCoboundary X A n (relCochainIncl hAB n φ) =
      relCochainIncl hAB (n + 1) (relCoboundary X B n φ) := by
  apply Subtype.ext
  rfl

lemma relCoboundary_eq_zero_of_incl (hAB : A ⊆ B) (n : ℕ) (χ : RelSingCochain X B n)
    (h : relCoboundary X A n (relCochainIncl hAB n χ) = 0) :
    relCoboundary X B n χ = 0 := by
  rw [relCochainIncl_relCoboundary] at h
  refine relCochainIncl_injective hAB (n + 1) ?_
  rw [h, map_zero]

/-- Restriction of a relative cochain of `(X, A)` to a relative cochain of `(B, subOf A B)`. -/
noncomputable def relRestrict (_hAB : A ⊆ B) (n : ℕ) :
    RelSingCochain X A n →ₗ[ZMod 2] RelSingCochain ↥B (subOf A B) n where
  toFun φ := ⟨cochainPullback (subtypeIncl B) n φ.1, by
    intro σ hσ
    show φ.1 ((subtypeIncl B).comp σ) = 0
    refine φ.2 _ ?_
    rintro _ ⟨t, rfl⟩
    exact hσ ⟨t, rfl⟩⟩
  map_add' φ ψ := by
    apply Subtype.ext
    exact (cochainPullback (subtypeIncl B) n).map_add φ.1 ψ.1
  map_smul' r φ := by
    apply Subtype.ext
    exact (cochainPullback (subtypeIncl B) n).map_smul r φ.1

lemma relRestrict_apply (hAB : A ⊆ B) (n : ℕ) (φ : RelSingCochain X A n)
    (σ : SingSimplex ↥B n) :
    (relRestrict hAB n φ).1 σ = φ.1 ((subtypeIncl B).comp σ) := rfl

lemma relRestrict_relCoboundary (hAB : A ⊆ B) (n : ℕ) (φ : RelSingCochain X A n) :
    relRestrict hAB (n + 1) (relCoboundary X A n φ) =
      relCoboundary ↥B (subOf A B) n (relRestrict hAB n φ) := by
  apply Subtype.ext
  exact (coboundary_pullback (subtypeIncl B) n φ.1).symm

lemma relRestrict_eq_zero_iff (hAB : A ⊆ B) (n : ℕ) (φ : RelSingCochain X A n) :
    relRestrict hAB n φ = 0 ↔ (φ : SingCochain X n) ∈ RelSingCochain X B n := by
  rw [mem_relSingCochain_iff_pullback_eq_zero]
  constructor
  · intro h
    exact congrArg (fun z : RelSingCochain ↥B (subOf A B) n =>
      (z : SingCochain ↥B n)) h
  · intro h
    apply Subtype.ext
    exact h

lemma relRestrict_incl_eq_zero (hAB : A ⊆ B) (n : ℕ) (χ : RelSingCochain X B n) :
    relRestrict hAB n (relCochainIncl hAB n χ) = 0 := by
  apply (relRestrict_eq_zero_iff hAB n _).2
  exact χ.2

/-- Restriction of relative cochains is surjective: a relative cochain of `(B, subOf A B)`
extends by zero to a relative cochain of `(X, A)`. -/
lemma relRestrict_surjective (hAB : A ⊆ B) (n : ℕ) :
    Function.Surjective (relRestrict hAB n) := by
  intro ψ
  have hmem : extendCochain X B n (ψ : SingCochain ↥B n) ∈ RelSingCochain X A n := by
    intro τ hτ
    have hB : Set.range τ ⊆ B := hτ.trans hAB
    show (if h : Set.range τ ⊆ B
        then (ψ : SingCochain ↥B n) (liftSimplex B τ h) else 0) = 0
    rw [dif_pos hB]
    exact ψ.2 (liftSimplex B τ hB) (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩)
  refine ⟨⟨extendCochain X B n (ψ : SingCochain ↥B n), hmem⟩, Subtype.ext ?_⟩
  exact pullback_extendCochain X B n (ψ : SingCochain ↥B n)

/-- Inclusion of relative cocycles `Z^n(X, B) ↪ Z^n(X, A)`. -/
def relCocycleIncl (hAB : A ⊆ B) (n : ℕ) :
    LinearMap.ker (relCoboundary X B n) →ₗ[ZMod 2] LinearMap.ker (relCoboundary X A n) where
  toFun φ := ⟨relCochainIncl hAB n φ.1, by
    show relCoboundary X A n (relCochainIncl hAB n φ.1) = 0
    have h0 : relCoboundary X B n φ.1 = 0 := φ.2
    rw [relCochainIncl_relCoboundary, h0, map_zero]⟩
  map_add' φ ψ := by
    apply Subtype.ext
    exact (relCochainIncl hAB n).map_add φ.1 ψ.1
  map_smul' r φ := by
    apply Subtype.ext
    exact (relCochainIncl hAB n).map_smul r φ.1

lemma relCocycleIncl_injective (hAB : A ⊆ B) (n : ℕ) :
    Function.Injective (relCocycleIncl hAB n) := by
  intro x y h
  have h1 := congrArg (fun z : LinearMap.ker (relCoboundary X A n) =>
    (z : RelSingCochain X A n)) h
  have h2 := congrArg (fun z : RelSingCochain X A n => (z : SingCochain X n)) h1
  apply Subtype.ext
  apply Subtype.ext
  exact h2

/-- Killing lemma, degree `0`: if the restriction to `B` of a relative `0`-cochain of `(X, A)`
is a relative cocycle of `(B, subOf A B)`, then the cochain already vanishes on the simplices
lying in `B`, i.e. it is a relative cochain of `(X, B)`. -/
theorem relCochain_sub_of_subsingleton (hAB : A ⊆ B)
    (hsub : ∀ a b : RelSingCohomology ↥B (subOf A B) 0, a = b)
    {α : RelSingCochain X A 0}
    (hα : relCoboundary ↥B (subOf A B) 0 (relRestrict hAB 0 α) = 0) :
    ∃ α'' : RelSingCochain X B 0, relCochainIncl hAB 0 α'' = α := by
  have hR : relRestrict hAB 0 α = 0 := relCochain_eq_zero_of_subsingleton hsub hα
  refine ⟨⟨(α : SingCochain X 0), (relRestrict_eq_zero_iff hAB 0 α).mp hR⟩, Subtype.ext rfl⟩

/-- Killing lemma, positive degrees: if the restriction to `B` of a relative cocycle of
`(X, A)` is a relative cocycle of `(B, subOf A B)`, then subtracting a suitable relative
coboundary of `(X, A)` produces a relative cocycle of `(X, B)`. -/
theorem relCochain_sub_succ_of_subsingleton (hAB : A ⊆ B)
    (hsub : ∀ m : ℕ, ∀ a b : RelSingCohomology ↥B (subOf A B) (m + 1), a = b)
    {m : ℕ} {α : RelSingCochain X A (m + 1)}
    (hα : relCoboundary ↥B (subOf A B) (m + 1) (relRestrict hAB (m + 1) α) = 0) :
    ∃ (α'' : RelSingCochain X B (m + 1)) (β : RelSingCochain X A m),
      relCochainIncl hAB (m + 1) α'' = α - relCoboundary X A m β := by
  obtain ⟨γ, hγ⟩ := relCochain_eq_relCoboundary_of_subsingleton (hsub m) hα
  obtain ⟨β, hβ⟩ := relRestrict_surjective hAB m γ
  have hR : relRestrict hAB (m + 1) (α - relCoboundary X A m β) = 0 := by
    rw [map_sub, relRestrict_relCoboundary, hβ, hγ, sub_self]
  exact ⟨⟨((α - relCoboundary X A m β) : SingCochain X (m + 1)),
    (relRestrict_eq_zero_iff hAB (m + 1) (α - relCoboundary X A m β)).mp hR⟩, β,
    Subtype.ext rfl⟩

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken
