import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken.Restrict
import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.SingularCohomology

/-!
# Thickening isomorphism `H^*(X, A; ℤ₂) ≃ H^*(X, B; ℤ₂)`

For subspaces `A ⊆ B ⊆ X` of a topological space `X` such that the inclusion `A ↪ B` induces
bijections on mod 2 singular cohomology in every degree, the natural map
`H^n(X, B; ℤ₂) → H^n(X, A; ℤ₂)` (a relative cocycle for `(X, B)` is also a relative cocycle
for `(X, A)`) is a linear isomorphism in every degree. This is the general "thickening" or
"collar" lemma used in Hatcher, *Algebraic Topology*, Prop. 2.22 (and Eilenberg–Steenrod [15],
Ch. I) to replace a subspace by a homotopy-equivalent neighbourhood.

## Proof outline

The restriction maps `relRestrict : C^n(X, A) → C^n(B, A)` assemble into a short exact sequence
of cochain complexes `0 → C^*(X, B) → C^*(X, A) → C^*(B, A) → 0`, and
`H^*(B, A; ℤ₂) = 0` by `HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken.relCohomology_subOf_eq`.
Surjectivity of `H^n(X, B) → H^n(X, A)`: a relative cocycle `φ` of `(X, A)` has relative
coboundary restriction to `B`, say `φ|_B = δ γ`; lifting `γ` to a cochain `β` of `(X, A)` and
replacing `φ` by `φ - δ β` produces a cocycle vanishing on the simplices lying in `B`.
Injectivity: if a relative cocycle of `(X, B)` becomes a coboundary `δ α` of `(X, A)`, the
restriction of `α` to `B` is a cocycle, hence a coboundary `δ γ`; lifting `γ` and correcting
`α` by the corresponding coboundary exhibits the cocycle as a coboundary of `(X, B)`.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.ConeRelAux

variable {X : Type} [TopologicalSpace X] {A B : Set X}

/-- The natural homomorphism `H^n(X, B; ℤ₂) → H^n(X, A; ℤ₂)` induced by the inclusion of
pairs `(X, B) ↪ (X, A)`. -/
noncomputable def thickenMap (hAB : A ⊆ B) :
    ∀ n : ℕ, RelSingCohomology X B n →ₗ[ZMod 2] RelSingCohomology X A n
  | 0 => relCocycleIncl hAB 0
  | n + 1 =>
      Submodule.liftQ (LinearMap.range (relCoboundaryToKer X B n))
        ((Submodule.mkQ (LinearMap.range (relCoboundaryToKer X A n))).comp
          (relCocycleIncl hAB (n + 1)))
        (by
          rintro x ⟨ψ, rfl⟩
          change Submodule.Quotient.mk
            (relCocycleIncl hAB (n + 1) (relCoboundaryToKer X B n ψ)) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine LinearMap.mem_range.2 ⟨relCochainIncl hAB n ψ, ?_⟩
          apply Subtype.ext
          apply Subtype.ext
          rfl)

lemma thickenMap_mk (hAB : A ⊆ B) (m : ℕ)
    (χ : LinearMap.ker (relCoboundary X B (m + 1))) :
    thickenMap hAB (m + 1) (Submodule.Quotient.mk χ) =
      Submodule.Quotient.mk (relCocycleIncl hAB (m + 1) χ) := rfl

/-- Injectivity core: a relative cocycle of `(X, B)` which becomes a relative coboundary of
`(X, A)` is already a relative coboundary of `(X, B)`. -/
lemma relCocycle_mem_range_of_incl (hAB : A ⊆ B)
    (hsub0 : ∀ a b : RelSingCohomology ↥B (subOf A B) 0, a = b)
    (hsubS : ∀ m : ℕ, ∀ a b : RelSingCohomology ↥B (subOf A B) (m + 1), a = b)
    {m : ℕ} (ψ : LinearMap.ker (relCoboundary X B (m + 1)))
    (h : relCocycleIncl hAB (m + 1) ψ ∈ LinearMap.range (relCoboundaryToKer X A m)) :
    ψ ∈ LinearMap.range (relCoboundaryToKer X B m) := by
  obtain ⟨α, hα⟩ := LinearMap.mem_range.1 h
  have hcoc : relCoboundary ↥B (subOf A B) m (relRestrict hAB m α) = 0 := by
    have h1 : relRestrict hAB (m + 1) (relCoboundary X A m α) = 0 := by
      have h2 : relCoboundary X A m α = (relCocycleIncl hAB (m + 1) ψ).1 := by
        rw [← hα]
        rfl
      rw [h2]
      exact relRestrict_incl_eq_zero hAB (m + 1) ψ.1
    rw [← relRestrict_relCoboundary hAB m α]
    exact h1
  rcases m with _ | m'
  · obtain ⟨α'', hα''⟩ := relCochain_sub_of_subsingleton hAB hsub0 hcoc
    refine LinearMap.mem_range.2 ⟨α'', relCocycleIncl_injective hAB 1 ?_⟩
    have h1 : relCocycleIncl hAB 1 (relCoboundaryToKer X B 0 α'')
        = relCoboundaryToKer X A 0 α := by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (coboundary X 0)
        (congrArg (fun z : RelSingCochain X A 0 => (z : SingCochain X 0)) hα'')
    rw [h1]
    exact hα
  · obtain ⟨γ, hγ⟩ := relCochain_eq_relCoboundary_of_subsingleton (hsubS m') hcoc
    obtain ⟨β, hβ⟩ := relRestrict_surjective hAB m' γ
    have hR : relRestrict hAB (m' + 1) (α - relCoboundary X A m' β) = 0 := by
      rw [map_sub, relRestrict_relCoboundary, hβ, hγ, sub_self]
    obtain ⟨α'', hincl⟩ : ∃ α'' : RelSingCochain X B (m' + 1),
        relCochainIncl hAB (m' + 1) α'' = α - relCoboundary X A m' β :=
      ⟨⟨_, (relRestrict_eq_zero_iff hAB (m' + 1) (α - relCoboundary X A m' β)).mp hR⟩,
        Subtype.ext rfl⟩
    refine LinearMap.mem_range.2 ⟨α'', relCocycleIncl_injective hAB (m' + 2) ?_⟩
    have h1 : relCocycleIncl hAB (m' + 2) (relCoboundaryToKer X B (m' + 1) α'')
        = relCoboundaryToKer X A (m' + 1) α := by
      apply Subtype.ext
      apply Subtype.ext
      show coboundary X (m' + 1) ((α'' : SingCochain X (m' + 1)))
        = coboundary X (m' + 1) ((α : SingCochain X (m' + 1)))
      have h2 : ((α'' : SingCochain X (m' + 1)))
          = ((α : SingCochain X (m' + 1)) - coboundary X m' (β : SingCochain X m')) :=
        congrArg (fun z : RelSingCochain X A (m' + 1) =>
          (z : SingCochain X (m' + 1))) hincl
      rw [h2, map_sub]
      have hdd : coboundary X (m' + 1) (coboundary X m' (β : SingCochain X m')) = 0 := by
        have h3 := LinearMap.congr_fun (coboundary_comp_coboundary X m')
          (β : SingCochain X m')
        simpa using h3
      rw [hdd, sub_zero]
    rw [h1]
    exact hα

theorem thickenMap_surjective (hAB : A ⊆ B)
    (hsub0 : ∀ a b : RelSingCohomology ↥B (subOf A B) 0, a = b)
    (hsubS : ∀ m : ℕ, ∀ a b : RelSingCohomology ↥B (subOf A B) (m + 1), a = b)
    (k : ℕ) : Function.Surjective (thickenMap hAB k) := by
  cases k with
  | zero =>
      intro y
      have hc : relCoboundary ↥B (subOf A B) 0 (relRestrict hAB 0 y.1) = 0 := by
        rw [← relRestrict_relCoboundary hAB 0 y.1]
        have h0 : relCoboundary X A 0 y.1 = 0 := y.2
        rw [h0, map_zero]
      obtain ⟨α'', hα''⟩ := relCochain_sub_of_subsingleton hAB hsub0 hc
      have hzero : relCoboundary X B 0 α'' = 0 :=
        relCoboundary_eq_zero_of_incl hAB 0 α'' (by rw [hα'']; exact y.2)
      refine ⟨⟨α'', hzero⟩, ?_⟩
      show relCocycleIncl hAB 0 ⟨α'', hzero⟩ = y
      apply Subtype.ext
      exact hα''
  | succ m =>
      intro y
      induction y using Submodule.Quotient.induction_on with
      | _ φ =>
          have hc : relCoboundary ↥B (subOf A B) (m + 1) (relRestrict hAB (m + 1) φ.1) = 0 := by
            rw [← relRestrict_relCoboundary hAB (m + 1) φ.1]
            have h0 : relCoboundary X A (m + 1) φ.1 = 0 := φ.2
            rw [h0, map_zero]
          obtain ⟨α'', β, hα''⟩ := relCochain_sub_succ_of_subsingleton hAB hsubS hc
          have hzero : relCoboundary X B (m + 1) α'' = 0 := by
            refine relCoboundary_eq_zero_of_incl hAB (m + 1) α'' ?_
            rw [hα'', map_sub]
            have hdd : relCoboundary X A (m + 1) (relCoboundary X A m β) = 0 := by
              have h3 := LinearMap.congr_fun (relCoboundary_comp_relCoboundary X A m) β
              simpa using h3
            rw [φ.2, hdd, sub_zero]
          refine ⟨Submodule.Quotient.mk ⟨α'', hzero⟩, ?_⟩
          rw [thickenMap_mk]
          have hdiff : relCocycleIncl hAB (m + 1) ⟨α'', hzero⟩
              = φ - relCoboundaryToKer X A m β := by
            apply Subtype.ext
            apply Subtype.ext
            exact congrArg (fun z : RelSingCochain X A (m + 1) =>
              (z : SingCochain X (m + 1))) hα''
          rw [hdiff,
            Submodule.Quotient.mk_sub (LinearMap.range (relCoboundaryToKer X A m))]
          have h0 : (Submodule.Quotient.mk (relCoboundaryToKer X A m β)
              : RelSingCohomology X A (m + 1)) = 0 :=
            (Submodule.Quotient.mk_eq_zero
              (LinearMap.range (relCoboundaryToKer X A m))).2
              (LinearMap.mem_range.2 ⟨β, rfl⟩)
          rw [h0, sub_zero]

theorem thickenMap_injective (hAB : A ⊆ B)
    (hsub0 : ∀ a b : RelSingCohomology ↥B (subOf A B) 0, a = b)
    (hsubS : ∀ m : ℕ, ∀ a b : RelSingCohomology ↥B (subOf A B) (m + 1), a = b)
    (k : ℕ) : Function.Injective (thickenMap hAB k) := by
  cases k with
  | zero =>
      intro x y hxy
      exact relCocycleIncl_injective hAB 0 hxy
  | succ m =>
      intro x y hxy
      induction x using Submodule.Quotient.induction_on with
      | _ ψ =>
          induction y using Submodule.Quotient.induction_on with
          | _ η =>
              rw [thickenMap_mk, thickenMap_mk, Submodule.Quotient.eq] at hxy
              have hxy' : relCocycleIncl hAB (m + 1) (ψ - η)
                  ∈ LinearMap.range (relCoboundaryToKer X A m) := by
                rw [map_sub]
                exact hxy
              exact (Submodule.Quotient.eq _).2
                (relCocycle_mem_range_of_incl hAB hsub0 hsubS (ψ - η) hxy')

/-- Thickening (collar) isomorphism: if `A ↪ B` induces bijections on mod 2 singular
cohomology in every degree, then `H^k(X, A; ℤ₂) ≃ H^k(X, B; ℤ₂)` in every degree
(Hatcher, *Algebraic Topology*, Prop. 2.22). -/
theorem thickenRelEquiv {X : Type} [TopologicalSpace X] (A B : Set X)
    (hCB : HopfInvariantOne.Specs.ConeRelAux.CohoInclBijective A B)
    (_hHI : HopfInvariantOne.Specs.CohomologyBundles.HomotopyInvarianceBundle)
    (hLES : HopfInvariantOne.Specs.CohomologyBundles.PairExactnessBundle) (k : ℕ) :
    Nonempty (HopfInvariantOne.Specs.SingularCohomology.RelSingCohomology X A k ≃ₗ[ZMod 2]
      HopfInvariantOne.Specs.SingularCohomology.RelSingCohomology X B k) := by
  obtain ⟨hAB, -⟩ := id hCB
  have hsub0 : ∀ a b : RelSingCohomology ↥B (subOf A B) 0, a = b :=
    relCohomology_subOf_eq hCB hLES 0
  have hsubS : ∀ (m : ℕ) (a b : RelSingCohomology ↥B (subOf A B) (m + 1)), a = b :=
    fun m => relCohomology_subOf_eq hCB hLES (m + 1)
  refine ⟨(LinearEquiv.ofBijective (thickenMap hAB k) ?_).symm⟩
  exact ⟨thickenMap_injective hAB hsub0 hsubS k, thickenMap_surjective hAB hsub0 hsubS k⟩

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken
