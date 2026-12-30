import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ActZero
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Projection

/-!
# Mod 2 Singular Chains and Cohomology–Cycle Pairing

Defines mod 2 singular chains `SingChain X n`, the boundary operator `chainBoundary`,
the cohomology evaluation linear map `evalCohomLinear` on cycles, and proves that every
nonzero mod 2 singular cohomology class evaluates to `1` on some singular cycle.
-/

set_option linter.dupNamespace false

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.SingChain

open HopfInvariantOne.Specs.SingularCohomology

noncomputable section

/-- Mod 2 singular `n`-chains on `X`. -/
abbrev SingChain (X : Type) [TopologicalSpace X] (n : ℕ) : Type :=
  SingSimplex X n →₀ ZMod 2

/-- The mod 2 singular boundary operator `∂ : C_{n+1}(X; ℤ₂) → C_n(X; ℤ₂)`. -/
def chainBoundary (X : Type) [TopologicalSpace X] (n : ℕ) :
    SingChain X (n + 1) →ₗ[ZMod 2] SingChain X n :=
  Finsupp.linearCombination (ZMod 2) fun σ : SingSimplex X (n + 1) =>
    ∑ i : Fin (n + 2), Finsupp.single (σ.comp (faceMap i)) (1 : ZMod 2)

/-- Evaluation of a singular `n`-cochain on a singular `n`-chain. -/
def evalCochain {X : Type} [TopologicalSpace X] {n : ℕ} (φ : SingCochain X n) :
    SingChain X n →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) φ

@[simp]
lemma evalCochain_single {X : Type} [TopologicalSpace X] {n : ℕ}
    (φ : SingCochain X n) (σ : SingSimplex X n) :
    evalCochain φ (Finsupp.single σ (1 : ZMod 2)) = φ σ := by
  simp [evalCochain]

lemma chainBoundary_single {X : Type} [TopologicalSpace X] (n : ℕ)
    (σ : SingSimplex X (n + 1)) :
    chainBoundary X n (Finsupp.single σ (1 : ZMod 2)) =
      ∑ i : Fin (n + 2), Finsupp.single (σ.comp (faceMap i)) (1 : ZMod 2) := by
  simp [chainBoundary]

lemma evalCochain_coboundary {X : Type} [TopologicalSpace X] (n : ℕ)
    (φ : SingCochain X n) (z : SingChain X (n + 1)) :
    evalCochain (coboundary X n φ) z = evalCochain φ (chainBoundary X n z) := by
  have h : evalCochain (coboundary X n φ) = (evalCochain φ).comp (chainBoundary X n) := by
    apply Finsupp.lhom_ext'
    intro σ
    apply LinearMap.ext_ring
    simp [chainBoundary_single, coboundary, map_sum]
  exact LinearMap.congr_fun h z

/-- Predicate that a singular `n`-chain is a cycle (`∂z = 0` for `n ≥ 1`). -/
def IsCycle {X : Type} [TopologicalSpace X] : ∀ {n : ℕ}, SingChain X n → Prop
  | 0, _ => True
  | m + 1, z => chainBoundary X m z = 0

/-- Evaluation of mod 2 singular cohomology on a fixed singular cycle `z`. -/
def evalCohomLinear {X : Type} [TopologicalSpace X] :
    ∀ {n : ℕ} (z : SingChain X n), IsCycle z → SingCohomology X n →ₗ[ZMod 2] ZMod 2
  | 0, z, _ =>
    { toFun := fun u => evalCochain u.1 z
      map_add' := fun u v => by
        change evalCochain (u.1 + v.1) z = evalCochain u.1 z + evalCochain v.1 z
        simp [evalCochain, Finsupp.linearCombination_apply, Finsupp.sum_add_index, mul_add]
      map_smul' := fun r u => by
        change evalCochain (r • u.1) z = r * evalCochain u.1 z
        simp [evalCochain, Finsupp.linearCombination_apply, Finsupp.mul_sum, mul_left_comm] }
  | m + 1, z, hz =>
    Submodule.liftQ (LinearMap.range (coboundaryToKer X m))
      { toFun := fun φ => evalCochain φ.1 z
        map_add' := fun φ ψ => by
          change evalCochain (φ.1 + ψ.1) z = evalCochain φ.1 z + evalCochain ψ.1 z
          simp [evalCochain, Finsupp.linearCombination_apply, Finsupp.sum_add_index, mul_add]
        map_smul' := fun r φ => by
          change evalCochain (r • φ.1) z = r * evalCochain φ.1 z
          simp [evalCochain, Finsupp.linearCombination_apply, Finsupp.mul_sum, mul_left_comm] }
      (by
        rintro _ ⟨ψ, rfl⟩
        change evalCochain (coboundary X m ψ) z = 0
        rw [evalCochain_coboundary, hz, map_zero])

lemma evalCohomLinear_toCohomologyClass {X : Type} [TopologicalSpace X] {n : ℕ}
    (z : SingChain X n) (hz : IsCycle z) (φ : LinearMap.ker (coboundary X n)) :
    evalCohomLinear z hz (toCohomologyClass n φ) = evalCochain φ.1 z := by
  cases n <;> rfl

/-- Any nonzero mod 2 singular cohomology class evaluates to `1` on some singular cycle. -/
theorem exists_cycle_eval_eq_one {X : Type} [TopologicalSpace X] {n : ℕ}
    {u : SingCohomology X n} (hu : u ≠ 0) :
    ∃ (z : SingChain X n) (hz : IsCycle z), evalCohomLinear z hz u = 1 := by
  cases n with
  | zero =>
    have hne : u.1 ≠ 0 := fun h => hu (Subtype.ext h)
    have hex : ∃ σ : SingSimplex X 0, u.1 σ ≠ 0 := by
      by_contra h
      push_neg at h
      exact hne (funext h)
    obtain ⟨σ, hσ⟩ := hex
    refine ⟨Finsupp.single σ 1, trivial, ?_⟩
    change evalCochain u.1 (Finsupp.single σ 1) = 1
    rw [evalCochain_single]
    have h01 : u.1 σ = 0 ∨ u.1 σ = 1 := by
      generalize u.1 σ = v; decide +revert
    rcases h01 with h0 | h1
    · exact absurd h0 hσ
    · exact h1
  | succ m =>
    obtain ⟨φ, hφu⟩ : ∃ φ : LinearMap.ker (coboundary X (m + 1)),
        toCohomologyClass (m + 1) φ = u :=
      Submodule.Quotient.induction_on _ u fun φ => ⟨φ, rfl⟩
    subst hφu
    by_contra hnone
    push_neg at hnone
    have hker : LinearMap.ker (chainBoundary X m) ≤ LinearMap.ker (evalCochain φ.1) := by
      intro z hz
      have hne1 := hnone z hz
      change evalCochain φ.1 z ≠ 1 at hne1
      change evalCochain φ.1 z = 0
      have h01 : evalCochain φ.1 z = 0 ∨ evalCochain φ.1 z = 1 := by
        generalize evalCochain φ.1 z = v; decide +revert
      rcases h01 with h0 | h1
      · exact h0
      · exact absurd h1 hne1
    let qMap : (SingChain X (m + 1) ⧸ LinearMap.ker (chainBoundary X m)) →ₗ[ZMod 2] ZMod 2 :=
      Submodule.liftQ (LinearMap.ker (chainBoundary X m)) (evalCochain φ.1) hker
    let f : LinearMap.range (chainBoundary X m) →ₗ[ZMod 2] ZMod 2 :=
      qMap.comp (chainBoundary X m).quotKerEquivRange.symm.toLinearMap
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range (chainBoundary X m))
    let proj : SingChain X m →ₗ[ZMod 2] LinearMap.range (chainBoundary X m) :=
      (LinearMap.range (chainBoundary X m)).linearProjOfIsCompl W hW
    let g : SingChain X m →ₗ[ZMod 2] ZMod 2 := f.comp proj
    let ψ : SingCochain X m := fun τ => g (Finsupp.single τ 1)
    have hψ_eval : ∀ w : SingChain X m, evalCochain ψ w = g w := by
      have hl : evalCochain ψ = g := by
        apply Finsupp.lhom_ext'
        intro τ
        apply LinearMap.ext_ring
        simp [ψ]
      exact LinearMap.congr_fun hl
    have hcob : coboundaryToKer X m ψ = φ := by
      apply Subtype.ext
      ext σ
      change (coboundary X m ψ) σ = φ.1 σ
      have h1 : (coboundary X m ψ) σ = evalCochain (coboundary X m ψ) (Finsupp.single σ 1) := by
        rw [evalCochain_single]
      rw [h1, evalCochain_coboundary, hψ_eval]
      have hproj : proj (chainBoundary X m (Finsupp.single σ 1)) =
          ⟨chainBoundary X m (Finsupp.single σ 1), ⟨Finsupp.single σ 1, rfl⟩⟩ :=
        Submodule.linearProjOfIsCompl_apply_left hW
          ⟨chainBoundary X m (Finsupp.single σ 1), ⟨Finsupp.single σ 1, rfl⟩⟩
      change f (proj (chainBoundary X m (Finsupp.single σ 1))) = φ.1 σ
      rw [hproj]
      change qMap ((chainBoundary X m).quotKerEquivRange.symm
        ((chainBoundary X m).quotKerEquivRange (Submodule.Quotient.mk (Finsupp.single σ 1)))) = φ.1 σ
      rw [LinearEquiv.symm_apply_apply]
      change evalCochain φ.1 (Finsupp.single σ 1) = φ.1 σ
      rw [evalCochain_single]
    apply hu
    change Submodule.Quotient.mk φ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨ψ, hcob⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.SingChain
