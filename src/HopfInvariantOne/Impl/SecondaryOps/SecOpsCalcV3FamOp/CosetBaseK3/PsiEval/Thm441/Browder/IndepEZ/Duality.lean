import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Impl.Cohomology.Excision.Defs
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Mod 2 cycle–cocycle duality for singular cohomology

Establishes the evaluation pairing `evalClass : H^{m+1}(X; ℤ₂) → ker ∂_m → ℤ₂` and shows:
1. Every nonzero class `x ∈ H^{m+1}(X; ℤ₂)` pairs to `1` with some `(m+1)`-cycle.
2. Any two linearly independent classes `v₁, v₂ ∈ H^{m+1}(X; ℤ₂)` admit dual cycles
   `z₁, z₂ ∈ ker ∂_m` with `⟨v_i, z_j⟩ = δ_{ij}`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.Duality

open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.Excision

/-- Linear evaluation of a singular `n`-cochain `φ` on a mod 2 singular `n`-chain `c`. -/
noncomputable def evalCochain (X : Type) [TopologicalSpace X] (n : ℕ) (φ : SingCochain X n) :
    SingChain X n →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) φ

@[simp]
lemma evalCochain_single (X : Type) [TopologicalSpace X] (n : ℕ) (φ : SingCochain X n)
    (σ : SingSimplex X n) :
    evalCochain X n φ (Finsupp.single σ 1) = φ σ := by
  simp [evalCochain]

lemma evalCochain_add_cochain (X : Type) [TopologicalSpace X] (n : ℕ)
    (φ ψ : SingCochain X n) (c : SingChain X n) :
    evalCochain X n (φ + ψ) c = evalCochain X n φ c + evalCochain X n ψ c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp only [map_add, h₁, h₂]; ring
  | hsingle σ r =>
    have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
      simp [Finsupp.smul_single]
    rw [h1, map_smul, map_smul, map_smul, evalCochain_single, evalCochain_single,
      evalCochain_single, Pi.add_apply, smul_add]

lemma evalCochain_smul_cochain (X : Type) [TopologicalSpace X] (n : ℕ)
    (r : ZMod 2) (φ : SingCochain X n) (c : SingChain X n) :
    evalCochain X n (r • φ) c = r * evalCochain X n φ c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp only [map_add, h₁, h₂]; ring
  | hsingle σ s =>
    have h1 : Finsupp.single σ s = s • Finsupp.single σ (1 : ZMod 2) := by
      simp [Finsupp.smul_single]
    rw [h1, map_smul, map_smul, evalCochain_single, evalCochain_single, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring

lemma evalCochain_coboundary (X : Type) [TopologicalSpace X] (n : ℕ)
    (ψ : SingCochain X n) (c : SingChain X (n + 1)) :
    evalCochain X (n + 1) (coboundary X n ψ) c = evalCochain X n ψ (boundary X n c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | hsingle σ r =>
    have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
      simp [Finsupp.smul_single]
    rw [h1, map_smul, map_smul, map_smul, evalCochain_single, boundary_single, map_sum]
    congr 1
    change ∑ i : Fin (n + 2), ψ (σ.comp (faceMap i)) =
      ∑ i : Fin (n + 2), evalCochain X n ψ (Finsupp.single (σ.comp (faceMap i)) 1)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalCochain_single]

/-- Evaluation of a singular cohomology class `x ∈ H^{n+1}(X; ℤ₂)` on an `(n+1)`-cycle
`z ∈ ker ∂_n`. -/
noncomputable def evalClass (X : Type) [TopologicalSpace X] (n : ℕ)
    (z : LinearMap.ker (boundary X n)) :
    SingCohomology X (n + 1) →ₗ[ZMod 2] ZMod 2 :=
  Submodule.liftQ (LinearMap.range (coboundaryToKer X n))
    { toFun := fun φ => evalCochain X (n + 1) φ.1 z.1
      map_add' := fun φ₁ φ₂ => evalCochain_add_cochain X (n + 1) φ₁.1 φ₂.1 z.1
      map_smul' := fun r φ => by
        simpa [smul_eq_mul] using evalCochain_smul_cochain X (n + 1) r φ.1 z.1 }
    (by
      rintro φ ⟨ψ, rfl⟩
      change evalCochain X (n + 1) (coboundary X n ψ) z.1 = 0
      rw [evalCochain_coboundary, z.2, map_zero])

@[simp]
lemma evalClass_mk (X : Type) [TopologicalSpace X] (n : ℕ)
    (z : LinearMap.ker (boundary X n)) (φ : LinearMap.ker (coboundary X (n + 1))) :
    evalClass X n z (Submodule.Quotient.mk φ) = evalCochain X (n + 1) φ.1 z.1 :=
  rfl

lemma evalClass_add_cycle (X : Type) [TopologicalSpace X] (n : ℕ)
    (z₁ z₂ : LinearMap.ker (boundary X n)) (x : SingCohomology X (n + 1)) :
    evalClass X n (z₁ + z₂) x = evalClass X n z₁ x + evalClass X n z₂ x := by
  induction x using Submodule.Quotient.induction_on with
  | _ φ =>
    change evalCochain X (n + 1) φ.1 (z₁.1 + z₂.1) = _
    rw [map_add]
    rfl

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> simp

/-- Every nonzero class in `H^{n+1}(X; ℤ₂)` pairs to `1` with some `(n+1)`-cycle. -/
theorem exists_cycle_of_ne_zero (X : Type) [TopologicalSpace X] (n : ℕ)
    (x : SingCohomology X (n + 1)) (hx : x ≠ 0) :
    ∃ z : LinearMap.ker (boundary X n), evalClass X n z x = 1 := by
  by_contra hnone
  push_neg at hnone
  have hzero_all : ∀ z : LinearMap.ker (boundary X n), evalClass X n z x = 0 := by
    intro z
    rcases zmod2_eq_zero_or_one (evalClass X n z x) with h0 | h1
    · exact h0
    · exact absurd h1 (hnone z)
  apply hx
  induction x using Submodule.Quotient.induction_on with
  | _ φ =>
    change Submodule.Quotient.mk φ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    let fQ : (SingChain X (n + 1) ⧸ LinearMap.ker (boundary X n)) →ₗ[ZMod 2] ZMod 2 :=
      Submodule.liftQ (LinearMap.ker (boundary X n)) (evalCochain X (n + 1) φ.1) (by
        intro c hc
        exact hzero_all ⟨c, hc⟩)
    let g : LinearMap.range (boundary X n) →ₗ[ZMod 2] ZMod 2 :=
      fQ.comp (LinearMap.quotKerEquivRange (boundary X n)).symm.toLinearMap
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range (boundary X n))
    let proj : SingChain X n →ₗ[ZMod 2] LinearMap.range (boundary X n) :=
      Submodule.linearProjOfIsCompl (LinearMap.range (boundary X n)) W hW
    let ψ : SingCochain X n := fun τ => g (proj (Finsupp.single τ 1))
    refine ⟨ψ, ?_⟩
    apply Subtype.ext
    ext σ
    have hψ_eval : ∀ d : SingChain X n, evalCochain X n ψ d = g (proj d) := by
      intro d
      induction d using Finsupp.induction_linear with
      | h0 => simp
      | hadd d₁ d₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | hsingle τ r =>
        have h1 : Finsupp.single τ r = r • Finsupp.single τ (1 : ZMod 2) := by
          simp [Finsupp.smul_single]
        rw [h1, map_smul, map_smul, map_smul, evalCochain_single]
    have h1 : coboundary X n ψ σ = evalCochain X n ψ (boundary X n (Finsupp.single σ 1)) := by
      rw [← evalCochain_coboundary, evalCochain_single]
    change coboundary X n ψ σ = φ.1 σ
    rw [h1, hψ_eval]
    have hproj : proj (boundary X n (Finsupp.single σ 1)) =
        ⟨boundary X n (Finsupp.single σ 1), ⟨Finsupp.single σ 1, rfl⟩⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hW ⟨boundary X n (Finsupp.single σ 1), ⟨_, rfl⟩⟩
    rw [hproj]
    have hsymm :
        (LinearMap.quotKerEquivRange (boundary X n)).symm
          ⟨boundary X n (Finsupp.single σ 1), ⟨Finsupp.single σ 1, rfl⟩⟩ =
        Submodule.Quotient.mk (Finsupp.single σ 1) := by
      apply (LinearMap.quotKerEquivRange (boundary X n)).injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    change fQ ((LinearMap.quotKerEquivRange (boundary X n)).symm _) = φ.1 σ
    rw [hsymm]
    exact evalCochain_single X (n + 1) φ.1 σ

/-- Two linearly independent classes `v₁, v₂ ∈ H^{n+1}(X; ℤ₂)` admit dual `(n+1)`-cycles. -/
theorem exists_dual_cycles_of_linearIndep (X : Type) [TopologicalSpace X] (n : ℕ)
    (v₁ v₂ : SingCohomology X (n + 1))
    (hindep : ∀ c₁ c₂ : ZMod 2, c₁ • v₁ + c₂ • v₂ = 0 → c₁ = 0 ∧ c₂ = 0) :
    ∃ z₁ z₂ : LinearMap.ker (boundary X n),
      evalClass X n z₁ v₁ = 1 ∧ evalClass X n z₁ v₂ = 0 ∧
      evalClass X n z₂ v₁ = 0 ∧ evalClass X n z₂ v₂ = 1 := by
  have hv₁ : v₁ ≠ 0 := by
    intro h0
    have h := (hindep 1 0 (by simp [h0])).1
    exact one_ne_zero h
  have hv₂ : v₂ ≠ 0 := by
    intro h0
    have h := (hindep 0 1 (by simp [h0])).2
    exact one_ne_zero h
  have hv₁₂ : v₁ + v₂ ≠ 0 := by
    intro h0
    have h := (hindep 1 1 (by simpa using h0)).1
    exact one_ne_zero h
  obtain ⟨a, ha⟩ := exists_cycle_of_ne_zero X n v₁ hv₁
  obtain ⟨b, hb⟩ := exists_cycle_of_ne_zero X n v₂ hv₂
  obtain ⟨c, hc⟩ := exists_cycle_of_ne_zero X n (v₁ + v₂) hv₁₂
  rw [map_add] at hc
  rcases zmod2_eq_zero_or_one (evalClass X n a v₂) with ha2 | ha2 <;>
  rcases zmod2_eq_zero_or_one (evalClass X n b v₁) with hb1 | hb1
  · exact ⟨a, b, ha, ha2, hb1, hb⟩
  · refine ⟨a, a + b, ha, ha2, ?_, ?_⟩
    · rw [evalClass_add_cycle, ha, hb1]; exact CharTwo.add_self_eq_zero 1
    · rw [evalClass_add_cycle, ha2, hb, zero_add]
  · refine ⟨a + b, b, ?_, ?_, hb1, hb⟩
    · rw [evalClass_add_cycle, ha, hb1, add_zero]
    · rw [evalClass_add_cycle, ha2, hb]; exact CharTwo.add_self_eq_zero 1
  · rcases zmod2_eq_zero_or_one (evalClass X n c v₁) with hc1 | hc1 <;>
    rcases zmod2_eq_zero_or_one (evalClass X n c v₂) with hc2 | hc2
    · rw [hc1, hc2, add_zero] at hc; exact absurd hc zero_ne_one
    · refine ⟨a + c, c, ?_, ?_, hc1, hc2⟩
      · rw [evalClass_add_cycle, ha, hc1, add_zero]
      · rw [evalClass_add_cycle, ha2, hc2]; exact CharTwo.add_self_eq_zero 1
    · refine ⟨c, a + c, hc1, hc2, ?_, ?_⟩
      · rw [evalClass_add_cycle, ha, hc1]; exact CharTwo.add_self_eq_zero 1
      · rw [evalClass_add_cycle, ha2, hc2, add_zero]
    · rw [hc1, hc2] at hc
      have h0 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
      rw [h0] at hc; exact absurd hc zero_ne_one

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.Duality
