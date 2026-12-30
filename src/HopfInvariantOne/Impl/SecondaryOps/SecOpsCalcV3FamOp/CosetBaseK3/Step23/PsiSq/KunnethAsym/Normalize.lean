import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSplit
import HopfInvariantOne.Impl.Cohomology.Excision.Defs
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep

/-!
# Normalized Cocycles and Mod-2 Cycle Witnesses

Provides:
1. Cochain-chain evaluation `evalCochain` and its adjointness with `coboundary`/`boundary`.
2. Extraction of a normalized cocycle representative for any `u : SingCohomology X (m + 1)`
   from `NormRep.rep_by_simpMap`.
3. Existence of a singular `(m + 1)`-cycle evaluating to `1` on any nonzero cohomology class
   over the field `ZMod 2`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.Normalize

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.Cohomology.Excision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep

/-- Evaluation pairing `⟨φ, c⟩ ∈ ℤ₂` between a mod 2 singular cochain and a singular chain. -/
noncomputable def evalCochain {X : Type*} [TopologicalSpace X] {n : ℕ}
    (φ : SingCochain X n) : SingChain X n →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) φ

@[simp]
lemma evalCochain_single {X : Type*} [TopologicalSpace X] {n : ℕ}
    (φ : SingCochain X n) (σ : SingSimplex X n) :
    evalCochain φ (Finsupp.single σ 1) = φ σ := by
  simp [evalCochain]

lemma evalCochain_add_left {X : Type*} [TopologicalSpace X] {n : ℕ}
    (φ ψ : SingCochain X n) (c : SingChain X n) :
    evalCochain (φ + ψ) c = evalCochain φ c + evalCochain ψ c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂]; abel
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, map_smul, evalCochain_single, evalCochain_single,
        evalCochain_single, Pi.add_apply, smul_add]

lemma evalCochain_coboundary {X : Type*} [TopologicalSpace X] {n : ℕ}
    (φ : SingCochain X n) (c : SingChain X (n + 1)) :
    evalCochain (coboundary X n φ) c = evalCochain φ (boundary X n c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | hsingle σ r =>
      have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, map_smul, map_smul]
      congr 1
      simp [boundary_single, map_sum, coboundary]

/-- A mod 2 singular `n`-cocycle `z` is normalized if it vanishes on every simplex factored
through a non-injective `SimplexCategory` morphism. -/
def IsNormalized {X : Type} [TopologicalSpace X] {n : ℕ} (z : SingCochain X n) : Prop :=
  ∀ {r : ℕ} (σ : SingSimplex X r) (α : SimplexCategory.mk n ⟶ SimplexCategory.mk r),
    ¬ Function.Injective α.toOrderHom →
    z (σ.comp (SimplexCategory.toTop.map α)) = 0

/-- Every cohomology class `u : SingCohomology X (m + 1)` has a normalized cocycle representative. -/
theorem exists_normalized_cocycle {X : Type} [TopologicalSpace X] {m : ℕ}
    (u : SingCohomology X (m + 1)) :
    ∃ z : LinearMap.ker (coboundary X (m + 1)),
      toCohomologyClass (m + 1) z = u ∧ IsNormalized z.1 := by
  obtain ⟨φ, hφ⟩ := rep_by_simpMap (m + 1) (Nat.succ_pos m) u
  let zFun : SingCochain X (m + 1) :=
    fun σ => (φ.toFun (m + 1) σ).1 (𝟙 (SimplexCategory.mk (m + 1)))
  have hz : coboundary X (m + 1) zFun = 0 := by
    ext σ
    change ∑ i : Fin (m + 3), (φ.toFun (m + 1) (σ.comp (faceMap i))).1 (𝟙 _) = 0
    have hnat : ∀ i : Fin (m + 3),
        (φ.toFun (m + 1) (σ.comp (faceMap i))).1 (𝟙 _) =
        (φ.toFun (m + 2) σ).1 (SimplexCategory.δ i) := by
      intro i
      have h := φ.naturality (SimplexCategory.δ i) σ
      have h' := congrArg (fun c => c.1 (𝟙 (SimplexCategory.mk (m + 1)))) h
      simpa [singSimpSet, emSimpSet, faceMap] using h'
    simp_rw [hnat]
    simpa only [Category.comp_id] using (φ.toFun (m + 2) σ).2.2 (𝟙 (SimplexCategory.mk (m + 2)))
  refine ⟨⟨zFun, hz⟩, ?_, ?_⟩
  · rw [← hφ]
    rfl
  · intro r σ α hnotinj
    have h := φ.naturality α σ
    have h' := congrArg (fun c => c.1 (𝟙 (SimplexCategory.mk (m + 1)))) h
    have heq : zFun (σ.comp (SimplexCategory.toTop.map α)) = (φ.toFun r σ).1 α := by
      simpa [zFun, singSimpSet, emSimpSet] using h'
    change zFun (σ.comp (SimplexCategory.toTop.map α)) = 0
    rw [heq]
    exact (φ.toFun r σ).2.1 α hnotinj

/-- For any nonzero cohomology class `u ∈ H^{m+1}(X; ℤ₂)` and any cocycle `z` representing `u`,
there exists a singular `(m + 1)`-cycle `α` with `⟨z, α⟩ = 1`. -/
theorem exists_cycle_eval_one {X : Type} [TopologicalSpace X] {m : ℕ}
    (u : SingCohomology X (m + 1)) (hu : u ≠ 0)
    (z : LinearMap.ker (coboundary X (m + 1))) (hz : toCohomologyClass (m + 1) z = u) :
    ∃ α : SingChain X (m + 1), boundary X m α = 0 ∧ evalCochain z.1 α = 1 := by
  by_contra hnone
  push_neg at hnone
  have hker : LinearMap.ker (boundary X m) ≤ LinearMap.ker (evalCochain z.1) := by
    intro α hα
    rw [LinearMap.mem_ker] at hα ⊢
    have hne1 := hnone α hα
    generalize hval : evalCochain z.1 α = v at hne1 ⊢
    fin_cases v
    · rfl
    · exact absurd rfl hne1
  let q : (SingChain X (m + 1) ⧸ LinearMap.ker (boundary X m)) →ₗ[ZMod 2] ZMod 2 :=
    Submodule.liftQ (LinearMap.ker (boundary X m)) (evalCochain z.1) hker
  let L0 : LinearMap.range (boundary X m) →ₗ[ZMod 2] ZMod 2 :=
    q.comp (LinearMap.quotKerEquivRange (boundary X m)).symm.toLinearMap
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range (boundary X m))
  let L : SingChain X m →ₗ[ZMod 2] ZMod 2 :=
    L0.comp (Submodule.linearProjOfIsCompl (LinearMap.range (boundary X m)) W hW)
  let ψ : SingCochain X m := fun τ => L (Finsupp.single τ 1)
  have hL_eval : ∀ c : SingChain X m, evalCochain ψ c = L c := by
    intro c
    induction c using Finsupp.induction_linear with
    | h0 => simp
    | hadd c₁ c₂ h₁ h₂ => simp [h₁, h₂]
    | hsingle τ r =>
        have h1 : Finsupp.single τ r = r • Finsupp.single τ (1 : ZMod 2) := by
          simp [Finsupp.smul_single]
        rw [h1, map_smul, map_smul, evalCochain_single]
  have hcob : coboundaryToKer X m ψ = z := by
    apply Subtype.ext
    ext σ
    have h1 : coboundary X m ψ σ = evalCochain ψ (boundary X m (Finsupp.single σ 1)) := by
      rw [← evalCochain_coboundary, evalCochain_single]
    change coboundary X m ψ σ = z.1 σ
    rw [h1, hL_eval]
    have hmem : boundary X m (Finsupp.single σ 1) ∈ LinearMap.range (boundary X m) :=
      ⟨Finsupp.single σ 1, rfl⟩
    have hproj : Submodule.linearProjOfIsCompl (LinearMap.range (boundary X m)) W hW
        (boundary X m (Finsupp.single σ 1)) = ⟨boundary X m (Finsupp.single σ 1), hmem⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hW ⟨boundary X m (Finsupp.single σ 1), hmem⟩
    change L0 (Submodule.linearProjOfIsCompl _ W hW (boundary X m (Finsupp.single σ 1))) = z.1 σ
    rw [hproj]
    have hsymm : (LinearMap.quotKerEquivRange (boundary X m)).symm
        ⟨boundary X m (Finsupp.single σ 1), hmem⟩ =
        Submodule.Quotient.mk (Finsupp.single σ 1) := by
      apply (LinearMap.quotKerEquivRange (boundary X m)).injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [LinearMap.quotKerEquivRange_apply_mk]
    change q ((LinearMap.quotKerEquivRange (boundary X m)).symm _) = z.1 σ
    rw [hsymm]
    simp [q]
  apply hu
  rw [← hz]
  change Submodule.Quotient.mk z = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨ψ, hcob⟩

/-- Evaluating a coboundary on a cycle yields `0`. -/
lemma evalCochain_eq_zero_of_coboundary_cycle {X : Type*} [TopologicalSpace X] {m : ℕ}
    (ψ : SingCochain X m) (α : SingChain X (m + 1)) (hα : boundary X m α = 0) :
    evalCochain (coboundary X m ψ) α = 0 := by
  rw [evalCochain_coboundary, hα, map_zero]

/-- Two cocycles representing the same cohomology class evaluate identically on any cycle. -/
lemma evalCochain_eq_of_toCohomologyClass_eq {X : Type} [TopologicalSpace X] {m : ℕ}
    (z₁ z₂ : LinearMap.ker (coboundary X (m + 1)))
    (heq : toCohomologyClass (m + 1) z₁ = toCohomologyClass (m + 1) z₂)
    (α : SingChain X (m + 1)) (hα : boundary X m α = 0) :
    evalCochain z₁.1 α = evalCochain z₂.1 α := by
  have hsub : z₁ - z₂ ∈ LinearMap.range (coboundaryToKer X m) := by
    exact (Submodule.Quotient.eq _).mp heq
  rcases hsub with ⟨ψ, hψ⟩
  have hdiff : z₁.1 = z₂.1 + coboundary X m ψ := by
    have h1 : z₁ = z₂ + coboundaryToKer X m ψ := by
      rw [hψ]; abel
    exact congrArg Subtype.val h1
  rw [hdiff, evalCochain_add_left, evalCochain_eq_zero_of_coboundary_cycle ψ α hα, add_zero]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.Normalize
