import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic

/-!
# Mod 2 Singular Chains, Cycle–Cocycle Pairing, and Normalized Cocycles

Provides the elementary chain–cochain pairing `evalCohom : H^n(X; ℤ₂) → Z_n(X; ℤ₂) → ℤ₂`,
shows that every nonzero cohomology class pairs to `1` with some singular cycle, and extracts
normalized cocycle representatives via mainline `normSimpCohomIso`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.CyclePairing

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  match x with
  | ⟨0, _⟩ => exact absurd rfl hx
  | ⟨1, _⟩ => rfl

private lemma zmod2_eq_zero_of_ne_one {x : ZMod 2} (hx : x ≠ 1) : x = 0 := by
  match x with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => exact absurd rfl hx

/-- Mod 2 singular `n`-chains `C_n(X; ℤ₂)`. -/
abbrev SingChain (X : Type) [TopologicalSpace X] (n : ℕ) : Type :=
  SingSimplex X n →₀ ZMod 2

/-- Singular boundary operator `∂_n : C_{n+1}(X; ℤ₂) →ₗ C_n(X; ℤ₂)`. -/
noncomputable def singBoundary (X : Type) [TopologicalSpace X] (n : ℕ) :
    SingChain X (n + 1) →ₗ[ZMod 2] SingChain X n :=
  Finsupp.lsum (ZMod 2) fun σ : SingSimplex X (n + 1) =>
    LinearMap.smulRight (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)
      (∑ i : Fin (n + 2), Finsupp.single (σ.comp (faceMap i)) (1 : ZMod 2))

lemma singBoundary_single {X : Type} [TopologicalSpace X] (n : ℕ) (σ : SingSimplex X (n + 1)) :
    singBoundary X n (Finsupp.single σ 1) =
      ∑ i : Fin (n + 2), Finsupp.single (σ.comp (faceMap i)) (1 : ZMod 2) := by
  simp [singBoundary]

/-- Predicate that a singular `n`-chain is a cycle (`∂ c = 0` for `n ≥ 1`, vacuous for `n = 0`). -/
def IsSingCycle {X : Type} [TopologicalSpace X] : ∀ (n : ℕ), SingChain X n → Prop
  | 0, _ => True
  | k + 1, c => singBoundary X k c = 0

/-- Evaluation pairing `C^n(X; ℤ₂) × C_n(X; ℤ₂) → ℤ₂`. -/
noncomputable def evalCochain {X : Type} [TopologicalSpace X] (n : ℕ) :
    SingCochain X n →ₗ[ZMod 2] SingChain X n →ₗ[ZMod 2] ZMod 2 where
  toFun φ := Finsupp.lsum (ZMod 2) fun σ =>
    LinearMap.smulRight (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (φ σ)
  map_add' φ ψ := by
    ext σ
    simp
  map_smul' r φ := by
    ext σ
    simp

@[simp]
lemma evalCochain_single {X : Type} [TopologicalSpace X] (n : ℕ)
    (φ : SingCochain X n) (σ : SingSimplex X n) :
    evalCochain n φ (Finsupp.single σ 1) = φ σ := by
  simp [evalCochain]

/-- Adjointness of `coboundary` and `singBoundary`. -/
lemma evalCochain_coboundary {X : Type} [TopologicalSpace X] (n : ℕ)
    (φ : SingCochain X n) (c : SingChain X (n + 1)) :
    evalCochain (n + 1) (coboundary X n φ) c = evalCochain n φ (singBoundary X n c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | hsingle σ r =>
    have h1 : Finsupp.single σ r = r • Finsupp.single σ (1 : ZMod 2) := by
      ext τ; by_cases h : σ = τ <;> simp [h]
    rw [h1, map_smul, map_smul, map_smul, evalCochain_single, singBoundary_single, map_sum]
    congr 1
    simp [coboundary]

/-- Well-defined evaluation of a cohomology class on a singular cycle. -/
noncomputable def evalCohom {X : Type} [TopologicalSpace X] :
    ∀ (n : ℕ) (c : SingChain X n), IsSingCycle n c → SingCohomology X n →ₗ[ZMod 2] ZMod 2
  | 0, c, _ =>
      { toFun := fun u => evalCochain 0 u.1 c
        map_add' := fun u v => by
          change evalCochain 0 (u.1 + v.1) c = evalCochain 0 u.1 c + evalCochain 0 v.1 c
          simp
        map_smul' := fun r u => by
          change evalCochain 0 (r • u.1) c = r • evalCochain 0 u.1 c
          simp }
  | k + 1, c, hc =>
      Submodule.liftQ (LinearMap.range (coboundaryToKer X k))
        ({ toFun := fun φ => evalCochain (k + 1) φ.1 c
           map_add' := fun φ ψ => by
             change evalCochain (k + 1) (φ.1 + ψ.1) c =
               evalCochain (k + 1) φ.1 c + evalCochain (k + 1) ψ.1 c
             simp
           map_smul' := fun r φ => by
             change evalCochain (k + 1) (r • φ.1) c = r • evalCochain (k + 1) φ.1 c
             simp } :
          LinearMap.ker (coboundary X (k + 1)) →ₗ[ZMod 2] ZMod 2)
        (by
          rintro x ⟨ψ, rfl⟩
          change evalCochain (k + 1) (coboundary X k ψ) c = 0
          rw [evalCochain_coboundary, hc, map_zero])

@[simp]
lemma evalCohom_toCohomologyClass {X : Type} [TopologicalSpace X] (n : ℕ)
    (c : SingChain X n) (hc : IsSingCycle n c) (φ : LinearMap.ker (coboundary X n)) :
    evalCohom n c hc (toCohomologyClass n φ) = evalCochain n φ.1 c := by
  cases n <;> rfl

/-- Any nonzero mod 2 singular cohomology class pairs to `1` with some singular cycle. -/
theorem exists_cycle_eval_eq_one {X : Type} [TopologicalSpace X] (n : ℕ)
    (u : SingCohomology X n) (hu : u ≠ 0) :
    ∃ (c : SingChain X n) (hc : IsSingCycle n c), evalCohom n c hc u = 1 := by
  cases n with
  | zero =>
    have hne : u.1 ≠ 0 := fun h0 => hu (Subtype.ext h0)
    have hex : ∃ σ : SingSimplex X 0, u.1 σ ≠ 0 := by
      by_contra h
      push_neg at h
      exact hne (funext h)
    obtain ⟨σ, hσ⟩ := hex
    refine ⟨Finsupp.single σ 1, trivial, ?_⟩
    change evalCochain 0 u.1 (Finsupp.single σ 1) = 1
    rw [evalCochain_single]
    exact zmod2_eq_one_of_ne_zero hσ
  | succ k =>
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    by_contra hall
    push_neg at hall
    have hker : ∀ c : SingChain X (k + 1), singBoundary X k c = 0 →
        evalCochain (k + 1) φ.1 c = 0 := by
      intro c hc
      have hne1 : evalCohom (k + 1) c hc (toCohomologyClass (k + 1) φ) ≠ 1 := hall c hc
      rw [evalCohom_toCohomologyClass] at hne1
      exact zmod2_eq_zero_of_ne_one hne1
    let f : SingChain X (k + 1) →ₗ[ZMod 2] ZMod 2 := evalCochain (k + 1) φ.1
    let gQuot : (SingChain X (k + 1) ⧸ LinearMap.ker (singBoundary X k)) →ₗ[ZMod 2] ZMod 2 :=
      Submodule.liftQ (LinearMap.ker (singBoundary X k)) f (fun c hc => hker c hc)
    let gRange : LinearMap.range (singBoundary X k) →ₗ[ZMod 2] ZMod 2 :=
      gQuot.comp (LinearMap.quotKerEquivRange (singBoundary X k)).symm.toLinearMap
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range (singBoundary X k))
    let proj : SingChain X k →ₗ[ZMod 2] LinearMap.range (singBoundary X k) :=
      Submodule.linearProjOfIsCompl _ Q hQ
    let ψ : SingCochain X k := fun τ => gRange (proj (Finsupp.single τ 1))
    have hψ_eval : ∀ c : SingChain X k, evalCochain k ψ c = gRange (proj c) := by
      intro c
      induction c using Finsupp.induction_linear with
      | h0 => simp
      | hadd c₁ c₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | hsingle τ r =>
        have h1 : Finsupp.single τ r = r • Finsupp.single τ (1 : ZMod 2) := by
          ext s; by_cases h : τ = s <;> simp [h]
        rw [h1, map_smul, map_smul, map_smul, evalCochain_single]
    have hcob : coboundary X k ψ = φ.1 := by
      ext σ
      rw [← evalCochain_single (k + 1) (coboundary X k ψ) σ, evalCochain_coboundary, hψ_eval]
      have hmem : singBoundary X k (Finsupp.single σ 1) ∈ LinearMap.range (singBoundary X k) :=
        ⟨Finsupp.single σ 1, rfl⟩
      have hproj : proj (singBoundary X k (Finsupp.single σ 1)) =
          ⟨singBoundary X k (Finsupp.single σ 1), hmem⟩ :=
        Submodule.linearProjOfIsCompl_apply_left hQ ⟨singBoundary X k (Finsupp.single σ 1), hmem⟩
      rw [hproj]
      have hinv : (LinearMap.quotKerEquivRange (singBoundary X k)).symm
          ⟨singBoundary X k (Finsupp.single σ 1), hmem⟩ =
          Submodule.Quotient.mk (Finsupp.single σ 1) := by
        apply (LinearMap.quotKerEquivRange (singBoundary X k)).injective
        rw [LinearEquiv.apply_symm_apply]
        rfl
      change gQuot ((LinearMap.quotKerEquivRange (singBoundary X k)).symm
        ⟨singBoundary X k (Finsupp.single σ 1), hmem⟩) = φ.1 σ
      rw [hinv]
      exact evalCochain_single (k + 1) φ.1 σ
    apply hu
    change Submodule.Quotient.mk φ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨ψ, Subtype.ext hcob⟩

/-- Every singular cohomology class has a normalized cocycle representative (vanishing on every
degenerate singular simplex `τ ∘ α` with `α : Δ^n → Δ^m`, `m < n`). -/
theorem exists_norm_cocycle {X : Type} [TopologicalSpace X] (n : ℕ)
    (u : SingCohomology X n) :
    ∃ φ : LinearMap.ker (coboundary X n),
      toCohomologyClass n φ = u ∧
      ∀ (m : ℕ) (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m) (τ : SingSimplex X m),
        m < n → φ.1 (τ.comp (SimplexCategory.toTop.map α)) = 0 := by
  have hsurj :=
    (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic.normSimpCohomIso
      (singSimpSet X) n).2
  obtain ⟨v, hv⟩ := hsurj u
  cases n with
  | zero =>
    refine ⟨⟨v.1.1, congrArg Subtype.val v.2⟩, hv, fun m _ _ hm => absurd hm (Nat.not_lt_zero m)⟩
  | succ k =>
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    refine ⟨⟨c.1.1, congrArg Subtype.val c.2⟩, hv, ?_⟩
    intro m α τ hm
    exact c.1.2 (τ.comp (SimplexCategory.toTop.map α)) ⟨m, α, τ, hm, rfl⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.CyclePairing
