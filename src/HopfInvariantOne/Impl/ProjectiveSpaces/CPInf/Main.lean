import HopfInvariantOne.Specs.ProjectiveSpaces
import HopfInvariantOne.Specs.ProjectiveSpacesSplit
import HopfInvariantOne.Impl.Cohomology.CupStruct.Main
import HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Colimit
import HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Model
import HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.FinAdditive
import HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.CupStep

/-!
# M6B Main Assembly: Cohomology Ring of `ℂP^∞` over `ℤ₂`

Combines the sequential colimit stabilization theorem (`Colimit`), finite-stage
additive cohomology (`FinAdditive`), and the inductive cup-product step (`CupStep`)
to prove `ComplexProjectiveRingAxioms` for `CPInf`.
-/

namespace HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Main

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.ProjectiveSpacesSplit
open HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Colimit
open HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Model
open HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.FinAdditive
open HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.CupStep

/-- Restriction `H^k(ℂP^∞; ℤ₂) → H^k(ℂP^n; ℤ₂)` is bijective whenever `k ≤ 2 * n`. -/
theorem cpToInf_cohomologyMap_bijective (n k : ℕ) (hk : k ≤ 2 * n) :
    Function.Bijective (cohomologyMap (cpToInf n) k) :=
  seqColimitCohomologyBijective cpIncl cpToInf
    cpToInf_comp_cpIncl cpToInf_injective cpInf_simplex_factorization k n
    (fun m hm => cpIncl_cohomologyMap_bijective m k (by omega))
    (fun m j hm hj => cpIncl_cohomologyMap_bijective m j (by omega))

theorem cpInf_even_finrank (k : ℕ) :
    Module.finrank (ZMod 2) (SingCohomology CPInf (2 * k)) = 1 := by
  let e : SingCohomology CPInf (2 * k) ≃ₗ[ZMod 2] SingCohomology (CPn k) (2 * k) :=
    LinearEquiv.ofBijective _ (cpToInf_cohomologyMap_bijective k (2 * k) (by omega))
  rw [e.finrank_eq]
  exact cpn_even_finrank k k (le_refl k)

theorem cpInf_odd_subsingleton (k : ℕ) :
    Subsingleton (SingCohomology CPInf (2 * k + 1)) := by
  let e : SingCohomology CPInf (2 * k + 1) ≃ₗ[ZMod 2] SingCohomology (CPn (k + 1)) (2 * k + 1) :=
    LinearEquiv.ofBijective _ (cpToInf_cohomologyMap_bijective (k + 1) (2 * k + 1) (by omega))
  haveI : Subsingleton (SingCohomology (CPn (k + 1)) (2 * k + 1)) :=
    cpn_odd_subsingleton (k + 1) k
  exact e.toEquiv.subsingleton

private lemma cohomologyMap_cohomologyCast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by
  subst h; rfl

private lemma cohomologyCast_cohomologyCast {X : Type} [TopologicalSpace X]
    {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma cohomologyMap_one {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    cohomologyMap f 0 (cohomologyOne Y) = cohomologyOne X := by
  apply Subtype.ext; ext σ; rfl

private lemma cohomologyMap_cupPowEven {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (y : SingCohomology Y 2) :
    ∀ t : ℕ, cohomologyMap f (2 * t) (cupPowEven y t) = cupPowEven (cohomologyMap f 2 y) t
  | 0 => by
      simp only [cupPowEven]
      rw [cohomologyMap_cohomologyCast, cohomologyMap_one]
  | t + 1 => by
      simp only [cupPowEven]
      rw [cohomologyMap_cohomologyCast,
        HopfInvariantOne.Impl.Cohomology.CupStruct.bundle.natural f 2 (2 * t) y (cupPowEven y t),
        cohomologyMap_cupPowEven f y t]

private lemma cpInf_exists_generator : ∃ y : SingCohomology CPInf 2, y ≠ 0 := by
  by_contra h
  push_neg at h
  haveI : Subsingleton (SingCohomology CPInf 2) := ⟨fun a b => by rw [h a, h b]⟩
  have h0 : Module.finrank (ZMod 2) (SingCohomology CPInf 2) = 0 :=
    Module.finrank_zero_of_subsingleton
  have h1 : Module.finrank (ZMod 2) (SingCohomology CPInf 2) = 1 := cpInf_even_finrank 1
  omega

/-- Chosen nonzero generator `y ∈ H²(ℂP^∞; ℤ₂)`. -/
noncomputable def cpInfGenerator : SingCohomology CPInf 2 :=
  Classical.choose cpInf_exists_generator

lemma cpInfGenerator_ne_zero : cpInfGenerator ≠ 0 :=
  Classical.choose_spec cpInf_exists_generator

private lemma cpToInf_generator_ne_zero (n : ℕ) (hn : 1 ≤ n) :
    cohomologyMap (cpToInf n) 2 cpInfGenerator ≠ 0 := by
  intro h0
  have hbij := cpToInf_cohomologyMap_bijective n 2 (by omega)
  exact cpInfGenerator_ne_zero (hbij.1 (by rw [h0, map_zero]))

private lemma cpn_cupPowEven_generator_ne_zero :
    ∀ t : ℕ, cupPowEven (cohomologyMap (cpToInf t) 2 cpInfGenerator) t ≠ 0
  | 0 => by
      intro h0
      have h1 : cohomologyOne (CPn 0) = 0 := h0
      let p0 : CPn 0 := Quotient.mk (cpSetoid 0) ⟨fun _ => 1, by simp⟩
      let σ0 : SingSimplex (CPn 0) 0 := ContinuousMap.const _ p0
      have heval : (cohomologyOne (CPn 0)).1 σ0 = (0 : SingCohomology (CPn 0) 0).1 σ0 :=
        congrFun (congrArg Subtype.val h1) σ0
      have h10 : (1 : ZMod 2) = 0 := heval
      exact one_ne_zero h10
  | 1 => by
      have hy1 : cohomologyMap (cpToInf 1) 2 cpInfGenerator ≠ 0 :=
        cpToInf_generator_ne_zero 1 (le_refl 1)
      intro h0
      apply hy1
      have hmul := (HopfInvariantOne.Impl.Cohomology.CupStruct.bundle.unit
        (CPn 1) 2 (cohomologyMap (cpToInf 1) 2 cpInfGenerator)).2
      have heq : cupPowEven (cohomologyMap (cpToInf 1) 2 cpInfGenerator) 1 =
          cohomologyMap (cpToInf 1) 2 cpInfGenerator := by
        simp only [cupPowEven]
        change cohomologyCast (by omega : 2 + 2 * 0 = 2 * 1)
          (cupProduct 2 0 (cohomologyMap (cpToInf 1) 2 cpInfGenerator)
            (cohomologyOne (CPn 1))) = _
        rw [hmul]
        rfl
      rw [← heq]
      exact h0
  | m + 2 => by
      have hpull : cohomologyMap (cpIncl (m + 1)) 2
          (cohomologyMap (cpToInf (m + 2)) 2 cpInfGenerator) =
          cohomologyMap (cpToInf (m + 1)) 2 cpInfGenerator := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp, cpToInf_comp_cpIncl]
      have hy : cohomologyMap (cpIncl (m + 1)) 2
          (cohomologyMap (cpToInf (m + 2)) 2 cpInfGenerator) ≠ 0 := by
        rw [hpull]
        exact cpToInf_generator_ne_zero (m + 1) (by omega)
      have hyn : cupPowEven (cohomologyMap (cpIncl (m + 1)) 2
          (cohomologyMap (cpToInf (m + 2)) 2 cpInfGenerator)) (m + 1) ≠ 0 := by
        rw [hpull]
        exact cpn_cupPowEven_generator_ne_zero (m + 1)
      exact cpn_cupPowEven_ne_zero m (cohomologyMap (cpToInf (m + 2)) 2 cpInfGenerator) hy hyn

theorem cpInf_pow_ne_zero (t : ℕ) : cupPowEven cpInfGenerator t ≠ 0 := by
  intro h0
  have h1 := congrArg (cohomologyMap (cpToInf t) (2 * t)) h0
  rw [cohomologyMap_cupPowEven, map_zero] at h1
  exact cpn_cupPowEven_generator_ne_zero t h1

/-- `ℂP^∞` together with its nonzero degree-2 cohomology generator. -/
noncomputable def cpInfData : ComplexProjectiveSpaceData where
  space := CPInf
  top := inferInstance
  y := cpInfGenerator

/-- Complete M6B proof: `H*(ℂP^∞; ℤ₂) ≅ ℤ₂[y]`. -/
theorem cpInfRing :
    ∃ CP : ComplexProjectiveSpaceData, ComplexProjectiveRingAxioms CP :=
  ⟨cpInfData, {
    even_finrank := cpInf_even_finrank
    odd_subsingleton := cpInf_odd_subsingleton
    pow_ne_zero := cpInf_pow_ne_zero
  }⟩

end HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Main
