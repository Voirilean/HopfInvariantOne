import HopfInvariantOne.Specs.ProjectiveSpaces
import HopfInvariantOne.Specs.ProjectiveSpacesSplit
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Specs.RPInf
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Main
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Pow.Main
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Stabilize.Main

/-!
# Assembly of `M6C`: the mod 2 cohomology ring of `ℝP^∞`

This file reduces the target `verify_m6c` to three independent sub-results:
the finite computations for `ℝP^n` (cohomology ranks and cup powers) and the
comparison (stabilization) isomorphism between `ℝP^n` and `ℝP^∞`.
-/

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.ProjectiveSpacesSplit
open HopfInvariantOne.Specs.RPInf

namespace HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Main

/-- A `cohomologyCast` along a self-equality is the identity. -/
private lemma cohomologyCast_self {X : Type} [TopologicalSpace X] {m : ℕ}
    (h : m = m) (x : SingCohomology X m) : cohomologyCast h x = x := by
  rw [Subsingleton.elim h rfl]
  rfl

/-- `cohomologyMap` commutes with `cohomologyCast`. -/
private lemma cohomologyMap_cohomologyCast {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {m n : ℕ} (h : m = n)
    (x : SingCohomology Y m) :
    cohomologyMap f n (cohomologyCast h x) = cohomologyCast h (cohomologyMap f m x) := by
  subst h
  rfl

/-- Pullback of the unit class is the unit class. -/
private lemma cohomologyMap_cohomologyOne {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) :
    cohomologyMap f 0 (cohomologyOne Y) = cohomologyOne X := by
  apply Subtype.ext
  ext σ
  rfl

/-- Pullback is compatible with the odd cup powers `x^t`. -/
private lemma cohomologyMap_cupPowOdd {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (x : SingCohomology Y 1) :
    ∀ t : ℕ, cohomologyMap f t (cupPowOdd x t) =
      cupPowOdd (cohomologyMap f 1 x) t := by
  intro t
  induction t with
  | zero =>
      simp only [cupPowOdd]
      rw [cohomologyCast_self, cohomologyCast_self, cohomologyMap_cohomologyOne]
  | succ t ih =>
      simp only [cupPowOdd]
      rw [cohomologyMap_cohomologyCast]
      congr 1
      rw [HopfInvariantOne.Impl.Cohomology.Main.cupProduct_natural f 1 t x (cupPowOdd x t), ih]

/-- Reduction of the `ℝP^∞` cohomology-ring target to the finite `ℝP^n`
computations and the stabilization isomorphism. -/
theorem rpInfRing_of
    (hfin : ∀ (n k : ℕ), k ≤ n →
      Module.finrank (ZMod 2) (SingCohomology (RPFin n) k) = 1)
    (hpow : ∀ (n t : ℕ), 1 ≤ n → t ≤ n →
      ∀ y : SingCohomology (RPFin n) 1, y ≠ 0 → cupPowOdd y t ≠ 0)
    (hstab : ∀ (n k : ℕ), k < n →
      Function.Bijective (cohomologyMap (rpFinToInf n) k)) :
    ∃ RP : RealProjectiveSpaceData, RealProjectiveRingAxioms RP := by
  have hfr : ∀ k : ℕ, Module.finrank (ZMod 2) (SingCohomology RPInfSpace k) = 1 := by
    intro k
    let e : SingCohomology RPInfSpace k ≃ₗ[ZMod 2]
        SingCohomology (RPFin (k + 1)) k :=
      LinearEquiv.ofBijective (cohomologyMap (rpFinToInf (k + 1)) k)
        (hstab (k + 1) k (by omega))
    rw [e.finrank_eq]
    exact hfin (k + 1) k (by omega)
  haveI : Nontrivial (SingCohomology RPInfSpace 1) :=
    Module.nontrivial_of_finrank_pos (by rw [hfr 1]; norm_num)
  obtain ⟨x, hx⟩ := exists_ne (0 : SingCohomology RPInfSpace 1)
  refine ⟨{ space := RPInfSpace, top := inferInstance, x := x }, ?_⟩
  refine ⟨hfr, ?_⟩
  intro t
  let n := t + 2
  have h1n : (1 : ℕ) < n := by omega
  have htn : t < n := by omega
  have hle : t ≤ n := by omega
  have hbij1 : Function.Bijective (cohomologyMap (rpFinToInf n) 1) := hstab n 1 h1n
  let y : SingCohomology (RPFin n) 1 := cohomologyMap (rpFinToInf n) 1 x
  have hy : y ≠ 0 := by
    intro hy0
    have h0 : cohomologyMap (rpFinToInf n) 1 x = 0 := hy0
    have hz : cohomologyMap (rpFinToInf n) 1 x = cohomologyMap (rpFinToInf n) 1 0 := by
      rw [map_zero]
      exact h0
    exact hx (hbij1.1 hz)
  have hyt : cupPowOdd y t ≠ 0 := hpow n t (by omega) hle y hy
  have hnat : cohomologyMap (rpFinToInf n) t (cupPowOdd x t) = cupPowOdd y t :=
    cohomologyMap_cupPowOdd (rpFinToInf n) x t
  intro hxt
  apply hyt
  rw [← hnat, hxt, map_zero]


/-- Card `M6C`: existence of a model of `ℝP^∞` whose mod 2 cohomology ring is
`ℤ₂[x]` (`|x| = 1`). -/
theorem rpInfRing : ∃ RP : RealProjectiveSpaceData, RealProjectiveRingAxioms RP :=
  rpInfRing_of
    HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.finrank_theorem
    HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Pow.pow_theorem
    HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Stabilize.stabilize_theorem

end HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Main
