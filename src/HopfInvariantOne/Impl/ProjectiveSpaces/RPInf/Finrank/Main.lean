import HopfInvariantOne.Specs.RPInfFinrankAux
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Basic.Main
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Rel.Main
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Surj.Main

namespace HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank

open HopfInvariantOne.Specs.RPInf
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.RPInfFinrankAux
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.Cohomology.PairLES

/-! ### Transport of cohomology along homeomorphisms -/

/-- A homeomorphism induces a linear equivalence on mod 2 singular cohomology. -/
noncomputable def cohomEquivOfHomeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (k : ℕ) :
    SingCohomology X k ≃ₗ[ZMod 2] SingCohomology Y k :=
  LinearEquiv.ofLinear
    (cohomologyMap (e.symm : C(Y, X)) k)
    (cohomologyMap (e : C(X, Y)) k)
    (by
      have hcomp := cohomologyMap_comp (g := (e : C(X, Y))) (f := (e.symm : C(Y, X))) k
      rw [← hcomp]
      have h : ((e : C(X, Y)).comp (e.symm : C(Y, X))) = ContinuousMap.id Y := by
        ext y; simp
      rw [h, cohomologyMap_id])
    (by
      have hcomp := cohomologyMap_comp (g := (e.symm : C(Y, X))) (f := (e : C(X, Y))) k
      rw [← hcomp]
      have h : ((e.symm : C(Y, X)).comp (e : C(X, Y))) = ContinuousMap.id X := by
        ext x; simp
      rw [h, cohomologyMap_id])

private lemma subsingleton_of_linearEquiv' {V W : Type}
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod 2) V] [Module (ZMod 2) W]
    (e : V ≃ₗ[ZMod 2] W) (hW : Subsingleton W) : Subsingleton V := by
  haveI := hW
  exact ⟨fun _ _ => e.injective (Subsingleton.elim _ _)⟩

/-! ### Exactness helpers for the long exact sequence of a pair -/

private lemma injective_pullback_of_rel_subsingleton {X : Type} [TopologicalSpace X]
    {A : Set X} {k : ℕ} (hk : Subsingleton (RelSingCohomology X A k)) :
    Function.Injective (cohomologyMap (subtypeIncl A) k) := by
  rw [← LinearMap.ker_eq_bot]
  rw [← range_relToAbsMap_eq_ker_pullback X A k]
  have h0 : relToAbsMap X A k = 0 := by
    ext z
    have hz : z = 0 := @Subsingleton.elim _ hk z 0
    rw [hz, LinearMap.map_zero]
    simp
  rw [h0, LinearMap.range_zero]

private lemma range_relToAbs_top_of_abs_subsingleton {X : Type} [TopologicalSpace X]
    {A : Set X} {k : ℕ} (hk : Subsingleton (SingCohomology A k)) :
    LinearMap.range (relToAbsMap X A k) = ⊤ := by
  rw [range_relToAbsMap_eq_ker_pullback X A k]
  have h0 : cohomologyMap (subtypeIncl A) k = 0 := by
    ext z
    exact @Subsingleton.elim _ hk _ _
  rw [h0, LinearMap.ker_zero]

private lemma bijective_pullback_of_rel_subsingleton {X : Type} [TopologicalSpace X]
    {A : Set X} {k : ℕ}
    (hk : Subsingleton (RelSingCohomology X A k))
    (hk1 : Subsingleton (RelSingCohomology X A (k + 1))) :
    Function.Bijective (cohomologyMap (subtypeIncl A) k) := by
  refine ⟨injective_pullback_of_rel_subsingleton hk, ?_⟩
  rw [← LinearMap.range_eq_top, range_pullback_eq_ker_connectingMap X A k]
  have h0 : connectingMap X A k = 0 := by
    ext z
    exact @Subsingleton.elim _ hk1 _ _
  rw [h0, LinearMap.ker_zero]

private lemma bijective_relToAbs_of_adjacent_subsingleton {X : Type} [TopologicalSpace X]
    {A : Set X} {k : ℕ}
    (hk : Subsingleton (SingCohomology A k))
    (hk1 : Subsingleton (SingCohomology A (k + 1))) :
    Function.Bijective (relToAbsMap X A (k + 1)) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, ← range_connectingMap_eq_ker_relToAbsMap X A k]
    have h0 : connectingMap X A k = 0 := by
      ext z
      have hz : z = 0 := @Subsingleton.elim _ hk z 0
      rw [hz, LinearMap.map_zero]
      simp
    rw [h0, LinearMap.range_zero]
  · exact LinearMap.range_eq_top.mp (range_relToAbs_top_of_abs_subsingleton hk1)

/-! ### The inductive statement -/

private def P (n : ℕ) : Prop :=
  (∀ k, k ≤ n → Module.finrank (ZMod 2) (SingCohomology (RPFin n) k) = 1) ∧
  (∀ k, n < k → Subsingleton (SingCohomology (RPFin n) k))

private lemma base (hBasic : RpBasicTopology) : P 0 := by
  let e : RPFin 0 ≃ₜ PUnit.{1} := Classical.choice hBasic.zero_homeo
  constructor
  · intro k hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    have he := cohomEquivOfHomeo e 0
    rw [he.finrank_eq]
    exact finrank_singCohomology_punit_zero
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact subsingleton_of_linearEquiv' (cohomEquivOfHomeo e (m + 1))
      (subsingleton_singCohomology_punit_succ m)

private lemma step (hBasic : RpBasicTopology) (hRel : RpStepRel) (hSurj : RpStepSurj)
    {n : ℕ} (ih : P n) : P (n + 1) := by
  let X : Type := RPFin (n + 1)
  let A : Set X := rpEquator n
  let e : {x : X // x ∈ A} ≃ₜ RPFin n := Classical.choice (hBasic.equator_homeo n)
  have hA_finrank : ∀ j, j ≤ n →
      Module.finrank (ZMod 2) (SingCohomology {x : X // x ∈ A} j) = 1 := by
    intro j hj
    rw [(cohomEquivOfHomeo e j).finrank_eq]
    exact ih.1 j hj
  have hA_sub : ∀ j, n < j → Subsingleton (SingCohomology {x : X // x ∈ A} j) := by
    intro j hj
    exact subsingleton_of_linearEquiv' (cohomEquivOfHomeo e j) (ih.2 j hj)
  have hrel_fin : Module.finrank (ZMod 2) (RelSingCohomology X A (n + 1)) = 1 :=
    (hRel n (n + 1)).1 rfl
  have hrel_sub : ∀ j, j ≠ n + 1 → Subsingleton (RelSingCohomology X A j) := by
    intro j hj
    exact (hRel n j).2 hj
  have hsurj : Function.Surjective (cohomologyMap (subtypeIncl A) n) := hSurj n
  have hδ0 : connectingMap X A n = 0 := by
    have htop : LinearMap.ker (connectingMap X A n) = ⊤ := by
      rw [← range_pullback_eq_ker_connectingMap X A n, LinearMap.range_eq_top.mpr hsurj]
    ext z
    have hz : z ∈ LinearMap.ker (connectingMap X A n) := by rw [htop]; trivial
    simpa [LinearMap.mem_ker] using hz
  constructor
  · intro k hk
    rcases Nat.lt_or_eq_of_le hk with hlt | hkeq
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hltn | hkeqn
      · -- `k < n`
        have hbij := bijective_pullback_of_rel_subsingleton
          (A := A) (k := k) (hrel_sub k (by omega)) (hrel_sub (k + 1) (by omega))
        let E := LinearEquiv.ofBijective (cohomologyMap (subtypeIncl A) k) hbij
        rw [E.finrank_eq, (cohomEquivOfHomeo e k).finrank_eq]
        exact ih.1 k (by omega)
      · -- `k = n`
        cases hkeqn
        have hinj : Function.Injective (cohomologyMap (subtypeIncl A) n) :=
          injective_pullback_of_rel_subsingleton (hrel_sub n (by omega))
        let E := LinearEquiv.ofBijective (cohomologyMap (subtypeIncl A) n) ⟨hinj, hsurj⟩
        rw [E.finrank_eq, (cohomEquivOfHomeo e n).finrank_eq]
        exact ih.1 n le_rfl
    · -- `k = n + 1`
      cases hkeq
      have hinj : Function.Injective (relToAbsMap X A (n + 1)) := by
        rw [← LinearMap.ker_eq_bot, ← range_connectingMap_eq_ker_relToAbsMap X A n]
        rw [hδ0, LinearMap.range_zero]
      have htop := range_relToAbs_top_of_abs_subsingleton (A := A) (k := n + 1)
        (hA_sub (n + 1) (by omega))
      let E := LinearEquiv.ofBijective (relToAbsMap X A (n + 1))
        ⟨hinj, LinearMap.range_eq_top.mp htop⟩
      rw [← E.finrank_eq]
      exact hrel_fin
  · intro k hk
    have hkne : k ≠ n + 1 := by omega
    have hinj : Function.Injective (cohomologyMap (subtypeIncl A) k) :=
      injective_pullback_of_rel_subsingleton (hrel_sub k hkne)
    have hAsub : Subsingleton (SingCohomology {x : X // x ∈ A} k) := hA_sub k (by omega)
    exact ⟨fun x y => hinj (Subsingleton.elim _ _)⟩

/-- Reduction of the cohomology-rank theorem for finite real projective spaces from the
three geometric contracts `RpBasicTopology`, `RpStepRel`, `RpStepSurj`. -/
theorem finrank_theorem_of (hBasic : RpBasicTopology) (hRel : RpStepRel) (hSurj : RpStepSurj) :
    ∀ (n k : ℕ), k ≤ n →
      Module.finrank (ZMod 2) (SingCohomology (RPFin n) k) = 1 := by
  have hP : ∀ n, P n := by
    intro n
    induction n with
    | zero => exact base hBasic
    | succ m ih => exact step hBasic hRel hSurj ih
  intro n k hk
  exact (hP n).1 k hk

end HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank

namespace HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank

open HopfInvariantOne.Specs.RPInf
open HopfInvariantOne.Specs.SingularCohomology

theorem finrank_theorem :
    ∀ (n k : ℕ), k ≤ n →
      Module.finrank (ZMod 2) (SingCohomology (RPFin n) k) = 1 :=
  finrank_theorem_of
    HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Basic.basic_topology
    HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Rel.rel_cohomology
    HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Surj.restrict_surjective

end HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank
