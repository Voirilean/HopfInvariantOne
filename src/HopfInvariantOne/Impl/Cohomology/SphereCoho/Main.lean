import HopfInvariantOne.Impl.Cohomology.SphereCoho.Hemispheres
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Mod 2 Singular Cohomology of the Spheres `H*(S^n; ℤ₂)` for `n ≥ 1`

Proves `HopfInvariantOne.Specs.CohomologyBundles.SphereCohomologyBundle` from
the Eilenberg–Steenrod axioms (`HomotopyInvarianceBundle`, `PairExactnessBundle`,
`ExcisionBundle`), following Eilenberg–Steenrod [15] Ch. VII and Adams (1960), §1.1.
-/

namespace HopfInvariantOne.Impl.Cohomology.SphereCoho

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles

/-! ### Exact Sequence Linear Algebra Helpers -/

/-- If `U →f V →g W →h Z` is exact at `V` and `W` with `U` and `Z` trivial, then `g : V ≃ₗ W`. -/
noncomputable def equivOfExactZero {U V W Z : Type*}
    [AddCommGroup U] [Module (ZMod 2) U] [Subsingleton U]
    [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    [AddCommGroup Z] [Module (ZMod 2) Z] [Subsingleton Z]
    (f : U →ₗ[ZMod 2] V) (g : V →ₗ[ZMod 2] W) (h : W →ₗ[ZMod 2] Z)
    (hfg : LinearMap.range f = LinearMap.ker g)
    (hgh : LinearMap.range g = LinearMap.ker h) :
    V ≃ₗ[ZMod 2] W :=
  LinearEquiv.ofBijective g
    ⟨by
      rw [← LinearMap.ker_eq_bot, ← hfg, eq_bot_iff]
      rintro _ ⟨u, rfl⟩
      rw [Subsingleton.elim u 0, map_zero]
      exact Submodule.zero_mem _,
     by
      rw [← LinearMap.range_eq_top, hgh, eq_top_iff]
      intro w _
      rw [LinearMap.mem_ker]
      exact Subsingleton.elim _ _⟩

/-- If `i : A → B` is surjective, `range i = ker δ`, `range δ = ker j`, `range j = ker k`,
and `D` is trivial, then `j : C ≃ₗ E`. -/
noncomputable def equivOfSurjExactZero {A B C E D : Type*}
    [AddCommGroup A] [Module (ZMod 2) A]
    [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup C] [Module (ZMod 2) C]
    [AddCommGroup E] [Module (ZMod 2) E]
    [AddCommGroup D] [Module (ZMod 2) D] [Subsingleton D]
    (i : A →ₗ[ZMod 2] B) (δ : B →ₗ[ZMod 2] C) (j : C →ₗ[ZMod 2] E) (k : E →ₗ[ZMod 2] D)
    (hi : Function.Surjective i)
    (h1 : LinearMap.range i = LinearMap.ker δ)
    (h2 : LinearMap.range δ = LinearMap.ker j)
    (h3 : LinearMap.range j = LinearMap.ker k) :
    C ≃ₗ[ZMod 2] E :=
  LinearEquiv.ofBijective j
    ⟨by
      rw [← LinearMap.ker_eq_bot, ← h2, eq_bot_iff]
      rintro _ ⟨b, rfl⟩
      have hker : b ∈ LinearMap.ker δ := by
        rw [← h1]
        exact hi b
      rw [LinearMap.mem_ker.mp hker]
      exact Submodule.zero_mem _,
     by
      rw [← LinearMap.range_eq_top, h3, eq_top_iff]
      intro e _
      rw [LinearMap.mem_ker]
      exact Subsingleton.elim _ _⟩

/-! ### Suspension Isomorphism and `H¹` Computation -/

/-- For every `n ≥ 1` and `k ≥ 1`, `H^k(S^n, upperBand n) ≃ₗ H^k(S^n)`. -/
theorem sphere_rel_upperBand_equiv (hHI : HomotopyInvarianceBundle) (hLES : PairExactnessBundle)
    (n : ℕ) (k : ℕ) (hk : 1 ≤ k) :
    Nonempty (RelSingCohomology (Sphere n) (upperBand n) k ≃ₗ[ZMod 2]
      SingCohomology (Sphere n) k) := by
  rcases hLES.long_exact_sequence_pair with ⟨δ, hδ⟩
  have hpair := (hδ (Sphere n) (upperBand n)).2
  have hcontract := contractible_cohomology hHI (upperBandNorth n) (upperBandContractible n)
  haveI : PathConnectedSpace (upperBand n) := upperBand_pathConnected n
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      -- `k = 1`
      haveI : Subsingleton (SingCohomology (upperBand n) 1) := hcontract.2 0
      have hsurj : Function.Surjective (cohomologyMap (subtypeIncl (upperBand n)) 0) :=
        cohomologyMap_subtypeIncl_zero_surjective (upperBand n) (upperBandNorth n)
      exact ⟨equivOfSurjExactZero
        (cohomologyMap (subtypeIncl (upperBand n)) 0)
        (δ (Sphere n) (upperBand n) 0)
        (relToAbsMap (Sphere n) (upperBand n) 1)
        (cohomologyMap (subtypeIncl (upperBand n)) 1)
        hsurj (hpair 0).2.1 (hpair 0).2.2 (hpair 1).1⟩
    | succ r =>
      -- `k = r + 2 ≥ 2`
      haveI : Subsingleton (SingCohomology (upperBand n) (r + 1)) := hcontract.2 r
      haveI : Subsingleton (SingCohomology (upperBand n) (r + 2)) := hcontract.2 (r + 1)
      exact ⟨equivOfExactZero
        (δ (Sphere n) (upperBand n) (r + 1))
        (relToAbsMap (Sphere n) (upperBand n) (r + 2))
        (cohomologyMap (subtypeIncl (upperBand n)) (r + 2))
        (hpair (r + 1)).2.2 (hpair (r + 2)).1⟩

/-- Excision isomorphism `H^k(S^n, upperBand n) ≃ₗ H^k(southHemi n, equatorBand n)`. -/
noncomputable def sphere_excision_equiv (hEXC : ExcisionBundle) (n k : ℕ) :
    RelSingCohomology (Sphere n) (upperBand n) k ≃ₗ[ZMod 2]
      RelSingCohomology (southHemi n) (equatorBand n) k :=
  LinearEquiv.ofBijective
    (relCohomologyMap (X := southHemi n) (Y := Sphere n)
      (A := equatorBand n) (B := upperBand n)
      (subtypeIncl (southHemi n)) (fun _ hx => hx) k)
    (hEXC.excision (openNorth n) (upperBand n) (closure_openNorth_subset_interior_upperBand n) k)

/-- Suspension isomorphism: for every `m : ℕ` and `k ≥ 2`,
`H^k(S^{m+1}; ℤ₂) ≃ₗ H^{k-1}(S^m; ℤ₂)`. -/
theorem sphere_suspension_equiv (hHI : HomotopyInvarianceBundle) (hLES : PairExactnessBundle)
    (hEXC : ExcisionBundle) (m k : ℕ) (hk : 2 ≤ k) :
    Nonempty (SingCohomology (Sphere (m + 1)) k ≃ₗ[ZMod 2]
      SingCohomology (Sphere m) (k - 1)) := by
  rcases hLES.long_exact_sequence_pair with ⟨δ, hδ⟩
  have hrel1 := sphere_rel_upperBand_equiv hHI hLES (m + 1) k (by omega)
  rcases hrel1 with ⟨e1⟩
  have e2 := sphere_excision_equiv hEXC (m + 1) k
  have hcontract := contractible_cohomology hHI (southHemiSouth (m + 1)) (southHemiContractible (m + 1))
  have hpair := (hδ (southHemi (m + 1)) (equatorBand (m + 1))).2
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero => omega
    | succ r =>
      -- `k = r + 2`, `k - 1 = r + 1`
      haveI : Subsingleton (SingCohomology (southHemi (m + 1)) (r + 1)) := hcontract.2 r
      haveI : Subsingleton (SingCohomology (southHemi (m + 1)) (r + 2)) := hcontract.2 (r + 1)
      have e3 : SingCohomology (equatorBand (m + 1)) (r + 1) ≃ₗ[ZMod 2]
          RelSingCohomology (southHemi (m + 1)) (equatorBand (m + 1)) (r + 2) :=
        equivOfExactZero
          (cohomologyMap (subtypeIncl (equatorBand (m + 1))) (r + 1))
          (δ (southHemi (m + 1)) (equatorBand (m + 1)) (r + 1))
          (relToAbsMap (southHemi (m + 1)) (equatorBand (m + 1)) (r + 2))
          (hpair (r + 1)).2.1 (hpair (r + 1)).2.2
      have e4 := equatorBandCohomologyEquiv hHI m (r + 1)
      exact ⟨e1.symm.trans (e2.trans (e3.symm.trans e4))⟩

/-- `H¹(S¹; ℤ₂)` has dimension `1`. -/
theorem sphere_one_h1 (hHI : HomotopyInvarianceBundle) (hLES : PairExactnessBundle)
    (hEXC : ExcisionBundle) :
    Module.finrank (ZMod 2) (SingCohomology (Sphere 1) 1) = 1 := by
  rcases hLES.long_exact_sequence_pair with ⟨δ, hδ⟩
  rcases sphere_rel_upperBand_equiv hHI hLES 1 1 le_rfl with ⟨e1⟩
  have e2 := sphere_excision_equiv hEXC 1 1
  have e4 := equatorBandCohomologyEquiv hHI 0 0
  have hcontract := contractible_cohomology hHI (southHemiSouth 1) (southHemiContractible 1)
  haveI : PathConnectedSpace (southHemi 1) := southHemi_pathConnected 1
  haveI : Subsingleton (SingCohomology (southHemi 1) 1) := hcontract.2 0
  have hpair := (hδ (southHemi 1) (equatorBand 1)).2
  let i0 := cohomologyMap (subtypeIncl (equatorBand 1)) 0
  let δ0 := δ (southHemi 1) (equatorBand 1) 0
  have hi0_inj : Function.Injective i0 :=
    cohomologyMap_subtypeIncl_zero_injective (equatorBand 1) (equatorBandPt 0)
  have hδ0_surj : Function.Surjective δ0 := by
    rw [← LinearMap.range_eq_top, (hpair 0).2.2, eq_top_iff]
    intro x _
    rw [LinearMap.mem_ker]
    exact Subsingleton.elim _ _
  have hfinB : Module.finrank (ZMod 2) (SingCohomology (equatorBand 1) 0) = 2 := by
    rw [e4.finrank_eq, finrank_singCohomology_sphere_zero_zero]
  haveI : FiniteDimensional (ZMod 2) (SingCohomology (equatorBand 1) 0) :=
    Module.finite_of_finrank_pos (by omega)
  have hrank := LinearMap.finrank_range_add_finrank_ker δ0
  have hrange_δ0 : Module.finrank (ZMod 2) (LinearMap.range δ0) =
      Module.finrank (ZMod 2) (RelSingCohomology (southHemi 1) (equatorBand 1) 1) := by
    rw [LinearMap.range_eq_top.mpr hδ0_surj, finrank_top]
  have hker_δ0 : Module.finrank (ZMod 2) (LinearMap.ker δ0) = 1 := by
    rw [← (hpair 0).2.1, LinearMap.finrank_range_of_inj hi0_inj, hcontract.1]
  have hrel : Module.finrank (ZMod 2) (RelSingCohomology (southHemi 1) (equatorBand 1) 1) = 1 := by
    omega
  rw [← e1.finrank_eq, e2.finrank_eq, hrel]

/-- For `m ≥ 1`, `H¹(S^{m+1}; ℤ₂) = 0`. -/
theorem sphere_succ_h1 (hHI : HomotopyInvarianceBundle) (hLES : PairExactnessBundle)
    (hEXC : ExcisionBundle) (m : ℕ) (hm : 1 ≤ m) :
    Subsingleton (SingCohomology (Sphere (m + 1)) 1) := by
  rcases hLES.long_exact_sequence_pair with ⟨δ, hδ⟩
  rcases sphere_rel_upperBand_equiv hHI hLES (m + 1) 1 le_rfl with ⟨e1⟩
  have e2 := sphere_excision_equiv hEXC (m + 1) 1
  have e4 := equatorBandCohomologyEquiv hHI m 0
  have hcontract := contractible_cohomology hHI (southHemiSouth (m + 1)) (southHemiContractible (m + 1))
  haveI : PathConnectedSpace (southHemi (m + 1)) := southHemi_pathConnected (m + 1)
  haveI : PathConnectedSpace (Sphere m) := sphere_pathConnected m hm
  haveI : Subsingleton (SingCohomology (southHemi (m + 1)) 1) := hcontract.2 0
  have hpair := (hδ (southHemi (m + 1)) (equatorBand (m + 1))).2
  let i0 := cohomologyMap (subtypeIncl (equatorBand (m + 1))) 0
  let δ0 := δ (southHemi (m + 1)) (equatorBand (m + 1)) 0
  have hi0_inj : Function.Injective i0 :=
    cohomologyMap_subtypeIncl_zero_injective (equatorBand (m + 1)) (equatorBandPt m)
  have hδ0_surj : Function.Surjective δ0 := by
    rw [← LinearMap.range_eq_top, (hpair 0).2.2, eq_top_iff]
    intro x _
    rw [LinearMap.mem_ker]
    exact Subsingleton.elim _ _
  have hfinB : Module.finrank (ZMod 2) (SingCohomology (equatorBand (m + 1)) 0) = 1 := by
    rw [e4.finrank_eq, finrank_singCohomology_zero_of_pathConnected (northPole m)]
  haveI : FiniteDimensional (ZMod 2) (SingCohomology (equatorBand (m + 1)) 0) :=
    Module.finite_of_finrank_pos (by omega)
  have hrange_i0_top : LinearMap.range i0 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hi0_inj, hcontract.1, hfinB]
  have hsub_rel : Subsingleton (RelSingCohomology (southHemi (m + 1)) (equatorBand (m + 1)) 1) := by
    refine ⟨fun a b => ?_⟩
    rcases hδ0_surj a with ⟨x, rfl⟩
    rcases hδ0_surj b with ⟨y, rfl⟩
    have hx : δ0 x = 0 := by
      rw [← LinearMap.mem_ker, ← (hpair 0).2.1, hrange_i0_top]
      trivial
    have hy : δ0 y = 0 := by
      rw [← LinearMap.mem_ker, ← (hpair 0).2.1, hrange_i0_top]
      trivial
    rw [hx, hy]
  haveI := hsub_rel
  exact (e1.symm.trans e2).injective.subsingleton

/-! ### Main Induction & Bundle Assembly -/

theorem sphere_cohomology_aux (hHI : HomotopyInvarianceBundle) (hLES : PairExactnessBundle)
    (hEXC : ExcisionBundle) :
    ∀ (n : ℕ), 1 ≤ n → ∀ k : ℕ,
      (k = 0 ∨ k = n → Module.finrank (ZMod 2) (SingCohomology (Sphere n) k) = 1) ∧
      (k ≠ 0 → k ≠ n → Subsingleton (SingCohomology (Sphere n) k)) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    intro k
    haveI : PathConnectedSpace (Sphere (m + 1)) := sphere_pathConnected (m + 1) (by omega)
    cases m with
    | zero =>
      -- Base case `n = 1` (`S¹`)
      constructor
      · intro hk
        rcases hk with rfl | rfl
        · exact finrank_singCohomology_zero_of_pathConnected (northPole 1)
        · exact sphere_one_h1 hHI hLES hEXC
      · intro hk0 hk1
        have hk2 : 2 ≤ k := by omega
        rcases sphere_suspension_equiv hHI hLES hEXC 0 k hk2 with ⟨e⟩
        have hkm1 : k - 1 = (k - 2) + 1 := by omega
        rw [hkm1] at e
        haveI := subsingleton_singCohomology_sphere_zero_succ (k - 2)
        exact e.injective.subsingleton
    | succ r =>
      -- Inductive step `n = r + 2` from `r + 1`
      have ih' := ih (by omega)
      constructor
      · intro hk
        rcases hk with rfl | rfl
        · exact finrank_singCohomology_zero_of_pathConnected (northPole (r + 2))
        · rcases sphere_suspension_equiv hHI hLES hEXC (r + 1) (r + 2) (by omega) with ⟨e⟩
          rw [e.finrank_eq]
          exact (ih' (r + 1)).1 (Or.inr rfl)
      · intro hk0 hkn
        by_cases hk1 : k = 1
        · subst hk1
          exact sphere_succ_h1 hHI hLES hEXC (r + 1) (by omega)
        · have hk2 : 2 ≤ k := by omega
          rcases sphere_suspension_equiv hHI hLES hEXC (r + 1) k hk2 with ⟨e⟩
          haveI : Subsingleton (SingCohomology (Sphere (r + 1)) (k - 1)) :=
            (ih' (k - 1)).2 (by omega) (by omega)
          exact e.injective.subsingleton

/-- Card `M3F` contract: `SphereCohomologyBundle` from `hHI`, `hLES`, `hEXC`. -/
theorem bundle
    (hHI : HomotopyInvarianceBundle)
    (hLES : PairExactnessBundle)
    (hEXC : ExcisionBundle) :
    SphereCohomologyBundle :=
  ⟨sphere_cohomology_aux hHI hLES hEXC⟩

end HopfInvariantOne.Impl.Cohomology.SphereCoho
