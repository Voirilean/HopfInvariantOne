import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Rel.Topology
import HopfInvariantOne.Specs.RPInfFinrankAux
import HopfInvariantOne.Impl.Cohomology.TwoCell.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.Excision.Main

/-!
# Relative mod 2 cohomology of the pair `(ℝP^{n+1}, ℝP^n)`

Card `M6C1B`: `H^k(ℝP^{n+1}, ℝP^n; ℤ₂) ≅ ℤ₂` for `k = n + 1` and `0` otherwise.

The proof identifies `(ℝP^{n+1}, ℝP^n)` with the mapping cone pair
`(MappingCone (rpQuot n), Yset (rpQuot n))` (`MappingConePair.homeoMappingConeRP`),
thickens `Yset` to `Aimg` via the radial retraction `rho` of the TwoCell development,
and applies the TwoCell computation for `(MappingCone f, Aimg f a)`.
The zero-dimensional case `n = 0` is handled directly via the pair `(DbSet 0 b, AnnSub 0 a b)`
using `H⁰(S⁰; ℤ₂)` and `H¹(S⁰; ℤ₂) = 0`.
-/

namespace HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Rel

open HopfInvariantOne.Specs.RPInf
open HopfInvariantOne.Specs.RPInfFinrankAux
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken

noncomputable section

open scoped Classical

private theorem hiBundle : HomotopyInvarianceBundle :=
  HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle

private theorem lesBundle : PairExactnessBundle :=
  HopfInvariantOne.Impl.Cohomology.PairLES.bundle

private theorem excBundle : ExcisionBundle :=
  HopfInvariantOne.Impl.Cohomology.Excision.bundle

private theorem sphBundle : SphereCohomologyBundle :=
  HopfInvariantOne.Impl.Cohomology.SphereCoho.bundle hiBundle lesBundle excBundle

/-! ### The relative pair `(DbSet, AnnSub)` in all dimensions -/

/-- The relative `H⁰` of `(DbSet p b, AnnSub p a b)` vanishes for every `p`:
the restriction `H⁰(DbSet) → H⁰(AnnSub)` is injective because `DbSet` is path-connected
and `AnnSub` is nonempty. -/
lemma rel_pair_zero_subsingleton_all (_hHI : HomotopyInvarianceBundle)
    (hLES : PairExactnessBundle) (p : ℕ) {a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    Subsingleton
      (RelSingCohomology (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 0) := by
  have hb0 : 0 ≤ b := le_of_lt (lt_trans ha0 hab)
  have hb1' : b ≤ 1 := le_of_lt hb1
  haveI : ContractibleSpace (DbSet p b) := dbContractible p hb0 hb1'
  obtain ⟨x0⟩ := annSub_nonempty p ha0 hab hb1
  have hinj : Function.Injective
      (cohomologyMap (subtypeIncl {x : DbSet p b | a ≤ ‖x.1.1‖}) 0) :=
    cohomologyMap_subtypeIncl_zero_injective {x : DbSet p b | a ≤ ‖x.1.1‖} x0
  have hker : LinearMap.ker
      (cohomologyMap (subtypeIncl {x : DbSet p b | a ≤ ‖x.1.1‖}) 0) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj
  have hrange : LinearMap.range
      (relToAbsMap (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 0) = ⊥ := by
    rw [les_range_relToAbs hLES]
    exact hker
  constructor
  intro x y
  have hzero : ∀ z : RelSingCohomology (DbSet p b)
      {x : DbSet p b | a ≤ ‖x.1.1‖} 0, z = 0 := by
    intro z
    have hmem : relToAbsMap (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 0 z ∈
        LinearMap.range (relToAbsMap (DbSet p b)
          {x : DbSet p b | a ≤ ‖x.1.1‖} 0) := ⟨z, rfl⟩
    rw [hrange] at hmem
    have hz0 : relToAbsMap (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} 0 z = 0 := by
      simpa using hmem
    exact les_zero_injective hLES (DbSet p b) _
      (by rw [hz0, map_zero])
  rw [hzero x, hzero y]

/-- `H¹(DbSet 0 b, AnnSub 0 a b; ℤ₂) ≅ ℤ₂`. -/
lemma rel_pair_one_finrank_zero (hHI : HomotopyInvarianceBundle)
    (hLES : PairExactnessBundle) {a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    Module.finrank (ZMod 2)
      (RelSingCohomology (DbSet 0 b) {x : DbSet 0 b | a ≤ ‖x.1.1‖} 1) = 1 := by
  have hb0 : 0 ≤ b := le_of_lt (lt_trans ha0 hab)
  have hb1' : b ≤ 1 := le_of_lt hb1
  haveI : ContractibleSpace (DbSet 0 b) := dbContractible 0 hb0 hb1'
  let A : Set (DbSet 0 b) := {x : DbSet 0 b | a ≤ ‖x.1.1‖}
  have hD0 : Module.finrank (ZMod 2) (SingCohomology (DbSet 0 b) 0) = 1 :=
    finrank_cohomology_zero_of_contractible hHI (DbSet 0 b)
  have hA0 : Module.finrank (ZMod 2) (SingCohomology A 0) = 2 := by
    have e := cohomEquiv_sphere_ann hHI 0 ha0 hab hb1 0
    change Module.finrank (ZMod 2)
      (SingCohomology (AnnSub 0 a b) 0) = 2
    rw [← e.finrank_eq]
    exact finrank_singCohomology_sphere_zero_zero
  have hA1 : Subsingleton (SingCohomology A 1) := by
    have e := cohomEquiv_sphere_ann hHI 0 ha0 hab hb1 1
    change Subsingleton (SingCohomology (AnnSub 0 a b) 1)
    exact subsingleton_of_linearEquiv (R := ZMod 2) e.symm
      (subsingleton_singCohomology_sphere_zero_succ 0)
  obtain ⟨x0⟩ := annSub_nonempty 0 ha0 hab hb1
  have hinj : Function.Injective (cohomologyMap (subtypeIncl A) 0) :=
    cohomologyMap_subtypeIncl_zero_injective A x0
  have hD1 : Subsingleton (SingCohomology (DbSet 0 b) 1) :=
    subsingleton_cohomology_of_contractible hHI (DbSet 0 b) 1 (by omega)
  let δ := lesDelta hLES (DbSet 0 b) A 0
  have hδsurj : Function.Surjective δ := by
    have hrel1 : relToAbsMap (DbSet 0 b) A 1 = 0 := by
      apply LinearMap.ext; intro z
      exact @Subsingleton.elim (SingCohomology (DbSet 0 b) 1) hD1
        (relToAbsMap (DbSet 0 b) A 1 z) 0
    rw [← LinearMap.range_eq_top, les_range_delta hLES (DbSet 0 b) A 0, hrel1]
    exact LinearMap.ker_zero
  have hkerfin : Module.finrank (ZMod 2) (LinearMap.ker δ) = 1 := by
    rw [← les_range_incl hLES (DbSet 0 b) A 0]
    rw [LinearMap.finrank_range_of_inj hinj, hD0]
  haveI : FiniteDimensional (ZMod 2) (SingCohomology A 0) :=
    Module.finite_of_finrank_pos (by rw [hA0]; norm_num)
  have hrank := LinearMap.finrank_range_add_finrank_ker δ
  have hrange : LinearMap.range δ = ⊤ := LinearMap.range_eq_top.mpr hδsurj
  rw [hrange, finrank_top, hkerfin, hA0] at hrank
  change Module.finrank (ZMod 2) (RelSingCohomology (DbSet 0 b) A 1) = 1
  simpa using hrank


/-! ### Relative cohomology of the mapping cone pair `(MappingCone f, Aimg f a)` -/

/-- The relative `H⁰` of `(MappingCone f, Aimg f a)` vanishes in every dimension. -/
lemma rel_X_zero_subsingleton_all (hHI : HomotopyInvarianceBundle)
    (hEXC : ExcisionBundle) {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    Subsingleton (RelSingCohomology (MappingCone f) (Aimg f a) 0) := by
  let E := relEquiv_excision hHI hEXC f ha0 hab hb1 0
  exact subsingleton_of_linearEquiv (R := ZMod 2) E
    (rel_pair_zero_subsingleton_all hiBundle lesBundle p ha0 hab hb1)

/-- For `p = 0`, the relative `H¹` of `(MappingCone f, Aimg f a)` is one-dimensional. -/
lemma rel_X_finrank_one_zero (hHI : HomotopyInvarianceBundle)
    (hEXC : ExcisionBundle) {Y : Type} [TopologicalSpace Y]
    (f : C(Sphere 0, Y)) {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    Module.finrank (ZMod 2) (RelSingCohomology (MappingCone f) (Aimg f a) 1) = 1 := by
  let E := relEquiv_excision hHI hEXC f ha0 hab hb1 1
  rw [E.finrank_eq]
  exact rel_pair_one_finrank_zero hHI lesBundle ha0 hab hb1

/-- For `p = 0`, the relative `H^k` of `(MappingCone f, Aimg f a)` vanishes for `k ≥ 2`. -/
lemma rel_X_subsingleton_zero_ge_two (hHI : HomotopyInvarianceBundle)
    (hLES : PairExactnessBundle) (hEXC : ExcisionBundle)
    {Y : Type} [TopologicalSpace Y] (f : C(Sphere 0, Y)) {a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (k : ℕ) (hk : 2 ≤ k) :
    Subsingleton (RelSingCohomology (MappingCone f) (Aimg f a) k) := by
  let E := relCohomEquiv_sphere hHI hLES hEXC f ha0 hab hb1 k hk
  have hsub : Subsingleton (SingCohomology (Sphere 0) (k - 1)) := by
    obtain ⟨r, hr⟩ : ∃ r : ℕ, k - 1 = r + 1 := ⟨k - 2, by omega⟩
    rw [hr]
    exact subsingleton_singCohomology_sphere_zero_succ r
  exact subsingleton_of_linearEquiv (R := ZMod 2) E hsub

/-! ### Thickening `Yset` to `Aimg` -/

/-- The inclusion `Yset (rpQuot n) ⊆ Aimg (rpQuot n) (1/4)` induces cohomology isomorphisms:
`Aimg` deformation retracts onto the base `Yset` via `rho`. -/
lemma cohoInclBijective_Yset_Aimg (n : ℕ) :
    CohoInclBijective (Yset (rpQuot n)) (Aimg (rpQuot n) (1 / 4 : ℝ)) := by
  have ha0 : (0 : ℝ) < 1 / 4 := by norm_num
  have ha1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  have hAB : Yset (rpQuot n) ⊆ Aimg (rpQuot n) (1 / 4 : ℝ) :=
    fun _ hz => Or.inl hz
  let r : C(↥(Aimg (rpQuot n) (1 / 4 : ℝ)), ↥(Yset (rpQuot n))) :=
    ⟨rho (rpQuot n) ha0 ha1, rho_continuous (rpQuot n) ha0 ha1⟩
  have hri : ∀ x : ↥(Yset (rpQuot n)), r (subIncl hAB x) = x := by
    intro x
    exact rho_comp_incl (rpQuot n) ha0 ha1 x
  have hHom : Nonempty (ContinuousMap.Homotopy ((subIncl hAB).comp r)
      (ContinuousMap.id ↥(Aimg (rpQuot n) (1 / 4 : ℝ)))) := by
    refine ⟨?_⟩
    exact (homotopy_id_inclRho (rpQuot n) ha0 ha1).symm
  have hDR : IsDeformRetract (Yset (rpQuot n)) (Aimg (rpQuot n) (1 / 4 : ℝ)) :=
    ⟨hAB, r, hri, hHom⟩
  exact CohoInclBijective.of_deformRetract hDR hiBundle

/-- Transfer of relative cohomology from `(ℝP^{n+1}, ℝP^n)` to the mapping cone pair
`(MappingCone (rpQuot n), Yset (rpQuot n))`. -/
noncomputable def relEquiv_rpFin_mappingCone (n k : ℕ) :
    RelSingCohomology (RPFin (n + 1)) (rpEquator n) k ≃ₗ[ZMod 2]
      RelSingCohomology (MappingCone (rpQuot n)) (Yset (rpQuot n)) k := by
  let e := MappingConePair.homeoMappingConeRP n
  let hA := MappingConePair.homeoMappingConeRP_mapsTo_Yset n
  let hB := MappingConePair.homeoMappingConeRP_mapsTo_Yset_symm n
  exact LinearEquiv.ofBijective
    (relCohomologyMap e.toContinuousMap hA k)
    (bijective_relCohomologyMap_of_homeomorph hiBundle e hA hB k)

/-- Transfer of relative cohomology from `(ℝP^{n+1}, ℝP^n)` to the excised mapping cone pair
`(MappingCone (rpQuot n), Aimg (rpQuot n) (1/4))`. -/
noncomputable def relEquiv_rpFin_Aimg (n k : ℕ) :
    RelSingCohomology (RPFin (n + 1)) (rpEquator n) k ≃ₗ[ZMod 2]
      RelSingCohomology (MappingCone (rpQuot n)) (Aimg (rpQuot n) (1 / 4 : ℝ)) k := by
  exact (relEquiv_rpFin_mappingCone n k).trans
    (Classical.choice (thickenRelEquiv (Yset (rpQuot n)) (Aimg (rpQuot n) (1 / 4 : ℝ))
      (cohoInclBijective_Yset_Aimg n) hiBundle lesBundle k))

/-! ### The main result -/

/-- Card `M6C1B`: relative mod 2 cohomology of `(ℝP^{n+1}, ℝP^n)` is `ℤ₂` in degree
`n + 1` and vanishes in all other degrees. -/
theorem rel_cohomology : RpStepRel := by
  intro n k
  have ha0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hab : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hb1 : (1 / 2 : ℝ) < 1 := by norm_num
  constructor
  · intro hk
    subst hk
    let E := relEquiv_rpFin_Aimg n (n + 1)
    rw [E.finrank_eq]
    rcases n with _ | m
    · exact rel_X_finrank_one_zero hiBundle excBundle (rpQuot 0) ha0 hab hb1
    · exact rel_X_finrank_succ hiBundle lesBundle excBundle sphBundle (rpQuot (m + 1))
        ha0 hab hb1 (by omega)
  · intro hkne
    let E := relEquiv_rpFin_Aimg n k
    refine subsingleton_of_linearEquiv (R := ZMod 2) E ?_
    rcases n with _ | m
    · rcases k with _ | _ | r
      · exact rel_X_zero_subsingleton_all hiBundle excBundle (rpQuot 0) ha0 hab hb1
      · exact absurd rfl hkne
      · exact rel_X_subsingleton_zero_ge_two hiBundle lesBundle excBundle (rpQuot 0)
          ha0 hab hb1 (r + 2) (by omega)
    · have hkne' : k ≠ (m + 1) + 1 := by simpa using hkne
      exact rel_X_subsingleton_ne_succ hiBundle lesBundle excBundle sphBundle
        (rpQuot (m + 1)) ha0 hab hb1 (by omega) k hkne'

end

end HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Rel
