import HopfInvariantOne.Impl.Cohomology.TwoCell.Maps

/-!
# Excision identification of the relative cohomology of the mapping cone

Using the excision bundle `hEXC`, the relative cohomology
`H^k(MappingCone f, S^m ∪ {|x| ≥ a})` is identified with the relative
cohomology of the pair `(DbSet, {a ≤ |x| ≤ b})`.
-/

namespace HopfInvariantOne.Impl.Cohomology.TwoCell

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.CohomologyBundles
open scoped Classical

variable {p : ℕ} {Y : Type} [TopologicalSpace Y]

lemma mapsTo_homeomorph_DbSet_ballImg (f : C(Sphere p, Y)) {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb1 : b < 1) :
    Set.MapsTo (homeomorph_DbSet_ballImg (p := p) (Y := Y) f hb1).toContinuousMap
      {x : DbSet p b | a ≤ ‖x.1.1‖} {z : ballImg f b | z.1 ∈ Aimg f a} := by
  intro x hx
  change mappingConeInl f x.1 ∈ Aimg f a
  rw [mem_Aimg_iff_of_inl f ha0 ha1]
  exact hx

lemma mapsTo_symm_homeomorph_DbSet_ballImg (f : C(Sphere p, Y)) {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb1 : b < 1) :
    Set.MapsTo (homeomorph_DbSet_ballImg (p := p) (Y := Y) f hb1).symm.toContinuousMap
      {z : ballImg f b | z.1 ∈ Aimg f a} {x : DbSet p b | a ≤ ‖x.1.1‖} := by
  intro z hz
  -- Let x be the preimage of z under the homeomorphism
  let e := homeomorph_DbSet_ballImg (p := p) (Y := Y) f hb1
  let x : DbSet p b := e.symm z
  have hxval : mappingConeInl f x.1 = z.1 := by
    have h := e.apply_symm_apply z
    exact congrArg Subtype.val h
  have hzmem : mappingConeInl f x.1 ∈ Aimg f a := by
    rw [hxval]; exact hz
  have hxle : a ≤ ‖x.1.1‖ := (mem_Aimg_iff_of_inl f ha0 ha1 x.1).mp hzmem
  simpa using hxle

/-- The linear equivalence from excision identifying
`H^k(MappingCone f, Aimg f a)` with `H^k(DbSet p b, {a ≤ |x|})`. -/
noncomputable def relEquiv_excision (hHI : HomotopyInvarianceBundle)
    (hEXC : ExcisionBundle) (f : C(Sphere p, Y)) {a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (n : ℕ) :
    RelSingCohomology (MappingCone f) (Aimg f a) n ≃ₗ[ZMod 2]
      RelSingCohomology (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} n := by
  have ha1 : a ≤ 1 := le_of_lt (lt_trans hab hb1)
  have hb0 : 0 < b := lt_trans ha0 hab
  let X := MappingCone f
  let U : Set X := (ballImg f b)ᶜ
  let A : Set X := Aimg f a
  have hclosure : closure U ⊆ interior A :=
    closure_compl_ballImg_subset_interior_Aimg f ha0 hab hb1
  -- excision map
  let L3 : RelSingCohomology X A n ≃ₗ[ZMod 2]
      RelSingCohomology (↑(Uᶜ : Set X)) {x : ↑(Uᶜ : Set X) | (x : X) ∈ A} n :=
    LinearEquiv.ofBijective
      (relCohomologyMap (subtypeIncl (Uᶜ : Set X)) (fun x hx => hx) n)
      (hEXC.excision U A hclosure n)
  -- trivial homeomorphism between the double complement and ballImg
  let e1 : ↑(Uᶜ : Set X) ≃ₜ ↑(ballImg f b : Set X) :=
    Homeomorph.setCongr (by simp [U])
  have hA1 : Set.MapsTo e1.toContinuousMap
      {x : ↑(Uᶜ : Set X) | (x : X) ∈ A} {z : ↑(ballImg f b : Set X) | (z : X) ∈ A} := by
    intro x hx
    exact hx
  have hB1 : Set.MapsTo e1.symm.toContinuousMap
      {z : ↑(ballImg f b : Set X) | (z : X) ∈ A} {x : ↑(Uᶜ : Set X) | (x : X) ∈ A} := by
    intro z hz
    exact hz
  let L2 : RelSingCohomology (↑(ballImg f b : Set X))
        {z : ↑(ballImg f b : Set X) | (z : X) ∈ A} n ≃ₗ[ZMod 2]
      RelSingCohomology (↑(Uᶜ : Set X)) {x : ↑(Uᶜ : Set X) | (x : X) ∈ A} n :=
    LinearEquiv.ofBijective
      (relCohomologyMap e1.toContinuousMap hA1 n)
      (bijective_relCohomologyMap_of_homeomorph hHI e1 hA1 hB1 n)
  -- the pair homeomorphism `(DbSet, {a≤|x|}) ≅ (ballImg, Aimg∩ballImg)`
  let eD := homeomorph_DbSet_ballImg (p := p) (Y := Y) f hb1
  have hP : Set.MapsTo eD.toContinuousMap
      {x : DbSet p b | a ≤ ‖x.1.1‖} {z : ballImg f b | z.1 ∈ Aimg f a} :=
    mapsTo_homeomorph_DbSet_ballImg f ha0 ha1 hb1
  have hQ : Set.MapsTo eD.symm.toContinuousMap
      {z : ballImg f b | z.1 ∈ Aimg f a} {x : DbSet p b | a ≤ ‖x.1.1‖} :=
    mapsTo_symm_homeomorph_DbSet_ballImg f ha0 ha1 hb1
  let Lpair : RelSingCohomology (↑(ballImg f b : Set X))
        {z : ↑(ballImg f b : Set X) | (z : X) ∈ A} n ≃ₗ[ZMod 2]
      RelSingCohomology (DbSet p b) {x : DbSet p b | a ≤ ‖x.1.1‖} n :=
    LinearEquiv.ofBijective
      (relCohomologyMap eD.toContinuousMap hP n)
      (bijective_relCohomologyMap_of_homeomorph hHI eD hP hQ n)
  exact L3.trans (L2.symm.trans Lpair)
