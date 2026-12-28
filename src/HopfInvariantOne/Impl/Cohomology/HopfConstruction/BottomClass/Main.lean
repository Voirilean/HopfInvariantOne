import HopfInvariantOne.Specs.BottomClassAux
import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.HopfConstructionAux
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Embedding.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.DiskRel.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ConeRel.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Homeomorph

/-!
# Reduction of `M3H2`: existence of a bottom-cell generator

Assembles the closed embedding of `S^n ↪ M_f`, vanishing of
`H^n(D^{2n}, S^{2n-1})` and `H^{n+1}(D^{2n}, S^{2n-1})`, and the relative
isomorphism induced by the characteristic map, then reads the pair LES of
`(M_f, S^n)` (Adams 1960, §1.1, p. 21; Eilenberg–Steenrod [15]).
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.BottomClassAux
open HopfInvariantOne.Impl.Cohomology.SphereCoho

/-- A homeomorphism induces a linear equivalence on mod 2 singular cohomology. -/
noncomputable def cohomologyMap_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) :
    SingCohomology Y n ≃ₗ[ZMod 2] SingCohomology X n :=
  LinearEquiv.ofLinear (cohomologyMap (e : C(X, Y)) n) (cohomologyMap (e.symm : C(Y, X)) n)
    (by
      rw [← cohomologyMap_comp]
      have h : ((e.symm : C(Y, X)).comp (e : C(X, Y))) = ContinuousMap.id X := by
        ext x
        simp
      rw [h, cohomologyMap_id])
    (by
      rw [← cohomologyMap_comp]
      have h : ((e : C(X, Y)).comp (e.symm : C(Y, X))) = ContinuousMap.id Y := by
        ext y
        simp
      rw [h, cohomologyMap_id])

/-- Homeomorphism from a space onto the range of an embedding. -/
noncomputable def embeddingHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsEmbedding f) : X ≃ₜ Set.range f where
  toEquiv := Equiv.ofInjective f hf.injective
  continuous_toFun := hf.continuous.subtype_mk _
  continuous_invFun := by
    rw [hf.toIsInducing.continuous_iff]
    refine continuous_subtype_val.congr ?_
    intro y
    exact (Equiv.apply_ofInjective_symm hf.injective y).symm

/-- Card `M3H2` contract: a class `u ∈ H^n(M_f; ℤ₂)` restricting nontrivially to `S^n`. -/
theorem exists_bottomClass
    (hHI : HomotopyInvarianceBundle)
    (hLES : PairExactnessBundle)
    (hEXC : ExcisionBundle)
    (hSPH : SphereCohomologyBundle)
    (hCELL : TwoCellCohomologyBundle)
    (n : ℕ) (hn : 2 ≤ n)
    (f : C(Sphere (2 * n - 1), Sphere n)) :
    ∃ u : SingCohomology (MappingCone f) n, RestrictsToBottomCell n f u := by
  let _ := hCELL
  have hEmb : BottomCellClosedEmbedding n f :=
    Embedding.closedEmbedding n f
  have hDisk : DiskSphereRelVanishing n :=
    DiskRel.vanishing hHI hLES hSPH n hn
  have hRel : MappingConeDiskRelEquiv n f :=
    ConeRel.relEquiv hHI hLES hEXC n hn f
  let A : Set (MappingCone f) := bottomSet n f
  haveI : Subsingleton (RelSingCohomology (ClosedBall (coneDiskDim n)) (diskBoundary n) n) :=
    hDisk.1
  haveI : Subsingleton (RelSingCohomology (ClosedBall (coneDiskDim n)) (diskBoundary n) (n + 1)) :=
    hDisk.2
  haveI : Subsingleton (RelSingCohomology (MappingCone f) A n) :=
    (Classical.choice (hRel.equiv n)).injective.subsingleton
  haveI : Subsingleton (RelSingCohomology (MappingCone f) A (n + 1)) :=
    (Classical.choice (hRel.equiv (n + 1))).injective.subsingleton
  rcases hLES.long_exact_sequence_pair with ⟨δ, hδ⟩
  have hpair := (hδ (MappingCone f) A).2 n
  have hδzero : δ (MappingCone f) A n = 0 :=
    Subsingleton.elim _ _
  have hsurj : Function.Surjective (cohomologyMap (subtypeIncl A) n) := by
    rw [← LinearMap.range_eq_top, hpair.2.1, hδzero, LinearMap.ker_zero]
  have hfin : Module.finrank (ZMod 2) (SingCohomology (Sphere n) n) = 1 :=
    (hSPH.sphere n (by omega) n).1 (Or.inr rfl)
  haveI : Module.Finite (ZMod 2) (SingCohomology (Sphere n) n) :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact Nat.zero_lt_one)
  have hns : ¬ Subsingleton (SingCohomology (Sphere n) n) := by
    intro hs
    haveI := hs
    have hz : Module.finrank (ZMod 2) (SingCohomology (Sphere n) n) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  haveI : Nontrivial (SingCohomology (Sphere n) n) :=
    not_subsingleton_iff_nontrivial.mp hns
  obtain ⟨v, hv⟩ := exists_ne (0 : SingCohomology (Sphere n) n)
  let e : Sphere n ≃ₜ A := embeddingHomeomorph hEmb.isEmbedding
  let w : SingCohomology A n := cohomologyMap (e.symm : C(A, Sphere n)) n v
  have hw : w ≠ 0 := by
    intro hw0
    have hinj : Function.Injective (cohomologyMap (e.symm : C(A, Sphere n)) n) :=
      (cohomologyMap_homeomorph e.symm n).injective
    exact hv (hinj (by simpa [w] using hw0))
  obtain ⟨u, hu⟩ := hsurj w
  refine ⟨u, ?_⟩
  change cohomologyMap (mappingConeInr f) n u ≠ 0
  have hcomp :
      mappingConeInr f =
        (subtypeIncl A).comp (e : C(Sphere n, A)) := by
    ext x
    rfl
  have hpull :
      cohomologyMap (mappingConeInr f) n u =
        cohomologyMap (e : C(Sphere n, A)) n w := by
    rw [hcomp, cohomologyMap_comp, LinearMap.comp_apply, hu]
  intro hzero
  have hinj : Function.Injective (cohomologyMap (e : C(Sphere n, A)) n) :=
    (cohomologyMap_homeomorph e n).injective
  have hw0 : w = 0 := hinj (by simpa [hpull] using hzero)
  exact hw hw0

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass
