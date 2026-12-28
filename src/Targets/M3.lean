import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Impl.Cohomology.Main
import Mathlib.Topology.Homotopy.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology

theorem verify_m3_homotopy_invariance {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : ContinuousMap.Homotopy f g) (n : ℕ) :
    cohomologyMap f n = cohomologyMap g n :=
  HopfInvariantOne.Impl.Cohomology.Main.homotopy_invariance h n

theorem verify_m3_long_exact_sequence_pair :
    ∃ δ : ∀ (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ),
        SingCohomology A n →ₗ[ZMod 2] RelSingCohomology X A (n + 1),
      ∀ (X : Type) [TopologicalSpace X] (A : Set X),
        Function.Injective (relToAbsMap X A 0) ∧
        ∀ n : ℕ,
          LinearMap.range (relToAbsMap X A n) =
            LinearMap.ker (cohomologyMap (subtypeIncl A) n) ∧
          LinearMap.range (cohomologyMap (subtypeIncl A) n) =
            LinearMap.ker (δ X A n) ∧
          LinearMap.range (δ X A n) =
            LinearMap.ker (relToAbsMap X A (n + 1)) :=
  HopfInvariantOne.Impl.Cohomology.Main.long_exact_sequence_pair

theorem verify_m3_excision {X : Type} [TopologicalSpace X] (U A : Set X)
    (hUA : closure U ⊆ interior A) (n : ℕ) :
    Function.Bijective
      (relCohomologyMap (X := ↑(Uᶜ : Set X)) (Y := X)
        (A := { x : ↑(Uᶜ : Set X) | (x : X) ∈ A }) (B := A)
        (subtypeIncl (Uᶜ : Set X)) (fun _ hx => hx) n) :=
  HopfInvariantOne.Impl.Cohomology.Main.excision U A hUA n

theorem verify_m3_cupProduct_ring :
    (∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (f : C(X, Y)) (p q : ℕ) (x : SingCohomology Y p) (y : SingCohomology Y q),
      cohomologyMap f (p + q) (cupProduct p q x y) =
        cupProduct p q (cohomologyMap f p x) (cohomologyMap f q y)) ∧
    (∀ (X : Type) [TopologicalSpace X] (p : ℕ) (x : SingCohomology X p),
      cupProduct 0 p (cohomologyOne X) x = cohomologyCast (Nat.zero_add p).symm x ∧
      cupProduct p 0 x (cohomologyOne X) = x) ∧
    (∀ (X : Type) [TopologicalSpace X] (p q r : ℕ)
      (x : SingCohomology X p) (y : SingCohomology X q) (z : SingCohomology X r),
      cupProduct (p + q) r (cupProduct p q x y) z =
        cohomologyCast (Nat.add_assoc p q r).symm
          (cupProduct p (q + r) x (cupProduct q r y z))) ∧
    (∀ (X : Type) [TopologicalSpace X] (p q : ℕ)
      (x : SingCohomology X p) (y : SingCohomology X q),
      cupProduct p q x y = cohomologyCast (Nat.add_comm q p) (cupProduct q p y x)) :=
  ⟨fun f p q x y => HopfInvariantOne.Impl.Cohomology.Main.cupProduct_natural f p q x y,
   fun X _ p x => HopfInvariantOne.Impl.Cohomology.Main.cupProduct_one X p x,
   fun X _ p q r x y z => HopfInvariantOne.Impl.Cohomology.Main.cupProduct_assoc X p q r x y z,
   fun X _ p q x y => HopfInvariantOne.Impl.Cohomology.Main.cupProduct_comm X p q x y⟩

theorem verify_m3_sphere_and_two_cell_cohomology :
    (∀ (n : ℕ), 1 ≤ n → ∀ k : ℕ,
      (k = 0 ∨ k = n → Module.finrank (ZMod 2) (SingCohomology (Sphere n) k) = 1) ∧
      (k ≠ 0 → k ≠ n → Subsingleton (SingCohomology (Sphere n) k))) ∧
    (∀ (m n : ℕ), 1 ≤ m → 2 ≤ n → ∀ (f : C(Sphere (m + n - 1), Sphere m)) (k : ℕ),
      (k = 0 ∨ k = m ∨ k = m + n →
        Module.finrank (ZMod 2) (SingCohomology (MappingCone f) k) = 1) ∧
      (k ≠ 0 → k ≠ m → k ≠ m + n → Subsingleton (SingCohomology (MappingCone f) k))) :=
  ⟨fun n hn k => HopfInvariantOne.Impl.Cohomology.Main.sphere_cohomology n hn k,
   fun m n hm hn f k => HopfInvariantOne.Impl.Cohomology.Main.two_cell_mappingCone_cohomology m n hm hn f k⟩

theorem verify_m3_hopf_construction_reduction (n : ℕ) (hn : 2 ≤ n)
    (h : IsHSpace (Sphere (n - 1))) :
    ∃ (f : C(Sphere (2 * n - 1), Sphere n)) (u : SingCohomology (MappingCone f) n),
      cupProduct n n u u ≠ 0 :=
  HopfInvariantOne.Impl.Cohomology.Main.hopf_construction_reduction n hn h
