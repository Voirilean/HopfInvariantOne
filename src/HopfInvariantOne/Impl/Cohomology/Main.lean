import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.Excision.Main
import HopfInvariantOne.Impl.Cohomology.CupStruct.Main
import HopfInvariantOne.Impl.Cohomology.CupComm.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.Main

/-!
# Assembly of milestone `M3`

This module is the *reduction layer* of the flat proof-carrying split of the milestone
card `M3` (*Mod 2 Singular Cohomology Ring, 2-Cell Complexes & Hopf Construction*,
Adams 1960, §1.1). It assembles the seven blocks of the milestone from the
independently proved `PROOF` child cards:

| child card | provides |
| --- | --- |
| `M3A` | `HomotopyInvarianceBundle` (homotopy invariance, ES property 1) |
| `M3B` | `PairExactnessBundle` (long exact sequence of a pair, ES property 2) |
| `M3C` | `ExcisionBundle` (excision, ES property 3) |
| `M3D` | `CupStructBundle` (cup product naturality / unit / associativity) |
| `M3E` | `CupCommBundle` (graded commutativity of the cup product) |
| `M3F` | `SphereCohomologyBundle` (`H*(S^n; ℤ₂)`, from `M3A`, `M3B`, `M3C`) |
| `M3G` | `TwoCellCohomologyBundle` (`H*(S^m ∪_f E^{m+n}; ℤ₂)`, from `M3A`–`M3C`, `M3F`) |
| `M3H` | `HopfConstructionBundle` (Hopf construction reduction, from `M3A`–`M3G`) |

Every theorem below is a direct instantiation of the corresponding shared hypothesis
bundle of `HopfInvariantOne.Specs.CohomologyBundles`; no new mathematics happens here.
-/

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles

namespace HopfInvariantOne.Impl.Cohomology.Main

/-- The homotopy invariance bundle, proved by child card `M3A`. -/
private theorem hiBundle : HomotopyInvarianceBundle :=
  HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle

/-- The pair long-exact-sequence bundle, proved by child card `M3B`. -/
private theorem lesBundle : PairExactnessBundle :=
  HopfInvariantOne.Impl.Cohomology.PairLES.bundle

/-- The excision bundle, proved by child card `M3C`. -/
private theorem excBundle : ExcisionBundle :=
  HopfInvariantOne.Impl.Cohomology.Excision.bundle

/-- The cup product structure bundle, proved by child card `M3D`. -/
private theorem cupsBundle : CupStructBundle :=
  HopfInvariantOne.Impl.Cohomology.CupStruct.bundle

/-- The cup product commutativity bundle, proved by child card `M3E`. -/
private theorem cupcBundle : CupCommBundle :=
  HopfInvariantOne.Impl.Cohomology.CupComm.bundle

/-- The sphere cohomology bundle, proved by child card `M3F` from `M3A`, `M3B`, `M3C`. -/
private theorem sphBundle : SphereCohomologyBundle :=
  HopfInvariantOne.Impl.Cohomology.SphereCoho.bundle hiBundle lesBundle excBundle

/-- The 2-cell cohomology bundle, proved by child card `M3G` from `M3A`–`M3C`, `M3F`. -/
private theorem cellBundle : TwoCellCohomologyBundle :=
  HopfInvariantOne.Impl.Cohomology.TwoCell.bundle hiBundle lesBundle excBundle sphBundle

/-- The Hopf construction bundle, proved by child card `M3H` from `M3A`–`M3G`. -/
private theorem hopfBundle : HopfConstructionBundle :=
  HopfInvariantOne.Impl.Cohomology.HopfConstruction.bundle hiBundle lesBundle excBundle
    cupsBundle cupcBundle sphBundle cellBundle

/-- Homotopy invariance of mod 2 singular cohomology (Adams 1960, §1.1, ES property 1). -/
theorem homotopy_invariance {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : ContinuousMap.Homotopy f g) (n : ℕ) :
    cohomologyMap f n = cohomologyMap g n :=
  hiBundle.homotopy_invariance h n

/-- The long exact cohomology sequence of a pair `(X, A)` (Adams 1960, §1.1, ES property 2). -/
theorem long_exact_sequence_pair :
    ∃ δ : ∀ (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ),
        SingCohomology A n →ₗ[ZMod 2] RelSingCohomology X A (n + 1),
      ∀ (X : Type) [TopologicalSpace X] (A : Set X),
        Function.Injective (relToAbsMap X A 0) ∧
        ∀ n : ℕ,
          LinearMap.range (relToAbsMap X A n) =
            LinearMap.ker (cohomologyMap (subtypeIncl A) n) ∧
          LinearMap.range (cohomologyMap (subtypeIncl A) n) = LinearMap.ker (δ X A n) ∧
          LinearMap.range (δ X A n) = LinearMap.ker (relToAbsMap X A (n + 1)) :=
  lesBundle.long_exact_sequence_pair

/-- Excision for mod 2 singular cohomology (Adams 1960, §1.1, ES property 3). -/
theorem excision {X : Type} [TopologicalSpace X] (U A : Set X)
    (hUA : closure U ⊆ interior A) (n : ℕ) :
    Function.Bijective
      (relCohomologyMap (X := ↑(Uᶜ : Set X)) (Y := X)
        (A := { x : ↑(Uᶜ : Set X) | (x : X) ∈ A }) (B := A)
        (subtypeIncl (Uᶜ : Set X)) (fun _ hx => hx) n) :=
  excBundle.excision U A hUA n

/-- Naturality of the Alexander–Whitney cup product. -/
theorem cupProduct_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (p q : ℕ) (x : SingCohomology Y p) (y : SingCohomology Y q) :
    cohomologyMap f (p + q) (cupProduct p q x y) =
      cupProduct p q (cohomologyMap f p x) (cohomologyMap f q y) :=
  cupsBundle.natural f p q x y

/-- Unit property for the cup product. -/
theorem cupProduct_one (X : Type) [TopologicalSpace X] (p : ℕ)
    (x : SingCohomology X p) :
    cupProduct 0 p (cohomologyOne X) x = cohomologyCast (Nat.zero_add p).symm x ∧
      cupProduct p 0 x (cohomologyOne X) = x :=
  cupsBundle.unit X p x

/-- Associativity of the cup product. -/
theorem cupProduct_assoc (X : Type) [TopologicalSpace X] (p q r : ℕ)
    (x : SingCohomology X p) (y : SingCohomology X q) (z : SingCohomology X r) :
    cupProduct (p + q) r (cupProduct p q x y) z =
      cohomologyCast (Nat.add_assoc p q r).symm
        (cupProduct p (q + r) x (cupProduct q r y z)) :=
  cupsBundle.assoc X p q r x y z

/-- Graded commutativity of the cup product over `ℤ₂`. -/
theorem cupProduct_comm (X : Type) [TopologicalSpace X] (p q : ℕ)
    (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p q x y = cohomologyCast (Nat.add_comm q p) (cupProduct q p y x) :=
  cupcBundle.comm X p q x y

/-- The mod 2 cohomology of the sphere `S^n` for `n ≥ 1`. -/
theorem sphere_cohomology (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (k = 0 ∨ k = n → Module.finrank (ZMod 2) (SingCohomology (Sphere n) k) = 1) ∧
      (k ≠ 0 → k ≠ n → Subsingleton (SingCohomology (Sphere n) k)) :=
  sphBundle.sphere n hn k

/-- The mod 2 cohomology of the 2-cell complex `S^m ∪_f E^{m+n}` for `m ≥ 1`, `n ≥ 2`. -/
theorem two_cell_mappingCone_cohomology (m n : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n)
    (f : C(Sphere (m + n - 1), Sphere m)) (k : ℕ) :
    (k = 0 ∨ k = m ∨ k = m + n →
      Module.finrank (ZMod 2) (SingCohomology (MappingCone f) k) = 1) ∧
      (k ≠ 0 → k ≠ m → k ≠ m + n → Subsingleton (SingCohomology (MappingCone f) k)) :=
  cellBundle.two_cell m n hm hn f k

/-- The Hopf construction reduction (Adams 1960, §1.1, Theorem 1.1.1(d) reduction):
for `n ≥ 2`, if `S^{n-1}` is an `H`-space then there is `f : S^{2n-1} → S^n` and a class
`u ∈ H^n(MappingCone f; ℤ₂)` with `u ⌣ u ≠ 0`. -/
theorem hopf_construction_reduction (n : ℕ) (hn : 2 ≤ n)
    (h : IsHSpace (Sphere (n - 1))) :
    ∃ (f : C(Sphere (2 * n - 1), Sphere n)) (u : SingCohomology (MappingCone f) n),
      cupProduct n n u u ≠ 0 :=
  hopfBundle.hopf n hn h

end HopfInvariantOne.Impl.Cohomology.Main
