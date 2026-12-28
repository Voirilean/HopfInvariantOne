import HopfInvariantOne.Impl.Cohomology.TwoCell.Toolkit

/-!
# Access to the long exact sequence bundle
-/

namespace HopfInvariantOne.Impl.Cohomology.TwoCell

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open scoped Classical

noncomputable def lesDelta (hLES : PairExactnessBundle) :
    ∀ (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ),
      SingCohomology A n →ₗ[ZMod 2] RelSingCohomology X A (n + 1) :=
  Classical.choose hLES.long_exact_sequence_pair

lemma les_zero_injective (hLES : PairExactnessBundle)
    (X : Type) [TopologicalSpace X] (A : Set X) :
    Function.Injective (relToAbsMap X A 0) := by
  have hspec := Classical.choose_spec hLES.long_exact_sequence_pair
  exact (hspec X A).1

lemma les_range_relToAbs (hLES : PairExactnessBundle)
    (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    LinearMap.range (relToAbsMap X A n) =
      LinearMap.ker (cohomologyMap (subtypeIncl A) n) := by
  have hspec := Classical.choose_spec hLES.long_exact_sequence_pair
  exact ((hspec X A).2 n).1

lemma les_range_incl (hLES : PairExactnessBundle)
    (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    LinearMap.range (cohomologyMap (subtypeIncl A) n) =
      LinearMap.ker (lesDelta hLES X A n) := by
  have hspec := Classical.choose_spec hLES.long_exact_sequence_pair
  exact ((hspec X A).2 n).2.1

lemma les_range_delta (hLES : PairExactnessBundle)
    (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    LinearMap.range (lesDelta hLES X A n) =
      LinearMap.ker (relToAbsMap X A (n + 1)) := by
  have hspec := Classical.choose_spec hLES.long_exact_sequence_pair
  exact ((hspec X A).2 n).2.2
