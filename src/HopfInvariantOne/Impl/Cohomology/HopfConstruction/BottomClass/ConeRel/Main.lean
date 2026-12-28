import HopfInvariantOne.Specs.BottomClassAux
import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.DiskCollar.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ConeCollar.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ConeExcision.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ExcisedPair.Main

/-!
# Relative Excision Isomorphism `H^*(M_f, S^n) ≃ H^*(D^{2n}, S^{2n-1})` (Card `M3H2C`)

For `n ≥ 2` and any continuous attaching map `f : S^{2n-1} → S^n`, write `M_f = S^n ∪_f D^{2n}`
for the mapping cone and `S^n = bottomSet n f` for the image of `mappingConeInr f`. Then the
characteristic map of the attached `2n`-cell identifies the relative mod 2 singular cohomology
of the pair `(M_f, S^n)` with that of the pair `(D^{2n}, S^{2n-1})`
(J. F. Adams, *On the non-existence of elements of Hopf invariant one*, Annals of Math. 72
(1960), §1.1, p. 21, citing Eilenberg–Steenrod [15]; the excision argument is
Hatcher, *Algebraic Topology*, Prop. 2.22).

## Reduction architecture (flat split into five independent contracts)

Writing `A = bottomSet n f`, `N = coneCollar n f` for the closed collar of the bottom cell and
`U = coneOpen n f` for the excisable open set, the isomorphism is assembled as

`H^*(M_f, A) ≃ H^*(M_f, N) ≃ H^*(M_f ∖ U, N ∖ U) ≃ H^*(D^{2n}, diskCollar n) ≃ H^*(D^{2n}, S^{2n-1})`,

where

* the first and last arrows are the *thickening* isomorphisms `Thicken.thickenRelEquiv`, because
  `S^n` is a strong deformation retract of the cone collar (`ConeCollar.coneCollarCohoInclBijective`)
  and `S^{2n-1}` is a strong deformation retract of the disk collar
  (`DiskCollar.diskCollarCohoInclBijective`);
* the second arrow is excision `ConeExcision.coneExcisionEquiv` for the pair `(M_f, N)`, valid
  since `closure U ⊆ interior N`;
* the third arrow `ExcisedPair.excisedPairEquiv` identifies the excised cone pair with the
  excised disk pair through the characteristic map (a homeomorphism of pairs) and then applies
  disk-side excision.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ConeRel

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.BottomClassAux
open HopfInvariantOne.Specs.ConeRelAux

/-- **Relative excision isomorphism** (card `M3H2C`): for every `n ≥ 2` and
`f : S^{2n-1} → S^n`, the relative mod 2 singular cohomology of the pair `(M_f, S^n)` is
linearly equivalent to that of the pair `(D^{2n}, S^{2n-1})`. -/
theorem relEquiv
    (hHI : HomotopyInvarianceBundle) (hLES : PairExactnessBundle) (hEXC : ExcisionBundle)
    (n : ℕ) (_hn : 2 ≤ n)
    (f : C(Sphere (2 * n - 1), Sphere n)) :
    MappingConeDiskRelEquiv n f := by
  refine ⟨fun k => ?_⟩
  obtain ⟨e₁⟩ := HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken.thickenRelEquiv
    (bottomSet n f) (coneCollar n f)
    (HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ConeCollar.coneCollarCohoInclBijective n f hHI)
    hHI hLES k
  obtain ⟨e₂⟩ := HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ConeExcision.coneExcisionEquiv
    hEXC n f k
  obtain ⟨e₃⟩ := HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ExcisedPair.excisedPairEquiv
    hEXC n f k
  obtain ⟨e₄⟩ := HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken.thickenRelEquiv
    (diskBoundary n) (diskCollar n)
    (HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.DiskCollar.diskCollarCohoInclBijective n hHI)
    hHI hLES k
  exact ⟨e₁.trans (e₂.trans (e₃.trans e₄.symm))⟩

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ConeRel
