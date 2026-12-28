import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.TripleIndex
import HopfInvariantOne.Impl.ExtCobar.Part3Rel1
import HopfInvariantOne.Impl.ExtCobar.Part3Rel2
import HopfInvariantOne.Impl.ExtCobar.Part3Nonzero
import HopfInvariantOne.Impl.ExtCobar.Part3Indep
import HopfInvariantOne.Impl.ExtCobar.Part3Separation
import HopfInvariantOne.Impl.ExtCobar.Part3WeightMult
import Mathlib.LinearAlgebra.Dimension.Finrank

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.TripleIndex

namespace HopfInvariantOne.Impl.ExtCobar.Part3

theorem theorem_2_5_1_part3 :
    (∀ i : ℕ,
      cobarCup 1 2 (hClass (i + 2)) (cobarCup 1 1 (hClass i) (hClass i)) =
      cobarCup 1 2 (hClass (i + 1)) (cobarCup 1 1 (hClass (i + 1)) (hClass (i + 1)))) ∧
    (∀ i : ℕ,
      cobarCup 1 2 (hClass (i + 2)) (cobarCup 1 1 (hClass (i + 2)) (hClass i)) = 0) ∧
    LinearIndependent (ZMod 2)
      (fun t : { t : ℕ × ℕ × ℕ //
          t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
          t.2.1 ≠ t.1 + 1 ∧ t.2.2 ≠ t.2.1 + 1 ∧
          ¬ (t.2.1 = t.1 ∧ t.2.2 = t.1 + 2) ∧
          ¬ (t.2.1 = t.1 + 2 ∧ t.2.2 = t.1 + 2) } =>
        cobarCup 1 2 (hClass t.1.2.2) (cobarCup 1 1 (hClass t.1.2.1) (hClass t.1.1))) ∧
    (∀ k : ℕ, 3 ≤ k →
      cobarCup 1 2 (hClass k) (cobarCup 1 1 (hClass k) (hClass 0)) ≠ 0) := by
  have hrel1 :
      ∀ i : ℕ,
        cobarCup 1 2 (hClass (i + 2)) (cobarCup 1 1 (hClass i) (hClass i)) =
        cobarCup 1 2 (hClass (i + 1)) (cobarCup 1 1 (hClass (i + 1)) (hClass (i + 1))) :=
    HopfInvariantOne.Impl.ExtCobar.Part3Rel1.theorem_rel1
  have hrel2 :
      ∀ i : ℕ,
        cobarCup 1 2 (hClass (i + 2)) (cobarCup 1 1 (hClass (i + 2)) (hClass i)) = 0 :=
    HopfInvariantOne.Impl.ExtCobar.Part3Rel2.theorem_rel2
  have hnonzero : ∀ t : TripleIdx, tripleClass t ≠ 0 :=
    HopfInvariantOne.Impl.ExtCobar.Part3Nonzero.theorem_nonzero
  have hsep :
      ∀ s t : TripleIdx, s ≠ t → tripleWeight s = tripleWeight t →
        tripleClass s ≠ tripleClass t :=
    HopfInvariantOne.Impl.ExtCobar.Part3Separation.theorem_separation
  have hmult :
      ∀ s t u : TripleIdx, tripleWeight s = tripleWeight t →
        tripleWeight s = tripleWeight u → s = t ∨ s = u ∨ t = u :=
    HopfInvariantOne.Impl.ExtCobar.Part3WeightMult.theorem_weight_mult
  have hindep : LinearIndependent (ZMod 2) tripleClass :=
    HopfInvariantOne.Impl.ExtCobar.Part3Indep.theorem_indep hnonzero hsep hmult
  refine ⟨hrel1, hrel2, hindep, ?_⟩
  intro k hk
  have hmem : AllowedTriple (0, k, k) := by
    unfold AllowedTriple
    dsimp only
    omega
  have hne := LinearIndependent.ne_zero (R := ZMod 2) (v := tripleClass)
    ⟨(0, k, k), hmem⟩ hindep
  exact hne

end HopfInvariantOne.Impl.ExtCobar.Part3
