import HopfInvariantOne.Specs.Chapter2ExtCorrected
import HopfInvariantOne.Specs.Chapter2ExtBundles
import HopfInvariantOne.Impl.Chapter2Ext.Basic
import HopfInvariantOne.Impl.Chapter2Ext.Grading
import HopfInvariantOne.Impl.Chapter2Ext.NullPair
import HopfInvariantOne.Impl.Chapter2Ext.NullTriple
import HopfInvariantOne.Impl.Chapter2Ext.Representatives
import HopfInvariantOne.Impl.Chapter2Ext.SpanOne
import HopfInvariantOne.Impl.Chapter2Ext.SpanTwo
import HopfInvariantOne.Impl.Chapter2Ext.Independence

/-!
# Assembly of Adams (1960), Theorem 2.6.2, corrected internal degrees (card `M8`)

This is the reduction file of the flat split of milestone `M8`. It assembles the eight
parallel `PROOF` children:

* `M8A` `Basic.lean`: cochain calculus of `C^*(M(k)*)`;
* `M8B` `Grading.lean`: internal-degree direct-sum gradings;
* `M8C` `NullPair.lean`: primitive of `h_{k-1} h_k = 0` in `H²(A)`;
* `M8D` `NullTriple.lean`: primitive of `h_{k-2} h_k² = 0` in `H³(A)`;
* `M8E` `Representatives.lean`: the `i₂*`-preimage representatives `pre1`, `pre2`, `pre2'`;
* `M8F` `SpanOne.lean`: spanning of `Ext¹` below `3·2^k`;
* `M8G` `SpanTwo.lean`: spanning of `Ext²` below `3·2^k`;
* `M8H` `Independence.lean`: linear independence of both families modulo coboundaries.
-/

open scoped TensorProduct
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.Chapter2ExtCorrected
open HopfInvariantOne.Specs.Chapter2ExtBundles

namespace HopfInvariantOne.Impl.Chapter2Ext.Main

/-- Adams 1960, Theorem 2.6.2 (p. 51) in the coefficient cobar complex, with the
internal degrees corrected by the shifts `deg m₂* = 2^k` and `deg m₃* = 2^{k+1}`
(see `Specs.Chapter2ExtCorrected`). -/
theorem theorem262 (k : ℕ) (hk : 2 ≤ k) :
    HopfInvariantOne.Specs.Chapter2ExtCorrected.Theorem262StatementCorrected k hk := by
  classical
  have hB : Basic k := HopfInvariantOne.Impl.Chapter2Ext.Basic.basic k hk
  have hG : Grading k := HopfInvariantOne.Impl.Chapter2Ext.Grading.grading k hk
  obtain ⟨hNP⟩ := HopfInvariantOne.Impl.Chapter2Ext.NullPair.exists_pair k hk
  obtain ⟨hNT⟩ := HopfInvariantOne.Impl.Chapter2Ext.NullTriple.exists_triple k hk
  obtain ⟨r⟩ := HopfInvariantOne.Impl.Chapter2Ext.Representatives.representatives
    k hk hB hG hNP hNT
  refine ⟨packData k r, ?_⟩
  refine
    { jHi_cocycle := hB.jHi_cocycle
      jPair_cocycle := hB.jPair_cocycle
      pre1_cocycle := r.p1.cocycle
      pre1_degree := r.p1.degree
      pre2_cocycle := r.p2.cocycle
      pre2_degree := r.p2.degree
      pre2'_cocycle := r.p3.cocycle
      pre2'_degree := r.p3.degree
      pre1_image := ?_
      pre2_image := ?_
      pre2'_image := ?_
      span1 := ?_
      span2 := ?_
      indep1 := ?_
      indep2 := ?_ }
  · refine ⟨0, ?_⟩
    simpa using r.p1.image
  · intro i
    refine ⟨0, ?_⟩
    simpa using r.p2.image i
  · refine ⟨0, ?_⟩
    simpa using r.p3.image
  · exact HopfInvariantOne.Impl.Chapter2Ext.SpanOne.span1 k hk hB hG r
  · exact HopfInvariantOne.Impl.Chapter2Ext.SpanTwo.span2 k hk hB hG r
  · exact (HopfInvariantOne.Impl.Chapter2Ext.Independence.indep k hk hB hG r).1
  · exact (HopfInvariantOne.Impl.Chapter2Ext.Independence.indep k hk hB hG r).2

end HopfInvariantOne.Impl.Chapter2Ext.Main
