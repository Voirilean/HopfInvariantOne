import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.TripleIndex
import HopfInvariantOne.Specs.SubCobarAdams

/-!
# Explicit Cobar 3-Cocycle Representative for `tripleClass t`

Proves that for every admissible triple `t = (i, j, k) : TripleIdx`, the cup-product
cohomology class `tripleClass t = h_k h_j h_i ∈ H^3(A)` equals the cobar cohomology class
of the explicit 3-cocycle `hTripleCocycle i j k = [ξ₁^{2^k} | ξ₁^{2^j} | ξ₁^{2^i}]`
(Adams 1960, §2.5, p. 45).
-/

namespace HopfInvariantOne.Impl.ExtCobar.TripleCocycleRep

open scoped TensorProduct
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.TripleIndex
open HopfInvariantOne.Specs.SubCobarAdams

/-- Chain-level concatenation of `[ξ₁^{2^j}]` and `[ξ₁^{2^i}]` equals `hPairCocycle i j`. -/
lemma cobarMul_xiOnePowTwo_pair (i j : ℕ) :
    cobarMul 1 1
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo j : CobarTerm 1)
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 1) =
    hPairCocycle i j := by
  change ((1 : ZMod 2) • ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo j : CobarTerm 1)) ⊗ₜ[ZMod 2]
      xiOnePowTwo i = hPairCocycle i j
  rw [one_smul]
  rfl

/-- Chain-level concatenation of `[ξ₁^{2^k}]` and `hPairCocycle i j` equals `hTripleCocycle i j k`. -/
lemma cobarMul_xiOnePowTwo_triple (i j k : ℕ) :
    cobarMul 1 2
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo k : CobarTerm 1)
      (hPairCocycle i j) =
    hTripleCocycle i j k := by
  change (cobarMul 1 1
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo k : CobarTerm 1)
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo j : CobarTerm 1)) ⊗ₜ[ZMod 2]
      xiOnePowTwo i = hTripleCocycle i j k
  rw [cobarMul_xiOnePowTwo_pair]
  rfl

/-- Explicit cobar 3-cocycle representative for `tripleClass t` (Adams 1960, §2.5, p. 45). -/
theorem theorem_tripleCocycleRep :
    ∀ t : TripleIdx,
      tripleClass t =
        toCobarClass 3
          ⟨hTripleCocycle t.1.1 t.1.2.1 t.1.2.2,
           hTripleCocycle_isCocycle t.1.1 t.1.2.1 t.1.2.2⟩ := by
  intro t
  unfold tripleClass
  change toCobarClass 3 _ = toCobarClass 3 _
  apply congrArg (toCobarClass 3)
  apply Subtype.ext
  change cobarMul 1 2
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.2.2 : CobarTerm 1)
      (cobarMul 1 1
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.2.1 : CobarTerm 1)
        ((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo t.1.1 : CobarTerm 1)) =
    hTripleCocycle t.1.1 t.1.2.1 t.1.2.2
  rw [cobarMul_xiOnePowTwo_pair, cobarMul_xiOnePowTwo_triple]

end HopfInvariantOne.Impl.ExtCobar.TripleCocycleRep
