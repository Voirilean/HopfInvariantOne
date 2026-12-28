import HopfInvariantOne.Specs.CobarComplex
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Proof of Adams (1960), Theorem 2.5.1(0): `H⁰(A) = ℤ₂ · 1`

Proves that `cobarOne : CobarCohomology 0` is linearly independent over `ZMod 2`
and spans `CobarCohomology 0 = ker (cobarDiff 0)`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.Part0

open HopfInvariantOne.Specs.CobarComplex

/-- Adams (1960), Theorem 2.5.1(0): `H⁰(A)` has `{1}` as a `ℤ₂`-basis. -/
theorem theorem_2_5_1_part0 :
    LinearIndependent (ZMod 2) (fun _ : Unit => cobarOne) ∧
    Submodule.span (ZMod 2) ({cobarOne} : Set (CobarCohomology 0)) = ⊤ := by
  constructor
  · exact linearIndependent_unique (fun _ : Unit => cobarOne) cobarOne_ne_zero
  · rw [eq_top_iff]
    intro x _
    rw [Submodule.mem_span_singleton]
    refine ⟨x.1, ?_⟩
    apply Subtype.ext
    change x.1 * (1 : ZMod 2) = x.1
    exact mul_one x.1

end HopfInvariantOne.Impl.ExtCobar.Part0
