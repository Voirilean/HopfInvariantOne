import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.CobarPart2
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Homogeneous pieces for the `H²` cobar normal form

Shared contracts for the self-designed normal-form route toward Adams (1960),
Theorem 2.5.1(2), p. 45. Internal degree is the Milnor weight `deg(ξᵢ) = 2ⁱ - 1`.
-/

open scoped TensorProduct

namespace HopfInvariantOne.Specs.CobarReduceLead

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.CobarPart2

/-- A dual class is pure `ξ₁` when every variable in its support is `ξ₁`. -/
def IsPureXi1Poly (p : MilnorDual) : Prop :=
  ∀ k ∈ p.vars, (k : ℕ) = 1

/-- Homogeneous slice of the augmentation ideal. -/
noncomputable def augHomog (t : ℕ) : Submodule (ZMod 2) milnorAugIdeal :=
  (milnorDegreePiece t).comap milnorAugIdeal.subtype

/-- Homogeneous `1`-cochains of internal degree `t`. -/
noncomputable def cobar1Homog (t : ℕ) : Submodule (ZMod 2) (CobarTerm 1) :=
  Submodule.span (ZMod 2)
    { x : CobarTerm 1 | ∃ a ∈ augHomog t, x = ((1 : ZMod 2) ⊗ₜ[ZMod 2] a : CobarTerm 1) }

/-- Homogeneous `2`-cochains of internal degree `t`. -/
noncomputable def cobar2Homog (t : ℕ) : Submodule (ZMod 2) (CobarTerm 2) :=
  Submodule.span (ZMod 2)
    { x : CobarTerm 2 |
      ∃ i j : ℕ, i + j = t ∧
        ∃ u ∈ cobar1Homog i, ∃ b ∈ augHomog j,
          x = (u ⊗ₜ[ZMod 2] b : CobarTerm 2) }

/-- Positive witness: `0` is homogeneous of every degree. -/
theorem zero_mem_cobar2Homog (t : ℕ) : (0 : CobarTerm 2) ∈ cobar2Homog t :=
  Submodule.zero_mem _

/-- Positive witness: `ξ₁` is a pure `ξ₁`-polynomial. -/
theorem isPureXi1Poly_xi_one : IsPureXi1Poly (xi 1) := by
  intro k hk
  have h1 : xi 1 = MvPolynomial.X (1 : ℕ+) := xi_pos Nat.one_pos
  rw [h1] at hk
  have hk1 : k = (1 : ℕ+) := by
    simpa [MvPolynomial.vars_X] using hk
  simp [hk1]

/-- Negative witness: `ξ₂` is not a pure `ξ₁`-polynomial. -/
theorem not_isPureXi1Poly_xi_two : ¬ IsPureXi1Poly (xi 2) := by
  intro h
  have h2 : xi 2 = MvPolynomial.X (⟨2, by omega⟩ : ℕ+) := xi_pos (by omega)
  have hmem : (⟨2, by omega⟩ : ℕ+) ∈ (xi 2).vars := by
    rw [h2, MvPolynomial.vars_X]
    simp
  have hval : (((⟨2, by omega⟩ : ℕ+) : ℕ) = 1) := h _ hmem
  exact absurd hval (by decide)

/-- Grade decomposition of cobar `2`-cochains, compatible with the cocycle equation. -/
structure CobarGradeDecomp : Prop where
  decomp :
    ∀ z : CobarTerm 2,
      ∃ (s : Finset ℕ) (f : ℕ → CobarTerm 2),
        z = ∑ t ∈ s, f t ∧
          (∀ t ∈ s, f t ∈ cobar2Homog t) ∧
          (cobarDiff 2 z = 0 → ∀ t ∈ s, cobarDiff 2 (f t) = 0)
  diff_sum :
    ∀ (s : Finset ℕ) (w : ℕ → CobarTerm 1),
      cobarDiff 1 (∑ t ∈ s, w t) = ∑ t ∈ s, cobarDiff 1 (w t)

/-- Every homogeneous `2`-cocycle is cohomologous to an element of `pureXi1Pair`. -/
structure CobarHomogReduce : Prop where
  reduce :
    ∀ (t : ℕ) (z : CobarTerm 2),
      z ∈ cobar2Homog t →
        cobarDiff 2 z = 0 →
          ∃ w : CobarTerm 1, z - cobarDiff 1 w ∈ pureXi1Pair

end HopfInvariantOne.Specs.CobarReduceLead
