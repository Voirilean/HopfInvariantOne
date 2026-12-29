import HopfInvariantOne.Specs.SecOpsAlgSpanPart2
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Dual formulation of the `J ≥ 1` top-coefficient spanning clause

The dual statement `DualSpanningExactness` is the exactness, in every internal
degree, of the contraction `∂_{J}` on the common kernels of the contractions
`∂_{r}` (`r ≤ J - 1`) induced by the Milnor coproduct on `A* = ℤ₂[ξ₁, ξ₂, ...]`.
-/

namespace HopfInvariantOne.Specs.SecOpsAlgSpan

open HopfInvariantOne.Specs.SteenrodAlgebra
open scoped TensorProduct

/-- Coefficient of the monomial `ξ₁^k` in a Milnor dual element, as a linear map. -/
noncomputable def xiOneCoeff (k : ℕ) : MilnorDual →ₗ[ZMod 2] ZMod 2 where
  toFun p := MvPolynomial.coeff (Finsupp.single (1 : ℕ+) k) p
  map_add' p q := MvPolynomial.coeff_add _ p q
  map_smul' c p := MvPolynomial.coeff_smul _ c p

/-- The contraction `p ↦ ∑ [ξ₁^k](p_{(2)}) p_{(1)}` on the Milnor dual `A*`, dual to
right multiplication by `Sq^k` in the Steenrod algebra. -/
noncomputable def dualContraction (k : ℕ) : MilnorDual →ₗ[ZMod 2] MilnorDual :=
  ((TensorProduct.rid (ZMod 2) MilnorDual).toLinearMap.comp
    (TensorProduct.map LinearMap.id (xiOneCoeff k))).comp milnorComul.toLinearMap

/-- The contraction `∂_r` dual to right multiplication by `Sq^{2^r}`. -/
noncomputable def dualPartial (r : ℕ) : MilnorDual →ₗ[ZMod 2] MilnorDual :=
  dualContraction (2 ^ r)

/-- Dual exactness statement for the `J ≥ 1` clause: every `∂_J`-cycle in degree `d`
that is annihilated by `∂_r` for `r + 2 ≤ J` lifts along `∂_J` to a common kernel
element in degree `d + 2^J` of `∂_0, …, ∂_{J-1}`. -/
def DualSpanningExactness : Prop :=
  ∀ (J d : ℕ), 1 ≤ J → ∀ q : MilnorDual,
    q ∈ milnorDegreePiece d →
    (∀ r : ℕ, r + 2 ≤ J → dualPartial r q = 0) →
    dualPartial J q = 0 →
      ∃ p : MilnorDual,
        p ∈ milnorDegreePiece (d + 2 ^ J) ∧
        (∀ r : ℕ, r + 1 ≤ J → dualPartial r p = 0) ∧
        dualPartial J p = q

end HopfInvariantOne.Specs.SecOpsAlgSpan
