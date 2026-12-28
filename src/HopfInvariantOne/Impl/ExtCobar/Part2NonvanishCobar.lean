import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.M2D1Aux

/-!
# Cobar Assembly for `M2D1D` (Adams 1960, Theorem 2.5.1(2))

Shows that a good bilinear pairing `HasGoodB i j` on `Ā*` implies
`cobarCup 1 1 (hClass j) (hClass i) ≠ 0` in `H²(A) = CobarCohomology 2`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.Part2NonvanishCobar

open scoped TensorProduct
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.M2D1Aux

/-- Cobar assembly: given a good bilinear pairing `HasGoodB i j` on `milnorAugIdeal`,
the cup product `h_j h_i = cobarCup 1 1 (hClass j) (hClass i)` is nonzero in `H²(A)`. -/
theorem cobarCup_ne_zero_of_goodB (i j : ℕ) (hB : HasGoodB i j) :
    cobarCup 1 1 (hClass j) (hClass i) ≠ 0 := by
  rcases hB with ⟨Bmap, hB_barComul, hB_target⟩
  let Φ : CobarTerm 2 →ₗ[ZMod 2] ZMod 2 :=
    (TensorProduct.lift Bmap).comp
      (TensorProduct.map
        (TensorProduct.lid (ZMod 2) milnorAugIdeal).toLinearMap
        (LinearMap.id : milnorAugIdeal →ₗ[ZMod 2] milnorAugIdeal))
  have hΦ_assoc : ∀ (z : ZMod 2) (w : TensorProduct (ZMod 2) milnorAugIdeal milnorAugIdeal),
      Φ ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
          (z ⊗ₜ[ZMod 2] w) : CobarTerm 2) =
        z * (TensorProduct.lift Bmap) w := by
    intro z w
    induction w using TensorProduct.induction_on with
    | zero =>
        simp only [TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero, mul_zero]
    | tmul u v =>
        change (TensorProduct.lift Bmap) ((z • u) ⊗ₜ[ZMod 2] v) = z * Bmap u v
        simp only [TensorProduct.lift.tmul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
    | add w₁ w₂ ih₁ ih₂ =>
        simp only [TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add,
          mul_add, ih₁, ih₂]
  have hΦ_diff : ∀ b : CobarTerm 1, Φ (cobarDiff 1 b) = 0 := by
    intro b
    induction b using TensorProduct.induction_on with
    | zero =>
        simp only [LinearMap.map_zero]
    | tmul z a =>
        change Φ (((0 : CobarTerm 1) ⊗ₜ[ZMod 2] a : CobarTerm 2) +
          ((TensorProduct.assoc (ZMod 2) (ZMod 2) milnorAugIdeal milnorAugIdeal).symm
            (z ⊗ₜ[ZMod 2] milnorBarComul a) : CobarTerm 2)) = 0
        rw [TensorProduct.zero_tmul, zero_add, hΦ_assoc, hB_barComul, mul_zero]
    | add b₁ b₂ ih₁ ih₂ =>
        simp only [LinearMap.map_add, ih₁, ih₂, add_zero]
  intro hzero
  change Submodule.Quotient.mk _ = 0 at hzero
  rw [Submodule.Quotient.mk_eq_zero] at hzero
  rcases hzero with ⟨b, hb⟩
  have hval : cobarDiff 1 b =
      (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo j) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2) :=
    congrArg Subtype.val hb
  have h0 : Φ (cobarDiff 1 b) = 0 := hΦ_diff b
  rw [hval] at h0
  have h1 : Φ (((1 : ZMod 2) ⊗ₜ[ZMod 2] xiOnePowTwo j) ⊗ₜ[ZMod 2] xiOnePowTwo i : CobarTerm 2) = 1 := by
    change (TensorProduct.lift Bmap) (((1 : ZMod 2) • xiOnePowTwo j) ⊗ₜ[ZMod 2] xiOnePowTwo i) = 1
    rw [one_smul, TensorProduct.lift.tmul]
    exact hB_target
  rw [h1] at h0
  exact one_ne_zero h0

end HopfInvariantOne.Impl.ExtCobar.Part2NonvanishCobar
