import HopfInvariantOne.Specs.SecOpsCosetSquaringSplit
import HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Basic

/-!
# Reduction of `M10M_SQFAM_COSET_SQUARING_CONG`

Combines the Adams Lemma 4.3.3 algebraic decomposition (`SquaringAlgDecomp`), the vanishing
`Φ_{0,k}(y^{2^{k+1}}) = 0` (`CosetSquaringU1SquareVanish`), and the Adams Theorem 3.7.2 stable
two-stage Postnikov relation (`CosetSquaringStableRelation`) to establish
`UniversalCosetSquaringCongruence`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit

theorem universalCosetSquaringCongruence : UniversalCosetSquaringCongruence := by
  intro S α σ hS hα hσ ι k hk d₁ d₂ u₁ u₂
  obtain ⟨alg⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Alg.Basic.squaringAlgDecomp
      S α hS hα k hk d₁ d₂
  obtain ⟨c, hc, hrel⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Basic.cosetSquaringStableRelation
      S α σ hS hα hσ ι k hk d₁ d₂ u₁ u₂ alg
  refine ⟨alg.a0k, alg.ha0k, c, hc, alg.ha0k_cp, ?_⟩
  intro CP hCP
  have hu1sq :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Basic.cosetSquaringU1SquareVanish
      S α σ hS hα hσ ι k hk d₁ u₁ CP hCP
  have hmem := hrel CP hCP
  rw [hu1sq, map_zero, map_zero, sub_zero] at hmem
  exact hmem

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Basic
