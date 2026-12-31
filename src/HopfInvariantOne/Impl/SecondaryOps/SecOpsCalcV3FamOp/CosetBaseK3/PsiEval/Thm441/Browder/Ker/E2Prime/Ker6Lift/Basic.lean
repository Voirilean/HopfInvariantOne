import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6Split
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreAlg
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.Basic

/-!
# Reduction of `M10M_BROWDER_KER_E2PRIME_KER6_LIFT`

Combines the Serre spectral sequence for `ΩF'_2 → ΩE'_2 → ΩK(ℤ₂, 3)`
(`M10M_BROWDER_KER_E2PRIME_KER6_SERRE_SS`) with the low-degree `K(ℤ₂, 2)` mod 2 cohomology
structure of `ΩK(ℤ₂, 3)` and `ΩF'_2 = Ω²K(ℤ₂, 4)` (`M10M_BROWDER_KER_E2PRIME_KER6_EM2_COHOM`)
to prove `PsiLoopE2PrimeKer6Lift`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.Basic

open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6Split
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreAlg

theorem psiLoopE2PrimeKer6Lift : PsiLoopE2PrimeKer6Lift := by
  intro S σ hS hσ ι ψ c hc
  obtain ⟨ss, hd2_f3, hd3_f2, hd5_f2sq⟩ :=
    SerreSS.Basic.psiLoopE2PrimeKer6SerreSS S σ hS hσ ι ψ
  obtain ⟨hB1, hB2, hB3, hB4, hB7, hF1, hF2, hF3, hF4⟩ :=
    EM2Cohom.Basic.psiLoopE2PrimeKer6EM2Cohom S σ hS hσ ι ψ
  exact serre_ker6_lift ss
    (psiLoopEM3Class2 S σ ι)
    (S.sq 1 2 (psiLoopEM3Class2 S σ ι))
    (S.sq 2 3 (S.sq 1 2 (psiLoopEM3Class2 S σ ι)))
    (psiLoopF2PrimeClass2 S σ ι ψ)
    (S.sq 1 2 (psiLoopF2PrimeClass2 S σ ι ψ))
    hB1 hB2 hB3 hB4 hB7 hF1 hF2 hF3 hF4 hd2_f3 hd3_f2 hd5_f2sq c hc

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.Basic
