import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSpanSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSpanFinSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Fiber.Basic

/-!
# Reduction for `M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_KUNNETH_SPAN_FIN`

Reduces `Step23E8FiniteCohom` to two flat, independent proof obligations:
1. `LoopEMProdFiniteCohom`: finiteness of `H^q(Ω(∏ emSpace (f r)); ℤ₂)` for `f r ≥ 2`.
2. `HofibSimpFiniteCohom`: finiteness of `H^q(hofib(kMap : |S| → K); ℤ₂)` for `q ≤ N`
   when `S` has finite simplices in every degree and `Ω(K, b₀)` has finite cohomology in degrees `≤ N`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSpanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSpanFinSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic

theorem step23E8FiniteCohom_of
    (h_loop : LoopEMProdFiniteCohom)
    (h_fiber : HofibSimpFiniteCohom) :
    Step23E8FiniteCohom := by
  intro S α σ hS hα hσ ι d₂ u₂
  dsimp only
  intro p hp
  haveI : PathConnectedSpace ((r : Fin (d₂.J + 1)) → emSpace (8 + 2 ^ r.1)) := by
    refine ⟨⟨fun r => emBasepoint (8 + 2 ^ r.1)⟩, fun x y => ?_⟩
    let γ : ∀ r : Fin (d₂.J + 1), Path (x r) (y r) :=
      fun r => ((emSpacePathConn (8 + 2 ^ r.1) (by have := Nat.two_pow_pos r.1; omega)).joined
        (x r) (y r)).somePath
    exact ⟨⟨⟨fun t r => γ r t, continuous_pi fun r => (γ r).continuous⟩,
      funext fun r => (γ r).source, funext fun r => (γ r).target⟩⟩
  have h_fin_simp : ∀ k : ℕ, Finite ((emSimpSet 8).obj k) :=
    fun k => instFiniteEMCocycle 8 k
  have h_loop_fin : ∀ q ≤ 20,
      Finite (SingCohomology (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace ((r : Fin (d₂.J + 1)) → emSpace (8 + 2 ^ r.1))
        ((u₂.univ 8 (by omega)).kMap (emBasepoint 8))) q) :=
    fun q _ =>
      h_loop d₂.J (fun r => 8 + 2 ^ r.1)
        (fun r => by change 2 ≤ 8 + 2 ^ r.1; have := Nat.two_pow_pos r.1; omega)
        ((u₂.univ 8 (by omega)).kMap (emBasepoint 8)) q
  exact h_fiber (emSimpSet 8) h_fin_simp (u₂.univ 8 (by omega)).kMap
    ((u₂.univ 8 (by omega)).kMap (emBasepoint 8)) 20 h_loop_fin p hp

theorem step23E8FiniteCohom : Step23E8FiniteCohom :=
  step23E8FiniteCohom_of
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop.Basic.loopEMProdFiniteCohom
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Fiber.Basic.hofibSimpFiniteCohom

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Basic
