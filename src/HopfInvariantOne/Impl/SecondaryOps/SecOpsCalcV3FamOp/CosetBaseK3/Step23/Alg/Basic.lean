import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.KernelClass
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.Cycles

/-!
# Adams Lemma 4.3.3 (`k = 2`): `Step23AlgDecomp`

Combines the finite admissible-basis classification of arbitrary standard cycles
`d₂ : StdCycle S α 2` and `d₃ : StdCycle S α 3` (`KernelClass`) with the 8-cycle master
decomposition in `C_0''` (`Cycles`) and the `ℂP^∞` action `Sq^{12}(y^6) = y^{12}` to
prove `HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split.Step23AlgDecomp`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.AdemTable
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.KernelClass
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.Cycles

/-- Target declaration for `M10M_SQFAM_COSET_BASE_K3_STEP23_ALG`. -/
theorem step23AlgDecomp : Step23AlgDecomp := by
  intro S α _hS hα d₂ d₃
  obtain ⟨c₀, c₁, hz20, hz21, hz22⟩ := classify_d2 d₂
  obtain ⟨e₀, e₁, e₂, e₃, e₄, hz30, hz31, hz32, hz33⟩ := classify_d3 d₃
  refine ⟨{
    a02 := Sq 12
    ha02 := sq_mem_degreePiece 12
    a02' := e₃ • Sq 4
    ha02' := Submodule.smul_mem _ e₃ (sq_mem_degreePiece 4)
    M := 8
    N := NVec
    hN_range := hNVec_range
    w := wVec
    hw_deg := hwVec_deg
    hw_cyc := hwVec_cyc
    b := bVec c₀ c₁ e₀ e₁ e₂ e₃ e₄
    hb := hbVec_deg c₀ c₁ e₀ e₁ e₂ e₃ e₄
    hdecomp := fun i => by
      have h := master_decomp c₀ c₁ e₀ e₁ e₂ e₃ e₄ i
      simpa only [rho3, iota2, rho2, Sq, hz20, hz21, hz22, hz30, hz31, hz32, hz33] using h
    ha02_cp := fun CP hCP => by
      rw [hα.act_sq 12 12 (cupPowEven CP.y 6)]
      have hsq := hCP.sq_even 6 6
      have hchoose : ((Nat.choose 6 6 : ℕ) : ZMod 2) = 1 := by norm_num
      rw [hchoose, one_smul] at hsq
      simpa using hsq
  }⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.Alg.Basic
