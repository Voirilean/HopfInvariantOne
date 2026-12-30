import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSerreSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathTrans
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity

/-!
# Stable Serre Transgression on the Universal 6-Stage Postnikov Fibration (`Step23StableSerreTrans`)

Constructs `SixStageSerreTransgression S σ ι k''` on the 23-connected 6-stage universal Postnikov
fibration `F'' → E'' → K(ℤ₂, 24)` classifying `(Sq^1, Sq^2, Sq^4, Sq^9, Sq^{10}, Sq^{12})` in the
stable range `24 ≤ q ≤ 39`:
- `K = ∏_{j<6} K(ℤ₂, 24 + deg6 j)` is `24`-connected, so `evalSuspLoop` is bijective for
  `24 ≤ q ≤ 39` (`q + 1 ≤ 40 ≤ 48 = 2 * 24`).
- `tau q := k''^* ∘ evalSuspLoop⁻¹` is linear, exact at the fiber (`exact_fiber_of_evalSuspLoop`),
  commutes with all Steenrod squares (`hσ.props.susp_sq` + `hS.natural`), and sends
  `sixLoopClass i` to `Sq^{deg6 i}(ι_{24})` (`k''.hkMap i`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSerreSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth

private lemma cohomologyMap_cast_trans {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {m₁ m₂ : ℕ} (h : m₁ = m₂) (y : SingCohomology Y m₁) :
    cohomologyMap f m₂ (cohomologyCast h y) = cohomologyCast h (cohomologyMap f m₁ y) := by
  subst h; rfl

private lemma cohomologyCast_trans_cancel {X : Type} [TopologicalSpace X] {m₁ m₂ : ℕ}
    (h₁ : m₁ = m₂) (h₂ : m₂ = m₁) (x : SingCohomology X m₁) :
    cohomologyCast h₂ (cohomologyCast h₁ x) = x := by
  subst h₁; rfl

theorem step23StableSerreTrans : Step23StableSerreTrans := by
  intro S _ σ hS _ hσ ι k''
  let K := ∀ j : Fin 6, emSpace (24 + deg6 j)
  let b₀ : K := k''.kMap (emBasepoint 24)
  have hK : IsNConnected 24 K := by
    refine isNConnected_pi fun j => ?_
    have hj : 1 ≤ deg6 j := deg6_pos j
    exact isNConnected_mono (by omega : 24 ≤ (24 + deg6 j) - 1)
      (isNConnected_emSpace (24 + deg6 j) (by omega))
  let evalEquiv : ∀ (q : ℕ), 24 ≤ q → q ≤ 39 →
      SingCohomology K (q + 1) ≃ₗ[ZMod 2]
        SingCohomology (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₀) q :=
    fun q hqlo hqhi =>
      LinearEquiv.ofBijective (evalSuspLoop S σ b₀ q (by omega))
        (evalSuspLoop_bijective S σ hS hσ 24 (by omega) hK b₀ (by omega) (by omega))
  refine ⟨{
    tau := fun q hqlo hqhi =>
      (cohomologyMap k''.kMap (q + 1)).comp (evalEquiv q hqlo hqhi).symm.toLinearMap
    exact_fiber := fun q hqlo hqhi y hy => by
      let z := (evalEquiv q hqlo hqhi).symm y
      have hkz : cohomologyMap k''.kMap (q + 1) z = 0 := hy
      obtain ⟨ψ, hψ⟩ := exact_fiber_of_evalSuspLoop S σ hS hσ k''.kMap (emBasepoint 24)
        (by omega) z hkz
      refine ⟨ψ, ?_⟩
      rw [hψ]
      exact (evalEquiv q hqlo hqhi).apply_symm_apply y
    tau_sq := fun k q hqlo hqhi y => by
      let z := (evalEquiv q hqlo (by omega)).symm y
      have hyz : evalSuspLoop S σ b₀ q (by omega) z = y :=
        (evalEquiv q hqlo (by omega)).apply_symm_apply y
      have hcast_eq :
          (evalEquiv (q + k) (by omega) hqhi).symm (S.sq k q y) =
            cohomologyCast (by omega : (q + 1) + k = (q + k) + 1) (S.sq k (q + 1) z) := by
        apply (evalEquiv (q + k) (by omega) hqhi).injective
        rw [(evalEquiv (q + k) (by omega) hqhi).apply_symm_apply]
        change S.sq k q y = (σ.susp (q + k) (by omega)).symm
          (cohomologyMap (evalLoop K b₀) (q + k + 1)
            (cohomologyCast (by omega : (q + 1) + k = (q + k) + 1) (S.sq k (q + 1) z)))
        apply (σ.susp (q + k) (by omega)).injective
        rw [(σ.susp (q + k) (by omega)).apply_symm_apply]
        have hstep :
            cohomologyCast (by omega : q + k + 1 = q + 1 + k)
              (σ.susp (q + k) (by omega) (S.sq k q y)) =
            cohomologyCast (by omega : q + k + 1 = q + 1 + k)
              (cohomologyMap (evalLoop K b₀) (q + k + 1)
                (cohomologyCast (by omega : (q + 1) + k = (q + k) + 1) (S.sq k (q + 1) z))) := by
          rw [hσ.props.susp_sq k q (by omega) y,
              cohomologyMap_cast_trans (evalLoop K b₀),
              cohomologyCast_trans_cancel,
              ← hS.natural k (evalLoop K b₀) (q + 1) z]
          have hσy : σ.susp q (by omega) y = cohomologyMap (evalLoop K b₀) (q + 1) z := by
            rw [← hyz]
            exact (σ.susp q (by omega)).apply_symm_apply _
          rw [hσy]
        have hinv := congrArg (cohomologyCast (by omega : q + 1 + k = q + k + 1)) hstep
        rw [cohomologyCast_trans_cancel, cohomologyCast_trans_cancel] at hinv
        exact hinv
      change cohomologyMap k''.kMap (q + k + 1)
          ((evalEquiv (q + k) (by omega) hqhi).symm (S.sq k q y)) =
        cohomologyCast (by omega : (q + 1) + k = (q + k) + 1)
          (S.sq k (q + 1) (cohomologyMap k''.kMap (q + 1) z))
      rw [hcast_eq, cohomologyMap_cast_trans k''.kMap, ← hS.natural k k''.kMap (q + 1) z]
    tau_sixLoopClass := fun i => by
      have hi_pos : 1 ≤ deg6 i := deg6_pos i
      have hi_le : deg6 i ≤ 12 := deg6_le i
      let q := 24 + deg6 i - 1
      have hq1 : 24 + deg6 i = q + 1 := by omega
      let z : SingCohomology K (q + 1) :=
        cohomologyCast hq1
          (cohomologyMap (emSixProdProj 24 i) (24 + deg6 i) (ι.ι (24 + deg6 i)))
      have heval_z :
          evalSuspLoop S σ b₀ q (by omega) z =
            sixLoopClass S σ ι 24 (by omega) b₀ i := by
        change (σ.susp q (by omega)).symm (cohomologyMap (evalLoop K b₀) (q + 1) z) =
          (σ.susp q (by omega)).symm
            (cohomologyCast hq1
              (cohomologyMap ((emSixProdProj 24 i).comp (evalLoop K b₀)) (24 + deg6 i)
                (ι.ι (24 + deg6 i))))
        congr 1
        dsimp only [z]
        rw [cohomologyMap_cast_trans (evalLoop K b₀) hq1]
        congr 1
        have hcomp := LinearMap.congr_fun
          (cohomologyMap_comp (f := evalLoop K b₀) (g := emSixProdProj 24 i) (24 + deg6 i))
          (ι.ι (24 + deg6 i))
        simpa [LinearMap.comp_apply] using hcomp.symm
      have hsymm :
          (evalEquiv q (by omega) (by omega)).symm (sixLoopClass S σ ι 24 (by omega) b₀ i) = z := by
        apply (evalEquiv q (by omega) (by omega)).injective
        rw [(evalEquiv q (by omega) (by omega)).apply_symm_apply]
        exact heval_z.symm
      change cohomologyMap k''.kMap (q + 1)
          ((evalEquiv q (by omega) (by omega)).symm (sixLoopClass S σ ι 24 (by omega) b₀ i)) =
        cohomologyCast hq1 (S.sq (deg6 i) 24 (ι.ι 24))
      rw [hsymm]
      dsimp only [z]
      rw [cohomologyMap_cast_trans k''.kMap hq1]
      congr 1
      have hcomp := LinearMap.congr_fun
        (cohomologyMap_comp (f := k''.kMap) (g := emSixProdProj 24 i) (24 + deg6 i))
        (ι.ι (24 + deg6 i))
      simp only [LinearMap.comp_apply] at hcomp
      rw [← hcomp, k''.hkMap i]
  }⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.Basic
