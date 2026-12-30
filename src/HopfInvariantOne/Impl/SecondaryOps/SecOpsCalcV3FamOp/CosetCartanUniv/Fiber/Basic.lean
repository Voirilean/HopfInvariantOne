import HopfInvariantOne.Specs.SecOpsCosetCartanUnivSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanUniv.Fiber.ActCup

/-!
# Proof of `M10M_SQFAM_COSET_CARTAN_UNIV_FIBER` (`ProductCartanFiberLeft`)

Shows that on `ΩK₁ × E₂`, the left fiber restriction `i_L^*` sends the universal Cartan
discrepancy `u.op.val (m₁ + m₂) (u₁ ⌣ u₂) - (φ₁ ⌣ u₂ + u₁ ⌣ φ₂)` into `indeterminacy`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanUniv.Fiber.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanUnivSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanUniv.Fiber.ActCup

noncomputable section

private lemma coefActLow_cupProduct_mem_indet
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {k : ℕ} (d : StdCycle S α k) {Y : Type} [TopologicalSpace Y]
    {m₁ m₂ : ℕ} (r : Fin (d.J + 1)) (hr_le : 2 ^ r.1 ≤ d.N)
    (w : SingCohomology Y (m₁ + 2 ^ r.1 - 1))
    {v₂ : SingCohomology Y m₂} (hv₂_dom : InDomain S d.J m₂ v₂) :
    cohomologyCast (by omega : (m₁ + (d.N - 1)) + m₂ = (m₁ + m₂) + (d.N - 1))
      (cupProduct (m₁ + (d.N - 1)) m₂ (coefActLow S α d.z d.N d.hN m₁ r.1 hr_le w) v₂) ∈
      indeterminacy S α d.z d.N d.hN (m₁ + m₂) := by
  have hq_le : d.N - 2 ^ r.1 ≤ 2 ^ d.J := by
    have hpow_pos : 1 ≤ 2 ^ r.1 := Nat.two_pow_pos r.1
    have hNk : d.N = 2 ^ k + 1 := d.hNk
    have hJk : 2 ^ d.J = 2 ^ k := congrArg (2 ^ ·) d.hJk
    omega
  let z_r : SingCohomology Y ((m₁ + m₂) + 2 ^ r.1 - 1) :=
    cohomologyCast (by have := Nat.two_pow_pos r.1; omega :
      (m₁ + 2 ^ r.1 - 1) + m₂ = (m₁ + m₂) + 2 ^ r.1 - 1)
      (cupProduct (m₁ + 2 ^ r.1 - 1) m₂ w v₂)
  have heq :
      cohomologyCast (by omega : (m₁ + (d.N - 1)) + m₂ = (m₁ + m₂) + (d.N - 1))
        (cupProduct (m₁ + (d.N - 1)) m₂ (coefActLow S α d.z d.N d.hN m₁ r.1 hr_le w) v₂) =
      coefActLow S α d.z d.N d.hN (m₁ + m₂) r.1 hr_le z_r := by
    unfold coefActLow
    rw [cupProduct_cohomologyCast_left, cohomologyCast_comp,
      act_cohomologyCast α (d.N - 2 ^ r.1) ⟨d.z r.1, (d.hN r.1).2⟩, cohomologyCast_comp,
      act_cupProduct_of_inDomain hS hα (d.N - 2 ^ r.1) hq_le ⟨d.z r.1, (d.hN r.1).2⟩ w hv₂_dom,
      cohomologyCast_comp]
  rw [heq]
  exact Submodule.subset_span ⟨r.1, hr_le, z_r, rfl⟩

private lemma op_val_zero_mem_indet
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    {k : ℕ} (d : StdCycle S α k)
    (op : CosetSecondaryOp S α σ d.z d.N d.hN d.J) {Y : Type} [TopologicalSpace Y] (n : ℕ) :
    op.val n (0 : SingCohomology Y n) ∈ indeterminacy S α d.z d.N d.hN n := by
  have h0dom : InDomain S d.J n (0 : SingCohomology Y n) := fun _ _ => map_zero _
  have hadd := op.additive_mod n 0 0 h0dom h0dom
  rw [add_zero] at hadd
  have hneg := Submodule.neg_mem _ hadd
  have hsimp : -(op.val n (0 : SingCohomology Y n) -
      (op.val n (0 : SingCohomology Y n) + op.val n (0 : SingCohomology Y n))) =
      op.val n (0 : SingCohomology Y n) := by abel
  rwa [hsimp] at hneg

private lemma op_pullback_mem_indet_of_map_zero
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    {k : ℕ} (d : StdCycle S α k)
    (op : CosetSecondaryOp S α σ d.z d.N d.hN d.J) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(Y, X)) {n : ℕ} {x : SingCohomology X n}
    (hx : InDomain S d.J n x) (hfx : cohomologyMap f n x = 0) :
    cohomologyMap f (n + (d.N - 1)) (op.val n x) ∈ indeterminacy S α d.z d.N d.hN n := by
  have hval0 := op_val_zero_mem_indet d op (Y := Y) n
  have hnat := op.natural f n x hx
  rw [hfx] at hnat
  have hsub := Submodule.sub_mem _ hval0 hnat
  have hsimp :
      op.val n (0 : SingCohomology Y n) -
        (op.val n (0 : SingCohomology Y n) - cohomologyMap f (n + (d.N - 1)) (op.val n x)) =
      cohomologyMap f (n + (d.N - 1)) (op.val n x) := by abel
  rwa [hsimp] at hsub

theorem productCartanFiberLeft : ProductCartanFiberLeft := by
  intro S α σ hS hα hσ ι k hk d u m₁ m₂ hm₁ hm₂
  intro hm₁_pos hm₂_pos td₁ td₂ E₁ E₂ u₁ u₂ φ₁ φ₂
  let iL := leftFiberIncl td₁ td₂
  have hu₁_dom : InDomain S d.J m₁ u₁ := fun r hr => by
    dsimp only [u₁]
    rw [cohomologyMap_comp, LinearMap.comp_apply, hS.natural, inDomain_proj hS td₁ r hr, map_zero]
  have hu₂_dom : InDomain S d.J m₂ u₂ := fun r hr => by
    dsimp only [u₂]
    rw [cohomologyMap_comp, LinearMap.comp_apply, hS.natural, inDomain_proj hS td₂ r hr, map_zero]
  have hdom : InDomain S d.J (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) :=
    inDomain_cupProduct hS hu₁_dom hu₂_dom
  have hiL_u₁ : cohomologyMap iL m₁ u₁ = 0 := by
    dsimp only [u₁]
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
    have hconst :
        ((homotopyFiberProj td₁.kMap (td₁.kMap (emBasepoint m₁))).comp ContinuousMap.fst).comp iL =
        ContinuousMap.const _ (emBasepoint m₁) := ContinuousMap.ext fun _ => rfl
    rw [hconst]
    exact cohomologyMap_const_eq_zero (emBasepoint m₁) m₁ hm₁_pos (ι.ι m₁)
  have hiL_cup : cohomologyMap iL (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂) = 0 := by
    rw [cupProduct_natural, hiL_u₁, map_zero, LinearMap.zero_apply]
  have hterm1 :
      cohomologyMap iL (m₁ + m₂ + (d.N - 1)) (u.op.val (m₁ + m₂) (cupProduct m₁ m₂ u₁ u₂)) ∈
        indeterminacy S α d.z d.N d.hN (m₁ + m₂) :=
    op_pullback_mem_indet_of_map_zero d u.op iL hdom hiL_cup
  have hterm3 :
      cohomologyMap iL (m₁ + m₂ + (d.N - 1))
        (cohomologyCast (by omega : m₁ + (m₂ + (d.N - 1)) = (m₁ + m₂) + (d.N - 1))
          (cupProduct m₁ (m₂ + (d.N - 1)) u₁ φ₂)) = 0 := by
    rw [cohomologyMap_cast, cupProduct_natural, hiL_u₁, map_zero, LinearMap.zero_apply, map_zero]
  have hv₂_dom : InDomain S d.J m₂ (cohomologyMap iL m₂ u₂) := fun r hr => by
    rw [hS.natural, hu₂_dom r hr, map_zero]
  have hiL_φ₁ :
      cohomologyMap iL (m₁ + (d.N - 1)) φ₁ =
        ∑ r : Fin (d.J + 1),
          coefActLow S α d.z d.N d.hN m₁ r.1
            (by
              have hle : r.1 ≤ k := by
                have hr := Nat.lt_succ_iff.mp r.2; have hJk := d.hJk; omega
              have hpow : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hle
              have hNk := d.hNk; omega)
            (cohomologyMap ContinuousMap.fst (m₁ + 2 ^ r.1 - 1)
              (loopClass S σ ι m₁ d.J hm₁_pos (td₁.kMap (emBasepoint m₁)) r)) := by
    dsimp only [φ₁]
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
    have hfac : ContinuousMap.fst.comp iL =
        (homotopyFiberIncl td₁.kMap (emBasepoint m₁)).comp ContinuousMap.fst :=
      ContinuousMap.ext fun _ => rfl
    rw [hfac, cohomologyMap_comp, LinearMap.comp_apply, td₁.hφ_fiber, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact cohomologyMap_coefActLow hα ContinuousMap.fst m₁ r.1 _ _
  have hterm2 :
      cohomologyMap iL (m₁ + m₂ + (d.N - 1))
        (cohomologyCast (by omega : (m₁ + (d.N - 1)) + m₂ = (m₁ + m₂) + (d.N - 1))
          (cupProduct (m₁ + (d.N - 1)) m₂ φ₁ u₂)) ∈
        indeterminacy S α d.z d.N d.hN (m₁ + m₂) := by
    rw [cohomologyMap_cast, cupProduct_natural, hiL_φ₁, map_sum, LinearMap.sum_apply, map_sum]
    exact Submodule.sum_mem _ fun r _ =>
      coefActLow_cupProduct_mem_indet hS hα d r _ _ hv₂_dom
  rw [map_sub, map_add]
  have h3 : cohomologyMap iL (m₁ + m₂ + (d.N - 1))
      (cohomologyCast (by omega : m₁ + (m₂ + (d.N - 1)) = (m₁ + m₂) + (d.N - 1))
        (cupProduct m₁ (m₂ + (d.N - 1)) u₁ φ₂)) = 0 := hterm3
  rw [h3, add_zero]
  exact Submodule.sub_mem _ hterm1 hterm2

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanUniv.Fiber.Basic
