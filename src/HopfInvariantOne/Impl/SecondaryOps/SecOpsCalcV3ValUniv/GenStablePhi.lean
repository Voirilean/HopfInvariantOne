import HopfInvariantOne.Specs.SecOpsSysValSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenKMapSusp
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenStablePhiLift

/-!
# Stable-Range Universal Classes `φ_m` (`m ≥ N + 1`) for Arbitrary Minimal Cycles (`N ≥ 2`)

Constructs `GenStablePhi` for any minimal cycle `(z, N, hN, J, hcut, hrel)` with `2 ≤ N`
over the shared classifying family `sqMap`, generalizing `CosetExistTowerStablePhi.Basic`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenStablePhi

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsSysValSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenKMapSusp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenStablePhiLift

private lemma one_le_of_add_one_le {N m : ℕ} (hm : N + 1 ≤ m) : 1 ≤ m := by omega
private lemma add_one_le_succ {N m : ℕ} (hm : N + 1 ≤ m) : N + 1 ≤ m + 1 := by omega
private lemma one_le_add_right {m a : ℕ} (hm : 1 ≤ m) : 1 ≤ m + a := by omega
private lemma add_succ_comm_sub (m N : ℕ) : (m + (N - 1)) + 1 = (m + 1) + (N - 1) := by omega

private lemma proj_comp_incl_eq_const {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (b₀ : B) :
    (homotopyFiberProj k (k b₀)).comp (homotopyFiberIncl k b₀) = ContinuousMap.const _ b₀ := by
  ext _; rfl

private lemma susp_coefActLow {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X : Type} [TopologicalSpace X] {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ^ r ≤ N)
    (w : SingCohomology X (m + 2 ^ r - 1)) :
    cohomologyCast (add_succ_comm_sub m N)
        (σ.susp (m + (N - 1)) (by omega) (coefActLow S α z N hN m r hr w)) =
      coefActLow S α z N hN (m + 1) r hr
        (cohomologyCast (by have := Nat.two_pow_pos r; omega : (m + 2 ^ r - 1) + 1 = (m + 1) + 2 ^ r - 1)
          (σ.susp (m + 2 ^ r - 1) (by have := Nat.two_pow_pos r; omega) w)) := by
  have hr1 : 1 ≤ m + 2 ^ r - 1 := by have := Nat.two_pow_pos r; omega
  have hdeg : (m + 2 ^ r - 1) + 1 = (m + 1) + 2 ^ r - 1 := by
    have := Nat.two_pow_pos r; omega
  unfold coefActLow
  rw [Aux.susp_cohomologyCast σ (by have := Nat.two_pow_pos r; omega) (by omega),
    Aux.cohomologyCast_comp,
    Aux.act_cohomologyCast α (N - 2 ^ r) ⟨z r, (hN r).2⟩ hdeg,
    Aux.cohomologyCast_comp]
  have hs := Aux.susp_act hα hσ (N - 2 ^ r) ⟨z r, (hN r).2⟩ (m + 2 ^ r - 1) hr1 w
  have hs' := congrArg (cohomologyCast (by have := Nat.two_pow_pos r; omega :
    ((m + 2 ^ r - 1) + 1) + (N - 2 ^ r) = (m + 1) + (N - 1))) hs
  rw [Aux.cohomologyCast_comp] at hs'
  exact hs'

/-- Stable-range (`m ≥ N + 1`) universal classes `φ_m` on `GenKMapTower` satisfying
`hφ_fiber` and `hsusp_compat`. -/
structure GenStablePhi (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (ι : EMFundClasses)
    (sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r)))
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) (J : ℕ)
    (T : GenKMapTower S σ ι sqMap J) : Type where
  φ : ∀ (m : ℕ) (hm : N + 1 ≤ m),
      SingCohomology
        (HomotopyFiber (prodSqMap sqMap m (one_le_of_add_one_le hm) J)
          ((prodSqMap sqMap m (one_le_of_add_one_le hm) J) (emBasepoint m)))
        (m + (N - 1))
  hφ_fiber : ∀ (m : ℕ) (hm : N + 1 ≤ m),
      cohomologyMap (homotopyFiberIncl (prodSqMap sqMap m (one_le_of_add_one_le hm) J)
          (emBasepoint m)) (m + (N - 1)) (φ m hm) =
        ∑ r : Fin (J + 1),
          if hr : 2 ^ r.1 ≤ N then
            coefActLow S α z N hN m r.1 hr
              (loopClass S σ ι m J (one_le_of_add_one_le hm)
                ((prodSqMap sqMap m (one_le_of_add_one_le hm) J) (emBasepoint m)) r)
          else 0
  hsusp_compat : ∀ (m : ℕ) (hm : N + 1 ≤ m),
      cohomologyMap (T.suspE m (one_le_of_add_one_le hm)) ((m + 1) + (N - 1))
          (φ (m + 1) (add_one_le_succ hm)) -
        cohomologyCast (add_succ_comm_sub m N)
          (σ.susp (m + (N - 1)) (one_le_add_right (one_le_of_add_one_le hm)) (φ m hm)) ∈
        indeterminacy S α z N hN (m + 1)

noncomputable section

set_option maxHeartbeats 800000 in
private lemma step_exists
    (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses)
    (sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r)))
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) (hN2 : 2 ≤ N)
    (J : ℕ) (hcut : ∀ r : ℕ, J < r → z r = 0) (hrel : RelHolds S α z N hN)
    (T : GenKMapTower S σ ι sqMap J) (m : ℕ) (hm : N + 1 ≤ m)
    (φ_m : SingCohomology
      (HomotopyFiber (prodSqMap sqMap m (one_le_of_add_one_le hm) J)
        ((prodSqMap sqMap m (one_le_of_add_one_le hm) J) (emBasepoint m)))
      (m + (N - 1)))
    (hφ_m : cohomologyMap (homotopyFiberIncl (prodSqMap sqMap m (one_le_of_add_one_le hm) J)
          (emBasepoint m)) (m + (N - 1)) φ_m =
      ∑ r : Fin (J + 1),
        if hr : 2 ^ r.1 ≤ N then
          coefActLow S α z N hN m r.1 hr
            (loopClass S σ ι m J (one_le_of_add_one_le hm)
              ((prodSqMap sqMap m (one_le_of_add_one_le hm) J) (emBasepoint m)) r)
        else 0) :
    ∃ φ_next : SingCohomology
        (HomotopyFiber (prodSqMap sqMap (m + 1) (one_le_of_add_one_le (add_one_le_succ hm)) J)
          ((prodSqMap sqMap (m + 1) (one_le_of_add_one_le (add_one_le_succ hm)) J)
            (emBasepoint (m + 1))))
        ((m + 1) + (N - 1)),
      cohomologyMap (homotopyFiberIncl
          (prodSqMap sqMap (m + 1) (one_le_of_add_one_le (add_one_le_succ hm)) J)
          (emBasepoint (m + 1))) ((m + 1) + (N - 1)) φ_next =
        (∑ r : Fin (J + 1),
          if hr : 2 ^ r.1 ≤ N then
            coefActLow S α z N hN (m + 1) r.1 hr
              (loopClass S σ ι (m + 1) J (one_le_of_add_one_le (add_one_le_succ hm))
                ((prodSqMap sqMap (m + 1) (one_le_of_add_one_le (add_one_le_succ hm)) J)
                  (emBasepoint (m + 1))) r)
          else 0) ∧
      cohomologyMap (T.suspE m (one_le_of_add_one_le hm)) ((m + 1) + (N - 1)) φ_next -
        cohomologyCast (add_succ_comm_sub m N)
          (σ.susp (m + (N - 1)) (one_le_add_right (one_le_of_add_one_le hm)) φ_m) = 0 := by
  have hm1 : 1 ≤ m := one_le_of_add_one_le hm
  have hm' : N + 1 ≤ m + 1 := add_one_le_succ hm
  have hm1' : 1 ≤ m + 1 := one_le_of_add_one_le hm'
  have hdeg_pos : 1 ≤ m + (N - 1) := one_le_add_right hm1
  obtain ⟨ψ, hψ⟩ := genStableSerreLift S α σ hS hα hσ ι sqMap z N hN (by omega) J hcut hrel T
    (m + 1) hm1'
  let δ_susp :=
    cohomologyMap (T.suspE m hm1) ((m + 1) + (N - 1)) ψ -
      cohomologyCast (add_succ_comm_sub m N) (σ.susp (m + (N - 1)) hdeg_pos φ_m)
  let δ :=
    (σ.susp (m + (N - 1)) hdeg_pos).symm (cohomologyCast (add_succ_comm_sub m N).symm δ_susp)
  have hδ_susp : cohomologyCast (add_succ_comm_sub m N)
      (σ.susp (m + (N - 1)) hdeg_pos δ) = δ_susp := by
    dsimp only [δ]
    rw [LinearEquiv.apply_symm_apply, Aux.cohomologyCast_comp]; rfl
  have hδ_ker :
      cohomologyMap (homotopyFiberIncl (prodSqMap sqMap m hm1 J) (emBasepoint m))
        (m + (N - 1)) δ = 0 := by
    apply (σ.susp (m + (N - 1)) hdeg_pos).injective
    apply (cohomologyCast (add_succ_comm_sub m N)).injective
    rw [map_zero, map_zero, hσ.natural, ← Aux.cohomologyMap_cast, hδ_susp]
    dsimp only [δ_susp]
    rw [map_sub]
    have hterm1 :
        cohomologyMap (suspMap (homotopyFiberIncl (prodSqMap sqMap m hm1 J) (emBasepoint m)))
            ((m + 1) + (N - 1))
            (cohomologyMap (T.suspE m hm1) ((m + 1) + (N - 1)) ψ) =
          ∑ r : Fin (J + 1),
            if hr : 2 ^ r.1 ≤ N then
              coefActLow S α z N hN (m + 1) r.1 hr
                (cohomologyCast (by have := Nat.two_pow_pos r.1; omega :
                    (m + 2 ^ r.1 - 1) + 1 = (m + 1) + 2 ^ r.1 - 1)
                  (σ.susp (m + 2 ^ r.1 - 1) (by have := Nat.two_pow_pos r.1; omega)
                    (loopClass S σ ι m J hm1 ((prodSqMap sqMap m hm1 J) (emBasepoint m)) r)))
            else 0 := by
      have hcomp1 :
          cohomologyMap (suspMap (homotopyFiberIncl (prodSqMap sqMap m hm1 J) (emBasepoint m)))
              ((m + 1) + (N - 1))
              (cohomologyMap (T.suspE m hm1) ((m + 1) + (N - 1)) ψ) =
            cohomologyMap ((T.suspE m hm1).comp
              (suspMap (homotopyFiberIncl (prodSqMap sqMap m hm1 J) (emBasepoint m))))
              ((m + 1) + (N - 1)) ψ := by
        rw [cohomologyMap_comp, LinearMap.comp_apply]
      rw [hcomp1, T.hsusp_comm m hm1, cohomologyMap_comp, LinearMap.comp_apply, hψ, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : 2 ^ r.1 ≤ N
      · rw [dif_pos hr, dif_pos hr, Aux.cohomologyMap_coefActLow hα, T.hsuspF_loop m hm1 r]
      · rw [dif_neg hr, dif_neg hr, map_zero]
    have hterm2 :
        cohomologyMap (suspMap (homotopyFiberIncl (prodSqMap sqMap m hm1 J) (emBasepoint m)))
            ((m + 1) + (N - 1))
            (cohomologyCast (add_succ_comm_sub m N) (σ.susp (m + (N - 1)) hdeg_pos φ_m)) =
          ∑ r : Fin (J + 1),
            if hr : 2 ^ r.1 ≤ N then
              coefActLow S α z N hN (m + 1) r.1 hr
                (cohomologyCast (by have := Nat.two_pow_pos r.1; omega :
                    (m + 2 ^ r.1 - 1) + 1 = (m + 1) + 2 ^ r.1 - 1)
                  (σ.susp (m + 2 ^ r.1 - 1) (by have := Nat.two_pow_pos r.1; omega)
                    (loopClass S σ ι m J hm1 ((prodSqMap sqMap m hm1 J) (emBasepoint m)) r)))
            else 0 := by
      rw [Aux.cohomologyMap_cast, ← hσ.natural, hφ_m, map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : 2 ^ r.1 ≤ N
      · rw [dif_pos hr, dif_pos hr]
        exact susp_coefActLow hα hσ.props hm1 hr _
      · rw [dif_neg hr, dif_neg hr, map_zero, map_zero]
    rw [hterm1, hterm2, sub_self]
  obtain ⟨b, hb⟩ := genStableSerreKerSubIm sqMap N J hN2 m hm δ hδ_ker
  have hq1 : 1 ≤ N - 1 := by omega
  have hqm : (N - 1) + 2 ≤ m := by omega
  obtain ⟨a, ha⟩ := stableEMSpan S α hS hα ι (N - 1) m hq1 hqm b
  let corr :=
    cohomologyMap (homotopyFiberProj (prodSqMap sqMap (m + 1) hm1' J)
      ((prodSqMap sqMap (m + 1) hm1' J) (emBasepoint (m + 1)))) ((m + 1) + (N - 1))
      (α.act (N - 1) a (m + 1) (ι.ι (m + 1)))
  refine ⟨ψ - corr, ?_, ?_⟩
  · rw [map_sub, hψ]
    have hcorr_zero :
        cohomologyMap (homotopyFiberIncl (prodSqMap sqMap (m + 1) hm1' J) (emBasepoint (m + 1)))
          ((m + 1) + (N - 1)) corr = 0 := by
      dsimp only [corr]
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, proj_comp_incl_eq_const]
      exact Aux.cohomologyMap_const_eq_zero (emBasepoint (m + 1)) ((m + 1) + (N - 1)) (by omega) _
    rw [hcorr_zero, sub_zero]
  · rw [map_sub, sub_right_comm]
    change δ_susp - cohomologyMap (T.suspE m hm1) ((m + 1) + (N - 1)) corr = 0
    have hcorr_susp :
        cohomologyMap (T.suspE m hm1) ((m + 1) + (N - 1)) corr = δ_susp := by
      dsimp only [corr]
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, ← hα.act_natural, T.hsuspE_proj m hm1,
        ← Aux.susp_act hα hσ.props (N - 1) a m hm1, hα.act_natural, ← ha, hb, hδ_susp]
    rw [hcorr_susp, sub_self]

theorem genStablePhiExists
    (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses)
    (sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r)))
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) (hN2 : 2 ≤ N)
    (J : ℕ) (hcut : ∀ r : ℕ, J < r → z r = 0) (hrel : RelHolds S α z N hN)
    (T : GenKMapTower S σ ι sqMap J) :
    Nonempty (GenStablePhi S α σ ι sqMap z N hN J T) := by
  let FiberClass (n : ℕ) :=
    { φ : SingCohomology
        (HomotopyFiber (prodSqMap sqMap ((N + 1) + n) (one_le_of_add_one_le (Nat.le_add_right _ n)) J)
          ((prodSqMap sqMap ((N + 1) + n) (one_le_of_add_one_le (Nat.le_add_right _ n)) J)
            (emBasepoint ((N + 1) + n))))
        (((N + 1) + n) + (N - 1)) //
      cohomologyMap (homotopyFiberIncl
          (prodSqMap sqMap ((N + 1) + n) (one_le_of_add_one_le (Nat.le_add_right _ n)) J)
          (emBasepoint ((N + 1) + n))) (((N + 1) + n) + (N - 1)) φ =
        ∑ r : Fin (J + 1),
          if hr : 2 ^ r.1 ≤ N then
            coefActLow S α z N hN ((N + 1) + n) r.1 hr
              (loopClass S σ ι ((N + 1) + n) J (one_le_of_add_one_le (Nat.le_add_right _ n))
                ((prodSqMap sqMap ((N + 1) + n) (one_le_of_add_one_le (Nat.le_add_right _ n)) J)
                  (emBasepoint ((N + 1) + n))) r)
          else 0 }
  let stepFn : ∀ (n : ℕ) (c : FiberClass n),
      { c' : FiberClass (n + 1) //
        cohomologyMap (T.suspE ((N + 1) + n) (one_le_of_add_one_le (Nat.le_add_right _ n)))
            ((((N + 1) + n) + 1) + (N - 1)) c'.1 -
          cohomologyCast (add_succ_comm_sub ((N + 1) + n) N)
            (σ.susp (((N + 1) + n) + (N - 1))
              (one_le_add_right (one_le_of_add_one_le (Nat.le_add_right _ n))) c.1) = 0 } :=
    fun n c =>
      let h := step_exists S α σ hS hα hσ ι sqMap z N hN hN2 J hcut hrel T
        ((N + 1) + n) (Nat.le_add_right _ n) c.1 c.2
      ⟨⟨Classical.choose h, (Classical.choose_spec h).1⟩, (Classical.choose_spec h).2⟩
  let baseH := genStableSerreLift S α σ hS hα hσ ι sqMap z N hN (by omega) J hcut hrel T
    (N + 1) (by omega)
  let phiRec : ∀ n : ℕ, FiberClass n :=
    Nat.rec ⟨Classical.choose baseH, Classical.choose_spec baseH⟩ (fun n c => (stepFn n c).1)
  have hphiRec_succ : ∀ n : ℕ,
      cohomologyMap (T.suspE ((N + 1) + n) (one_le_of_add_one_le (Nat.le_add_right _ n)))
          ((((N + 1) + n) + 1) + (N - 1)) (phiRec (n + 1)).1 -
        cohomologyCast (add_succ_comm_sub ((N + 1) + n) N)
          (σ.susp (((N + 1) + n) + (N - 1))
            (one_le_add_right (one_le_of_add_one_le (Nat.le_add_right _ n))) (phiRec n).1) = 0 :=
    fun n => (stepFn n (phiRec n)).2
  let castPhi : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (hm₁ : N + 1 ≤ m₁),
      SingCohomology (HomotopyFiber (prodSqMap sqMap m₁ (one_le_of_add_one_le hm₁) J)
        ((prodSqMap sqMap m₁ (one_le_of_add_one_le hm₁) J) (emBasepoint m₁))) (m₁ + (N - 1)) →
      SingCohomology (HomotopyFiber (prodSqMap sqMap m₂ (one_le_of_add_one_le (h ▸ hm₁)) J)
        ((prodSqMap sqMap m₂ (one_le_of_add_one_le (h ▸ hm₁)) J) (emBasepoint m₂))) (m₂ + (N - 1)) := by
    intro m₁ m₂ h hm₁ x; subst h; exact x
  let phiAt : ∀ (m : ℕ) (hm : N + 1 ≤ m),
      SingCohomology
        (HomotopyFiber (prodSqMap sqMap m (one_le_of_add_one_le hm) J)
          ((prodSqMap sqMap m (one_le_of_add_one_le hm) J) (emBasepoint m)))
        (m + (N - 1)) :=
    fun m hm =>
      castPhi (by omega : (N + 1) + (m - (N + 1)) = m)
        (Nat.le_add_right _ _) (phiRec (m - (N + 1))).1
  have hcastPhi_eq : ∀ {j n : ℕ} (h : (N + 1) + j = (N + 1) + n),
      castPhi h (Nat.le_add_right _ j) (phiRec j).1 = (phiRec n).1 := by
    intro j n h; have hjn : j = n := by omega
    subst hjn; dsimp only [castPhi]
  have hphiAt_eq : ∀ (n : ℕ) (hm : N + 1 ≤ (N + 1) + n),
      phiAt ((N + 1) + n) hm = (phiRec n).1 :=
    fun n _ => hcastPhi_eq _
  refine ⟨{ φ := phiAt, hφ_fiber := ?_, hsusp_compat := ?_ }⟩
  · intro m hm
    have hm_eq : (N + 1) + (m - (N + 1)) = m := by omega
    generalize m - (N + 1) = n at hm_eq
    subst hm_eq
    rw [hphiAt_eq n hm]
    exact (phiRec n).2
  · intro m hm
    have hm_eq : (N + 1) + (m - (N + 1)) = m := by omega
    generalize m - (N + 1) = n at hm_eq
    subst hm_eq
    have h1 : phiAt ((N + 1) + n) hm = (phiRec n).1 := hphiAt_eq n hm
    have h2 : phiAt (((N + 1) + n) + 1) (add_one_le_succ hm) = (phiRec (n + 1)).1 :=
      hphiAt_eq (n + 1) (add_one_le_succ hm)
    rw [h1, h2, hphiRec_succ n]
    exact Submodule.zero_mem _

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenStablePhi
