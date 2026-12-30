import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.Lift.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.Exact.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

/-!
# Reduction for `M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI`

Constructs `StablePhi S α σ ι d T` for all `k ≥ 3` and `m ≥ d.N + 1` by induction on
`n = m - (d.N + 1)`, combining:
1. `StableSerreLift`: existence of a raw fiber-lifting class `ψ` at each `m ≥ d.N + 1`;
2. `StableSerreKerSubIm`: exactness `ker(i_m^*) ⊆ im(p_m^*)` to pull the desuspended
   suspension discrepancy back to `H^{m + (d.N - 1)}(K(ℤ₂, m))`;
3. `StableEMSpan`: writing the base discrepancy as `a · ι_m` (`a ∈ A_{d.N - 1}`) and
   adjusting `ψ` by `p_{m+1}^*(a · ι_{m+1})` to achieve exact suspension compatibility
   (hence zero discrepancy, which lies in `indeterminacy`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.Basic

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.HomotopyInvariance
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build

noncomputable section

private lemma one_le_of_add_one_le {N m : ℕ} (hm : N + 1 ≤ m) : 1 ≤ m := by omega
private lemma add_one_le_succ {N m : ℕ} (hm : N + 1 ≤ m) : N + 1 ≤ m + 1 := by omega
private lemma one_le_add_right {m a : ℕ} (hm : 1 ≤ m) : 1 ≤ m + a := by omega
private lemma add_succ_comm_sub (m N : ℕ) : (m + (N - 1)) + 1 = (m + 1) + (N - 1) := by omega

private lemma proj_comp_incl_eq_const {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (b₀ : B) :
    (homotopyFiberProj k (k b₀)).comp (homotopyFiberIncl k b₀) = ContinuousMap.const _ b₀ := by
  ext _; rfl

private lemma r_pow_le_N {S : SteenrodSquareOperations} {α : SteenrodAction S} {k : ℕ}
    (d : StdCycle S α k) (r : Fin (d.J + 1)) : 2 ^ r.1 ≤ d.N := by
  have hle : r.1 ≤ k := by
    have hr := Nat.lt_succ_iff.mp r.2
    have hJk := d.hJk
    omega
  have hpow : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hle
  have hNk := d.hNk
  omega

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

private lemma step_exists
    (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (k : ℕ) (hk : 3 ≤ k) (d : StdCycle S α k)
    (T : KMapTower S α σ ι d) (m : ℕ) (hm : d.N + 1 ≤ m)
    (φ_m : SingCohomology
      (HomotopyFiber (T.kMap m (one_le_of_add_one_le hm))
        ((T.kMap m (one_le_of_add_one_le hm)) (emBasepoint m)))
      (m + (d.N - 1)))
    (hφ_m : cohomologyMap (homotopyFiberIncl (T.kMap m (one_le_of_add_one_le hm)) (emBasepoint m))
        (m + (d.N - 1)) φ_m =
      ∑ r : Fin (d.J + 1),
        coefActLow S α d.z d.N d.hN m r.1 (r_pow_le_N d r)
          (loopClass S σ ι m d.J (one_le_of_add_one_le hm)
            ((T.kMap m (one_le_of_add_one_le hm)) (emBasepoint m)) r)) :
    ∃ φ_next : SingCohomology
        (HomotopyFiber (T.kMap (m + 1) (one_le_of_add_one_le (add_one_le_succ hm)))
          ((T.kMap (m + 1) (one_le_of_add_one_le (add_one_le_succ hm))) (emBasepoint (m + 1))))
        ((m + 1) + (d.N - 1)),
      cohomologyMap (homotopyFiberIncl (T.kMap (m + 1) (one_le_of_add_one_le (add_one_le_succ hm)))
          (emBasepoint (m + 1))) ((m + 1) + (d.N - 1)) φ_next =
        ∑ r : Fin (d.J + 1),
          coefActLow S α d.z d.N d.hN (m + 1) r.1 (r_pow_le_N d r)
            (loopClass S σ ι (m + 1) d.J (one_le_of_add_one_le (add_one_le_succ hm))
              ((T.kMap (m + 1) (one_le_of_add_one_le (add_one_le_succ hm))) (emBasepoint (m + 1))) r) ∧
      cohomologyMap (T.suspE m (one_le_of_add_one_le hm)) ((m + 1) + (d.N - 1)) φ_next -
        cohomologyCast (add_succ_comm_sub m d.N)
          (σ.susp (m + (d.N - 1)) (one_le_add_right (one_le_of_add_one_le hm)) φ_m) = 0 := by
  have hm1 : 1 ≤ m := one_le_of_add_one_le hm
  have hm' : d.N + 1 ≤ m + 1 := add_one_le_succ hm
  have hm1' : 1 ≤ m + 1 := one_le_of_add_one_le hm'
  have hdeg_pos : 1 ≤ m + (d.N - 1) := one_le_add_right hm1
  obtain ⟨ψ, hψ⟩ := Lift.Basic.stableSerreLift S α σ hS hα hσ ι k hk d T (m + 1) hm'
  let δ_susp :=
    cohomologyMap (T.suspE m hm1) ((m + 1) + (d.N - 1)) ψ -
      cohomologyCast (add_succ_comm_sub m d.N) (σ.susp (m + (d.N - 1)) hdeg_pos φ_m)
  let δ :=
    (σ.susp (m + (d.N - 1)) hdeg_pos).symm (cohomologyCast (add_succ_comm_sub m d.N).symm δ_susp)
  have hδ_susp : cohomologyCast (add_succ_comm_sub m d.N)
      (σ.susp (m + (d.N - 1)) hdeg_pos δ) = δ_susp := by
    dsimp only [δ]
    rw [LinearEquiv.apply_symm_apply, Aux.cohomologyCast_comp]
    rfl
  have hδ_ker :
      cohomologyMap (homotopyFiberIncl (T.kMap m hm1) (emBasepoint m)) (m + (d.N - 1)) δ = 0 := by
    apply (σ.susp (m + (d.N - 1)) hdeg_pos).injective
    apply (cohomologyCast (add_succ_comm_sub m d.N)).injective
    rw [map_zero, map_zero, hσ.natural, ← Aux.cohomologyMap_cast, hδ_susp]
    dsimp only [δ_susp]
    rw [map_sub]
    have hterm1 :
        cohomologyMap (suspMap (homotopyFiberIncl (T.kMap m hm1) (emBasepoint m)))
            ((m + 1) + (d.N - 1))
            (cohomologyMap (T.suspE m hm1) ((m + 1) + (d.N - 1)) ψ) =
          ∑ r : Fin (d.J + 1),
            coefActLow S α d.z d.N d.hN (m + 1) r.1 (r_pow_le_N d r)
              (cohomologyCast (by have := Nat.two_pow_pos r.1; omega :
                  (m + 2 ^ r.1 - 1) + 1 = (m + 1) + 2 ^ r.1 - 1)
                (σ.susp (m + 2 ^ r.1 - 1) (by have := Nat.two_pow_pos r.1; omega)
                  (loopClass S σ ι m d.J hm1 ((T.kMap m hm1) (emBasepoint m)) r))) := by
      have hcomp1 :
          cohomologyMap (suspMap (homotopyFiberIncl (T.kMap m hm1) (emBasepoint m)))
              ((m + 1) + (d.N - 1))
              (cohomologyMap (T.suspE m hm1) ((m + 1) + (d.N - 1)) ψ) =
            cohomologyMap ((T.suspE m hm1).comp
              (suspMap (homotopyFiberIncl (T.kMap m hm1) (emBasepoint m))))
              ((m + 1) + (d.N - 1)) ψ := by
        rw [cohomologyMap_comp, LinearMap.comp_apply]
      rw [hcomp1, T.hsusp_comm m hm1, cohomologyMap_comp, LinearMap.comp_apply, hψ, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Aux.cohomologyMap_coefActLow hα, T.hsuspF_loop m hm1 r]
    have hterm2 :
        cohomologyMap (suspMap (homotopyFiberIncl (T.kMap m hm1) (emBasepoint m)))
            ((m + 1) + (d.N - 1))
            (cohomologyCast (add_succ_comm_sub m d.N) (σ.susp (m + (d.N - 1)) hdeg_pos φ_m)) =
          ∑ r : Fin (d.J + 1),
            coefActLow S α d.z d.N d.hN (m + 1) r.1 (r_pow_le_N d r)
              (cohomologyCast (by have := Nat.two_pow_pos r.1; omega :
                  (m + 2 ^ r.1 - 1) + 1 = (m + 1) + 2 ^ r.1 - 1)
                (σ.susp (m + 2 ^ r.1 - 1) (by have := Nat.two_pow_pos r.1; omega)
                  (loopClass S σ ι m d.J hm1 ((T.kMap m hm1) (emBasepoint m)) r))) := by
      rw [Aux.cohomologyMap_cast, ← hσ.natural, hφ_m, map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact susp_coefActLow hα hσ.props hm1 (r_pow_le_N d r) _
    rw [hterm1, hterm2, sub_self]
  obtain ⟨b, hb⟩ := Exact.Basic.stableSerreKerSubIm S α σ hS hα hσ ι k hk d T m hm δ hδ_ker
  have hq1 : 1 ≤ d.N - 1 := by
    have hNk := d.hNk
    have hpow : 8 ≤ 2 ^ k := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hqm : (d.N - 1) + 2 ≤ m := by omega
  obtain ⟨a, ha⟩ := EMSpan.Basic.stableEMSpan S α hS hα ι (d.N - 1) m hq1 hqm b
  let corr :=
    cohomologyMap (homotopyFiberProj (T.kMap (m + 1) hm1')
      ((T.kMap (m + 1) hm1') (emBasepoint (m + 1)))) ((m + 1) + (d.N - 1))
      (α.act (d.N - 1) a (m + 1) (ι.ι (m + 1)))
  refine ⟨ψ - corr, ?_, ?_⟩
  · rw [map_sub, hψ]
    have hcorr_zero :
        cohomologyMap (homotopyFiberIncl (T.kMap (m + 1) hm1') (emBasepoint (m + 1)))
          ((m + 1) + (d.N - 1)) corr = 0 := by
      dsimp only [corr]
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, proj_comp_incl_eq_const]
      exact Aux.cohomologyMap_const_eq_zero (emBasepoint (m + 1)) ((m + 1) + (d.N - 1)) (by omega) _
    rw [hcorr_zero, sub_zero]
  · rw [map_sub, sub_right_comm]
    change δ_susp - cohomologyMap (T.suspE m hm1) ((m + 1) + (d.N - 1)) corr = 0
    have hcorr_susp :
        cohomologyMap (T.suspE m hm1) ((m + 1) + (d.N - 1)) corr = δ_susp := by
      dsimp only [corr]
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, ← hα.act_natural, T.hsuspE_proj m hm1,
        ← Aux.susp_act hα hσ.props (d.N - 1) a m hm1, hα.act_natural, ← ha, hb, hδ_susp]
    rw [hcorr_susp, sub_self]

theorem stablePhiExists : StablePhiExists := by
  intro S α σ hS hα hσ ι k hk d T
  let FiberClass (n : ℕ) :=
    { φ : SingCohomology
        (HomotopyFiber (T.kMap ((d.N + 1) + n) (one_le_of_add_one_le (Nat.le_add_right _ n)))
          ((T.kMap ((d.N + 1) + n) (one_le_of_add_one_le (Nat.le_add_right _ n)))
            (emBasepoint ((d.N + 1) + n))))
        (((d.N + 1) + n) + (d.N - 1)) //
      cohomologyMap (homotopyFiberIncl
          (T.kMap ((d.N + 1) + n) (one_le_of_add_one_le (Nat.le_add_right _ n)))
          (emBasepoint ((d.N + 1) + n))) (((d.N + 1) + n) + (d.N - 1)) φ =
        ∑ r : Fin (d.J + 1),
          coefActLow S α d.z d.N d.hN ((d.N + 1) + n) r.1 (r_pow_le_N d r)
            (loopClass S σ ι ((d.N + 1) + n) d.J (one_le_of_add_one_le (Nat.le_add_right _ n))
              ((T.kMap ((d.N + 1) + n) (one_le_of_add_one_le (Nat.le_add_right _ n)))
                (emBasepoint ((d.N + 1) + n))) r) }
  let stepFn : ∀ (n : ℕ) (c : FiberClass n),
      { c' : FiberClass (n + 1) //
        cohomologyMap (T.suspE ((d.N + 1) + n) (one_le_of_add_one_le (Nat.le_add_right _ n)))
            ((((d.N + 1) + n) + 1) + (d.N - 1)) c'.1 -
          cohomologyCast (add_succ_comm_sub ((d.N + 1) + n) d.N)
            (σ.susp (((d.N + 1) + n) + (d.N - 1))
              (one_le_add_right (one_le_of_add_one_le (Nat.le_add_right _ n))) c.1) = 0 } :=
    fun n c =>
      let h := step_exists S α σ hS hα hσ ι k hk d T ((d.N + 1) + n) (Nat.le_add_right _ n) c.1 c.2
      ⟨⟨Classical.choose h, (Classical.choose_spec h).1⟩, (Classical.choose_spec h).2⟩
  let baseH := Lift.Basic.stableSerreLift S α σ hS hα hσ ι k hk d T (d.N + 1) le_rfl
  let phiRec : ∀ n : ℕ, FiberClass n :=
    Nat.rec ⟨Classical.choose baseH, Classical.choose_spec baseH⟩ (fun n c => (stepFn n c).1)
  have hphiRec_succ : ∀ n : ℕ,
      cohomologyMap (T.suspE ((d.N + 1) + n) (one_le_of_add_one_le (Nat.le_add_right _ n)))
          ((((d.N + 1) + n) + 1) + (d.N - 1)) (phiRec (n + 1)).1 -
        cohomologyCast (add_succ_comm_sub ((d.N + 1) + n) d.N)
          (σ.susp (((d.N + 1) + n) + (d.N - 1))
            (one_le_add_right (one_le_of_add_one_le (Nat.le_add_right _ n))) (phiRec n).1) = 0 :=
    fun n => (stepFn n (phiRec n)).2
  let castPhi : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (hm₁ : d.N + 1 ≤ m₁),
      SingCohomology (HomotopyFiber (T.kMap m₁ (one_le_of_add_one_le hm₁))
        ((T.kMap m₁ (one_le_of_add_one_le hm₁)) (emBasepoint m₁))) (m₁ + (d.N - 1)) →
      SingCohomology (HomotopyFiber (T.kMap m₂ (one_le_of_add_one_le (h ▸ hm₁)))
        ((T.kMap m₂ (one_le_of_add_one_le (h ▸ hm₁))) (emBasepoint m₂))) (m₂ + (d.N - 1)) := by
    intro m₁ m₂ h hm₁ x
    subst h
    exact x
  let phiAt : ∀ (m : ℕ) (hm : d.N + 1 ≤ m),
      SingCohomology
        (HomotopyFiber (T.kMap m (one_le_of_add_one_le hm))
          ((T.kMap m (one_le_of_add_one_le hm)) (emBasepoint m)))
        (m + (d.N - 1)) :=
    fun m hm =>
      castPhi (by omega : (d.N + 1) + (m - (d.N + 1)) = m)
        (Nat.le_add_right _ _) (phiRec (m - (d.N + 1))).1
  have hcastPhi_eq : ∀ {j n : ℕ} (h : (d.N + 1) + j = (d.N + 1) + n),
      castPhi h (Nat.le_add_right _ j) (phiRec j).1 = (phiRec n).1 := by
    intro j n h
    have hjn : j = n := by omega
    subst hjn
    rfl
  have hphiAt_eq : ∀ (n : ℕ) (hm : d.N + 1 ≤ (d.N + 1) + n),
      phiAt ((d.N + 1) + n) hm = (phiRec n).1 :=
    fun n _ => hcastPhi_eq _
  refine ⟨{ φ := phiAt, hφ_fiber := ?_, hsusp_compat := ?_ }⟩
  · intro m hm
    have hm_eq : (d.N + 1) + (m - (d.N + 1)) = m := by omega
    generalize m - (d.N + 1) = n at hm_eq
    subst hm_eq
    rw [hphiAt_eq n hm]
    exact (phiRec n).2
  · intro m hm
    have hm_eq : (d.N + 1) + (m - (d.N + 1)) = m := by omega
    generalize m - (d.N + 1) = n at hm_eq
    subst hm_eq
    have h1 : phiAt ((d.N + 1) + n) hm = (phiRec n).1 := hphiAt_eq n hm
    have h2 : phiAt (((d.N + 1) + n) + 1) (add_one_le_succ hm) = (phiRec (n + 1)).1 :=
      hphiAt_eq (n + 1) (add_one_le_succ hm)
    rw [h1, h2, hphiRec_succ n]
    exact Submodule.zero_mem _

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.Basic
