import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathTrans
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

/-!
# Stable-Range Serre Fiber Lifting for General `k ≥ 3` (`StableSerreLift`)

Proves `StableSerreLift` directly via `exact_fiber_of_evalSuspLoop`:
given `k ≥ 3`, `d : StdCycle S α k`, `T : KMapTower S α σ ι d`, and `m ≥ d.N + 1`,
we construct the explicit target class `z ∈ H^{m + d.N}(K; ℤ₂)` on
`K = ∏_{r ≤ d.J} K(ℤ₂, m + 2^r)` as
`z = ∑ r : Fin (d.J + 1), (d.z r) · (emProdProj r)^* ι_{m + 2^r}`.
By `T.hkMap`, `hα.act_natural`, and `d.hrel`, `(T.kMap m _)^* z = 0`; by `susp_act` and
`hα.act_natural`, `evalSuspLoop z` equals the target fiber sum
`∑ r, coefActLow (loopClass r)`. Applying `exact_fiber_of_evalSuspLoop` yields the required
universal class `φ ∈ H^{m + (d.N - 1)}(E_m; ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.Lift.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

private lemma cohomologyCast_comp_eq {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma cohomologyMap_cast_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by
  subst h; rfl

private lemma susp_cast_eq {S : SteenrodSquareOperations} (σ : SuspensionStructure S)
    {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (x : SingCohomology X a) :
    σ.susp b hb (cohomologyCast h x) =
      cohomologyCast (congrArg (· + 1) h) (σ.susp a ha x) := by
  subst h; rfl

private lemma act_cast_eq {S : SteenrodSquareOperations} (α : SteenrodAction S)
    {X : Type} [TopologicalSpace X] (d : ℕ) (a : ↥(steenrodDegreePiece d))
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : SingCohomology X m₁) :
    α.act d a m₂ (cohomologyCast h x) =
      cohomologyCast (congrArg (· + d) h) (α.act d a m₁ x) := by
  subst h; rfl

private lemma relTerm_zero_of_not_mem_support {S : SteenrodSquareOperations}
    {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N)
    {X : Type} [TopologicalSpace X] (m r : ℕ) (x : SingCohomology X m)
    (hr : r ∉ z.support) :
    relTerm S α z N hN m r x = 0 := by
  have hz0 : z r = 0 := Finsupp.not_mem_support_iff.mp hr
  unfold relTerm
  split_ifs with hle
  · unfold coefActHigh
    have hsub : (⟨z r, (hN r).2⟩ : ↥(steenrodDegreePiece (N - 2 ^ r))) = 0 :=
      Subtype.ext hz0
    rw [hsub, act_zero_elem hα, map_zero]
  · rfl

theorem stableSerreLift : StableSerreLift := by
  intro S α σ hS hα hσ ι k hk d T m hm
  have hm1 : 1 ≤ m := by omega
  have hN_pos : 1 ≤ d.N := by rw [d.hNk]; exact Nat.succ_le_succ (Nat.zero_le _)
  have hq : 1 ≤ m + (d.N - 1) := by omega
  have hq_succ : m + d.N = (m + (d.N - 1)) + 1 := by omega
  let K := ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1)
  let kMap : C(emSpace m, K) := T.kMap m hm1
  let y₀ : K := kMap (emBasepoint m)
  have hr_le : ∀ r : Fin (d.J + 1), 2 ^ r.1 ≤ d.N := by
    intro r
    have hle : r.1 ≤ k := by
      have hr := Nat.lt_succ_iff.mp r.2
      have hJk := d.hJk
      omega
    have hpow : 2 ^ r.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hle
    have hNk := d.hNk
    omega
  let zTerm : Fin (d.J + 1) → SingCohomology K ((m + (d.N - 1)) + 1) := fun r =>
    cohomologyCast hq_succ
      (coefActHigh S α d.z d.N d.hN m r.1 (hr_le r)
        (cohomologyMap (emProdProj m d.J r) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1))))
  let z : SingCohomology K ((m + (d.N - 1)) + 1) := ∑ r : Fin (d.J + 1), zTerm r
  -- Step 1: `kMap^* z = 0` by `T.hkMap`, `hα.act_natural`, and `d.hrel`.
  have hkz : cohomologyMap kMap ((m + (d.N - 1)) + 1) z = 0 := by
    have hterm : ∀ r : Fin (d.J + 1),
        cohomologyMap kMap ((m + (d.N - 1)) + 1) (zTerm r) =
          cohomologyCast hq_succ (relTerm S α d.z d.N d.hN m r.1 (ι.ι m)) := by
      intro r
      dsimp only [zTerm]
      rw [cohomologyMap_cast_eq]
      congr 1
      unfold relTerm
      rw [dif_pos (hr_le r)]
      unfold coefActHigh
      rw [cohomologyMap_cast_eq]
      congr 1
      rw [← hα.act_natural]
      congr 1
      have hcomp := LinearMap.congr_fun
        (cohomologyMap_comp (f := kMap) (g := emProdProj m d.J r) (m + 2 ^ r.1))
        (ι.ι (m + 2 ^ r.1))
      simp only [LinearMap.comp_apply] at hcomp
      rw [← hcomp]
      exact T.hkMap m hm1 r
    dsimp only [z]
    rw [map_sum]
    simp_rw [hterm, ← map_sum]
    have hsum_fin :
        (∑ r : Fin (d.J + 1), relTerm S α d.z d.N d.hN m r.1 (ι.ι m)) =
          ∑ r ∈ Finset.range (d.J + 1), relTerm S α d.z d.N d.hN m r (ι.ι m) :=
      Fin.sum_univ_eq_sum_range (fun r => relTerm S α d.z d.N d.hN m r (ι.ι m)) (d.J + 1)
    have hsub : d.z.support ⊆ Finset.range (d.J + 1) := by
      intro r hr
      rw [Finset.mem_range]
      by_contra hlt
      have hgt : d.J < r := by omega
      exact Finsupp.mem_support_iff.mp hr (d.hcut r hgt)
    have hsum_eq :
        (∑ r ∈ Finset.range (d.J + 1), relTerm S α d.z d.N d.hN m r (ι.ι m)) =
          ∑ r ∈ d.z.support, relTerm S α d.z d.N d.hN m r (ι.ι m) := by
      symm
      exact Finset.sum_subset hsub fun r _ hr_not =>
        relTerm_zero_of_not_mem_support hα d.z d.N d.hN m r (ι.ι m) hr_not
    rw [hsum_fin, hsum_eq, d.hrel m (ι.ι m), map_zero]
  -- Step 2: `evalSuspLoop z` equals the target fiber sum.
  have heval :
      evalSuspLoop S σ y₀ (m + (d.N - 1)) hq z =
        ∑ r : Fin (d.J + 1),
          coefActLow S α d.z d.N d.hN m r.1 (hr_le r)
            (loopClass S σ ι m d.J hm1 y₀ r) := by
    dsimp only [z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    apply (σ.susp (m + (d.N - 1)) hq).injective
    -- LHS: `σ.susp (evalSuspLoop zTerm r) = (evalLoop)^* (zTerm r)`
    have hlhs :
        σ.susp (m + (d.N - 1)) hq (evalSuspLoop S σ y₀ (m + (d.N - 1)) hq (zTerm r)) =
          cohomologyMap (evalLoop K y₀) ((m + (d.N - 1)) + 1) (zTerm r) :=
      (σ.susp (m + (d.N - 1)) hq).apply_symm_apply _
    rw [hlhs]
    dsimp only [zTerm]
    unfold coefActHigh coefActLow
    have h2pos : 0 < 2 ^ r.1 := Nat.two_pow_pos r.1
    have hdeg_r : 1 ≤ m + 2 ^ r.1 - 1 := by omega
    rw [cohomologyMap_cast_eq, cohomologyMap_cast_eq, cohomologyCast_comp_eq,
        ← hα.act_natural]
    have hcomp := LinearMap.congr_fun
      (cohomologyMap_comp (f := evalLoop K y₀) (g := emProdProj m d.J r) (m + 2 ^ r.1))
      (ι.ι (m + 2 ^ r.1))
    simp only [LinearMap.comp_apply] at hcomp
    rw [← hcomp]
    -- RHS: push `σ.susp` through `cohomologyCast` and `α.act`, then cancel `σ.susp ∘ σ.susp⁻¹`
    rw [susp_cast_eq σ _ (by omega : 1 ≤ (m + 2 ^ r.1 - 1) + (d.N - 2 ^ r.1)) hq]
    have hsusp_act := susp_act hα hσ.props (d.N - 2 ^ r.1) ⟨d.z r.1, (d.hN r.1).2⟩
      (m + 2 ^ r.1 - 1) hdeg_r (loopClass S σ ι m d.J hm1 y₀ r)
    have hsusp_inv := congrArg
      (cohomologyCast (by omega : ((m + 2 ^ r.1 - 1) + 1) + (d.N - 2 ^ r.1) =
        ((m + 2 ^ r.1 - 1) + (d.N - 2 ^ r.1)) + 1)) hsusp_act
    rw [cohomologyCast_comp_eq] at hsusp_inv
    have hsusp_eq :
        σ.susp ((m + 2 ^ r.1 - 1) + (d.N - 2 ^ r.1)) (by omega)
          (α.act (d.N - 2 ^ r.1) ⟨d.z r.1, (d.hN r.1).2⟩ (m + 2 ^ r.1 - 1)
            (loopClass S σ ι m d.J hm1 y₀ r)) =
        cohomologyCast (by omega : ((m + 2 ^ r.1 - 1) + 1) + (d.N - 2 ^ r.1) =
          ((m + 2 ^ r.1 - 1) + (d.N - 2 ^ r.1)) + 1)
          (α.act (d.N - 2 ^ r.1) ⟨d.z r.1, (d.hN r.1).2⟩ ((m + 2 ^ r.1 - 1) + 1)
            (σ.susp (m + 2 ^ r.1 - 1) hdeg_r (loopClass S σ ι m d.J hm1 y₀ r))) := by
      simpa [cohomologyCast] using hsusp_inv
    rw [hsusp_eq, cohomologyCast_comp_eq]
    have hloop :
        σ.susp (m + 2 ^ r.1 - 1) hdeg_r (loopClass S σ ι m d.J hm1 y₀ r) =
          cohomologyCast (by omega : m + 2 ^ r.1 = (m + 2 ^ r.1 - 1) + 1)
            (cohomologyMap ((emProdProj m d.J r).comp (evalLoop K y₀))
              (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1))) :=
      (σ.susp (m + 2 ^ r.1 - 1) hdeg_r).apply_symm_apply _
    rw [hloop, act_cast_eq, cohomologyCast_comp_eq]
  -- Step 3: Lift `evalSuspLoop z` along `(homotopyFiberIncl kMap (emBasepoint m))^*`.
  obtain ⟨φ, hφ⟩ := exact_fiber_of_evalSuspLoop S σ hS hσ kMap (emBasepoint m) hq z hkz
  exact ⟨φ, hφ.trans heval⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.Lift.Basic
