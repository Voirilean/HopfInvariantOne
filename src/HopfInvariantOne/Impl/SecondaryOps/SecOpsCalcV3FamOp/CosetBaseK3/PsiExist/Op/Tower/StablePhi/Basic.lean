import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiSplit
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Lift.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Basic

/-!
# Stable-Range Universal Classes `φ_m` and Suspension Compatibility (`m ≥ 6`)

Assembles `StablePhiK2Exists` (Adams 1960, §§3.3–3.6) from:
1. `stableSerreLiftK2`: existence of `φ_m ∈ H^{m + (d₂.N - 1)}(E_m; ℤ₂)` restricting to the
   universal fiber cycle `∑_r (d₂.z r) · loopClass r`.
2. `stableSerreKerSubImK2`: Serre exactness `ker(i_m^*) ⊆ im(p_m^*)` in degree `m + (d₂.N - 1)`.
3. `stableEMDeg4Span`: Serre's basis `{Sq^4 ι_m, Sq^3 Sq^1 ι_m}` for `H^{m + 4}(K(ℤ₂, m); ℤ₂)`.

Together (2) and (3) show `i_m^*` is injective in degree `m + (d₂.N - 1)` for `m ≥ 6` because
`p_m^*(Sq^{2^r} ι_m) = 0` for `r = 0, 2`; hence `(T.suspE m)^* φ_{m+1} = σ(φ_m)` holds on the nose,
giving `hsusp_compat` (in `indeterminacy` via `0 ∈ indeterminacy`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Basic

open scoped Classical
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePhiSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

noncomputable section

private lemma proj_sq_pow_eq_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses} {d₂ : StdCycle S α 2}
    (T : KMapTowerK2 S α σ ι d₂) {m : ℕ} (hm1 : 1 ≤ m) (r : Fin (d₂.J + 1)) :
    cohomologyMap (homotopyFiberProj (T.kMap m hm1) ((T.kMap m hm1) (emBasepoint m)))
      (m + 2 ^ r.1) (S.sq (2 ^ r.1) m (ι.ι m)) = 0 := by
  rw [← T.hkMap m hm1 r, ← LinearMap.comp_apply, ← cohomologyMap_comp]
  have hassoc :
      ((emProdProj m d₂.J r).comp (T.kMap m hm1)).comp
        (homotopyFiberProj (T.kMap m hm1) ((T.kMap m hm1) (emBasepoint m))) =
      (emProdProj m d₂.J r).comp
        ((T.kMap m hm1).comp
          (homotopyFiberProj (T.kMap m hm1) ((T.kMap m hm1) (emBasepoint m)))) := rfl
  rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply]
  exact cohomologyMap_eq_zero_of_nullhomotopic (Nat.le_add_right_of_le hm1) _
    ⟨(T.kMap m hm1) (emBasepoint m),
      kMap_comp_proj_nullhomotopic (T.kMap m hm1) ((T.kMap m hm1) (emBasepoint m))⟩

private lemma proj_deg4_eq_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hS : SteenrodSquaresAxioms S)
    {ι : EMFundClasses} {d₂ : StdCycle S α 2}
    (T : KMapTowerK2 S α σ ι d₂) {m : ℕ} (hm : 6 ≤ m)
    (b : SingCohomology (emSpace m) (m + (d₂.N - 1))) :
    cohomologyMap (homotopyFiberProj (T.kMap m (by omega))
      ((T.kMap m (by omega)) (emBasepoint m))) (m + (d₂.N - 1)) b = 0 := by
  have hdeg : m + (d₂.N - 1) = m + 4 := by
    have hN := d₂.hNk
    omega
  let b4 : SingCohomology (emSpace m) (m + 4) := cohomologyCast hdeg b
  obtain ⟨c₁, c₂, hb4⟩ := EMDeg4.Basic.stableEMDeg4Span S hS ι m hm b4
  have hb_eq : b = cohomologyCast hdeg.symm b4 := by
    change b = cohomologyCast hdeg.symm (cohomologyCast hdeg b)
    rw [cohomologyCast_comp]
    rfl
  rw [hb_eq, hb4, cohomologyMap_cast, map_add, map_smul, map_smul, cohomologyMap_cast]
  have hr0 : 0 < d₂.J + 1 := Nat.succ_pos _
  have hr2 : 2 < d₂.J + 1 := by have := d₂.hJk; omega
  have hsq4 :
      cohomologyMap (homotopyFiberProj (T.kMap m (by omega))
        ((T.kMap m (by omega)) (emBasepoint m))) (m + 4) (S.sq 4 m (ι.ι m)) = 0 :=
    proj_sq_pow_eq_zero T (by omega : 1 ≤ m) ⟨2, hr2⟩
  have hsq1 :
      cohomologyMap (homotopyFiberProj (T.kMap m (by omega))
        ((T.kMap m (by omega)) (emBasepoint m))) (m + 1) (S.sq 1 m (ι.ι m)) = 0 :=
    proj_sq_pow_eq_zero T (by omega : 1 ≤ m) ⟨0, hr0⟩
  have hsq31 :
      cohomologyMap (homotopyFiberProj (T.kMap m (by omega))
        ((T.kMap m (by omega)) (emBasepoint m))) ((m + 1) + 3)
        (S.sq 3 (m + 1) (S.sq 1 m (ι.ι m))) = 0 := by
    rw [← hS.natural 3 (homotopyFiberProj (T.kMap m (by omega))
      ((T.kMap m (by omega)) (emBasepoint m))) (m + 1) (S.sq 1 m (ι.ι m)), hsq1, map_zero]
  rw [hsq4, hsq31, map_zero, smul_zero, smul_zero, add_zero, map_zero]

private lemma fiber_incl_eq_zero_imp_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hS : SteenrodSquaresAxioms S)
    (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    {ι : EMFundClasses} {d₂ : StdCycle S α 2}
    (T : KMapTowerK2 S α σ ι d₂) {m : ℕ} (hm : 6 ≤ m)
    {x : SingCohomology
      (HomotopyFiber (T.kMap m (by omega)) ((T.kMap m (by omega)) (emBasepoint m)))
      (m + (d₂.N - 1))}
    (hx : cohomologyMap (homotopyFiberIncl (T.kMap m (by omega)) (emBasepoint m))
      (m + (d₂.N - 1)) x = 0) : x = 0 := by
  obtain ⟨b, rfl⟩ :=
    Exact.Basic.stableSerreKerSubImK2 S α σ hS hα hσ ι d₂ T m hm x hx
  exact proj_deg4_eq_zero hS T hm b

theorem stablePhiK2Exists : StablePhiK2Exists := by
  intro S α σ hS hα hσ ι d₂ T
  have hlift : ∀ (m : ℕ) (hm : 6 ≤ m),
      ∃ φ : SingCohomology
          (HomotopyFiber (T.kMap m (by omega)) ((T.kMap m (by omega)) (emBasepoint m)))
          (m + (d₂.N - 1)),
        cohomologyMap (homotopyFiberIncl (T.kMap m (by omega)) (emBasepoint m))
            (m + (d₂.N - 1)) φ =
          ∑ r : Fin (d₂.J + 1),
            coefActLow S α d₂.z d₂.N d₂.hN m r.1
              (by
                have hle : r.1 ≤ 2 := by
                  have hr := Nat.lt_succ_iff.mp r.2
                  have hJk := d₂.hJk
                  omega
                have hpow : 2 ^ r.1 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hle
                have hNk := d₂.hNk
                omega)
              (loopClass S σ ι m d₂.J (by omega)
                ((T.kMap m (by omega)) (emBasepoint m)) r) :=
    fun m hm => Lift.Basic.stableSerreLiftK2 S α σ hS hα hσ ι d₂ T m hm
  let φ : ∀ (m : ℕ) (hm : 6 ≤ m),
      SingCohomology
        (HomotopyFiber (T.kMap m (by omega)) ((T.kMap m (by omega)) (emBasepoint m)))
        (m + (d₂.N - 1)) :=
    fun m hm => Classical.choose (hlift m hm)
  have hφ : ∀ (m : ℕ) (hm : 6 ≤ m),
      cohomologyMap (homotopyFiberIncl (T.kMap m (by omega)) (emBasepoint m))
          (m + (d₂.N - 1)) (φ m hm) =
        ∑ r : Fin (d₂.J + 1),
          coefActLow S α d₂.z d₂.N d₂.hN m r.1
            (by
              have hle : r.1 ≤ 2 := by
                have hr := Nat.lt_succ_iff.mp r.2
                have hJk := d₂.hJk
                omega
              have hpow : 2 ^ r.1 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hle
              have hNk := d₂.hNk
              omega)
            (loopClass S σ ι m d₂.J (by omega)
              ((T.kMap m (by omega)) (emBasepoint m)) r) :=
    fun m hm => Classical.choose_spec (hlift m hm)
  refine ⟨⟨φ, hφ, ?_⟩⟩
  intro m hm
  have hm1 : 1 ≤ m := by omega
  have hm1' : 6 ≤ m + 1 := by omega
  have hdeg_succ : (m + (d₂.N - 1)) + 1 = (m + 1) + (d₂.N - 1) := by omega
  let δ :=
    cohomologyMap (T.suspE m hm1) ((m + 1) + (d₂.N - 1)) (φ (m + 1) hm1') -
      cohomologyCast hdeg_succ (σ.susp (m + (d₂.N - 1)) (by omega) (φ m hm))
  have hδ_zero : δ = 0 := by
    let x :=
      (σ.susp (m + (d₂.N - 1)) (by omega)).symm (cohomologyCast hdeg_succ.symm δ)
    have hδ_eq : δ = cohomologyCast hdeg_succ (σ.susp (m + (d₂.N - 1)) (by omega) x) := by
      dsimp only [x]
      rw [LinearEquiv.apply_symm_apply, cohomologyCast_comp]
      rfl
    have hi_δ :
        cohomologyMap (suspMap (homotopyFiberIncl (T.kMap m hm1) (emBasepoint m)))
          ((m + 1) + (d₂.N - 1)) δ = 0 := by
      dsimp only [δ]
      rw [map_sub, ← LinearMap.comp_apply, ← cohomologyMap_comp, T.hsusp_comm m hm1,
        cohomologyMap_comp, LinearMap.comp_apply, hφ (m + 1) hm1', map_sum]
      have hterm1 :
          (∑ r : Fin (d₂.J + 1),
            cohomologyMap (T.suspF m hm1) ((m + 1) + (d₂.N - 1))
              (coefActLow S α d₂.z d₂.N d₂.hN (m + 1) r.1
                (by
                  have hle : r.1 ≤ 2 := by
                    have hr := Nat.lt_succ_iff.mp r.2; have hJk := d₂.hJk; omega
                  have hpow : 2 ^ r.1 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hle
                  have hNk := d₂.hNk; omega)
                (loopClass S σ ι (m + 1) d₂.J (by omega)
                  ((T.kMap (m + 1) (by omega)) (emBasepoint (m + 1))) r))) =
          cohomologyCast hdeg_succ
            (σ.susp (m + (d₂.N - 1)) (by omega)
              (∑ r : Fin (d₂.J + 1),
                coefActLow S α d₂.z d₂.N d₂.hN m r.1
                  (by
                    have hle : r.1 ≤ 2 := by
                      have hr := Nat.lt_succ_iff.mp r.2; have hJk := d₂.hJk; omega
                    have hpow : 2 ^ r.1 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hle
                    have hNk := d₂.hNk; omega)
                  (loopClass S σ ι m d₂.J hm1 ((T.kMap m hm1) (emBasepoint m)) r))) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hr_pow : 2 ^ r.1 ≤ d₂.N := by
          have hle : r.1 ≤ 2 := by
            have hr := Nat.lt_succ_iff.mp r.2; have hJk := d₂.hJk; omega
          have hpow : 2 ^ r.1 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hle
          have hNk := d₂.hNk; omega
        have hr1 : 1 ≤ m + 2 ^ r.1 - 1 := by have := Nat.two_pow_pos r.1; omega
        have hdeg_r : (m + 2 ^ r.1 - 1) + 1 = (m + 1) + 2 ^ r.1 - 1 := by
          have := Nat.two_pow_pos r.1; omega
        rw [cohomologyMap_coefActLow hα (T.suspF m hm1), T.hsuspF_loop m hm1 r]
        unfold coefActLow
        rw [susp_cohomologyCast σ (by have := Nat.two_pow_pos r.1; omega) (by omega),
          cohomologyCast_comp, act_cohomologyCast α (d₂.N - 2 ^ r.1) ⟨d₂.z r.1, (d₂.hN r.1).2⟩ hdeg_r,
          cohomologyCast_comp]
        have hs := susp_act hα hσ.props (d₂.N - 2 ^ r.1) ⟨d₂.z r.1, (d₂.hN r.1).2⟩
          (m + 2 ^ r.1 - 1) hr1 (loopClass S σ ι m d₂.J hm1 ((T.kMap m hm1) (emBasepoint m)) r)
        have hs' := congrArg (cohomologyCast (by have := Nat.two_pow_pos r.1; omega :
          ((m + 2 ^ r.1 - 1) + 1) + (d₂.N - 2 ^ r.1) = (m + 1) + (d₂.N - 1))) hs
        rw [cohomologyCast_comp] at hs'
        exact hs'.symm
      rw [hterm1, cohomologyMap_cast, ← hσ.natural (homotopyFiberIncl (T.kMap m hm1) (emBasepoint m))
        (m + (d₂.N - 1)) (by omega) (φ m hm), hφ m hm, sub_self]
    have hix :
        cohomologyMap (homotopyFiberIncl (T.kMap m hm1) (emBasepoint m)) (m + (d₂.N - 1)) x = 0 := by
      have h1 : cohomologyCast hdeg_succ
          (σ.susp (m + (d₂.N - 1)) (by omega)
            (cohomologyMap (homotopyFiberIncl (T.kMap m hm1) (emBasepoint m))
              (m + (d₂.N - 1)) x)) = 0 := by
        rw [hσ.natural (homotopyFiberIncl (T.kMap m hm1) (emBasepoint m))
          (m + (d₂.N - 1)) (by omega) x, ← cohomologyMap_cast, ← hδ_eq]
        exact hi_δ
      have h2 := congrArg (cohomologyCast hdeg_succ.symm) h1
      rw [cohomologyCast_comp, map_zero] at h2
      have h3 : σ.susp (m + (d₂.N - 1)) (by omega)
          (cohomologyMap (homotopyFiberIncl (T.kMap m hm1) (emBasepoint m))
            (m + (d₂.N - 1)) x) = 0 := by
        simpa [cohomologyCast] using h2
      exact (σ.susp (m + (d₂.N - 1)) (by omega)).injective (by rw [h3, map_zero])
    have hx0 : x = 0 := fiber_incl_eq_zero_imp_zero hS hα hσ T hm hix
    rw [hδ_eq, hx0, map_zero, map_zero]
  change δ ∈ indeterminacy S α d₂.z d₂.N d₂.hN (m + 1)
  rw [hδ_zero]
  exact Submodule.zero_mem _

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Basic
