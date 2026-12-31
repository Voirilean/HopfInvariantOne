import HopfInvariantOne.Specs.SecOpsSysValSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenKMapSusp
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenStablePhi
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenStableProps

/-!
# Stable Additive Two-Stage Postnikov Tower for Arbitrary Minimal Cycles (`N ≥ 2`)

Descends the stable-range universal classes `φ_m` (`m ≥ N + 1`) from `GenStablePhi` down to all
degrees `m ≥ 1` via `φ_m := σ⁻¹((suspE m)^* φ_{m+1})`, propagating fiber restriction, lift
uniqueness, and H-space additivity modulo indeterminacy.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenTower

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
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenKMapSusp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenStablePhi
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenStableProps

/-- A compatible stable additive two-stage Postnikov tower for an arbitrary minimal cycle
`(z, N, hN, J)` over the shared classifying family `sqMap`. -/
structure GenStableAdditiveTower (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (ι : EMFundClasses)
    (sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r)))
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) (J : ℕ) : Type 1 where
  univ : ∀ (m : ℕ) (hm : 1 ≤ m), GenTwoStageUniversalData S α σ ι sqMap z N hN J m hm
  add_exists : ∀ (m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
      (g₁ g₂ : C(Y, HomotopyFiber (prodSqMap sqMap m hm J)
        ((prodSqMap sqMap m hm J) (emBasepoint m)))),
      ∃ g₃ : C(Y, HomotopyFiber (prodSqMap sqMap m hm J)
        ((prodSqMap sqMap m hm J) (emBasepoint m))),
        cohomologyMap ((homotopyFiberProj _ _).comp g₃) m (ι.ι m) =
          cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) +
            cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) ∧
        cohomologyMap g₃ (m + (N - 1)) (univ m hm).φ -
          (cohomologyMap g₁ (m + (N - 1)) (univ m hm).φ +
            cohomologyMap g₂ (m + (N - 1)) (univ m hm).φ) ∈
          indeterminacy S α z N hN m
  susp_map : ∀ (m : ℕ) (hm : 1 ≤ m),
      ∃ s : C(Suspension (HomotopyFiber (prodSqMap sqMap m hm J)
            ((prodSqMap sqMap m hm J) (emBasepoint m))),
          HomotopyFiber (prodSqMap sqMap (m + 1) (by omega) J)
            ((prodSqMap sqMap (m + 1) (by omega) J) (emBasepoint (m + 1)))),
        cohomologyMap ((homotopyFiberProj _ _).comp s) (m + 1) (ι.ι (m + 1)) =
          σ.susp m hm (cohomologyMap (homotopyFiberProj _ _) m (ι.ι m)) ∧
        cohomologyMap s ((m + 1) + (N - 1)) (univ (m + 1) (by omega)).φ -
          cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
            (σ.susp (m + (N - 1)) (by omega) (univ m hm).φ) ∈
          indeterminacy S α z N hN (m + 1)

noncomputable section

private lemma mem_indet_of_susp_mem {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X : Type} [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m)
    {y : SingCohomology X (m + (N - 1))}
    (hy : cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
        (σ.susp (m + (N - 1)) (by omega) y) ∈
      indeterminacy S α z N hN (m + 1)) :
    y ∈ indeterminacy S α z N hN m := by
  let e : SingCohomology X (m + (N - 1)) ≃ₗ[ZMod 2]
      SingCohomology (Suspension X) ((m + 1) + (N - 1)) :=
    (σ.susp (m + (N - 1)) (by omega)).trans
      (cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1)))
  have he : e y ∈ indeterminacy S α z N hN (m + 1) := hy
  have hsymm : ∀ z' ∈ indeterminacy S α z N hN (m + 1), e.symm z' ∈ indeterminacy S α z N hN m := by
    intro z' hz'
    refine Submodule.span_induction
      (p := fun z' _ => e.symm z' ∈ indeterminacy S α z N hN m) ?_ ?_ ?_ ?_ hz'
    · rintro _ ⟨r, hr, w', rfl⟩
      have hr1 : 1 ≤ m + 2 ^ r - 1 := by have := Nat.two_pow_pos r; omega
      have hdeg : (m + 2 ^ r - 1) + 1 = (m + 1) + 2 ^ r - 1 := by
        have := Nat.two_pow_pos r; omega
      let w : SingCohomology X (m + 2 ^ r - 1) :=
        (σ.susp (m + 2 ^ r - 1) hr1).symm (cohomologyCast hdeg.symm w')
      have hw' : cohomologyCast hdeg (σ.susp (m + 2 ^ r - 1) hr1 w) = w' := by
        dsimp [w]; rw [LinearEquiv.apply_symm_apply, cohomologyCast_comp]; rfl
      have hmain : e (coefActLow S α z N hN m r hr w) = coefActLow S α z N hN (m + 1) r hr w' := by
        change cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
            (σ.susp (m + (N - 1)) (by omega) (coefActLow S α z N hN m r hr w)) = _
        unfold coefActLow
        rw [susp_cohomologyCast σ (by have := Nat.two_pow_pos r; omega) (by omega),
          cohomologyCast_comp, ← hw', act_cohomologyCast α (N - 2 ^ r) ⟨z r, (hN r).2⟩ hdeg,
          cohomologyCast_comp]
        have hs := susp_act hα hσ (N - 2 ^ r) ⟨z r, (hN r).2⟩ (m + 2 ^ r - 1) hr1 w
        have hs' := congrArg (cohomologyCast (by have := Nat.two_pow_pos r; omega :
          ((m + 2 ^ r - 1) + 1) + (N - 2 ^ r) = (m + 1) + (N - 1))) hs
        rw [cohomologyCast_comp] at hs'; exact hs'
      rw [← hmain, LinearEquiv.symm_apply_apply]
      exact Submodule.subset_span ⟨r, hr, w, rfl⟩
    · simp
    · intro x₁ x₂ _ _ h₁ h₂; dsimp only; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    · intro c x _ hx; dsimp only; rw [map_smul]; exact Submodule.smul_mem _ c hx
  simpa using hsymm (e y) he

private def φAux {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses}
    {sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r))}
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N} {J : ℕ}
    (T : GenKMapTower S σ ι sqMap J) (P : GenStablePhi S α σ ι sqMap z N hN J T) :
    (gap : ℕ) → (m : ℕ) → (hm : 1 ≤ m) → (N + 1 ≤ m + gap) →
      SingCohomology (HomotopyFiber (prodSqMap sqMap m hm J)
        ((prodSqMap sqMap m hm J) (emBasepoint m))) (m + (N - 1))
  | 0, m, _hm, h => P.φ m (by omega)
  | gap + 1, m, hm, h =>
    if hst : N + 1 ≤ m then
      P.φ m hst
    else
      (σ.susp (m + (N - 1)) (by omega)).symm
        (cohomologyCast (by omega : (m + 1) + (N - 1) = (m + (N - 1)) + 1)
          (cohomologyMap (T.suspE m hm) ((m + 1) + (N - 1))
            (φAux T P gap (m + 1) (by omega) (by omega))))

private lemma φAux_of_stable {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses}
    {sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r))}
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N} {J : ℕ}
    (T : GenKMapTower S σ ι sqMap J) (P : GenStablePhi S α σ ι sqMap z N hN J T) :
    ∀ (gap m : ℕ) (hm : 1 ≤ m) (h : N + 1 ≤ m + gap) (hst : N + 1 ≤ m),
      φAux T P gap m hm h = P.φ m hst
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, _, hst => by simp only [φAux, dif_pos hst]

private lemma φAux_indep {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses}
    {sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r))}
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N} {J : ℕ}
    (T : GenKMapTower S σ ι sqMap J) (P : GenStablePhi S α σ ι sqMap z N hN J T) :
    ∀ (gap₁ gap₂ m : ℕ) (hm : 1 ≤ m) (h₁ : N + 1 ≤ m + gap₁) (h₂ : N + 1 ≤ m + gap₂),
      φAux T P gap₁ m hm h₁ = φAux T P gap₂ m hm h₂
  | 0, gap₂, m, hm, h₁, h₂ => by
    have hst : N + 1 ≤ m := by omega
    rw [φAux_of_stable T P 0 m hm h₁ hst, φAux_of_stable T P gap₂ m hm h₂ hst]
  | gap₁ + 1, gap₂, m, hm, h₁, h₂ => by
    by_cases hst : N + 1 ≤ m
    · rw [φAux_of_stable T P (gap₁ + 1) m hm h₁ hst, φAux_of_stable T P gap₂ m hm h₂ hst]
    · cases gap₂ with
      | zero => omega
      | succ gap₂ =>
        simp only [φAux, dif_neg hst]
        congr 3
        exact φAux_indep T P gap₁ gap₂ (m + 1) (by omega) (by omega) (by omega)

private def φAll {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses}
    {sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r))}
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N} {J : ℕ}
    (T : GenKMapTower S σ ι sqMap J) (P : GenStablePhi S α σ ι sqMap z N hN J T)
    (m : ℕ) (hm : 1 ≤ m) :
    SingCohomology (HomotopyFiber (prodSqMap sqMap m hm J)
      ((prodSqMap sqMap m hm J) (emBasepoint m))) (m + (N - 1)) :=
  φAux T P (N + 1 - m) m hm (by omega)

private lemma φAll_of_stable {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses}
    {sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r))}
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N} {J : ℕ}
    (T : GenKMapTower S σ ι sqMap J) (P : GenStablePhi S α σ ι sqMap z N hN J T)
    (m : ℕ) (hm : 1 ≤ m) (hst : N + 1 ≤ m) :
    φAll T P m hm = P.φ m hst :=
  φAux_of_stable T P (N + 1 - m) m hm (by omega) hst

private lemma φAll_of_lt {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses}
    {sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r))}
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N} {J : ℕ}
    (T : GenKMapTower S σ ι sqMap J) (P : GenStablePhi S α σ ι sqMap z N hN J T)
    (m : ℕ) (hm : 1 ≤ m) (hlt : ¬ N + 1 ≤ m) :
    φAll T P m hm =
      (σ.susp (m + (N - 1)) (by omega)).symm
        (cohomologyCast (by omega : (m + 1) + (N - 1) = (m + (N - 1)) + 1)
          (cohomologyMap (T.suspE m hm) ((m + 1) + (N - 1))
            (φAll T P (m + 1) (by omega)))) := by
  unfold φAll
  rw [φAux_indep T P (N + 1 - m) ((N + 1 - (m + 1)) + 1) m hm (by omega) (by omega)]
  simp only [φAux, dif_neg hlt]

private lemma susp_φAll_of_lt {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses}
    {sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r))}
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N} {J : ℕ}
    (T : GenKMapTower S σ ι sqMap J) (P : GenStablePhi S α σ ι sqMap z N hN J T)
    (m : ℕ) (hm : 1 ≤ m) (hlt : ¬ N + 1 ≤ m) :
    cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
      (σ.susp (m + (N - 1)) (by omega) (φAll T P m hm)) =
    cohomologyMap (T.suspE m hm) ((m + 1) + (N - 1)) (φAll T P (m + 1) (by omega)) := by
  rw [φAll_of_lt T P m hm hlt, LinearEquiv.apply_symm_apply, cohomologyCast_comp]; rfl

private lemma hsusp_compat_all {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses}
    {sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r))}
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N} {J : ℕ}
    (T : GenKMapTower S σ ι sqMap J) (P : GenStablePhi S α σ ι sqMap z N hN J T)
    (m : ℕ) (hm : 1 ≤ m) :
    cohomologyMap (T.suspE m hm) ((m + 1) + (N - 1)) (φAll T P (m + 1) (by omega)) -
      cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
        (σ.susp (m + (N - 1)) (by omega) (φAll T P m hm)) ∈
      indeterminacy S α z N hN (m + 1) := by
  by_cases hst : N + 1 ≤ m
  · rw [φAll_of_stable T P m hm hst, φAll_of_stable T P (m + 1) (by omega) (by omega)]
    exact P.hsusp_compat m hst
  · rw [susp_φAll_of_lt T P m hm hst, sub_self]
    exact Submodule.zero_mem _

private lemma hφ_fiber_all {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses}
    (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    {sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r))}
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N} {J : ℕ}
    (T : GenKMapTower S σ ι sqMap J) (P : GenStablePhi S α σ ι sqMap z N hN J T) :
    ∀ (gap : ℕ) (m : ℕ) (hm : 1 ≤ m), N + 1 - m ≤ gap →
      cohomologyMap (homotopyFiberIncl (prodSqMap sqMap m hm J) (emBasepoint m)) (m + (N - 1))
        (φAll T P m hm) =
      ∑ r : Fin (J + 1),
        if hr : 2 ^ r.1 ≤ N then
          coefActLow S α z N hN m r.1 hr
            (loopClass S σ ι m J hm ((prodSqMap sqMap m hm J) (emBasepoint m)) r)
        else 0
  | 0, m, hm, hgap => by
    have hst : N + 1 ≤ m := by omega
    rw [φAll_of_stable T P m hm hst]; exact P.hφ_fiber m hst
  | gap + 1, m, hm, hgap => by
    by_cases hst : N + 1 ≤ m
    · rw [φAll_of_stable T P m hm hst]; exact P.hφ_fiber m hst
    · have ih := hφ_fiber_all hα hσ T P gap (m + 1) (by omega) (by omega)
      apply (σ.susp (m + (N - 1)) (by omega)).injective
      apply (cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))).injective
      rw [hσ.natural (homotopyFiberIncl (prodSqMap sqMap m hm J) (emBasepoint m)) (m + (N - 1)) (by omega),
        ← cohomologyMap_cast, susp_φAll_of_lt T P m hm hst,
        ← LinearMap.comp_apply, ← cohomologyMap_comp,
        T.hsusp_comm m hm ((m + 1) + (N - 1)),
        cohomologyMap_comp, LinearMap.comp_apply, ih, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : 2 ^ r.1 ≤ N
      · rw [dif_pos hr, dif_pos hr]
        have hr1 : 1 ≤ m + 2 ^ r.1 - 1 := by have := Nat.two_pow_pos r.1; omega
        have hdeg : (m + 2 ^ r.1 - 1) + 1 = (m + 1) + 2 ^ r.1 - 1 := by
          have := Nat.two_pow_pos r.1; omega
        unfold coefActLow
        rw [cohomologyMap_cast, ← hα.act_natural, T.hsuspF_loop m hm r,
          act_cohomologyCast α (N - 2 ^ r.1) ⟨z r.1, (hN r.1).2⟩ hdeg,
          cohomologyCast_comp,
          susp_cohomologyCast σ (by have := Nat.two_pow_pos r.1; omega) (by omega),
          cohomologyCast_comp]
        have hs := susp_act hα hσ.props (N - 2 ^ r.1) ⟨z r.1, (hN r.1).2⟩
          (m + 2 ^ r.1 - 1) hr1 (loopClass S σ ι m J hm ((prodSqMap sqMap m hm J) (emBasepoint m)) r)
        have hs' := congrArg (cohomologyCast (by have := Nat.two_pow_pos r.1; omega :
          ((m + 2 ^ r.1 - 1) + 1) + (N - 2 ^ r.1) = (m + 1) + (N - 1))) hs
        rw [cohomologyCast_comp] at hs'; exact hs'.symm
      · rw [dif_neg hr, dif_neg hr, map_zero, map_zero, map_zero]

private lemma hprops_all {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses}
    (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    {sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r))}
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N} (hN2 : 2 ≤ N) {J : ℕ}
    (T : GenKMapTower S σ ι sqMap J) (P : GenStablePhi S α σ ι sqMap z N hN J T) :
    ∀ (gap : ℕ) (m : ℕ) (hm : 1 ≤ m), N + 1 - m ≤ gap →
      (∀ {Y : Type} [TopologicalSpace Y]
          (g₁ g₂ : C(Y, HomotopyFiber (prodSqMap sqMap m hm J)
            ((prodSqMap sqMap m hm J) (emBasepoint m)))),
          cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) =
            cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) →
          cohomologyMap g₁ (m + (N - 1)) (φAll T P m hm) -
            cohomologyMap g₂ (m + (N - 1)) (φAll T P m hm) ∈
            indeterminacy S α z N hN m) ∧
      (∀ {Y : Type} [TopologicalSpace Y]
          (g₁ g₂ : C(Y, HomotopyFiber (prodSqMap sqMap m hm J)
            ((prodSqMap sqMap m hm J) (emBasepoint m)))),
          ∃ g₃ : C(Y, HomotopyFiber (prodSqMap sqMap m hm J)
            ((prodSqMap sqMap m hm J) (emBasepoint m))),
            cohomologyMap ((homotopyFiberProj _ _).comp g₃) m (ι.ι m) =
              cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) +
                cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) ∧
            cohomologyMap g₃ (m + (N - 1)) (φAll T P m hm) -
              (cohomologyMap g₁ (m + (N - 1)) (φAll T P m hm) +
                cohomologyMap g₂ (m + (N - 1)) (φAll T P m hm)) ∈
              indeterminacy S α z N hN m)
  | 0, m, hm, hgap => by
    have hst : N + 1 ≤ m := by omega
    exact genStablePhiProps S α σ hα ι sqMap z N hN hN2 J T m hst (φAll T P m hm)
      (hφ_fiber_all hα hσ T P (N + 1 - m) m hm (le_refl _))
  | gap + 1, m, hm, hgap => by
    by_cases hst : N + 1 ≤ m
    · exact genStablePhiProps S α σ hα ι sqMap z N hN hN2 J T m hst (φAll T P m hm)
        (hφ_fiber_all hα hσ T P (N + 1 - m) m hm (le_refl _))
    · obtain ⟨huniq_next, hadd_next⟩ := hprops_all hα hσ hN2 T P gap (m + 1) (by omega) (by omega)
      have hpull_base : ∀ {Y : Type} [TopologicalSpace Y]
          (g : C(Y, HomotopyFiber (prodSqMap sqMap m hm J)
            ((prodSqMap sqMap m hm J) (emBasepoint m)))),
          cohomologyMap ((homotopyFiberProj _ _).comp ((T.suspE m hm).comp (suspMap g)))
              (m + 1) (ι.ι (m + 1)) =
            σ.susp m hm (cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m)) := by
        intro Y _ g
        have hassoc : (homotopyFiberProj _ _).comp ((T.suspE m hm).comp (suspMap g)) =
            ((homotopyFiberProj _ _).comp (T.suspE m hm)).comp (suspMap g) := by ext _; rfl
        rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply, T.hsuspE_proj m hm,
          ← hσ.natural g m hm, ← LinearMap.comp_apply, ← cohomologyMap_comp]
      have hpull_phi : ∀ {Y : Type} [TopologicalSpace Y]
          (g : C(Y, HomotopyFiber (prodSqMap sqMap m hm J)
            ((prodSqMap sqMap m hm J) (emBasepoint m)))),
          cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
            (σ.susp (m + (N - 1)) (by omega) (cohomologyMap g (m + (N - 1)) (φAll T P m hm))) =
          cohomologyMap ((T.suspE m hm).comp (suspMap g)) ((m + 1) + (N - 1))
            (φAll T P (m + 1) (by omega)) := by
        intro Y _ g
        rw [hσ.natural g (m + (N - 1)) (by omega), ← cohomologyMap_cast,
          susp_φAll_of_lt T P m hm hst, ← LinearMap.comp_apply, ← cohomologyMap_comp]
      refine ⟨?_, ?_⟩
      · intro Y _ g₁ g₂ hbase
        apply mem_indet_of_susp_mem hα hσ.props hm
        rw [map_sub, map_sub, hpull_phi g₁, hpull_phi g₂]
        exact huniq_next ((T.suspE m hm).comp (suspMap g₁)) ((T.suspE m hm).comp (suspMap g₂))
          (by rw [hpull_base g₁, hpull_base g₂, hbase])
      · intro Y _ g₁ g₂
        obtain ⟨g₃, hg₃_base⟩ := T.base_add_exists m hm g₁ g₂
        refine ⟨g₃, hg₃_base, ?_⟩
        apply mem_indet_of_susp_mem hα hσ.props hm
        rw [map_sub, map_sub, map_add, map_add, hpull_phi g₁, hpull_phi g₂, hpull_phi g₃]
        let g₁' := (T.suspE m hm).comp (suspMap g₁)
        let g₂' := (T.suspE m hm).comp (suspMap g₂)
        let g₃' := (T.suspE m hm).comp (suspMap g₃)
        obtain ⟨g₃'', hg₃''_base, hg₃''_phi⟩ := hadd_next g₁' g₂'
        have hsame_base :
            cohomologyMap ((homotopyFiberProj _ _).comp g₃') (m + 1) (ι.ι (m + 1)) =
            cohomologyMap ((homotopyFiberProj _ _).comp g₃'') (m + 1) (ι.ι (m + 1)) := by
          rw [hg₃''_base, hpull_base g₃, hg₃_base, map_add, hpull_base g₁, hpull_base g₂]
        have hdiff := huniq_next g₃' g₃'' hsame_base
        have hcomb := Submodule.add_mem _ hdiff hg₃''_phi
        have hcancel :
            (cohomologyMap g₃' ((m + 1) + (N - 1)) (φAll T P (m + 1) (by omega)) -
              cohomologyMap g₃'' ((m + 1) + (N - 1)) (φAll T P (m + 1) (by omega))) +
            (cohomologyMap g₃'' ((m + 1) + (N - 1)) (φAll T P (m + 1) (by omega)) -
              (cohomologyMap g₁' ((m + 1) + (N - 1)) (φAll T P (m + 1) (by omega)) +
                cohomologyMap g₂' ((m + 1) + (N - 1)) (φAll T P (m + 1) (by omega)))) =
            cohomologyMap g₃' ((m + 1) + (N - 1)) (φAll T P (m + 1) (by omega)) -
              (cohomologyMap g₁' ((m + 1) + (N - 1)) (φAll T P (m + 1) (by omega)) +
                cohomologyMap g₂' ((m + 1) + (N - 1)) (φAll T P (m + 1) (by omega))) := by
          abel
        rw [hcancel] at hcomb
        exact hcomb

theorem genStableAdditiveTowerExists
    (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses)
    (sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r)))
    (hsqMap : ∀ (m : ℕ) (hm : 1 ≤ m) (r : ℕ),
      cohomologyMap (sqMap m hm r) (m + 2 ^ r) (ι.ι (m + 2 ^ r)) = S.sq (2 ^ r) m (ι.ι m))
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) (hN2 : 2 ≤ N)
    (J : ℕ) (hcut : ∀ r : ℕ, J < r → z r = 0) (hrel : RelHolds S α z N hN) :
    Nonempty (GenStableAdditiveTower S α σ ι sqMap z N hN J) := by
  obtain ⟨T⟩ := genKMapTowerExists S σ hS hσ ι sqMap hsqMap J
  obtain ⟨P⟩ := genStablePhiExists S α σ hS hα hσ ι sqMap z N hN hN2 J hcut hrel T
  refine ⟨{
    univ := fun m hm => {
      φ := φAll T P m hm
      hφ_fiber := hφ_fiber_all hα hσ T P (N + 1 - m) m hm (le_refl _)
    }
    add_exists := fun m hm Y _ g₁ g₂ =>
      (hprops_all hα hσ hN2 T P (N + 1 - m) m hm (le_refl _)).2 g₁ g₂
    susp_map := fun m hm =>
      ⟨T.suspE m hm, T.hsuspE_proj m hm, hsusp_compat_all T P m hm⟩
  }⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenTower
