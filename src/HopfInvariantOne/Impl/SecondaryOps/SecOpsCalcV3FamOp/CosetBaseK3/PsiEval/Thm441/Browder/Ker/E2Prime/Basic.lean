import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Deg2.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.K2H6.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.Basic

/-!
# Reduction of `PsiLoopE2PrimeProps`

Reduces `PsiLoopE2PrimeProps` to three flat independent children:
1. `PsiLoopE2PrimeDeg2`: `(Ωi'_2)^*(u'_2) = 0` and `H^2(ΩE'_2; ℤ₂) = ℤ₂ · u'_2`.
2. `PsiLoopEM3H6Span`: `H^6(ΩK(ℤ₂, 3); ℤ₂) = span { b_2^3, (Sq^1 b_2)^2 }`.
3. `PsiLoopE2PrimeKer6Lift`: `ker((Ωi'_2)^*) ⊆ im((Ωp'_2)^*)` in degree `6`.

The reduction shows `(Ωp'_2)^*(b_2) = u'_2` and `Sq^1(u'_2) = 0` (since `k_0 ∘ p'_2` is
nullhomotopic), so `(Ωp'_2)^*((Sq^1 b_2)^2) = 0` and `(Ωp'_2)^*(b_2^3) = (u'_2)^3`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

private lemma evalLoop_comp_suspMap_loopMap
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x₀ : X) :
    (evalLoop Y (f x₀)).comp (suspMap (loopMap f x₀)) = f.comp (evalLoop X x₀) := by
  ext z
  induction z using Quot.ind with
  | _ p =>
      rcases p with ⟨γ, t⟩
      simp only [ContinuousMap.comp_apply, evalLoop, suspMap, loopMap, ContinuousMap.coe_mk]

private lemma cohomologyMap_cast' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by
  subst h; rfl

private lemma cohomologyMap_cupPowEven {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (y : SingCohomology Y 2) :
    ∀ t : ℕ, cohomologyMap f (2 * t) (cupPowEven y t) = cupPowEven (cohomologyMap f 2 y) t
  | 0 => by
      simp only [cupPowEven]
      rw [cohomologyMap_cast']
      rfl
  | t + 1 => by
      simp only [cupPowEven]
      rw [cohomologyMap_cast', cupProduct_natural, cohomologyMap_cupPowEven f y t]

private lemma psiLoopE2PrimeProj_pullback_class2
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    cohomologyMap (psiLoopE2PrimeProj S σ ι ψ) 2 (psiLoopEM3Class2 S σ ι) =
      psiLoopU2Prime S σ ι ψ := by
  apply (σ.susp 2 (by decide)).injective
  rw [hσ.natural (psiLoopE2PrimeProj S σ ι ψ) 2 (by decide) (psiLoopEM3Class2 S σ ι)]
  dsimp only [psiLoopEM3Class2, psiLoopU2Prime]
  rw [(σ.susp 2 (by decide)).apply_symm_apply, (σ.susp 2 (by decide)).apply_symm_apply]
  rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
  have hmap :
      (evalLoop (emSpace 3) (emBasepoint 3)).comp (suspMap (psiLoopE2PrimeProj S σ ι ψ)) =
        (homotopyFiberProj (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3))).comp
          (evalLoop (psiE2Prime S σ ι ψ) (psiE2PrimeBase S σ ι ψ)) :=
    evalLoop_comp_suspMap_loopMap
      (homotopyFiberProj (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3)))
      (psiE2PrimeBase S σ ι ψ)
  rw [hmap]

private lemma sq1_psiLoopU2Prime_eq_zero
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    S.sq 1 2 (psiLoopU2Prime S σ ι ψ) = 0 := by
  apply (σ.susp 3 (by decide)).injective
  rw [map_zero]
  have hss := hσ.props.susp_sq 1 2 (by decide) (psiLoopU2Prime S σ ι ψ)
  change cohomologyCast (rfl : (2 + 1) + 1 = (2 + 1) + 1)
      (σ.susp 3 (by decide) (S.sq 1 2 (psiLoopU2Prime S σ ι ψ))) = 0
  rw [hss]
  dsimp only [psiLoopU2Prime]
  rw [(σ.susp 2 (by decide)).apply_symm_apply]
  rw [hS.natural 1 _ 3 (ι.ι 3)]
  have hk0 : cohomologyMap (psiK0Map S σ ι ψ) 4 (ι.ι 4) = S.sq 1 3 (ι.ι 3) :=
    (ψ.univ 3 (by decide)).hkMap 0
  rw [← hk0]
  rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
  have hassoc :
      (psiK0Map S σ ι ψ).comp
          ((homotopyFiberProj (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3))).comp
            (evalLoop (psiE2Prime S σ ι ψ) (psiE2PrimeBase S σ ι ψ))) =
        ((psiK0Map S σ ι ψ).comp
          (homotopyFiberProj (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3)))).comp
          (evalLoop (psiE2Prime S σ ι ψ) (psiE2PrimeBase S σ ι ψ)) := by
    ext x; rfl
  rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply]
  have hnull :
      cohomologyMap
        ((psiK0Map S σ ι ψ).comp
          (homotopyFiberProj (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3))))
        4 (ι.ι 4) = 0 :=
    cohomologyMap_eq_zero_of_nullhomotopic (by decide) (ι.ι 4)
      ⟨psiK0Map S σ ι ψ (emBasepoint 3),
       kMap_comp_proj_nullhomotopic (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3))⟩
  rw [hnull, map_zero]

theorem psiLoopE2PrimeProps : PsiLoopE2PrimeProps := by
  intro S σ hS hσ ι ψ
  obtain ⟨hvan, hspan2⟩ :=
    Deg2.Basic.psiLoopE2PrimeDeg2 S σ hS hσ ι ψ
  refine ⟨hvan, hspan2, fun c hc => ?_⟩
  obtain ⟨w, rfl⟩ := Ker6Lift.Basic.psiLoopE2PrimeKer6Lift S σ hS hσ ι ψ c hc
  obtain ⟨a, b, rfl⟩ := K2H6.Basic.psiLoopEM3H6Span S σ hS hσ ι w
  refine ⟨a, ?_⟩
  have hcup0 :
      cohomologyMap (psiLoopE2PrimeProj S σ ι ψ) (3 + 3)
        (cupProduct 3 3
          (S.sq 1 2 (psiLoopEM3Class2 S σ ι))
          (S.sq 1 2 (psiLoopEM3Class2 S σ ι))) = 0 := by
    rw [cupProduct_natural,
      ← hS.natural 1 (psiLoopE2PrimeProj S σ ι ψ) 2 (psiLoopEM3Class2 S σ ι),
      psiLoopE2PrimeProj_pullback_class2 S σ hσ ι ψ,
      sq1_psiLoopU2Prime_eq_zero S σ hS hσ ι ψ]
    simp
  rw [map_add, map_smul, map_smul, cohomologyMap_cast', cohomologyMap_cupPowEven,
    psiLoopE2PrimeProj_pullback_class2 S σ hσ ι ψ, hcup0, smul_zero, add_zero]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Basic
