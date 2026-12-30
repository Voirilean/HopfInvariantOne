import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerSplit
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StablePhi.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StableProps.Basic

/-!
# Reduction of `M10M_SQFAM_COSET_BASE_K3_PSI_OP_EXIST_TOWER`

Assembles `UniversalPsiTowerExists` (Adams 1960, §§3.3–3.6 & §4.3) from its three flat, parallel
children (`KMapTowerPsiExists`, `StablePhiPsiExists`, `StablePhiPsiProps`) by downward desuspension
from the stable range `m ≥ 6` down to `1 ≤ m < 6`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerSplit
open HopfInvariantOne.Specs.ConeRelAux

private lemma cohomologyMap_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (k : ℕ) (x : SingCohomology Z k) :
    cohomologyMap (g.comp f) k x = cohomologyMap f k (cohomologyMap g k x) := by
  simpa [LinearMap.comp_apply] using congrArg (fun L => L x) (cohomologyMap_comp g f k)

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (x : SingCohomology X a) :
    cohomologyCast h₂ (cohomologyCast h₁ x) = cohomologyCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

private lemma cohomologyCast_self {X : Type} [TopologicalSpace X] {a : ℕ}
    (h : a = a) (x : SingCohomology X a) : cohomologyCast h x = x := rfl

private lemma cohomologyCast_cohomologyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by
  subst h; rfl

private lemma cohomologyCast_sq (S : SteenrodSquareOperations) (k : ℕ)
    {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b) (x : SingCohomology X a) :
    S.sq k b (cohomologyCast h x) =
      cohomologyCast (by omega : a + k = b + k) (S.sq k a x) := by
  subst h; rfl

private lemma cohomologyCast_susp (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (x : SingCohomology X a) :
    σ.susp b hb (cohomologyCast h x) =
      cohomologyCast (by omega : a + 1 = b + 1) (σ.susp a ha x) := by
  subst h; rfl

/-- Desuspension of membership in `indeterminacyPsi`: if `σ(x)` lies in `indeterminacyPsi (m + 1)`,
then `x` lies in `indeterminacyPsi m`. -/
private lemma indeterminacyPsi_desusp {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionPropsV3 S σ) {X : Type} [TopologicalSpace X] (m : ℕ) (hm : 1 ≤ m)
    (x : SingCohomology X (m + 4))
    (hx : cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
        (σ.susp (m + 4) (by omega) x) ∈ indeterminacyPsi S (m + 1)) :
    x ∈ indeterminacyPsi S m := by
  let e : SingCohomology X (m + 4) ≃ₗ[ZMod 2] SingCohomology (Suspension X) ((m + 1) + 4) :=
    (σ.susp (m + 4) (by omega)).trans
      (cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4))
  have hle : indeterminacyPsi S (m + 1) ≤ (indeterminacyPsi S m).map e.toLinearMap := by
    unfold indeterminacyPsi
    refine iSup_le fun i => ?_
    rintro _ ⟨w, rfl⟩
    have hpos := psiDeg_pos i
    have hsum := psiDeg_add_psiCoefDeg i
    let w₀ : SingCohomology X (m + psiDeg i - 1) :=
      (σ.susp (m + psiDeg i - 1) (by omega)).symm
        (cohomologyCast (by omega : (m + 1) + psiDeg i - 1 = (m + psiDeg i - 1) + 1) w)
    have hw : w = cohomologyCast (by omega : (m + psiDeg i - 1) + 1 = (m + 1) + psiDeg i - 1)
        (σ.susp (m + psiDeg i - 1) (by omega) w₀) := by
      simp [w₀, cohomologyCast_trans, cohomologyCast_self]
    refine ⟨cohomologyCast (by omega : (m + psiDeg i - 1) + psiCoefDeg i = m + 4)
        (S.sq (psiCoefDeg i) (m + psiDeg i - 1) w₀), ?_, ?_⟩
    · exact Submodule.mem_iSup_of_mem i ⟨w₀, rfl⟩
    · change cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
          (σ.susp (m + 4) (by omega)
            (cohomologyCast (by omega : (m + psiDeg i - 1) + psiCoefDeg i = m + 4)
              (S.sq (psiCoefDeg i) (m + psiDeg i - 1) w₀))) =
        cohomologyCast (by omega : ((m + 1) + psiDeg i - 1) + psiCoefDeg i = (m + 1) + 4)
          (S.sq (psiCoefDeg i) ((m + 1) + psiDeg i - 1) w)
      rw [cohomologyCast_susp S σ (by omega) (by omega) (by omega), cohomologyCast_trans]
      rw [hw, cohomologyCast_sq S (psiCoefDeg i) (by omega), cohomologyCast_trans]
      rw [← hσ.props.susp_sq (psiCoefDeg i) (m + psiDeg i - 1) (by omega) w₀, cohomologyCast_trans]
  have hmem : e x ∈ (indeterminacyPsi S m).map e.toLinearMap := hle hx
  rcases hmem with ⟨y, hy, hyx⟩
  have hxy : y = x := e.injective hyx
  rwa [← hxy]

/-- Downward-desuspended universal classes `φ_m ∈ H^{m+4}(E_m; ℤ₂)` for all `m ≥ 1`. -/
private noncomputable def phiAll {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    {ι : EMFundClasses} (T : KMapTowerPsi S σ ι) (P : StablePhiPsi S σ ι T) :
    ∀ (m : ℕ) (hm : 1 ≤ m),
      SingCohomology (HomotopyFiber (T.kMap m hm) ((T.kMap m hm) (emBasepoint m))) (m + 4)
  | m, hm =>
    if h6 : 6 ≤ m then
      P.φ m h6
    else
      (σ.susp (m + 4) (by omega)).symm
        (cohomologyCast (by omega : (m + 1) + 4 = (m + 4) + 1)
          (cohomologyMap (T.suspE m hm) ((m + 1) + 4) (phiAll T P (m + 1) (by omega))))
termination_by m _ => 6 - m

private lemma phiAll_ge_six {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    {ι : EMFundClasses} (T : KMapTowerPsi S σ ι) (P : StablePhiPsi S σ ι T)
    (m : ℕ) (h6 : 6 ≤ m) :
    phiAll T P m (by omega) = P.φ m h6 := by
  rw [phiAll]
  exact dif_pos h6

private lemma phiAll_lt_six_susp {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    {ι : EMFundClasses} (T : KMapTowerPsi S σ ι) (P : StablePhiPsi S σ ι T)
    (m : ℕ) (hm : 1 ≤ m) (hlt : ¬ 6 ≤ m) :
    cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
        (σ.susp (m + 4) (by omega) (phiAll T P m hm)) =
      cohomologyMap (T.suspE m hm) ((m + 1) + 4) (phiAll T P (m + 1) (by omega)) := by
  rw [phiAll, dif_neg hlt]
  simp [cohomologyCast_trans, cohomologyCast_self]

private lemma phiAll_fiber {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    {ι : EMFundClasses} (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (T : KMapTowerPsi S σ ι) (P : StablePhiPsi S σ ι T) :
    ∀ (m : ℕ) (hm : 1 ≤ m),
      cohomologyMap (homotopyFiberIncl (T.kMap m hm) (emBasepoint m)) (m + 4)
          (phiAll T P m hm) =
        ∑ i : Fin 3,
          cohomologyCast
            (by have hsum := psiDeg_add_psiCoefDeg i; have hpos := psiDeg_pos i
                omega : (m + psiDeg i - 1) + psiCoefDeg i = m + 4)
            (S.sq (psiCoefDeg i) (m + psiDeg i - 1)
              (psiLoopClass S σ ι m hm ((T.kMap m hm) (emBasepoint m)) i))
  | m, hm => by
    by_cases h6 : 6 ≤ m
    · rw [phiAll_ge_six T P m h6]
      exact P.hφ_fiber m h6
    · have ih := phiAll_fiber hS hσ T P (m + 1) (by omega)
      apply (σ.susp (m + 4) (by omega)).injective
      apply (cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)).injective
      have hlhs :
          cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
              (σ.susp (m + 4) (by omega)
                (cohomologyMap (homotopyFiberIncl (T.kMap m hm) (emBasepoint m)) (m + 4)
                  (phiAll T P m hm))) =
            cohomologyMap (T.suspF m hm) ((m + 1) + 4)
              (cohomologyMap (homotopyFiberIncl (T.kMap (m + 1) (by omega)) (emBasepoint (m + 1)))
                ((m + 1) + 4) (phiAll T P (m + 1) (by omega))) := by
        rw [hσ.natural (homotopyFiberIncl (T.kMap m hm) (emBasepoint m)) (m + 4) (by omega)]
        rw [← cohomologyCast_cohomologyMap (suspMap (homotopyFiberIncl (T.kMap m hm) (emBasepoint m)))]
        rw [phiAll_lt_six_susp T P m hm h6]
        rw [← cohomologyMap_comp_apply (T.suspE m hm)
          (suspMap (homotopyFiberIncl (T.kMap m hm) (emBasepoint m))) ((m + 1) + 4)]
        rw [T.hsusp_comm m hm ((m + 1) + 4) (phiAll T P (m + 1) (by omega))]
        rw [cohomologyMap_comp_apply
          (homotopyFiberIncl (T.kMap (m + 1) (by omega)) (emBasepoint (m + 1)))
          (T.suspF m hm) ((m + 1) + 4)]
      rw [hlhs, ih, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpos := psiDeg_pos i
      have hsum := psiDeg_add_psiCoefDeg i
      rw [cohomologyCast_cohomologyMap (T.suspF m hm)]
      rw [← hS.natural (psiCoefDeg i) (T.suspF m hm)]
      rw [T.hsuspF_loop m hm i]
      rw [cohomologyCast_sq S (psiCoefDeg i) (by omega), cohomologyCast_trans]
      rw [cohomologyCast_susp S σ (by omega) (by omega) (by omega), cohomologyCast_trans]
      rw [← hσ.props.susp_sq (psiCoefDeg i) (m + psiDeg i - 1) (by omega), cohomologyCast_trans]
termination_by m _ => 6 - m

private lemma phiAll_susp_compat {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    {ι : EMFundClasses} (T : KMapTowerPsi S σ ι) (P : StablePhiPsi S σ ι T)
    (m : ℕ) (hm : 1 ≤ m) :
    cohomologyMap (T.suspE m hm) ((m + 1) + 4) (phiAll T P (m + 1) (by omega)) -
      cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
        (σ.susp (m + 4) (by omega) (phiAll T P m hm)) ∈
      indeterminacyPsi S (m + 1) := by
  by_cases h6 : 6 ≤ m
  · rw [phiAll_ge_six T P (m + 1) (by omega), phiAll_ge_six T P m h6]
    exact P.hsusp_compat m h6
  · rw [phiAll_lt_six_susp T P m hm h6, sub_self]
    exact Submodule.zero_mem _

private lemma pull_susp_eq {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    {ι : EMFundClasses} (hσ : SuspensionPropsV3 S σ)
    (T : KMapTowerPsi S σ ι) (P : StablePhiPsi S σ ι T)
    (m : ℕ) (hm : 1 ≤ m) (hlt : ¬ 6 ≤ m) {Y : Type} [TopologicalSpace Y]
    (g : C(Y, HomotopyFiber (T.kMap m hm) ((T.kMap m hm) (emBasepoint m)))) :
    cohomologyMap ((T.suspE m hm).comp (suspMap g)) ((m + 1) + 4) (phiAll T P (m + 1) (by omega)) =
      cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
        (σ.susp (m + 4) (by omega) (cohomologyMap g (m + 4) (phiAll T P m hm))) := by
  rw [cohomologyMap_comp_apply (T.suspE m hm) (suspMap g) ((m + 1) + 4)]
  rw [← phiAll_lt_six_susp T P m hm hlt]
  rw [cohomologyCast_cohomologyMap (suspMap g), ← hσ.natural g (m + 4) (by omega)]

private lemma proj_susp_eq {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    {ι : EMFundClasses} (hσ : SuspensionPropsV3 S σ)
    (T : KMapTowerPsi S σ ι) (m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
    (g : C(Y, HomotopyFiber (T.kMap m hm) ((T.kMap m hm) (emBasepoint m)))) :
    cohomologyMap ((homotopyFiberProj _ _).comp ((T.suspE m hm).comp (suspMap g)))
        (m + 1) (ι.ι (m + 1)) =
      σ.susp m hm (cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m)) := by
  have hassoc :
      (homotopyFiberProj (T.kMap (m + 1) (by omega)) ((T.kMap (m + 1) (by omega)) (emBasepoint (m + 1)))).comp
        ((T.suspE m hm).comp (suspMap g)) =
      ((homotopyFiberProj (T.kMap (m + 1) (by omega)) ((T.kMap (m + 1) (by omega)) (emBasepoint (m + 1)))).comp
        (T.suspE m hm)).comp (suspMap g) := by
    ext y; rfl
  rw [hassoc, cohomologyMap_comp_apply _ (suspMap g) (m + 1)]
  rw [T.hsuspE_proj m hm, ← hσ.natural g m hm, cohomologyMap_comp_apply]

private lemma phiAll_unique {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    {ι : EMFundClasses} (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (T : KMapTowerPsi S σ ι) (P : StablePhiPsi S σ ι T)
    (hProps : StablePhiPsiProps) :
    ∀ (m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
      (g₁ g₂ : C(Y, HomotopyFiber (T.kMap m hm) ((T.kMap m hm) (emBasepoint m)))),
      cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) =
        cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) →
      cohomologyMap g₁ (m + 4) (phiAll T P m hm) -
        cohomologyMap g₂ (m + 4) (phiAll T P m hm) ∈
        indeterminacyPsi S m
  | m, hm, Y, _, g₁, g₂, hproj => by
    by_cases h6 : 6 ≤ m
    · rw [phiAll_ge_six T P m h6]
      exact (hProps S σ hS hσ ι T m h6 (P.φ m h6) (P.hφ_fiber m h6)).1 g₁ g₂ hproj
    · have ih := phiAll_unique hS hσ T P hProps (m + 1) (by omega)
        ((T.suspE m hm).comp (suspMap g₁)) ((T.suspE m hm).comp (suspMap g₂))
        (by rw [proj_susp_eq hσ T m hm g₁, proj_susp_eq hσ T m hm g₂, hproj])
      rw [pull_susp_eq hσ T P m hm h6 g₁, pull_susp_eq hσ T P m hm h6 g₂] at ih
      rw [← map_sub, ← map_sub] at ih
      exact indeterminacyPsi_desusp hσ m hm _ ih
termination_by m _ _ _ _ _ _ => 6 - m

private lemma phiAll_add {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    {ι : EMFundClasses} (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (T : KMapTowerPsi S σ ι) (P : StablePhiPsi S σ ι T)
    (hProps : StablePhiPsiProps) :
    ∀ (m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
      (g₁ g₂ : C(Y, HomotopyFiber (T.kMap m hm) ((T.kMap m hm) (emBasepoint m)))),
      ∃ g₃ : C(Y, HomotopyFiber (T.kMap m hm) ((T.kMap m hm) (emBasepoint m))),
        cohomologyMap ((homotopyFiberProj _ _).comp g₃) m (ι.ι m) =
          cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) +
            cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) ∧
        cohomologyMap g₃ (m + 4) (phiAll T P m hm) -
          (cohomologyMap g₁ (m + 4) (phiAll T P m hm) +
            cohomologyMap g₂ (m + 4) (phiAll T P m hm)) ∈
          indeterminacyPsi S m
  | m, hm, Y, _, g₁, g₂ => by
    by_cases h6 : 6 ≤ m
    · rw [phiAll_ge_six T P m h6]
      exact (hProps S σ hS hσ ι T m h6 (P.φ m h6) (P.hφ_fiber m h6)).2 g₁ g₂
    · rcases T.base_add_exists m hm g₁ g₂ with ⟨g₃, hg₃⟩
      refine ⟨g₃, hg₃, ?_⟩
      let g₁' := (T.suspE m hm).comp (suspMap g₁)
      let g₂' := (T.suspE m hm).comp (suspMap g₂)
      let g₃' := (T.suspE m hm).comp (suspMap g₃)
      rcases phiAll_add hS hσ T P hProps (m + 1) (by omega) g₁' g₂' with ⟨h₃, hh₃_proj, hh₃_phi⟩
      have hg₃'_proj :
          cohomologyMap ((homotopyFiberProj _ _).comp g₃') (m + 1) (ι.ι (m + 1)) =
            cohomologyMap ((homotopyFiberProj _ _).comp h₃) (m + 1) (ι.ι (m + 1)) := by
        rw [hh₃_proj, proj_susp_eq hσ T m hm g₃, proj_susp_eq hσ T m hm g₁,
          proj_susp_eq hσ T m hm g₂, hg₃, map_add]
      have hdiff := phiAll_unique hS hσ T P hProps (m + 1) (by omega) g₃' h₃ hg₃'_proj
      have hsum :
          cohomologyMap g₃' ((m + 1) + 4) (phiAll T P (m + 1) (by omega)) -
            (cohomologyMap g₁' ((m + 1) + 4) (phiAll T P (m + 1) (by omega)) +
              cohomologyMap g₂' ((m + 1) + 4) (phiAll T P (m + 1) (by omega))) ∈
            indeterminacyPsi S (m + 1) := by
        have hEq :
            cohomologyMap g₃' ((m + 1) + 4) (phiAll T P (m + 1) (by omega)) -
              (cohomologyMap g₁' ((m + 1) + 4) (phiAll T P (m + 1) (by omega)) +
                cohomologyMap g₂' ((m + 1) + 4) (phiAll T P (m + 1) (by omega))) =
            (cohomologyMap g₃' ((m + 1) + 4) (phiAll T P (m + 1) (by omega)) -
              cohomologyMap h₃ ((m + 1) + 4) (phiAll T P (m + 1) (by omega))) +
            (cohomologyMap h₃ ((m + 1) + 4) (phiAll T P (m + 1) (by omega)) -
              (cohomologyMap g₁' ((m + 1) + 4) (phiAll T P (m + 1) (by omega)) +
                cohomologyMap g₂' ((m + 1) + 4) (phiAll T P (m + 1) (by omega)))) := by
          abel
        rw [hEq]
        exact Submodule.add_mem _ hdiff hh₃_phi
      rw [pull_susp_eq hσ T P m hm h6 g₃, pull_susp_eq hσ T P m hm h6 g₁,
        pull_susp_eq hσ T P m hm h6 g₂] at hsum
      rw [← map_add, ← map_add, ← map_sub, ← map_sub] at hsum
      exact indeterminacyPsi_desusp hσ m hm _ hsum
termination_by m _ _ _ _ _ => 6 - m

/-- Main theorem for `M10M_SQFAM_COSET_BASE_K3_PSI_OP_EXIST_TOWER`: existence of the compatible
two-stage Postnikov tower `UniversalPsiTower` for Adams's degree-4 secondary operation `Ψ`. -/
theorem universalPsiTowerExists : UniversalPsiTowerExists := by
  intro S σ hS hσ ι
  rcases HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.KMap.Basic.kMapTowerPsiExists
      S σ hS hσ ι with ⟨T⟩
  rcases HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StablePhi.Basic.stablePhiPsiExists
      S σ hS hσ ι T with ⟨P⟩
  have hProps := HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StableProps.Basic.stablePhiPsiProps
  refine ⟨{
    univ := fun m hm => {
      kMap := T.kMap m hm
      hkMap := T.hkMap m hm
      φ := phiAll T P m hm
      hφ_fiber := phiAll_fiber hS hσ T P m hm
    }
    lift_exists := fun m hm {_} _ u hu => T.lift_exists m hm u hu
    lift_unique_mod := fun m hm {_} _ g₁ g₂ hproj => phiAll_unique hS hσ T P hProps m hm g₁ g₂ hproj
    add_exists := fun m hm {_} _ g₁ g₂ => phiAll_add hS hσ T P hProps m hm g₁ g₂
    susp_map := fun m hm => ⟨T.suspE m hm, T.hsuspE_proj m hm, phiAll_susp_compat T P m hm⟩
  }⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.Basic
