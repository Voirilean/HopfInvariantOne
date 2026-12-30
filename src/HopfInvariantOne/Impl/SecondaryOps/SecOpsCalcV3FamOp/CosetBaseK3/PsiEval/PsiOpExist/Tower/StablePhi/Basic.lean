import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerStablePhiSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StablePhi.Lift.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StablePhi.EMDeg4.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

/-!
# Stable-Range Universal Classes `φ_m` for Adams's Secondary Operation `Ψ`

Reduces `StablePhiPsiExists` (`M10M_SQFAM_COSET_BASE_K3_PSI_OP_EXIST_TOWER_STABLE_PHI`) to two
independent flat sub-obligations:
1. `StableSerreLiftPsi`: existence of `φ_m ∈ H^{m+4}(E_m; ℤ₂)` restricting to the Adem relation
   class on the fiber `F_m`.
2. `StableEMDeg4SpanPsi`: every class in `H^{m+4}(K(ℤ₂, m); ℤ₂)` (`m ≥ 6`) lies in
   `indeterminacyPsi S m`.

Stable-range Serre exactness `ker(i_m^*) ⊆ im(p_m^*)` in degree `m + 4` is proved directly here
from the mainline theorem `homotopyFiberProj_relCohomologyMap_surjective`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StablePhi.Basic

open Classical
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerStablePhiSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StablePhi.Lift.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StablePhi.EMDeg4.Basic

private lemma sq_cohomologyCast (S : SteenrodSquareOperations)
    {X : Type} [TopologicalSpace X] (k : ℕ) {a b : ℕ} (h : a = b)
    (x : SingCohomology X a) :
    S.sq k b (cohomologyCast h x) =
      cohomologyCast (congrArg (· + k) h) (S.sq k a x) := by
  subst h; rfl

/-- Stable-range Serre exactness `ker(i_m^*) ⊆ im(p_m^*)` for `Ψ` (`m ≥ 6`, degree `m + 4`),
instantiated directly from `homotopyFiberProj_relCohomologyMap_surjective`. -/
private lemma serre_ker_sub_im_psi
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (T : KMapTowerPsi S σ ι)
    (m : ℕ) (hm : 6 ≤ m)
    (x : SingCohomology
      (HomotopyFiber (T.kMap m (by omega))
        ((T.kMap m (by omega)) (emBasepoint m)))
      (m + 4))
    (hx : cohomologyMap (homotopyFiberIncl (T.kMap m (by omega)) (emBasepoint m))
        (m + 4) x = 0) :
    ∃ w : SingCohomology (emSpace m) (m + 4),
      cohomologyMap (homotopyFiberProj (T.kMap m (by omega))
        ((T.kMap m (by omega)) (emBasepoint m))) (m + 4) w = x := by
  have hm1 : 1 ≤ m := by omega
  have hn : 1 ≤ m - 1 := by omega
  let kMap := T.kMap m hm1
  let x₀ := emBasepoint m
  let b₀ := kMap x₀
  let E := HomotopyFiber kMap b₀
  let p := homotopyFiberProj kMap b₀
  let F : Set E := p ⁻¹' {x₀}
  have hB : IsNConnected (m - 1) (emSpace m) := isNConnected_emSpace m hm1
  have hK : IsNConnected (m - 1) (∀ i : Fin 3, emSpace (m + psiDeg i)) := by
    refine isNConnected_pi (fun i => ?_)
    have hpos := psiDeg_pos i
    exact isNConnected_mono (by omega : m - 1 ≤ m + psiDeg i - 1)
      (isNConnected_emSpace (m + psiDeg i) (by omega))
  let toLoop : C(↥F, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace
      (∀ i : Fin 3, emSpace (m + psiDeg i)) b₀) :=
    ⟨fun e => ⟨e.1.1.2, ⟨e.1.2.1, e.1.2.2.trans (congrArg kMap e.2)⟩⟩,
     (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  have hfact : (homotopyFiberIncl kMap x₀).comp toLoop = subtypeIncl F := by
    apply ContinuousMap.ext; intro e
    apply Subtype.ext; apply Prod.ext
    · exact e.2.symm
    · rfl
  have hx_F : cohomologyMap (subtypeIncl F) (m + 4) x = 0 := by
    rw [← hfact, cohomologyMap_comp, LinearMap.comp_apply, hx, map_zero]
  have hx_mem : x ∈ LinearMap.range (relToAbsMap E F (m + 4)) := by
    rw [les_range_relToAbs HopfInvariantOne.Impl.Cohomology.PairLES.bundle E F (m + 4),
      LinearMap.mem_ker]
    exact hx_F
  obtain ⟨u, hu⟩ := hx_mem
  have hq_eq : m + 4 = (m + 3) + 1 := by omega
  have hq_le : (m + 3) + 1 ≤ 2 * (m - 1) := by omega
  have hsurj : Function.Surjective
      (relCohomologyMap p (Set.mapsTo_preimage p {x₀}) (m + 4)) := by
    rw [hq_eq]
    exact homotopyFiberProj_relCohomologyMap_surjective (m - 1) hn hB hK kMap x₀ hq_le
  obtain ⟨v, hv⟩ := hsurj u
  refine ⟨relToAbsMap (emSpace m) {x₀} (m + 4) v, ?_⟩
  have hnat : ∀ (q : ℕ) (w : RelSingCohomology (emSpace m) {x₀} q),
      cohomologyMap p q (relToAbsMap (emSpace m) {x₀} q w) =
      relToAbsMap E F q (relCohomologyMap p (Set.mapsTo_preimage p {x₀}) q w) := by
    intro q w
    cases q with
    | zero => rfl
    | succ r =>
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rfl
  rw [hnat (m + 4) v, hv, hu]

private lemma cohomologyMap_indeterminacyPsi_mem
    {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (m : ℕ)
    {w : SingCohomology Y (m + 4)} (hw : w ∈ indeterminacyPsi S m) :
    cohomologyMap f (m + 4) w ∈ indeterminacyPsi S m := by
  have hle : indeterminacyPsi S m ≤
      Submodule.comap (cohomologyMap f (m + 4)) (indeterminacyPsi S m) := by
    unfold indeterminacyPsi
    refine iSup_le fun i => ?_
    rintro _ ⟨z, rfl⟩
    change cohomologyMap f (m + 4)
        (cohomologyCast _ (S.sq (psiCoefDeg i) (m + psiDeg i - 1) z)) ∈
      indeterminacyPsi S m
    rw [HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux.cohomologyMap_cast,
      ← hS.natural]
    exact Submodule.mem_iSup_of_mem i ⟨cohomologyMap f (m + psiDeg i - 1) z, rfl⟩
  exact hle hw

private lemma susp_indeterminacyPsi_mem
    {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionPropsV3 S σ)
    {X : Type} [TopologicalSpace X] (m : ℕ) (hm : 1 ≤ m)
    {w : SingCohomology X (m + 4)} (hw : w ∈ indeterminacyPsi S m) :
    cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
      (σ.susp (m + 4) (by omega) w) ∈ indeterminacyPsi S (m + 1) := by
  let L : SingCohomology X (m + 4) →ₗ[ZMod 2] SingCohomology (Suspension X) ((m + 1) + 4) :=
    (cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)).toLinearMap.comp
      (σ.susp (m + 4) (by omega)).toLinearMap
  have hle : indeterminacyPsi S m ≤ Submodule.comap L (indeterminacyPsi S (m + 1)) := by
    unfold indeterminacyPsi
    refine iSup_le fun i => ?_
    rintro _ ⟨z, rfl⟩
    have hpos := psiDeg_pos i
    have hsum := psiDeg_add_psiCoefDeg i
    have hm_i : 1 ≤ m + psiDeg i - 1 := by omega
    have h3 : (m + psiDeg i - 1) + 1 = (m + 1) + psiDeg i - 1 := by omega
    have hstep :
        L (cohomologyCast (by omega : (m + psiDeg i - 1) + psiCoefDeg i = m + 4)
            (S.sq (psiCoefDeg i) (m + psiDeg i - 1) z)) =
        cohomologyCast (by omega : ((m + 1) + psiDeg i - 1) + psiCoefDeg i = (m + 1) + 4)
          (S.sq (psiCoefDeg i) ((m + 1) + psiDeg i - 1)
            (cohomologyCast h3 (σ.susp (m + psiDeg i - 1) hm_i z))) := by
      change cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
          (σ.susp (m + 4) (by omega)
            (cohomologyCast (by omega : (m + psiDeg i - 1) + psiCoefDeg i = m + 4)
              (S.sq (psiCoefDeg i) (m + psiDeg i - 1) z))) = _
      rw [HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux.susp_cohomologyCast,
        HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux.cohomologyCast_comp,
        sq_cohomologyCast,
        HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux.cohomologyCast_comp,
        ← hσ.props.susp_sq (psiCoefDeg i) (m + psiDeg i - 1) hm_i z,
        HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux.cohomologyCast_comp]
    change L (cohomologyCast (by omega : (m + psiDeg i - 1) + psiCoefDeg i = m + 4)
        (S.sq (psiCoefDeg i) (m + psiDeg i - 1) z)) ∈ indeterminacyPsi S (m + 1)
    rw [hstep]
    exact Submodule.mem_iSup_of_mem i ⟨cohomologyCast h3 (σ.susp (m + psiDeg i - 1) hm_i z), rfl⟩
  exact hle hw

theorem stablePhiPsiExists : StablePhiPsiExists := by
  intro S σ hS hσ ι T
  have hlift : ∀ (m : ℕ) (hm : 6 ≤ m),
      ∃ φ : SingCohomology
          (HomotopyFiber (T.kMap m (by omega))
            ((T.kMap m (by omega)) (emBasepoint m)))
          (m + 4),
        cohomologyMap (homotopyFiberIncl (T.kMap m (by omega)) (emBasepoint m)) (m + 4) φ =
          ∑ i : Fin 3,
            cohomologyCast
              (by
                have hsum := psiDeg_add_psiCoefDeg i
                have hpos := psiDeg_pos i
                omega : (m + psiDeg i - 1) + psiCoefDeg i = m + 4)
              (S.sq (psiCoefDeg i) (m + psiDeg i - 1)
                (psiLoopClass S σ ι m (by omega)
                  ((T.kMap m (by omega)) (emBasepoint m)) i)) :=
    fun m hm => stableSerreLiftPsi S σ hS hσ ι T m hm
  choose φ hφ using hlift
  refine ⟨⟨φ, hφ, ?_⟩⟩
  intro m hm
  have hm1 : 1 ≤ m := by omega
  have hm' : 6 ≤ m + 1 := by omega
  have hm1' : 1 ≤ m + 1 := by omega
  let x : SingCohomology
      (Suspension (HomotopyFiber (T.kMap m hm1) ((T.kMap m hm1) (emBasepoint m))))
      ((m + 1) + 4) :=
    cohomologyMap (T.suspE m hm1) ((m + 1) + 4) (φ (m + 1) hm') -
      cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
        (σ.susp (m + 4) (by omega) (φ m hm))
  have hlhs :
      cohomologyMap (suspMap (homotopyFiberIncl (T.kMap m hm1) (emBasepoint m)))
        ((m + 1) + 4) (cohomologyMap (T.suspE m hm1) ((m + 1) + 4) (φ (m + 1) hm')) =
      ∑ i : Fin 3,
        cohomologyCast
          (by have := psiDeg_add_psiCoefDeg i; have := psiDeg_pos i; omega :
            ((m + psiDeg i - 1) + psiCoefDeg i) + 1 = (m + 1) + 4)
          (σ.susp ((m + psiDeg i - 1) + psiCoefDeg i) (by omega)
            (S.sq (psiCoefDeg i) (m + psiDeg i - 1)
              (psiLoopClass S σ ι m hm1 ((T.kMap m hm1) (emBasepoint m)) i))) := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp,
      T.hsusp_comm m hm1 ((m + 1) + 4) (φ (m + 1) hm'),
      cohomologyMap_comp, LinearMap.comp_apply, hφ (m + 1) hm', map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hpos := psiDeg_pos i
    have hsum := psiDeg_add_psiCoefDeg i
    have hm_i : 1 ≤ m + psiDeg i - 1 := by omega
    rw [HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux.cohomologyMap_cast,
      ← hS.natural, T.hsuspF_loop m hm1 i, sq_cohomologyCast,
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux.cohomologyCast_comp,
      ← hσ.props.susp_sq (psiCoefDeg i) (m + psiDeg i - 1) hm_i,
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux.cohomologyCast_comp]
  have hrhs :
      cohomologyMap (suspMap (homotopyFiberIncl (T.kMap m hm1) (emBasepoint m)))
        ((m + 1) + 4)
        (cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
          (σ.susp (m + 4) (by omega) (φ m hm))) =
      ∑ i : Fin 3,
        cohomologyCast
          (by have := psiDeg_add_psiCoefDeg i; have := psiDeg_pos i; omega :
            ((m + psiDeg i - 1) + psiCoefDeg i) + 1 = (m + 1) + 4)
          (σ.susp ((m + psiDeg i - 1) + psiCoefDeg i) (by omega)
            (S.sq (psiCoefDeg i) (m + psiDeg i - 1)
              (psiLoopClass S σ ι m hm1 ((T.kMap m hm1) (emBasepoint m)) i))) := by
    rw [HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux.cohomologyMap_cast,
      ← hσ.natural, hφ m hm, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hpos := psiDeg_pos i
    have hsum := psiDeg_add_psiCoefDeg i
    rw [HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux.susp_cohomologyCast,
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux.cohomologyCast_comp]
  have hx_fiber :
      cohomologyMap (suspMap (homotopyFiberIncl (T.kMap m hm1) (emBasepoint m)))
        ((m + 1) + 4) x = 0 := by
    change cohomologyMap _ _ (_ - _) = 0
    rw [map_sub, hlhs, hrhs, sub_self]
  let y : SingCohomology
      (HomotopyFiber (T.kMap m hm1) ((T.kMap m hm1) (emBasepoint m))) (m + 4) :=
    (σ.susp (m + 4) (by omega)).symm
      (cohomologyCast (by omega : (m + 1) + 4 = (m + 4) + 1) x)
  have hy_susp :
      cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
        (σ.susp (m + 4) (by omega) y) = x := by
    dsimp only [y]
    rw [LinearEquiv.apply_symm_apply,
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux.cohomologyCast_comp]
    rfl
  have hy_fiber :
      cohomologyMap (homotopyFiberIncl (T.kMap m hm1) (emBasepoint m)) (m + 4) y = 0 := by
    apply (σ.susp (m + 4) (by omega)).injective
    rw [map_zero, hσ.natural]
    have hy_eq : σ.susp (m + 4) (by omega) y =
        cohomologyCast (by omega : (m + 1) + 4 = (m + 4) + 1) x :=
      LinearEquiv.apply_symm_apply _ _
    rw [hy_eq,
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux.cohomologyMap_cast,
      hx_fiber, map_zero]
  obtain ⟨w, hw_eq⟩ := serre_ker_sub_im_psi S σ ι T m hm y hy_fiber
  have hw_ind : w ∈ indeterminacyPsi S m := stableEMDeg4SpanPsi S σ hS hσ ι m hm w
  have hy_ind : y ∈ indeterminacyPsi S m := by
    rw [← hw_eq]
    exact cohomologyMap_indeterminacyPsi_mem hS _ m hw_ind
  have hx_ind : x ∈ indeterminacyPsi S (m + 1) := by
    rw [← hy_susp]
    exact susp_indeterminacyPsi_mem hσ m hm1 hy_ind
  exact hx_ind

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StablePhi.Basic
