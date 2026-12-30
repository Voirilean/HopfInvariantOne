import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

/-!
# Loop Compatibility for Adams's Universal Secondary Operation `Ψ` (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_COMPAT`)

Proves `PsiLoopCompat`: on the based loop space `Ω E_3` of the degree-3 universal two-stage
Postnikov example `E_3` for `Ψ`, the looped fundamental class `u_2 = σ⁻¹((p_3 ∘ evalLoop)^* ι_3)`
lies in `InDomainPsi S 2` and satisfies `ψ.val 2 u_2 - v_6 ∈ indeterminacyPsi S 2`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Compat.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

noncomputable section

private lemma sq_cohomologyCast (S : SteenrodSquareOperations)
    {X : Type} [TopologicalSpace X] (k : ℕ) {a b : ℕ} (h : a = b)
    (x : SingCohomology X a) :
    S.sq k b (cohomologyCast h x) = cohomologyCast (congrArg (· + k) h) (S.sq k a x) := by
  subst h; rfl

/-- If the suspended class `σ(x)` lies in `indeterminacyPsi S (m + 1)`, then
`x ∈ indeterminacyPsi S m`. -/
private lemma mem_indeterminacyPsi_of_susp_mem
    {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionProps S σ) {X : Type} [TopologicalSpace X]
    {m : ℕ} (hm : 1 ≤ m) {x : SingCohomology X (m + 4)}
    (hx : cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
      (σ.susp (m + 4) (by omega) x) ∈ indeterminacyPsi S (m + 1)) :
    x ∈ indeterminacyPsi S m := by
  let e : SingCohomology X (m + 4) ≃ₗ[ZMod 2] SingCohomology (Suspension X) ((m + 1) + 4) :=
    (σ.susp (m + 4) (by omega)).trans (cohomologyCast (by omega))
  have hle : indeterminacyPsi S (m + 1) ≤ (indeterminacyPsi S m).map e.toLinearMap := by
    unfold indeterminacyPsi
    refine iSup_le fun i => ?_
    rintro _ ⟨w, rfl⟩
    have hpos := psiDeg_pos i
    have hsum := psiDeg_add_psiCoefDeg i
    have hm_i : 1 ≤ m + psiDeg i - 1 := by omega
    have hdeg_w : (m + 1) + psiDeg i - 1 = (m + psiDeg i - 1) + 1 := by omega
    let w₀ : SingCohomology X (m + psiDeg i - 1) :=
      (σ.susp (m + psiDeg i - 1) hm_i).symm (cohomologyCast hdeg_w w)
    let z₀ : SingCohomology X (m + 4) :=
      cohomologyCast (by omega : (m + psiDeg i - 1) + psiCoefDeg i = m + 4)
        (S.sq (psiCoefDeg i) (m + psiDeg i - 1) w₀)
    have hz₀_mem : z₀ ∈ indeterminacyPsi S m :=
      Submodule.mem_iSup_of_mem i ⟨w₀, rfl⟩
    refine ⟨z₀, hz₀_mem, ?_⟩
    change cohomologyCast (by omega : (m + 4) + 1 = (m + 1) + 4)
        (σ.susp (m + 4) (by omega) z₀) =
      cohomologyCast (by omega : ((m + 1) + psiDeg i - 1) + psiCoefDeg i = (m + 1) + 4)
        (S.sq (psiCoefDeg i) ((m + 1) + psiDeg i - 1) w)
    dsimp only [z₀]
    rw [susp_cohomologyCast σ (by omega) (by omega), cohomologyCast_comp]
    have hs := hσ.susp_sq (psiCoefDeg i) (m + psiDeg i - 1) hm_i w₀
    have hs' := congrArg
      (cohomologyCast (by omega : (m + psiDeg i - 1) + 1 + psiCoefDeg i = (m + 1) + 4)) hs
    rw [cohomologyCast_comp] at hs'
    rw [hs']
    dsimp only [w₀]
    rw [(σ.susp (m + psiDeg i - 1) hm_i).apply_symm_apply]
    rw [sq_cohomologyCast S (psiCoefDeg i) hdeg_w w, cohomologyCast_comp]
  obtain ⟨x', hx', hxx'⟩ := hle hx
  have heq : x' = x := e.injective hxx'
  exact heq ▸ hx'

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_COMPAT`): on `Ω E_3`,
`u_2 ∈ InDomainPsi S 2` and `ψ.val 2 u_2 - v_6 ∈ indeterminacyPsi S 2`. -/
theorem psiLoopCompat : PsiLoopCompat := by
  intro S σ hS hσ ι ψ
  let k₃ := (ψ.univ 3 (by decide)).kMap
  let b₀ := k₃ (emBasepoint 3)
  let p₃ := homotopyFiberProj k₃ b₀
  let ev := evalLoop (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)
  have hu_susp : σ.susp 2 (by decide) (psiLoopU2 S σ ι ψ) =
      cohomologyMap (p₃.comp ev) 3 (ι.ι 3) :=
    (σ.susp 2 (by decide)).apply_symm_apply _
  have hv_susp : σ.susp 6 (by decide) (psiLoopV6 S σ ι ψ) =
      cohomologyMap ev 7 (ψ.univ 3 (by decide)).φ :=
    (σ.susp 6 (by decide)).apply_symm_apply _
  -- Part 1: `InDomainPsi S 2 u_2`
  have hu_dom : InDomainPsi S 2 (psiLoopU2 S σ ι ψ) := by
    intro i
    have hpos := psiDeg_pos i
    have hsq3 : S.sq (psiDeg i) 3 (σ.susp 2 (by decide) (psiLoopU2 S σ ι ψ)) = 0 := by
      rw [hu_susp, hS.natural (psiDeg i) (p₃.comp ev) 3 (ι.ι 3),
        ← (ψ.univ 3 (by decide)).hkMap i]
      change cohomologyMap (p₃.comp ev) (3 + psiDeg i)
          (cohomologyMap ((emPsiProdProj 3 i).comp k₃) (3 + psiDeg i) (ι.ι (3 + psiDeg i))) = 0
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      have hcomp :
          ((emPsiProdProj 3 i).comp k₃).comp (p₃.comp ev) =
            ((emPsiProdProj 3 i).comp (k₃.comp p₃)).comp ev := by
        ext x; rfl
      rw [hcomp, cohomologyMap_comp, LinearMap.comp_apply,
        cohomologyMap_comp, LinearMap.comp_apply]
      have hzero :
          cohomologyMap (k₃.comp p₃) (3 + psiDeg i)
            (cohomologyMap (emPsiProdProj 3 i) (3 + psiDeg i) (ι.ι (3 + psiDeg i))) = 0 :=
        cohomologyMap_eq_zero_of_nullhomotopic (by omega) _
          ⟨b₀, kMap_comp_proj_nullhomotopic k₃ b₀⟩
      rw [hzero, map_zero]
    have hcomm := hσ.props.susp_sq (psiDeg i) 2 (by decide) (psiLoopU2 S σ ι ψ)
    rw [hsq3] at hcomm
    have h0 : σ.susp (2 + psiDeg i) (by omega) (S.sq (psiDeg i) 2 (psiLoopU2 S σ ι ψ)) = 0 := by
      apply (cohomologyCast (by omega : 2 + psiDeg i + 1 = 2 + 1 + psiDeg i)).injective
      rw [map_zero]
      exact hcomm
    exact (σ.susp (2 + psiDeg i) (by omega)).injective (by rw [map_zero]; exact h0)
  refine ⟨hu_dom, ?_⟩
  -- Part 2: `ψ.val 2 u_2 - v_6 ∈ indeterminacyPsi S 2`
  have hcompat :
      ψ.val 3 (σ.susp 2 (by decide) (psiLoopU2 S σ ι ψ)) -
        σ.susp 6 (by decide) (psiLoopV6 S σ ι ψ) ∈ indeterminacyPsi S 3 := by
    rw [hu_susp, hv_susp]
    exact ψ.compat 3 (by decide) ev
  have hstable :
      ψ.val 3 (σ.susp 2 (by decide) (psiLoopU2 S σ ι ψ)) -
        cohomologyCast (by decide : (2 + 4) + 1 = (2 + 1) + 4)
          (σ.susp 6 (by decide) (ψ.val 2 (psiLoopU2 S σ ι ψ))) ∈ indeterminacyPsi S 3 :=
    ψ.stable 2 (by decide) (psiLoopU2 S σ ι ψ) hu_dom
  have hdiff :
      cohomologyCast (by decide : (2 + 4) + 1 = (2 + 1) + 4)
        (σ.susp 6 (by decide) (ψ.val 2 (psiLoopU2 S σ ι ψ) - psiLoopV6 S σ ι ψ)) ∈
        indeterminacyPsi S 3 := by
    have hsub := Submodule.sub_mem (indeterminacyPsi S 3) hcompat hstable
    have heq :
        (ψ.val 3 (σ.susp 2 (by decide) (psiLoopU2 S σ ι ψ)) -
          σ.susp 6 (by decide) (psiLoopV6 S σ ι ψ)) -
        (ψ.val 3 (σ.susp 2 (by decide) (psiLoopU2 S σ ι ψ)) -
          cohomologyCast (by decide : (2 + 4) + 1 = (2 + 1) + 4)
            (σ.susp 6 (by decide) (ψ.val 2 (psiLoopU2 S σ ι ψ)))) =
        cohomologyCast (by decide : (2 + 4) + 1 = (2 + 1) + 4)
          (σ.susp 6 (by decide) (ψ.val 2 (psiLoopU2 S σ ι ψ) - psiLoopV6 S σ ι ψ)) := by
      rw [map_sub]
      change (ψ.val 3 (σ.susp 2 (by decide) (psiLoopU2 S σ ι ψ)) -
          σ.susp 6 (by decide) (psiLoopV6 S σ ι ψ)) -
        (ψ.val 3 (σ.susp 2 (by decide) (psiLoopU2 S σ ι ψ)) -
          σ.susp 6 (by decide) (ψ.val 2 (psiLoopU2 S σ ι ψ))) =
        σ.susp 6 (by decide) (ψ.val 2 (psiLoopU2 S σ ι ψ)) -
          σ.susp 6 (by decide) (psiLoopV6 S σ ι ψ)
      abel
    rwa [heq] at hsub
  exact mem_indeterminacyPsi_of_susp_mem hσ.props (by decide) hdiff

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Compat.Basic
