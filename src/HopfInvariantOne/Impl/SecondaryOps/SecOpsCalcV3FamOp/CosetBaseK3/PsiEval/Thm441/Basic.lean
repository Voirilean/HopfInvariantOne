import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
import HopfInvariantOne.Impl.Cohomology.CupStruct.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Compat.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split

private lemma cohomologyMap_cohomologyCast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by
  subst h; rfl

private lemma cohomologyMap_one {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    cohomologyMap f 0 (cohomologyOne Y) = cohomologyOne X := by
  apply Subtype.ext; ext σ; rfl

private lemma cohomologyMap_cupPowEven {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (y : SingCohomology Y 2) :
    ∀ t : ℕ, cohomologyMap f (2 * t) (cupPowEven y t) = cupPowEven (cohomologyMap f 2 y) t
  | 0 => by
      simp only [cupPowEven]
      rw [cohomologyMap_cohomologyCast, cohomologyMap_one]
  | t + 1 => by
      simp only [cupPowEven]
      rw [cohomologyMap_cohomologyCast,
        HopfInvariantOne.Impl.Cohomology.CupStruct.bundle.natural f 2 (2 * t) y (cupPowEven y t),
        cohomologyMap_cupPowEven f y t]

private lemma cohomologyMap_mem_indeterminacyPsi
    {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (m : ℕ) {z : SingCohomology Y (m + 4)}
    (hz : z ∈ indeterminacyPsi S m) :
    cohomologyMap f (m + 4) z ∈ indeterminacyPsi S m := by
  have hle : (indeterminacyPsi S m).map (cohomologyMap f (m + 4)) ≤ indeterminacyPsi S m := by
    rw [indeterminacyPsi, Submodule.map_iSup]
    refine iSup_le fun i => ?_
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem i ?_
    refine ⟨cohomologyMap f (m + psiDeg i - 1) w, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hS.natural, cohomologyMap_cohomologyCast]
  exact hle ⟨z, hz, rfl⟩

private lemma cp_inDomainPsi
    {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP) :
    InDomainPsi S 2 CP.y := by
  intro i
  fin_cases i
  · change S.sq 1 2 CP.y = 0
    haveI : Subsingleton (SingCohomology CP.space 3) := hCP.odd_subsingleton 1
    exact Subsingleton.elim (S.sq 1 2 CP.y) 0
  · change S.sq 3 2 CP.y = 0
    exact hS.sq_instability 3 CP.y (by omega)
  · change S.sq 4 2 CP.y = 0
    exact hS.sq_instability 4 CP.y (by omega)

private lemma cp_indeterminacyPsi_eq_bot
    {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP) :
    indeterminacyPsi S (X := CP.space) 2 = ⊥ := by
  rw [indeterminacyPsi, iSup_eq_bot]
  intro i
  fin_cases i <;> dsimp only [psiDeg, psiCoefDeg]
  · rw [LinearMap.range_eq_bot]
    ext w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply]
    rw [hS.sq_instability 4 w (by omega), map_zero]
  · rw [LinearMap.range_eq_bot]
    ext w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply]
    obtain ⟨c, rfl⟩ :=
      (finrank_eq_one_iff_of_nonzero' (cupPowEven CP.y 2) (hCP.pow_ne_zero 2)).mp
        (hCP.even_finrank 2) w
    rw [map_smul, hCP.sq_even 2 1]
    have hch : ((Nat.choose 2 1 : ℕ) : ZMod 2) = 0 := by decide
    rw [hch, zero_smul, map_zero, smul_zero, map_zero]
  · rw [LinearMap.range_eq_bot]
    ext w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply]
    haveI : Subsingleton (SingCohomology CP.space 5) := hCP.odd_subsingleton 2
    rw [Subsingleton.elim w 0, map_zero, map_zero]

private lemma counit_cohomologyMap_bijective (X : Type) [TopologicalSpace X] (q : ℕ) :
    Function.Bijective (cohomologyMap (geomRealCounit X) q) := by
  have hbij :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
      (singSimpSet X) q
  have hcomp :
      (geomRealUnitCohom (singSimpSet X) q) ∘ (cohomologyMap (geomRealCounit X) q) = id := by
    funext x
    exact geomRealUnitCohom_counit X q x
  have hbi : Function.Bijective
      ((geomRealUnitCohom (singSimpSet X) q) ∘ (cohomologyMap (geomRealCounit X) q)) := by
    rw [hcomp]
    exact Function.bijective_id
  exact ⟨Function.Injective.of_comp hbi.1,
    fun y => by
      refine ⟨geomRealUnitCohom (singSimpSet X) q y, ?_⟩
      apply hbij.1
      rw [geomRealUnitCohom_counit]⟩

private lemma geomReal_cp_indeterminacyPsi_eq_bot
    {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP) :
    indeterminacyPsi S (X := GeomReal (singSimpSet CP.space)) 2 = ⊥ := by
  rw [indeterminacyPsi, iSup_eq_bot]
  intro i
  rw [LinearMap.range_eq_bot]
  ext w
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply]
  obtain ⟨w₀, rfl⟩ := (counit_cohomologyMap_bijective CP.space (2 + psiDeg i - 1)).2 w
  rw [hS.natural, ← cohomologyMap_cohomologyCast]
  have hmem :
      cohomologyCast
        (by have h1 := psiDeg_add_psiCoefDeg i; have h2 := psiDeg_pos i; omega :
          (2 + psiDeg i - 1) + psiCoefDeg i = 2 + 4)
        (S.sq (psiCoefDeg i) (2 + psiDeg i - 1) w₀) ∈
      indeterminacyPsi S (X := CP.space) 2 :=
    Submodule.mem_iSup_of_mem i ⟨w₀, rfl⟩
  rw [cp_indeterminacyPsi_eq_bot hS hCP, Submodule.mem_bot] at hmem
  rw [hmem, map_zero]

/-- Proof-carrying reduction of `M10M_SQFAM_COSET_BASE_K3_PSI_THM441` (`Ψ(y) = y^3` on `ℂP^∞`)
to the three flat child obligations on `Ω E_3`:
1. `PsiLoopCompat`: `u_2 ∈ InDomainPsi` and `ψ.val 2 u_2 - v_6 ∈ indeterminacyPsi`.
2. `PsiLoopBrowderCongr`: `v_6 - u_2^3 ∈ indeterminacyPsi` (Adams Addendum pp. 101–103).
3. `PsiLoopCPLift`: existence of a lift `g : |Sing(ℂP^∞)| → Ω E_3` with `g^* u_2 = counit^* y`. -/
theorem universalPsiThm441 : UniversalPsiThm441 := by
  intro S σ hS hσ ι ψ CP hCP
  obtain ⟨hu_dom, hcompat⟩ :=
    Compat.Basic.psiLoopCompat S σ hS hσ ι ψ
  have hbrowder :=
    Browder.Basic.psiLoopBrowderCongr S σ hS hσ ι ψ
  obtain ⟨g, hg⟩ :=
    CPLift.Basic.psiLoopCPLift S σ hS hσ ι ψ CP hCP
  have hloop_diff :
      ψ.val 2 (psiLoopU2 S σ ι ψ) -
        cohomologyCast (by norm_num : 2 * 3 = 2 + 4) (cupPowEven (psiLoopU2 S σ ι ψ) 3) ∈
      indeterminacyPsi S 2 := by
    have hsum := Submodule.add_mem _ hcompat hbrowder
    simpa [sub_add_sub_cancel] using hsum
  have hnat_g := ψ.natural g 2 (psiLoopU2 S σ ι ψ) hu_dom
  have hy_dom := cp_inDomainPsi hS hCP
  have hnat_c := ψ.natural (geomRealCounit CP.space) 2 CP.y hy_dom
  have hpull_diff := cohomologyMap_mem_indeterminacyPsi hS g 2 hloop_diff
  rw [map_sub] at hpull_diff
  have hbot := geomReal_cp_indeterminacyPsi_eq_bot hS hCP
  rw [hbot, Submodule.mem_bot] at hnat_g hnat_c hpull_diff
  have h1 : ψ.val 2 (cohomologyMap g 2 (psiLoopU2 S σ ι ψ)) =
      cohomologyMap g 6 (ψ.val 2 (psiLoopU2 S σ ι ψ)) := sub_eq_zero.mp hnat_g
  have h2 : ψ.val 2 (cohomologyMap (geomRealCounit CP.space) 2 CP.y) =
      cohomologyMap (geomRealCounit CP.space) 6 (ψ.val 2 CP.y) := sub_eq_zero.mp hnat_c
  have h3 : cohomologyMap g 6 (ψ.val 2 (psiLoopU2 S σ ι ψ)) =
      cohomologyMap g 6 (cohomologyCast (by norm_num : 2 * 3 = 2 + 4)
        (cupPowEven (psiLoopU2 S σ ι ψ) 3)) := sub_eq_zero.mp hpull_diff
  have heq :
      cohomologyMap (geomRealCounit CP.space) 6 (ψ.val 2 CP.y) =
      cohomologyMap (geomRealCounit CP.space) 6
        (cohomologyCast (by norm_num : 2 * 3 = 2 + 4) (cupPowEven CP.y 3)) := by
    rw [← h2, ← hg, h1, h3, cohomologyMap_cohomologyCast, cohomologyMap_cupPowEven, hg,
      ← cohomologyMap_cupPowEven, ← cohomologyMap_cohomologyCast]
  exact (counit_cohomologyMap_bijective CP.space 6).1 heq

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Basic
