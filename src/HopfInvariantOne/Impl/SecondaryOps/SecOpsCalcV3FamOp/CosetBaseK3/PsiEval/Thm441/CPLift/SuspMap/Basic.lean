import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.FundClass
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic

/-!
# Suspended Eilenberg–MacLane realization map (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_CPLIFT_SUSPMAP`)

Proves `PsiCPLiftSuspMap`: for any topological space `X` and `u ∈ H^2(X; ℤ₂)`, constructs
`f₃ : Σ|Sing(X)| → K(ℤ₂, 3)` sending both suspension poles to `emBasepoint 3` and satisfying
`f₃^*(ι_3) = σ(counit^* u)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.SuspMap.Basic

open CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.FundClass
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic

private lemma suspEps_pole_zero (n : ℕ) (x : emSpace n) :
    suspEps n (Quot.mk (SuspRel (X := emSpace n)) (x, 0)) =
      Specs.SecOpsCosetModelSplit.emBasepoint (n + 1) := by
  obtain ⟨⟨⟨k, y⟩, u⟩, rfl⟩ := Quot.exists_rep x
  change epsRaw n (⟨⟨k, y⟩, u⟩, 0) = SqUniqueEMExist.Susp.emBasepoint (n + 1)
  dsimp only [epsRaw]
  rw [coneMap_zero k u]
  have h1 := Quot.sound (@GeomRealRel.glue (emSimpSet (n + 1)) _ _
    (SimplexCategory.δ (Fin.last (k + 1))) (suspCocycle y) u)
  rw [suspCocycle_last_face] at h1
  exact h1.symm.trans (emSpace_zero_eq_basepoint (n + 1) k u)

private lemma suspEps_pole_one (n : ℕ) (x : emSpace n) :
    suspEps n (Quot.mk (SuspRel (X := emSpace n)) (x, 1)) =
      Specs.SecOpsCosetModelSplit.emBasepoint (n + 1) := by
  obtain ⟨⟨⟨k, y⟩, u⟩, rfl⟩ := Quot.exists_rep x
  change epsRaw n (⟨⟨k, y⟩, u⟩, 1) = SqUniqueEMExist.Susp.emBasepoint (n + 1)
  dsimp only [epsRaw]
  rw [coneMap_one k u]
  have hglue := Quot.sound (@GeomRealRel.glue (emSimpSet (n + 1)) _ _
    (constLastHom (k + 1)) (suspCocycle y) SqUniqueEMExist.Susp.stdSimplexZeroPt)
  have hsub : (emSimpSet (n + 1)).map (constLastHom (k + 1)) (suspCocycle y) =
      zeroCocycle (n + 1) 0 :=
    emCocycle_eq_zero_of_lt (Nat.succ_pos n) _
  rw [hsub] at hglue
  exact hglue.symm

private lemma suspEps_cohomologyMap_ne_zero (n : ℕ) (hn : 1 ≤ n)
    (ι_next : SingCohomology (emSpace (n + 1)) (n + 1))
    (hι : geomRealUnitCohom (emSimpSet (n + 1)) (n + 1) ι_next = emFundSimpClass (n + 1)) :
    cohomologyMap (suspEps n) (n + 1) ι_next ≠ 0 := by
  intro hzero
  induction ι_next using Submodule.Quotient.induction_on with
  | H c =>
    have hmem_sing :
        (⟨cochainPullback (suspEps n) (n + 1) c.1, by
          change coboundary _ (n + 1) (cochainPullback (suspEps n) (n + 1) c.1) = 0
          rw [coboundary_pullback, c.2, map_zero]⟩ :
          LinearMap.ker (coboundary (Suspension (emSpace n)) (n + 1))) ∈
        LinearMap.range (coboundaryToKer (Suspension (emSpace n)) n) :=
      (Submodule.Quotient.mk_eq_zero _).mp hzero
    obtain ⟨ψ, hψ⟩ := hmem_sing
    have hψ_eval : ∀ σ : SingSimplex (Suspension (emSpace n)) (n + 1),
        c.1 ((suspEps n).comp σ) = ∑ i : Fin (n + 2), ψ (σ.comp (faceMap i)) := fun σ =>
      (congrArg (fun x => x.1 σ) hψ).symm
    have hsum_zero : c.1 ((suspEps n).comp (sigmaTop n)) + c.1 ((suspEps n).comp (sigmaDeg n)) = 0 := by
      rw [hψ_eval (sigmaTop n), hψ_eval (sigmaDeg n)]
      have hface_eq :
          (∑ i : Fin (n + 2), ψ ((sigmaTop n).comp (faceMap i))) =
          (∑ i : Fin (n + 2), ψ ((sigmaDeg n).comp (faceMap i))) :=
        Finset.sum_congr rfl fun i _ => congrArg ψ (sigmaTop_face_eq_sigmaDeg_face n hn i)
      rw [hface_eq]
      exact CharTwo.add_self_eq_zero _
    have hc_simp : simpCoboundary (singSimpSet (GeomReal (emSimpSet (n + 1)))) (n + 1) c.1 = 0 :=
      c.2
    have hmem_simp :
        (⟨simpCochainPullback (geomRealUnit (emSimpSet (n + 1))) (n + 1) c.1, by
          change simpCoboundary _ (n + 1) _ = 0
          rw [simpCoboundary_pullback, hc_simp, map_zero]⟩ - emFundSimpCocycle (n + 1) :
          LinearMap.ker (simpCoboundary (emSimpSet (n + 1)) (n + 1))) ∈
        LinearMap.range (simpCoboundaryToKer (emSimpSet (n + 1)) n) :=
      (Submodule.Quotient.eq _).mp hι
    obtain ⟨η, hη⟩ := hmem_simp
    have hη_eval : ∀ x : EMCocycle (n + 1) (n + 1),
        c.1 ((geomRealUnit (emSimpSet (n + 1))).toFun (n + 1) x) -
          x.1 (𝟙 (SimplexCategory.mk (n + 1))) =
        ∑ i : Fin (n + 2), η ((emSimpSet (n + 1)).map (SimplexCategory.δ i) x) := fun x =>
      (congrArg (fun z => z.1 x) hη).symm
    have hface_const : ∀ x : EMCocycle (n + 1) (n + 1), ∀ i : Fin (n + 2),
        (emSimpSet (n + 1)).map (SimplexCategory.δ i) x = zeroCocycle (n + 1) n :=
      fun x i => emCocycle_eq_zero_of_lt (Nat.lt_succ_self n) _
    have htop_eval : c.1 ((suspEps n).comp (sigmaTop n)) =
        1 + ∑ _i : Fin (n + 2), η (zeroCocycle (n + 1) n) := by
      rw [suspEps_comp_sigmaTop]
      have h := hη_eval (topCocycle (n + 1))
      have h1 : (topCocycle (n + 1)).1 (𝟙 (SimplexCategory.mk (n + 1))) = 1 := by
        simp [topCocycle]
      rw [h1] at h
      simp only [hface_const] at h
      calc c.1 ((geomRealUnit (emSimpSet (n + 1))).toFun (n + 1) (topCocycle (n + 1)))
          = (c.1 ((geomRealUnit (emSimpSet (n + 1))).toFun (n + 1) (topCocycle (n + 1))) - 1) + 1 := by
            abel
        _ = (∑ _i : Fin (n + 2), η (zeroCocycle (n + 1) n)) + 1 := by rw [h]
        _ = 1 + ∑ _i : Fin (n + 2), η (zeroCocycle (n + 1) n) := add_comm _ _
    have hdeg_eval : c.1 ((suspEps n).comp (sigmaDeg n)) =
        ∑ _i : Fin (n + 2), η (zeroCocycle (n + 1) n) := by
      rw [suspEps_comp_sigmaDeg]
      have h := hη_eval (zeroCocycle (n + 1) (n + 1))
      have h0 : (zeroCocycle (n + 1) (n + 1)).1 (𝟙 (SimplexCategory.mk (n + 1))) = 0 := rfl
      rw [h0, sub_zero] at h
      simp only [hface_const] at h
      exact h
    rw [htop_eval, hdeg_eval, add_assoc, CharTwo.add_self_eq_zero, add_zero] at hsum_zero
    exact one_ne_zero hsum_zero

private lemma emSpace_cohomology_eq_zero_or_fund (ι : EMFundClasses) (n : ℕ) (hn : 1 ≤ n)
    (x : SingCohomology (emSpace n) n) : x = 0 ∨ x = ι.ι n := by
  have hbij := geomRealCohomIso (emSimpSet n) n
  have hspec := emFundSimpClass_spec n hn
  rcases hspec.2 (geomRealUnitCohom (emSimpSet n) n x) with h0 | h1
  · left
    exact hbij.1 (by rw [h0, map_zero])
  · right
    exact hbij.1 (by rw [h1, ι.hι n])

private lemma suspEps_pullback_eq_susp (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) :
    cohomologyMap (suspEps 2) 3 (ι.ι 3) = σ.susp 2 (by decide) (ι.ι 2) := by
  set y : SingCohomology (emSpace 2) 2 :=
    (σ.susp 2 (by decide)).symm (cohomologyMap (suspEps 2) 3 (ι.ι 3))
  have hy : σ.susp 2 (by decide) y = cohomologyMap (suspEps 2) 3 (ι.ι 3) :=
    (σ.susp 2 (by decide)).apply_symm_apply _
  rcases emSpace_cohomology_eq_zero_or_fund ι 2 (by decide) y with hy0 | hy1
  · exfalso
    apply suspEps_cohomologyMap_ne_zero 2 (by decide) (ι.ι 3) (ι.hι 3)
    rw [← hy, hy0, map_zero]
  · rw [← hy, hy1]

/-- Proof of `PsiCPLiftSuspMap`: suspended Eilenberg–MacLane realization map
`f₃ : Σ|Sing(X)| → K(ℤ₂, 3)`. -/
theorem psiCPLiftSuspMap : PsiCPLiftSuspMap := by
  intro S σ _hS hσ ι X _ u
  obtain ⟨φ, hφ⟩ := rep_by_simpMap 2 (by decide) u
  let g : C(GeomReal (singSimpSet X), emSpace 2) := geomRealMap φ
  let f₃ : C(Suspension (GeomReal (singSimpSet X)), emSpace 3) :=
    (suspEps 2).comp (suspMap g)
  have hg : cohomologyMap g 2 (ι.ι 2) = cohomologyMap (geomRealCounit X) 2 u := by
    apply (geomRealCohomIso (singSimpSet X) 2).1
    rw [geomRealUnitCohom_natural, ι.hι 2, hφ, geomRealUnitCohom_counit]
  refine ⟨f₃, ?_, ?_⟩
  · intro x
    simp only [f₃, ContinuousMap.comp_apply, suspMap, ContinuousMap.coe_mk]
    exact ⟨suspEps_pole_zero 2 (g x), suspEps_pole_one 2 (g x)⟩
  · change cohomologyMap ((suspEps 2).comp (suspMap g)) 3 (ι.ι 3) = _
    have hcomp : cohomologyMap ((suspEps 2).comp (suspMap g)) 3 (ι.ι 3) =
        cohomologyMap (suspMap g) 3 (cohomologyMap (suspEps 2) 3 (ι.ι 3)) :=
      Submodule.Quotient.induction_on _ (ι.ι 3) fun _ => rfl
    rw [hcomp, suspEps_pullback_eq_susp S σ ι, ← hσ.natural g 2 (by decide) (ι.ι 2), hg]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.SuspMap.Basic
