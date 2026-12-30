import HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.CellApprox.Basic

/-!
# Nontriviality of `emFundSphereMap` on `H^q` and Reduction of `SphereNullhomotopicInEM`

Proves that `cohomologyMap (emFundSphereMap q hq) q ι_q ≠ 0` for any fundamental class `ι_q`
matching `emFundSimpClass q`, and reduces `SphereNullhomotopicInEM` to
`EMSpacePiNDegModTwoStatement` via `emSpacePiNCellApprox`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Pin.FundNonzero

open scoped Classical
open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.CellApprox.Basic

noncomputable section

private lemma faceMap_mem_stdSimplexBoundary (k : ℕ) (i : Fin (k + 2)) (t : StdSimplex k) :
    faceMap i t ∈ stdSimplexBoundary (k + 1) := by
  refine ⟨i, ?_⟩
  change (SimplexCategory.toTopMap (SimplexCategory.δ i) t).1 i = 0
  simp only [SimplexCategory.toTopMap]
  refine Finset.sum_eq_zero fun a ha => ?_
  exfalso
  exact Fin.succAbove_ne i a (Finset.mem_filter.mp ha).2

private lemma stdSimplexToSphere_comp_faceMap (k : ℕ) (i : Fin (k + 2)) :
    (stdSimplexToSphere (k + 1)).comp (faceMap i) =
      ContinuousMap.const (StdSimplex k) (sphereSouth (k + 1)) := by
  apply ContinuousMap.ext
  intro t
  exact stdSimplexToSphere_boundary (k + 1) (faceMap i t)
    (faceMap_mem_stdSimplexBoundary k i t)

private lemma emFundSphereMap_south' (k : ℕ) :
    emFundSphereMap (k + 1) (Nat.succ_pos k) (sphereSouth (k + 1)) =
      HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emBasepoint (k + 1) := by
  have hbd : stdSimplexVertex0 (k + 1) ∈ stdSimplexBoundary (k + 1) :=
    ⟨Fin.last (k + 1), by simp [stdSimplexVertex0, Fin.ext_iff]⟩
  rw [← stdSimplexToSphere_boundary (k + 1) _ hbd]
  have hcomp : emFundSphereMap (k + 1) (Nat.succ_pos k)
      (stdSimplexToSphere (k + 1) (stdSimplexVertex0 (k + 1))) =
      emSimplexMap (oneEMSimplex (k + 1)) (stdSimplexVertex0 (k + 1)) :=
    congrArg (fun g : C(StdSimplex (k + 1), emSpace (k + 1)) => g (stdSimplexVertex0 (k + 1)))
      (emFundSphereMap_comp_stdSimplexToSphere (k + 1) (Nat.succ_pos k))
  rw [hcomp]
  exact geomRealUnit_oneEMSimplex_boundary (k + 1) (Nat.succ_pos k) _ hbd

private lemma emFundSphereMap_comp_const_south (k : ℕ) :
    (emFundSphereMap (k + 1) (Nat.succ_pos k)).comp
        (ContinuousMap.const (StdSimplex (k + 1)) (sphereSouth (k + 1))) =
      emSimplexMap (zeroEMCocycle (k + 1) (k + 1)) := by
  apply ContinuousMap.ext
  intro t
  change emFundSphereMap (k + 1) (Nat.succ_pos k) (sphereSouth (k + 1)) = _
  rw [emFundSphereMap_south' k, geomRealUnit_zeroEMCocycle]

theorem cohomologyMap_emFundSphereMap_ne_zero (q : ℕ) (hq : 1 ≤ q)
    (ι_q : SingCohomology (emSpace q) q)
    (hι_q : geomRealUnitCohom (emSimpSet q) q ι_q = emFundSimpClass q) :
    cohomologyMap (emFundSphereMap q hq) q ι_q ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  intro hzero
  refine Submodule.Quotient.induction_on _ ι_q (fun c hιc hzc => ?_) hι_q hzero
  -- From `hιc`, `c ∘ geomRealUnit = τ_{k+1} + δ a` on `emSimpSet (k + 1)`
  have hc_ker : simpCoboundary (emSimpSet (k + 1)) (k + 1)
      (simpCochainPullback (geomRealUnit (emSimpSet (k + 1))) (k + 1) c.1) = 0 := by
    rw [simpCoboundary_pullback]
    have hc2 : simpCoboundary (singSimpSet (emSpace (k + 1))) (k + 1) c.1 = 0 := c.2
    rw [hc2, map_zero]
  have hsub1 : (⟨simpCochainPullback (geomRealUnit (emSimpSet (k + 1))) (k + 1) c.1,
      hc_ker⟩ - emFundSimpCocycle (k + 1) :
      LinearMap.ker (simpCoboundary (emSimpSet (k + 1)) (k + 1))) ∈
      LinearMap.range (simpCoboundaryToKer (emSimpSet (k + 1)) k) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change Submodule.mkQ _ _ = 0
    rw [map_sub, sub_eq_zero]
    exact hιc
  obtain ⟨a, ha⟩ := hsub1
  -- Evaluate `ha` at `oneEMSimplex (k + 1)` and `zeroEMCocycle (k + 1) (k + 1)`
  have ha_one :
      c.1 (emSimplexMap (oneEMSimplex (k + 1))) - 1 =
        ∑ i : Fin (k + 2), a (zeroEMCocycle (k + 1) k) := by
    have h := congrArg (fun x => x.1 (oneEMSimplex (k + 1))) ha
    simp only [simpCoboundaryToKer, LinearMap.coe_mk, AddHom.coe_mk, simpCoboundary,
      simpCochainPullback, emFundSimpCocycle, Submodule.coe_sub, Pi.sub_apply] at h
    rw [oneEMSimplex_id] at h
    have hsum : ∑ i : Fin (k + 2), a ((emSimpSet (k + 1)).map (SimplexCategory.δ i) (oneEMSimplex (k + 1))) =
        ∑ i : Fin (k + 2), a (zeroEMCocycle (k + 1) k) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [oneEMSimplex_face_eq_zero k i]
    rw [hsum] at h
    exact h.symm
  have ha_zero :
      c.1 (emSimplexMap (zeroEMCocycle (k + 1) (k + 1))) - 0 =
        ∑ i : Fin (k + 2), a (zeroEMCocycle (k + 1) k) := by
    have h := congrArg (fun x => x.1 (zeroEMCocycle (k + 1) (k + 1))) ha
    simp only [simpCoboundaryToKer, LinearMap.coe_mk, AddHom.coe_mk, simpCoboundary,
      simpCochainPullback, emFundSimpCocycle, Submodule.coe_sub, Pi.sub_apply] at h
    have h0 : (zeroEMCocycle (k + 1) (k + 1)).1 (𝟙 (SimplexCategory.mk (k + 1))) = 0 := rfl
    rw [h0] at h
    have hsum : ∑ i : Fin (k + 2), a ((emSimpSet (k + 1)).map (SimplexCategory.δ i) (zeroEMCocycle (k + 1) (k + 1))) =
        ∑ i : Fin (k + 2), a (zeroEMCocycle (k + 1) k) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hz : (emSimpSet (k + 1)).map (SimplexCategory.δ i) (zeroEMCocycle (k + 1) (k + 1)) =
          zeroEMCocycle (k + 1) k := Subtype.ext (funext fun _ => rfl)
      rw [hz]
    rw [hsum] at h
    exact h.symm
  have hdiff_c :
      c.1 (emSimplexMap (oneEMSimplex (k + 1))) +
        c.1 (emSimplexMap (zeroEMCocycle (k + 1) (k + 1))) = 1 := by
    have h1 : c.1 (emSimplexMap (oneEMSimplex (k + 1))) - 1 =
        c.1 (emSimplexMap (zeroEMCocycle (k + 1) (k + 1))) - 0 :=
      ha_one.trans ha_zero.symm
    have h2 : c.1 (emSimplexMap (oneEMSimplex (k + 1))) =
        c.1 (emSimplexMap (zeroEMCocycle (k + 1) (k + 1))) + 1 := by
      rw [sub_zero] at h1
      exact eq_add_of_sub_eq h1
    rw [h2, add_assoc, add_comm (1 : ZMod 2), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  -- From `hzc`, `c ∘ emFundSphereMap = δ b` on `Sphere (k + 1)`
  have hsub2 :
      (⟨cochainPullback (emFundSphereMap (k + 1) hq) (k + 1) c.1,
        by
          change coboundary (Sphere (k + 1)) (k + 1)
            (cochainPullback (emFundSphereMap (k + 1) hq) (k + 1) c.1) = 0
          rw [coboundary_pullback, c.2, map_zero]⟩ :
        LinearMap.ker (coboundary (Sphere (k + 1)) (k + 1))) ∈
      LinearMap.range (coboundaryToKer (Sphere (k + 1)) k) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    exact hzc
  obtain ⟨b, hb⟩ := hsub2
  have hb_one :
      c.1 (emSimplexMap (oneEMSimplex (k + 1))) =
        ∑ i : Fin (k + 2), b (ContinuousMap.const (StdSimplex k) (sphereSouth (k + 1))) := by
    have h := congrArg (fun x => x.1 (stdSimplexToSphere (k + 1))) hb
    dsimp only [coboundaryToKer, LinearMap.coe_mk, AddHom.coe_mk, coboundary, cochainPullback] at h
    rw [emFundSphereMap_comp_stdSimplexToSphere] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [stdSimplexToSphere_comp_faceMap]
  have hb_zero :
      c.1 (emSimplexMap (zeroEMCocycle (k + 1) (k + 1))) =
        ∑ i : Fin (k + 2), b (ContinuousMap.const (StdSimplex k) (sphereSouth (k + 1))) := by
    have h := congrArg (fun x => x.1 (ContinuousMap.const (StdSimplex (k + 1)) (sphereSouth (k + 1)))) hb
    dsimp only [coboundaryToKer, LinearMap.coe_mk, AddHom.coe_mk, coboundary, cochainPullback] at h
    rw [emFundSphereMap_comp_const_south] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hconst : (ContinuousMap.const (StdSimplex (k + 1)) (sphereSouth (k + 1))).comp (faceMap i) =
        ContinuousMap.const (StdSimplex k) (sphereSouth (k + 1)) := by
      apply ContinuousMap.ext; intro _; rfl
    rw [hconst]
  rw [hb_one, hb_zero, CharTwo.add_self_eq_zero] at hdiff_c
  exact zero_ne_one hdiff_c

theorem sphereNullhomotopicInEM_of_degModTwo (hdeg : EMSpacePiNDegModTwoStatement) :
    SphereNullhomotopicInEM := by
  intro q hq ι_q hι_q f hf
  obtain ⟨φ, hφ⟩ := emSpacePiNCellApprox q hq f
  have hcomp_zero : cohomologyMap ((emFundSphereMap q hq).comp φ) q ι_q = 0 := by
    obtain ⟨H⟩ := hφ
    rw [← HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance H q, hf]
  haveI : PathConnectedSpace (emSpace q) := emSpacePathConn q hq
  have hconst_hom :
      ContinuousMap.Homotopic
        (ContinuousMap.const (Sphere q)
          (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emBasepoint q))
        (ContinuousMap.const (Sphere q)
          (HopfInvariantOne.Specs.SecOpsCosetModelSplit.emBasepoint q)) := by
    let γ : Path (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emBasepoint q)
        (HopfInvariantOne.Specs.SecOpsCosetModelSplit.emBasepoint q) :=
      PathConnectedSpace.somePath _ _
    exact ⟨{ toFun := fun p => γ p.1
             continuous_toFun := γ.continuous.comp continuous_fst
             map_zero_left := fun _ => γ.source
             map_one_left := fun _ => γ.target }⟩
  rcases hdeg q hq φ with h0 | h1
  · exact hφ.trans (h0.trans hconst_hom)
  · exfalso
    obtain ⟨H1⟩ := h1
    have hne := cohomologyMap_emFundSphereMap_ne_zero q hq ι_q hι_q
    rw [← HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance H1 q] at hne
    exact hne hcomp_zero

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Pin.FundNonzero
