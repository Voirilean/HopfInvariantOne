import HopfInvariantOne.Specs.SecOpsCosetCartanSplit
import HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Pin.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Skel.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.Basic

/-!
# Reduction of `M10M_SQFAM_COSET_CARTAN_LIFT` (`TwoStageLiftExists`)

Assembles `twoStageLiftExists : TwoStageLiftExists` from the three flat child obligations
(`SphereNullhomotopicInEM`, `SkelCompressAndExtendEM`, `KillDimQObstructionEM`) together with
`emSimpCohoAndNorm`, `geomRealCohomIso`, and `emSpacePathConn`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Basic

open scoped Classical
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Pin.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Skel.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Obs.Basic

noncomputable section

private lemma nullhomotopic_of_cohomology_zero (S : SimpSet) (q : ℕ) (hq : 1 ≤ q)
    (ι_q : SingCohomology (emSpace q) q)
    (hι_q : geomRealUnitCohom (emSimpSet q) q ι_q = emFundSimpClass q)
    (h : C(GeomReal S, emSpace q))
    (hh : cohomologyMap h q ι_q = 0)
    (b₀ : emSpace q) :
    ContinuousMap.Homotopic (ContinuousMap.const (GeomReal S) b₀) h := by
  have hskel := skelCompressAndExtendEM S q hq
  obtain ⟨h₁, hhom₁, hsk₁⟩ := hskel.1 h
  have hh₁ : cohomologyMap h₁ q ι_q = 0 := by
    obtain ⟨H₁⟩ := hhom₁
    rw [← HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance H₁ q, hh]
  obtain ⟨h₂, hhom₂, hsk₂⟩ :=
    killDimQObstructionEM sphereNullhomotopicInEM S q hq ι_q hι_q h₁ hsk₁ hh₁
  have hhom₃ : ContinuousMap.Homotopic h₂ (ContinuousMap.const (GeomReal S) (emBasepoint q)) :=
    hskel.2 h₂ hsk₂
  have hhom_base : ContinuousMap.Homotopic h (ContinuousMap.const (GeomReal S) (emBasepoint q)) :=
    hhom₁.trans (hhom₂.trans hhom₃)
  haveI : PathConnectedSpace (emSpace q) := emSpacePathConn q hq
  let γ : Path b₀ (emBasepoint q) := PathConnectedSpace.somePath b₀ (emBasepoint q)
  have hhom_pt :
      ContinuousMap.Homotopic (ContinuousMap.const (GeomReal S) b₀)
        (ContinuousMap.const (GeomReal S) (emBasepoint q)) :=
    ⟨{ toFun := fun p => γ p.1
       continuous_toFun := γ.continuous.comp continuous_fst
       map_zero_left := fun _ => γ.source
       map_one_left := fun _ => γ.target }⟩
  exact hhom_pt.trans hhom_base.symm

theorem twoStageLiftExists : TwoStageLiftExists := by
  intro S α σ hS _ _ ι k _ d m hm td X _ x hx
  obtain ⟨φ, hφ⟩ := emSimpCohoAndNorm.2 m hm x
  let f : C(GeomReal (singSimpSet X), emSpace m) := geomRealMap φ
  have hf_cohom : cohomologyMap f m (ι.ι m) = cohomologyMap (geomRealCounit X) m x := by
    apply (geomRealCohomIso (singSimpSet X) m).1
    rw [geomRealUnitCohom_natural φ m (ι.ι m), ι.hι m, hφ, geomRealUnitCohom_counit X m x]
  have hcoord_null : ∀ r : Fin (d.J + 1),
      ContinuousMap.Homotopic
        (ContinuousMap.const (GeomReal (singSimpSet X)) (td.kMap (emBasepoint m) r))
        ((emProdProj m d.J r).comp (td.kMap.comp f)) := by
    intro r
    have hq : 1 ≤ m + 2 ^ r.1 := by have := Nat.two_pow_pos r.1; omega
    have hzero :
        cohomologyMap ((emProdProj m d.J r).comp (td.kMap.comp f))
          (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) = 0 := by
      have hassoc : (emProdProj m d.J r).comp (td.kMap.comp f) =
          ((emProdProj m d.J r).comp td.kMap).comp f := by ext _; rfl
      rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply, td.hkMap r,
          ← hS.natural, hf_cohom, hS.natural, hx r.1 (Nat.lt_succ_iff.mp r.2), map_zero]
    exact nullhomotopic_of_cohomology_zero (singSimpSet X) (m + 2 ^ r.1) hq
      (ι.ι (m + 2 ^ r.1)) (ι.hι (m + 2 ^ r.1))
      ((emProdProj m d.J r).comp (td.kMap.comp f)) hzero (td.kMap (emBasepoint m) r)
  let H_r : ∀ r : Fin (d.J + 1),
      ContinuousMap.Homotopy
        (ContinuousMap.const (GeomReal (singSimpSet X)) (td.kMap (emBasepoint m) r))
        ((emProdProj m d.J r).comp (td.kMap.comp f)) :=
    fun r => Classical.choice (hcoord_null r)
  let pathOf : GeomReal (singSimpSet X) →
      C(unitInterval, ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1)) :=
    fun y =>
      { toFun := fun t r => H_r r (t, y)
        continuous_toFun := continuous_pi fun r =>
          (H_r r).continuous.comp (continuous_id.prod_mk continuous_const) }
  have hpath_cont : Continuous pathOf := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_pi fun r =>
      (H_r r).continuous.comp (continuous_snd.prod_mk continuous_fst)
  let g : C(GeomReal (singSimpSet X), HomotopyFiber td.kMap (td.kMap (emBasepoint m))) :=
    { toFun := fun y =>
        ⟨(f y, pathOf y),
          ⟨funext fun r => (H_r r).map_zero_left y,
           funext fun r => (H_r r).map_one_left y⟩⟩
      continuous_toFun := (f.continuous.prod_mk hpath_cont).subtype_mk _ }
  refine ⟨g, ?_⟩
  have hproj : (homotopyFiberProj td.kMap (td.kMap (emBasepoint m))).comp g = f := by
    ext _; rfl
  rw [hproj, hf_cohom]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Basic
