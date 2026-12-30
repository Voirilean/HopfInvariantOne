import Mathlib.Topology.CompactOpen
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftNullHtpySplit
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.Toolkit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Pin.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Skel.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.Basic

/-!
# Reduction of `M10M_SQFAM_COSET_BASE_K3_PSI_THM441_CPLIFT_NULLHTPY`

Reduces `PsiSuspEMNullHtpy` via the exact suspension–loop adjunction
`C_*(Σ|S|, K(ℤ₂, q)) ≃ C(|S|, Ω(K(ℤ₂, q), b₀))` to three independent flat CW obstruction-theory
obligations on `HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀`:
1. `SphereNullhomotopicInLoopEM` (`..._PIN`),
2. `SkelCompressAndExtendLoopEM` (`..._SKEL`),
3. `KillDimPObstructionLoopEM` (`..._OBS`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftNullHtpySplit
open HopfInvariantOne.Impl.Cohomology.TwoCell

/-- Suspension–loop adjunction: a map `Σ X → Y` sending both poles to `y₀` yields `X → Ω(Y, y₀)`. -/
private def loopAdj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {y₀ : Y}
    (h : C(Suspension X, Y))
    (hpoles : ∀ x, h (Quot.mk SuspRel (x, 0)) = y₀ ∧ h (Quot.mk SuspRel (x, 1)) = y₀) :
    C(X, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace Y y₀) where
  toFun x :=
    ⟨⟨fun t => h (Quot.mk SuspRel (x, t)),
      h.continuous.comp (continuous_quot_mk.comp (continuous_const.prod_mk continuous_id))⟩,
      (hpoles x).1, (hpoles x).2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hcomp : Continuous (fun p : X × unitInterval => h (Quot.mk SuspRel p)) :=
      h.continuous.comp continuous_quot_mk
    exact (ContinuousMap.curry ⟨fun p : X × unitInterval => h (Quot.mk SuspRel p), hcomp⟩).continuous

private lemma evalLoop_comp_suspMap_loopAdj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {y₀ : Y} (h : C(Suspension X, Y))
    (hpoles : ∀ x, h (Quot.mk SuspRel (x, 0)) = y₀ ∧ h (Quot.mk SuspRel (x, 1)) = y₀) :
    (evalLoop Y y₀).comp (suspMap (loopAdj h hpoles)) = h := by
  ext z
  refine Quot.inductionOn z fun ⟨x, t⟩ => ?_
  simp [evalLoop, suspMap, loopAdj]

/-- Suspension of a homotopy `f₀ ≃ f₁` of maps `X → Y` gives a homotopy `Σ f₀ ≃ Σ f₁`. -/
private def suspHomotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f₀ f₁ : C(X, Y)} (G : ContinuousMap.Homotopy f₀ f₁) :
    ContinuousMap.Homotopy (suspMap f₀) (suspMap f₁) := by
  let raw : C((X × unitInterval) × unitInterval, Suspension Y) :=
    ⟨fun p => Quot.mk SuspRel (G (p.2, p.1.1), p.1.2),
      continuous_quot_mk.comp
        ((G.continuous.comp (continuous_snd.prod_mk (continuous_fst.comp continuous_fst))).prod_mk
          (continuous_snd.comp continuous_fst))⟩
  let curried : C(Suspension X, C(unitInterval, Suspension Y)) :=
    ⟨Quot.lift (ContinuousMap.curry raw) (by
      intro a b hr
      cases hr with
      | zero x x' =>
        ext s
        exact Quot.sound (SuspRel.zero _ _)
      | one x x' =>
        ext s
        exact Quot.sound (SuspRel.one _ _)),
      continuous_quot_lift _ (ContinuousMap.curry raw).continuous⟩
  refine ⟨⟨fun p => curried p.2 p.1,
    ContinuousEval.continuous_eval.comp ((curried.continuous.comp continuous_snd).prod_mk continuous_fst)⟩,
    ?_, ?_⟩
  · intro z
    refine Quot.inductionOn z fun ⟨x, t⟩ => ?_
    simp [curried, raw, suspMap]
  · intro z
    refine Quot.inductionOn z fun ⟨x, t⟩ => ?_
    simp [curried, raw, suspMap]

private lemma suspMap_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f₀ f₁ : C(X, Y)} (h : ContinuousMap.Homotopic f₀ f₁) :
    ContinuousMap.Homotopic (suspMap f₀) (suspMap f₁) :=
  h.map fun G => suspHomotopy G

/-- Uncurrying a homotopy in `HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace Y y₀` produces a rel-poles homotopy on `Suspension X`. -/
private def relPolesHomotopyOfLoopHomotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {y₀ : Y} (h : C(Suspension X, Y))
    (hpoles : ∀ x, h (Quot.mk SuspRel (x, 0)) = y₀ ∧ h (Quot.mk SuspRel (x, 1)) = y₀)
    (G : ContinuousMap.Homotopy (ContinuousMap.const X (constLoop y₀)) (loopAdj h hpoles)) :
    { H : ContinuousMap.Homotopy (ContinuousMap.const (Suspension X) y₀) h //
      ∀ s x, H (s, Quot.mk SuspRel (x, 0)) = y₀ ∧ H (s, Quot.mk SuspRel (x, 1)) = y₀ } := by
  let raw : C((X × unitInterval) × unitInterval, Y) :=
    ⟨fun p => (G (p.2, p.1.1)).1 p.1.2,
      ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (G.continuous.comp
          (continuous_snd.prod_mk (continuous_fst.comp continuous_fst)))).prod_mk
          (continuous_snd.comp continuous_fst))⟩
  let curried : C(Suspension X, C(unitInterval, Y)) :=
    ⟨Quot.lift (ContinuousMap.curry raw) (by
      intro a b hr
      cases hr with
      | zero x x' =>
        ext s
        change (G (s, x)).1 0 = (G (s, x')).1 0
        rw [(G (s, x)).2.1, (G (s, x')).2.1]
      | one x x' =>
        ext s
        change (G (s, x)).1 1 = (G (s, x')).1 1
        rw [(G (s, x)).2.2, (G (s, x')).2.2]),
      continuous_quot_lift _ (ContinuousMap.curry raw).continuous⟩
  refine ⟨⟨⟨fun p => curried p.2 p.1,
    ContinuousEval.continuous_eval.comp ((curried.continuous.comp continuous_snd).prod_mk continuous_fst)⟩,
    ?_, ?_⟩, ?_⟩
  · intro z
    refine Quot.inductionOn z fun ⟨x, t⟩ => ?_
    simp [curried, raw, constLoop]
  · intro z
    refine Quot.inductionOn z fun ⟨x, t⟩ => ?_
    simp [curried, raw, loopAdj]
  · intro s x
    exact ⟨by simpa [curried, raw] using (G (s, x)).2.1,
      by simpa [curried, raw] using (G (s, x)).2.2⟩

theorem psiSuspEMNullHtpy : PsiSuspEMNullHtpy := by
  intro ι S q hq b₀ h hpoles hcohom
  let f : C(GeomReal S, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace q) b₀) := loopAdj h hpoles
  have hf_eval : (evalLoop (emSpace q) b₀).comp (suspMap f) = h :=
    evalLoop_comp_suspMap_loopAdj h hpoles
  have hSkel :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Skel.Basic.skelCompressAndExtendLoopEM
      S q hq b₀
  obtain ⟨f₁, hf_f₁, hf₁_skel⟩ := hSkel.1 f
  have hcohom₁ : cohomologyMap ((evalLoop (emSpace q) b₀).comp (suspMap f₁)) q (ι.ι q) = 0 := by
    have hhtpy : ContinuousMap.Homotopic
        ((evalLoop (emSpace q) b₀).comp (suspMap f))
        ((evalLoop (emSpace q) b₀).comp (suspMap f₁)) :=
      (suspMap_homotopic hf_f₁).hcomp (ContinuousMap.Homotopic.refl (evalLoop (emSpace q) b₀))
    have heq :=
      cohomologyMap_congr_homotopic
        HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle hhtpy q
    rw [← heq, hf_eval]
    exact hcohom
  obtain ⟨f₂, hf₁_f₂, hf₂_skel⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.Basic.killDimPObstructionLoopEM
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Pin.Basic.sphereNullhomotopicInLoopEM
      ι S q hq b₀ f₁ hf₁_skel hcohom₁
  have hf₂_null : ContinuousMap.Homotopic f₂ (ContinuousMap.const (GeomReal S) (constLoop b₀)) :=
    hSkel.2 f₂ hf₂_skel
  have hnull : ContinuousMap.Homotopic (ContinuousMap.const (GeomReal S) (constLoop b₀)) f :=
    (hf_f₁.trans (hf₁_f₂.trans hf₂_null)).symm
  obtain ⟨G⟩ := hnull
  obtain ⟨H, hHpoles⟩ := relPolesHomotopyOfLoopHomotopy h hpoles G
  exact ⟨H, hHpoles⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Basic
