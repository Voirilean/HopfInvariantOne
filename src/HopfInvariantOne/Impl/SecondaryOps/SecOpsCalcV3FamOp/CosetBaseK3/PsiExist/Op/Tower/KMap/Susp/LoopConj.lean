import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerKMapSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.FundClass
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.DoubleSuspSwap

/-!
# Helpers for `suspEps` properties, 3-segment paths, and loop conjugation

Provides:
- `suspEps_pole_zero`, `suspEps_pole_one`, `suspEps_basepoint`, and `suspEps_pullback_eq_susp`
  for all `n ≥ 1`;
- `seg3`: continuous 3-segment path concatenation on `unitInterval`;
- `loopConj`: basepoint-change conjugation `Ω(Y, y₁) → Ω(Y, y₀)` along a path `p : Path y₀ y₁`,
  together with `evalLoop_comp_suspMap_loopConj_homotopic`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.LoopConj

open CategoryTheory
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.FundClass
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.DoubleSuspSwap

abbrev BasedLoop (Y : Type) [TopologicalSpace Y] (y₀ : Y) : Type :=
  HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace Y y₀

lemma suspEps_pole_zero (n : ℕ) (x : emSpace n) :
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

lemma suspEps_pole_one (n : ℕ) (x : emSpace n) :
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

/-- For `n ≥ 1`, `suspEps n` maps the entire suspension arc over `emBasepoint n` to
`emBasepoint (n + 1)`. -/
lemma suspEps_basepoint (n : ℕ) (hn : 1 ≤ n) (s : unitInterval) :
    suspEps n (Quot.mk (SuspRel (X := emSpace n)) (Specs.SecOpsCosetModelSplit.emBasepoint n, s)) =
      Specs.SecOpsCosetModelSplit.emBasepoint (n + 1) := by
  change epsRaw n (⟨⟨0, Specs.SecOpsCosetModelSplit.emZeroCocycle n⟩,
    Specs.SecOpsCosetModelSplit.stdSimplexZeroPt⟩, s) = SqUniqueEMExist.Susp.emBasepoint (n + 1)
  dsimp only [epsRaw]
  have hz : suspCocycle (Specs.SecOpsCosetModelSplit.emZeroCocycle n) =
      zeroCocycle (n + 1) 1 :=
    emCocycle_eq_zero_of_lt (by omega : 1 < n + 1) _
  rw [hz]
  exact emSpace_zero_eq_basepoint (n + 1) 1 _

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

lemma suspEps_pullback_eq_susp (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (n : ℕ) (hn : 1 ≤ n) :
    cohomologyMap (suspEps n) (n + 1) (ι.ι (n + 1)) = σ.susp n hn (ι.ι n) := by
  set y : SingCohomology (emSpace n) n :=
    (σ.susp n hn).symm (cohomologyMap (suspEps n) (n + 1) (ι.ι (n + 1)))
  have hy : σ.susp n hn y = cohomologyMap (suspEps n) (n + 1) (ι.ι (n + 1)) :=
    (σ.susp n hn).apply_symm_apply _
  have hbij := geomRealCohomIso (emSimpSet n) n
  have hspec := emFundSimpClass_spec n hn
  rcases hspec.2 (geomRealUnitCohom (emSimpSet n) n y) with h0 | h1
  · exfalso
    have hy0 : y = 0 := hbij.1 (by rw [h0, map_zero])
    apply suspEps_cohomologyMap_ne_zero n hn (ι.ι (n + 1)) (ι.hι (n + 1))
    rw [← hy, hy0, map_zero]
  · have hy1 : y = ι.ι n := hbij.1 (by rw [h1, ι.hι n])
    rw [← hy, hy1]

/-- Three-segment concatenation of functions `f₁, f₂, f₃ : unitInterval → Y` on `[0, 1/3]`,
`[1/3, 2/3]`, `[2/3, 1]`. -/
noncomputable def seg3 {Y : Type*} (f₁ f₂ f₃ : unitInterval → Y) (t : unitInterval) : Y :=
  if (t : ℝ) ≤ (1 : ℝ) / 3 then f₁ (clamp01 (3 * (t : ℝ)))
  else if (t : ℝ) ≤ (2 : ℝ) / 3 then f₂ (clamp01 (3 * (t : ℝ) - 1))
  else f₃ (clamp01 (3 * (t : ℝ) - 2))

lemma seg3_zero {Y : Type*} (f₁ f₂ f₃ : unitInterval → Y) :
    seg3 f₁ f₂ f₃ 0 = f₁ 0 := by
  unfold seg3
  have hle : ((0 : unitInterval) : ℝ) ≤ (1 : ℝ) / 3 := by norm_num
  rw [if_pos hle]
  congr 1; apply Subtype.ext; simp [clamp01]

lemma seg3_one {Y : Type*} (f₁ f₂ f₃ : unitInterval → Y) :
    seg3 f₁ f₂ f₃ 1 = f₃ 1 := by
  unfold seg3
  have h1 : ¬ ((1 : unitInterval) : ℝ) ≤ (1 : ℝ) / 3 := by norm_num
  have h2 : ¬ ((1 : unitInterval) : ℝ) ≤ (2 : ℝ) / 3 := by norm_num
  rw [if_neg h1, if_neg h2]
  congr 1; apply Subtype.ext; simp [clamp01]; norm_num

lemma continuous_seg3 {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    {f₁ f₂ f₃ : A × unitInterval → Y}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃)
    (h12 : ∀ a, f₁ (a, 1) = f₂ (a, 0))
    (h23 : ∀ a, f₂ (a, 1) = f₃ (a, 0)) :
    Continuous (fun p : A × unitInterval => seg3 (fun u => f₁ (p.1, u))
      (fun u => f₂ (p.1, u)) (fun u => f₃ (p.1, u)) p.2) := by
  have ht : Continuous (fun p : A × unitInterval => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hg₁ : Continuous (fun p : A × unitInterval => f₁ (p.1, clamp01 (3 * (p.2 : ℝ)))) :=
    hf₁.comp (continuous_fst.prod_mk (continuous_clamp01.comp (continuous_const.mul ht)))
  have hg₂ : Continuous (fun p : A × unitInterval => f₂ (p.1, clamp01 (3 * (p.2 : ℝ) - 1))) :=
    hf₂.comp (continuous_fst.prod_mk
      (continuous_clamp01.comp ((continuous_const.mul ht).sub continuous_const)))
  have hg₃ : Continuous (fun p : A × unitInterval => f₃ (p.1, clamp01 (3 * (p.2 : ℝ) - 2))) :=
    hf₃.comp (continuous_fst.prod_mk
      (continuous_clamp01.comp ((continuous_const.mul ht).sub continuous_const)))
  have htail : Continuous (fun p : A × unitInterval =>
      if (p.2 : ℝ) ≤ (2 : ℝ) / 3 then f₂ (p.1, clamp01 (3 * (p.2 : ℝ) - 1))
      else f₃ (p.1, clamp01 (3 * (p.2 : ℝ) - 2))) := by
    refine Continuous.if_le hg₂ hg₃ ht continuous_const (fun p hp => ?_)
    have hc1 : clamp01 (3 * (p.2 : ℝ) - 1) = 1 := by
      apply Subtype.ext; simp [clamp01, hp]; norm_num
    have hc2 : clamp01 (3 * (p.2 : ℝ) - 2) = 0 := by
      apply Subtype.ext; simp [clamp01, hp]; norm_num
    rw [hc1, hc2, h23]
  refine Continuous.if_le hg₁ htail ht continuous_const (fun p hp => ?_)
  have hle2 : (p.2 : ℝ) ≤ (2 : ℝ) / 3 := by linarith
  rw [if_pos hle2]
  have hc1 : clamp01 (3 * (p.2 : ℝ)) = 1 := by
    apply Subtype.ext; simp [clamp01, hp]
  have hc2 : clamp01 (3 * (p.2 : ℝ) - 1) = 0 := by
    apply Subtype.ext; simp [clamp01, hp]
  dsimp only
  rw [hc1, hc2, h12]

/-- Basepoint-change conjugation `Ω(Y, y₁) → Ω(Y, y₀)` along a path `p : Path y₀ y₁`. -/
noncomputable def loopConj {Y : Type} [TopologicalSpace Y] {y₀ y₁ : Y} (p : Path y₀ y₁) :
    C(BasedLoop Y y₁, BasedLoop Y y₀) where
  toFun γ :=
    ⟨⟨seg3 (fun u => p u) (fun u => γ.1 u) (fun u => p (unitInterval.symm u)),
      by
        have h := continuous_seg3 (A := Unit)
          (f₁ := fun q => p q.2) (f₂ := fun q => γ.1 q.2)
          (f₃ := fun q => p (unitInterval.symm q.2))
          (p.continuous.comp continuous_snd)
          (γ.1.continuous.comp continuous_snd)
          (p.continuous.comp
            (((continuous_const.sub continuous_subtype_val).subtype_mk _).comp continuous_snd))
          (fun _ => by dsimp only; rw [p.target, γ.2.1])
          (fun _ => by dsimp only; rw [γ.2.2, unitInterval.symm_zero, p.target])
        exact h.comp ((continuous_const : Continuous fun _ : unitInterval => ()).prod_mk continuous_id)⟩,
      by
        constructor
        · change seg3 (fun u => p u) (fun u => γ.1 u) (fun u => p (unitInterval.symm u)) 0 = y₀
          rw [seg3_zero, p.source]
        · change seg3 (fun u => p u) (fun u => γ.1 u) (fun u => p (unitInterval.symm u)) 1 = y₀
          rw [seg3_one, unitInterval.symm_one, p.source]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_seg3
      (f₁ := fun q : BasedLoop Y y₁ × unitInterval => p q.2)
      (f₂ := fun q : BasedLoop Y y₁ × unitInterval => q.1.1 q.2)
      (f₃ := fun q : BasedLoop Y y₁ × unitInterval => p (unitInterval.symm q.2))
      (p.continuous.comp continuous_snd)
      (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd))
      (p.continuous.comp
        (((continuous_const.sub continuous_subtype_val).subtype_mk _).comp continuous_snd))
      (fun γ => by dsimp only; rw [p.target, γ.2.1])
      (fun γ => by dsimp only; rw [γ.2.2, unitInterval.symm_zero, p.target])

/-- Conjugating a loop by a path `p : Path y₀ y₁` induces a map on `Σ Ω` homotopic to `evalLoop`. -/
theorem evalLoop_comp_suspMap_loopConj_homotopic {Y : Type} [TopologicalSpace Y] {y₀ y₁ : Y}
    (p : Path y₀ y₁) :
    ContinuousMap.Homotopic ((evalLoop Y y₀).comp (suspMap (loopConj p))) (evalLoop Y y₁) := by
  let midMap : C(Suspension (BasedLoop Y y₁), Y) :=
    ⟨Quot.lift
      (fun q : BasedLoop Y y₁ × unitInterval => q.1.1 (clamp01 (3 * (q.2 : ℝ) - 1)))
      (by
        intro a b hab
        cases hab with
        | zero γ₁ γ₂ =>
          have h0 : clamp01 (3 * ((0 : unitInterval) : ℝ) - 1) = 0 := by
            apply Subtype.ext; simp [clamp01]
          change γ₁.1 _ = γ₂.1 _
          rw [h0, γ₁.2.1, γ₂.2.1]
        | one γ₁ γ₂ =>
          have h1 : clamp01 (3 * ((1 : unitInterval) : ℝ) - 1) = 1 := by
            apply Subtype.ext; simp [clamp01]; norm_num
          change γ₁.1 _ = γ₂.1 _
          rw [h1, γ₁.2.2, γ₂.2.2]),
      continuous_quot_lift _
        (ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp continuous_fst).prod_mk
            (continuous_clamp01.comp
              ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
                continuous_const))))⟩
  have hraw1 : Continuous (fun q : (unitInterval × BasedLoop Y y₁) × unitInterval =>
      seg3
        (fun u => p (clamp01 ((q.1.1 : ℝ) + (1 - (q.1.1 : ℝ)) * (u : ℝ))))
        (fun u => q.1.2.1 u)
        (fun u => p (clamp01 ((q.1.1 : ℝ) + (1 - (q.1.1 : ℝ)) * (1 - (u : ℝ)))))
        q.2) := by
    have hlam : Continuous (fun q : (unitInterval × BasedLoop Y y₁) × unitInterval =>
        (q.1.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have hu : Continuous (fun q : (unitInterval × BasedLoop Y y₁) × unitInterval => (q.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact continuous_seg3
      (p.continuous.comp (continuous_clamp01.comp
        (hlam.add ((continuous_const.sub hlam).mul hu))))
      (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk continuous_snd))
      (p.continuous.comp (continuous_clamp01.comp
        (hlam.add ((continuous_const.sub hlam).mul (continuous_const.sub hu)))))
      (fun ⟨lam, γ⟩ => by
        dsimp only [Function.comp_apply]
        have hc : clamp01 ((lam : ℝ) + (1 - (lam : ℝ)) * ((1 : unitInterval) : ℝ)) = 1 := by
          apply Subtype.ext; simp [clamp01]
        rw [hc, p.target, γ.2.1])
      (fun ⟨lam, γ⟩ => by
        dsimp only [Function.comp_apply]
        have hc : clamp01 ((lam : ℝ) + (1 - (lam : ℝ)) * (1 - ((0 : unitInterval) : ℝ))) = 1 := by
          apply Subtype.ext; simp [clamp01]
        rw [hc, p.target, γ.2.2])
  let H1 : ContinuousMap.Homotopy ((evalLoop Y y₀).comp (suspMap (loopConj p))) midMap :=
    { toFun := fun q =>
        Quot.lift
          (fun r : BasedLoop Y y₁ × unitInterval =>
            seg3
              (fun u => p (clamp01 ((q.1 : ℝ) + (1 - (q.1 : ℝ)) * (u : ℝ))))
              (fun u => r.1.1 u)
              (fun u => p (clamp01 ((q.1 : ℝ) + (1 - (q.1 : ℝ)) * (1 - (u : ℝ)))))
              r.2)
          (by
            intro a b hab
            cases hab with
            | zero γ₁ γ₂ =>
              change seg3 _ _ _ 0 = seg3 _ _ _ 0
              rw [seg3_zero, seg3_zero]
            | one γ₁ γ₂ =>
              change seg3 _ _ _ 1 = seg3 _ _ _ 1
              rw [seg3_one, seg3_one])
          q.2
      continuous_toFun := by
        have hswap : Continuous (fun q : Suspension (BasedLoop Y y₁) × unitInterval =>
            Quot.lift
              (fun r : BasedLoop Y y₁ × unitInterval =>
                seg3
                  (fun u => p (clamp01 ((q.2 : ℝ) + (1 - (q.2 : ℝ)) * (u : ℝ))))
                  (fun u => r.1.1 u)
                  (fun u => p (clamp01 ((q.2 : ℝ) + (1 - (q.2 : ℝ)) * (1 - (u : ℝ)))))
                  r.2)
              (by
                intro a b hab
                cases hab with
                | zero γ₁ γ₂ =>
                  change seg3 _ _ _ 0 = seg3 _ _ _ 0
                  rw [seg3_zero, seg3_zero]
                | one γ₁ γ₂ =>
                  change seg3 _ _ _ 1 = seg3 _ _ _ 1
                  rw [seg3_one, seg3_one])
              q.1) := by
          apply SqUniqueEMExist.Susp.continuous_of_quot_prod_id
          exact hraw1.comp
            ((continuous_snd.prod_mk (continuous_fst.comp continuous_fst)).prod_mk
              (continuous_snd.comp continuous_fst))
        exact hswap.comp continuous_swap
      map_zero_left := fun z => by
        refine Quot.inductionOn z fun ⟨γ, t⟩ => ?_
        dsimp only [ContinuousMap.comp_apply, evalLoop, suspMap, loopConj, ContinuousMap.coe_mk]
        change seg3 _ _ _ t = seg3 _ _ _ t
        congr 1
        · funext u; congr 1; apply Subtype.ext; simp [clamp01, u.2.1, u.2.2]
        · funext u; congr 1; apply Subtype.ext
          change max 0 (min 1 (((0 : unitInterval) : ℝ) + (1 - ((0 : unitInterval) : ℝ)) * (1 - (u : ℝ)))) =
            1 - (u : ℝ)
          have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
          rw [h0]; simp only [sub_zero, zero_add, one_mul]
          rw [min_eq_right (by linarith [u.2.1]), max_eq_right (by linarith [u.2.2])]
      map_one_left := fun z => by
        refine Quot.inductionOn z fun ⟨γ, t⟩ => ?_
        dsimp only [midMap, ContinuousMap.coe_mk]
        unfold seg3
        split_ifs with h1 h2
        · dsimp only
          have hc : ∀ r : ℝ, clamp01 (((1 : unitInterval) : ℝ) + (1 - ((1 : unitInterval) : ℝ)) * r) = 1 :=
            fun r => by apply Subtype.ext; simp [clamp01]
          have h0 : clamp01 (3 * (t : ℝ) - 1) = 0 :=
            clamp01_eq_zero_of_le (by linarith)
          rw [hc, p.target, h0, γ.2.1]
        · rfl
        · dsimp only
          have hc : ∀ r : ℝ, clamp01 (((1 : unitInterval) : ℝ) + (1 - ((1 : unitInterval) : ℝ)) * r) = 1 :=
            fun r => by apply Subtype.ext; simp [clamp01]
          have h1' : clamp01 (3 * (t : ℝ) - 1) = 1 :=
            clamp01_eq_one_of_ge (by linarith)
          rw [hc, p.target, h1', γ.2.2] }
  let H2 : ContinuousMap.Homotopy midMap (evalLoop Y y₁) :=
    { toFun := fun q =>
        Quot.lift
          (fun r : BasedLoop Y y₁ × unitInterval =>
            r.1.1 (clamp01 ((1 - (q.1 : ℝ)) * (3 * (r.2 : ℝ) - 1) + (q.1 : ℝ) * (r.2 : ℝ))))
          (by
            intro a b hab
            cases hab with
            | zero γ₁ γ₂ =>
              have h0 : clamp01 ((1 - (q.1 : ℝ)) * (3 * ((0 : unitInterval) : ℝ) - 1) +
                  (q.1 : ℝ) * ((0 : unitInterval) : ℝ)) = 0 :=
                clamp01_eq_zero_of_le (by
                  have : ((0 : unitInterval) : ℝ) = 0 := rfl
                  rw [this]; linarith [q.1.2.2])
              change γ₁.1 _ = γ₂.1 _
              rw [h0, γ₁.2.1, γ₂.2.1]
            | one γ₁ γ₂ =>
              have h1 : clamp01 ((1 - (q.1 : ℝ)) * (3 * ((1 : unitInterval) : ℝ) - 1) +
                  (q.1 : ℝ) * ((1 : unitInterval) : ℝ)) = 1 :=
                clamp01_eq_one_of_ge (by
                  have : ((1 : unitInterval) : ℝ) = 1 := rfl
                  rw [this]; linarith [q.1.2.2])
              change γ₁.1 _ = γ₂.1 _
              rw [h1, γ₁.2.2, γ₂.2.2])
          q.2
      continuous_toFun := by
        have hswap : Continuous (fun q : Suspension (BasedLoop Y y₁) × unitInterval =>
            Quot.lift
              (fun r : BasedLoop Y y₁ × unitInterval =>
                r.1.1 (clamp01 ((1 - (q.2 : ℝ)) * (3 * (r.2 : ℝ) - 1) + (q.2 : ℝ) * (r.2 : ℝ))))
              (by
                intro a b hab
                cases hab with
                | zero γ₁ γ₂ =>
                  have h0 : clamp01 ((1 - (q.2 : ℝ)) * (3 * ((0 : unitInterval) : ℝ) - 1) +
                      (q.2 : ℝ) * ((0 : unitInterval) : ℝ)) = 0 :=
                    clamp01_eq_zero_of_le (by
                      have : ((0 : unitInterval) : ℝ) = 0 := rfl
                      rw [this]; linarith [q.2.2.2])
                  change γ₁.1 _ = γ₂.1 _
                  rw [h0, γ₁.2.1, γ₂.2.1]
                | one γ₁ γ₂ =>
                  have h1 : clamp01 ((1 - (q.2 : ℝ)) * (3 * ((1 : unitInterval) : ℝ) - 1) +
                      (q.2 : ℝ) * ((1 : unitInterval) : ℝ)) = 1 :=
                    clamp01_eq_one_of_ge (by
                      have : ((1 : unitInterval) : ℝ) = 1 := rfl
                      rw [this]; linarith [q.2.2.2])
                  change γ₁.1 _ = γ₂.1 _
                  rw [h1, γ₁.2.2, γ₂.2.2])
              q.1) := by
          apply SqUniqueEMExist.Susp.continuous_of_quot_prod_id
          have hlam : Continuous (fun q : (BasedLoop Y y₁ × unitInterval) × unitInterval =>
              (q.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
          have ht : Continuous (fun q : (BasedLoop Y y₁ × unitInterval) × unitInterval =>
              (q.1.2 : ℝ)) := continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
          exact ContinuousEval.continuous_eval.comp
            ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prod_mk
              (continuous_clamp01.comp
                (((continuous_const.sub hlam).mul
                  ((continuous_const.mul ht).sub continuous_const)).add (hlam.mul ht))))
        exact hswap.comp continuous_swap
      map_zero_left := fun z => by
        refine Quot.inductionOn z fun ⟨γ, t⟩ => ?_
        dsimp only [midMap, ContinuousMap.coe_mk]
        congr 1; apply Subtype.ext; simp [clamp01]
      map_one_left := fun z => by
        refine Quot.inductionOn z fun ⟨γ, t⟩ => ?_
        dsimp only [evalLoop, ContinuousMap.coe_mk]
        congr 1; apply Subtype.ext
        change max 0 (min 1 ((1 - ((1 : unitInterval) : ℝ)) * (3 * (t : ℝ) - 1) +
          ((1 : unitInterval) : ℝ) * (t : ℝ))) = (t : ℝ)
        have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
        rw [h1]; simp only [sub_self, zero_mul, one_mul, zero_add]
        rw [min_eq_right t.2.2, max_eq_right t.2.1] }
  exact ⟨H1.trans H2⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.LoopConj
