import Mathlib.Topology.CompactOpen
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Homotopy.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Map.Adem

/-!
# Universal Postnikov map `E_{Ψ,14} → E_{d₂,20}` (`M10M_SQFAM_COSET_BASE_K3_PSI_L431_STABLE_MAP`)

Proves `Lemma431StableMap` (Adams 1960, §4.3 Lemma 4.3.1).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Map.Basic

open CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Homotopy.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Map.Adem

private lemma cohom_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) (q : ℕ) : cohomologyMap f q = cohomologyMap g q :=
  HopfInvariantOne.Impl.Cohomology.Main.homotopy_invariance (Classical.choice h) q

private lemma continuous_symmI : Continuous unitInterval.symm :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _

private lemma cohomologyCast_act {S : SteenrodSquareOperations} (α : SteenrodAction S)
    {X : Type} [TopologicalSpace X] {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (a : ↥(steenrodDegreePiece d₁)) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (x : SingCohomology X m₁) :
    α.act d₂ ⟨a.1, hd ▸ a.2⟩ m₂ (cohomologyCast hm x) =
      cohomologyCast (by omega : m₁ + d₁ = m₂ + d₂) (α.act d₁ a m₁ x) := by
  subst hd; subst hm; rfl

section FiberMap

variable {BU KU BV KV : Type} [TopologicalSpace BU] [TopologicalSpace KU]
  [TopologicalSpace BV] [TopologicalSpace KV]

private noncomputable def fiberConjPath
    (kU : C(BU, KU)) (x₀ : BU) (kV : C(BV, KV))
    (gBase : C(BU, BV)) (hFiber : C(KU, KV))
    (H : ContinuousMap.Homotopy (hFiber.comp kU) (kV.comp gBase))
    (q : C(unitInterval, BV)) (hq0 : q 0 = gBase x₀) : C(unitInterval, KV) :=
  concat2 ⟨fun t => H (t, x₀), H.continuous.comp (continuous_id.prod_mk continuous_const)⟩
    (kV.comp q) (by
      change H (1, x₀) = kV (q 0)
      rw [H.apply_one, hq0]; rfl)

private lemma fiberConjPath_zero
    (kU : C(BU, KU)) (x₀ : BU) (kV : C(BV, KV))
    (gBase : C(BU, BV)) (hFiber : C(KU, KV))
    (H : ContinuousMap.Homotopy (hFiber.comp kU) (kV.comp gBase))
    (q : C(unitInterval, BV)) (hq0 : q 0 = gBase x₀) :
    fiberConjPath kU x₀ kV gBase hFiber H q hq0 0 = hFiber (kU x₀) := by
  unfold fiberConjPath
  rw [concat2_zero]; exact H.apply_zero x₀

private lemma fiberConjPath_one
    (kU : C(BU, KU)) (x₀ : BU) (kV : C(BV, KV)) (y₀ : BV)
    (gBase : C(BU, BV)) (hFiber : C(KU, KV))
    (H : ContinuousMap.Homotopy (hFiber.comp kU) (kV.comp gBase))
    (q : C(unitInterval, BV)) (hq0 : q 0 = gBase x₀) (hq1 : q 1 = y₀) :
    fiberConjPath kU x₀ kV gBase hFiber H q hq0 1 = kV y₀ := by
  unfold fiberConjPath
  rw [concat2_one]; exact congrArg kV hq1

private noncomputable def fiberInducedMap
    (kU : C(BU, KU)) (x₀ : BU) (kV : C(BV, KV)) (y₀ : BV)
    (gBase : C(BU, BV)) (hFiber : C(KU, KV))
    (H : ContinuousMap.Homotopy (hFiber.comp kU) (kV.comp gBase))
    (q : C(unitInterval, BV)) (hq0 : q 0 = gBase x₀) (hq1 : q 1 = y₀) :
    C(HomotopyFiber kU (kU x₀), HomotopyFiber kV (kV y₀)) :=
  let α := fiberConjPath kU x₀ kV gBase hFiber H q hq0
  let hα0 := fiberConjPath_zero kU x₀ kV gBase hFiber H q hq0
  let hα1 := fiberConjPath_one kU x₀ kV y₀ gBase hFiber H q hq0 hq1
  { toFun := fun p =>
      ⟨(gBase p.1.1,
        concat2 (concat2 (revPath α) (hFiber.comp p.1.2) (by
          change α (unitInterval.symm 1) = hFiber (p.1.2 0)
          rw [unitInterval.symm_one, hα0, p.2.1]))
        ⟨fun t => H (t, p.1.1), H.continuous.comp (continuous_id.prod_mk continuous_const)⟩
        (by
          rw [concat2_one]
          change hFiber (p.1.2 1) = H (0, p.1.1)
          rw [p.2.2, H.apply_zero]; rfl)),
      ⟨by rw [concat2_zero, concat2_zero]; change α (unitInterval.symm 0) = kV y₀; rw [unitInterval.symm_zero, hα1],
       by rw [concat2_one]; exact H.apply_one p.1.1⟩⟩
    continuous_toFun := by
      have hpath : Continuous (fun p : HomotopyFiber kU (kU x₀) × unitInterval =>
          (if (p.2 : ℝ) ≤ 1 / 2 then
            (if (clampI (2 * (p.2 : ℝ)) : ℝ) ≤ 1 / 2 then
              α (unitInterval.symm (clampI (2 * (clampI (2 * (p.2 : ℝ)) : ℝ))))
            else
              hFiber (p.1.1.2 (clampI (2 * (clampI (2 * (p.2 : ℝ)) : ℝ) - 1))))
          else
            H (clampI (2 * (p.2 : ℝ) - 1), p.1.1.1))) := by
        apply Continuous.if_le
        · apply Continuous.if_le
          · exact α.continuous.comp (continuous_symmI.comp (continuous_clampI.comp
              (continuous_const.mul (continuous_subtype_val.comp (continuous_clampI.comp
                (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))))))
          · exact hFiber.continuous.comp (ContinuousEval.continuous_eval.comp
              ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prod_mk
                (continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp
                  (continuous_clampI.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))).sub
                  continuous_const))))
          · exact continuous_subtype_val.comp (continuous_clampI.comp
              (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
          · exact continuous_const
          · intro p hp
            have h1 : clampI (2 * (clampI (2 * (p.2 : ℝ)) : ℝ)) = 1 := by
              rw [hp]; exact clampI_of_one_le (by norm_num)
            have h0 : clampI (2 * (clampI (2 * (p.2 : ℝ)) : ℝ) - 1) = 0 := by
              rw [hp]; exact clampI_of_le_zero (by norm_num)
            rw [h1, h0, unitInterval.symm_one, hα0, p.1.2.1]
        · exact H.continuous.comp
            ((continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
              continuous_const)).prod_mk (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))
        · exact continuous_subtype_val.comp continuous_snd
        · exact continuous_const
        · intro p hp
          have ho : ((1 : unitInterval) : ℝ) = 1 := rfl
          have h1 : clampI (2 * (p.2 : ℝ)) = 1 := by rw [hp]; exact clampI_of_one_le (by norm_num)
          have h0 : clampI (2 * (p.2 : ℝ) - 1) = 0 := by rw [hp]; exact clampI_of_le_zero (by norm_num)
          rw [h1, h0, ho, if_neg (by norm_num : ¬((1 : ℝ) ≤ 1 / 2))]
          have h1' : clampI (2 * (1 : ℝ) - 1) = 1 := clampI_of_one_le (by norm_num)
          rw [h1', p.1.2.2, H.apply_zero]; rfl
      refine ((gBase.continuous.comp (continuous_fst.comp continuous_subtype_val)).prod_mk
        (ContinuousMap.curry ⟨_, hpath⟩).continuous).subtype_mk _ }

private noncomputable def fiberLoopInducedMap
    (kU : C(BU, KU)) (x₀ : BU) (kV : C(BV, KV)) (y₀ : BV)
    (gBase : C(BU, BV)) (hFiber : C(KU, KV))
    (H : ContinuousMap.Homotopy (hFiber.comp kU) (kV.comp gBase))
    (q : C(unitInterval, BV)) (hq0 : q 0 = gBase x₀) (hq1 : q 1 = y₀) :
    C(HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace KU (kU x₀), HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace KV (kV y₀)) :=
  let α := fiberConjPath kU x₀ kV gBase hFiber H q hq0
  let hα0 := fiberConjPath_zero kU x₀ kV gBase hFiber H q hq0
  let hα1 := fiberConjPath_one kU x₀ kV y₀ gBase hFiber H q hq0 hq1
  { toFun := fun γ =>
      ⟨concat2 (concat2 (revPath α) (hFiber.comp γ.1) (by
          change α (unitInterval.symm 1) = hFiber (γ.1 0)
          rw [unitInterval.symm_one, hα0, γ.2.1])) α (by
          rw [concat2_one]; exact (congrArg hFiber γ.2.2).trans hα0.symm),
      ⟨by rw [concat2_zero, concat2_zero]; change α (unitInterval.symm 0) = kV y₀; rw [unitInterval.symm_zero, hα1],
       by rw [concat2_one]; exact hα1⟩⟩
    continuous_toFun := by
      have hpath : Continuous (fun p : HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace KU (kU x₀) × unitInterval =>
          (if (p.2 : ℝ) ≤ 1 / 2 then
            (if (clampI (2 * (p.2 : ℝ)) : ℝ) ≤ 1 / 2 then
              α (unitInterval.symm (clampI (2 * (clampI (2 * (p.2 : ℝ)) : ℝ))))
            else
              hFiber (p.1.1 (clampI (2 * (clampI (2 * (p.2 : ℝ)) : ℝ) - 1))))
          else
            α (clampI (2 * (p.2 : ℝ) - 1)))) := by
        apply Continuous.if_le
        · apply Continuous.if_le
          · exact α.continuous.comp (continuous_symmI.comp (continuous_clampI.comp
              (continuous_const.mul (continuous_subtype_val.comp (continuous_clampI.comp
                (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))))))
          · exact hFiber.continuous.comp (ContinuousEval.continuous_eval.comp
              ((continuous_subtype_val.comp continuous_fst).prod_mk
                (continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp
                  (continuous_clampI.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))).sub
                  continuous_const))))
          · exact continuous_subtype_val.comp (continuous_clampI.comp
              (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
          · exact continuous_const
          · intro p hp
            have h1 : clampI (2 * (clampI (2 * (p.2 : ℝ)) : ℝ)) = 1 := by
              rw [hp]; exact clampI_of_one_le (by norm_num)
            have h0 : clampI (2 * (clampI (2 * (p.2 : ℝ)) : ℝ) - 1) = 0 := by
              rw [hp]; exact clampI_of_le_zero (by norm_num)
            rw [h1, h0, unitInterval.symm_one, hα0, p.1.2.1]
        · exact α.continuous.comp (continuous_clampI.comp
            ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const))
        · exact continuous_subtype_val.comp continuous_snd
        · exact continuous_const
        · intro p hp
          have ho : ((1 : unitInterval) : ℝ) = 1 := rfl
          have h1 : clampI (2 * (p.2 : ℝ)) = 1 := by rw [hp]; exact clampI_of_one_le (by norm_num)
          have h0 : clampI (2 * (p.2 : ℝ) - 1) = 0 := by rw [hp]; exact clampI_of_le_zero (by norm_num)
          rw [h1, h0, ho, if_neg (by norm_num : ¬((1 : ℝ) ≤ 1 / 2))]
          have h1' : clampI (2 * (1 : ℝ) - 1) = 1 := clampI_of_one_le (by norm_num)
          rw [h1', p.1.2.2, hα0]
      exact (ContinuousMap.curry ⟨_, hpath⟩).continuous.subtype_mk _ }

/-- Slide the basepoint along a path `q : Path (gBase x₀) y₀` in `HomotopyFiber kV (kV y₀)`:
`f ∘ incl_U` is homotopic to `incl_V ∘ fLoop`. -/
private lemma fiber_incl_homotopic
    (kU : C(BU, KU)) (x₀ : BU) (kV : C(BV, KV)) (y₀ : BV)
    (gBase : C(BU, BV)) (hFiber : C(KU, KV))
    (H : ContinuousMap.Homotopy (hFiber.comp kU) (kV.comp gBase))
    (q : C(unitInterval, BV)) (hq0 : q 0 = gBase x₀) (hq1 : q 1 = y₀) :
    ContinuousMap.Homotopic
      ((fiberInducedMap kU x₀ kV y₀ gBase hFiber H q hq0 hq1).comp (homotopyFiberIncl kU x₀))
      ((homotopyFiberIncl kV y₀).comp (fiberLoopInducedMap kU x₀ kV y₀ gBase hFiber H q hq0 hq1)) := by
  let α := fiberConjPath kU x₀ kV gBase hFiber H q hq0
  have hα0 : α 0 = hFiber (kU x₀) := fiberConjPath_zero kU x₀ kV gBase hFiber H q hq0
  have hα1 : α 1 = kV y₀ := fiberConjPath_one kU x₀ kV y₀ gBase hFiber H q hq0 hq1
  have hz : ((0 : unitInterval) : ℝ) = 0 := rfl
  have ho : ((1 : unitInterval) : ℝ) = 1 := rfl
  have hpath : Continuous (fun p : (unitInterval × HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace KU (kU x₀)) × unitInterval =>
      let s := p.1.1
      let γ := p.1.2
      let t := p.2
      if (t : ℝ) ≤ 1 / 2 then
        (if (clampI (2 * (t : ℝ)) : ℝ) ≤ 1 / 2 then
          α (unitInterval.symm (clampI (2 * (clampI (2 * (t : ℝ)) : ℝ))))
        else
          hFiber (γ.1 (clampI (2 * (clampI (2 * (t : ℝ)) : ℝ) - 1))))
      else
        α (clampI (((1 + (s : ℝ)) / 2) * (clampI (2 * (t : ℝ) - 1) : ℝ)))) := by
    apply Continuous.if_le
    · apply Continuous.if_le
      · exact α.continuous.comp (continuous_symmI.comp (continuous_clampI.comp
          (continuous_const.mul (continuous_subtype_val.comp (continuous_clampI.comp
            (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))))))
      · exact hFiber.continuous.comp (ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk
            (continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp
              (continuous_clampI.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))).sub
              continuous_const))))
      · exact continuous_subtype_val.comp (continuous_clampI.comp
          (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
      · exact continuous_const
      · intro p hp
        have h1 : clampI (2 * (clampI (2 * (p.2 : ℝ)) : ℝ)) = 1 := by
          rw [hp]; exact clampI_of_one_le (by norm_num)
        have h0 : clampI (2 * (clampI (2 * (p.2 : ℝ)) : ℝ) - 1) = 0 := by
          rw [hp]; exact clampI_of_le_zero (by norm_num)
        rw [h1, h0, unitInterval.symm_one, hα0, p.1.2.2.1]
    · exact α.continuous.comp (continuous_clampI.comp
        ((((continuous_const.add (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).div_const 2)).mul
          (continuous_subtype_val.comp (continuous_clampI.comp
            ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)))))
    · exact continuous_subtype_val.comp continuous_snd
    · exact continuous_const
    · intro p hp
      have h1 : clampI (2 * (p.2 : ℝ)) = 1 := by rw [hp]; exact clampI_of_one_le (by norm_num)
      have h0 : clampI (2 * (p.2 : ℝ) - 1) = 0 := by rw [hp]; exact clampI_of_le_zero (by norm_num)
      rw [h1, h0, ho, if_neg (by norm_num : ¬((1 : ℝ) ≤ 1 / 2))]
      have h1' : clampI (2 * (1 : ℝ) - 1) = 1 := clampI_of_one_le (by norm_num)
      have h0' : clampI (((1 + (p.1.1 : ℝ)) / 2) * ((0 : unitInterval) : ℝ)) = 0 :=
        clampI_of_le_zero (by simp)
      rw [h1', h0', p.1.2.2.2, hα0]
  refine ⟨{
    toFun := fun p =>
      ⟨(q p.1, ContinuousMap.curry ⟨_, hpath⟩ p),
       ⟨by
          change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = kV y₀
          rw [hz, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), clampI_of_le_zero (by norm_num),
            hz, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), clampI_of_le_zero (by norm_num),
            unitInterval.symm_zero, hα1],
        by
          change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = kV (q p.1)
          have hc1 : clampI (2 * (1 : ℝ) - 1) = 1 := clampI_of_one_le (by norm_num)
          rw [ho, if_neg (by norm_num : ¬((1 : ℝ) ≤ 1 / 2)), hc1]
          have hval : (clampI (((1 + (p.1 : ℝ)) / 2) * ((1 : unitInterval) : ℝ)) : ℝ) = (1 + (p.1 : ℝ)) / 2 := by
            have hs0 : (0 : ℝ) ≤ p.1 := p.1.2.1
            have hs1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
            change max 0 (min 1 (((1 + (p.1 : ℝ)) / 2) * 1)) = (1 + (p.1 : ℝ)) / 2
            rw [mul_one, min_eq_right (by linarith), max_eq_right (by linarith)]
          dsimp only [α, fiberConjPath, concat2, ContinuousMap.coe_mk]
          by_cases hs0 : (p.1 : ℝ) = 0
          · have hp0 : p.1 = 0 := Subtype.ext hs0
            rw [hp0, hq0]
            have hhalf : (clampI (((1 + ((0 : unitInterval) : ℝ)) / 2) * ((1 : unitInterval) : ℝ)) : ℝ) = 1 / 2 := by
              rw [hz, ho]; change max 0 (min 1 (((1 + 0) / 2) * 1)) = 1 / 2; norm_num
            rw [if_pos (by rw [hhalf])]
            have h1 : clampI (2 * (clampI (((1 + ((0 : unitInterval) : ℝ)) / 2) * ((1 : unitInterval) : ℝ)) : ℝ)) = 1 := by
              rw [hhalf]; exact clampI_of_one_le (by norm_num)
            rw [h1]; exact H.apply_one x₀
          · have hgt : ¬((clampI (((1 + (p.1 : ℝ)) / 2) * ((1 : unitInterval) : ℝ)) : ℝ) ≤ 1 / 2) := by
              rw [hval]; have hs_pos : (0 : ℝ) < p.1 := lt_of_le_of_ne p.1.2.1 (Ne.symm hs0); linarith
            rw [if_neg hgt]
            change kV (q (clampI (2 * (clampI (((1 + (p.1 : ℝ)) / 2) * ((1 : unitInterval) : ℝ)) : ℝ) - 1))) = kV (q p.1)
            congr 2; apply Subtype.ext
            rw [hval]
            have hs := p.1.2
            change max 0 (min 1 (2 * ((1 + (p.1 : ℝ)) / 2) - 1)) = (p.1 : ℝ)
            have heq : 2 * ((1 + (p.1 : ℝ)) / 2) - 1 = (p.1 : ℝ) := by ring
            rw [heq, min_eq_right hs.2, max_eq_right hs.1]⟩⟩
    continuous_toFun :=
      ((q.continuous.comp continuous_fst).prod_mk (ContinuousMap.curry ⟨_, hpath⟩).continuous).subtype_mk _
    map_zero_left := fun γ => by
      apply Subtype.ext; apply Prod.ext
      · exact hq0
      · ext t
        change (if (t : ℝ) ≤ 1 / 2 then _ else _) = (if (t : ℝ) ≤ 1 / 2 then _ else _)
        by_cases ht : (t : ℝ) ≤ 1 / 2
        · rw [if_pos ht, if_pos ht]; rfl
        · rw [if_neg ht, if_neg ht]
          have hc0 : (0 : ℝ) ≤ clampI (2 * (t : ℝ) - 1) := (clampI (2 * (t : ℝ) - 1)).2.1
          have hc1 : (clampI (2 * (t : ℝ) - 1) : ℝ) ≤ 1 := (clampI (2 * (t : ℝ) - 1)).2.2
          have hval : (clampI (((1 + ((0 : unitInterval) : ℝ)) / 2) * (clampI (2 * (t : ℝ) - 1) : ℝ)) : ℝ) =
              (clampI (2 * (t : ℝ) - 1) : ℝ) / 2 := by
            change max 0 (min 1 (((1 + 0) / 2) * (clampI (2 * (t : ℝ) - 1) : ℝ))) = _
            rw [add_zero, min_eq_right (by linarith), max_eq_right (by linarith)]; ring
          dsimp only [α, fiberConjPath, concat2, ContinuousMap.coe_mk]
          rw [if_pos (by rw [hval]; linarith)]
          congr 1; apply Prod.ext
          · apply Subtype.ext
            rw [hval]
            change max 0 (min 1 (2 * ((clampI (2 * (t : ℝ) - 1) : ℝ) / 2))) = (clampI (2 * (t : ℝ) - 1) : ℝ)
            have heq : 2 * ((clampI (2 * (t : ℝ) - 1) : ℝ) / 2) = (clampI (2 * (t : ℝ) - 1) : ℝ) := by ring
            rw [heq, min_eq_right hc1, max_eq_right hc0]
          · rfl
    map_one_left := fun γ => by
      apply Subtype.ext; apply Prod.ext
      · exact hq1
      · ext t
        change (if (t : ℝ) ≤ 1 / 2 then _ else _) = (if (t : ℝ) ≤ 1 / 2 then _ else _)
        by_cases ht : (t : ℝ) ≤ 1 / 2
        · rw [if_pos ht, if_pos ht]; rfl
        · rw [if_neg ht, if_neg ht]
          congr 1; apply Subtype.ext
          have hc := (clampI (2 * (t : ℝ) - 1)).2
          change max 0 (min 1 (((1 + 1) / 2) * (clampI (2 * (t : ℝ) - 1) : ℝ))) = _
          have heq : ((1 + (1 : ℝ)) / 2) * (clampI (2 * (t : ℝ) - 1) : ℝ) = (clampI (2 * (t : ℝ) - 1) : ℝ) := by ring
          rw [heq, min_eq_right hc.2, max_eq_right hc.1]
  }⟩

end FiberMap

private lemma mul_mem_piece {a b : SteenrodAlgebra} {p q r : ℕ}
    (ha : a ∈ steenrodDegreePiece p) (hb : b ∈ steenrodDegreePiece q) (h : p + q = r) :
    a * b ∈ steenrodDegreePiece r :=
  h ▸ steenrodDegreePiece_mul_mem ha hb

set_option maxHeartbeats 800000 in
/-- Proof of `Lemma431StableMap` (Adams 1960, §4.3 Lemma 4.3.1). -/
theorem lemma431StableMap : Lemma431StableMap := by
  intro S α σ hS hα hσ ι d₂ u₂ ψ
  dsimp only
  set U := ψ.univ 14 (by omega)
  set V := u₂.univ 20 (by omega)
  have hJ : d₂.J = 2 := d₂.hJk
  have hN : d₂.N = 5 := by rw [d₂.hNk]; norm_num
  -- Step 1: base map gBase : emSpace 14 → emSpace 20 realizing Sq^4 Sq^2 ι_14
  obtain ⟨gBase, hgBase⟩ :=
    exists_emMap_realizing ι 14 20 (by omega) (S.sq 4 16 (S.sq 2 14 (ι.ι 14)))
  -- Step 2: coordinate maps and H-space additions for hFiber : B_U → B_V
  obtain ⟨add22, hadd22⟩ := emSpaceHAddExists ι 22 (by omega)
  obtain ⟨add24, hadd24⟩ := emSpaceHAddExists ι 24 (by omega)
  obtain ⟨h0_1, hh0_1⟩ := exists_emMap_realizing ι 17 21 (by omega) (S.sq 4 17 (ι.ι 17))
  obtain ⟨h1_0, hh1_0⟩ := exists_emMap_realizing ι 15 22 (by omega) (S.sq 7 15 (ι.ι 15))
  obtain ⟨h1_1, hh1_1⟩ := exists_emMap_realizing ι 17 22 (by omega) (S.sq 5 17 (ι.ι 17))
  obtain ⟨h1_2, hh1_2⟩ := exists_emMap_realizing ι 18 22 (by omega) (S.sq 4 18 (ι.ι 18))
  obtain ⟨h2_0, hh2_0⟩ := exists_emMap_realizing ι 15 24 (by omega) (S.sq 6 18 (S.sq 3 15 (ι.ι 15)))
  obtain ⟨h2_1, hh2_1⟩ := exists_emMap_realizing ι 17 24 (by omega) (S.sq 7 17 (ι.ι 17))
  let hC0 : C(∀ i : Fin 3, emSpace (14 + psiDeg i), emSpace 21) :=
    h0_1.comp (emPsiProdProj 14 1)
  let hC1 : C(∀ i : Fin 3, emSpace (14 + psiDeg i), emSpace 22) :=
    add22.comp ((add22.comp ((h1_0.comp (emPsiProdProj 14 0)).prodMk
      (h1_1.comp (emPsiProdProj 14 1)))).prodMk (h1_2.comp (emPsiProdProj 14 2)))
  let hC2 : C(∀ i : Fin 3, emSpace (14 + psiDeg i), emSpace 24) :=
    add24.comp ((h2_0.comp (emPsiProdProj 14 0)).prodMk (h2_1.comp (emPsiProdProj 14 1)))
  let hCoord : ∀ r : Fin (d₂.J + 1), C(∀ i : Fin 3, emSpace (14 + psiDeg i), emSpace (20 + 2 ^ r.1)) :=
    fun r =>
      if h0 : r.1 = 0 then (show 21 = 20 + 2 ^ r.1 by rw [h0]; rfl) ▸ hC0
      else if h1 : r.1 = 1 then (show 22 = 20 + 2 ^ r.1 by rw [h1]; rfl) ▸ hC1
      else (show 24 = 20 + 2 ^ r.1 by have h2 : r.1 = 2 := by { omega }; rw [h2]; rfl) ▸ hC2
  let hFiber : C(∀ i : Fin 3, emSpace (14 + psiDeg i),
      ∀ r : Fin (d₂.J + 1), emSpace (20 + 2 ^ r.1)) :=
    ⟨fun y r => hCoord r y, continuous_pi fun r => (hCoord r).continuous⟩
  have hhCoord0 : hCoord ⟨0, by omega⟩ = hC0 := by simp [hCoord]
  have hhCoord1 : hCoord ⟨1, by omega⟩ = hC1 := by simp [hCoord]
  have hhCoord2 : hCoord ⟨2, by omega⟩ = hC2 := by simp [hCoord]
  -- Pullback formulas for hC0, hC1, hC2 on any map into B_U
  have hhC0_pull : ∀ {Z : Type} [TopologicalSpace Z]
      (m : C(Z, ∀ i : Fin 3, emSpace (14 + psiDeg i))),
      cohomologyMap (hC0.comp m) 21 (ι.ι 21) =
        S.sq 4 17 (cohomologyMap ((emPsiProdProj 14 1).comp m) 17 (ι.ι 17)) := fun m => by
    have ha : hC0.comp m = h0_1.comp ((emPsiProdProj 14 1).comp m) := rfl
    rw [ha, cohomologyMap_comp, LinearMap.comp_apply, hh0_1, hS.natural]; rfl
  have hhC1_pull : ∀ {Z : Type} [TopologicalSpace Z]
      (m : C(Z, ∀ i : Fin 3, emSpace (14 + psiDeg i))),
      cohomologyMap (hC1.comp m) 22 (ι.ι 22) =
        S.sq 7 15 (cohomologyMap ((emPsiProdProj 14 0).comp m) 15 (ι.ι 15)) +
        S.sq 5 17 (cohomologyMap ((emPsiProdProj 14 1).comp m) 17 (ι.ι 17)) +
        S.sq 4 18 (cohomologyMap ((emPsiProdProj 14 2).comp m) 18 (ι.ι 18)) := by
    intro Z _ m
    have hadd_comp : ∀ (p q : C(Z, emSpace 22)),
        cohomologyMap (add22.comp (p.prodMk q)) 22 (ι.ι 22) =
          cohomologyMap p 22 (ι.ι 22) + cohomologyMap q 22 (ι.ι 22) := fun p q => by
      rw [cohomologyMap_comp, LinearMap.comp_apply, hadd22, map_add,
        ← LinearMap.comp_apply, ← cohomologyMap_comp, ← LinearMap.comp_apply, ← cohomologyMap_comp]
      rfl
    have hcp : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
        (g : C(A, B)) (k : C(Z, A)) (q : ℕ) (x : SingCohomology B q),
        cohomologyMap (g.comp k) q x = cohomologyMap k q (cohomologyMap g q x) :=
      fun g k q x => by rw [cohomologyMap_comp]; rfl
    have ha : hC1.comp m = add22.comp
        ((add22.comp ((h1_0.comp ((emPsiProdProj 14 0).comp m)).prodMk
          (h1_1.comp ((emPsiProdProj 14 1).comp m)))).prodMk
          (h1_2.comp ((emPsiProdProj 14 2).comp m))) := rfl
    rw [ha, hadd_comp, hadd_comp,
      hcp h1_0, hh1_0, hcp h1_1, hh1_1, hcp h1_2, hh1_2,
      hS.natural, hS.natural, hS.natural]; rfl
  have hhC2_pull : ∀ {Z : Type} [TopologicalSpace Z]
      (m : C(Z, ∀ i : Fin 3, emSpace (14 + psiDeg i))),
      cohomologyMap (hC2.comp m) 24 (ι.ι 24) =
        S.sq 6 18 (S.sq 3 15 (cohomologyMap ((emPsiProdProj 14 0).comp m) 15 (ι.ι 15))) +
        S.sq 7 17 (cohomologyMap ((emPsiProdProj 14 1).comp m) 17 (ι.ι 17)) := by
    intro Z _ m
    have hadd_comp : ∀ (p q : C(Z, emSpace 24)),
        cohomologyMap (add24.comp (p.prodMk q)) 24 (ι.ι 24) =
          cohomologyMap p 24 (ι.ι 24) + cohomologyMap q 24 (ι.ι 24) := fun p q => by
      rw [cohomologyMap_comp, LinearMap.comp_apply, hadd24, map_add,
        ← LinearMap.comp_apply, ← cohomologyMap_comp, ← LinearMap.comp_apply, ← cohomologyMap_comp]
      rfl
    have hcp : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
        (g : C(A, B)) (k : C(Z, A)) (q : ℕ) (x : SingCohomology B q),
        cohomologyMap (g.comp k) q x = cohomologyMap k q (cohomologyMap g q x) :=
      fun g k q x => by rw [cohomologyMap_comp]; rfl
    have ha : hC2.comp m = add24.comp
        ((h2_0.comp ((emPsiProdProj 14 0).comp m)).prodMk
          (h2_1.comp ((emPsiProdProj 14 1).comp m))) := rfl
    rw [ha, hadd_comp,
      hcp h2_0, hh2_0, hcp h2_1, hh2_1,
      hS.natural, hS.natural, hS.natural]; rfl
  -- Step 3: coordinatewise homotopy hFiber ∘ U.kMap ≃ V.kMap ∘ gBase
  have hU0 : cohomologyMap ((emPsiProdProj 14 0).comp U.kMap) 15 (ι.ι 15) = S.sq 1 14 (ι.ι 14) := U.hkMap 0
  have hU1 : cohomologyMap ((emPsiProdProj 14 1).comp U.kMap) 17 (ι.ι 17) = S.sq 3 14 (ι.ι 14) := U.hkMap 1
  have hU2 : cohomologyMap ((emPsiProdProj 14 2).comp U.kMap) 18 (ι.ι 18) = S.sq 4 14 (ι.ι 14) := U.hkMap 2
  have hhtpyCoord : ∀ r : Fin (d₂.J + 1),
      ContinuousMap.Homotopic
        ((emProdProj 20 d₂.J r).comp (hFiber.comp U.kMap))
        ((emProdProj 20 d₂.J r).comp (V.kMap.comp gBase)) := by
    intro r
    apply emSpaceHomotopicOfCohomEq ι 14 (20 + 2 ^ r.1) (by omega)
      (Nat.le_trans (by decide : 1 ≤ 20) (Nat.le_add_right 20 _))
    have hRHS : cohomologyMap ((emProdProj 20 d₂.J r).comp (V.kMap.comp gBase)) (20 + 2 ^ r.1)
        (ι.ι (20 + 2 ^ r.1)) = S.sq (2 ^ r.1) 20 (S.sq 4 16 (S.sq 2 14 (ι.ι 14))) := by
      have ha : (emProdProj 20 d₂.J r).comp (V.kMap.comp gBase) =
          ((emProdProj 20 d₂.J r).comp V.kMap).comp gBase := rfl
      rw [ha, cohomologyMap_comp, LinearMap.comp_apply, V.hkMap r, ← hS.natural, hgBase]
    rw [hRHS]
    rcases r with ⟨rv, hrv⟩
    have hrv' : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
    rcases hrv' with rfl | rfl | rfl
    · have hc : (emProdProj 20 d₂.J ⟨0, hrv⟩).comp (hFiber.comp U.kMap) = hC0.comp U.kMap := by
        ext x; exact congrFun (congrArg DFunLike.coe hhCoord0) (U.kMap x)
      change cohomologyMap ((emProdProj 20 d₂.J ⟨0, hrv⟩).comp (hFiber.comp U.kMap)) 21 (ι.ι 21) =
        S.sq 1 20 (S.sq 4 16 (S.sq 2 14 (ι.ι 14)))
      rw [hc]
      exact (hhC0_pull U.kMap).trans (by rw [hU1, sq1_sq4_sq2 hS])
    · have hc : (emProdProj 20 d₂.J ⟨1, hrv⟩).comp (hFiber.comp U.kMap) = hC1.comp U.kMap := by
        ext x; exact congrFun (congrArg DFunLike.coe hhCoord1) (U.kMap x)
      change cohomologyMap ((emProdProj 20 d₂.J ⟨1, hrv⟩).comp (hFiber.comp U.kMap)) 22 (ι.ι 22) =
        S.sq 2 20 (S.sq 4 16 (S.sq 2 14 (ι.ι 14)))
      rw [hc]
      exact (hhC1_pull U.kMap).trans (by rw [hU0, hU1, hU2, sq2_sq4_sq2 hS])
    · have hc : (emProdProj 20 d₂.J ⟨2, hrv⟩).comp (hFiber.comp U.kMap) = hC2.comp U.kMap := by
        ext x; exact congrFun (congrArg DFunLike.coe hhCoord2) (U.kMap x)
      change cohomologyMap ((emProdProj 20 d₂.J ⟨2, hrv⟩).comp (hFiber.comp U.kMap)) 24 (ι.ι 24) =
        S.sq 4 20 (S.sq 4 16 (S.sq 2 14 (ι.ι 14)))
      rw [hc]
      exact (hhC2_pull U.kMap).trans (by rw [hU0, hU1, sq4_sq4_sq2 hS])
  let Hr : ∀ r : Fin (d₂.J + 1),
      ContinuousMap.Homotopy
        ((emProdProj 20 d₂.J r).comp (hFiber.comp U.kMap))
        ((emProdProj 20 d₂.J r).comp (V.kMap.comp gBase)) :=
    fun r => Classical.choice (hhtpyCoord r)
  let H : ContinuousMap.Homotopy (hFiber.comp U.kMap) (V.kMap.comp gBase) :=
    { toFun := fun p r => (Hr r) p
      continuous_toFun := continuous_pi fun r => (Hr r).continuous
      map_zero_left := fun x => funext fun r => (Hr r).apply_zero x
      map_one_left := fun x => funext fun r => (Hr r).apply_one x }
  -- Step 4: basepoint path q : gBase (emBasepoint 14) ↝ emBasepoint 20
  haveI : PathConnectedSpace (emSpace 20) := emSpacePathConn 20 (by omega)
  let qPath : Path (gBase (emBasepoint 14)) (emBasepoint 20) :=
    PathConnectedSpace.somePath (gBase (emBasepoint 14)) (emBasepoint 20)
  let q : C(unitInterval, emSpace 20) := qPath.toContinuousMap
  let bU := U.kMap (emBasepoint 14)
  let bV := V.kMap (emBasepoint 20)
  let f := fiberInducedMap U.kMap (emBasepoint 14) V.kMap (emBasepoint 20) gBase hFiber H q
    qPath.source qPath.target
  let fLoop := fiberLoopInducedMap U.kMap (emBasepoint 14) V.kMap (emBasepoint 20) gBase hFiber H q
    qPath.source qPath.target
  let αPath := fiberConjPath U.kMap (emBasepoint 14) V.kMap gBase hFiber H q qPath.source
  have hα0 : αPath 0 = hFiber bU := fiberConjPath_zero U.kMap (emBasepoint 14) V.kMap gBase hFiber H q qPath.source
  have hα1 : αPath 1 = bV := fiberConjPath_one U.kMap (emBasepoint 14) V.kMap (emBasepoint 20) gBase hFiber H q qPath.source qPath.target
  refine ⟨f, ?_, ?_⟩
  · -- Part 1: projection compatibility
    have hproj : (homotopyFiberProj V.kMap bV).comp f = gBase.comp (homotopyFiberProj U.kMap bU) := rfl
    rw [hproj, cohomologyMap_comp, LinearMap.comp_apply, hgBase]
  · -- Part 2: fiber restriction computation
    have hfincl : ContinuousMap.Homotopic (f.comp (homotopyFiberIncl U.kMap (emBasepoint 14)))
        ((homotopyFiberIncl V.kMap (emBasepoint 20)).comp fLoop) :=
      fiber_incl_homotopic U.kMap (emBasepoint 14) V.kMap (emBasepoint 20) gBase hFiber H q
        qPath.source qPath.target
    have heval : ContinuousMap.Homotopic ((evalLoop _ bV).comp (suspMap fLoop))
        (hFiber.comp (evalLoop _ bU)) :=
      evalLoop_conj_homotopic hFiber bU bV αPath hα0 hα1 fLoop (fun _ => rfl)
    -- Shorthand for psiLoopClass i
    let v : ∀ i : Fin 3, SingCohomology (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace _ bU) (14 + psiDeg i - 1) :=
      fun i => psiLoopClass S σ ι 14 (by omega) bU i
    have hv_susp : ∀ i : Fin 3,
        σ.susp (14 + psiDeg i - 1) (by have := psiDeg_pos i; omega) (v i) =
          cohomologyCast (by have := psiDeg_pos i; omega : 14 + psiDeg i = (14 + psiDeg i - 1) + 1)
            (cohomologyMap ((emPsiProdProj 14 i).comp (evalLoop _ bU)) (14 + psiDeg i)
              (ι.ι (14 + psiDeg i))) := fun i =>
      (σ.susp (14 + psiDeg i - 1) (by have := psiDeg_pos i; omega)).apply_symm_apply _
    -- Evaluate fLoop^* on loopClass r for r = 0, 1, 2
    have hloop_pull : ∀ (r : Fin (d₂.J + 1)),
        σ.susp (20 + 2 ^ r.1 - 1) (by have := Nat.two_pow_pos r.1; omega)
          (cohomologyMap fLoop (20 + 2 ^ r.1 - 1) (loopClass S σ ι 20 d₂.J (by omega) bV r)) =
        cohomologyCast (by have := Nat.two_pow_pos r.1; omega : 20 + 2 ^ r.1 = (20 + 2 ^ r.1 - 1) + 1)
          (cohomologyMap ((hCoord r).comp (evalLoop _ bU)) (20 + 2 ^ r.1) (ι.ι (20 + 2 ^ r.1))) := by
      intro r
      rw [hσ.natural fLoop (20 + 2 ^ r.1 - 1) (by have := Nat.two_pow_pos r.1; omega)]
      dsimp only [loopClass]
      rw [(σ.susp (20 + 2 ^ r.1 - 1) (by have := Nat.two_pow_pos r.1; omega)).apply_symm_apply,
        cohomologyCast_natural, ← LinearMap.comp_apply, ← cohomologyMap_comp]
      have hassoc : ((emProdProj 20 d₂.J r).comp (evalLoop _ bV)).comp (suspMap fLoop) =
          (emProdProj 20 d₂.J r).comp ((evalLoop _ bV).comp (suspMap fLoop)) := rfl
      rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply, cohom_homotopic heval,
        ← LinearMap.comp_apply, ← cohomologyMap_comp]
      rfl
    have hfl0 : cohomologyMap fLoop 20
        (loopClass S σ ι 20 d₂.J (by omega) bV ⟨0, by omega⟩) = S.sq 4 16 (v 1) := by
      apply (σ.susp 20 (by omega)).injective
      have h0 := hloop_pull ⟨0, by omega⟩
      rw [hhCoord0] at h0
      change σ.susp 20 (by omega) (cohomologyMap fLoop 20 (loopClass S σ ι 20 d₂.J (by omega) bV ⟨0, by omega⟩)) =
        cohomologyMap (hC0.comp (evalLoop _ bU)) 21 (ι.ι 21) at h0
      refine h0.trans ((hhC0_pull (evalLoop _ bU)).trans ?_)
      have hs := hσ.props.susp_sq 4 16 (by omega) (v 1)
      have hv1 := hv_susp 1
      change σ.susp 16 (by omega) (v 1) =
        cohomologyMap ((emPsiProdProj 14 1).comp (evalLoop _ bU)) 17 (ι.ι 17) at hv1
      rw [← hv1, ← hs]; rfl
    have hfl1 : cohomologyMap fLoop 21
        (loopClass S σ ι 20 d₂.J (by omega) bV ⟨1, by omega⟩) =
        S.sq 7 14 (v 0) + S.sq 5 16 (v 1) + S.sq 4 17 (v 2) := by
      apply (σ.susp 21 (by omega)).injective
      have h1 := hloop_pull ⟨1, by omega⟩
      rw [hhCoord1] at h1
      change σ.susp 21 (by omega) (cohomologyMap fLoop 21 (loopClass S σ ι 20 d₂.J (by omega) bV ⟨1, by omega⟩)) =
        cohomologyMap (hC1.comp (evalLoop _ bU)) 22 (ι.ι 22) at h1
      refine h1.trans ((hhC1_pull (evalLoop _ bU)).trans ?_)
      rw [map_add, map_add]
      have hv0 := hv_susp 0
      have hv1 := hv_susp 1
      have hv2 := hv_susp 2
      change σ.susp 14 (by omega) (v 0) =
        cohomologyMap ((emPsiProdProj 14 0).comp (evalLoop _ bU)) 15 (ι.ι 15) at hv0
      change σ.susp 16 (by omega) (v 1) =
        cohomologyMap ((emPsiProdProj 14 1).comp (evalLoop _ bU)) 17 (ι.ι 17) at hv1
      change σ.susp 17 (by omega) (v 2) =
        cohomologyMap ((emPsiProdProj 14 2).comp (evalLoop _ bU)) 18 (ι.ι 18) at hv2
      rw [← hv0, ← hv1, ← hv2, ← hσ.props.susp_sq 7 14 (by omega),
        ← hσ.props.susp_sq 5 16 (by omega), ← hσ.props.susp_sq 4 17 (by omega)]
      rfl
    have hfl2 : cohomologyMap fLoop 23
        (loopClass S σ ι 20 d₂.J (by omega) bV ⟨2, by omega⟩) =
        S.sq 6 17 (S.sq 3 14 (v 0)) + S.sq 7 16 (v 1) := by
      apply (σ.susp 23 (by omega)).injective
      have h2 := hloop_pull ⟨2, by omega⟩
      rw [hhCoord2] at h2
      change σ.susp 23 (by omega) (cohomologyMap fLoop 23 (loopClass S σ ι 20 d₂.J (by omega) bV ⟨2, by omega⟩)) =
        cohomologyMap (hC2.comp (evalLoop _ bU)) 24 (ι.ι 24) at h2
      refine h2.trans ((hhC2_pull (evalLoop _ bU)).trans ?_)
      rw [map_add]
      have hv0 := hv_susp 0
      have hv1 := hv_susp 1
      change σ.susp 14 (by omega) (v 0) =
        cohomologyMap ((emPsiProdProj 14 0).comp (evalLoop _ bU)) 15 (ι.ι 15) at hv0
      change σ.susp 16 (by omega) (v 1) =
        cohomologyMap ((emPsiProdProj 14 1).comp (evalLoop _ bU)) 17 (ι.ι 17) at hv1
      rw [← hv0, ← hv1, ← hσ.props.susp_sq 3 14 (by omega)]
      change S.sq 6 18 (σ.susp 17 (by omega) (S.sq 3 14 (v 0))) + S.sq 7 17 (σ.susp 16 (by omega) (v 1)) = _
      rw [← hσ.props.susp_sq 6 17 (by omega), ← hσ.props.susp_sq 7 16 (by omega)]
      rfl
    -- Rewrite LHS via homotopy and V.hφ_fiber
    have hLHS : cohomologyMap (homotopyFiberIncl U.kMap (emBasepoint 14)) (20 + (d₂.N - 1))
        (cohomologyMap f (20 + (d₂.N - 1)) V.φ) =
        ∑ r : Fin (d₂.J + 1),
          coefActLow S α d₂.z d₂.N d₂.hN 20 r.1
            (by have hr := Nat.lt_succ_iff.mp r.2; have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : r.1 ≤ 2); omega)
            (cohomologyMap fLoop (20 + 2 ^ r.1 - 1) (loopClass S σ ι 20 d₂.J (by omega) bV r)) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp, cohom_homotopic hfincl,
        cohomologyMap_comp, LinearMap.comp_apply, V.hφ_fiber, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [coefActLow]
      rw [cohomologyCast_natural, ← hα.act_natural]
    rw [hLHS, map_sum]
    -- Expand both Fin 3 sums and match term-by-term using hα.act_add, hα.act_mul, hα.act_sq
    have hsum_dJ : ∀ (F : Fin (d₂.J + 1) → SingCohomology (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace _ bU) 24),
        (∑ r : Fin (d₂.J + 1), F r) =
          F ⟨0, by omega⟩ + F ⟨1, by omega⟩ + F ⟨2, by omega⟩ := fun F => by
      have hcard : d₂.J + 1 = 3 := by omega
      let e : Fin 3 ≃ Fin (d₂.J + 1) := finCongr hcard.symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_three]
      rfl
    have hz0 : d₂.z 0 ∈ steenrodDegreePiece 4 := by
      have h := (d₂.hN 0).2; rw [hN] at h; exact h
    have hz1 : d₂.z 1 ∈ steenrodDegreePiece 3 := by
      have h := (d₂.hN 1).2; rw [hN] at h; exact h
    have hz2 : d₂.z 2 ∈ steenrodDegreePiece 1 := by
      have h := (d₂.hN 2).2; rw [hN] at h; exact h
    -- Simplify the 3 LHS summands
    have hL0 : cohomologyCast (by omega : 20 + (d₂.N - 1) = 24)
        (coefActLow S α d₂.z d₂.N d₂.hN 20 0 (by omega)
          (cohomologyMap fLoop 20 (loopClass S σ ι 20 d₂.J (by omega) bV ⟨0, by omega⟩))) =
        α.act 4 ⟨d₂.z 0, hz0⟩ 20 (S.sq 4 16 (v 1)) := by
      dsimp only [coefActLow]
      rw [hfl0, cohomologyCast_comp_eq]
      have hcast := cohomologyCast_act α (by omega : d₂.N - 2 ^ 0 = 4) ⟨d₂.z 0, (d₂.hN 0).2⟩
        (rfl : 20 = 20) (S.sq 4 16 (v 1))
      exact hcast.symm
    have hL1 : cohomologyCast (by omega : 20 + (d₂.N - 1) = 24)
        (coefActLow S α d₂.z d₂.N d₂.hN 20 1 (by omega)
          (cohomologyMap fLoop 21 (loopClass S σ ι 20 d₂.J (by omega) bV ⟨1, by omega⟩))) =
        α.act 3 ⟨d₂.z 1, hz1⟩ 21 (S.sq 7 14 (v 0)) +
        α.act 3 ⟨d₂.z 1, hz1⟩ 21 (S.sq 5 16 (v 1)) +
        α.act 3 ⟨d₂.z 1, hz1⟩ 21 (S.sq 4 17 (v 2)) := by
      dsimp only [coefActLow]
      rw [hfl1, cohomologyCast_comp_eq]
      have hcast := cohomologyCast_act α (by omega : d₂.N - 2 ^ 1 = 3) ⟨d₂.z 1, (d₂.hN 1).2⟩
        (rfl : 21 = 21) (S.sq 7 14 (v 0) + S.sq 5 16 (v 1) + S.sq 4 17 (v 2))
      refine hcast.symm.trans ?_
      change α.act 3 ⟨d₂.z 1, hz1⟩ 21 (S.sq 7 14 (v 0) + S.sq 5 16 (v 1) + S.sq 4 17 (v 2)) = _
      rw [map_add, map_add]
    have hL2 : cohomologyCast (by omega : 20 + (d₂.N - 1) = 24)
        (coefActLow S α d₂.z d₂.N d₂.hN 20 2 (by omega)
          (cohomologyMap fLoop 23 (loopClass S σ ι 20 d₂.J (by omega) bV ⟨2, by omega⟩))) =
        α.act 1 ⟨d₂.z 2, hz2⟩ 23 (S.sq 6 17 (S.sq 3 14 (v 0))) +
        α.act 1 ⟨d₂.z 2, hz2⟩ 23 (S.sq 7 16 (v 1)) := by
      dsimp only [coefActLow]
      rw [hfl2, cohomologyCast_comp_eq]
      have hcast := cohomologyCast_act α (by omega : d₂.N - 2 ^ 2 = 1) ⟨d₂.z 2, (d₂.hN 2).2⟩
        (rfl : 23 = 23) (S.sq 6 17 (S.sq 3 14 (v 0)) + S.sq 7 16 (v 1))
      refine hcast.symm.trans ?_
      change α.act 1 ⟨d₂.z 2, hz2⟩ 23 (S.sq 6 17 (S.sq 3 14 (v 0)) + S.sq 7 16 (v 1)) = _
      rw [map_add]
    -- Simplify the 3 RHS summands
    have hR0 : cohomologyCast (by decide : (14 + psiDeg 0 - 1) + (11 - psiDeg 0) = 24)
        (α.act (11 - psiDeg 0) ⟨rho42 d₂.z 0, rho42_deg d₂ 0⟩ (14 + psiDeg 0 - 1) (v 0)) =
        α.act 3 ⟨d₂.z 1, hz1⟩ 21 (S.sq 7 14 (v 0)) +
        α.act 1 ⟨d₂.z 2, hz2⟩ 23 (S.sq 6 17 (S.sq 3 14 (v 0))) := by
      have hm1 : d₂.z 1 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 7 ∈ steenrodDegreePiece 10 :=
        mul_mem_piece hz1 (sq_mem_degreePiece 7) (by decide)
      have hm63 : HopfInvariantOne.Specs.SteenrodAlgebra.sq 6 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 3 ∈ steenrodDegreePiece 9 :=
        mul_mem_piece (sq_mem_degreePiece 6) (sq_mem_degreePiece 3) (by decide)
      have hm2 : d₂.z 2 * (HopfInvariantOne.Specs.SteenrodAlgebra.sq 6 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 3) ∈ steenrodDegreePiece 10 :=
        mul_mem_piece hz2 hm63 (by decide)
      change α.act 10 (⟨d₂.z 1 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 7, hm1⟩ +
        ⟨d₂.z 2 * (HopfInvariantOne.Specs.SteenrodAlgebra.sq 6 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 3), hm2⟩) 14 (v 0) = _
      rw [hα.act_add]
      have ht1 : α.act 10 ⟨d₂.z 1 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 7, hm1⟩ 14 (v 0) =
          α.act 3 ⟨d₂.z 1, hz1⟩ 21 (S.sq 7 14 (v 0)) := by
        have h := hα.act_mul 3 7 ⟨d₂.z 1, hz1⟩ ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq 7, sq_mem_degreePiece 7⟩ 14 (v 0) hm1
        rw [hα.act_sq] at h; exact h
      have ht2 : α.act 10 ⟨d₂.z 2 * (HopfInvariantOne.Specs.SteenrodAlgebra.sq 6 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 3), hm2⟩ 14 (v 0) =
          α.act 1 ⟨d₂.z 2, hz2⟩ 23 (S.sq 6 17 (S.sq 3 14 (v 0))) := by
        have h1 := hα.act_mul 1 9 ⟨d₂.z 2, hz2⟩ ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq 6 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 3, hm63⟩ 14 (v 0) hm2
        have h2 := hα.act_mul 6 3 ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq 6, sq_mem_degreePiece 6⟩ ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq 3, sq_mem_degreePiece 3⟩ 14 (v 0) hm63
        rw [hα.act_sq, hα.act_sq] at h2
        change α.act 10 ⟨d₂.z 2 * (HopfInvariantOne.Specs.SteenrodAlgebra.sq 6 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 3), hm2⟩ 14 (v 0) =
          α.act 1 ⟨d₂.z 2, hz2⟩ 23 (α.act 9 ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq 6 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 3, hm63⟩ 14 (v 0)) at h1
        change α.act 9 ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq 6 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 3, hm63⟩ 14 (v 0) = S.sq 6 17 (S.sq 3 14 (v 0)) at h2
        rw [h1, h2]
      rw [ht1, ht2]
    have hR1 : cohomologyCast (by decide : (14 + psiDeg 1 - 1) + (11 - psiDeg 1) = 24)
        (α.act (11 - psiDeg 1) ⟨rho42 d₂.z 1, rho42_deg d₂ 1⟩ (14 + psiDeg 1 - 1) (v 1)) =
        α.act 4 ⟨d₂.z 0, hz0⟩ 20 (S.sq 4 16 (v 1)) +
        α.act 3 ⟨d₂.z 1, hz1⟩ 21 (S.sq 5 16 (v 1)) +
        α.act 1 ⟨d₂.z 2, hz2⟩ 23 (S.sq 7 16 (v 1)) := by
      have hm0 : d₂.z 0 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 4 ∈ steenrodDegreePiece 8 :=
        mul_mem_piece hz0 (sq_mem_degreePiece 4) (by decide)
      have hm1 : d₂.z 1 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 5 ∈ steenrodDegreePiece 8 :=
        mul_mem_piece hz1 (sq_mem_degreePiece 5) (by decide)
      have hm2 : d₂.z 2 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 7 ∈ steenrodDegreePiece 8 :=
        mul_mem_piece hz2 (sq_mem_degreePiece 7) (by decide)
      change α.act 8 ((⟨d₂.z 0 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 4, hm0⟩ +
        ⟨d₂.z 1 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 5, hm1⟩) +
        ⟨d₂.z 2 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 7, hm2⟩) 16 (v 1) = _
      rw [hα.act_add, hα.act_add]
      have ht0 : α.act 8 ⟨d₂.z 0 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 4, hm0⟩ 16 (v 1) = α.act 4 ⟨d₂.z 0, hz0⟩ 20 (S.sq 4 16 (v 1)) := by
        have h := hα.act_mul 4 4 ⟨d₂.z 0, hz0⟩ ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq 4, sq_mem_degreePiece 4⟩ 16 (v 1) hm0
        rw [hα.act_sq] at h; exact h
      have ht1 : α.act 8 ⟨d₂.z 1 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 5, hm1⟩ 16 (v 1) = α.act 3 ⟨d₂.z 1, hz1⟩ 21 (S.sq 5 16 (v 1)) := by
        have h := hα.act_mul 3 5 ⟨d₂.z 1, hz1⟩ ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq 5, sq_mem_degreePiece 5⟩ 16 (v 1) hm1
        rw [hα.act_sq] at h; exact h
      have ht2 : α.act 8 ⟨d₂.z 2 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 7, hm2⟩ 16 (v 1) = α.act 1 ⟨d₂.z 2, hz2⟩ 23 (S.sq 7 16 (v 1)) := by
        have h := hα.act_mul 1 7 ⟨d₂.z 2, hz2⟩ ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq 7, sq_mem_degreePiece 7⟩ 16 (v 1) hm2
        rw [hα.act_sq] at h; exact h
      rw [ht0, ht1, ht2]
    have hR2 : cohomologyCast (by decide : (14 + psiDeg 2 - 1) + (11 - psiDeg 2) = 24)
        (α.act (11 - psiDeg 2) ⟨rho42 d₂.z 2, rho42_deg d₂ 2⟩ (14 + psiDeg 2 - 1) (v 2)) =
        α.act 3 ⟨d₂.z 1, hz1⟩ 21 (S.sq 4 17 (v 2)) := by
      have hm : d₂.z 1 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 4 ∈ steenrodDegreePiece 7 :=
        mul_mem_piece hz1 (sq_mem_degreePiece 4) (by decide)
      change α.act 7 ⟨d₂.z 1 * HopfInvariantOne.Specs.SteenrodAlgebra.sq 4, hm⟩ 17 (v 2) = _
      have h := hα.act_mul 3 4 ⟨d₂.z 1, hz1⟩ ⟨HopfInvariantOne.Specs.SteenrodAlgebra.sq 4, sq_mem_degreePiece 4⟩ 17 (v 2) hm
      rw [hα.act_sq] at h; exact h
    refine (hsum_dJ _).trans ?_
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) hL0 hL1) hL2).trans ?_
    symm
    refine (Fin.sum_univ_three _).trans ?_
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) hR0 hR1) hR2).trans ?_
    abel

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Map.Basic
