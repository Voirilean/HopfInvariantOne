import Mathlib.Topology.CompactOpen
import HopfInvariantOne.Specs.SecOpsSysValSplit
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMAdd.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerKMap.Susp.SuspNullhom
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenKMapAdd
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenKMapSuspAux

/-!
# Geometric Two-Stage Postnikov Tower over Shared `sqMap` for Arbitrary Cutoff `J`

Defines `GenKMapTower` over `prodSqMap sqMap m hm J` and constructs it for every cutoff `J : ℕ`
from `genKMapBaseAdd` and `genKMapSuspStep`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenKMapSusp

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsSysValSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMAdd.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerKMap.Susp.SuspNullhom
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenKMapAdd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenKMapSuspAux

/-- Geometric two-stage Postnikov tower over `prodSqMap sqMap m hm J` for an arbitrary cutoff `J`. -/
structure GenKMapTower (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses)
    (sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r)))
    (J : ℕ) : Type 1 where
  hkMap : ∀ (m : ℕ) (hm : 1 ≤ m) (r : Fin (J + 1)),
      cohomologyMap ((emProdProj m J r).comp (prodSqMap sqMap m hm J)) (m + 2 ^ r.1)
          (ι.ι (m + 2 ^ r.1)) = S.sq (2 ^ r.1) m (ι.ι m)
  base_add_exists : ∀ (m : ℕ) (hm : 1 ≤ m) {Y : Type} [TopologicalSpace Y]
      (g₁ g₂ : C(Y, HomotopyFiber (prodSqMap sqMap m hm J)
        ((prodSqMap sqMap m hm J) (emBasepoint m)))),
      ∃ g₃ : C(Y, HomotopyFiber (prodSqMap sqMap m hm J)
        ((prodSqMap sqMap m hm J) (emBasepoint m))),
        cohomologyMap ((homotopyFiberProj _ _).comp g₃) m (ι.ι m) =
          cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) +
            cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m)
  suspE : ∀ (m : ℕ) (hm : 1 ≤ m),
      C(Suspension (HomotopyFiber (prodSqMap sqMap m hm J)
          ((prodSqMap sqMap m hm J) (emBasepoint m))),
        HomotopyFiber (prodSqMap sqMap (m + 1) (one_le_add_right hm) J)
          ((prodSqMap sqMap (m + 1) (one_le_add_right hm) J) (emBasepoint (m + 1))))
  hsuspE_proj : ∀ (m : ℕ) (hm : 1 ≤ m),
      cohomologyMap ((homotopyFiberProj _ _).comp (suspE m hm)) (m + 1) (ι.ι (m + 1)) =
        σ.susp m hm (cohomologyMap (homotopyFiberProj _ _) m (ι.ι m))
  suspF : ∀ (m : ℕ) (hm : 1 ≤ m),
      C(Suspension (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace
          (∀ r : Fin (J + 1), emSpace (m + 2 ^ r.1))
          ((prodSqMap sqMap m hm J) (emBasepoint m))),
        HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace
          (∀ r : Fin (J + 1), emSpace ((m + 1) + 2 ^ r.1))
          ((prodSqMap sqMap (m + 1) (one_le_add_right hm) J) (emBasepoint (m + 1))))
  hsusp_comm : ∀ (m : ℕ) (hm : 1 ≤ m) (q : ℕ)
      (x : SingCohomology (HomotopyFiber (prodSqMap sqMap (m + 1) (one_le_add_right hm) J)
        ((prodSqMap sqMap (m + 1) (one_le_add_right hm) J) (emBasepoint (m + 1)))) q),
      cohomologyMap ((suspE m hm).comp
          (suspMap (homotopyFiberIncl (prodSqMap sqMap m hm J) (emBasepoint m)))) q x =
        cohomologyMap ((homotopyFiberIncl (prodSqMap sqMap (m + 1) (one_le_add_right hm) J)
            (emBasepoint (m + 1))).comp (suspF m hm)) q x
  hsuspF_loop : ∀ (m : ℕ) (hm : 1 ≤ m) (r : Fin (J + 1)),
      cohomologyMap (suspF m hm) ((m + 1) + 2 ^ r.1 - 1)
          (loopClass S σ ι (m + 1) J (one_le_add_right hm)
            ((prodSqMap sqMap (m + 1) (one_le_add_right hm) J) (emBasepoint (m + 1))) r) =
        cohomologyCast
          (by have := Nat.two_pow_pos r.1; omega : (m + 2 ^ r.1 - 1) + 1 = (m + 1) + 2 ^ r.1 - 1)
          (σ.susp (m + 2 ^ r.1 - 1) (by have := Nat.two_pow_pos r.1; omega)
            (loopClass S σ ι m J hm ((prodSqMap sqMap m hm J) (emBasepoint m)) r))

/-- Single-step construction of `(suspE, suspF)` for an arbitrary cutoff `J`. -/
private theorem genKMapSuspStep (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses)
    (J m : ℕ) (hm : 1 ≤ m)
    (k₀ : C(emSpace m, ∀ r : Fin (J + 1), emSpace (m + 2 ^ r.1)))
    (k₁ : C(emSpace (m + 1), ∀ r : Fin (J + 1), emSpace ((m + 1) + 2 ^ r.1)))
    (hk₀ : ∀ r : Fin (J + 1),
      cohomologyMap ((emProdProj m J r).comp k₀) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) =
        S.sq (2 ^ r.1) m (ι.ι m))
    (hk₁ : ∀ r : Fin (J + 1),
      cohomologyMap ((emProdProj (m + 1) J r).comp k₁) ((m + 1) + 2 ^ r.1)
          (ι.ι ((m + 1) + 2 ^ r.1)) = S.sq (2 ^ r.1) (m + 1) (ι.ι (m + 1))) :
    ∃ (suspE : C(Suspension (HomotopyFiber k₀ (k₀ (emBasepoint m))),
        HomotopyFiber k₁ (k₁ (emBasepoint (m + 1)))))
      (suspF : C(Suspension (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace
          (∀ r : Fin (J + 1), emSpace (m + 2 ^ r.1)) (k₀ (emBasepoint m))),
        HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace
          (∀ r : Fin (J + 1), emSpace ((m + 1) + 2 ^ r.1)) (k₁ (emBasepoint (m + 1))))),
      (cohomologyMap ((homotopyFiberProj _ _).comp suspE) (m + 1) (ι.ι (m + 1)) =
        σ.susp m hm (cohomologyMap (homotopyFiberProj _ _) m (ι.ι m))) ∧
      (∀ (q : ℕ) (x : SingCohomology (HomotopyFiber k₁ (k₁ (emBasepoint (m + 1)))) q),
        cohomologyMap (suspE.comp (suspMap (homotopyFiberIncl k₀ (emBasepoint m)))) q x =
          cohomologyMap ((homotopyFiberIncl k₁ (emBasepoint (m + 1))).comp suspF) q x) ∧
      (∀ r : Fin (J + 1),
        cohomologyMap suspF ((m + 1) + 2 ^ r.1 - 1)
            (loopClass S σ ι (m + 1) J (one_le_add_right hm) (k₁ (emBasepoint (m + 1))) r) =
          cohomologyCast
            (by have := Nat.two_pow_pos r.1; omega :
              (m + 2 ^ r.1 - 1) + 1 = (m + 1) + 2 ^ r.1 - 1)
            (σ.susp (m + 2 ^ r.1 - 1) (by have := Nat.two_pow_pos r.1; omega)
              (loopClass S σ ι m J hm (k₀ (emBasepoint m)) r))) := by
  let b₀ := k₀ (emBasepoint m)
  let b₁ := k₁ (emBasepoint (m + 1))
  let E₀ := HomotopyFiber k₀ b₀
  let E₁ := HomotopyFiber k₁ b₁
  let F₀ := HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (∀ r : Fin (J + 1), emSpace (m + 2 ^ r.1)) b₀
  let F₁ := HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (∀ r : Fin (J + 1), emSpace ((m + 1) + 2 ^ r.1)) b₁
  have hadd₀_ex : ∀ r : Fin (J + 1), ∃ add : C(emSpace (m + 2 ^ r.1) × emSpace (m + 2 ^ r.1),
      emSpace (m + 2 ^ r.1)),
      (∀ x, add (emBasepoint (m + 2 ^ r.1), x) = x) ∧
      (∀ x y, add (add (x, y), y) = x) ∧
      cohomologyMap add (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) =
        cohomologyMap ContinuousMap.fst (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) +
        cohomologyMap ContinuousMap.snd (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) :=
    fun r => emSpaceGroupOp ι (m + 2 ^ r.1) (one_le_add_right hm)
  have hadd₁_ex : ∀ r : Fin (J + 1), ∃ add : C(emSpace ((m + 1) + 2 ^ r.1) × emSpace ((m + 1) + 2 ^ r.1),
      emSpace ((m + 1) + 2 ^ r.1)),
      (∀ x, add (emBasepoint ((m + 1) + 2 ^ r.1), x) = x) ∧
      (∀ x y, add (add (x, y), y) = x) ∧
      cohomologyMap add ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1)) =
        cohomologyMap ContinuousMap.fst ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1)) +
        cohomologyMap ContinuousMap.snd ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1)) :=
    fun r => emSpaceGroupOp ι ((m + 1) + 2 ^ r.1) (one_le_add_right (one_le_add_right hm))
  let add₀ := fun r => (hadd₀_ex r).choose
  have hadd₀_zero := fun r => (hadd₀_ex r).choose_spec.1
  have hadd₀_cancel := fun r => (hadd₀_ex r).choose_spec.2.1
  have hadd₀_cohom := fun r => (hadd₀_ex r).choose_spec.2.2
  let add₁ := fun r => (hadd₁_ex r).choose
  have hadd₁_zero := fun r => (hadd₁_ex r).choose_spec.1
  have hadd₁_cancel := fun r => (hadd₁_ex r).choose_spec.2.1
  have hadd₁_cohom := fun r => (hadd₁_ex r).choose_spec.2.2
  let τ : ∀ r : Fin (J + 1), C(emSpace (m + 2 ^ r.1), emSpace (m + 2 ^ r.1)) := fun r =>
    (add₀ r).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (b₀ r)))
  let T : ∀ r : Fin (J + 1), C(emSpace ((m + 1) + 2 ^ r.1), emSpace ((m + 1) + 2 ^ r.1)) := fun r =>
    (add₁ r).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (b₁ r)))
  have hτ_base : ∀ r, τ r (b₀ r) = emBasepoint (m + 2 ^ r.1) := fun r => by
    change add₀ r (b₀ r, b₀ r) = emBasepoint (m + 2 ^ r.1)
    have h := hadd₀_cancel r (emBasepoint (m + 2 ^ r.1)) (b₀ r)
    rw [hadd₀_zero r (b₀ r)] at h; exact h
  have hT_base : ∀ r, T r (emBasepoint ((m + 1) + 2 ^ r.1)) = b₁ r := fun r => hadd₁_zero r (b₁ r)
  have hτ_cohom : ∀ r, cohomologyMap (τ r) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) = ι.ι (m + 2 ^ r.1) := by
    intro r
    change cohomologyMap ((add₀ r).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (b₀ r)))) _ _ = _
    rw [cohomologyMap_comp, LinearMap.comp_apply, hadd₀_cohom r, map_add]
    have h1 : cohomologyMap ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (b₀ r))) (m + 2 ^ r.1)
        (cohomologyMap (ContinuousMap.fst : C(emSpace (m + 2 ^ r.1) × emSpace (m + 2 ^ r.1), emSpace (m + 2 ^ r.1)))
          (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1))) = ι.ι (m + 2 ^ r.1) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; exact cohomologyMap_id_apply _ _
    have h2 : cohomologyMap ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (b₀ r))) (m + 2 ^ r.1)
        (cohomologyMap (ContinuousMap.snd : C(emSpace (m + 2 ^ r.1) × emSpace (m + 2 ^ r.1), emSpace (m + 2 ^ r.1)))
          (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1))) = 0 := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      exact cohomologyMap_const_zero (b₀ r) (m + 2 ^ r.1) (one_le_add_right hm) _
    rw [h1, h2, add_zero]
  have hT_cohom : ∀ r, cohomologyMap (T r) ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1)) =
      ι.ι ((m + 1) + 2 ^ r.1) := by
    intro r
    change cohomologyMap ((add₁ r).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (b₁ r)))) _ _ = _
    rw [cohomologyMap_comp, LinearMap.comp_apply, hadd₁_cohom r, map_add]
    have h1 : cohomologyMap ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (b₁ r))) ((m + 1) + 2 ^ r.1)
        (cohomologyMap (ContinuousMap.fst : C(emSpace ((m + 1) + 2 ^ r.1) × emSpace ((m + 1) + 2 ^ r.1), emSpace ((m + 1) + 2 ^ r.1)))
          ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1))) = ι.ι ((m + 1) + 2 ^ r.1) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; exact cohomologyMap_id_apply _ _
    have h2 : cohomologyMap ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (b₁ r))) ((m + 1) + 2 ^ r.1)
        (cohomologyMap (ContinuousMap.snd : C(emSpace ((m + 1) + 2 ^ r.1) × emSpace ((m + 1) + 2 ^ r.1), emSpace ((m + 1) + 2 ^ r.1)))
          ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1))) = 0 := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
      exact cohomologyMap_const_zero (b₁ r) ((m + 1) + 2 ^ r.1) (one_le_add_right (one_le_add_right hm)) _
    rw [h1, h2, add_zero]
  have hdeg : ∀ r : Fin (J + 1), (m + 2 ^ r.1) + 1 = (m + 1) + 2 ^ r.1 := fun r => by omega
  let castR : ∀ r : Fin (J + 1), C(emSpace ((m + 2 ^ r.1) + 1), emSpace ((m + 1) + 2 ^ r.1)) :=
    fun r => emSpaceCast (hdeg r)
  let g₁ : ∀ r : Fin (J + 1), C(Suspension (emSpace m), emSpace ((m + 1) + 2 ^ r.1)) :=
    fun r => ((emProdProj (m + 1) J r).comp k₁).comp (suspEps m)
  let g₂ : ∀ r : Fin (J + 1), C(Suspension (emSpace m), emSpace ((m + 1) + 2 ^ r.1)) :=
    fun r => (T r).comp ((castR r).comp ((suspEps (m + 2 ^ r.1)).comp
      (suspMap ((τ r).comp ((emProdProj m J r).comp k₀)))))
  have hg_htpy : ∀ r : Fin (J + 1), ContinuousMap.Homotopic (g₂ r) (g₁ r) := by
    intro r
    apply suspMapHomotopicOfCohom ι m ((m + 1) + 2 ^ r.1) (one_le_add_right (one_le_add_right hm))
    have hLHS : cohomologyMap (g₂ r) ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1)) =
        cohomologyCast (hdeg r) (σ.susp (m + 2 ^ r.1) (one_le_add_right hm) (S.sq (2 ^ r.1) m (ι.ι m))) := by
      dsimp only [g₂]
      rw [cohomologyMap_comp, LinearMap.comp_apply, hT_cohom r,
        cohomologyMap_comp, LinearMap.comp_apply, cohomologyMap_emSpaceCast ι (hdeg r),
        cohomologyMap_cohomologyCast _ (hdeg r),
        cohomologyMap_comp, LinearMap.comp_apply,
        suspEps_pullback_eq_susp S σ ι (m + 2 ^ r.1) (one_le_add_right hm),
        ← hσ.natural _ (m + 2 ^ r.1) (one_le_add_right hm) (ι.ι (m + 2 ^ r.1)),
        cohomologyMap_comp, LinearMap.comp_apply, hτ_cohom r, hk₀ r]
    have hRHS : cohomologyMap (g₁ r) ((m + 1) + 2 ^ r.1) (ι.ι ((m + 1) + 2 ^ r.1)) =
        S.sq (2 ^ r.1) (m + 1) (σ.susp m hm (ι.ι m)) := by
      dsimp only [g₁]
      rw [cohomologyMap_comp, LinearMap.comp_apply, hk₁ r,
        ← hS.natural (2 ^ r.1) (suspEps m) (m + 1) (ι.ι (m + 1)),
        suspEps_pullback_eq_susp S σ ι m hm]
    rw [hLHS, hRHS]
    exact hσ.props.susp_sq (2 ^ r.1) m hm (ι.ι m)
  let H_raw : ∀ r : Fin (J + 1), ContinuousMap.Homotopy (g₂ r) (g₁ r) :=
    fun r => Classical.choice (hg_htpy r)
  have hg₁_base : ∀ r (s : unitInterval),
      g₁ r (Quot.mk SuspRel (emBasepoint m, s)) = b₁ r := fun r s => by
    change k₁ (suspEps m (Quot.mk SuspRel (emBasepoint m, s))) r = k₁ (emBasepoint (m + 1)) r
    rw [suspEps_basepoint m hm s]
  have hg₂_base : ∀ r (s : unitInterval),
      g₂ r (Quot.mk SuspRel (emBasepoint m, s)) = b₁ r := fun r s => by
    dsimp only [g₂, ContinuousMap.comp_apply, suspMap, ContinuousMap.coe_mk]
    change T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (τ r (b₀ r), s)))) = b₁ r
    rw [hτ_base r, suspEps_basepoint (m + 2 ^ r.1) (one_le_add_right hm) s, emSpaceCast_basepoint, hT_base r]
  let H : ∀ r : Fin (J + 1), ContinuousMap.Homotopy (g₂ r) (g₁ r) := fun r =>
    { toFun := fun p =>
        add₁ r (add₁ r (H_raw r p, H_raw r (p.1, suspBaseSlice (emBasepoint m) p.2)), b₁ r)
      continuous_toFun :=
        (add₁ r).continuous.comp
          (((add₁ r).continuous.comp
            ((H_raw r).continuous.prod_mk
              ((H_raw r).continuous.comp
                (continuous_fst.prod_mk ((suspBaseSlice (emBasepoint m)).continuous.comp continuous_snd))))).prod_mk
            continuous_const)
      map_zero_left := fun z => by
        change add₁ r (add₁ r (H_raw r (0, z), H_raw r (0, Quot.mk SuspRel (emBasepoint m, suspTime z))), b₁ r) = g₂ r z
        rw [ContinuousMap.Homotopy.apply_zero, ContinuousMap.Homotopy.apply_zero, hg₂_base r (suspTime z), hadd₁_cancel r]
      map_one_left := fun z => by
        change add₁ r (add₁ r (H_raw r (1, z), H_raw r (1, Quot.mk SuspRel (emBasepoint m, suspTime z))), b₁ r) = g₁ r z
        rw [ContinuousMap.Homotopy.apply_one, ContinuousMap.Homotopy.apply_one, hg₁_base r (suspTime z), hadd₁_cancel r] }
  have hH_base : ∀ r (t s : unitInterval),
      H r (t, Quot.mk SuspRel (emBasepoint m, s)) = b₁ r := fun r t s => by
    change add₁ r (add₁ r (H_raw r (t, Quot.mk SuspRel (emBasepoint m, s)),
      H_raw r (t, Quot.mk SuspRel (emBasepoint m, s))), b₁ r) = b₁ r
    have hself : ∀ x : emSpace ((m + 1) + 2 ^ r.1), add₁ r (x, x) = emBasepoint ((m + 1) + 2 ^ r.1) := by
      intro x
      have h := hadd₁_cancel r (emBasepoint ((m + 1) + 2 ^ r.1)) x
      rw [hadd₁_zero r x] at h; exact h
    rw [hself, hadd₁_zero r]
  let P₂ : ∀ r : Fin (J + 1), C((E₀ × unitInterval) × unitInterval, emSpace ((m + 1) + 2 ^ r.1)) :=
    fun r =>
      { toFun := fun q =>
          T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (τ r (q.1.1.1.2 q.2 r), q.1.2))))
        continuous_toFun := by
          have heval : Continuous (fun q : (E₀ × unitInterval) × unitInterval => q.1.1.1.2 q.2 r) :=
            (continuous_apply r).comp
              (ContinuousEval.continuous_eval.comp
                (((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).comp continuous_fst).prod_mk
                  continuous_snd))
          exact (T r).continuous.comp ((castR r).continuous.comp ((suspEps (m + 2 ^ r.1)).continuous.comp
            (continuous_quot_mk.comp
              (((τ r).continuous.comp heval).prod_mk (continuous_snd.comp continuous_fst))))) }
  let P₃ : ∀ r : Fin (J + 1), C((E₀ × unitInterval) × unitInterval, emSpace ((m + 1) + 2 ^ r.1)) :=
    fun r =>
      { toFun := fun q => H r (q.2, Quot.mk SuspRel (q.1.1.1.1, q.1.2))
        continuous_toFun := (H r).continuous.comp
          (continuous_snd.prod_mk (continuous_quot_mk.comp
            (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).comp continuous_fst).prod_mk
              (continuous_snd.comp continuous_fst)))) }
  have hP₂₃ : ∀ r (y : E₀ × unitInterval), P₂ r (y, 1) = P₃ r (y, 0) := fun r ⟨e, s⟩ => by
    change T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (τ r (e.1.2 1 r), s)))) =
      H r (0, Quot.mk SuspRel (e.1.1, s))
    rw [e.2.2, ContinuousMap.Homotopy.apply_zero]
    dsimp only [g₂, ContinuousMap.comp_apply, suspMap, ContinuousMap.coe_mk]; rfl
  let γE_coord : ∀ r : Fin (J + 1), C((E₀ × unitInterval) × unitInterval, emSpace ((m + 1) + 2 ^ r.1)) :=
    fun r => concatPathFam (P₂ r) (P₃ r) (hP₂₃ r)
  let γE_prod : C((E₀ × unitInterval) × unitInterval, ∀ r : Fin (J + 1), emSpace ((m + 1) + 2 ^ r.1)) :=
    ⟨fun q r => γE_coord r q, continuous_pi fun r => (γE_coord r).continuous⟩
  let suspE_raw : C(E₀ × unitInterval, E₁) :=
    { toFun := fun y =>
        ⟨(suspEps m (Quot.mk SuspRel (y.1.1.1, y.2)), ContinuousMap.curry γE_prod y),
         ⟨funext fun r => by
            change γE_coord r (y, 0) = b₁ r; rw [concatPathFam_zero]
            change T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (τ r (y.1.1.2 0 r), y.2)))) = b₁ r
            rw [y.1.2.1, hτ_base r, suspEps_basepoint (m + 2 ^ r.1) (one_le_add_right hm) y.2,
              emSpaceCast_basepoint, hT_base r],
          funext fun r => by
            change γE_coord r (y, 1) = k₁ (suspEps m (Quot.mk SuspRel (y.1.1.1, y.2))) r
            rw [concatPathFam_one]
            change H r (1, Quot.mk SuspRel (y.1.1.1, y.2)) = _
            rw [ContinuousMap.Homotopy.apply_one]; rfl⟩⟩
      continuous_toFun := by
        have hbase : Continuous (fun y : E₀ × unitInterval =>
            suspEps m (Quot.mk SuspRel (y.1.1.1, y.2))) :=
          (suspEps m).continuous.comp (continuous_quot_mk.comp
            ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prod_mk continuous_snd))
        exact (hbase.prod_mk (ContinuousMap.curry γE_prod).continuous).subtype_mk _ }
  let suspE : C(Suspension E₀, E₁) :=
    { toFun := Quot.lift suspE_raw (by
        intro a b hab
        cases hab with
        | zero e₁ e₂ =>
          apply Subtype.ext; apply Prod.ext
          · change suspEps m (Quot.mk SuspRel (e₁.1.1, 0)) = suspEps m (Quot.mk SuspRel (e₂.1.1, 0))
            rw [suspEps_pole_zero, suspEps_pole_zero]
          · ext t r
            change concatPathFam (P₂ r) (P₃ r) (hP₂₃ r) ((e₁, 0), t) =
              concatPathFam (P₂ r) (P₃ r) (hP₂₃ r) ((e₂, 0), t)
            dsimp only [concatPathFam, ContinuousMap.coe_mk]
            split_ifs
            · change T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (_, 0)))) =
                T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (_, 0))))
              rw [suspEps_pole_zero, suspEps_pole_zero]
            · change H r (_, Quot.mk SuspRel (e₁.1.1, 0)) = H r (_, Quot.mk SuspRel (e₂.1.1, 0))
              rw [Quot.sound (SuspRel.zero e₁.1.1 e₂.1.1)]
        | one e₁ e₂ =>
          apply Subtype.ext; apply Prod.ext
          · change suspEps m (Quot.mk SuspRel (e₁.1.1, 1)) = suspEps m (Quot.mk SuspRel (e₂.1.1, 1))
            rw [suspEps_pole_one, suspEps_pole_one]
          · ext t r
            change concatPathFam (P₂ r) (P₃ r) (hP₂₃ r) ((e₁, 1), t) =
              concatPathFam (P₂ r) (P₃ r) (hP₂₃ r) ((e₂, 1), t)
            dsimp only [concatPathFam, ContinuousMap.coe_mk]
            split_ifs
            · change T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (_, 1)))) =
                T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (_, 1))))
              rw [suspEps_pole_one, suspEps_pole_one]
            · change H r (_, Quot.mk SuspRel (e₁.1.1, 1)) = H r (_, Quot.mk SuspRel (e₂.1.1, 1))
              rw [Quot.sound (SuspRel.one e₁.1.1 e₂.1.1)])
      continuous_toFun := continuous_quot_lift _ suspE_raw.continuous }
  let γF_prod : C((F₀ × unitInterval) × unitInterval, ∀ r : Fin (J + 1), emSpace ((m + 1) + 2 ^ r.1)) :=
    { toFun := fun q r =>
        T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (τ r (q.1.1.1 q.2 r), q.1.2))))
      continuous_toFun := continuous_pi fun r => by
        have heval : Continuous (fun q : (F₀ × unitInterval) × unitInterval => q.1.1.1 q.2 r) :=
          (continuous_apply r).comp
            (ContinuousEval.continuous_eval.comp
              (((continuous_subtype_val.comp continuous_fst).comp continuous_fst).prod_mk continuous_snd))
        exact (T r).continuous.comp ((castR r).continuous.comp ((suspEps (m + 2 ^ r.1)).continuous.comp
          (continuous_quot_mk.comp
            (((τ r).continuous.comp heval).prod_mk (continuous_snd.comp continuous_fst))))) }
  let suspF_raw : C(F₀ × unitInterval, F₁) :=
    { toFun := fun y =>
        ⟨ContinuousMap.curry γF_prod y,
         ⟨funext fun r => by
            change T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (τ r (y.1.1 0 r), y.2)))) = b₁ r
            rw [y.1.2.1, hτ_base r, suspEps_basepoint (m + 2 ^ r.1) (one_le_add_right hm) y.2,
              emSpaceCast_basepoint, hT_base r],
          funext fun r => by
            change T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (τ r (y.1.1 1 r), y.2)))) = b₁ r
            rw [y.1.2.2, hτ_base r, suspEps_basepoint (m + 2 ^ r.1) (one_le_add_right hm) y.2,
              emSpaceCast_basepoint, hT_base r]⟩⟩
      continuous_toFun := (ContinuousMap.curry γF_prod).continuous.subtype_mk _ }
  let suspF : C(Suspension F₀, F₁) :=
    { toFun := Quot.lift suspF_raw (by
        intro a b hab
        cases hab with
        | zero γ₁ γ₂ =>
          apply Subtype.ext; ext t r
          change T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (_, 0)))) =
            T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (_, 0))))
          rw [suspEps_pole_zero, suspEps_pole_zero]
        | one γ₁ γ₂ =>
          apply Subtype.ext; ext t r
          change T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (_, 1)))) =
            T r (castR r (suspEps (m + 2 ^ r.1) (Quot.mk SuspRel (_, 1))))
          rw [suspEps_pole_one, suspEps_pole_one])
      continuous_toFun := continuous_quot_lift _ suspF_raw.continuous }
  have hsuspE_mk : ∀ (e : E₀) (s : unitInterval),
      suspE (Quot.mk SuspRel (e, s)) = suspE_raw (e, s) := fun _ _ => rfl
  have hsuspF_mk : ∀ (γ : F₀) (s : unitInterval),
      suspF (Quot.mk SuspRel (γ, s)) = suspF_raw (γ, s) := fun _ _ => rfl
  refine ⟨suspE, suspF, ?_, ?_, ?_⟩
  · have hcomp : (homotopyFiberProj k₁ b₁).comp suspE =
        (suspEps m).comp (suspMap (homotopyFiberProj k₀ b₀)) := by
      ext z; refine Quot.inductionOn z fun ⟨e, s⟩ => ?_
      simp only [ContinuousMap.comp_apply, suspMap, ContinuousMap.coe_mk]
      rw [hsuspE_mk]; rfl
    rw [hcomp, cohomologyMap_comp, LinearMap.comp_apply,
      suspEps_pullback_eq_susp S σ ι m hm, ← hσ.natural _ m hm (ι.ι m)]
  · have hcomm_htpy : ContinuousMap.Homotopic
        (suspE.comp (suspMap (homotopyFiberIncl k₀ (emBasepoint m))))
        ((homotopyFiberIncl k₁ (emBasepoint (m + 1))).comp suspF) := by
      let Γ : C((unitInterval × Suspension F₀) × unitInterval,
          ∀ r : Fin (J + 1), emSpace ((m + 1) + 2 ^ r.1)) :=
        { toFun := fun p =>
            (suspF p.1.2).1 (Set.projIcc (0 : ℝ) 1 zero_le_one ((2 - (p.1.1 : ℝ)) * (p.2 : ℝ)))
          continuous_toFun := by
            have heval : Continuous (fun q : Suspension F₀ × unitInterval => (suspF q.1).1 q.2) :=
              ContinuousEval.continuous_eval.comp
                ((continuous_subtype_val.comp (suspF.continuous.comp continuous_fst)).prod_mk continuous_snd)
            exact shrinkTrailingConst_continuous ⟨_, heval⟩ }
      refine ⟨{
        toFun := fun q =>
          ⟨(emBasepoint (m + 1), ContinuousMap.curry Γ q),
           ⟨by
              change (suspF q.2).1 (Set.projIcc (0 : ℝ) 1 zero_le_one ((2 - (q.1 : ℝ)) * 0)) = b₁
              have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one ((2 - (q.1 : ℝ)) * 0) = 0 := by
                apply Subtype.ext; norm_num [Set.projIcc]
              rw [h0, (suspF q.2).2.1],
            by
              change (suspF q.2).1 (Set.projIcc (0 : ℝ) 1 zero_le_one ((2 - (q.1 : ℝ)) * 1)) = b₁
              have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one ((2 - (q.1 : ℝ)) * 1) = 1 := by
                apply Subtype.ext; simp only [mul_one, Set.coe_projIcc, Set.Icc.coe_one]
                have hge : (1 : ℝ) ≤ 2 - (q.1 : ℝ) := by linarith [q.1.2.2]
                rw [min_eq_left hge, max_eq_right zero_le_one]
              rw [h1, (suspF q.2).2.2]⟩⟩
        continuous_toFun :=
          (continuous_const.prod_mk (ContinuousMap.curry Γ).continuous).subtype_mk _
        map_zero_left := fun z => by
          refine Quot.inductionOn z fun ⟨γ, s⟩ => ?_
          have hE : (suspE.comp (suspMap (homotopyFiberIncl k₀ (emBasepoint m)))) (Quot.mk SuspRel (γ, s)) =
              suspE_raw (homotopyFiberIncl k₀ (emBasepoint m) γ, s) := by
            simp only [ContinuousMap.comp_apply, suspMap, ContinuousMap.coe_mk]
            exact hsuspE_mk _ _
          rw [hE]
          apply Subtype.ext; apply Prod.ext
          · change emBasepoint (m + 1) = suspEps m (Quot.mk SuspRel (emBasepoint m, s))
            rw [suspEps_basepoint m hm s]
          · ext t r
            change (suspF (Quot.mk SuspRel (γ, s))).1
                (Set.projIcc (0 : ℝ) 1 zero_le_one ((2 - (0 : ℝ)) * (t : ℝ))) r =
              concatPathFam (P₂ r) (P₃ r) (hP₂₃ r) ((homotopyFiberIncl k₀ (emBasepoint m) γ, s), t)
            dsimp only [concatPathFam, ContinuousMap.coe_mk]
            by_cases ht : (t : ℝ) ≤ 1 / 2
            · rw [if_pos ht, sub_zero, hsuspF_mk]; rfl
            · rw [if_neg ht, sub_zero]
              have hge : (1 : ℝ) ≤ 2 * (t : ℝ) := by linarith
              have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ)) = 1 := by
                apply Subtype.ext; simp only [Set.coe_projIcc, Set.Icc.coe_one]
                rw [min_eq_left hge, max_eq_right zero_le_one]
              rw [h1]
              have hL : (suspF (Quot.mk SuspRel (γ, s))).1 1 r = b₁ r :=
                congrFun (suspF (Quot.mk SuspRel (γ, s))).2.2 r
              rw [hL]
              exact (hH_base r _ s).symm
        map_one_left := fun z => by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · ext t r
            change (suspF z).1 (Set.projIcc (0 : ℝ) 1 zero_le_one ((2 - (1 : ℝ)) * (t : ℝ))) r =
              (suspF z).1 t r
            have ht : Set.projIcc (0 : ℝ) 1 zero_le_one ((2 - (1 : ℝ)) * (t : ℝ)) = t := by
              simp only [show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
              exact Set.projIcc_of_mem zero_le_one t.2
            rw [ht]
      }⟩
    intro q x
    exact cohomologyMap_homotopic hcomm_htpy q x
  · intro r
    exact kMapSuspLoopCohom S σ hσ ι J m hm b₀ b₁ r (τ r) (T r)
      (hτ_base r) (hT_base r) (hτ_cohom r) (hT_cohom r) suspF (hdeg r)
      (fun γ s t => by rw [hsuspF_mk]; rfl)

/-- Constructs the geometric tower `GenKMapTower` over a shared `sqMap` for any cutoff `J`. -/
theorem genKMapTowerExists (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses)
    (sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r)))
    (hsqMap : ∀ (m : ℕ) (hm : 1 ≤ m) (r : ℕ),
      cohomologyMap (sqMap m hm r) (m + 2 ^ r) (ι.ι (m + 2 ^ r)) = S.sq (2 ^ r) m (ι.ι m))
    (J : ℕ) :
    Nonempty (GenKMapTower S σ ι sqMap J) := by
  have hkMap : ∀ (m : ℕ) (hm : 1 ≤ m) (r : Fin (J + 1)),
      cohomologyMap ((emProdProj m J r).comp (prodSqMap sqMap m hm J)) (m + 2 ^ r.1)
          (ι.ι (m + 2 ^ r.1)) = S.sq (2 ^ r.1) m (ι.ι m) := by
    intro m hm r
    have hcomp : (emProdProj m J r).comp (prodSqMap sqMap m hm J) = sqMap m hm r.1 := by
      ext _; rfl
    rw [hcomp]
    exact hsqMap m hm r.1
  have hstep := fun (m : ℕ) (hm : 1 ≤ m) =>
    genKMapSuspStep S σ hS hσ ι J m hm
      (prodSqMap sqMap m hm J) (prodSqMap sqMap (m + 1) (one_le_add_right hm) J)
      (hkMap m hm) (hkMap (m + 1) (one_le_add_right hm))
  exact ⟨{
    hkMap := hkMap
    base_add_exists := fun m hm {_} _ g₁ g₂ =>
      genKMapBaseAdd S hS ι J m hm (prodSqMap sqMap m hm J) (hkMap m hm) g₁ g₂
    suspE := fun m hm => (hstep m hm).choose
    hsuspE_proj := fun m hm => (hstep m hm).choose_spec.choose_spec.1
    suspF := fun m hm => (hstep m hm).choose_spec.choose
    hsusp_comm := fun m hm => (hstep m hm).choose_spec.choose_spec.2.1
    hsuspF_loop := fun m hm => (hstep m hm).choose_spec.choose_spec.2.2
  }⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenKMapSusp
