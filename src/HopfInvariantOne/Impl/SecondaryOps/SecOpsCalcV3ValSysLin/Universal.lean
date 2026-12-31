import HopfInvariantOne.Specs.SecOpsSysValSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValSysLin.Indet
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValSysLin.Fiber
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.EMSpan.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidStep.EMSpan

/-!
# Stable-Range Serre Exactness, CW Lifting, and Fixed-Degree Linearity
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValSysLin.Universal

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.Chapter4V2SecOpsAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsSysValSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.EMSpan.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidStep.EMSpan
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValSysLin.Indet
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValSysLin.Fiber

noncomputable section

/-- Stable-range Serre exactness `ker(i_m^*) ⊆ im(p_m^*)` for `prodSqMap` in degree `m + N`. -/
lemma serre_ker_sub_im_prodSq
    (sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r)))
    (k m N : ℕ) (hm : N + 4 ≤ m)
    (x : SingCohomology
      (HomotopyFiber (prodSqMap sqMap m (by omega) k)
        (prodSqMap sqMap m (by omega) k (emBasepoint m)))
      (m + N))
    (hx : cohomologyMap (homotopyFiberIncl (prodSqMap sqMap m (by omega) k) (emBasepoint m))
        (m + N) x = 0) :
    ∃ w : SingCohomology (emSpace m) (m + N),
      cohomologyMap (homotopyFiberProj (prodSqMap sqMap m (by omega) k)
        (prodSqMap sqMap m (by omega) k (emBasepoint m))) (m + N) w = x := by
  have hm1 : 1 ≤ m := by omega
  have hn : 1 ≤ m - 1 := by omega
  let kMap := prodSqMap sqMap m hm1 k
  let x₀ := emBasepoint m
  let b₀ := kMap x₀
  let E := HomotopyFiber kMap b₀
  let p := homotopyFiberProj kMap b₀
  let F : Set E := p ⁻¹' {x₀}
  have hB : IsNConnected (m - 1) (emSpace m) := isNConnected_emSpace m hm1
  have hK : IsNConnected (m - 1) (∀ j : Fin (k + 1), emSpace (m + 2 ^ j.1)) := by
    refine isNConnected_pi fun j => ?_
    have hpos := Nat.two_pow_pos j.1
    exact isNConnected_mono (by omega : m - 1 ≤ m + 2 ^ j.1 - 1)
      (isNConnected_emSpace (m + 2 ^ j.1) (by omega))
  let toLoop : C(↥F, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace
      (∀ j : Fin (k + 1), emSpace (m + 2 ^ j.1)) b₀) :=
    ⟨fun e => ⟨e.1.1.2, ⟨e.1.2.1, e.1.2.2.trans (congrArg kMap e.2)⟩⟩,
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  have hfact : (homotopyFiberIncl kMap x₀).comp toLoop = subtypeIncl F := by
    apply ContinuousMap.ext; intro e
    apply Subtype.ext; apply Prod.ext
    · exact e.2.symm
    · rfl
  have hx_F : cohomologyMap (subtypeIncl F) (m + N) x = 0 := by
    rw [← hfact, cohomologyMap_comp, LinearMap.comp_apply, hx, map_zero]
  have hx_mem : x ∈ LinearMap.range (relToAbsMap E F (m + N)) := by
    rw [les_range_relToAbs HopfInvariantOne.Impl.Cohomology.PairLES.bundle E F (m + N),
      LinearMap.mem_ker]
    exact hx_F
  obtain ⟨u, hu⟩ := hx_mem
  have hq_eq : m + N = (m + N - 1) + 1 := by omega
  have hq_le : (m + N - 1) + 1 ≤ 2 * (m - 1) := by omega
  have hsurj : Function.Surjective
      (relCohomologyMap p (Set.mapsTo_preimage p {x₀}) (m + N)) := by
    rw [hq_eq]
    exact homotopyFiberProj_relCohomologyMap_surjective (m - 1) hn hB hK kMap x₀ hq_le
  obtain ⟨v, hv⟩ := hsurj u
  refine ⟨relToAbsMap (emSpace m) {x₀} (m + N) v, ?_⟩
  have hnat : ∀ (q : ℕ) (w : RelSingCohomology (emSpace m) {x₀} q),
      cohomologyMap p q (relToAbsMap (emSpace m) {x₀} q w) =
      relToAbsMap E F q (relCohomologyMap p (Set.mapsTo_preimage p {x₀}) q w) := by
    intro q w
    cases q with
    | zero => rfl
    | succ r =>
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rfl
  rw [hnat (m + N) v, hv, hu]

private lemma homotopic_const_of_pathConnected {Y Z : Type}
    [TopologicalSpace Y] [TopologicalSpace Z] [PathConnectedSpace Z] (z₀ z₁ : Z) :
    ContinuousMap.Homotopic (ContinuousMap.const Y z₀) (ContinuousMap.const Y z₁) :=
  let γ : Path z₀ z₁ := PathConnectedSpace.somePath z₀ z₁
  ⟨{ toFun := fun p => γ p.1
     continuous_toFun := γ.continuous.comp continuous_fst
     map_zero_left := fun _ => γ.source
     map_one_left := fun _ => γ.target }⟩

/-- CW-approximation lifting into `HomotopyFiber (prodSqMap U.sqMap m hm k)`. -/
lemma lift_exists_prodSq
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) {ι : EMFundClasses} (U : UniversalCosetSystem S α σ ι)
    (k m : ℕ) (hm : 1 ≤ m)
    {X : Type} [TopologicalSpace X] (u : SingCohomology X m) (hu : InDomain S k m u) :
    ∃ g : C(GeomReal (singSimpSet X),
        HomotopyFiber (prodSqMap U.sqMap m hm k)
          (prodSqMap U.sqMap m hm k (emBasepoint m))),
      cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m) =
        cohomologyMap (geomRealCounit X) m u := by
  let kMap := prodSqMap U.sqMap m hm k
  obtain ⟨φ, hφ⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm.2
      m hm u
  let f : C(GeomReal (singSimpSet X), emSpace m) := geomRealMap φ
  have hf : cohomologyMap f m (ι.ι m) = cohomologyMap (geomRealCounit X) m u := by
    apply (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
      (singSimpSet X) m).1
    rw [geomRealUnitCohom_natural, ι.hι m, hφ, geomRealUnitCohom_counit]
  have hcoord : ∀ j : Fin (k + 1),
      ContinuousMap.Homotopic
        (ContinuousMap.const (GeomReal (singSimpSet X)) (kMap (emBasepoint m) j))
        ((emProdProj m k j).comp (kMap.comp f)) := by
    intro j
    have hq : 1 ≤ m + 2 ^ j.1 := le_trans hm (Nat.le_add_right m (2 ^ j.1))
    have hzero :
        cohomologyMap ((emProdProj m k j).comp (kMap.comp f)) (m + 2 ^ j.1)
          (ι.ι (m + 2 ^ j.1)) = 0 := by
      have hcomp : (emProdProj m k j).comp (kMap.comp f) = (U.sqMap m hm j.1).comp f := rfl
      rw [hcomp, cohomologyMap_comp, LinearMap.comp_apply, U.hsqMap m hm j.1,
        ← hS.natural (2 ^ j.1) f m (ι.ι m), hf,
        hS.natural (2 ^ j.1) (geomRealCounit X) m u, hu j.1 (Nat.lt_succ_iff.mp j.2), map_zero]
    have hnull :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic.emNullhomotopicOfZero
        ι (m + 2 ^ j.1) hq (singSimpSet X) ((emProdProj m k j).comp (kMap.comp f)) hzero
    haveI : PathConnectedSpace (emSpace (m + 2 ^ j.1)) :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic.emSpaceHomotopy.1
        (m + 2 ^ j.1) hq
    exact (homotopic_const_of_pathConnected (kMap (emBasepoint m) j)
      (emBasepoint (m + 2 ^ j.1))).trans hnull.symm
  let H : ∀ j : Fin (k + 1),
      ContinuousMap.Homotopy
        (ContinuousMap.const (GeomReal (singSimpSet X)) (kMap (emBasepoint m) j))
        ((emProdProj m k j).comp (kMap.comp f)) :=
    fun j => Classical.choice (hcoord j)
  let Hprod : C(GeomReal (singSimpSet X) × unitInterval,
      ∀ j : Fin (k + 1), emSpace (m + 2 ^ j.1)) :=
    ⟨fun p j => (H j) (p.2, p.1),
      continuous_pi fun j => (H j).continuous.comp (continuous_snd.prod_mk continuous_fst)⟩
  let pathMap : C(GeomReal (singSimpSet X),
      C(unitInterval, ∀ j : Fin (k + 1), emSpace (m + 2 ^ j.1))) :=
    ContinuousMap.curry Hprod
  let g : C(GeomReal (singSimpSet X), HomotopyFiber kMap (kMap (emBasepoint m))) :=
    { toFun := fun y =>
        ⟨(f y, pathMap y),
          ⟨funext fun j => (H j).map_zero_left y, funext fun j => (H j).map_one_left y⟩⟩
      continuous_toFun := (f.continuous.prod_mk pathMap.continuous).subtype_mk _ }
  refine ⟨g, ?_⟩
  have hproj : (homotopyFiberProj kMap (kMap (emBasepoint m))).comp g = f := by
    ext y; rfl
  rw [hproj, hf]

/-- At any stable degree `m ≥ 2^{k+1} + 4`, there exists a primary operation `c ∈ A_{2^{k+1}}`
satisfying the linearity congruence modulo `linIndet` in degree `m`. -/
lemma exists_c_at_degree
    {S : SteenrodSquareOperations} {α : SteenrodAction S} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ)
    {ι : EMFundClasses} (U : UniversalCosetSystem S α σ ι)
    (k : ℕ) (hk : 3 ≤ k) (d : SyzygyData S α k) (hrel : RelOf S α d)
    (m : ℕ) (hm : 2 ^ (k + 1) + 4 ≤ m) :
    ∃ (c : SteenrodAlgebra) (hc : c ∈ steenrodDegreePiece (2 ^ (k + 1))),
      ∀ {X : Type} [TopologicalSpace X] (u : SingCohomology X m),
        (∀ p : PairIdx k, InDomain S p.1.2.val m u) →
        cohomologyCast (by rfl : m + 2 ^ (k + 1) = m + ((2 ^ (k + 1) + 1) - 1))
            (α.act (2 ^ (k + 1)) ⟨c, hc⟩ m u) -
          cosetLinSum S α σ ι U d hrel m u ∈ linIndet S α d m := by
  have h2p : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
  have hm1 : 1 ≤ m := by omega
  have hfib : cohomologyMap (homotopyFiberIncl (prodSqMap U.sqMap m hm1 k) (emBasepoint m))
      (m + 2 ^ (k + 1)) (psiM U d hrel m hm1) = 0 :=
    psiM_fiber_eq_zero hα hσ U d hrel m hm1
  obtain ⟨w, hw⟩ := serre_ker_sub_im_prodSq U.sqMap k m (2 ^ (k + 1)) hm (psiM U d hrel m hm1) hfib
  obtain ⟨c, hc, hwc⟩ := emSpace_stable_span auxStableEMSpan hS hα hσ ι
    (by omega : 2 ≤ m) h2p (by omega : 2 ^ (k + 1) ≤ m - 1) w
  refine ⟨c, hc, fun {X} _ u hu => ?_⟩
  have huk : InDomain S k m u := hu (pair0k hk)
  obtain ⟨g, hg⟩ := lift_exists_prodSq hS U k m hm1 u huk
  refine mem_linIndet_of_counit hα d m ?_
  have hnat := cosetLinSum_natural hα U d hrel (geomRealCounit X) m u hu
  have hgoal :
      cohomologyCast (by rfl : m + 2 ^ (k + 1) = m + ((2 ^ (k + 1) + 1) - 1))
          (α.act (2 ^ (k + 1)) ⟨c, hc⟩ m (cohomologyMap (geomRealCounit X) m u)) -
        cosetLinSum S α σ ι U d hrel m (cohomologyMap (geomRealCounit X) m u) ∈
      linIndet S α d m := by
    rw [← hg]
    have hact_eq :
        cohomologyCast (by rfl : m + 2 ^ (k + 1) = m + ((2 ^ (k + 1) + 1) - 1))
            (α.act (2 ^ (k + 1)) ⟨c, hc⟩ m
              (cohomologyMap ((homotopyFiberProj (prodSqMap U.sqMap m hm1 k)
                (prodSqMap U.sqMap m hm1 k (emBasepoint m))).comp g) m (ι.ι m))) =
          cohomologyMap g (m + ((2 ^ (k + 1) + 1) - 1)) (psiM U d hrel m hm1) := by
      change α.act (2 ^ (k + 1)) ⟨c, hc⟩ m
          (cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m)) =
        cohomologyMap g (m + 2 ^ (k + 1)) (psiM U d hrel m hm1)
      rw [hα.act_natural, ← hwc, cohomologyMap_comp, LinearMap.comp_apply, hw]
    rw [hact_eq]
    have hdiff :
        cohomologyMap g (m + ((2 ^ (k + 1) + 1) - 1)) (psiM U d hrel m hm1) -
          cosetLinSum S α σ ι U d hrel m
            (cohomologyMap ((homotopyFiberProj _ _).comp g) m (ι.ι m)) =
        ∑ p : PairIdx k,
          cohomologyCast (by have h1 := d.hN1 p; have h2 := d.hQ p; omega)
            (α.act (2 ^ (k + 1) + 1 - pairDeg p) ⟨d.a p, d.ha p⟩ (m + (pairDeg p - 1))
              (-(
                (U.genOp (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)).op.val m
                  (cohomologyMap ((homotopyFiberProj _ _).comp
                    ((forgetHofib U.sqMap m hm1 (Nat.lt_succ_iff.mp p.1.2.isLt)).comp g)) m (ι.ι m)) -
                cohomologyMap ((forgetHofib U.sqMap m hm1 (Nat.lt_succ_iff.mp p.1.2.isLt)).comp g)
                  (m + (pairDeg p - 1))
                  ((U.genOp (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)).univ m hm1).φ))) := by
      unfold psiM cosetLinSum cosetLinTerm
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hpull :
          cohomologyMap g (m + (pairDeg p - 1))
              (cohomologyMap (forgetHofib U.sqMap m hm1 (Nat.lt_succ_iff.mp p.1.2.isLt))
                (m + (pairDeg p - 1))
                ((U.genOp (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)).univ m hm1).φ) =
            cohomologyMap ((forgetHofib U.sqMap m hm1 (Nat.lt_succ_iff.mp p.1.2.isLt)).comp g)
              (m + (pairDeg p - 1))
              ((U.genOp (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)).univ m hm1).φ :=
        congrArg
          (fun L => L ((U.genOp (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)).univ m hm1).φ)
          (cohomologyMap_comp g (forgetHofib U.sqMap m hm1 (Nat.lt_succ_iff.mp p.1.2.isLt)) (m + (pairDeg p - 1))).symm
      rw [cohomologyMap_cast, ← hα.act_natural, hpull, ← map_sub, ← map_sub]
      congr 1
      have hproj :
          (homotopyFiberProj (prodSqMap U.sqMap m hm1 p.1.2.val)
            (prodSqMap U.sqMap m hm1 p.1.2.val (emBasepoint m))).comp
            ((forgetHofib U.sqMap m hm1 (Nat.lt_succ_iff.mp p.1.2.isLt)).comp g) =
          (homotopyFiberProj (prodSqMap U.sqMap m hm1 k)
            (prodSqMap U.sqMap m hm1 k (emBasepoint m))).comp g := rfl
      rw [hproj]
      congr 1
      abel
    rw [hdiff]
    exact mem_linIndet_of_terms d m _ fun p =>
      Submodule.neg_mem _
        ((U.genOp (d.Z p) (pairDeg p) (d.hN p) p.1.2.val (d.hcut p) (d.hz p) (hrel p)).compat
          m hm1 ((forgetHofib U.sqMap m hm1 (Nat.lt_succ_iff.mp p.1.2.isLt)).comp g))
  have hrewrite :
      cohomologyMap (geomRealCounit X) (m + ((2 ^ (k + 1) + 1) - 1))
          (cohomologyCast (by rfl : m + 2 ^ (k + 1) = m + ((2 ^ (k + 1) + 1) - 1))
              (α.act (2 ^ (k + 1)) ⟨c, hc⟩ m u) -
            cosetLinSum S α σ ι U d hrel m u) =
        (cohomologyCast (by rfl : m + 2 ^ (k + 1) = m + ((2 ^ (k + 1) + 1) - 1))
            (α.act (2 ^ (k + 1)) ⟨c, hc⟩ m (cohomologyMap (geomRealCounit X) m u)) -
          cosetLinSum S α σ ι U d hrel m (cohomologyMap (geomRealCounit X) m u)) +
        (cosetLinSum S α σ ι U d hrel m (cohomologyMap (geomRealCounit X) m u) -
          cohomologyMap (geomRealCounit X) (m + ((2 ^ (k + 1) + 1) - 1))
            (cosetLinSum S α σ ι U d hrel m u)) := by
    rw [map_sub, cohomologyMap_cast, ← hα.act_natural]
    abel
  rw [hrewrite]
  exact Submodule.add_mem _ hgoal hnat

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValSysLin.Universal
