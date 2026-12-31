import Mathlib.Topology.CompactOpen
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.K2Model
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.LES
import HopfInvariantOne.Impl.Cohomology.TwoCell.Toolkit
import HopfInvariantOne.Impl.SteenrodMilnor.AdemDecomposable
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.PairRed
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.ProjSurj

/-!
# Stable-Range Cohomology and Fiber-Kernel Characterization for `k = 2`

Adapts `CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Ker.Basic.universalFiberKerZero` to `k = 2`
(`m > 5`, so `m ≥ 6` and `t + 2 ≤ m` for all `1 ≤ t ≤ 4`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.Ker

open scoped Classical
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SteenrodMilnor.AdemDecomposable
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.ProjSurj
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.K2Model

noncomputable section

private lemma act_zero_left {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) {X : Type} [TopologicalSpace X] (m : ℕ)
    (u : SingCohomology X m) : α.act d 0 m u = 0 := by
  have h := hα.act_add d 0 0 m u
  rw [add_zero] at h
  exact add_left_eq_self.mp h.symm

private lemma act_smul_left {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (d : ℕ) (r : ZMod 2) (a : ↥(steenrodDegreePiece d))
    {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m) :
    α.act d (r • a) m u = r • α.act d a m u := by
  fin_cases r
  · simp [act_zero_left hα]
  · simp

private lemma act_eq_of_val_eq {S : SteenrodSquareOperations} (α : SteenrodAction S)
    {d : ℕ} {x y : SteenrodAlgebra} {hx : x ∈ steenrodDegreePiece d}
    {hy : y ∈ steenrodDegreePiece d} (h : x = y)
    {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m) :
    α.act d ⟨x, hx⟩ m u = α.act d ⟨y, hy⟩ m u := by
  have hab : (⟨x, hx⟩ : ↥(steenrodDegreePiece d)) = ⟨y, hy⟩ := Subtype.ext h
  rw [hab]

private lemma sqMonomial_eq_one_of_sum_zero :
    ∀ {I : List ℕ}, I.sum = 0 → sqMonomial I = 1
  | [], _ => rfl
  | a :: rest, h => by
    simp only [List.sum_cons, Nat.add_eq_zero] at h
    simp only [sqMonomial, List.map_cons, List.prod_cons, h.1, sq_zero, one_mul]
    exact sqMonomial_eq_one_of_sum_zero h.2

private lemma steenrodDegreePiece_mul_mem' {a b : ℕ} {x y : SteenrodAlgebra}
    (hx : x ∈ steenrodDegreePiece a) (hy : y ∈ steenrodDegreePiece b) :
    x * y ∈ steenrodDegreePiece (a + b) := by
  refine Submodule.span_induction (p := fun x _ => x * y ∈ steenrodDegreePiece (a + b))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨I, rfl, rfl⟩
    refine Submodule.span_induction (p := fun y _ => sqMonomial I * y ∈ steenrodDegreePiece (I.sum + b))
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨J, rfl, rfl⟩
      have hmul : sqMonomial I * sqMonomial J = sqMonomial (I ++ J) := by
        simp [sqMonomial, List.map_append, List.prod_append]
      rw [hmul, ← List.sum_append]
      exact sqMonomial_mem_degreePiece (I ++ J)
    · dsimp only; rw [mul_zero]; exact Submodule.zero_mem _
    · intro y1 y2 _ _ ih1 ih2; dsimp only; rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
    · intro r y1 _ ih1; dsimp only; rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih1
  · dsimp only; rw [zero_mul]; exact Submodule.zero_mem _
  · intro x1 x2 _ _ ih1 ih2; dsimp only; rw [add_mul]; exact Submodule.add_mem _ ih1 ih2
  · intro r x1 _ ih1; dsimp only; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih1

private lemma act_mul_eq_zero_of_second_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) {a b d : ℕ} (hab : a + b = d)
    {x y : SteenrodAlgebra} (hx : x ∈ steenrodDegreePiece a) (hy : y ∈ steenrodDegreePiece b)
    (hxy : x * y ∈ steenrodDegreePiece d)
    {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m)
    (hy0 : α.act b ⟨y, hy⟩ m u = 0) :
    α.act d ⟨x * y, hxy⟩ m u = 0 := by
  subst hab
  have hmul := hα.act_mul a b ⟨x, hx⟩ ⟨y, hy⟩ m u hxy
  rw [hy0, map_zero] at hmul
  exact (cohomologyCast (by omega : m + (a + b) = (m + b) + a)).injective
    (by rw [map_zero]; exact hmul)

private lemma act_eq_zero_of_lt_pow_two (k : ℕ)
    (S : SteenrodSquareOperations) (α : SteenrodAction S) (hα : SteenrodActionProps S α)
    {X : Type} [TopologicalSpace X] (m : ℕ) (u : SingCohomology X m)
    (hdom : ∀ r : ℕ, r ≤ k → S.sq (2 ^ r) m u = 0) :
    ∀ d : ℕ, 0 < d → d < 2 ^ (k + 1) →
      ∀ x : SteenrodAlgebra, ∀ hx : x ∈ steenrodDegreePiece d,
        α.act d ⟨x, hx⟩ m u = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd0 hdlt
    have hsq : α.act d ⟨sq d, sq_mem_degreePiece d⟩ m u = 0 := by
      by_cases hpow : ∃ r : ℕ, d = 2 ^ r
      · rcases hpow with ⟨r, rfl⟩
        have hrk : r ≤ k := by
          by_contra h; push_neg at h
          have : 2 ^ (k + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) h
          omega
        rw [hα.act_sq]; exact hdom r hrk
      · push_neg at hpow
        have hdec := sq_mem_decomposable_of_not_pow_two d (by omega) hpow
        have hdec_le : steenrodDecomposable d ≤ steenrodDegreePiece d := by
          rw [steenrodDecomposable, Submodule.span_le]
          rintro _ ⟨a, b, _, _, rfl, w, hw, rfl⟩
          exact steenrodDegreePiece_mul_mem' hw (sq_mem_degreePiece b)
        refine Submodule.span_induction
          (p := fun y _ => ∀ hy : y ∈ steenrodDegreePiece d, α.act d ⟨y, hy⟩ m u = 0)
          ?_ ?_ ?_ ?_ hdec (sq_mem_degreePiece d)
        · rintro _ ⟨a, b, ha0, hb0, hab, w, hw, rfl⟩ hwb
          exact act_mul_eq_zero_of_second_zero hα hab hw (sq_mem_degreePiece b) hwb m u
            (ih b (by omega) hb0 (by omega) (Specs.SteenrodAlgebra.sq b) (sq_mem_degreePiece b))
        · intro hy; exact act_zero_left hα d m u
        · intro y1 y2 hy1_dec hy2_dec ih1 ih2 hy12
          have hval : (⟨y1 + y2, hy12⟩ : ↥(steenrodDegreePiece d)) =
              ⟨y1, hdec_le hy1_dec⟩ + ⟨y2, hdec_le hy2_dec⟩ := rfl
          rw [hval, hα.act_add, ih1 (hdec_le hy1_dec), ih2 (hdec_le hy2_dec), add_zero]
        · intro r y1 hy1_dec ih1 hry1
          have hval : (⟨r • y1, hry1⟩ : ↥(steenrodDegreePiece d)) =
              r • ⟨y1, hdec_le hy1_dec⟩ := rfl
          rw [hval, act_smul_left hα, ih1 (hdec_le hy1_dec), smul_zero]
    have hmon : ∀ I : List ℕ, I.sum = d →
        ∀ hI : sqMonomial I ∈ steenrodDegreePiece d, α.act d ⟨sqMonomial I, hI⟩ m u = 0 := by
      intro I
      induction I with
      | nil => intro h; simp at h; omega
      | cons a rest ihL =>
        intro hsum hI
        simp only [List.sum_cons] at hsum
        by_cases ha0 : a = 0
        · subst ha0
          have heq : sqMonomial (0 :: rest) = sqMonomial rest := by simp [sqMonomial, sq_zero]
          have hrest_mem : sqMonomial rest ∈ steenrodDegreePiece d :=
            (by omega : rest.sum = d) ▸ sqMonomial_mem_degreePiece rest
          rw [act_eq_of_val_eq α (hy := hrest_mem) heq m u]
          exact ihL (by omega) hrest_mem
        · by_cases hrest0 : rest.sum = 0
          · have heq : sqMonomial (a :: rest) = Specs.SteenrodAlgebra.sq d := by
              simp only [sqMonomial, List.map_cons, List.prod_cons]
              rw [show (rest.map Specs.SteenrodAlgebra.sq).prod = sqMonomial rest from rfl,
                  sqMonomial_eq_one_of_sum_zero hrest0, mul_one, (by omega : a = d)]
            rw [act_eq_of_val_eq α (hy := sq_mem_degreePiece d) heq m u]
            exact hsq
          · have hmul_eq : sqMonomial (a :: rest) = Specs.SteenrodAlgebra.sq a * sqMonomial rest := rfl
            have hmul_mem : Specs.SteenrodAlgebra.sq a * sqMonomial rest ∈ steenrodDegreePiece d :=
              hmul_eq ▸ hI
            rw [act_eq_of_val_eq α (hy := hmul_mem) hmul_eq m u]
            exact act_mul_eq_zero_of_second_zero hα hsum (sq_mem_degreePiece a)
              (sqMonomial_mem_degreePiece rest) hmul_mem m u
              (ih rest.sum (by omega) (by omega) (by omega)
                (sqMonomial rest) (sqMonomial_mem_degreePiece rest))
    intro x hx
    refine Submodule.span_induction (p := fun x hx => α.act d ⟨x, hx⟩ m u = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨I, rfl, rfl⟩; exact hmon I rfl (sqMonomial_mem_degreePiece I)
    · exact act_zero_left hα d m u
    · intro x1 x2 hx1 hx2 ih1 ih2
      have hval : (⟨x1 + x2, Submodule.add_mem _ hx1 hx2⟩ : ↥(steenrodDegreePiece d)) =
          ⟨x1, hx1⟩ + ⟨x2, hx2⟩ := rfl
      rw [hval, hα.act_add, ih1, ih2, add_zero]
    · intro r x1 hx1 ih1
      have hval : (⟨r • x1, Submodule.smul_mem _ r hx1⟩ : ↥(steenrodDegreePiece d)) =
          r • ⟨x1, hx1⟩ := rfl
      rw [hval, act_smul_left hα, ih1, smul_zero]

private lemma ker_sub_range_proj {m J : ℕ} (hm : 2 ≤ m)
    (kMap : C(emSpace m, ∀ r : Fin (J + 1), emSpace (m + 2 ^ r.1)))
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2 * (m - 1))
    (x : SingCohomology (HomotopyFiber kMap (kMap (emBasepoint m))) q)
    (hx : cohomologyMap (homotopyFiberIncl kMap (emBasepoint m)) q x = 0) :
    ∃ z : SingCohomology (emSpace m) q,
      x = cohomologyMap (homotopyFiberProj kMap (kMap (emBasepoint m))) q z := by
  let x₀ := emBasepoint m
  let b₀ := kMap x₀
  let E := HomotopyFiber kMap b₀
  let p := homotopyFiberProj kMap b₀
  let F : Set E := p ⁻¹' {x₀}
  have hB : IsNConnected (m - 1) (emSpace m) := isNConnected_emSpace m (by omega)
  have hK : IsNConnected (m - 1) (∀ j : Fin (J + 1), emSpace (m + 2 ^ j.1)) := by
    refine isNConnected_pi fun j => ?_
    have hpow : 1 ≤ 2 ^ j.1 := Nat.two_pow_pos j.1
    exact isNConnected_mono (by omega : m - 1 ≤ m + 2 ^ j.1 - 1)
      (isNConnected_emSpace (m + 2 ^ j.1) (by omega))
  let toLoop : C(↥F, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace
      (∀ j : Fin (J + 1), emSpace (m + 2 ^ j.1)) b₀) :=
    ⟨fun e => ⟨e.1.1.2, ⟨e.1.2.1, e.1.2.2.trans (congrArg kMap e.2)⟩⟩,
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  have hfact : (homotopyFiberIncl kMap x₀).comp toLoop = subtypeIncl F := by
    apply ContinuousMap.ext; intro e
    apply Subtype.ext; apply Prod.ext
    · exact e.2.symm
    · rfl
  have hx_F : cohomologyMap (subtypeIncl F) q x = 0 := by
    rw [← hfact, cohomologyMap_comp, LinearMap.comp_apply, hx, map_zero]
  have hx_mem : x ∈ LinearMap.range (relToAbsMap E F q) := by
    rw [les_range_relToAbs HopfInvariantOne.Impl.Cohomology.PairLES.bundle E F q, LinearMap.mem_ker]
    exact hx_F
  obtain ⟨u, hu⟩ := hx_mem
  have hq_succ : (q - 1) + 1 = q := by omega
  have hsurj : Function.Surjective (relCohomologyMap p (Set.mapsTo_preimage p {x₀}) q) := by
    rw [← hq_succ]
    exact homotopyFiberProj_relCohomologyMap_surjective (m - 1) (by omega) hB hK kMap x₀
      (r := q - 1) (by omega)
  obtain ⟨v, hv⟩ := hsurj u
  refine ⟨relToAbsMap (emSpace m) {x₀} q v, ?_⟩
  have hnat : ∀ (d : ℕ) (w : RelSingCohomology (emSpace m) {x₀} d),
      cohomologyMap p d (relToAbsMap (emSpace m) {x₀} d w) =
      relToAbsMap E F d (relCohomologyMap p (Set.mapsTo_preimage p {x₀}) d w) := by
    intro d w; cases d with
    | zero => rfl
    | succ r => obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ w; rfl
  symm; rw [hnat q v, hv, hu]

private lemma cohomologyMap_const_eq_zero' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y₀ : Y) {q : ℕ} (hq : 1 ≤ q) (z : SingCohomology Y q) :
    cohomologyMap (ContinuousMap.const X y₀) q z = 0 := by
  have hfact : ContinuousMap.const X y₀ =
      (ContinuousMap.const PUnit.{1} y₀).comp (ContinuousMap.const X PUnit.unit) := rfl
  rw [hfact, cohomologyMap_comp, LinearMap.comp_apply]
  haveI : Subsingleton (SingCohomology PUnit.{1} q) := punit_H_subsingleton q hq
  rw [Subsingleton.elim (cohomologyMap (ContinuousMap.const PUnit.{1} y₀) q z) 0, map_zero]

private def hofib_kMap_comp_proj_nullhomotopy {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (kMap : C(B, K)) (x₀ : B) :
    ContinuousMap.Homotopy
      (ContinuousMap.const (HomotopyFiber kMap (kMap x₀)) (kMap x₀))
      (kMap.comp (homotopyFiberProj kMap (kMap x₀))) where
  toFun := fun q => q.2.1.2 q.1
  continuous_toFun :=
    ContinuousEval.continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prod_mk continuous_fst)
  map_zero_left := fun e => e.2.1
  map_one_left := fun e => e.2.2

/-- Stable-range fiber-kernel characterization for `k = 2` and `m > 5`. -/
theorem universalFiberKerZeroK2
    (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    (ι : EMFundClasses) (d : StdCycle S α 2) (m : ℕ) (hm : 5 < m)
    (td : TwoStageUniversalData S α σ ι d m (by omega)) :
    let E := HomotopyFiber td.kMap (td.kMap (emBasepoint m))
    let p := homotopyFiberProj td.kMap (td.kMap (emBasepoint m))
    let i := homotopyFiberIncl td.kMap (emBasepoint m)
    (∀ x : SingCohomology E 0, x ∈ Submodule.span (ZMod 2) {cohomologyOne E}) ∧
    (∀ q : ℕ, 1 ≤ q → q < m → Subsingleton (SingCohomology E q)) ∧
    (∀ x : SingCohomology E m, cohomologyMap i m x = 0 →
      x ∈ Submodule.span (ZMod 2) {cohomologyMap p m (ι.ι m)}) ∧
    (∀ q : ℕ, m < q → q ≤ m + 4 →
      ∀ x : SingCohomology E q, cohomologyMap i q x = 0 → x = 0) := by
  let kMap := td.kMap
  let E := HomotopyFiber kMap (kMap (emBasepoint m))
  let p := homotopyFiberProj kMap (kMap (emBasepoint m))
  have hE : IsNConnected (m - 1) E := isNConnected_twoStage (by omega) kMap
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    haveI : PathConnectedSpace E := hE.1
    obtain ⟨c, rfl⟩ := exists_smul_cohomologyOne_of_pathConnected x
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
  · intro q hq1 hqm
    exact connectedCohomologyVanishing (m - 1) E hE q hq1 (by omega)
  · intro x hx
    obtain ⟨z, rfl⟩ := ker_sub_range_proj (by omega) kMap (by omega) (by omega) x hx
    rcases (emSimpCohoAndNorm.1 m (by omega)).2 (geomRealUnitCohom (emSimpSet m) m z) with h0 | h1
    · have hz0 : z = 0 := (geomRealCohomIso (emSimpSet m) m).1 (by rw [h0, map_zero])
      rw [hz0, map_zero]; exact Submodule.zero_mem _
    · have hz1 : z = ι.ι m := (geomRealCohomIso (emSimpSet m) m).1 (by rw [h1, ι.hι m])
      rw [hz1]; exact Submodule.subset_span (Set.mem_singleton _)
  · intro q hqm hqhi x hx
    obtain ⟨t, rfl⟩ : ∃ t, q = m + t := ⟨q - m, by omega⟩
    obtain ⟨z, rfl⟩ := ker_sub_range_proj (by omega) kMap (by omega) (by omega) x hx
    obtain ⟨a, rfl⟩ := stableEMSpan S α hS hα ι t m (by omega) (by omega) z
    have hdom : ∀ r : ℕ, r ≤ 2 → S.sq (2 ^ r) m (cohomologyMap p m (ι.ι m)) = 0 := by
      intro r hrk
      let r' : Fin (d.J + 1) := ⟨r, by have := d.hJk; omega⟩
      have hsq_eq : S.sq (2 ^ r) m (cohomologyMap p m (ι.ι m)) =
          cohomologyMap (((emProdProj m d.J r').comp kMap).comp p) (m + 2 ^ r)
            (ι.ι (m + 2 ^ r)) := by
        rw [hS.natural (2 ^ r) p m (ι.ι m), ← td.hkMap r',
          cohomologyMap_comp p ((emProdProj m d.J r').comp kMap) (m + 2 ^ r), LinearMap.comp_apply]
      rw [hsq_eq]
      have hhom : cohomologyMap (((emProdProj m d.J r').comp kMap).comp p) (m + 2 ^ r) =
          cohomologyMap (ContinuousMap.const E (kMap (emBasepoint m) r')) (m + 2 ^ r) := by
        symm
        exact homotopy_invariance
          { toFun := fun q => (emProdProj m d.J r') ((hofib_kMap_comp_proj_nullhomotopy kMap (emBasepoint m)) q)
            continuous_toFun := (emProdProj m d.J r').continuous.comp
              (hofib_kMap_comp_proj_nullhomotopy kMap (emBasepoint m)).continuous
            map_zero_left := fun e => by
              change (emProdProj m d.J r') (e.1.2 0) = kMap (emBasepoint m) r'
              rw [e.2.1]; rfl
            map_one_left := fun e => by
              change (emProdProj m d.J r') (e.1.2 1) = kMap (p e) r'
              rw [e.2.2]; rfl }
          (m + 2 ^ r)
      rw [hhom]
      exact cohomologyMap_const_eq_zero' (kMap (emBasepoint m) r')
        (by have := Nat.two_pow_pos r; omega) (ι.ι (m + 2 ^ r))
    rw [← hα.act_natural]
    exact act_eq_zero_of_lt_pow_two 2 S α hα m (cohomologyMap p m (ι.ι m)) hdom t (by omega)
      (by norm_num; omega) a.1 a.2

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValK2Vanish.Ker
