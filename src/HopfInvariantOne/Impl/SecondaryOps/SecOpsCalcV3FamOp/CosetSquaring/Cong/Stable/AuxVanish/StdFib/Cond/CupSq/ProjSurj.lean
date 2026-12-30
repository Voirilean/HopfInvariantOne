import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.LES
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Fiber.Basic

/-!
# General Two-Stage Postnikov Space Construction, Surjectivity, Connectivity, and Künneth Span

Constructs the general two-stage classifying map `k₁'` over `K(ℤ₂, m)` realizing
`(Sq^{2^0}, ..., Sq^{2^r})`, proves `(m - 1)`-connectedness, Künneth cross-product spanning
on `E₁' × E₁'`, and surjectivity of `forgetLast^* : H^q(E₁; ℤ₂) → H^q(E₁'; ℤ₂)` in the
range `1 ≤ q ≤ min (m + 2^r - 2) (2 * (m - 1))`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.ProjSurj

open scoped Classical
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth

noncomputable section

private def simpMapComp {S T U : SimpSet} (ψ : SimpMap T U) (φ : SimpMap S T) : SimpMap S U where
  toFun n x := ψ.toFun n (φ.toFun n x)
  naturality α x := by dsimp only; rw [φ.naturality, ψ.naturality]

private lemma simpCohomologyMap_comp {S T U : SimpSet} (ψ : SimpMap T U) (φ : SimpMap S T)
    (q : ℕ) (x : SimpCohomology U q) :
    simpCohomologyMap (simpMapComp ψ φ) q x =
      simpCohomologyMap φ q (simpCohomologyMap ψ q x) := by
  cases q with
  | zero => apply Subtype.ext; ext s; rfl
  | succ q => refine Submodule.Quotient.induction_on _ x fun c => rfl

private lemma exists_kMap_coord (S : SteenrodSquareOperations) (ι : EMFundClasses)
    (m : ℕ) (hm : 1 ≤ m) (j : ℕ) :
    ∃ f : C(emSpace m, emSpace (m + 2 ^ j)),
      cohomologyMap f (m + 2 ^ j) (ι.ι (m + 2 ^ j)) = S.sq (2 ^ j) m (ι.ι m) := by
  have hq : 1 ≤ m + 2 ^ j := Nat.le_add_right_of_le hm
  obtain ⟨φ, hφ⟩ := rep_by_simpMap (m + 2 ^ j) hq (S.sq (2 ^ j) m (ι.ι m))
  let ψ : SimpMap (emSimpSet m) (emSimpSet (m + 2 ^ j)) :=
    simpMapComp φ (geomRealUnit (emSimpSet m))
  refine ⟨geomRealMap ψ, ?_⟩
  apply (geomRealCohomIso (emSimpSet m) (m + 2 ^ j)).1
  rw [geomRealUnitCohom_natural, ι.hι (m + 2 ^ j), simpCohomologyMap_comp, hφ]
  rfl

/-- Builds a geometric classifying map `K(ℤ₂, m) → ∏_{j ≤ J} K(ℤ₂, m + 2^j)` realizing `Sq^{2^j}`. -/
def buildKMapGeneral (S : SteenrodSquareOperations) (ι : EMFundClasses)
    (m : ℕ) (hm : 1 ≤ m) (J : ℕ) :
    C(emSpace m, ∀ j : Fin (J + 1), emSpace (m + 2 ^ j.1)) where
  toFun x j := Classical.choose (exists_kMap_coord S ι m hm j.1) x
  continuous_toFun :=
    continuous_pi fun j => (Classical.choose (exists_kMap_coord S ι m hm j.1)).continuous

lemma buildKMapGeneral_spec (S : SteenrodSquareOperations) (ι : EMFundClasses)
    (m : ℕ) (hm : 1 ≤ m) (J : ℕ) (j : Fin (J + 1)) :
    cohomologyMap ((emProdProj m J j).comp (buildKMapGeneral S ι m hm J)) (m + 2 ^ j.1)
        (ι.ι (m + 2 ^ j.1)) =
      S.sq (2 ^ j.1) m (ι.ι m) := by
  have hcomp :
      (emProdProj m J j).comp (buildKMapGeneral S ι m hm J) =
        Classical.choose (exists_kMap_coord S ι m hm j.1) := by
    ext x; rfl
  rw [hcomp]
  exact Classical.choose_spec (exists_kMap_coord S ι m hm j.1)

/-- Connectivity of a two-stage Postnikov space `HomotopyFiber k _` over `emSpace m` (`m ≥ 2`). -/
lemma isNConnected_twoStage {m J : ℕ} (hm : 2 ≤ m)
    (k : C(emSpace m, ∀ j : Fin (J + 1), emSpace (m + 2 ^ j.1))) :
    IsNConnected (m - 1) (HomotopyFiber k (k (emBasepoint m))) := by
  have hB : IsNConnected (m - 1) (emSpace m) := isNConnected_emSpace m (by omega)
  have hK : IsNConnected m (∀ j : Fin (J + 1), emSpace (m + 2 ^ j.1)) := by
    refine isNConnected_pi fun j => ?_
    have hpow : 1 ≤ 2 ^ j.1 := Nat.two_pow_pos j.1
    exact isNConnected_mono (by omega : m ≤ m + 2 ^ j.1 - 1)
      (isNConnected_emSpace (m + 2 ^ j.1) (by omega))
  exact isNConnected_homotopyFiber (n := m) (by omega) hB hK k (emBasepoint m)

/-- Künneth cross-product spanning on `E × E` for any two-stage Postnikov space `E` over `emSpace m`. -/
lemma twoStage_kunnethSpan {m J : ℕ} (hm : 2 ≤ m)
    (k : C(emSpace m, ∀ j : Fin (J + 1), emSpace (m + 2 ^ j.1))) (N : ℕ) :
    crossProdSpan (HomotopyFiber k (k (emBasepoint m)))
      (HomotopyFiber k (k (emBasepoint m))) N = ⊤ := by
  haveI : PathConnectedSpace (∀ j : Fin (J + 1), emSpace (m + 2 ^ j.1)) := by
    refine ⟨⟨fun j => emBasepoint (m + 2 ^ j.1)⟩, fun x y => ?_⟩
    let γ : ∀ j : Fin (J + 1), Path (x j) (y j) :=
      fun j => ((emSpacePathConn (m + 2 ^ j.1) (by have := Nat.two_pow_pos j.1; omega)).joined
        (x j) (y j)).somePath
    exact ⟨⟨⟨fun t j => γ j t, continuous_pi fun j => (γ j).continuous⟩,
      funext fun j => (γ j).source, funext fun j => (γ j).target⟩⟩
  have h_fin_simp : ∀ q : ℕ, Finite ((emSimpSet m).obj q) :=
    fun q => instFiniteEMCocycle m q
  have h_loop_fin : ∀ q ≤ N,
      Finite (SingCohomology (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace
        (∀ j : Fin (J + 1), emSpace (m + 2 ^ j.1)) (k (emBasepoint m))) q) :=
    fun q _ =>
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Loop.Basic.loopEMProdFiniteCohom
        J (fun j => m + 2 ^ j.1)
        (fun j => by change 2 ≤ m + 2 ^ j.1; have := Nat.two_pow_pos j.1; omega)
        (k (emBasepoint m)) q
  exact HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.Basic.kunnethSpanOfFiniteCohom
    N (fun p hp =>
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Fiber.Basic.hofibSimpFiniteCohom
        (emSimpSet m) h_fin_simp k (k (emBasepoint m)) N h_loop_fin p hp)

/-- Drops the top coordinate `j = r` from `k : emSpace m → ∏_{j ≤ r} emSpace (m + 2^j)`. -/
def dropLastKMap {m r : ℕ} (hr : 1 ≤ r)
    (k : C(emSpace m, ∀ j : Fin (r + 1), emSpace (m + 2 ^ j.1))) :
    C(emSpace m, ∀ j : Fin ((r - 1) + 1), emSpace (m + 2 ^ j.1)) where
  toFun x j := k x ⟨j.1, by omega⟩
  continuous_toFun := continuous_pi fun (j : Fin ((r - 1) + 1)) =>
    (continuous_apply (⟨j.1, by omega⟩ : Fin (r + 1))).comp k.continuous

lemma dropLastKMap_spec {S : SteenrodSquareOperations} {ι : EMFundClasses}
    {m r : ℕ} (hr : 1 ≤ r)
    (k : C(emSpace m, ∀ j : Fin (r + 1), emSpace (m + 2 ^ j.1)))
    (hk : ∀ j : Fin (r + 1),
      cohomologyMap ((emProdProj m r j).comp k) (m + 2 ^ j.1) (ι.ι (m + 2 ^ j.1)) =
        S.sq (2 ^ j.1) m (ι.ι m))
    (j : Fin ((r - 1) + 1)) :
    cohomologyMap ((emProdProj m (r - 1) j).comp (dropLastKMap hr k)) (m + 2 ^ j.1)
        (ι.ι (m + 2 ^ j.1)) =
      S.sq (2 ^ j.1) m (ι.ι m) := by
  have hcomp : (emProdProj m (r - 1) j).comp (dropLastKMap hr k) =
      (emProdProj m r ⟨j.1, by omega⟩).comp k := by ext x; rfl
  rw [hcomp]
  exact hk ⟨j.1, by omega⟩

/-- Forgetful projection dropping the top path coordinate `j = r`. -/
def forgetLast {m r : ℕ} (hr : 1 ≤ r)
    (k : C(emSpace m, ∀ j : Fin (r + 1), emSpace (m + 2 ^ j.1))) :
    C(HomotopyFiber k (k (emBasepoint m)),
      HomotopyFiber (dropLastKMap hr k) (dropLastKMap hr k (emBasepoint m))) where
  toFun e :=
    ⟨(e.1.1,
      ⟨fun t (j : Fin ((r - 1) + 1)) => e.1.2 t ⟨j.1, by omega⟩,
       continuous_pi fun (j : Fin ((r - 1) + 1)) =>
         (continuous_apply (⟨j.1, by omega⟩ : Fin (r + 1))).comp e.1.2.continuous⟩),
     funext fun (j : Fin ((r - 1) + 1)) => congrFun e.2.1 ⟨j.1, by omega⟩,
     funext fun (j : Fin ((r - 1) + 1)) => congrFun e.2.2 ⟨j.1, by omega⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prod_mk
      (continuous_fst.comp continuous_subtype_val) ?_) _
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_pi fun (j : Fin ((r - 1) + 1)) =>
      (continuous_apply (⟨j.1, by omega⟩ : Fin (r + 1))).comp
        (continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prod_mk
          continuous_snd))

lemma forgetLast_proj {m r : ℕ} (hr : 1 ≤ r)
    (k : C(emSpace m, ∀ j : Fin (r + 1), emSpace (m + 2 ^ j.1))) :
    (homotopyFiberProj (dropLastKMap hr k) (dropLastKMap hr k (emBasepoint m))).comp (forgetLast hr k) =
      homotopyFiberProj k (k (emBasepoint m)) := by
  ext e; rfl

/-- General fiber-projection surjectivity for `k₂ : B → emSpace M` on `(m - 1)`-connected `B`. -/
private lemma homotopyFiberProj_surj_general {B : Type} [TopologicalSpace B]
    {m M q : ℕ} (hm : 2 ≤ m) (hq1 : 1 ≤ q) (hM_lo : q ≤ M - 2) (hM_hi : m ≤ M)
    (hq_stab : q ≤ 2 * (m - 1))
    (hB : IsNConnected (m - 1) B) (k₂ : C(B, emSpace M)) (b₀ : B) :
    Function.Surjective (cohomologyMap (homotopyFiberProj k₂ (k₂ b₀)) q) := by
  intro x
  let E := HomotopyFiber k₂ (k₂ b₀)
  let p := homotopyFiberProj k₂ (k₂ b₀)
  let F : Set E := p ⁻¹' {b₀}
  have hKM : IsNConnected (M - 1) (emSpace M) := isNConnected_emSpace M (by omega)
  have hKm : IsNConnected (m - 1) (emSpace M) := isNConnected_mono (by omega) hKM
  have hLoop : IsNConnected (M - 2)
      (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace M) (k₂ b₀)) :=
    isNConnected_loopSpace (n := M - 1) (by omega) hKM (k₂ b₀)
  haveI hSub : Subsingleton
      (SingCohomology (HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace M) (k₂ b₀)) q) :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic.connectedCohomologyVanishing
      (M - 2) _ hLoop q hq1 hM_lo
  let toLoop : C(↥F, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace M) (k₂ b₀)) :=
    ⟨fun e => ⟨e.1.1.2, ⟨e.1.2.1, e.1.2.2.trans (congrArg k₂ e.2)⟩⟩,
     (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  have hfact : (homotopyFiberIncl k₂ b₀).comp toLoop = subtypeIncl F := by
    apply ContinuousMap.ext; intro e
    apply Subtype.ext; apply Prod.ext
    · exact e.2.symm
    · rfl
  have hx_F : cohomologyMap (subtypeIncl F) q x = 0 := by
    rw [← hfact, cohomologyMap_comp, LinearMap.comp_apply,
      Subsingleton.elim (cohomologyMap (homotopyFiberIncl k₂ b₀) q x) 0, map_zero]
  have hx_mem : x ∈ LinearMap.range (relToAbsMap E F q) := by
    rw [les_range_relToAbs HopfInvariantOne.Impl.Cohomology.PairLES.bundle E F q, LinearMap.mem_ker]
    exact hx_F
  obtain ⟨u, hu⟩ := hx_mem
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hsurj : Function.Surjective (relCohomologyMap p (Set.mapsTo_preimage p {b₀}) (q' + 1)) :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic.homotopyFiberProj_relCohomologyMap_surjective
      (m - 1) (by omega) hB hKm k₂ b₀ (r := q') (by omega)
  obtain ⟨v, hv⟩ := hsurj u
  refine ⟨relToAbsMap B {b₀} (q' + 1) v, ?_⟩
  have hnat : cohomologyMap p (q' + 1) (relToAbsMap B {b₀} (q' + 1) v) =
      relToAbsMap E F (q' + 1) (relCohomologyMap p (Set.mapsTo_preimage p {b₀}) (q' + 1) v) := by
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rfl
  rw [hnat, hv, hu]

/-- Surjectivity of `forgetLast^* : H^q(E₁; ℤ₂) → H^q(E₁'; ℤ₂)` when `1 ≤ q ≤ m + 2^r - 2`
and `q ≤ 2 * (m - 1)`. -/
theorem forgetLast_cohomology_surj {m r q : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r)
    (hq1 : 1 ≤ q) (hq_lo : q ≤ m + 2 ^ r - 2) (hq_hi : q ≤ 2 * (m - 1))
    (k : C(emSpace m, ∀ j : Fin (r + 1), emSpace (m + 2 ^ j.1))) :
    Function.Surjective (cohomologyMap (forgetLast hr k) q) := by
  let B := HomotopyFiber (dropLastKMap hr k) (dropLastKMap hr k (emBasepoint m))
  let e₀ : B := hofibBasepoint (dropLastKMap hr k) (emBasepoint m)
  let k₂ : C(B, emSpace (m + 2 ^ r)) :=
    ⟨fun e => k e.1.1 ⟨r, by omega⟩,
     (continuous_apply (⟨r, by omega⟩ : Fin (r + 1))).comp
       (k.continuous.comp (continuous_fst.comp continuous_subtype_val))⟩
  let toIter : C(HomotopyFiber k (k (emBasepoint m)), HomotopyFiber k₂ (k₂ e₀)) :=
    { toFun := fun e =>
        ⟨(forgetLast hr k e,
          ⟨fun t => e.1.2 t ⟨r, by omega⟩,
           (continuous_apply (⟨r, by omega⟩ : Fin (r + 1))).comp e.1.2.continuous⟩),
         congrFun e.2.1 ⟨r, by omega⟩,
         congrFun e.2.2 ⟨r, by omega⟩⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prod_mk (forgetLast hr k).continuous ?_) _
        apply ContinuousMap.continuous_of_continuous_uncurry
        exact (continuous_apply (⟨r, by omega⟩ : Fin (r + 1))).comp
          (continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prod_mk
            continuous_snd)) }
  let ofIter : C(HomotopyFiber k₂ (k₂ e₀), HomotopyFiber k (k (emBasepoint m))) :=
    { toFun := fun z =>
        ⟨(z.1.1.1.1,
          ⟨fun t (j : Fin (r + 1)) =>
            if hj : j.1 < r then z.1.1.1.2 t ⟨j.1, by omega⟩
            else cast (congrArg (fun n => emSpace (m + 2 ^ n)) (show r = j.1 by omega)) (z.1.2 t),
           continuous_pi fun (j : Fin (r + 1)) => by
             by_cases hj : j.1 < r
             · simp only [dif_pos hj]
               exact (continuous_apply (⟨j.1, by omega⟩ : Fin ((r - 1) + 1))).comp z.1.1.1.2.continuous
             · simp only [dif_neg hj]
               have hjr : j.1 = r := by omega
               revert hj; cases j with | mk jv hjv =>
                 dsimp only at hjr; subst hjr; intro _; exact z.1.2.continuous⟩),
         funext fun (j : Fin (r + 1)) => by
           by_cases hj : j.1 < r
           · simp only [ContinuousMap.coe_mk, dif_pos hj]
             exact congrFun z.1.1.2.1 ⟨j.1, by omega⟩
           · simp only [ContinuousMap.coe_mk, dif_neg hj]
             have hjr : j.1 = r := by omega
             revert hj; cases j with | mk jv hjv =>
               dsimp only at hjr; subst hjr; intro _; exact z.2.1,
         funext fun (j : Fin (r + 1)) => by
           by_cases hj : j.1 < r
           · simp only [ContinuousMap.coe_mk, dif_pos hj]
             exact congrFun z.1.1.2.2 ⟨j.1, by omega⟩
           · simp only [ContinuousMap.coe_mk, dif_neg hj]
             have hjr : j.1 = r := by omega
             revert hj; cases j with | mk jv hjv =>
               dsimp only at hjr; subst hjr; intro _; exact z.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prod_mk
          (continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))) ?_) _
        apply ContinuousMap.continuous_of_continuous_uncurry
        exact continuous_pi fun (j : Fin (r + 1)) => by
          by_cases hj : j.1 < r
          · have hfun : (fun p : HomotopyFiber k₂ (k₂ e₀) × unitInterval =>
                (if h : j.1 < r then p.1.1.1.1.2 p.2 ⟨j.1, by omega⟩
                else cast (congrArg (fun n => emSpace (m + 2 ^ n)) (show r = j.1 by omega)) (p.1.1.2 p.2) :
                  emSpace (m + 2 ^ j.1))) =
                fun p => p.1.1.1.1.2 p.2 ⟨j.1, by omega⟩ := by funext p; exact dif_pos hj
            change Continuous (fun p : HomotopyFiber k₂ (k₂ e₀) × unitInterval =>
                (if h : j.1 < r then p.1.1.1.1.2 p.2 ⟨j.1, by omega⟩
                else cast (congrArg (fun n => emSpace (m + 2 ^ n)) (show r = j.1 by omega)) (p.1.1.2 p.2) :
                  emSpace (m + 2 ^ j.1)))
            rw [hfun]
            exact (continuous_apply (⟨j.1, by omega⟩ : Fin ((r - 1) + 1))).comp (continuous_eval.comp
              ((continuous_snd.comp (continuous_subtype_val.comp (continuous_fst.comp
                (continuous_subtype_val.comp continuous_fst)))).prod_mk continuous_snd))
          · have hjr : j.1 = r := by omega
            revert hj; cases j with | mk jv hjv =>
              dsimp only at hjr; subst hjr; intro hj
              have hfun : (fun p : HomotopyFiber k₂ (k₂ e₀) × unitInterval =>
                  if h : jv < jv then p.1.1.1.1.2 p.2 ⟨jv, by omega⟩ else p.1.1.2 p.2) =
                  fun p => p.1.1.2 p.2 := by funext p; exact dif_neg hj
              change Continuous (fun p : HomotopyFiber k₂ (k₂ e₀) × unitInterval =>
                  if h : jv < jv then p.1.1.1.1.2 p.2 ⟨jv, by omega⟩ else p.1.1.2 p.2)
              rw [hfun]
              exact continuous_eval.comp
                ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prod_mk
                  continuous_snd) }
  have hleft : ofIter.comp toIter = ContinuousMap.id _ := by
    ext e : 1; apply Subtype.ext; apply Prod.ext
    · rfl
    · ext t j
      by_cases hj : j.1 < r
      · simp only [ContinuousMap.comp_apply, ofIter, toIter, forgetLast, ContinuousMap.coe_mk,
          dif_pos hj]; rfl
      · have hjr : j.1 = r := by omega
        revert hj; cases j with | mk jv hjv =>
          dsimp only at hjr; subst hjr; intro _
          simp only [ContinuousMap.comp_apply, ofIter, toIter, ContinuousMap.coe_mk,
            lt_self_iff_false, dite_false]; rfl
  have hproj : (homotopyFiberProj k₂ (k₂ e₀)).comp toIter = forgetLast hr k := by
    ext e : 1; rfl
  intro x
  have hB : IsNConnected (m - 1) B := isNConnected_twoStage hm (dropLastKMap hr k)
  obtain ⟨y, hy⟩ := homotopyFiberProj_surj_general hm hq1 hq_lo (Nat.le_add_right m _) hq_hi
    hB k₂ e₀ (cohomologyMap ofIter q x)
  refine ⟨y, ?_⟩
  rw [← hproj, cohomologyMap_comp, LinearMap.comp_apply, hy,
    ← LinearMap.comp_apply, ← cohomologyMap_comp, hleft, cohomologyMap_id]; rfl

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.ProjSurj
