import Mathlib.Topology.CompactOpen
import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishStdFibCondSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMAdd.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStableProps.FiberAct
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.IterSusp
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Helpers
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.SymIndet
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.ProjSurj

/-!
# Iterated Suspension Naturality, Two-Stage Lifts, Lift Uniqueness, and Indeterminacy Vanishing

Provides:
1. Functorial `iterSuspMap s f` and its naturality with `iterSuspEquiv`.
2. General CW-approximation lift existence `twoStageLiftExists` into a two-stage Postnikov space.
3. Stable-range lift uniqueness modulo indeterminacy `twoStageLiftUniq`.
4. Desuspension of indeterminacy membership `mem_indet_of_iterSusp`.
5. Vanishing of indeterminacy on `ℂP^∞` and pulled back along `g₁' × g₁' : CP' × CP' → E₁' × E₁'`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.LiftUniq

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStableProps.FiberAct
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.IterSusp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Helpers
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.SymIndet
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.ProjSurj

noncomputable section

/-- Functorial `s`-fold iterated suspension map `Σ^s f : Σ^s X → Σ^s Y`. -/
def iterSuspMap : ∀ (s : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y],
    C(X, Y) → C(iterSusp s X, iterSusp s Y)
  | 0, _, _, _, _, f => f
  | s + 1, _, _, _, _, f => suspMap (iterSuspMap s f)

lemma iterSuspEquiv_natural {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hσ : SuspensionPropsV3 S σ) :
    ∀ (s : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
      (q : ℕ) (hq : 1 ≤ q) (x : SingCohomology Y q),
      cohomologyMap (iterSuspMap s f) (q + s) (iterSuspEquiv S σ s q hq x) =
        iterSuspEquiv S σ s q hq (cohomologyMap f q x)
  | 0, _, _, _, _, _, _, _, _ => rfl
  | s + 1, _, _, _, _, f, q, hq, x => by
    change cohomologyMap (suspMap (iterSuspMap s f)) ((q + s) + 1)
        (σ.susp (q + s) (by omega) (iterSuspEquiv S σ s q hq x)) =
      σ.susp (q + s) (by omega) (iterSuspEquiv S σ s q hq (cohomologyMap f q x))
    rw [← hσ.natural (iterSuspMap s f) (q + s) (by omega),
      iterSuspEquiv_natural hσ s f q hq x]

private lemma homotopic_const_of_pathConnected {Y Z : Type}
    [TopologicalSpace Y] [TopologicalSpace Z] [PathConnectedSpace Z] (z₀ z₁ : Z) :
    ContinuousMap.Homotopic (ContinuousMap.const Y z₀) (ContinuousMap.const Y z₁) := by
  let p : Path z₀ z₁ := PathConnectedSpace.somePath z₀ z₁
  exact ⟨{
    toFun := fun q => p q.1
    continuous_toFun := p.continuous.comp continuous_fst
    map_zero_left := fun _ => p.source
    map_one_left := fun _ => p.target
  }⟩

/-- General CW-approximation lift into a two-stage Postnikov space `HomotopyFiber k _`. -/
theorem twoStageLiftExists {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    (ι : EMFundClasses) {m : ℕ} (hm : 1 ≤ m) {J : ℕ}
    (k : C(emSpace m, ∀ j : Fin (J + 1), emSpace (m + 2 ^ j.1)))
    (hk : ∀ j : Fin (J + 1),
      cohomologyMap ((emProdProj m J j).comp k) (m + 2 ^ j.1) (ι.ι (m + 2 ^ j.1)) =
        S.sq (2 ^ j.1) m (ι.ι m))
    {X : Type} [TopologicalSpace X] (u : SingCohomology X m)
    (hu : ∀ j : Fin (J + 1), S.sq (2 ^ j.1) m u = 0) :
    ∃ g : C(GeomReal (singSimpSet X), HomotopyFiber k (k (emBasepoint m))),
      cohomologyMap ((homotopyFiberProj k (k (emBasepoint m))).comp g) m (ι.ι m) =
        cohomologyMap (geomRealCounit X) m u := by
  obtain ⟨φ, hφ⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm.2
      m hm u
  let f : C(GeomReal (singSimpSet X), emSpace m) := geomRealMap φ
  have hf : cohomologyMap f m (ι.ι m) = cohomologyMap (geomRealCounit X) m u := by
    apply (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
      (singSimpSet X) m).1
    rw [geomRealUnitCohom_natural, ι.hι m, hφ, geomRealUnitCohom_counit]
  have hcoord : ∀ j : Fin (J + 1),
      ContinuousMap.Homotopic
        (ContinuousMap.const (GeomReal (singSimpSet X)) (k (emBasepoint m) j))
        ((emProdProj m J j).comp (k.comp f)) := by
    intro j
    have hq : 1 ≤ m + 2 ^ j.1 := Nat.le_add_right_of_le hm
    have hzero :
        cohomologyMap ((emProdProj m J j).comp (k.comp f)) (m + 2 ^ j.1) (ι.ι (m + 2 ^ j.1)) = 0 := by
      have hassoc : (emProdProj m J j).comp (k.comp f) = ((emProdProj m J j).comp k).comp f := rfl
      rw [hassoc, cohomologyMap_comp, hk j, ← hS.natural (2 ^ j.1) f m (ι.ι m), hf,
        hS.natural (2 ^ j.1) (geomRealCounit X) m u, hu j, map_zero]
    have hnull :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic.emNullhomotopicOfZero
        ι (m + 2 ^ j.1) hq (singSimpSet X) ((emProdProj m J j).comp (k.comp f)) hzero
    haveI : PathConnectedSpace (emSpace (m + 2 ^ j.1)) :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic.emSpaceHomotopy.1
        (m + 2 ^ j.1) hq
    exact (homotopic_const_of_pathConnected (k (emBasepoint m) j) (emBasepoint (m + 2 ^ j.1))).trans hnull.symm
  let H : ∀ j : Fin (J + 1),
      ContinuousMap.Homotopy
        (ContinuousMap.const (GeomReal (singSimpSet X)) (k (emBasepoint m) j))
        ((emProdProj m J j).comp (k.comp f)) :=
    fun j => Classical.choice (hcoord j)
  let g : C(GeomReal (singSimpSet X), HomotopyFiber k (k (emBasepoint m))) :=
    { toFun := fun x =>
        ⟨(f x,
          ⟨fun t j => H j (t, x),
           continuous_pi fun j => (H j).continuous.comp (continuous_id.prod_mk continuous_const)⟩),
         funext fun j => (H j).map_zero_left x,
         funext fun j => (H j).map_one_left x⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (f.continuous.prod_mk ?_) _
        apply ContinuousMap.continuous_of_continuous_uncurry
        exact continuous_pi fun j =>
          (H j).continuous.comp (continuous_snd.prod_mk continuous_fst) }
  exact ⟨g, hf⟩

/-- Stable-range lift uniqueness modulo indeterminacy for any two-stage `(k_z, φ_z)`. -/
theorem twoStageLiftUniq {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (ι : EMFundClasses)
    {m r : ℕ} (hm : 2 ≤ m) (hstab : 2 ^ r ≤ m - 1)
    (z : ℕ →₀ SteenrodAlgebra) (hz_deg : FreeHomogDeg z (2 ^ r + 1))
    (k_z : C(emSpace m, ∀ j : Fin (r + 1), emSpace (m + 2 ^ j.1)))
    (φ_z : SingCohomology (HomotopyFiber k_z (k_z (emBasepoint m))) (m + (2 ^ r + 1 - 1)))
    (hφ_fiber :
      cohomologyMap (homotopyFiberIncl k_z (emBasepoint m)) (m + (2 ^ r + 1 - 1)) φ_z =
        ∑ j : Fin (r + 1),
          coefActLow S α z (2 ^ r + 1) hz_deg m j.1
            (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.lt_succ_iff.mp j.2); omega)
            (loopClass S σ ι m r (by omega) (k_z (emBasepoint m)) j))
    {Y : Type} [TopologicalSpace Y]
    (g₁ g₂ : C(Y, HomotopyFiber k_z (k_z (emBasepoint m))))
    (hEq : cohomologyMap ((homotopyFiberProj k_z (k_z (emBasepoint m))).comp g₁) m (ι.ι m) =
      cohomologyMap ((homotopyFiberProj k_z (k_z (emBasepoint m))).comp g₂) m (ι.ι m)) :
    cohomologyMap g₁ (m + (2 ^ r + 1 - 1)) φ_z - cohomologyMap g₂ (m + (2 ^ r + 1 - 1)) φ_z ∈
      indeterminacy S α z (2 ^ r + 1) hz_deg m := by
  let b₀ := emBasepoint m
  let E := HomotopyFiber k_z (k_z b₀)
  let F := Specs.SecOpsCosetModelSplit.LoopSpace (∀ j : Fin (r + 1), emSpace (m + 2 ^ j.1)) (k_z b₀)
  let e₀ : E := hofibBasepoint k_z b₀
  let ω₀ : F := loopBasepoint (k_z b₀)
  have hB : IsNConnected (m - 1) (emSpace m) := isNConnected_emSpace m (by omega)
  have hK : IsNConnected m (∀ j : Fin (r + 1), emSpace (m + 2 ^ j.1)) := by
    refine isNConnected_pi fun j => ?_
    have hpow : 1 ≤ 2 ^ j.1 := Nat.two_pow_pos j.1
    exact isNConnected_mono (by omega : m ≤ m + 2 ^ j.1 - 1)
      (isNConnected_emSpace (m + 2 ^ j.1) (by omega))
  have hF : IsNConnected (m - 1) F := isNConnected_loopSpace (by omega) hK (k_z b₀)
  have hE : IsNConnected (m - 1) E := isNConnected_homotopyFiber (by omega) hB hK k_z b₀
  have hSplitEF : ProdCohomSplit e₀ ω₀ (m + (2 ^ r + 1 - 1)) :=
    prodCohomSplit_of_isNConnected (by omega) hE hF e₀ ω₀ (by omega) (by omega)
  obtain ⟨add, hId, hInv, hAdd⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMAdd.Basic.emSpaceGroupOp
      ι m (by omega)
  let cY := geomRealCounit Y
  let f₁ := g₁.comp cY
  let f₂ := g₂.comp cY
  let p₁ := (homotopyFiberProj k_z (k_z b₀)).comp f₁
  let p₂ := (homotopyFiberProj k_z (k_z b₀)).comp f₂
  have hDiffZero : cohomologyMap (add.comp (p₂.prodMk p₁)) m (ι.ι m) = 0 := by
    have hp1 : cohomologyMap p₁ m (ι.ι m) =
        cohomologyMap cY m (cohomologyMap ((homotopyFiberProj k_z (k_z b₀)).comp g₁) m (ι.ι m)) := by
      change cohomologyMap (((homotopyFiberProj k_z (k_z b₀)).comp g₁).comp cY) m (ι.ι m) = _
      rw [cohomologyMap_comp]
    have hp2 : cohomologyMap p₂ m (ι.ι m) =
        cohomologyMap cY m (cohomologyMap ((homotopyFiberProj k_z (k_z b₀)).comp g₂) m (ι.ι m)) := by
      change cohomologyMap (((homotopyFiberProj k_z (k_z b₀)).comp g₂).comp cY) m (ι.ι m) = _
      rw [cohomologyMap_comp]
    have hpEq : cohomologyMap p₂ m (ι.ι m) = cohomologyMap p₁ m (ι.ι m) := by rw [hp1, hp2, hEq]
    rw [cohomologyMap_comp, hAdd, map_add]
    have h1 : cohomologyMap (p₂.prodMk p₁) m (cohomologyMap ContinuousMap.fst m (ι.ι m)) =
        cohomologyMap p₂ m (ι.ι m) := by rw [← cohomologyMap_comp]; rfl
    have h2 : cohomologyMap (p₂.prodMk p₁) m (cohomologyMap ContinuousMap.snd m (ι.ι m)) =
        cohomologyMap p₁ m (ι.ι m) := by rw [← cohomologyMap_comp]; rfl
    rw [h1, h2, hpEq]
    have htwo : (1 : ZMod 2) + 1 = 0 := by decide
    rw [← one_smul (ZMod 2) ((cohomologyMap p₁ m) (ι.ι m)), ← add_smul, htwo, zero_smul]
  obtain ⟨H0⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic.emNullhomotopicOfZero
      ι m (by omega) (singSimpSet Y) (add.comp (p₂.prodMk p₁)) hDiffZero
  let H : C(unitInterval × GeomReal (singSimpSet Y), emSpace m) :=
    ⟨fun q => add (H0 q, p₁ q.2),
      add.continuous.comp (H0.continuous.prod_mk (p₁.continuous.comp continuous_snd))⟩
  have hH0 : ∀ x, H (0, x) = (f₂ x).1.1 := fun x => by
    change add (H0 (0, x), p₁ x) = p₂ x; rw [H0.apply_zero]; exact hInv (p₂ x) (p₁ x)
  have hH1 : ∀ x, H (1, x) = (f₁ x).1.1 := fun x => by
    change add (H0 (1, x), p₁ x) = p₁ x; rw [H0.apply_one]; exact hId (p₁ x)
  obtain ⟨δ, hHom⟩ := hofib_diff_factor k_z b₀ f₁ f₂ H hH0 hH1
  have hact_split : cohomologyMap (hofibAct k_z b₀) (m + (2 ^ r + 1 - 1)) φ_z =
      cohomologyMap ContinuousMap.fst (m + (2 ^ r + 1 - 1)) φ_z +
        cohomologyMap ContinuousMap.snd (m + (2 ^ r + 1 - 1))
          (cohomologyMap (homotopyFiberIncl k_z b₀) (m + (2 ^ r + 1 - 1)) φ_z) := by
    have hs := hSplitEF (cohomologyMap (hofibAct k_z b₀) (m + (2 ^ r + 1 - 1)) φ_z)
    have hinl : cohomologyMap (prodInl ω₀) (m + (2 ^ r + 1 - 1))
          (cohomologyMap (hofibAct k_z b₀) (m + (2 ^ r + 1 - 1)) φ_z) = φ_z := by
      rw [← cohomologyMap_comp, ← cohom_homotopic (hofibAct_inl_homotopic k_z b₀) _, cohomologyMap_id]
    have hinr : cohomologyMap (prodInr e₀) (m + (2 ^ r + 1 - 1))
          (cohomologyMap (hofibAct k_z b₀) (m + (2 ^ r + 1 - 1)) φ_z) =
        cohomologyMap (homotopyFiberIncl k_z b₀) (m + (2 ^ r + 1 - 1)) φ_z := by
      rw [← cohomologyMap_comp, ← cohom_homotopic (hofibAct_inr_homotopic k_z b₀) _]
    rw [hinl, hinr] at hs; exact hs
  have hf2_eq : cohomologyMap f₂ (m + (2 ^ r + 1 - 1)) φ_z =
      cohomologyMap f₁ (m + (2 ^ r + 1 - 1)) φ_z +
        cohomologyMap δ (m + (2 ^ r + 1 - 1))
          (cohomologyMap (homotopyFiberIncl k_z b₀) (m + (2 ^ r + 1 - 1)) φ_z) := by
    rw [cohom_homotopic hHom _, cohomologyMap_comp, hact_split, map_add]
    have h1 : cohomologyMap (f₁.prodMk δ) (m + (2 ^ r + 1 - 1))
          (cohomologyMap ContinuousMap.fst (m + (2 ^ r + 1 - 1)) φ_z) =
        cohomologyMap f₁ (m + (2 ^ r + 1 - 1)) φ_z := by rw [← cohomologyMap_comp]; rfl
    have h2 : cohomologyMap (f₁.prodMk δ) (m + (2 ^ r + 1 - 1))
          (cohomologyMap ContinuousMap.snd (m + (2 ^ r + 1 - 1))
            (cohomologyMap (homotopyFiberIncl k_z b₀) (m + (2 ^ r + 1 - 1)) φ_z)) =
        cohomologyMap δ (m + (2 ^ r + 1 - 1))
          (cohomologyMap (homotopyFiberIncl k_z b₀) (m + (2 ^ r + 1 - 1)) φ_z) := by
      rw [← cohomologyMap_comp]; rfl
    rw [h1, h2]
  have hδ_indet : cohomologyMap δ (m + (2 ^ r + 1 - 1))
      (cohomologyMap (homotopyFiberIncl k_z b₀) (m + (2 ^ r + 1 - 1)) φ_z) ∈
      indeterminacy S α z (2 ^ r + 1) hz_deg m := by
    rw [hφ_fiber, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [cohomologyMap_coefActLow hα δ]
    exact Submodule.subset_span ⟨j.1, _, _, rfl⟩
  have hcounit_mem : cohomologyMap cY (m + (2 ^ r + 1 - 1))
      (cohomologyMap g₁ (m + (2 ^ r + 1 - 1)) φ_z - cohomologyMap g₂ (m + (2 ^ r + 1 - 1)) φ_z) ∈
      indeterminacy S α z (2 ^ r + 1) hz_deg m := by
    rw [map_sub]
    have hsub : cohomologyMap cY (m + (2 ^ r + 1 - 1)) (cohomologyMap g₁ (m + (2 ^ r + 1 - 1)) φ_z) -
          cohomologyMap cY (m + (2 ^ r + 1 - 1)) (cohomologyMap g₂ (m + (2 ^ r + 1 - 1)) φ_z) =
        -(cohomologyMap δ (m + (2 ^ r + 1 - 1))
          (cohomologyMap (homotopyFiberIncl k_z b₀) (m + (2 ^ r + 1 - 1)) φ_z)) := by
      rw [← cohomologyMap_comp, ← cohomologyMap_comp]
      change cohomologyMap f₁ _ φ_z - cohomologyMap f₂ _ φ_z = _
      rw [hf2_eq, sub_add_eq_sub_sub, sub_self, zero_sub]
    rw [hsub]; exact Submodule.neg_mem _ hδ_indet
  exact mem_indet_of_counit hα hcounit_mem

/-- Desuspends membership in `indeterminacy` across a single suspension. -/
lemma mem_indet_of_susp {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X : Type} [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m)
    {x : SingCohomology X (m + (N - 1))}
    (hx : cohomologyCast (by omega : (m + (N - 1)) + 1 = (m + 1) + (N - 1))
        (σ.susp (m + (N - 1)) (by omega) x) ∈
      indeterminacy S α z N hN (X := Suspension X) (m + 1)) :
    x ∈ indeterminacy S α z N hN (X := X) m := by
  let e : SingCohomology X (m + (N - 1)) ≃ₗ[ZMod 2] SingCohomology (Suspension X) ((m + 1) + (N - 1)) :=
    (σ.susp (m + (N - 1)) (by omega)).trans (cohomologyCast (by omega))
  have he_le : indeterminacy S α z N hN (X := Suspension X) (m + 1) ≤
      Submodule.map e.toLinearMap (indeterminacy S α z N hN (X := X) m) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hj, w, rfl⟩
    have hr1 : 1 ≤ m + 2 ^ j - 1 := by have := Nat.two_pow_pos j; omega
    have hdeg : (m + 2 ^ j - 1) + 1 = (m + 1) + 2 ^ j - 1 := by have := Nat.two_pow_pos j; omega
    let v : SingCohomology X (m + 2 ^ j - 1) :=
      (σ.susp (m + 2 ^ j - 1) hr1).symm (cohomologyCast hdeg.symm w)
    have hw : w = cohomologyCast hdeg (σ.susp (m + 2 ^ j - 1) hr1 v) := by
      dsimp [v]; rw [LinearEquiv.apply_symm_apply, cohomologyCast_comp]; rfl
    refine ⟨coefActLow S α z N hN m j hj v, Submodule.subset_span ⟨j, hj, v, rfl⟩, ?_⟩
    rw [hw]
    change cohomologyCast _ (σ.susp _ _ (coefActLow S α z N hN m j hj v)) = _
    unfold coefActLow
    rw [susp_cohomologyCast σ _ (by omega), cohomologyCast_comp,
      act_cohomologyCast α (N - 2 ^ j) ⟨z j, (hN j).2⟩ hdeg, cohomologyCast_comp,
      ← susp_act hα hσ (N - 2 ^ j) ⟨z j, (hN j).2⟩ (m + 2 ^ j - 1) hr1 v, cohomologyCast_comp]
  obtain ⟨y, hy, hey⟩ := he_le hx
  have hxy : y = x := e.injective hey
  rwa [← hxy]

/-- Desuspends membership in `indeterminacy` across `s`-fold iterated suspension. -/
lemma mem_indet_of_iterSusp {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hα : SteenrodActionProps S α) (hσ : SuspensionProps S σ)
    {z : ℕ →₀ SteenrodAlgebra} {N : ℕ} {hN : FreeHomogDeg z N}
    {X : Type} [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m) :
    ∀ (s : ℕ) {x : SingCohomology X (m + (N - 1))},
      cohomologyCast (by omega : (m + (N - 1)) + s = (m + s) + (N - 1))
          (iterSuspEquiv S σ s (m + (N - 1)) (by omega) x) ∈
        indeterminacy S α z N hN (X := iterSusp s X) (m + s) →
      x ∈ indeterminacy S α z N hN (X := X) m
  | 0, _, hx => hx
  | s + 1, x, hx => by
    apply mem_indet_of_iterSusp hα hσ hm s
    apply mem_indet_of_susp hα hσ (m := m + s) (by omega)
    rw [susp_cohomologyCast σ (by omega : (m + (N - 1)) + s = (m + s) + (N - 1)) (by omega),
      cohomologyCast_comp]
    exact hx

lemma two_dvd_choose_two_pow :
    ∀ (k b : ℕ), 0 < b → b < 2 ^ k → 2 ∣ Nat.choose (2 ^ k) b
  | 0, _, _, hblt => by omega
  | k + 1, b, hb0, hblt => by
    have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 2 ^ (k + 1)) (k := b) (p := 2)
    have hmul2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
    have hmod : (2 ^ (k + 1)) % 2 = 0 := by rw [hmul2]; exact Nat.mul_mod_right 2 _
    have hdiv : (2 ^ (k + 1)) / 2 = 2 ^ k := by rw [hmul2]; exact Nat.mul_div_right _ (by omega)
    rw [hmod, hdiv] at hL
    rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
    · rw [h0, Nat.choose_zero_right, one_mul] at hL
      have ih := two_dvd_choose_two_pow k (b / 2) (by omega) (by rw [Nat.pow_succ] at hblt; omega)
      exact Nat.dvd_of_mod_eq_zero (by rw [hL, Nat.mod_eq_zero_of_dvd ih])
    · rw [h1, Nat.choose_zero_succ, zero_mul] at hL
      exact Nat.dvd_of_mod_eq_zero hL

/-- `Sq^d(y^{2^k}) = 0` on `ℂP^∞` for every `1 ≤ d < 2 · 2^k`. -/
lemma sq_vanish_cp_two_pow {S : SteenrodSquareOperations} {CP : ComplexProjectiveSpaceData}
    (hCP : ComplexProjectiveSpaceAxioms S CP) (k d : ℕ) (hd1 : 1 ≤ d) (hd2 : d < 2 * 2 ^ k) :
    S.sq d (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 := by
  rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
  · obtain ⟨b, rfl⟩ : ∃ b, d = 2 * b := ⟨d / 2, by omega⟩
    have hsq := hCP.sq_even (2 ^ k) b
    rcases two_dvd_choose_two_pow k b (by omega) (by omega) with ⟨q, hq⟩
    have hch : ((Nat.choose (2 ^ k) b : ℕ) : ZMod 2) = 0 := by
      rw [hq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [hch, zero_smul, map_zero] at hsq
    exact hsq
  · obtain ⟨b, rfl⟩ : ∃ b, d = 2 * b + 1 := ⟨d / 2, by omega⟩
    exact hCP.sq_odd (2 ^ k) b

/-- `Sq^d(x) = 0` for every `x ∈ H^{2 · 2^k}(|Sing(ℂP^∞)|; ℤ₂)` and `1 ≤ d < 2 · 2^k`. -/
lemma sq_vanish_cp'_two_pow {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k d : ℕ) (hd1 : 1 ≤ d) (hd2 : d < 2 * 2 ^ k)
    (x : SingCohomology (GeomReal (singSimpSet CP.space)) (2 * 2 ^ k)) :
    S.sq d (2 * 2 ^ k) x = 0 := by
  rcases cp'_even_dichotomy hCP (2 ^ k) x with rfl | rfl
  · exact map_zero _
  · rw [hS.natural, sq_vanish_cp_two_pow hCP k d hd1 hd2, map_zero]

/-- Vanishing of indeterminacy on `|Sing(ℂP^∞)|` in degree `4 · 2^p` for `2 ≤ r ≤ p`. -/
lemma indet_cp'_vanish {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    {p r : ℕ} (hrp : r ≤ p)
    (z : ℕ →₀ SteenrodAlgebra) (hz_deg : FreeHomogDeg z (2 ^ r + 1))
    (hz_supp : ∀ j : ℕ, r < j → z j = 0) :
    indeterminacy S α z (2 ^ r + 1) hz_deg (X := GeomReal (singSimpSet CP.space)) (4 * 2 ^ p) = ⊥ := by
  rw [eq_bot_iff]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, hj, w, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_bot, coefActLow]
  by_cases hjr : r < j
  · have hzj : z j = 0 := hz_supp j hjr
    have hact := act_zero_left hα (2 ^ r + 1 - 2 ^ j) (4 * 2 ^ p + 2 ^ j - 1) w
    have heq : (⟨z j, (hz_deg j).2⟩ : ↥(steenrodDegreePiece (2 ^ r + 1 - 2 ^ j))) = 0 :=
      Subtype.ext hzj
    rw [heq, hact, map_zero]
  · by_cases hj0 : j = 0
    · subst hj0
      have hdeg : 2 ^ r + 1 - 2 ^ 0 = 2 ^ r := by omega
      have h4 : 4 * 2 ^ p + 2 ^ 0 - 1 = 2 * 2 ^ (p + 1) := by rw [Nat.pow_succ]; omega
      have hzero : α.act (2 ^ r + 1 - 2 ^ 0) ⟨z 0, (hz_deg 0).2⟩ (4 * 2 ^ p + 2 ^ 0 - 1) w = 0 := by
        refine act_deg_eq_zero_of_sq_eq_zero hα (by have := Nat.two_pow_pos r; omega) w (fun d hd1 hd2 => ?_)
          (z 0) (hz_deg 0).2
        have hlt : d < 2 * 2 ^ (p + 1) := by
          have : 2 ^ r ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hrp
          rw [Nat.pow_succ]; omega
        have hsq_cast : ∀ {a b : ℕ} (h : a = b) (x : SingCohomology (GeomReal (singSimpSet CP.space)) a),
            S.sq d b (cohomologyCast h x) = cohomologyCast (congrArg (· + d) h) (S.sq d a x) := by
          intro a b h x; subst h; rfl
        have h0 := sq_vanish_cp'_two_pow hS hCP (p + 1) d hd1 hlt (cohomologyCast h4 w)
        rw [hsq_cast h4 w] at h0
        exact (cohomologyCast _).injective (by rw [h0, map_zero])
      rw [hzero, map_zero]
    · have h2j : 2 ∣ 2 ^ j := dvd_pow_self 2 hj0
      obtain ⟨t, ht⟩ := h2j
      have hodd_eq : 4 * 2 ^ p + 2 ^ j - 1 = 2 * (2 * 2 ^ p + t - 1) + 1 := by
        have := Nat.two_pow_pos j; omega
      haveI : Subsingleton (SingCohomology (GeomReal (singSimpSet CP.space)) (4 * 2 ^ p + 2 ^ j - 1)) := by
        rw [hodd_eq]; exact cp'_odd_subsingleton hCP _
      rw [Subsingleton.elim w 0, map_zero, map_zero]

/-- Pullback of any indeterminacy class in `H^{4·2^p + 2^r}(E₁' × E₁')` along `g₁' × g₁'` vanishes. -/
lemma prodMap_indet_vanish {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    {p r : ℕ} (hp : 2 ≤ p) (hrp : r ≤ p)
    (z : ℕ →₀ SteenrodAlgebra) (hz_deg : FreeHomogDeg z (2 ^ r + 1))
    (hz_supp : ∀ j : ℕ, r < j → z j = 0)
    (k₁' : C(emSpace (2 * 2 ^ p), ∀ j : Fin (r + 1), emSpace (2 * 2 ^ p + 2 ^ j.1)))
    (g₁' : C(GeomReal (singSimpSet CP.space), HomotopyFiber k₁' (k₁' (emBasepoint (2 * 2 ^ p)))))
    {y : SingCohomology (HomotopyFiber k₁' (k₁' (emBasepoint (2 * 2 ^ p))) ×
      HomotopyFiber k₁' (k₁' (emBasepoint (2 * 2 ^ p)))) (4 * 2 ^ p + (2 ^ r + 1 - 1))}
    (hy : y ∈ indeterminacy S α z (2 ^ r + 1) hz_deg (4 * 2 ^ p)) :
    cohomologyMap (ContinuousMap.prodMap g₁' g₁') (4 * 2 ^ p + (2 ^ r + 1 - 1)) y = 0 := by
  let m₁ := 2 * 2 ^ p
  have hm₁ : 2 ≤ m₁ := by dsimp only [m₁]; have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hp; omega
  let E₁' := HomotopyFiber k₁' (k₁' (emBasepoint m₁))
  have hConn : IsNConnected (m₁ - 1) E₁' := isNConnected_twoStage hm₁ k₁'
  have hE1_van : ∀ q, 1 ≤ q → q ≤ m₁ - 1 → Subsingleton (SingCohomology E₁' q) := fun q hq1 hq2 =>
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic.connectedCohomologyVanishing
      (m₁ - 1) E₁' hConn q hq1 hq2
  refine Submodule.span_induction ?_ (map_zero _)
    (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hy
  rintro _ ⟨j, hj, w, rfl⟩
  rw [cohomologyMap_coefActLow hα (ContinuousMap.prodMap g₁' g₁')]
  unfold coefActLow
  by_cases hjr : r < j
  · have heq : (⟨z j, (hz_deg j).2⟩ : ↥(steenrodDegreePiece (2 ^ r + 1 - 2 ^ j))) = 0 :=
      Subtype.ext (hz_supp j hjr)
    rw [heq, act_zero_left hα, map_zero]
  · have hw_span : w ∈ crossProdSpan E₁' E₁' (4 * 2 ^ p + 2 ^ j - 1) := by
      rw [twoStage_kunnethSpan hm₁ k₁']; exact Submodule.mem_top
    have hact_zero : α.act (2 ^ r + 1 - 2 ^ j) ⟨z j, (hz_deg j).2⟩ (4 * 2 ^ p + 2 ^ j - 1)
        (cohomologyMap (ContinuousMap.prodMap g₁' g₁') (4 * 2 ^ p + 2 ^ j - 1) w) = 0 := by
      refine Submodule.span_induction ?_ (by rw [map_zero, map_zero])
        (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb, add_zero])
        (fun c a _ ha => by rw [map_smul, map_smul, ha, smul_zero]) hw_span
      rintro _ ⟨a, b, hab, u, v, rfl⟩
      rw [CosetBaseK3.Step23.PsiSq.Helpers.cohomologyMap_cast, crossProd_natural]
      by_cases hav : 1 ≤ a ∧ a ≤ m₁ - 1
      · haveI := hE1_van a hav.1 hav.2
        rw [Subsingleton.elim u 0, map_zero]
        simp only [crossProd, map_zero, LinearMap.zero_apply]
      · by_cases hbv : 1 ≤ b ∧ b ≤ m₁ - 1
        · haveI := hE1_van b hbv.1 hbv.2
          rw [Subsingleton.elim v 0, map_zero]
          simp only [crossProd, map_zero]
        · by_cases hj0 : j = 0
          · subst hj0
            have hcases : (a = 2 * 2 ^ (p + 1) ∧ b = 0) ∨ (a = 0 ∧ b = 2 * 2 ^ (p + 1)) ∨
                (a = 2 * 2 ^ p ∧ b = 2 * 2 ^ p) := by
              have h2p : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [Nat.pow_succ]; ring
              dsimp only [m₁] at hav hbv; omega
            refine act_deg_eq_zero_of_sq_eq_zero hα (by have := Nat.two_pow_pos r; omega) _
              (fun d hd1 hd2 => ?_) (z 0) (hz_deg 0).2
            have hsq_cast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂)
                (x : SingCohomology (GeomReal (singSimpSet CP.space) × GeomReal (singSimpSet CP.space)) n₁),
                S.sq d n₁ x = 0 → S.sq d n₂ (cohomologyCast h x) = 0 := by
              intro n₁ n₂ h x hx; subst h; exact hx
            apply hsq_cast hab
            simp only [crossProd, hS.sq_cartan]
            apply Finset.sum_eq_zero
            intro i hi
            have hid : i ≤ d := by rw [Finset.mem_range] at hi; omega
            rw [dif_pos hid]
            have hpow_le : 2 ^ r ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hrp
            have hterm : cupProduct (a + i) (b + (d - i))
                (S.sq i a (cohomologyMap ContinuousMap.fst a (cohomologyMap g₁' a u)))
                (S.sq (d - i) b (cohomologyMap ContinuousMap.snd b (cohomologyMap g₁' b v))) = 0 := by
              rw [hS.natural i ContinuousMap.fst a (cohomologyMap g₁' a u),
                hS.natural (d - i) ContinuousMap.snd b (cohomologyMap g₁' b v)]
              rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · by_cases hi0 : i = 0
                · rw [hi0, Nat.sub_zero, hS.sq_instability d _ (by omega), map_zero, map_zero]
                · rw [sq_vanish_cp'_two_pow hS hCP (p + 1) i (by omega)
                    (by rw [Nat.pow_succ]; omega), map_zero, map_zero, LinearMap.zero_apply]
              · by_cases hi0 : i = 0
                · rw [hi0, Nat.sub_zero, sq_vanish_cp'_two_pow hS hCP (p + 1) d hd1
                    (by rw [Nat.pow_succ]; omega), map_zero, map_zero]
                · rw [hS.sq_instability i _ (by omega), map_zero, map_zero, LinearMap.zero_apply]
              · by_cases hi0 : i = 0
                · rw [hi0, Nat.sub_zero, sq_vanish_cp'_two_pow hS hCP p d hd1 (by omega),
                    map_zero, map_zero]
                · rw [sq_vanish_cp'_two_pow hS hCP p i (by omega) (by omega),
                    map_zero, map_zero, LinearMap.zero_apply]
            rw [hterm, map_zero]
          · have h2j : 2 ∣ 2 ^ j := dvd_pow_self 2 hj0
            obtain ⟨t, ht⟩ := h2j
            have hodd : Odd a ∨ Odd b := by
              by_cases ha : a % 2 = 1
              · exact Or.inl (Nat.odd_iff.mpr ha)
              · exact Or.inr (Nat.odd_iff.mpr (by have := Nat.two_pow_pos j; omega))
            rcases hodd with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · haveI := cp'_odd_subsingleton hCP k
              rw [Subsingleton.elim (cohomologyMap g₁' (2 * k + 1) u) 0]
              simp only [crossProd, map_zero, LinearMap.zero_apply]
            · haveI := cp'_odd_subsingleton hCP k
              rw [Subsingleton.elim (cohomologyMap g₁' (2 * k + 1) v) 0]
              simp only [crossProd, map_zero]
    rw [hact_zero, map_zero]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.LiftUniq
