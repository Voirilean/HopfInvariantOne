import HopfInvariantOne.Specs.SecOpsSysValSplit
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMAdd.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStableProps.FiberAct
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenKMapSusp

/-!
# Stable-Range Lift Uniqueness and Additivity for Arbitrary Minimal Cycles (`N ≥ 2`)

Generalizes `CosetExistTowerStableProps.Basic.stablePhiProps` to an arbitrary minimal cycle
`(z, N, hN, J)` with `2 ≤ N` and `m ≥ N + 1` over the shared classifying family `sqMap`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenStableProps

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Specs.SecOpsSysValSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStableProps.FiberAct
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenKMapSusp

private lemma cohomologyMap_const_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y₀ : Y) {q : ℕ} (hq : 1 ≤ q) (z : SingCohomology Y q) :
    cohomologyMap (ContinuousMap.const X y₀) q z = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hfact : ContinuousMap.const X y₀ =
      (ContinuousMap.const PUnit.{1} y₀).comp (ContinuousMap.const X PUnit.unit) := by
    ext _; rfl
  rw [hfact, cohomologyMap_comp, LinearMap.comp_apply]
  haveI : Subsingleton (SingCohomology PUnit.{1} (k + 1)) :=
    HopfInvariantOne.Impl.Cohomology.SphereCoho.subsingleton_singCohomology_punit_succ k
  rw [Subsingleton.elim (cohomologyMap (ContinuousMap.const PUnit.{1} y₀) (k + 1) z) 0, map_zero]

theorem genStablePhiProps
    (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S)
    (hα : SteenrodActionProps S α) (ι : EMFundClasses)
    (sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r)))
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) (hN2 : 2 ≤ N) (J : ℕ)
    (T : GenKMapTower S σ ι sqMap J) (m : ℕ) (hm : N + 1 ≤ m)
    (φ : SingCohomology
      (HomotopyFiber (prodSqMap sqMap m (by omega) J)
        ((prodSqMap sqMap m (by omega) J) (emBasepoint m))) (m + (N - 1)))
    (hφ_fiber : cohomologyMap (homotopyFiberIncl (prodSqMap sqMap m (by omega) J) (emBasepoint m))
        (m + (N - 1)) φ =
      ∑ r : Fin (J + 1),
        if hr : 2 ^ r.1 ≤ N then
          coefActLow S α z N hN m r.1 hr
            (loopClass S σ ι m J (by omega) ((prodSqMap sqMap m (by omega) J) (emBasepoint m)) r)
        else 0) :
    (∀ {Y : Type} [TopologicalSpace Y]
        (g₁ g₂ : C(Y, HomotopyFiber (prodSqMap sqMap m (by omega) J)
          ((prodSqMap sqMap m (by omega) J) (emBasepoint m)))),
        cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) =
          cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) →
        cohomologyMap g₁ (m + (N - 1)) φ - cohomologyMap g₂ (m + (N - 1)) φ ∈
          indeterminacy S α z N hN m) ∧
    (∀ {Y : Type} [TopologicalSpace Y]
        (g₁ g₂ : C(Y, HomotopyFiber (prodSqMap sqMap m (by omega) J)
          ((prodSqMap sqMap m (by omega) J) (emBasepoint m)))),
        ∃ g₃ : C(Y, HomotopyFiber (prodSqMap sqMap m (by omega) J)
          ((prodSqMap sqMap m (by omega) J) (emBasepoint m))),
          cohomologyMap ((homotopyFiberProj _ _).comp g₃) m (ι.ι m) =
            cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) +
              cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) ∧
          cohomologyMap g₃ (m + (N - 1)) φ -
            (cohomologyMap g₁ (m + (N - 1)) φ + cohomologyMap g₂ (m + (N - 1)) φ) ∈
            indeterminacy S α z N hN m) := by
  have hm1 : 1 ≤ m := by omega
  have hn : 1 ≤ m - 1 := by omega
  have hq1 : 1 ≤ m + (N - 1) := by omega
  have hq2 : m + (N - 1) ≤ 2 * (m - 1) + 1 := by omega
  let kMap := prodSqMap sqMap m hm1 J
  let b₀ := emBasepoint m
  let E := HomotopyFiber kMap (kMap b₀)
  let F := Specs.SecOpsCosetModelSplit.LoopSpace (∀ r : Fin (J + 1), emSpace (m + 2 ^ r.1)) (kMap b₀)
  let e₀ : E := hofibBasepoint kMap b₀
  let ω₀ : F := loopBasepoint (kMap b₀)
  have hB : IsNConnected (m - 1) (emSpace m) := isNConnected_emSpace m hm1
  have hK : IsNConnected m (∀ r : Fin (J + 1), emSpace (m + 2 ^ r.1)) := by
    refine isNConnected_pi (fun r => ?_)
    have hpow : 1 ≤ 2 ^ r.1 := Nat.two_pow_pos r.1
    exact isNConnected_mono (by omega : m ≤ m + 2 ^ r.1 - 1)
      (isNConnected_emSpace (m + 2 ^ r.1) (by omega))
  have hF : IsNConnected (m - 1) F := isNConnected_loopSpace hm1 hK (kMap b₀)
  have hE : IsNConnected (m - 1) E := isNConnected_homotopyFiber hm1 hB hK kMap b₀
  have hSplitEF : ProdCohomSplit e₀ ω₀ (m + (N - 1)) :=
    prodCohomSplit_of_isNConnected hn hE hF e₀ ω₀ hq1 hq2
  have hSplitEE : ProdCohomSplit e₀ e₀ (m + (N - 1)) :=
    prodCohomSplit_of_isNConnected hn hE hE e₀ e₀ hq1 hq2
  have hUniq : ∀ {Y : Type} [TopologicalSpace Y] (g₁ g₂ : C(Y, E)),
      cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp g₁) m (ι.ι m) =
        cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp g₂) m (ι.ι m) →
      cohomologyMap g₁ (m + (N - 1)) φ - cohomologyMap g₂ (m + (N - 1)) φ ∈
        indeterminacy S α z N hN m := by
    intro Y _ g₁ g₂ hEq
    obtain ⟨add, hId, hInv, hAdd⟩ :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMAdd.Basic.emSpaceGroupOp
        ι m hm1
    let cY := geomRealCounit Y
    let f₁ := g₁.comp cY
    let f₂ := g₂.comp cY
    let p₁ := (homotopyFiberProj kMap (kMap b₀)).comp f₁
    let p₂ := (homotopyFiberProj kMap (kMap b₀)).comp f₂
    have hDiffZero : cohomologyMap (add.comp (p₂.prodMk p₁)) m (ι.ι m) = 0 := by
      have hp1 : cohomologyMap p₁ m (ι.ι m) =
          cohomologyMap cY m (cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp g₁) m (ι.ι m)) := by
        change cohomologyMap (((homotopyFiberProj kMap (kMap b₀)).comp g₁).comp cY) m (ι.ι m) = _
        rw [cohomologyMap_comp, LinearMap.comp_apply]
      have hp2 : cohomologyMap p₂ m (ι.ι m) =
          cohomologyMap cY m (cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp g₂) m (ι.ι m)) := by
        change cohomologyMap (((homotopyFiberProj kMap (kMap b₀)).comp g₂).comp cY) m (ι.ι m) = _
        rw [cohomologyMap_comp, LinearMap.comp_apply]
      have hpEq : cohomologyMap p₂ m (ι.ι m) = cohomologyMap p₁ m (ι.ι m) := by rw [hp1, hp2, hEq]
      rw [cohomologyMap_comp, LinearMap.comp_apply, hAdd, map_add]
      have h1 : cohomologyMap (p₂.prodMk p₁) m (cohomologyMap ContinuousMap.fst m (ι.ι m)) =
          cohomologyMap p₂ m (ι.ι m) := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
      have h2 : cohomologyMap (p₂.prodMk p₁) m (cohomologyMap ContinuousMap.snd m (ι.ι m)) =
          cohomologyMap p₁ m (ι.ι m) := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
      rw [h1, h2, hpEq]
      have htwo : (1 : ZMod 2) + 1 = 0 := by decide
      rw [← one_smul (ZMod 2) ((cohomologyMap p₁ m) (ι.ι m)), ← add_smul, htwo, zero_smul]
    obtain ⟨H0⟩ :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic.emNullhomotopicOfZero
        ι m hm1 (singSimpSet Y) (add.comp (p₂.prodMk p₁)) hDiffZero
    let H : C(unitInterval × GeomReal (singSimpSet Y), emSpace m) :=
      ⟨fun p => add (H0 p, p₁ p.2),
        add.continuous.comp (H0.continuous.prod_mk (p₁.continuous.comp continuous_snd))⟩
    have hH0 : ∀ x, H (0, x) = (f₂ x).1.1 := fun x => by
      change add (H0 (0, x), p₁ x) = p₂ x; rw [H0.apply_zero]; exact hInv (p₂ x) (p₁ x)
    have hH1 : ∀ x, H (1, x) = (f₁ x).1.1 := fun x => by
      change add (H0 (1, x), p₁ x) = p₁ x; rw [H0.apply_one]; exact hId (p₁ x)
    obtain ⟨δ, hHom⟩ := hofib_diff_factor kMap b₀ f₁ f₂ H hH0 hH1
    have hact_split : cohomologyMap (hofibAct kMap b₀) (m + (N - 1)) φ =
        cohomologyMap ContinuousMap.fst (m + (N - 1)) φ +
          cohomologyMap ContinuousMap.snd (m + (N - 1))
            (cohomologyMap (homotopyFiberIncl kMap b₀) (m + (N - 1)) φ) := by
      have hs := hSplitEF (cohomologyMap (hofibAct kMap b₀) (m + (N - 1)) φ)
      have hinl : cohomologyMap (prodInl ω₀) (m + (N - 1))
            (cohomologyMap (hofibAct kMap b₀) (m + (N - 1)) φ) = φ := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp,
            ← cohom_homotopic (hofibAct_inl_homotopic kMap b₀) _, cohomologyMap_id]; rfl
      have hinr : cohomologyMap (prodInr e₀) (m + (N - 1))
            (cohomologyMap (hofibAct kMap b₀) (m + (N - 1)) φ) =
          cohomologyMap (homotopyFiberIncl kMap b₀) (m + (N - 1)) φ := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp,
            ← cohom_homotopic (hofibAct_inr_homotopic kMap b₀) _]
      rw [hinl, hinr] at hs; exact hs
    have hf2_eq : cohomologyMap f₂ (m + (N - 1)) φ =
        cohomologyMap f₁ (m + (N - 1)) φ +
          cohomologyMap δ (m + (N - 1))
            (cohomologyMap (homotopyFiberIncl kMap b₀) (m + (N - 1)) φ) := by
      rw [cohom_homotopic hHom _, cohomologyMap_comp, LinearMap.comp_apply, hact_split, map_add]
      have h1 : cohomologyMap (f₁.prodMk δ) (m + (N - 1))
            (cohomologyMap ContinuousMap.fst (m + (N - 1)) φ) =
          cohomologyMap f₁ (m + (N - 1)) φ := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
      have h2 : cohomologyMap (f₁.prodMk δ) (m + (N - 1))
            (cohomologyMap ContinuousMap.snd (m + (N - 1))
              (cohomologyMap (homotopyFiberIncl kMap b₀) (m + (N - 1)) φ)) =
          cohomologyMap δ (m + (N - 1))
            (cohomologyMap (homotopyFiberIncl kMap b₀) (m + (N - 1)) φ) := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
      rw [h1, h2]
    have hδ_indet : cohomologyMap δ (m + (N - 1))
        (cohomologyMap (homotopyFiberIncl kMap b₀) (m + (N - 1)) φ) ∈
        indeterminacy S α z N hN m := by
      rw [hφ_fiber, map_sum]
      refine Submodule.sum_mem _ fun r _ => ?_
      by_cases hr : 2 ^ r.1 ≤ N
      · rw [dif_pos hr, cohomologyMap_coefActLow hα δ]
        exact Submodule.subset_span ⟨r.1, hr, _, rfl⟩
      · rw [dif_neg hr, map_zero]
        exact Submodule.zero_mem _
    have hcounit_mem : cohomologyMap cY (m + (N - 1))
        (cohomologyMap g₁ (m + (N - 1)) φ - cohomologyMap g₂ (m + (N - 1)) φ) ∈
        indeterminacy S α z N hN m := by
      rw [map_sub]
      have hsub : cohomologyMap cY (m + (N - 1)) (cohomologyMap g₁ (m + (N - 1)) φ) -
            cohomologyMap cY (m + (N - 1)) (cohomologyMap g₂ (m + (N - 1)) φ) =
          -(cohomologyMap δ (m + (N - 1))
            (cohomologyMap (homotopyFiberIncl kMap b₀) (m + (N - 1)) φ)) := by
        have hg1 : cohomologyMap cY (m + (N - 1)) (cohomologyMap g₁ (m + (N - 1)) φ) =
            cohomologyMap f₁ (m + (N - 1)) φ := by
          rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
        have hg2 : cohomologyMap cY (m + (N - 1)) (cohomologyMap g₂ (m + (N - 1)) φ) =
            cohomologyMap f₂ (m + (N - 1)) φ := by
          rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
        rw [hg1, hg2, hf2_eq, sub_add_eq_sub_sub, sub_self, zero_sub]
      rw [hsub]
      exact Submodule.neg_mem _ hδ_indet
    exact mem_indet_of_counit hα hcounit_mem
  refine ⟨hUniq, ?_⟩
  intro Y _ g₁ g₂
  obtain ⟨μ, hμ⟩ := T.base_add_exists m hm1 ContinuousMap.fst ContinuousMap.snd
  let g₃ : C(Y, E) := μ.comp (g₁.prodMk g₂)
  have hg₃_proj : cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp g₃) m (ι.ι m) =
      cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp g₁) m (ι.ι m) +
        cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp g₂) m (ι.ι m) := by
    have hcomp : (homotopyFiberProj kMap (kMap b₀)).comp g₃ =
        ((homotopyFiberProj kMap (kMap b₀)).comp μ).comp (g₁.prodMk g₂) := rfl
    rw [hcomp, cohomologyMap_comp, LinearMap.comp_apply, hμ, map_add]
    have h1 : cohomologyMap (g₁.prodMk g₂) m
          (cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp ContinuousMap.fst) m (ι.ι m)) =
        cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp g₁) m (ι.ι m) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
    have h2 : cohomologyMap (g₁.prodMk g₂) m
          (cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp ContinuousMap.snd) m (ι.ι m)) =
        cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp g₂) m (ι.ι m) := by
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
    rw [h1, h2]
  have hμ_inl : cohomologyMap (μ.comp (prodInl e₀)) (m + (N - 1)) φ - φ ∈
      indeterminacy S α z N hN m := by
    have hproj_inl : cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp (μ.comp (prodInl e₀))) m (ι.ι m) =
        cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp (ContinuousMap.id E)) m (ι.ι m) := by
      have hcomp : (homotopyFiberProj kMap (kMap b₀)).comp (μ.comp (prodInl e₀)) =
          ((homotopyFiberProj kMap (kMap b₀)).comp μ).comp (prodInl e₀) := rfl
      rw [hcomp, cohomologyMap_comp, LinearMap.comp_apply, hμ, map_add]
      have h1 : cohomologyMap (prodInl e₀) m
            (cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp ContinuousMap.fst) m (ι.ι m)) =
          cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp (ContinuousMap.id E)) m (ι.ι m) := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
      have h2 : cohomologyMap (prodInl (X := E) e₀) m
            (cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp ContinuousMap.snd) m (ι.ι m)) = 0 := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
        exact cohomologyMap_const_eq_zero (homotopyFiberProj kMap (kMap b₀) e₀) hm1 (ι.ι m)
      rw [h1, h2, add_zero]
    have h := hUniq (μ.comp (prodInl e₀)) (ContinuousMap.id E) hproj_inl
    rwa [cohomologyMap_id, LinearMap.id_apply] at h
  have hμ_inr : cohomologyMap (μ.comp (prodInr e₀)) (m + (N - 1)) φ - φ ∈
      indeterminacy S α z N hN m := by
    have hproj_inr : cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp (μ.comp (prodInr e₀))) m (ι.ι m) =
        cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp (ContinuousMap.id E)) m (ι.ι m) := by
      have hcomp : (homotopyFiberProj kMap (kMap b₀)).comp (μ.comp (prodInr e₀)) =
          ((homotopyFiberProj kMap (kMap b₀)).comp μ).comp (prodInr e₀) := rfl
      rw [hcomp, cohomologyMap_comp, LinearMap.comp_apply, hμ, map_add]
      have h1 : cohomologyMap (prodInr (Y := E) e₀) m
            (cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp ContinuousMap.fst) m (ι.ι m)) = 0 := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
        exact cohomologyMap_const_eq_zero (homotopyFiberProj kMap (kMap b₀) e₀) hm1 (ι.ι m)
      have h2 : cohomologyMap (prodInr e₀) m
            (cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp ContinuousMap.snd) m (ι.ι m)) =
          cohomologyMap ((homotopyFiberProj kMap (kMap b₀)).comp (ContinuousMap.id E)) m (ι.ι m) := by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl
      rw [h1, h2, zero_add]
    have h := hUniq (μ.comp (prodInr e₀)) (ContinuousMap.id E) hproj_inr
    rwa [cohomologyMap_id, LinearMap.id_apply] at h
  have hg₃_eq : cohomologyMap g₃ (m + (N - 1)) φ =
      cohomologyMap g₁ (m + (N - 1)) (cohomologyMap (μ.comp (prodInl e₀)) (m + (N - 1)) φ) +
        cohomologyMap g₂ (m + (N - 1)) (cohomologyMap (μ.comp (prodInr e₀)) (m + (N - 1)) φ) := by
    have hs := hSplitEE (cohomologyMap μ (m + (N - 1)) φ)
    rw [show cohomologyMap g₃ (m + (N - 1)) φ =
          cohomologyMap (g₁.prodMk g₂) (m + (N - 1)) (cohomologyMap μ (m + (N - 1)) φ) by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]]
    rw [hs, map_add]
    congr 1
    · rw [show cohomologyMap (g₁.prodMk g₂) (m + (N - 1))
            (cohomologyMap ContinuousMap.fst (m + (N - 1))
              (cohomologyMap (prodInl e₀) (m + (N - 1)) (cohomologyMap μ (m + (N - 1)) φ))) =
          cohomologyMap g₁ (m + (N - 1))
            (cohomologyMap (prodInl e₀) (m + (N - 1)) (cohomologyMap μ (m + (N - 1)) φ)) by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl]
      congr 1; rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
    · rw [show cohomologyMap (g₁.prodMk g₂) (m + (N - 1))
            (cohomologyMap ContinuousMap.snd (m + (N - 1))
              (cohomologyMap (prodInr e₀) (m + (N - 1)) (cohomologyMap μ (m + (N - 1)) φ))) =
          cohomologyMap g₂ (m + (N - 1))
            (cohomologyMap (prodInr e₀) (m + (N - 1)) (cohomologyMap μ (m + (N - 1)) φ)) by
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; rfl]
      congr 1; rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
  refine ⟨g₃, hg₃_proj, ?_⟩
  have hdiff : cohomologyMap g₃ (m + (N - 1)) φ -
        (cohomologyMap g₁ (m + (N - 1)) φ + cohomologyMap g₂ (m + (N - 1)) φ) =
      cohomologyMap g₁ (m + (N - 1)) (cohomologyMap (μ.comp (prodInl e₀)) (m + (N - 1)) φ - φ) +
        cohomologyMap g₂ (m + (N - 1)) (cohomologyMap (μ.comp (prodInr e₀)) (m + (N - 1)) φ - φ) := by
    rw [hg₃_eq, map_sub, map_sub]; abel
  rw [hdiff]
  exact Submodule.add_mem _ (cohomologyMap_mem_indet hα g₁ hμ_inl) (cohomologyMap_mem_indet hα g₂ hμ_inr)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenStableProps
