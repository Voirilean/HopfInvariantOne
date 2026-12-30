import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpTowerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

private lemma one_le_of_six_le' {m : ℕ} (hm : 6 ≤ m) : 1 ≤ m := by omega

private lemma cohomologyMap_comp_apply {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (q : ℕ) (x : SingCohomology Z q) :
    cohomologyMap (g.comp f) q x = cohomologyMap f q (cohomologyMap g q x) := by
  rw [cohomologyMap_comp, LinearMap.comp_apply]

private lemma cohomologyMap_id_apply {X : Type} [TopologicalSpace X]
    (q : ℕ) (x : SingCohomology X q) :
    cohomologyMap (ContinuousMap.id X) q x = x := by
  rw [cohomologyMap_id, LinearMap.id_apply]

private lemma fst_comp_prodMk {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(X, Z)) :
    ContinuousMap.fst.comp (f.prodMk g) = f := by
  ext x; rfl

private lemma snd_comp_prodMk {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(X, Z)) :
    ContinuousMap.snd.comp (f.prodMk g) = g := by
  ext x; rfl

private lemma fst_comp_prodInl {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (y₀ : Y) :
    ContinuousMap.fst.comp (prodInl (X := X) y₀) = ContinuousMap.id X := by
  ext x; rfl

private lemma snd_comp_prodInl {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (y₀ : Y) :
    ContinuousMap.snd.comp (prodInl (X := X) y₀) = ContinuousMap.const X y₀ := by
  ext x; rfl

private lemma fst_comp_prodInr {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) :
    ContinuousMap.fst.comp (prodInr (Y := Y) x₀) = ContinuousMap.const Y x₀ := by
  ext y; rfl

private lemma snd_comp_prodInr {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) :
    ContinuousMap.snd.comp (prodInr (Y := Y) x₀) = ContinuousMap.id Y := by
  ext y; rfl

private lemma comp_assoc {W X Y Z : Type}
    [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (h : C(Y, Z)) (g : C(X, Y)) (f : C(W, X)) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext w; rfl

theorem stablePhiK2Props : StablePhiK2Props := by
  intro S α σ hS hα hσ ι d₂ T m hm φ hφ_fiber
  have hm1 : 1 ≤ m := one_le_of_six_le' hm
  have hK :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Basic.stableKunnethK2
      S α σ hS hα hσ ι d₂ T m hm
  have hF :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.Basic.fiberActionFactorK2
      S α σ hS hα hσ ι d₂ T m hm
  rcases hK with ⟨hKEF, hKEE⟩
  rcases hF with ⟨act, hact_l, hact_r, hfactor⟩
  have hfib_mem :
      cohomologyMap (homotopyFiberIncl (T.kMap m hm1) (emBasepoint m)) (m + (d₂.N - 1)) φ ∈
        indeterminacy S α d₂.z d₂.N d₂.hN m := by
    rw [hφ_fiber]
    refine Submodule.sum_mem _ fun r _ => ?_
    exact Submodule.subset_span ⟨r.1, _, _, rfl⟩
  have hunique :
      ∀ {Y : Type} [TopologicalSpace Y]
        (g₁ g₂ : C(Y, HomotopyFiber (T.kMap m hm1) ((T.kMap m hm1) (emBasepoint m)))),
        cohomologyMap ((homotopyFiberProj _ _).comp g₁) m (ι.ι m) =
          cohomologyMap ((homotopyFiberProj _ _).comp g₂) m (ι.ι m) →
        cohomologyMap g₁ (m + (d₂.N - 1)) φ - cohomologyMap g₂ (m + (d₂.N - 1)) φ ∈
          indeterminacy S α d₂.z d₂.N d₂.hN m := by
    intro Y _ g₁ g₂ hproj
    apply mem_indet_of_counit hα
    obtain ⟨δ, hδ⟩ := hfactor g₁ g₂ hproj
    have hsplit := hKEF (cohomologyMap act (m + (d₂.N - 1)) φ)
    rw [← cohomologyMap_comp_apply act (prodInl _), hact_l,
      ← cohomologyMap_comp_apply act (prodInr _), hact_r] at hsplit
    have hpull :
        cohomologyMap (g₂.comp (geomRealCounit Y)) (m + (d₂.N - 1)) φ =
          cohomologyMap (g₁.comp (geomRealCounit Y)) (m + (d₂.N - 1)) φ +
            cohomologyMap δ (m + (d₂.N - 1))
              (cohomologyMap (homotopyFiberIncl (T.kMap m hm1) (emBasepoint m))
                (m + (d₂.N - 1)) φ) := by
      rw [hδ (m + (d₂.N - 1)) φ, cohomologyMap_comp_apply, hsplit, map_add,
        ← cohomologyMap_comp_apply, fst_comp_prodMk,
        ← cohomologyMap_comp_apply, snd_comp_prodMk]
    have hdiff :
        cohomologyMap (geomRealCounit Y) (m + (d₂.N - 1))
            (cohomologyMap g₁ (m + (d₂.N - 1)) φ - cohomologyMap g₂ (m + (d₂.N - 1)) φ) =
          - cohomologyMap δ (m + (d₂.N - 1))
              (cohomologyMap (homotopyFiberIncl (T.kMap m hm1) (emBasepoint m))
                (m + (d₂.N - 1)) φ) := by
      rw [map_sub, ← cohomologyMap_comp_apply, ← cohomologyMap_comp_apply, hpull]
      abel
    rw [hdiff]
    exact Submodule.neg_mem _ (cohomologyMap_mem_indet hα δ hfib_mem)
  refine ⟨hunique, ?_⟩
  obtain ⟨μ, hμ⟩ :=
    T.base_add_exists m hm1
      (ContinuousMap.fst :
        C(HomotopyFiber (T.kMap m hm1) ((T.kMap m hm1) (emBasepoint m)) ×
            HomotopyFiber (T.kMap m hm1) ((T.kMap m hm1) (emBasepoint m)),
          HomotopyFiber (T.kMap m hm1) ((T.kMap m hm1) (emBasepoint m))))
      (ContinuousMap.snd :
        C(HomotopyFiber (T.kMap m hm1) ((T.kMap m hm1) (emBasepoint m)) ×
            HomotopyFiber (T.kMap m hm1) ((T.kMap m hm1) (emBasepoint m)),
          HomotopyFiber (T.kMap m hm1) ((T.kMap m hm1) (emBasepoint m))))
  let e₀ := hofibBasepoint (T.kMap m hm1) (emBasepoint m)
  have hμl_proj :
      cohomologyMap ((homotopyFiberProj _ _).comp (μ.comp (prodInl e₀))) m (ι.ι m) =
        cohomologyMap ((homotopyFiberProj _ _).comp (ContinuousMap.id _)) m (ι.ι m) := by
    rw [← comp_assoc, cohomologyMap_comp_apply, hμ, map_add,
      ← cohomologyMap_comp_apply, comp_assoc, fst_comp_prodInl,
      ← cohomologyMap_comp_apply, comp_assoc, snd_comp_prodInl,
      cohomologyMap_comp_apply (homotopyFiberProj _ _) (ContinuousMap.const _ e₀),
      cohomologyMap_const_eq_zero e₀ m hm1, add_zero]
  have hμr_proj :
      cohomologyMap ((homotopyFiberProj _ _).comp (μ.comp (prodInr e₀))) m (ι.ι m) =
        cohomologyMap ((homotopyFiberProj _ _).comp (ContinuousMap.id _)) m (ι.ι m) := by
    rw [← comp_assoc, cohomologyMap_comp_apply, hμ, map_add,
      ← cohomologyMap_comp_apply, comp_assoc, fst_comp_prodInr,
      ← cohomologyMap_comp_apply, comp_assoc, snd_comp_prodInr,
      cohomologyMap_comp_apply (homotopyFiberProj _ _) (ContinuousMap.const _ e₀),
      cohomologyMap_const_eq_zero e₀ m hm1, zero_add]
  have hμl_ind :
      cohomologyMap (μ.comp (prodInl e₀)) (m + (d₂.N - 1)) φ - φ ∈
        indeterminacy S α d₂.z d₂.N d₂.hN m := by
    simpa [cohomologyMap_id_apply] using hunique (μ.comp (prodInl e₀)) (ContinuousMap.id _) hμl_proj
  have hμr_ind :
      cohomologyMap (μ.comp (prodInr e₀)) (m + (d₂.N - 1)) φ - φ ∈
        indeterminacy S α d₂.z d₂.N d₂.hN m := by
    simpa [cohomologyMap_id_apply] using hunique (μ.comp (prodInr e₀)) (ContinuousMap.id _) hμr_proj
  have hμ_ind :
      cohomologyMap μ (m + (d₂.N - 1)) φ -
          (cohomologyMap ContinuousMap.fst (m + (d₂.N - 1)) φ +
            cohomologyMap ContinuousMap.snd (m + (d₂.N - 1)) φ) ∈
        indeterminacy S α d₂.z d₂.N d₂.hN m := by
    have hsplit := hKEE (cohomologyMap μ (m + (d₂.N - 1)) φ)
    rw [← cohomologyMap_comp_apply μ (prodInl e₀),
      ← cohomologyMap_comp_apply μ (prodInr e₀)] at hsplit
    have heq :
        cohomologyMap μ (m + (d₂.N - 1)) φ -
            (cohomologyMap ContinuousMap.fst (m + (d₂.N - 1)) φ +
              cohomologyMap ContinuousMap.snd (m + (d₂.N - 1)) φ) =
          cohomologyMap ContinuousMap.fst (m + (d₂.N - 1))
              (cohomologyMap (μ.comp (prodInl e₀)) (m + (d₂.N - 1)) φ - φ) +
            cohomologyMap ContinuousMap.snd (m + (d₂.N - 1))
              (cohomologyMap (μ.comp (prodInr e₀)) (m + (d₂.N - 1)) φ - φ) := by
      rw [map_sub, map_sub]
      nth_rw 1 [hsplit]
      abel
    rw [heq]
    exact Submodule.add_mem _
      (cohomologyMap_mem_indet hα ContinuousMap.fst hμl_ind)
      (cohomologyMap_mem_indet hα ContinuousMap.snd hμr_ind)
  intro Y _ g₁ g₂
  refine ⟨μ.comp (g₁.prodMk g₂), ?_, ?_⟩
  · rw [← comp_assoc, cohomologyMap_comp_apply, hμ, map_add,
      ← cohomologyMap_comp_apply, comp_assoc, fst_comp_prodMk,
      ← cohomologyMap_comp_apply, comp_assoc, snd_comp_prodMk]
  · have heq :
        cohomologyMap (μ.comp (g₁.prodMk g₂)) (m + (d₂.N - 1)) φ -
            (cohomologyMap g₁ (m + (d₂.N - 1)) φ + cohomologyMap g₂ (m + (d₂.N - 1)) φ) =
          cohomologyMap (g₁.prodMk g₂) (m + (d₂.N - 1))
            (cohomologyMap μ (m + (d₂.N - 1)) φ -
              (cohomologyMap ContinuousMap.fst (m + (d₂.N - 1)) φ +
                cohomologyMap ContinuousMap.snd (m + (d₂.N - 1)) φ)) := by
      rw [map_sub, map_add, ← cohomologyMap_comp_apply,
        ← cohomologyMap_comp_apply, fst_comp_prodMk,
        ← cohomologyMap_comp_apply, snd_comp_prodMk]
    rw [heq]
    exact cohomologyMap_mem_indet hα (g₁.prodMk g₂) hμ_ind

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Basic
