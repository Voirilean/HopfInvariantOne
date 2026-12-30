import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.CupStruct.Main
import HopfInvariantOne.Impl.Cohomology.CupComm.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Prim.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepNonVan.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Basic

/-!
# Reduction of `PsiLoopFiberExtX4NonPrim`

Reduces `PsiLoopFiberExtX4NonPrim` to two flat, independent sub-obligations:
1. `PsiLoopH4Span`: `H⁴(Ω E_3; ℤ₂)` is spanned by `u₂²` and `x₄`.
2. `LoopSqZeroExistsNonPrim`: if `z ∈ H³(Y; ℤ₂)` satisfies `z² = 0` and its cohomology
   suspension `u ∈ H²(ΩY; ℤ₂)` satisfies `u² ≠ 0`, then `H⁴(ΩY; ℤ₂)` contains a non-primitive
   class under `loopMul`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Prim.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepNonVan.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Basic

private lemma zmod2_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    v + v = 0 := by
  have h : (2 : ZMod 2) • v = 0 := by simp [CharTwo.two_eq_zero]
  simpa [two_smul] using h

private lemma cohomologyMap_comp_apply {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (x : SingCohomology Z n) :
    cohomologyMap (g.comp f) n x = cohomologyMap f n (cohomologyMap g n x) := by
  rw [HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp, LinearMap.comp_apply]

private lemma cohomologyMap_const_succ_zero {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (y₀ : Y) (n : ℕ)
    (y : SingCohomology Y (n + 1)) :
    cohomologyMap (ContinuousMap.const X y₀) (n + 1) y = 0 := by
  let f₁ : C(X, PUnit.{1}) := ContinuousMap.const X PUnit.unit
  let f₂ : C(PUnit.{1}, Y) := ContinuousMap.const PUnit.{1} y₀
  have hcomp : ContinuousMap.const X y₀ = f₂.comp f₁ := rfl
  rw [hcomp, cohomologyMap_comp_apply]
  haveI := HopfInvariantOne.Impl.Cohomology.SphereCoho.subsingleton_singCohomology_punit_succ n
  rw [Subsingleton.elim (cohomologyMap f₂ (n + 1) y) 0, map_zero]

private lemma homotopyFiber_k_comp_proj_cohomology_zero
    {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (b₀ : K) (n : ℕ) (y : SingCohomology K (n + 1)) :
    cohomologyMap (k.comp (homotopyFiberProj k b₀)) (n + 1) y = 0 := by
  let H : ContinuousMap.Homotopy (ContinuousMap.const (HomotopyFiber k b₀) b₀)
      (k.comp (homotopyFiberProj k b₀)) :=
    { toFun := fun p => p.2.1.2 p.1
      continuous_toFun :=
        ContinuousEval.continuous_eval.comp
          ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prod_mk continuous_fst)
      map_zero_left := fun e => e.2.1
      map_one_left := fun e => e.2.2 }
  rw [← HopfInvariantOne.Impl.Cohomology.Main.homotopy_invariance H (n + 1)]
  exact cohomologyMap_const_succ_zero b₀ n y

private lemma cupProduct_two_primitive {X : Type} [TopologicalSpace X]
    (μ : C(X × X, X)) (u : SingCohomology X 2)
    (hu : cohomologyMap μ 2 u =
      cohomologyMap ContinuousMap.fst 2 u + cohomologyMap ContinuousMap.snd 2 u) :
    cohomologyMap μ 4 (cupProduct 2 2 u u) =
      cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u) +
      cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u) := by
  rw [HopfInvariantOne.Impl.Cohomology.CupStruct.bundle.natural μ 2 2 u u, hu,
      map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
  have hcomm :
      cupProduct 2 2 (cohomologyMap ContinuousMap.snd 2 u)
        (cohomologyMap ContinuousMap.fst 2 u) =
      cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u)
        (cohomologyMap ContinuousMap.snd 2 u) := by
    have hc := HopfInvariantOne.Impl.Cohomology.CupComm.bundle.comm
      (X × X) 2 2 (cohomologyMap ContinuousMap.snd 2 u) (cohomologyMap ContinuousMap.fst 2 u)
    simpa using hc
  rw [hcomm]
  have hcancel :
      cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u) (cohomologyMap ContinuousMap.snd 2 u) +
      cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u) (cohomologyMap ContinuousMap.snd 2 u) = 0 :=
    zmod2_add_self _
  rw [← HopfInvariantOne.Impl.Cohomology.CupStruct.bundle.natural ContinuousMap.fst 2 2 u u,
      ← HopfInvariantOne.Impl.Cohomology.CupStruct.bundle.natural ContinuousMap.snd 2 2 u u]
  calc
    (cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u) +
      cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u) (cohomologyMap ContinuousMap.snd 2 u)) +
    (cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u) (cohomologyMap ContinuousMap.snd 2 u) +
      cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u))
        = cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u) +
          (cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u) (cohomologyMap ContinuousMap.snd 2 u) +
           cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u) (cohomologyMap ContinuousMap.snd 2 u)) +
          cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u) := by abel
    _ = cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u) +
        cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u) := by rw [hcancel, add_zero]

private lemma linear_comb_primitive {X : Type} [TopologicalSpace X]
    (μ : C(X × X, X)) {n : ℕ} (v₁ v₂ : SingCohomology X n)
    (hv₁ : cohomologyMap μ n v₁ =
      cohomologyMap ContinuousMap.fst n v₁ + cohomologyMap ContinuousMap.snd n v₁)
    (hv₂ : cohomologyMap μ n v₂ =
      cohomologyMap ContinuousMap.fst n v₂ + cohomologyMap ContinuousMap.snd n v₂)
    (a b : ZMod 2) :
    cohomologyMap μ n (a • v₁ + b • v₂) =
      cohomologyMap ContinuousMap.fst n (a • v₁ + b • v₂) +
      cohomologyMap ContinuousMap.snd n (a • v₁ + b • v₂) := by
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul,
      map_add, map_smul, map_smul, hv₁, hv₂, smul_add, smul_add]
  abel

theorem psiLoopFiberExtX4NonPrim : PsiLoopFiberExtX4NonPrim := by
  intro S σ hS hσ ι ψ x₄ hx₄ hprim
  let U := ψ.univ 3 (by decide)
  let b₀ := U.kMap (emBasepoint 3)
  let p : C(psiE3 S σ ι ψ, emSpace 3) := homotopyFiberProj U.kMap b₀
  let z : SingCohomology (psiE3 S σ ι ψ) 3 := cohomologyMap p 3 (ι.ι 3)
  have hz_sq : cupProduct 3 3 z z = 0 := by
    have hsq_cup : S.sq 3 3 (ι.ι 3) = cupProduct 3 3 (ι.ι 3) (ι.ι 3) :=
      hS.sq_degree_eq_cup 3 (ι.ι 3)
    have hk1 : cohomologyMap ((emPsiProdProj 3 1).comp U.kMap) 6 (ι.ι 6) = S.sq 3 3 (ι.ι 3) :=
      U.hkMap 1
    calc cupProduct 3 3 z z
        = cohomologyMap p 6 (cupProduct 3 3 (ι.ι 3) (ι.ι 3)) :=
          (HopfInvariantOne.Impl.Cohomology.CupStruct.bundle.natural p 3 3 (ι.ι 3) (ι.ι 3)).symm
      _ = cohomologyMap p 6 (S.sq 3 3 (ι.ι 3)) := by rw [hsq_cup]
      _ = cohomologyMap p 6 (cohomologyMap ((emPsiProdProj 3 1).comp U.kMap) 6 (ι.ι 6)) := by
          rw [hk1]
      _ = cohomologyMap (((emPsiProdProj 3 1).comp U.kMap).comp p) 6 (ι.ι 6) :=
          (cohomologyMap_comp_apply ((emPsiProdProj 3 1).comp U.kMap) p 6 (ι.ι 6)).symm
      _ = cohomologyMap ((emPsiProdProj 3 1).comp (U.kMap.comp p)) 6 (ι.ι 6) := rfl
      _ = cohomologyMap (U.kMap.comp p) 6 (cohomologyMap (emPsiProdProj 3 1) 6 (ι.ι 6)) :=
          cohomologyMap_comp_apply (emPsiProdProj 3 1) (U.kMap.comp p) 6 (ι.ι 6)
      _ = 0 :=
          homotopyFiber_k_comp_proj_cohomology_zero U.kMap b₀ 5
            (cohomologyMap (emPsiProdProj 3 1) 6 (ι.ι 6))
  let u : SingCohomology (psiLoopSpace S σ ι ψ) 2 :=
    (σ.susp 2 (by decide)).symm (cohomologyMap (evalLoop (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)) 3 z)
  have hu_eq : u = psiLoopU2 S σ ι ψ := by
    dsimp only [u, z, psiLoopU2, p, U, b₀]
    rw [← cohomologyMap_comp_apply]
  have hu_sq_ne : cupProduct 2 2 u u ≠ 0 := by
    rw [hu_eq]
    exact (psiLoopU2SqAndFiberNeZero S σ hS hσ ι ψ).1
  obtain ⟨w, hw_nonprim⟩ :=
    loopSqZeroExistsNonPrim S σ hS hσ (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ) z hz_sq hu_sq_ne
  obtain ⟨a, b, hw_span⟩ := psiLoopH4Span S σ hS hσ ι ψ x₄ hx₄ w
  have hu_prim :
      cohomologyMap (loopMul (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)) 2 (psiLoopU2 S σ ι ψ) =
        cohomologyMap ContinuousMap.fst 2 (psiLoopU2 S σ ι ψ) +
        cohomologyMap ContinuousMap.snd 2 (psiLoopU2 S σ ι ψ) := by
    rw [← hu_eq]
    exact loopSuspPrimitive S σ hS hσ (psiE3Base S σ ι ψ) 2 (by decide) z
  have hu2_prim :=
    cupProduct_two_primitive (loopMul (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ))
      (psiLoopU2 S σ ι ψ) hu_prim
  have hw_prim :=
    linear_comb_primitive (loopMul (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ))
      (cupProduct 2 2 (psiLoopU2 S σ ι ψ) (psiLoopU2 S σ ι ψ)) x₄ hu2_prim hprim a b
  rw [← hw_span] at hw_prim
  exact hw_nonprim hw_prim

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.Basic
