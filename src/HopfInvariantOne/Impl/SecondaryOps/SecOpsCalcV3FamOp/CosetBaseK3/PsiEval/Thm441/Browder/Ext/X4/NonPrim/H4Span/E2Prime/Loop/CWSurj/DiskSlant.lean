import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.PathHomotopy
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellDiskProd.SphereProd
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj.SlantMap
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj.DiskCollapse

/-!
# Loop Action and Slant Injectivity on `(ClosedBall 3 × F, S^2 × F)`

1. Defines the left loop-space action `leftLoopAct` on `PullbackPath b₀ f`, `fiberLoopAct` on
   `PathFiber B b₀ b₁`, and `prodLoopAct` on `ClosedBall d × PathFiber B b₀ b₁`.
2. Proves `fiberLoopSlice_bijective`: right-multiplying loops by a fixed path `γ₀ : PathFiber B b₀ b₁`
   induces a bijection on singular cohomology.
3. Proves `disk3_prodLoopAct_slant_injective`: when `H^2(F)` is spanned by a single class `v₂`
   evaluated to `1` on `c₂`, the slanted action `pureSlantCohom c₂ 1 ∘ prodLoopAct^*` is injective
   on `H^5(ClosedBall 3 × F, S^2 × F; ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj

open Classical CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellStepAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.Cohomology.Excision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellDiskProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.Duality
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleEval

/-- Left action of the loop space `PathFiber B b₀ b₀` on `PullbackPath b₀ f` by pre-concatenation:
`((x, γ), ω) ↦ (x, ω * γ)`. -/
noncomputable def leftLoopAct {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
    (b₀ : B) (f : C(X, B)) :
    C(PullbackPath b₀ f × PathFiber B b₀ b₀, PullbackPath b₀ f) where
  toFun p :=
    have hjoin : p.2.1.1 1 = p.1.1.2.1 0 := p.2.2.trans p.1.1.2.2.symm
    ⟨(p.1.1.1, ⟨pathConcatFun p.2.1.1 p.1.1.2.1 hjoin, by
      rw [pathConcatFun_zero]; exact p.2.1.2⟩), by
      change f p.1.1.1 = pathConcatFun p.2.1.1 p.1.1.2.1 hjoin 1
      rw [pathConcatFun_one]; exact p.1.2⟩
  continuous_toFun := by
    have hx : Continuous (fun p : PullbackPath b₀ f × PathFiber B b₀ b₀ => p.1.1.1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have hω : Continuous (fun p : PullbackPath b₀ f × PathFiber B b₀ b₀ => p.2.1.1) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have hγ : Continuous (fun p : PullbackPath b₀ f × PathFiber B b₀ b₀ => p.1.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
    have hcat := continuous_pathConcatFun _ _ hω hγ (fun p => p.2.2.trans p.1.1.2.2.symm)
    exact Continuous.subtype_mk (hx.prod_mk (Continuous.subtype_mk hcat _)) _

lemma leftLoopAct_proj {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
    (b₀ : B) (f : C(X, B)) :
    (pullbackProj b₀ f).comp (leftLoopAct b₀ f) = (pullbackProj b₀ f).comp ContinuousMap.fst := by
  ext p; rfl

lemma leftLoopAct_mapsTo {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
    (b₀ : B) (f : C(X, B)) (A : Set X) :
    Set.MapsTo (leftLoopAct b₀ f) ((pullbackProj b₀ f ⁻¹' A) ×ˢ Set.univ) (pullbackProj b₀ f ⁻¹' A) :=
  fun _ h => h.1

/-- Left action of `PathFiber B b₀ b₀` on `PathFiber B b₀ b₁`: `(γ, ω) ↦ ω * γ`. -/
noncomputable def fiberLoopAct {B : Type} [TopologicalSpace B] (b₀ b₁ : B) :
    C(PathFiber B b₀ b₁ × PathFiber B b₀ b₀, PathFiber B b₀ b₁) where
  toFun p :=
    have hjoin : p.2.1.1 1 = p.1.1.1 0 := p.2.2.trans p.1.1.2.symm
    ⟨⟨pathConcatFun p.2.1.1 p.1.1.1 hjoin, by
      rw [pathConcatFun_zero]; exact p.2.1.2⟩, by
      change pathConcatFun p.2.1.1 p.1.1.1 hjoin 1 = b₁
      rw [pathConcatFun_one]; exact p.1.2⟩
  continuous_toFun := by
    have hω : Continuous (fun p : PathFiber B b₀ b₁ × PathFiber B b₀ b₀ => p.2.1.1) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have hγ : Continuous (fun p : PathFiber B b₀ b₁ × PathFiber B b₀ b₀ => p.1.1.1) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
    have hcat := continuous_pathConcatFun _ _ hω hγ (fun p => p.2.2.trans p.1.1.2.symm)
    exact Continuous.subtype_mk (Continuous.subtype_mk hcat _) _

/-- Slice `ω ↦ ω * γ₀` from `PathFiber B b₀ b₀` to `PathFiber B b₀ b₁`. -/
noncomputable def fiberLoopSlice {B : Type} [TopologicalSpace B] (b₀ b₁ : B)
    (γ₀ : PathFiber B b₀ b₁) : C(PathFiber B b₀ b₀, PathFiber B b₀ b₁) :=
  (fiberLoopAct b₀ b₁).comp ((ContinuousMap.const _ γ₀).prodMk (ContinuousMap.id _))

/-- Product loop action on `ClosedBall d × PathFiber B b₀ b₁`. -/
noncomputable def prodLoopAct {B : Type} [TopologicalSpace B] (b₀ b₁ : B) (d : ℕ) :
    C((ClosedBall d × PathFiber B b₀ b₁) × PathFiber B b₀ b₀, ClosedBall d × PathFiber B b₀ b₁) where
  toFun p := (p.1.1, fiberLoopAct b₀ b₁ (p.1.2, p.2))
  continuous_toFun :=
    (continuous_fst.comp continuous_fst).prod_mk
      ((fiberLoopAct b₀ b₁).continuous.comp ((continuous_snd.comp continuous_fst).prod_mk continuous_snd))

lemma prodLoopAct_fst {B : Type} [TopologicalSpace B] (b₀ b₁ : B) (d : ℕ) :
    (ContinuousMap.fst : C(ClosedBall d × PathFiber B b₀ b₁, ClosedBall d)).comp (prodLoopAct b₀ b₁ d) =
      (ContinuousMap.fst : C(ClosedBall d × PathFiber B b₀ b₁, ClosedBall d)).comp ContinuousMap.fst := by
  ext p; rfl

lemma prodLoopAct_mapsTo {B : Type} [TopologicalSpace B] (b₀ b₁ : B) (d : ℕ) (A : Set (ClosedBall d)) :
    Set.MapsTo (prodLoopAct b₀ b₁ d)
      (((ContinuousMap.fst : C(ClosedBall d × PathFiber B b₀ b₁, ClosedBall d)) ⁻¹' A) ×ˢ Set.univ)
      ((ContinuousMap.fst : C(ClosedBall d × PathFiber B b₀ b₁, ClosedBall d)) ⁻¹' A) :=
  fun _ h => h.1

/-- 3-step cancellation homotopy `(γ * α) * pathRev α ≃ γ` on `PathFiber B b₀ a`. -/
private lemma pathFiber_cancel_homotopic {B : Type} [TopologicalSpace B] {b₀ a c : B}
    (α : C(unitInterval, B)) (hα0 : α 0 = a) :
    let F : C(PathFiber B b₀ a, PathFiber B b₀ a) :=
      ⟨fun γ =>
        have h1 : γ.1.1 1 = α 0 := γ.2.trans hα0.symm
        let p1 := pathConcatFun γ.1.1 α h1
        have h2 : p1 1 = pathRev α 0 := by rw [pathConcatFun_one, pathRev_zero]
        ⟨⟨pathConcatFun p1 (pathRev α) h2, by
          rw [pathConcatFun_zero, pathConcatFun_zero]; exact γ.1.2⟩, by
          change pathConcatFun p1 (pathRev α) h2 1 = a
          rw [pathConcatFun_one, pathRev_one, hα0]⟩, by
        have hγ : Continuous (fun γ : PathFiber B b₀ a => γ.1.1) :=
          continuous_subtype_val.comp continuous_subtype_val
        have hp1 := continuous_pathConcatFun _ _ hγ continuous_const (fun γ => γ.2.trans hα0.symm)
        have hcat := continuous_pathConcatFun _ _ hp1 continuous_const (fun _ => by
          rw [pathConcatFun_one, pathRev_zero])
        exact Continuous.subtype_mk (Continuous.subtype_mk hcat _) _⟩
    ContinuousMap.Homotopic F (ContinuousMap.id _) := by
  intro F
  have hγ : Continuous (fun γ : PathFiber B b₀ a => γ.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  -- Step 1: truncate `α` to `const a`
  let cA : C(unitInterval, B) := ContinuousMap.const unitInterval a
  let G₁ : C(PathFiber B b₀ a, PathFiber B b₀ a) :=
    ⟨fun γ =>
      let p0 := pathConcatFun γ.1.1 cA γ.2
      have hp0 : p0 1 = cA 0 := by rw [pathConcatFun_one]; rfl
      ⟨⟨pathConcatFun p0 cA hp0, by
        rw [pathConcatFun_zero, pathConcatFun_zero]; exact γ.1.2⟩, by
        change pathConcatFun p0 cA hp0 1 = a
        rw [pathConcatFun_one]; rfl⟩, by
      have hp0 := continuous_pathConcatFun _ _ hγ (continuous_const (y := cA)) (fun γ => γ.2)
      have hcat := continuous_pathConcatFun _ _ hp0 (continuous_const (y := cA)) (fun _ => by
        rw [pathConcatFun_one]; rfl)
      exact Continuous.subtype_mk (Continuous.subtype_mk hcat _) _⟩
  let H₁ : ContinuousMap.Homotopy F G₁ :=
    { toFun := fun tγ =>
        let t := unitInterval.symm tγ.1
        let γ := tγ.2
        let αt := pathTrunc t α
        have h1 : γ.1.1 1 = αt 0 := by rw [pathTrunc_zero_val, hα0]; exact γ.2
        let p1 := pathConcatFun γ.1.1 αt h1
        have h2 : p1 1 = pathRev αt 0 := by rw [pathConcatFun_one, pathRev_zero]
        ⟨⟨pathConcatFun p1 (pathRev αt) h2, by
          rw [pathConcatFun_zero, pathConcatFun_zero]; exact γ.1.2⟩, by
          change pathConcatFun p1 (pathRev αt) h2 1 = a
          rw [pathConcatFun_one, pathRev_one, pathTrunc_zero_val, hα0]⟩
      continuous_toFun := by
        have hαt := continuous_pathTrunc _ _ (unitInterval.continuous_symm.comp continuous_fst)
          (continuous_const : Continuous (fun _ : unitInterval × PathFiber B b₀ a => α))
        have hp1 := continuous_pathConcatFun _ _ (hγ.comp continuous_snd) hαt (fun tγ => by
          rw [pathTrunc_zero_val, hα0]; exact tγ.2.2)
        have hcat := continuous_pathConcatFun _ _ hp1 (continuous_pathRev _ hαt) (fun _ => by
          rw [pathConcatFun_one, pathRev_zero])
        exact Continuous.subtype_mk (Continuous.subtype_mk hcat _) _
      map_zero_left := fun γ => by
        apply Subtype.ext; apply Subtype.ext; ext u
        simp only [unitInterval.symm_zero, pathTrunc_at_one]; rfl
      map_one_left := fun γ => by
        apply Subtype.ext; apply Subtype.ext; ext u
        simp only [unitInterval.symm_one, pathTrunc_at_zero]
        change (if (u : ℝ) ≤ 1 / 2 then
            pathConcatFun γ.1.1 (ContinuousMap.const unitInterval (α 0)) _ (leftHalfCoord u)
          else pathRev (ContinuousMap.const unitInterval (α 0)) (rightHalfCoord u)) =
          (if (u : ℝ) ≤ 1 / 2 then
            pathConcatFun γ.1.1 cA γ.2 (leftHalfCoord u)
          else a)
        by_cases hu : (u : ℝ) ≤ 1 / 2
        · rw [if_pos hu, if_pos hu]
          change (if ((leftHalfCoord u : unitInterval) : ℝ) ≤ 1 / 2 then _ else α 0) =
            (if ((leftHalfCoord u : unitInterval) : ℝ) ≤ 1 / 2 then _ else a)
          rw [hα0]
        · rw [if_neg hu, if_neg hu]; exact hα0 }
  -- Step 2: drop outer constant via `pathReparam`
  let G₂ : C(PathFiber B b₀ a, PathFiber B b₀ a) :=
    ⟨fun γ => ⟨⟨pathConcatFun γ.1.1 cA γ.2, by
      rw [pathConcatFun_zero]; exact γ.1.2⟩, by
      change pathConcatFun γ.1.1 cA γ.2 1 = a
      rw [pathConcatFun_one]; rfl⟩, by
      have hp0 := continuous_pathConcatFun _ _ hγ (continuous_const (y := cA)) (fun γ => γ.2)
      exact Continuous.subtype_mk (Continuous.subtype_mk hp0 _) _⟩
  have h2 : ContinuousMap.Homotopic G₁ G₂ := by
    refine ⟨{
      toFun := fun tγ =>
        let p0 := pathConcatFun tγ.2.1.1 cA tγ.2.2
        ⟨⟨pathReparam (unitInterval.symm tγ.1) p0, by
          rw [pathReparam_zero_val, pathConcatFun_zero]; exact tγ.2.1.2⟩, by
          change pathReparam _ p0 1 = a
          rw [pathReparam_one_val, pathConcatFun_one]; rfl⟩
      continuous_toFun := by
        have hp0 := continuous_pathConcatFun _ _ (hγ.comp continuous_snd)
          (continuous_const : Continuous (fun _ : unitInterval × PathFiber B b₀ a => cA))
          (fun tγ => tγ.2.2)
        exact Continuous.subtype_mk (Continuous.subtype_mk
          (continuous_pathReparam _ _ (unitInterval.continuous_symm.comp continuous_fst) hp0) _) _
      map_zero_left := fun γ => by
        apply Subtype.ext; apply Subtype.ext; ext u
        simp only [unitInterval.symm_zero, pathReparam_at_one]
        change (if (u : ℝ) ≤ 1 / 2 then _ else pathConcatFun γ.1.1 cA γ.2 1) =
          (if (u : ℝ) ≤ 1 / 2 then _ else a)
        rw [pathConcatFun_one]; rfl
      map_one_left := fun γ => by
        apply Subtype.ext; apply Subtype.ext; ext u
        simp only [unitInterval.symm_one, pathReparam_at_zero]; rfl }⟩
  -- Step 3: drop inner constant via `pathReparam`
  have h3 : ContinuousMap.Homotopic G₂ (ContinuousMap.id _) := by
    refine ⟨{
      toFun := fun tγ =>
        ⟨⟨pathReparam (unitInterval.symm tγ.1) tγ.2.1.1, by
          rw [pathReparam_zero_val]; exact tγ.2.1.2⟩, by
          change pathReparam _ tγ.2.1.1 1 = a
          rw [pathReparam_one_val]; exact tγ.2.2⟩
      continuous_toFun :=
        Continuous.subtype_mk (Continuous.subtype_mk
          (continuous_pathReparam _ _ (unitInterval.continuous_symm.comp continuous_fst)
            (hγ.comp continuous_snd))
          (fun tγ => by rw [pathReparam_zero_val]; exact tγ.2.1.2))
          (fun tγ => by change pathReparam _ tγ.2.1.1 1 = a; rw [pathReparam_one_val]; exact tγ.2.2)
      map_zero_left := fun γ => by
        apply Subtype.ext; apply Subtype.ext; ext u
        simp only [unitInterval.symm_zero, pathReparam_at_one]
        change (if (u : ℝ) ≤ 1 / 2 then _ else γ.1.1 1) = (if (u : ℝ) ≤ 1 / 2 then _ else a)
        rw [γ.2]
      map_one_left := fun γ => by
        apply Subtype.ext; apply Subtype.ext; ext u
        simp only [unitInterval.symm_one, pathReparam_at_zero]; rfl }⟩
  exact ContinuousMap.Homotopic.trans ⟨H₁⟩ (h2.trans h3)

/-- `fiberLoopSlice b₀ b₁ γ₀ : ΩB → PathFiber B b₀ b₁` induces a bijection on `H^k`. -/
lemma fiberLoopSlice_bijective {B : Type} [TopologicalSpace B] (b₀ b₁ : B)
    (γ₀ : PathFiber B b₀ b₁) (k : ℕ) :
    Function.Bijective (cohomologyMap (fiberLoopSlice b₀ b₁ γ₀) k) := by
  let inv : C(PathFiber B b₀ b₁, PathFiber B b₀ b₀) :=
    ⟨fun γ =>
      have hjoin : γ.1.1 1 = pathRev γ₀.1.1 0 := by rw [pathRev_zero, γ₀.2]; exact γ.2
      ⟨⟨pathConcatFun γ.1.1 (pathRev γ₀.1.1) hjoin, by
        rw [pathConcatFun_zero]; exact γ.1.2⟩, by
        change pathConcatFun γ.1.1 (pathRev γ₀.1.1) hjoin 1 = b₀
        rw [pathConcatFun_one, pathRev_one]; exact γ₀.1.2⟩, by
      have hγ : Continuous (fun γ : PathFiber B b₀ b₁ => γ.1.1) :=
        continuous_subtype_val.comp continuous_subtype_val
      have hcat := continuous_pathConcatFun _ _ hγ continuous_const (fun γ => by
        rw [pathRev_zero, γ₀.2]; exact γ.2)
      exact Continuous.subtype_mk (Continuous.subtype_mk hcat _) _⟩
  have hleft : ContinuousMap.Homotopic (inv.comp (fiberLoopSlice b₀ b₁ γ₀)) (ContinuousMap.id _) :=
    pathFiber_cancel_homotopic (b₀ := b₀) (a := b₀) (c := b₁) γ₀.1.1 γ₀.1.2
  have hright : ContinuousMap.Homotopic ((fiberLoopSlice b₀ b₁ γ₀).comp inv) (ContinuousMap.id _) := by
    have h := pathFiber_cancel_homotopic (b₀ := b₀) (a := b₁) (c := b₀) (pathRev γ₀.1.1)
      (by rw [pathRev_zero, γ₀.2])
    convert h using 1
    apply ContinuousMap.ext; intro γ; apply Subtype.ext; apply Subtype.ext; ext u
    change (if (u : ℝ) ≤ 1 / 2 then _ else γ₀.1.1 (rightHalfCoord u)) =
      (if (u : ℝ) ≤ 1 / 2 then _ else pathRev (pathRev γ₀.1.1) (rightHalfCoord u))
    congr 1; simp [pathRev]
  exact bijective_cohomologyMap_of_homotopyEquiv
    { toFun := fiberLoopSlice b₀ b₁ γ₀, invFun := inv, left_inv := hleft, right_inv := hright } k

/-- Straight-line contraction of `ClosedBall 3` to `0`. -/
private noncomputable def closedBall3Contractible :
    ContinuousMap.Homotopy
      (ContinuousMap.const (ClosedBall 3) (closedBallCenter 3))
      (ContinuousMap.id (ClosedBall 3)) where
  toFun tx :=
    ⟨(tx.1 : ℝ) • tx.2.1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg tx.1.2.1]
      have hx : ‖tx.2.1‖ ≤ 1 := by
        have h := tx.2.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
      nlinarith [tx.1.2.1, tx.1.2.2, norm_nonneg tx.2.1]⟩
  continuous_toFun :=
    continuous_induced_rng.mpr
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd))
  map_zero_left x := by apply Subtype.ext; simp [closedBallCenter]
  map_one_left x := by apply Subtype.ext; simp

/-- `H^5(ClosedBall 3 × F, S^2 × F; ℤ₂) ≃ₗ[ZMod 2] H^2(F; ℤ₂)`. -/
private lemma disk3ProdRel5_equiv (F : Type) [TopologicalSpace F] :
    Nonempty (RelSingCohomology (ClosedBall 3 × F)
      ((ContinuousMap.fst : C(ClosedBall 3 × F, ClosedBall 3)) ⁻¹' closedBallBoundary 2) 5 ≃ₗ[ZMod 2]
      SingCohomology F 2) := by
  let pr₁ : C(ClosedBall 3 × F, ClosedBall 3) := ContinuousMap.fst
  let B : Set (ClosedBall 3 × F) := pr₁ ⁻¹' closedBallBoundary 2
  let jB : C(↥B, ClosedBall 3 × F) := subtypeIncl B
  let πD : C(ClosedBall 3 × F, F) := ContinuousMap.snd
  let ιD : C(F, ClosedBall 3 × F) :=
    ⟨fun f => (closedBallCenter 3, f), continuous_const.prod_mk continuous_id⟩
  have hπDιD : πD.comp ιD = ContinuousMap.id F := by ext f; rfl
  have hιDπD : ContinuousMap.Homotopy (ιD.comp πD) (ContinuousMap.id (ClosedBall 3 × F)) :=
    prodIdHomotopy closedBall3Contractible
  let eB : Sphere 2 × F ≃ₜ ↥B :=
    { toFun := fun q => ⟨(sphereToClosedBall 2 q.1, q.2), ⟨q.1, rfl⟩⟩
      invFun := fun b => (⟨b.1.1.1, by
        rcases b.2 with ⟨s, hs⟩
        have hval : b.1.1.1 = s.1 := (congrArg Subtype.val hs).symm
        rw [hval]; exact s.2⟩, b.1.2)
      left_inv := fun q => Prod.ext (Subtype.ext rfl) rfl
      right_inv := fun b => Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)
      continuous_toFun :=
        (((sphereToClosedBall 2).continuous.comp continuous_fst).prod_mk continuous_snd).subtype_mk _
      continuous_invFun := by
        have h1 : Continuous (fun b : ↥B => b.1.1.1) :=
          continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
        exact (h1.subtype_mk _).prod_mk (continuous_snd.comp continuous_subtype_val) }
  let secB : C(F, ↥B) := (eB : C(Sphere 2 × F, ↥B)).comp (ptIncl 2 F)
  let hi := HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
  let les := HopfInvariantOne.Impl.Cohomology.PairLES.bundle
  let exc := HopfInvariantOne.Impl.Cohomology.Excision.bundle
  let rMap : ∀ k : ℕ, SingCohomology ↥B k →ₗ[ZMod 2] SingCohomology (ClosedBall 3 × F) k :=
    fun k => (cohomologyMap πD k).comp (cohomologyMap secB k)
  have hr : ∀ k : ℕ, (rMap k).comp (cohomologyMap jB k) = LinearMap.id := by
    intro k
    let eD := cohomologyEquivOfHomotopyEquiv hi πD ιD
      (by rw [hπDιD]; exact ContinuousMap.Homotopy.refl _) hιDπD k
    ext x
    have hsec : (πD.comp jB).comp secB = ContinuousMap.id F := by ext f; rfl
    have h1 : cohomologyMap secB k (cohomologyMap jB k (eD (eD.symm x))) = eD.symm x := by
      change ((cohomologyMap secB k).comp ((cohomologyMap jB k).comp (cohomologyMap πD k)))
        (eD.symm x) = eD.symm x
      rw [← cohomologyMap_comp, ← cohomologyMap_comp, hsec, cohomologyMap_id]; rfl
    change eD (cohomologyMap secB k (cohomologyMap jB k x)) = x
    conv_lhs => rw [← eD.apply_symm_apply x]
    rw [h1, eD.apply_symm_apply]
  rcases (relZeroAndSuccOfSplitInj les B rMap hr).2 4 with ⟨eRel⟩
  let eD := cohomologyEquivOfHomotopyEquiv hi πD ιD
    (by rw [hπDιD]; exact ContinuousMap.Homotopy.refl _) hιDπD 4
  have hkerEq : LinearMap.ker (rMap 4) = LinearMap.ker (cohomologyMap secB 4) := by
    ext x; simp only [LinearMap.mem_ker, rMap, LinearMap.comp_apply]
    exact ⟨fun h => eD.injective (by rw [map_zero]; exact h), fun h => by rw [h, map_zero]⟩
  let eCoh : SingCohomology ↥B 4 ≃ₗ[ZMod 2] SingCohomology (Sphere 2 × F) 4 :=
    cohomologyEquivOfHomotopyEquiv hi (eB : C(Sphere 2 × F, ↥B)) (eB.symm : C(↥B, Sphere 2 × F))
      (by rw [show (eB : C(Sphere 2 × F, ↥B)).comp (eB.symm : C(↥B, Sphere 2 × F)) = ContinuousMap.id _
            from ContinuousMap.ext fun b => eB.apply_symm_apply b]; exact ContinuousMap.Homotopy.refl _)
      (by rw [show (eB.symm : C(↥B, Sphere 2 × F)).comp (eB : C(Sphere 2 × F, ↥B)) = ContinuousMap.id _
            from ContinuousMap.ext fun q => eB.symm_apply_apply q]; exact ContinuousMap.Homotopy.refl _) 4
  let eKer : LinearMap.ker (cohomologyMap secB 4) ≃ₗ[ZMod 2] prodKernel 2 F 4 :=
    { toFun := fun x => ⟨eCoh x.1, by
        change cohomologyMap (ptIncl 2 F) 4 (cohomologyMap (eB : C(Sphere 2 × F, ↥B)) 4 x.1) = 0
        rw [← LinearMap.comp_apply, ← cohomologyMap_comp]; exact x.2⟩
      map_add' := fun x y => Subtype.ext (map_add eCoh x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul eCoh c x.1)
      invFun := fun y => ⟨eCoh.symm y.1, by
        change cohomologyMap secB 4 (eCoh.symm y.1) = 0
        dsimp only [secB]; rw [cohomologyMap_comp, LinearMap.comp_apply]
        have hact : cohomologyMap (eB : C(Sphere 2 × F, ↥B)) 4 (eCoh.symm y.1) = y.1 :=
          eCoh.apply_symm_apply y.1
        rw [hact]; exact y.2⟩
      left_inv := fun x => Subtype.ext (eCoh.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eCoh.apply_symm_apply y.1) }
  rcases (prodKernel_equiv hi les exc 2 F 4).2 (by omega) with ⟨eK⟩
  exact ⟨eRel.trans (((LinearEquiv.ofEq _ _ hkerEq).trans eKer).trans eK)⟩

/-- Main disk-product injectivity lemma: on `(ClosedBall 3 × F, S^2 × F)`, when `H^2(F)` is spanned
by `v₂` with `⟨(fiberLoopSlice γ₀)^* v₂, c₂⟩ = 1`, the slanted action `pureSlantCohom c₂ 1 ∘ prodLoopAct^*`
is injective in degree 5. -/
theorem disk3_prodLoopAct_slant_injective
    {B : Type} [TopologicalSpace B] (b₀ b₁ : B)
    (γ₀ : PathFiber B b₀ b₁)
    (v₂ : SingCohomology (PathFiber B b₀ b₁) 2)
    (hspan : ∀ x : SingCohomology (PathFiber B b₀ b₁) 2, ∃ a : ZMod 2, x = a • v₂)
    (c₂ : LinearMap.ker (boundary (PathFiber B b₀ b₀) 1))
    (heval : evalClass (PathFiber B b₀ b₀) 1 c₂
      (cohomologyMap (fiberLoopSlice b₀ b₁ γ₀) 2 v₂) = 1) :
    Function.Injective
      ((pureSlantCohom c₂ 1).comp
        (relCohomologyMap (prodLoopAct b₀ b₁ 3)
          (prodLoopAct_mapsTo b₀ b₁ 3 (closedBallBoundary 2)) 5)) := by
  let F := PathFiber B b₀ b₁
  let Ω := PathFiber B b₀ b₀
  let pr₁ : C(ClosedBall 3 × F, ClosedBall 3) := ContinuousMap.fst
  let E_A : Set (ClosedBall 3 × F) := pr₁ ⁻¹' closedBallBoundary 2
  -- 1. Normalized nonzero relative 3-cocycle `φ₃` on `(ClosedBall 3, S^2)`
  obtain ⟨φ₃, hφ₃_norm, hφ₃_ne⟩ := exists_normalized_relCocycle_disk3
  -- 2. Normalized absolute 2-cocycle `ψ₂` representing `v₂` on `F`
  obtain ⟨ψ_simp, hψ_simp⟩ := rep_by_simpMap 2 (by omega) v₂
  let ψ₂ : LinearMap.ker (coboundary F 2) :=
    ⟨fun σ => (ψ_simp.toFun 2 σ).1 (𝟙 (SimplexCategory.mk 2)), by
      ext σ
      change ∑ i : Fin 4, (ψ_simp.toFun 2 ((singSimpSet F).map (SimplexCategory.δ i) σ)).1
        (𝟙 (SimplexCategory.mk 2)) = 0
      have hsum : (∑ i : Fin 4,
          (ψ_simp.toFun 2 ((singSimpSet F).map (SimplexCategory.δ i) σ)).1
            (𝟙 (SimplexCategory.mk 2))) =
          ∑ i : Fin 4, (ψ_simp.toFun 3 σ).1 (SimplexCategory.δ i ≫ 𝟙 (SimplexCategory.mk 3)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ψ_simp.naturality (SimplexCategory.δ i) σ]
        change (ψ_simp.toFun 3 σ).1 (𝟙 _ ≫ SimplexCategory.δ i) = _
        rw [Category.id_comp, Category.comp_id]
      rw [hsum]
      exact (ψ_simp.toFun 3 σ).2.2 (𝟙 (SimplexCategory.mk 3))⟩
  have hψ₂_norm : IsNormalizedCochain ψ₂.1 := by
    intro k σ α hnotinj
    change (ψ_simp.toFun 2 ((singSimpSet F).map α σ)).1 (𝟙 (SimplexCategory.mk 2)) = 0
    rw [ψ_simp.naturality α σ]
    change (ψ_simp.toFun k σ).1 (𝟙 _ ≫ α) = 0
    rw [Category.id_comp]
    exact (ψ_simp.toFun k σ).2.1 α hnotinj
  have hψ₂_cls : (Submodule.Quotient.mk ψ₂ : SingCohomology F 2) = v₂ := hψ_simp
  -- 3. Relative 5-cocycle `α_rel = fst^* φ₃ ∪ snd^* ψ₂` on `(ClosedBall 3 × F, S^2 × F)`
  have hα_mem : cupCochain 3 2 (cochainPullback pr₁ 3 φ₃.1.1)
      (cochainPullback ContinuousMap.snd 2 ψ₂.1) ∈ RelSingCochain (ClosedBall 3 × F) E_A 5 := by
    intro σ hσ
    change φ₃.1.1 (pr₁.comp (σ.comp (SimplexCategory.toTop.map (frontSimplexHom 3 2)))) *
      ψ₂.1 (ContinuousMap.snd.comp (σ.comp (SimplexCategory.toTop.map (backSimplexHom 3 2)))) = 0
    have hfront : Set.range (pr₁.comp (σ.comp (SimplexCategory.toTop.map (frontSimplexHom 3 2)))) ⊆
        closedBallBoundary 2 := by
      rintro _ ⟨t, rfl⟩; exact hσ ⟨SimplexCategory.toTop.map (frontSimplexHom 3 2) t, rfl⟩
    rw [φ₃.1.2 _ hfront, zero_mul]
  have hα_coc : relCoboundary (ClosedBall 3 × F) E_A 5 ⟨_, hα_mem⟩ = 0 := by
    apply Subtype.ext
    change coboundary (ClosedBall 3 × F) (3 + 2)
      (cupCochain 3 2 (cochainPullback pr₁ 3 φ₃.1.1) (cochainPullback ContinuousMap.snd 2 ψ₂.1)) = 0
    rw [coboundary_cupCochain 3 2]
    have h1 : coboundary (ClosedBall 3 × F) 3 (cochainPullback pr₁ 3 φ₃.1.1) = 0 := by
      have hφ : coboundary (ClosedBall 3) 3 φ₃.1.1 = 0 := congrArg Subtype.val φ₃.2
      funext σ; exact congrFun hφ (pr₁.comp σ)
    have h2 : coboundary (ClosedBall 3 × F) 2 (cochainPullback ContinuousMap.snd 2 ψ₂.1) = 0 := by
      funext σ; exact congrFun ψ₂.2 (ContinuousMap.snd.comp σ)
    rw [h1, h2]
    ext σ; simp [cupCochain, cochainCast]
  let α : RelSingCohomology (ClosedBall 3 × F) E_A 5 :=
    Submodule.Quotient.mk ⟨⟨_, hα_mem⟩, hα_coc⟩
  -- 4. Evaluate `(pureSlantCohom c₂ 1 ∘ prodLoopAct^*) α` along `ι₀ : x ↦ (x, γ₀)`
  let T := (pureSlantCohom c₂ 1).comp
    (relCohomologyMap (prodLoopAct b₀ b₁ 3) (prodLoopAct_mapsTo b₀ b₁ 3 (closedBallBoundary 2)) 5)
  let ι₀ : C(ClosedBall 3, ClosedBall 3 × F) :=
    ⟨fun x => (x, γ₀), continuous_id.prod_mk continuous_const⟩
  have hι₀ : Set.MapsTo ι₀ (closedBallBoundary 2) E_A := fun _ hx => hx
  have hTα_ne : T α ≠ 0 := by
    intro h0
    have hpull0 : relCohomologyMap ι₀ hι₀ 3 (T α) = 0 := by rw [h0, map_zero]
    have hpull_eq : relCohomologyMap ι₀ hι₀ 3 (T α) = Submodule.Quotient.mk φ₃ := by
      change relCohomologyMap ι₀ hι₀ 3
        (pureSlantCohom c₂ 1 (relCohomologyMap (prodLoopAct b₀ b₁ 3)
          (prodLoopAct_mapsTo b₀ b₁ 3 (closedBallBoundary 2)) 5 α)) = _
      rw [pureSlantCohom_natural ι₀ hι₀ c₂ 1]
      apply congrArg Submodule.Quotient.mk; apply Subtype.ext; apply Subtype.ext; funext σ
      let slice := fiberLoopSlice b₀ b₁ γ₀
      have hψ_slice_norm : IsNormalizedCochain (cochainPullback slice 2 ψ₂.1) := by
        intro k τ β hnotinj
        change ψ₂.1 (slice.comp (τ.comp (SimplexCategory.toTop.map β))) = 0
        have hc : slice.comp (τ.comp (SimplexCategory.toTop.map β)) =
            (slice.comp τ).comp (SimplexCategory.toTop.map β) := by ext t; rfl
        rw [hc]; exact hψ₂_norm (slice.comp τ) β hnotinj
      have heval_c₂ : evalCochain Ω 2 (cochainPullback slice 2 ψ₂.1) c₂.1 = 1 := by
        have h := heval
        rw [← hψ₂_cls] at h
        exact h
      change evalCochain (ClosedBall 3 × Ω) 5
        (cupCochain 3 2 (cochainPullback ContinuousMap.fst 3 φ₃.1.1)
          (cochainPullback ContinuousMap.snd 2 (cochainPullback slice 2 ψ₂.1)))
        (ezShuffle 3 2 (Finsupp.single σ 1) c₂.1) = φ₃.1.1 σ
      rw [evalCochain_cup_ezShuffle_eq 3 2 φ₃.1.1 hφ₃_norm _ hψ_slice_norm,
        evalCochain_single, heval_c₂, mul_one]
    exact hφ₃_ne (hpull_eq.symm.trans hpull0)
  -- 5. Since `H^5(D^3 × F, S^2 × F) ≃ H^2(F)` is ≤ 1-dimensional over `ℤ₂`, `T α ≠ 0` implies `T` is injective
  rcases disk3ProdRel5_equiv F with ⟨e⟩
  have hspan_rel : ∀ x : RelSingCohomology (ClosedBall 3 × F) E_A 5, ∃ a : ZMod 2, x = a • α := by
    have heα_ne : e α ≠ 0 := fun h => hTα_ne (by
      have hα0 : α = 0 := e.injective (h.trans (map_zero e).symm)
      rw [hα0, map_zero])
    rcases hspan (e α) with ⟨c, hc⟩
    have hc1 : c = 1 := by
      fin_cases c
      · simp at hc; exact absurd hc heα_ne
      · rfl
    rw [hc1, one_smul] at hc
    intro x
    rcases hspan (e x) with ⟨a, ha⟩
    refine ⟨a, e.injective ?_⟩
    rw [ha, map_smul, hc]
  intro x y hxy
  rcases hspan_rel (x - y) with ⟨a, ha⟩
  have hsub : T (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [ha, map_smul] at hsub
  have ha0 : a = 0 := by
    fin_cases a
    · rfl
    · simp at hsub; exact absurd hsub hTα_ne
  rw [ha0, zero_smul] at ha
  exact sub_eq_zero.mp ha

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj
