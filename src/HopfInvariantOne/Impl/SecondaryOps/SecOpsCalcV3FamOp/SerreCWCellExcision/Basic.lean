import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellStepAux
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.Toolkit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.FiveLemma
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.PathHomotopy
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.OpenCollar

/-!
# Proof of `M10M_SQFAM_SQ_UNIQUE_SUSP_INJ_SERRE_CWCELL_STEP_EXCISION`

Proves `PullbackCellExcisionStatement` via a 5-step commutative ladder of relative
mod 2 singular cohomology isomorphisms:
1. Open-collar thickening `(MappingCone g, AX) ↪ (MappingCone g, Uimg g (1/2))` and
   its lifted thickening on `PullbackPath b₀ f'`.
2. Excision of `(ballImg g (3/4))ᶜ` on both base and pullback.
3. Rescaling homeomorphism `ClosedBall (p + 1) ≃ₜ ↑(((ballImg g (3/4))ᶜ)ᶜ)` and its
   induced homeomorphism on `PullbackPath`.
4. Fiberwise radial trivialization `(ClosedBall (p + 1) × F, pr₁⁻¹ V) → (PullbackPath b₀ fD, pullbackProj⁻¹ V)`
   via `PathHomotopy` + the 5-lemma (`FiveLemma`).
5. Boundary thickening `(ClosedBall (p + 1), S^p) ↪ (ClosedBall (p + 1), V)` and its
   product with `F`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellStepAux
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision

private lemma pathRev_pathRev {B : Type} [TopologicalSpace B] (α : C(unitInterval, B)) :
    pathRev (pathRev α) = α := by
  ext s
  change α (unitInterval.symm (unitInterval.symm s)) = α s
  simp

/-- Generic 3-step fiberwise homotopy canceling `pathConcatFun (pathConcatFun γ α) (pathRev α) ≃ γ`
while preserving the parameter `z` and the path endpoints `γ(0) = b₀` and `γ(1)`. -/
private lemma fiberwise_cancel_homotopic
    {Z B : Type} [TopologicalSpace Z] [TopologicalSpace B] (b₀ : B)
    (γ : Z → PathSpace B b₀) (hγ : Continuous γ)
    (α : Z → C(unitInterval, B)) (hα : Continuous α)
    (hjoin : ∀ z, (γ z).1 1 = α z 0)
    (mkMap : ∀ (ψ : Z → PathSpace B b₀), Continuous ψ → (∀ z, (ψ z).1 1 = (γ z).1 1) → C(Z, Z))
    (mkHom : ∀ (H : unitInterval × Z → PathSpace B b₀) (hHc : Continuous H)
      (hHe : ∀ t z, (H (t, z)).1 1 = (γ z).1 1),
      ContinuousMap.Homotopic
        (mkMap (fun z => H (0, z)) (hHc.comp (continuous_const.prod_mk continuous_id)) (hHe 0))
        (mkMap (fun z => H (1, z)) (hHc.comp (continuous_const.prod_mk continuous_id)) (hHe 1)))
    (hmkMap_congr : ∀ (ψ₁ ψ₂ : Z → PathSpace B b₀) h₁ h₂ e₁ e₂,
      ψ₁ = ψ₂ → mkMap ψ₁ h₁ e₁ = mkMap ψ₂ h₂ e₂) :
    let ψ0 : Z → PathSpace B b₀ := fun z =>
      let p1 := pathConcatFun (γ z).1 (α z) (hjoin z)
      have hp1 : p1 1 = pathRev (α z) 0 := by rw [pathConcatFun_one, pathRev_zero]
      ⟨pathConcatFun p1 (pathRev (α z)) hp1, by
        rw [pathConcatFun_zero, pathConcatFun_zero]; exact (γ z).2⟩
    have hψ0_cont : Continuous ψ0 := by
      have hγ1 := continuous_subtype_val.comp hγ
      have hp1 := continuous_pathConcatFun _ _ hγ1 hα hjoin
      have hcat := continuous_pathConcatFun _ _ hp1 (continuous_pathRev _ hα) (fun z => by
        rw [pathConcatFun_one, pathRev_zero])
      exact Continuous.subtype_mk hcat _
    have hψ0_end : ∀ z, (ψ0 z).1 1 = (γ z).1 1 := fun z => by
      dsimp only [ψ0]
      rw [pathConcatFun_one, pathRev_one]
      exact (hjoin z).symm
    ContinuousMap.Homotopic (mkMap ψ0 hψ0_cont hψ0_end) (mkMap γ hγ (fun _ => rfl)) := by
  intro ψ0 hψ0_cont hψ0_end
  have hγ1 : Continuous (fun z => (γ z).1) := continuous_subtype_val.comp hγ
  -- Step 1: retract `α` to `const (α 0)` via `pathTrunc`
  let H₁ : unitInterval × Z → PathSpace B b₀ := fun tz =>
    let t := unitInterval.symm tz.1
    let z := tz.2
    let αt := pathTrunc t (α z)
    have h1 : (γ z).1 1 = αt 0 := by rw [pathTrunc_zero_val]; exact hjoin z
    let p1 := pathConcatFun (γ z).1 αt h1
    have h2 : p1 1 = pathRev αt 0 := by rw [pathConcatFun_one, pathRev_zero]
    ⟨pathConcatFun p1 (pathRev αt) h2, by
      rw [pathConcatFun_zero, pathConcatFun_zero]; exact (γ z).2⟩
  have hH₁_cont : Continuous H₁ := by
    have ht : Continuous (fun tz : unitInterval × Z => unitInterval.symm tz.1) :=
      unitInterval.continuous_symm.comp continuous_fst
    have hαt := continuous_pathTrunc _ _ ht (hα.comp continuous_snd)
    have hp1 := continuous_pathConcatFun _ _ (hγ1.comp continuous_snd) hαt (fun tz => by
      rw [pathTrunc_zero_val]; exact hjoin tz.2)
    have hcat := continuous_pathConcatFun _ _ hp1 (continuous_pathRev _ hαt) (fun tz => by
      rw [pathConcatFun_one, pathRev_zero])
    exact Continuous.subtype_mk hcat _
  have hH₁_end : ∀ t z, (H₁ (t, z)).1 1 = (γ z).1 1 := fun t z => by
    dsimp only [H₁]
    rw [pathConcatFun_one, pathRev_one, pathTrunc_zero_val]
    exact (hjoin z).symm
  -- Step 2: drop outer `const` via `pathReparam`
  let H₂ : unitInterval × Z → PathSpace B b₀ := fun tz =>
    let t := unitInterval.symm tz.1
    let z := tz.2
    let p0 := pathConcatFun (γ z).1 (ContinuousMap.const unitInterval ((γ z).1 1)) rfl
    ⟨pathReparam t p0, by
      rw [pathReparam_zero_val, pathConcatFun_zero]; exact (γ z).2⟩
  have hconst_cont : Continuous (fun z : Z => ContinuousMap.const unitInterval ((γ z).1 1)) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (ContinuousEvalConst.continuous_eval_const (1 : unitInterval)).comp (hγ1.comp continuous_fst)
  have hp0_cont : Continuous (fun z : Z => pathConcatFun (γ z).1 (ContinuousMap.const unitInterval ((γ z).1 1)) rfl) :=
    continuous_pathConcatFun _ _ hγ1 hconst_cont (fun _ => rfl)
  have hH₂_cont : Continuous H₂ :=
    Continuous.subtype_mk
      (continuous_pathReparam _ _ (unitInterval.continuous_symm.comp continuous_fst)
        (hp0_cont.comp continuous_snd)) _
  have hH₂_end : ∀ t z, (H₂ (t, z)).1 1 = (γ z).1 1 := fun t z => by
    change pathReparam _ _ 1 = (γ z).1 1
    rw [pathReparam_one_val, pathConcatFun_one]; rfl
  -- Step 3: drop inner `const` via `pathReparam`
  let H₃ : unitInterval × Z → PathSpace B b₀ := fun tz =>
    ⟨pathReparam (unitInterval.symm tz.1) (γ tz.2).1, by
      rw [pathReparam_zero_val]; exact (γ tz.2).2⟩
  have hH₃_cont : Continuous H₃ :=
    Continuous.subtype_mk
      (continuous_pathReparam _ _ (unitInterval.continuous_symm.comp continuous_fst)
        (hγ1.comp continuous_snd)) _
  have hH₃_end : ∀ t z, (H₃ (t, z)).1 1 = (γ z).1 1 := fun t z => by
    change pathReparam _ _ 1 = (γ z).1 1
    rw [pathReparam_one_val]
  -- Match endpoints between steps
  have h0_eq : (fun z => H₁ (0, z)) = ψ0 := by
    funext z; apply Subtype.ext; ext u
    dsimp only [H₁, ψ0]
    simp only [unitInterval.symm_zero, pathTrunc_at_one]
  have h12_eq : (fun z => H₁ (1, z)) = (fun z => H₂ (0, z)) := by
    funext z; apply Subtype.ext; ext u
    dsimp only [H₁, H₂]
    simp only [unitInterval.symm_one, unitInterval.symm_zero, pathTrunc_at_zero, pathReparam_at_one]
    change (if (u : ℝ) ≤ 1 / 2 then
        pathConcatFun (γ z).1 (ContinuousMap.const unitInterval (α z 0)) _ (leftHalfCoord u)
      else pathRev (ContinuousMap.const unitInterval (α z 0)) (rightHalfCoord u)) =
      (if (u : ℝ) ≤ 1 / 2 then
        pathConcatFun (γ z).1 (ContinuousMap.const unitInterval ((γ z).1 1)) rfl (leftHalfCoord u)
      else pathConcatFun (γ z).1 (ContinuousMap.const unitInterval ((γ z).1 1)) rfl 1)
    by_cases hu : (u : ℝ) ≤ 1 / 2
    · rw [if_pos hu, if_pos hu]
      change (if ((leftHalfCoord u : unitInterval) : ℝ) ≤ 1 / 2 then _ else α z 0) =
        (if ((leftHalfCoord u : unitInterval) : ℝ) ≤ 1 / 2 then _ else (γ z).1 1)
      rw [hjoin z]
    · rw [if_neg hu, if_neg hu, pathConcatFun_one]
      exact (hjoin z).symm
  have h23_eq : (fun z => H₂ (1, z)) = (fun z => H₃ (0, z)) := by
    funext z; apply Subtype.ext; ext u
    dsimp only [H₂, H₃]
    simp only [unitInterval.symm_one, unitInterval.symm_zero, pathReparam_at_zero, pathReparam_at_one]
  have h3_eq : (fun z => H₃ (1, z)) = γ := by
    funext z; apply Subtype.ext; ext u
    dsimp only [H₃]
    simp only [unitInterval.symm_one, pathReparam_at_zero]
  have s1 := mkHom H₁ hH₁_cont hH₁_end
  have s2 := mkHom H₂ hH₂_cont hH₂_end
  have s3 := mkHom H₃ hH₃_cont hH₃_end
  have hs0 := hmkMap_congr _ _ (hH₁_cont.comp (continuous_const.prod_mk continuous_id)) hψ0_cont (hH₁_end 0) hψ0_end h0_eq
  have hs12 := hmkMap_congr _ _ (hH₁_cont.comp (continuous_const.prod_mk continuous_id)) (hH₂_cont.comp (continuous_const.prod_mk continuous_id)) (hH₁_end 1) (hH₂_end 0) h12_eq
  have hs23 := hmkMap_congr _ _ (hH₂_cont.comp (continuous_const.prod_mk continuous_id)) (hH₃_cont.comp (continuous_const.prod_mk continuous_id)) (hH₂_end 1) (hH₃_end 0) h23_eq
  have hs3 := hmkMap_congr _ _ (hH₃_cont.comp (continuous_const.prod_mk continuous_id)) hγ (hH₃_end 1) (fun _ => rfl) h3_eq
  erw [hs0, hs12] at s1
  erw [hs23] at s2
  erw [hs3] at s3
  exact (s1.trans s2).trans s3

/-- Radial path `s ↦ fD (s • x)` in `B` from `fD 0` to `fD x`. -/
private noncomputable def radPath {B : Type} [TopologicalSpace B] {p : ℕ}
    (fD : C(ClosedBall (p + 1), B)) (x : ClosedBall (p + 1)) : C(unitInterval, B) where
  toFun s := fD ⟨(s : ℝ) • x.1, by
    have hx : ‖x.1‖ ≤ 1 := norm_le_one_closedBall x
    have hle : ‖(s : ℝ) • x.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg s.2.1]
      nlinarith [s.2.2, norm_nonneg x.1]
    simpa [Metric.mem_closedBall, dist_eq_norm] using hle⟩
  continuous_toFun :=
    fD.continuous.comp (continuous_induced_rng.mpr (continuous_subtype_val.smul continuous_const))

private lemma continuous_radPath {B : Type} [TopologicalSpace B] {p : ℕ}
    (fD : C(ClosedBall (p + 1), B)) : Continuous (radPath fD) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact fD.continuous.comp (continuous_induced_rng.mpr
    ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)))

private lemma radPath_zero {B : Type} [TopologicalSpace B] {p : ℕ}
    (fD : C(ClosedBall (p + 1), B)) (x : ClosedBall (p + 1)) :
    radPath fD x 0 = fD (closedBallCenter (p + 1)) := by
  change fD ⟨((0 : unitInterval) : ℝ) • x.1, _⟩ = fD (closedBallCenter (p + 1))
  congr 1; apply Subtype.ext; simp [closedBallCenter]

private lemma radPath_one {B : Type} [TopologicalSpace B] {p : ℕ}
    (fD : C(ClosedBall (p + 1), B)) (x : ClosedBall (p + 1)) :
    radPath fD x 1 = fD x := by
  change fD ⟨((1 : unitInterval) : ℝ) • x.1, _⟩ = fD x
  congr 1; apply Subtype.ext; simp

/-- Step 4: Fiberwise radial trivialization `Φ : (ClosedBall (p + 1) × F, pr₁⁻¹ V) → (PullbackPath b₀ fD, π⁻¹ V)`
induces bijections in relative mod 2 singular cohomology in every degree `q`. -/
private lemma radial_trivialization_bijective
    {B : Type} [TopologicalSpace B] (b₀ : B) {p : ℕ}
    (fD : C(ClosedBall (p + 1), B)) (V : Set (ClosedBall (p + 1))) (q : ℕ) :
    let F := PathFiber B b₀ (fD (closedBallCenter (p + 1)))
    let pr₁ : C(ClosedBall (p + 1) × F, ClosedBall (p + 1)) := ContinuousMap.fst
    ∃ (Φ : C(ClosedBall (p + 1) × F, PullbackPath b₀ fD))
      (hΦ : Set.MapsTo Φ (pr₁ ⁻¹' V) (pullbackProj b₀ fD ⁻¹' V)),
      (pullbackProj b₀ fD).comp Φ = pr₁ ∧
      Function.Bijective (relCohomologyMap Φ hΦ q) := by
  intro F pr₁
  let Φ : C(ClosedBall (p + 1) × F, PullbackPath b₀ fD) :=
    ⟨fun xf =>
      have hjoin : xf.2.1.1 1 = radPath fD xf.1 0 := xf.2.2.trans (radPath_zero fD xf.1).symm
      ⟨(xf.1, ⟨pathConcatFun xf.2.1.1 (radPath fD xf.1) hjoin, by
        rw [pathConcatFun_zero]; exact xf.2.1.2⟩), by
        change fD xf.1 = pathConcatFun xf.2.1.1 (radPath fD xf.1) hjoin 1
        rw [pathConcatFun_one, radPath_one]⟩, by
      have hγ_cont : Continuous (fun xf : ClosedBall (p + 1) × F => xf.2.1.1) :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
      have hcat := continuous_pathConcatFun _ _ hγ_cont
        ((continuous_radPath fD).comp continuous_fst)
        (fun xf => xf.2.2.trans (radPath_zero fD xf.1).symm)
      exact Continuous.subtype_mk (continuous_fst.prod_mk (Continuous.subtype_mk hcat _)) _⟩
  let Ψ : C(PullbackPath b₀ fD, ClosedBall (p + 1) × F) :=
    ⟨fun e =>
      have hjoin : e.1.2.1 1 = pathRev (radPath fD e.1.1) 0 := by
        rw [pathRev_zero, radPath_one]; exact e.2.symm
      (e.1.1, ⟨⟨pathConcatFun e.1.2.1 (pathRev (radPath fD e.1.1)) hjoin, by
        rw [pathConcatFun_zero]; exact e.1.2.2⟩, by
        change pathConcatFun e.1.2.1 (pathRev (radPath fD e.1.1)) hjoin 1 =
          fD (closedBallCenter (p + 1))
        rw [pathConcatFun_one, pathRev_one, radPath_zero]⟩), by
      have hx_cont : Continuous (fun e : PullbackPath b₀ fD => e.1.1) :=
        continuous_fst.comp continuous_subtype_val
      have hγ_cont : Continuous (fun e : PullbackPath b₀ fD => e.1.2.1) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      have hrev_cont := continuous_pathRev _ ((continuous_radPath fD).comp hx_cont)
      have hcat := continuous_pathConcatFun _ _ hγ_cont hrev_cont (fun e => by
        rw [pathRev_zero]
        dsimp only [Function.comp_apply]
        rw [radPath_one]
        exact e.2.symm)
      exact hx_cont.prod_mk (Continuous.subtype_mk (Continuous.subtype_mk hcat _) _)⟩
  have hcomm : (pullbackProj b₀ fD).comp Φ = pr₁ := by ext xf; rfl
  have hΦ : Set.MapsTo Φ (pr₁ ⁻¹' V) (pullbackProj b₀ fD ⁻¹' V) := fun xf hxf => hxf
  have hΨ : Set.MapsTo Ψ (pullbackProj b₀ fD ⁻¹' V) (pr₁ ⁻¹' V) := fun e he => he
  -- Total-space homotopy equivalence `Φ, Ψ`
  have hleft_tot : ContinuousMap.Homotopic (Ψ.comp Φ) (ContinuousMap.id _) := by
    let mkMap : ∀ (ψ : ClosedBall (p + 1) × F → PathSpace B b₀), Continuous ψ →
        (∀ xf, (ψ xf).1 1 = xf.2.1.1 1) → C(ClosedBall (p + 1) × F, ClosedBall (p + 1) × F) :=
      fun ψ hψ he =>
        ⟨fun xf => (xf.1, ⟨ψ xf, (he xf).trans xf.2.2⟩),
          continuous_fst.prod_mk (Continuous.subtype_mk hψ _)⟩
    have h := fiberwise_cancel_homotopic (Z := ClosedBall (p + 1) × F) b₀
      (fun xf => xf.2.1) (continuous_subtype_val.comp continuous_snd)
      (fun xf => radPath fD xf.1) ((continuous_radPath fD).comp continuous_fst)
      (fun xf => xf.2.2.trans (radPath_zero fD xf.1).symm)
      mkMap
      (fun H hHc hHe => ⟨{
        toContinuousMap :=
          ⟨fun txf => (txf.2.1, ⟨H txf, (hHe txf.1 txf.2).trans txf.2.2.2⟩),
            (continuous_fst.comp continuous_snd).prod_mk (Continuous.subtype_mk hHc _)⟩
        map_zero_left := fun _ => rfl
        map_one_left := fun _ => rfl }⟩)
      (fun _ _ _ _ _ _ hEq => by subst hEq; rfl)
    convert h using 1
  have hright_tot : ContinuousMap.Homotopic (Φ.comp Ψ) (ContinuousMap.id _) := by
    let mkMap : ∀ (ψ : PullbackPath b₀ fD → PathSpace B b₀), Continuous ψ →
        (∀ e, (ψ e).1 1 = e.1.2.1 1) → C(PullbackPath b₀ fD, PullbackPath b₀ fD) :=
      fun ψ hψ he =>
        ⟨fun e => ⟨(e.1.1, ψ e), e.2.trans (he e).symm⟩,
          Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prod_mk hψ) _⟩
    have h := fiberwise_cancel_homotopic (Z := PullbackPath b₀ fD) b₀
      (fun e => e.1.2) (continuous_snd.comp continuous_subtype_val)
      (fun e => pathRev (radPath fD e.1.1))
      (continuous_pathRev _ ((continuous_radPath fD).comp (continuous_fst.comp continuous_subtype_val)))
      (fun e => by rw [pathRev_zero, radPath_one]; exact e.2.symm)
      mkMap
      (fun H hHc hHe => ⟨{
        toContinuousMap :=
          ⟨fun te => ⟨(te.2.1.1, H te), te.2.2.trans (hHe te.1 te.2).symm⟩,
            Continuous.subtype_mk
              ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prod_mk hHc) _⟩
        map_zero_left := fun _ => rfl
        map_one_left := fun _ => rfl }⟩)
      (fun _ _ _ _ _ _ hEq => by subst hEq; rfl)
    convert h using 1
    apply ContinuousMap.ext; intro e; apply Subtype.ext; apply Prod.ext
    · rfl
    · apply Subtype.ext; ext u
      change (if (u : ℝ) ≤ 1 / 2 then _ else radPath fD e.1.1 (rightHalfCoord u)) =
        (if (u : ℝ) ≤ 1 / 2 then _ else pathRev (pathRev (radPath fD e.1.1)) (rightHalfCoord u))
      rw [pathRev_pathRev]; rfl
  -- Subspace homotopy equivalence `restrictPairMap Φ hΦ, restrictPairMap Ψ hΨ`
  have hleft_sub : ContinuousMap.Homotopic
      ((restrictPairMap Ψ hΨ).comp (restrictPairMap Φ hΦ)) (ContinuousMap.id _) := by
    let Z := (pr₁ ⁻¹' V : Set (ClosedBall (p + 1) × F))
    let mkMap : ∀ (ψ : Z → PathSpace B b₀), Continuous ψ →
        (∀ xf, (ψ xf).1 1 = xf.1.2.1.1 1) → C(Z, Z) :=
      fun ψ hψ he =>
        ⟨fun xf => ⟨(xf.1.1, ⟨ψ xf, (he xf).trans xf.1.2.2⟩), xf.2⟩,
          Continuous.subtype_mk
            ((continuous_fst.comp continuous_subtype_val).prod_mk (Continuous.subtype_mk hψ _)) _⟩
    have h := fiberwise_cancel_homotopic (Z := Z) b₀
      (fun xf => xf.1.2.1) (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
      (fun xf => radPath fD xf.1.1)
      ((continuous_radPath fD).comp (continuous_fst.comp continuous_subtype_val))
      (fun xf => xf.1.2.2.trans (radPath_zero fD xf.1.1).symm)
      mkMap
      (fun H hHc hHe => ⟨{
        toContinuousMap :=
          ⟨fun txf => ⟨(txf.2.1.1, ⟨H txf, (hHe txf.1 txf.2).trans txf.2.1.2.2⟩), txf.2.2⟩,
            Continuous.subtype_mk
              ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prod_mk
                (Continuous.subtype_mk hHc _)) _⟩
        map_zero_left := fun _ => rfl
        map_one_left := fun _ => rfl }⟩)
      (fun _ _ _ _ _ _ hEq => by subst hEq; rfl)
    convert h using 1
  have hright_sub : ContinuousMap.Homotopic
      ((restrictPairMap Φ hΦ).comp (restrictPairMap Ψ hΨ)) (ContinuousMap.id _) := by
    let Z := (pullbackProj b₀ fD ⁻¹' V : Set (PullbackPath b₀ fD))
    let mkMap : ∀ (ψ : Z → PathSpace B b₀), Continuous ψ →
        (∀ e, (ψ e).1 1 = e.1.1.2.1 1) → C(Z, Z) :=
      fun ψ hψ he =>
        ⟨fun e => ⟨⟨(e.1.1.1, ψ e), e.1.2.trans (he e).symm⟩, e.2⟩,
          Continuous.subtype_mk (Continuous.subtype_mk
            ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prod_mk hψ) _) _⟩
    have h := fiberwise_cancel_homotopic (Z := Z) b₀
      (fun e => e.1.1.2) (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      (fun e => pathRev (radPath fD e.1.1.1))
      (continuous_pathRev _ ((continuous_radPath fD).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))))
      (fun e => by rw [pathRev_zero, radPath_one]; exact e.1.2.symm)
      mkMap
      (fun H hHc hHe => ⟨{
        toContinuousMap :=
          ⟨fun te => ⟨⟨(te.2.1.1.1, H te), te.2.1.2.trans (hHe te.1 te.2).symm⟩, te.2.2⟩,
            Continuous.subtype_mk (Continuous.subtype_mk
              ((continuous_fst.comp (continuous_subtype_val.comp
                (continuous_subtype_val.comp continuous_snd))).prod_mk hHc) _) _⟩
        map_zero_left := fun _ => rfl
        map_one_left := fun _ => rfl }⟩)
      (fun _ _ _ _ _ _ hEq => by subst hEq; rfl)
    convert h using 1
    apply ContinuousMap.ext; intro e; apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · rfl
    · apply Subtype.ext; ext u
      change (if (u : ℝ) ≤ 1 / 2 then _ else radPath fD e.1.1.1 (rightHalfCoord u)) =
        (if (u : ℝ) ≤ 1 / 2 then _ else pathRev (pathRev (radPath fD e.1.1.1)) (rightHalfCoord u))
      rw [pathRev_pathRev]; rfl
  refine ⟨Φ, hΦ, hcomm, ?_⟩
  apply bijective_relCohomologyMap_of_abs_and_sub_bijective Φ hΦ
  · intro k
    exact bijective_cohomologyMap_of_homotopyEquiv
      { toFun := Φ, invFun := Ψ, left_inv := hleft_tot, right_inv := hright_tot } k
  · intro k
    exact bijective_cohomologyMap_of_homotopyEquiv
      { toFun := restrictPairMap Φ hΦ, invFun := restrictPairMap Ψ hΨ,
        left_inv := hleft_sub, right_inv := hright_sub } k

/-- Main theorem for card `M10M_SQFAM_SQ_UNIQUE_SUSP_INJ_SERRE_CWCELL_STEP_EXCISION`. -/
theorem pullbackCellExcision : PullbackCellExcisionStatement := by
  intro B _ b₀ X p _hp g f' F AX pr₁ q
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hab : (1 / 2 : ℝ) < 3 / 4 := by norm_num
  have hb0 : (0 : ℝ) < 3 / 4 := by norm_num
  have hb1 : (3 / 4 : ℝ) < 1 := by norm_num
  have hr0 : (0 : ℝ) < 2 / 3 := by norm_num
  have hr1 : (2 / 3 : ℝ) < 1 := by norm_num
  let π := pullbackProj b₀ f'
  let U_M := Uimg g (1 / 2)
  let U_E := π ⁻¹' U_M
  let K_M := ballImg g (3 / 4)
  let K_E := π ⁻¹' K_M
  -- Step 1: Thickening `(M, AX) ↪ (M, U_M)` and `(E, π⁻¹ AX) ↪ (E, U_E)`
  have hsub_M : AX ⊆ U_M := subset_Uimg_AX g (1 / 2)
  have hsub_E : π ⁻¹' AX ⊆ U_E := Set.preimage_mono hsub_M
  have hstep1_M : Function.Bijective (relCohomologyMap (ContinuousMap.id _) hsub_M q) :=
    bijective_relCohomologyMap_thicken hsub_M (homotopyEquiv_AX_Uimg g ha0 ha1) rfl q
  have hstep1_E : Function.Bijective (relCohomologyMap (ContinuousMap.id _) hsub_E q) :=
    bijective_relCohomologyMap_thicken hsub_E
      (homotopyEquiv_pullbackAX_pullbackUimg b₀ g f' ha0 ha1) rfl q
  have hcomm1 : ∀ x,
      relCohomologyMap (ContinuousMap.id _) hsub_E q
        (relCohomologyMap π (Set.mapsTo_preimage π U_M) q x) =
      relCohomologyMap π (Set.mapsTo_preimage π AX) q
        (relCohomologyMap (ContinuousMap.id _) hsub_M q x) := fun x => by
    have hL := LinearMap.congr_fun
      (relCohomologyMap_comp π (Set.mapsTo_preimage π U_M) (ContinuousMap.id _) hsub_E q).symm x
    have hR := LinearMap.congr_fun
      (relCohomologyMap_comp (ContinuousMap.id _) hsub_M π (Set.mapsTo_preimage π AX) q).symm x
    exact hL.trans ((LinearMap.congr_fun (relCohomologyMap_congr (by ext e; rfl) _ _ q) x).trans hR.symm)
  -- Step 2: Excision of `K_Mᶜ` and `K_Eᶜ`
  have hcl_M : closure (K_Mᶜ) ⊆ interior U_M :=
    closure_compl_ballImg_subset_interior_Uimg g hab hb1
  have hcl_E : closure (K_Eᶜ) ⊆ interior U_E := by
    have h1 : K_Eᶜ = π ⁻¹' (K_Mᶜ) := rfl
    rw [h1]
    exact (π.continuous.closure_preimage_subset _).trans
      ((Set.preimage_mono hcl_M).trans (preimage_interior_subset_interior_preimage π.continuous))
  have hstep2_M : Function.Bijective
      (relCohomologyMap (X := ↑((K_Mᶜ)ᶜ : Set (MappingCone g))) (Y := MappingCone g)
        (A := { z : ↑((K_Mᶜ)ᶜ : Set (MappingCone g)) | (z : MappingCone g) ∈ U_M }) (B := U_M)
        (subtypeIncl ((K_Mᶜ)ᶜ : Set (MappingCone g))) (fun _ hz => hz) q) :=
    HopfInvariantOne.Impl.Cohomology.Main.excision (K_Mᶜ) U_M hcl_M q
  have hstep2_E : Function.Bijective
      (relCohomologyMap (X := ↑((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f'))) (Y := PullbackPath b₀ f')
        (A := { e : ↑((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f')) | (e : PullbackPath b₀ f') ∈ U_E }) (B := U_E)
        (subtypeIncl ((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f'))) (fun _ he => he) q) :=
    HopfInvariantOne.Impl.Cohomology.Main.excision (K_Eᶜ) U_E hcl_E q
  let πK : C(↑((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f')), ↑((K_Mᶜ)ᶜ : Set (MappingCone g))) :=
    ⟨fun e => ⟨π e.1, e.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hπK_maps : Set.MapsTo πK
      { e : ↑((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f')) | (e : PullbackPath b₀ f') ∈ U_E }
      { z : ↑((K_Mᶜ)ᶜ : Set (MappingCone g)) | (z : MappingCone g) ∈ U_M } := fun _ he => he
  have hcomm2 : ∀ x,
      relCohomologyMap πK hπK_maps q
        (relCohomologyMap (subtypeIncl ((K_Mᶜ)ᶜ : Set (MappingCone g))) (fun _ hz => hz) q x) =
      relCohomologyMap (subtypeIncl ((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f'))) (fun _ he => he) q
        (relCohomologyMap π (Set.mapsTo_preimage π U_M) q x) := fun x => by
    have hL := LinearMap.congr_fun
      (relCohomologyMap_comp (subtypeIncl ((K_Mᶜ)ᶜ : Set (MappingCone g))) (fun _ hz => hz)
        πK hπK_maps q).symm x
    have hR := LinearMap.congr_fun
      (relCohomologyMap_comp π (Set.mapsTo_preimage π U_M)
        (subtypeIncl ((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f'))) (fun _ he => he) q).symm x
    exact hL.trans ((LinearMap.congr_fun (relCohomologyMap_congr (by ext e; rfl) _ _ q) x).trans hR.symm)
  -- Step 3: Homeomorphism `eM : ClosedBall (p + 1) ≃ₜ ↑((K_Mᶜ)ᶜ)` and `eE : PullbackPath b₀ fD ≃ₜ ↑((K_Eᶜ)ᶜ)`
  let eM : ClosedBall (p + 1) ≃ₜ ↑((K_Mᶜ)ᶜ : Set (MappingCone g)) :=
    ((scaleBallHomeo p hb0 hb1).trans (homeomorph_DbSet_ballImg g hb1)).trans
      (Homeomorph.setCongr (compl_compl K_M).symm)
  let V : Set (ClosedBall (p + 1)) := { x | (2 / 3 : ℝ) < ‖x.1‖ }
  have heM_val : ∀ x : ClosedBall (p + 1),
      (eM x).1 = mappingConeInl g ((scaleBallHomeo p hb0 hb1 x).1) := fun _ => rfl
  have heM_mem : ∀ x : ClosedBall (p + 1), (eM x).1 ∈ U_M ↔ x ∈ V := fun x => by
    rw [heM_val, mem_Uimg_iff_of_inl g ha1]
    change (1 / 2 : ℝ) < ‖(3 / 4 : ℝ) • x.1‖ ↔ (2 / 3 : ℝ) < ‖x.1‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb0]
    constructor <;> intro h <;> linarith
  let fD : C(ClosedBall (p + 1), B) :=
    f'.comp ((subtypeIncl ((K_Mᶜ)ᶜ : Set (MappingCone g))).comp eM.toContinuousMap)
  have hfD_center : fD (closedBallCenter (p + 1)) =
      f' (mappingConeInl g (closedBallCenter (p + 1))) := by
    change f' (mappingConeInl g ((scaleBallHomeo p hb0 hb1 (closedBallCenter (p + 1))).1)) = _
    congr 2; apply Subtype.ext
    change (3 / 4 : ℝ) • (0 : EuclideanSpace ℝ (Fin (p + 1))) = 0
    simp
  let eE : PullbackPath b₀ fD ≃ₜ ↑((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f')) :=
    { toFun := fun e =>
        ⟨⟨((eM e.1.1).1, e.1.2), e.2⟩, (eM e.1.1).2⟩
      invFun := fun e =>
        ⟨(eM.symm ⟨e.1.1.1, e.2⟩, e.1.1.2), by
          change f' (eM (eM.symm ⟨e.1.1.1, e.2⟩)).1 = e.1.1.2.1 1
          rw [eM.apply_symm_apply]
          exact e.1.2⟩
      left_inv := fun e => by
        apply Subtype.ext; apply Prod.ext
        · exact eM.symm_apply_apply e.1.1
        · rfl
      right_inv := fun e => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · exact congrArg Subtype.val (eM.apply_symm_apply ⟨e.1.1.1, e.2⟩)
        · rfl
      continuous_toFun :=
        continuous_induced_rng.mpr (continuous_induced_rng.mpr
          ((continuous_subtype_val.comp (eM.continuous.comp (continuous_fst.comp continuous_subtype_val))).prod_mk
            (continuous_snd.comp continuous_subtype_val)))
      continuous_invFun := by
        have h1 : Continuous (fun e : ↑((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f')) =>
            (⟨e.1.1.1, e.2⟩ : ↑((K_Mᶜ)ᶜ : Set (MappingCone g)))) := by
          rw [continuous_induced_rng]
          exact continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
        rw [continuous_induced_rng]
        exact (eM.symm.continuous.comp h1).prod_mk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) }
  have heM_maps : Set.MapsTo eM.toContinuousMap V
      { z : ↑((K_Mᶜ)ᶜ : Set (MappingCone g)) | (z : MappingCone g) ∈ U_M } :=
    fun x hx => (heM_mem x).mpr hx
  have heM_symm_maps : Set.MapsTo eM.symm.toContinuousMap
      { z : ↑((K_Mᶜ)ᶜ : Set (MappingCone g)) | (z : MappingCone g) ∈ U_M } V :=
    fun z hz => (heM_mem (eM.symm z)).mp (by simpa using hz)
  have heE_maps : Set.MapsTo eE.toContinuousMap (pullbackProj b₀ fD ⁻¹' V)
      { e : ↑((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f')) | (e : PullbackPath b₀ f') ∈ U_E } :=
    fun e he => (heM_mem e.1.1).mpr he
  have heE_symm_maps : Set.MapsTo eE.symm.toContinuousMap
      { e : ↑((K_Eᶜ)ᶜ : Set (PullbackPath b₀ f')) | (e : PullbackPath b₀ f') ∈ U_E }
      (pullbackProj b₀ fD ⁻¹' V) :=
    fun e he => (heM_mem (eM.symm ⟨e.1.1.1, e.2⟩)).mp (by
      have h := congrArg Subtype.val (eM.apply_symm_apply ⟨e.1.1.1, e.2⟩)
      change (eM (eM.symm ⟨e.1.1.1, e.2⟩)).1 ∈ U_M
      rw [h]; exact he)
  have hstep3_M : Function.Bijective (relCohomologyMap eM.toContinuousMap heM_maps q) :=
    bijective_relCohomologyMap_of_homeomorph HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
      eM heM_maps heM_symm_maps q
  have hstep3_E : Function.Bijective (relCohomologyMap eE.toContinuousMap heE_maps q) :=
    bijective_relCohomologyMap_of_homeomorph HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
      eE heE_maps heE_symm_maps q
  have hcomm3 : ∀ x,
      relCohomologyMap (pullbackProj b₀ fD) (Set.mapsTo_preimage _ V) q
        (relCohomologyMap eM.toContinuousMap heM_maps q x) =
      relCohomologyMap eE.toContinuousMap heE_maps q
        (relCohomologyMap πK hπK_maps q x) := fun x => by
    have hL := LinearMap.congr_fun
      (relCohomologyMap_comp eM.toContinuousMap heM_maps
        (pullbackProj b₀ fD) (Set.mapsTo_preimage _ V) q).symm x
    have hR := LinearMap.congr_fun
      (relCohomologyMap_comp πK hπK_maps eE.toContinuousMap heE_maps q).symm x
    exact hL.trans ((LinearMap.congr_fun (relCohomologyMap_congr (by ext e; rfl) _ _ q) x).trans hR.symm)
  -- Step 4: Radial trivialization + fiber identification via `hfD_center`
  obtain ⟨Φ, hΦ, hΦ_comm, hstep4_Φ⟩ := radial_trivialization_bijective b₀ fD V q
  let F_D := PathFiber B b₀ (fD (closedBallCenter (p + 1)))
  let eFiber : F ≃ₜ F_D := Homeomorph.setCongr (congrArg (PathFiber B b₀) hfD_center.symm)
  let eProd : (ClosedBall (p + 1) × F) ≃ₜ (ClosedBall (p + 1) × F_D) :=
    Homeomorph.prodCongr (Homeomorph.refl _) eFiber
  let pr₁D : C(ClosedBall (p + 1) × F_D, ClosedBall (p + 1)) := ContinuousMap.fst
  have heProd_maps : Set.MapsTo eProd.toContinuousMap (pr₁ ⁻¹' V) (pr₁D ⁻¹' V) := fun _ hx => hx
  have heProd_symm_maps : Set.MapsTo eProd.symm.toContinuousMap (pr₁D ⁻¹' V) (pr₁ ⁻¹' V) := fun _ hx => hx
  have hstep4_eProd : Function.Bijective (relCohomologyMap eProd.toContinuousMap heProd_maps q) :=
    bijective_relCohomologyMap_of_homeomorph HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
      eProd heProd_maps heProd_symm_maps q
  let Φ' : C(ClosedBall (p + 1) × F, PullbackPath b₀ fD) := Φ.comp eProd.toContinuousMap
  have hΦ' : Set.MapsTo Φ' (pr₁ ⁻¹' V) (pullbackProj b₀ fD ⁻¹' V) := hΦ.comp heProd_maps
  have hstep4_E : Function.Bijective (relCohomologyMap Φ' hΦ' q) := by
    rw [HopfInvariantOne.Impl.Cohomology.SphereCoho.relCohomologyMap_comp]
    exact hstep4_eProd.comp hstep4_Φ
  have hcomm4 : ∀ x,
      relCohomologyMap Φ' hΦ' q
        (relCohomologyMap (pullbackProj b₀ fD) (Set.mapsTo_preimage _ V) q x) =
      relCohomologyMap pr₁ (Set.mapsTo_preimage pr₁ V) q x := fun x => by
    have hL := LinearMap.congr_fun
      (relCohomologyMap_comp (pullbackProj b₀ fD) (Set.mapsTo_preimage _ V) Φ' hΦ' q).symm x
    have hcomp : (pullbackProj b₀ fD).comp Φ' = pr₁ := by
      apply ContinuousMap.ext; intro xf
      change ((pullbackProj b₀ fD).comp Φ) (eProd xf) = pr₁ xf
      rw [hΦ_comm]; rfl
    exact hL.trans (LinearMap.congr_fun (relCohomologyMap_congr hcomp _ _ q) x)
  -- Step 5: Boundary thickening `(D, S^p) ↪ (D, V)` and `(D × F, S^p × F) ↪ (D × F, V × F)`
  have hsub_D : closedBallBoundary p ⊆ V := by
    rintro x ⟨s, rfl⟩
    change (2 / 3 : ℝ) < ‖(sb p s).1‖
    rw [norm_sb_eq_one p s]
    exact hr1
  have hsub_DF : pr₁ ⁻¹' closedBallBoundary p ⊆ pr₁ ⁻¹' V := Set.preimage_mono hsub_D
  have hstep5_M : Function.Bijective (relCohomologyMap (ContinuousMap.id _) hsub_D q) :=
    bijective_relCohomologyMap_thicken hsub_D (homotopyEquiv_bdry_openAnn p hr0 hr1) rfl q
  have hstep5_E : Function.Bijective (relCohomologyMap (ContinuousMap.id _) hsub_DF q) :=
    bijective_relCohomologyMap_thicken hsub_DF (homotopyEquiv_bdryProd_openAnnProd p hr0 hr1 F) rfl q
  have hcomm5 : ∀ x,
      relCohomologyMap (ContinuousMap.id _) hsub_DF q
        (relCohomologyMap pr₁ (Set.mapsTo_preimage pr₁ V) q x) =
      relCohomologyMap pr₁ (Set.mapsTo_preimage pr₁ (closedBallBoundary p)) q
        (relCohomologyMap (ContinuousMap.id _) hsub_D q x) := fun x => by
    have hL := LinearMap.congr_fun
      (relCohomologyMap_comp pr₁ (Set.mapsTo_preimage pr₁ V) (ContinuousMap.id _) hsub_DF q).symm x
    have hR := LinearMap.congr_fun
      (relCohomologyMap_comp (ContinuousMap.id _) hsub_D pr₁ (Set.mapsTo_preimage pr₁ (closedBallBoundary p)) q).symm x
    exact hL.trans ((LinearMap.congr_fun (relCohomologyMap_congr (by ext xf; rfl) _ _ q) x).trans hR.symm)
  -- Chain the 5 transfers from `(D × F, S^p × F) → (D, S^p)` back to `(E, π⁻¹ AX) → (M, AX)`
  have t5 := transfer_bijective_injective hcomm5 hstep5_M hstep5_E
  have t4 := transfer_bijective_injective hcomm4 Function.bijective_id hstep4_E
  have t3 := transfer_bijective_injective (fun x => (hcomm3 x).symm) hstep3_M hstep3_E
  have t2 := transfer_bijective_injective (fun x => (hcomm2 x).symm) hstep2_M hstep2_E
  have t1_rev :
      (Function.Bijective (relCohomologyMap π (Set.mapsTo_preimage π U_M) q) →
       Function.Bijective (relCohomologyMap π (Set.mapsTo_preimage π AX) q)) ∧
      (Function.Injective (relCohomologyMap π (Set.mapsTo_preimage π U_M) q) →
       Function.Injective (relCohomologyMap π (Set.mapsTo_preimage π AX) q)) := by
    let eM1 := Equiv.ofBijective _ hstep1_M
    let eE1 := Equiv.ofBijective _ hstep1_E
    have hcomm1' : ∀ y,
        eE1.symm (relCohomologyMap π (Set.mapsTo_preimage π AX) q y) =
        relCohomologyMap π (Set.mapsTo_preimage π U_M) q (eM1.symm y) := fun y => by
      apply eE1.injective
      rw [Equiv.apply_symm_apply]
      change relCohomologyMap π (Set.mapsTo_preimage π AX) q y =
        relCohomologyMap (ContinuousMap.id _) hsub_E q
          (relCohomologyMap π (Set.mapsTo_preimage π U_M) q (eM1.symm y))
      rw [hcomm1]
      change relCohomologyMap π (Set.mapsTo_preimage π AX) q y =
        relCohomologyMap π (Set.mapsTo_preimage π AX) q (eM1 (eM1.symm y))
      rw [Equiv.apply_symm_apply]
    exact transfer_bijective_injective hcomm1' eM1.symm.bijective eE1.symm.bijective
  exact ⟨fun h => t1_rev.1 (t2.1 (t3.1 (t4.1 (t5.1 h)))),
         fun h => t1_rev.2 (t2.2 (t3.2 (t4.2 (t5.2 h))))⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.Basic
