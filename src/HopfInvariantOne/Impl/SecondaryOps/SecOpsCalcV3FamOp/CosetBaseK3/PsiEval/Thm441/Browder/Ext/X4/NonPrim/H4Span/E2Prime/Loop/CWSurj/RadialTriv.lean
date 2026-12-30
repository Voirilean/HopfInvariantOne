import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj.DiskSlant

/-!
# Radial Trivialization Transfer of Slant Injectivity (Step 4)

Proves:
1. `transfer_slant_inj`: transfers injectivity of `pureSlantCohom c₂ 1 ∘ μ^*` along any
   homotopy-equivariant pair map inducing bijections in degrees 3 and 5.
2. `radial_triv_slant_inj`: transfers injectivity of the slanted loop action across the
   fiberwise radial trivialization `Φ : (ClosedBall 3 × F_D, pr₁⁻¹ V) → (PullbackPath b₀ fD, π_D⁻¹ V)`,
   using `connectingMap` surjectivity + `connectingMap_natural` + path-associativity homotopy
   `assocCoord` on the subspace `π_D⁻¹ V`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj

open Classical
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux
open HopfInvariantOne.Impl.Cohomology.Excision
open HopfInvariantOne.Impl.Cohomology.PairLES
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellDiskProd

/-- Piecewise-linear reparametrization coordinate `assocCoord t u ∈ [0, 1]` interpolating
`id` at `t = 0` with the path-associativity reparametrization at `t = 1`. -/
private noncomputable def assocCoord (t u : unitInterval) : unitInterval :=
  ⟨if (u : ℝ) ≤ (1 + (t : ℝ)) / 4 then (u : ℝ) / (1 + (t : ℝ))
   else if (u : ℝ) ≤ (2 + (t : ℝ)) / 4 then (u : ℝ) - (t : ℝ) / 4
   else (2 * (u : ℝ) - (t : ℝ)) / (2 - (t : ℝ)), by
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    split_ifs with h1 h2
    · constructor
      · exact div_nonneg hu0 (by linarith)
      · rw [div_le_one (by linarith)]; linarith
    · constructor <;> linarith
    · constructor
      · exact div_nonneg (by linarith) (by linarith)
      · rw [div_le_one (by linarith)]; linarith⟩

private lemma continuous_assocCoord :
    Continuous (fun p : unitInterval × unitInterval => assocCoord p.1 p.2) := by
  unfold assocCoord
  refine Continuous.subtype_mk ?_ _
  have ht : Continuous (fun p : unitInterval × unitInterval => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hu : Continuous (fun p : unitInterval × unitInterval => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have h1 : Continuous (fun p : unitInterval × unitInterval => (p.2 : ℝ) / (1 + (p.1 : ℝ))) :=
    hu.div (continuous_const.add ht) (fun p => by linarith [p.1.2.1])
  have h2 : Continuous (fun p : unitInterval × unitInterval => (p.2 : ℝ) - (p.1 : ℝ) / 4) :=
    hu.sub (ht.div_const 4)
  have h3 : Continuous (fun p : unitInterval × unitInterval =>
      (2 * (p.2 : ℝ) - (p.1 : ℝ)) / (2 - (p.1 : ℝ))) :=
    ((continuous_const.mul hu).sub ht).div (continuous_const.sub ht) (fun p => by linarith [p.1.2.2])
  have h23 : Continuous (fun p : unitInterval × unitInterval =>
      if (p.2 : ℝ) ≤ (2 + (p.1 : ℝ)) / 4 then (p.2 : ℝ) - (p.1 : ℝ) / 4
      else (2 * (p.2 : ℝ) - (p.1 : ℝ)) / (2 - (p.1 : ℝ))) :=
    Continuous.if_le h2 h3 hu ((continuous_const.add ht).div_const 4) (fun p hp => by
      have hne : (2 - (p.1 : ℝ)) ≠ 0 := by linarith [p.1.2.2]
      rw [hp]; field_simp [hne]; ring)
  refine Continuous.if_le h1 h23 hu ((continuous_const.add ht).div_const 4) (fun p hp => ?_)
  have hle : (p.2 : ℝ) ≤ (2 + (p.1 : ℝ)) / 4 := by linarith [p.1.2.1]
  rw [if_pos hle, hp]
  have hne : (1 + (p.1 : ℝ)) ≠ 0 := by linarith [p.1.2.1]
  field_simp [hne]; ring

private lemma assocCoord_zero_t (u : unitInterval) : assocCoord 0 u = u := by
  apply Subtype.ext
  change (if (u : ℝ) ≤ (1 + 0) / 4 then (u : ℝ) / (1 + 0)
    else if (u : ℝ) ≤ (2 + 0) / 4 then (u : ℝ) - 0 / 4
    else (2 * (u : ℝ) - 0) / (2 - 0)) = (u : ℝ)
  split_ifs <;> ring

private lemma assocCoord_at_zero (t : unitInterval) : assocCoord t 0 = 0 := by
  apply Subtype.ext
  change (if (0 : ℝ) ≤ (1 + (t : ℝ)) / 4 then (0 : ℝ) / (1 + (t : ℝ)) else _) = 0
  rw [if_pos (by linarith [t.2.1]), zero_div]

private lemma assocCoord_at_one (t : unitInterval) : assocCoord t 1 = 1 := by
  apply Subtype.ext
  change (if (1 : ℝ) ≤ (1 + (t : ℝ)) / 4 then _
    else if (1 : ℝ) ≤ (2 + (t : ℝ)) / 4 then _
    else (2 * (1 : ℝ) - (t : ℝ)) / (2 - (t : ℝ))) = 1
  rw [if_neg (by linarith [t.2.2]), if_neg (by linarith [t.2.2])]
  have hne : (2 - (t : ℝ)) ≠ 0 := by linarith [t.2.2]
  field_simp [hne]

/-- Path associativity reparametrization at `t = 1`:
`((ω * γ) * α) ∘ assocCoord 1 = ω * (γ * α)`. -/
private lemma pathConcat_assoc_at_one {B : Type} [TopologicalSpace B]
    (ω γ α : C(unitInterval, B)) (h1 : ω 1 = γ 0) (h2 : γ 1 = α 0)
    (h12 : pathConcatFun ω γ h1 1 = α 0) (h23 : ω 1 = pathConcatFun γ α h2 0)
    (u : unitInterval) :
    pathConcatFun (pathConcatFun ω γ h1) α h12 (assocCoord 1 u) =
      pathConcatFun ω (pathConcatFun γ α h2) h23 u := by
  have hu0 : (0 : ℝ) ≤ u := u.2.1
  have hu1 : (u : ℝ) ≤ 1 := u.2.2
  by_cases hA : (u : ℝ) ≤ 1 / 2
  · have hcoord : (assocCoord 1 u : ℝ) = (u : ℝ) / 2 := by
      change (if (u : ℝ) ≤ (1 + 1) / 4 then (u : ℝ) / (1 + 1) else _) = (u : ℝ) / 2
      rw [if_pos (by linarith)]; norm_num
    change (if (assocCoord 1 u : ℝ) ≤ 1 / 2 then
        pathConcatFun ω γ h1 (leftHalfCoord (assocCoord 1 u))
      else α (rightHalfCoord (assocCoord 1 u))) =
      (if (u : ℝ) ≤ 1 / 2 then ω (leftHalfCoord u) else _)
    rw [if_pos (by rw [hcoord]; linarith), if_pos hA]
    have hL : (leftHalfCoord (assocCoord 1 u) : ℝ) = (u : ℝ) := by
      change min (1 : ℝ) (2 * (assocCoord 1 u : ℝ)) = (u : ℝ)
      rw [hcoord, min_eq_right (by linarith)]; ring
    change (if (leftHalfCoord (assocCoord 1 u) : ℝ) ≤ 1 / 2 then
        ω (leftHalfCoord (leftHalfCoord (assocCoord 1 u))) else _) = ω (leftHalfCoord u)
    rw [if_pos (by rw [hL]; exact hA)]
    congr 1; apply Subtype.ext
    change min (1 : ℝ) (2 * (leftHalfCoord (assocCoord 1 u) : ℝ)) = min 1 (2 * (u : ℝ))
    rw [hL]
  · by_cases hB : (u : ℝ) ≤ 3 / 4
    · have hcoord : (assocCoord 1 u : ℝ) = (u : ℝ) - 1 / 4 := by
        change (if (u : ℝ) ≤ (1 + 1) / 4 then _
          else if (u : ℝ) ≤ (2 + 1) / 4 then (u : ℝ) - 1 / 4 else _) = (u : ℝ) - 1 / 4
        rw [if_neg (by linarith), if_pos (by linarith)]
      change (if (assocCoord 1 u : ℝ) ≤ 1 / 2 then
          pathConcatFun ω γ h1 (leftHalfCoord (assocCoord 1 u)) else _) =
        (if (u : ℝ) ≤ 1 / 2 then _ else pathConcatFun γ α h2 (rightHalfCoord u))
      rw [if_pos (by rw [hcoord]; linarith), if_neg hA]
      have hL : (leftHalfCoord (assocCoord 1 u) : ℝ) = 2 * (u : ℝ) - 1 / 2 := by
        change min (1 : ℝ) (2 * (assocCoord 1 u : ℝ)) = 2 * (u : ℝ) - 1 / 2
        rw [hcoord, min_eq_right (by linarith)]; ring
      have hR : (rightHalfCoord u : ℝ) = 2 * (u : ℝ) - 1 := by
        change max (0 : ℝ) (2 * (u : ℝ) - 1) = 2 * (u : ℝ) - 1
        rw [max_eq_right (by linarith)]
      change (if (leftHalfCoord (assocCoord 1 u) : ℝ) ≤ 1 / 2 then _
          else γ (rightHalfCoord (leftHalfCoord (assocCoord 1 u)))) =
        (if (rightHalfCoord u : ℝ) ≤ 1 / 2 then γ (leftHalfCoord (rightHalfCoord u)) else _)
      rw [if_neg (by rw [hL]; linarith), if_pos (by rw [hR]; linarith)]
      congr 1; apply Subtype.ext
      change max (0 : ℝ) (2 * (leftHalfCoord (assocCoord 1 u) : ℝ) - 1) =
        min 1 (2 * (rightHalfCoord u : ℝ))
      rw [hL, hR, max_eq_right (by linarith), min_eq_right (by linarith)]; ring
    · have hcoord : (assocCoord 1 u : ℝ) = 2 * (u : ℝ) - 1 := by
        change (if (u : ℝ) ≤ (1 + 1) / 4 then _
          else if (u : ℝ) ≤ (2 + 1) / 4 then _
          else (2 * (u : ℝ) - 1) / (2 - 1)) = 2 * (u : ℝ) - 1
        rw [if_neg (by linarith), if_neg (by linarith)]; norm_num
      change (if (assocCoord 1 u : ℝ) ≤ 1 / 2 then _ else α (rightHalfCoord (assocCoord 1 u))) =
        (if (u : ℝ) ≤ 1 / 2 then _ else pathConcatFun γ α h2 (rightHalfCoord u))
      rw [if_neg (by rw [hcoord]; linarith), if_neg hA]
      have hR : (rightHalfCoord u : ℝ) = 2 * (u : ℝ) - 1 := by
        change max (0 : ℝ) (2 * (u : ℝ) - 1) = 2 * (u : ℝ) - 1
        rw [max_eq_right (by linarith)]
      change α (rightHalfCoord (assocCoord 1 u)) =
        (if (rightHalfCoord u : ℝ) ≤ 1 / 2 then _ else α (rightHalfCoord (rightHalfCoord u)))
      rw [if_neg (by rw [hR]; linarith)]
      congr 1; apply Subtype.ext
      change max (0 : ℝ) (2 * (assocCoord 1 u : ℝ) - 1) = max 0 (2 * (rightHalfCoord u : ℝ) - 1)
      rw [hcoord, hR]

/-- Radial path `s ↦ fD (s • x)` in `B` from `fD 0` to `fD x`. -/
private noncomputable def radPath3 {B : Type} [TopologicalSpace B]
    (fD : C(ClosedBall 3, B)) (x : ClosedBall 3) : C(unitInterval, B) where
  toFun s := fD ⟨(s : ℝ) • x.1, by
    have hx : ‖x.1‖ ≤ 1 := by
      have h := x.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg s.2.1]
    nlinarith [s.2.2, norm_nonneg x.1]⟩
  continuous_toFun :=
    fD.continuous.comp (continuous_induced_rng.mpr (continuous_subtype_val.smul continuous_const))

private lemma continuous_radPath3 {B : Type} [TopologicalSpace B] (fD : C(ClosedBall 3, B)) :
    Continuous (radPath3 fD) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact fD.continuous.comp (continuous_induced_rng.mpr
    ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)))

private lemma radPath3_zero {B : Type} [TopologicalSpace B] (fD : C(ClosedBall 3, B))
    (x : ClosedBall 3) : radPath3 fD x 0 = fD (closedBallCenter 3) := by
  change fD ⟨((0 : unitInterval) : ℝ) • x.1, _⟩ = fD (closedBallCenter 3)
  congr 1; apply Subtype.ext; simp [closedBallCenter]

private lemma radPath3_one {B : Type} [TopologicalSpace B] (fD : C(ClosedBall 3, B))
    (x : ClosedBall 3) : radPath3 fD x 1 = fD x := by
  change fD ⟨((1 : unitInterval) : ℝ) • x.1, _⟩ = fD x
  congr 1; apply Subtype.ext; simp

/-- Transfer of slanted-action injectivity along a homotopy-equivariant pair map inducing
bijections in degrees 3 and 5. -/
lemma transfer_slant_inj {E₁ E₂ Y : Type}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace Y]
    {EA₁ : Set E₁} {EA₂ : Set E₂}
    (μ₁ : C(E₁ × Y, E₁)) (hμ₁ : Set.MapsTo μ₁ (EA₁ ×ˢ Set.univ) EA₁)
    (μ₂ : C(E₂ × Y, E₂)) (hμ₂ : Set.MapsTo μ₂ (EA₂ ×ˢ Set.univ) EA₂)
    (fE : C(E₁, E₂)) (hfE : Set.MapsTo fE EA₁ EA₂)
    (hbi3 : Function.Bijective (relCohomologyMap fE hfE 3))
    (hbi5 : Function.Bijective (relCohomologyMap fE hfE 5))
    (c₂ : LinearMap.ker (boundary Y 1))
    (hcomm : relCohomologyMap (fE.comp μ₁) (hfE.comp hμ₁) 5 =
      relCohomologyMap (μ₂.comp (fE.prodMap (ContinuousMap.id Y)))
        (hμ₂.comp (fun _ h => ⟨hfE h.1, trivial⟩)) 5) :
    Function.Injective ((pureSlantCohom c₂ 1).comp (relCohomologyMap μ₁ hμ₁ 5)) ↔
    Function.Injective ((pureSlantCohom c₂ 1).comp (relCohomologyMap μ₂ hμ₂ 5)) := by
  have hsq : ∀ x : RelSingCohomology E₂ EA₂ 5,
      relCohomologyMap fE hfE 3 (pureSlantCohom c₂ 1 (relCohomologyMap μ₂ hμ₂ 5 x)) =
      pureSlantCohom c₂ 1 (relCohomologyMap μ₁ hμ₁ 5 (relCohomologyMap fE hfE 5 x)) := fun x => by
    rw [pureSlantCohom_natural fE hfE c₂ 1]
    congr 1
    have hfprod : Set.MapsTo (fE.prodMap (ContinuousMap.id Y)) (EA₁ ×ˢ Set.univ) (EA₂ ×ˢ Set.univ) :=
      fun _ h => ⟨hfE h.1, trivial⟩
    have hL := LinearMap.congr_fun
      (HopfInvariantOne.Impl.Cohomology.SphereCoho.relCohomologyMap_comp
        μ₂ hμ₂ (fE.prodMap (ContinuousMap.id Y)) hfprod 5).symm x
    have hR := LinearMap.congr_fun
      (HopfInvariantOne.Impl.Cohomology.SphereCoho.relCohomologyMap_comp
        fE hfE μ₁ hμ₁ 5).symm x
    exact hL.trans ((LinearMap.congr_fun hcomm.symm x).trans hR.symm)
  constructor
  · intro hinj₁ x y hxy
    apply hbi5.1; apply hinj₁
    change pureSlantCohom c₂ 1 (relCohomologyMap μ₁ hμ₁ 5 (relCohomologyMap fE hfE 5 x)) =
      pureSlantCohom c₂ 1 (relCohomologyMap μ₁ hμ₁ 5 (relCohomologyMap fE hfE 5 y))
    rw [← hsq x, ← hsq y]
    exact congrArg (relCohomologyMap fE hfE 3) hxy
  · intro hinj₂ x y hxy
    rcases hbi5.2 x with ⟨x', rfl⟩
    rcases hbi5.2 y with ⟨y', rfl⟩
    apply congrArg (relCohomologyMap fE hfE 5); apply hinj₂; apply hbi3.1
    change relCohomologyMap fE hfE 3 (pureSlantCohom c₂ 1 (relCohomologyMap μ₂ hμ₂ 5 x')) =
      relCohomologyMap fE hfE 3 (pureSlantCohom c₂ 1 (relCohomologyMap μ₂ hμ₂ 5 y'))
    rw [hsq x', hsq y']; exact hxy

/-- Generic 3-step fiberwise cancellation homotopy `(γ * α) * pathRev α ≃ γ`. -/
private lemma fiberwise_cancel3 {Z B : Type} [TopologicalSpace Z] [TopologicalSpace B] (b₀ : B)
    (γ : Z → PathSpace B b₀) (hγ : Continuous γ)
    (α : Z → C(unitInterval, B)) (hα : Continuous α) (hjoin : ∀ z, (γ z).1 1 = α z 0)
    (mkMap : ∀ (ψ : Z → PathSpace B b₀), Continuous ψ → (∀ z, (ψ z).1 1 = (γ z).1 1) → C(Z, Z))
    (mkHom : ∀ (H : unitInterval × Z → PathSpace B b₀) (hHc : Continuous H)
      (hHe : ∀ t z, (H (t, z)).1 1 = (γ z).1 1),
      ContinuousMap.Homotopic
        (mkMap (fun z => H (0, z)) (hHc.comp (continuous_const.prod_mk continuous_id)) (hHe 0))
        (mkMap (fun z => H (1, z)) (hHc.comp (continuous_const.prod_mk continuous_id)) (hHe 1)))
    (hmk_congr : ∀ (ψ₁ ψ₂ : Z → PathSpace B b₀) h₁ h₂ e₁ e₂,
      ψ₁ = ψ₂ → mkMap ψ₁ h₁ e₁ = mkMap ψ₂ h₂ e₂) :
    let ψ0 : Z → PathSpace B b₀ := fun z =>
      let p1 := pathConcatFun (γ z).1 (α z) (hjoin z)
      ⟨pathConcatFun p1 (pathRev (α z)) (by rw [pathConcatFun_one, pathRev_zero]), by
        rw [pathConcatFun_zero, pathConcatFun_zero]; exact (γ z).2⟩
    have hψ0 : Continuous ψ0 := by
      have hp1 := continuous_pathConcatFun _ _ (continuous_subtype_val.comp hγ) hα hjoin
      exact Continuous.subtype_mk (continuous_pathConcatFun _ _ hp1 (continuous_pathRev _ hα)
        (fun z => by rw [pathConcatFun_one, pathRev_zero])) _
    have hψ0_e : ∀ z, (ψ0 z).1 1 = (γ z).1 1 := fun z => by
      dsimp only [ψ0]; rw [pathConcatFun_one, pathRev_one]; exact (hjoin z).symm
    ContinuousMap.Homotopic (mkMap ψ0 hψ0 hψ0_e) (mkMap γ hγ (fun _ => rfl)) := by
  intro ψ0 hψ0 hψ0_e
  have hγ1 := continuous_subtype_val.comp hγ
  let H₁ : unitInterval × Z → PathSpace B b₀ := fun tz =>
    let αt := pathTrunc (unitInterval.symm tz.1) (α tz.2)
    let p1 := pathConcatFun (γ tz.2).1 αt (by rw [pathTrunc_zero_val]; exact hjoin tz.2)
    ⟨pathConcatFun p1 (pathRev αt) (by rw [pathConcatFun_one, pathRev_zero]), by
      rw [pathConcatFun_zero, pathConcatFun_zero]; exact (γ tz.2).2⟩
  have hH₁c : Continuous H₁ := by
    have hαt := continuous_pathTrunc _ _ (unitInterval.continuous_symm.comp continuous_fst)
      (hα.comp continuous_snd)
    have hp1 := continuous_pathConcatFun _ _ (hγ1.comp continuous_snd) hαt
      (fun tz => by rw [pathTrunc_zero_val]; exact hjoin tz.2)
    exact Continuous.subtype_mk (continuous_pathConcatFun _ _ hp1 (continuous_pathRev _ hαt)
      (fun _ => by rw [pathConcatFun_one, pathRev_zero])) _
  have hH₁e : ∀ t z, (H₁ (t, z)).1 1 = (γ z).1 1 := fun t z => by
    dsimp only [H₁]; rw [pathConcatFun_one, pathRev_one, pathTrunc_zero_val]; exact (hjoin z).symm
  let H₂ : unitInterval × Z → PathSpace B b₀ := fun tz =>
    let p0 := pathConcatFun (γ tz.2).1 (ContinuousMap.const unitInterval ((γ tz.2).1 1)) rfl
    ⟨pathReparam (unitInterval.symm tz.1) p0, by
      rw [pathReparam_zero_val, pathConcatFun_zero]; exact (γ tz.2).2⟩
  have hconst_c : Continuous (fun z : Z => ContinuousMap.const unitInterval ((γ z).1 1)) :=
    ContinuousMap.continuous_of_continuous_uncurry _
      ((ContinuousEvalConst.continuous_eval_const (1 : unitInterval)).comp (hγ1.comp continuous_fst))
  have hH₂c : Continuous H₂ := Continuous.subtype_mk (continuous_pathReparam _ _
    (unitInterval.continuous_symm.comp continuous_fst)
    ((continuous_pathConcatFun _ _ hγ1 hconst_c (fun _ => rfl)).comp continuous_snd)) _
  have hH₂e : ∀ t z, (H₂ (t, z)).1 1 = (γ z).1 1 := fun t z => by
    change pathReparam _ _ 1 = (γ z).1 1; rw [pathReparam_one_val, pathConcatFun_one]; rfl
  let H₃ : unitInterval × Z → PathSpace B b₀ := fun tz =>
    ⟨pathReparam (unitInterval.symm tz.1) (γ tz.2).1, by
      rw [pathReparam_zero_val]; exact (γ tz.2).2⟩
  have hH₃c : Continuous H₃ := Continuous.subtype_mk (continuous_pathReparam _ _
    (unitInterval.continuous_symm.comp continuous_fst) (hγ1.comp continuous_snd)) _
  have hH₃e : ∀ t z, (H₃ (t, z)).1 1 = (γ z).1 1 := fun t z => by
    change pathReparam _ _ 1 = (γ z).1 1; rw [pathReparam_one_val]
  have s1 := mkHom H₁ hH₁c hH₁e
  have s2 := mkHom H₂ hH₂c hH₂e
  have s3 := mkHom H₃ hH₃c hH₃e
  have e0 : (fun z => H₁ (0, z)) = ψ0 := by
    funext z; apply Subtype.ext; ext u; dsimp only [H₁, ψ0]
    simp only [unitInterval.symm_zero, pathTrunc_at_one]
  have e12 : (fun z => H₁ (1, z)) = (fun z => H₂ (0, z)) := by
    funext z; apply Subtype.ext; ext u; dsimp only [H₁, H₂]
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
    · rw [if_neg hu, if_neg hu, pathConcatFun_one]; exact (hjoin z).symm
  have e23 : (fun z => H₂ (1, z)) = (fun z => H₃ (0, z)) := by
    funext z; apply Subtype.ext; ext u; dsimp only [H₂, H₃]
    simp only [unitInterval.symm_one, unitInterval.symm_zero, pathReparam_at_zero, pathReparam_at_one]
  have e3 : (fun z => H₃ (1, z)) = γ := by
    funext z; apply Subtype.ext; ext u; dsimp only [H₃]
    simp only [unitInterval.symm_one, pathReparam_at_zero]
  have s1' : ContinuousMap.Homotopic (mkMap ψ0 hψ0 hψ0_e)
      (mkMap (fun z => H₂ (0, z)) (hH₂c.comp (continuous_const.prod_mk continuous_id)) (hH₂e 0)) := by
    rw [← hmk_congr _ _ _ _ _ _ e0, ← hmk_congr _ _ _ _ _ _ e12]; exact s1
  have s2' : ContinuousMap.Homotopic
      (mkMap (fun z => H₂ (0, z)) (hH₂c.comp (continuous_const.prod_mk continuous_id)) (hH₂e 0))
      (mkMap (fun z => H₃ (0, z)) (hH₃c.comp (continuous_const.prod_mk continuous_id)) (hH₃e 0)) := by
    rw [← hmk_congr _ _ _ _ _ _ e23]; exact s2
  have s3' : ContinuousMap.Homotopic
      (mkMap (fun z => H₃ (0, z)) (hH₃c.comp (continuous_const.prod_mk continuous_id)) (hH₃e 0))
      (mkMap γ hγ (fun _ => rfl)) := by
    rw [← hmk_congr _ _ _ _ _ _ e3]; exact s3
  exact (s1'.trans s2').trans s3'

/-- Step 4 radial trivialization transfers slanted-action injectivity from
`(ClosedBall 3 × F_D, pr₁⁻¹ V)` to `(PullbackPath b₀ fD, π_D⁻¹ V)`. -/
theorem radial_triv_slant_inj {B : Type} [TopologicalSpace B] (b₀ : B)
    (fD : C(ClosedBall 3, B)) (V : Set (ClosedBall 3))
    (hV_nonempty : ∃ x₀ : ClosedBall 3, x₀ ∈ V)
    (c₂ : LinearMap.ker (boundary (PathFiber B b₀ b₀) 1)) :
    let b₁ := fD (closedBallCenter 3)
    let F_D := PathFiber B b₀ b₁
    Function.Injective ((pureSlantCohom c₂ 1).comp
      (relCohomologyMap (prodLoopAct b₀ b₁ 3) (prodLoopAct_mapsTo b₀ b₁ 3 V) 5)) →
    Function.Injective ((pureSlantCohom c₂ 1).comp
      (relCohomologyMap (leftLoopAct b₀ fD) (leftLoopAct_mapsTo b₀ fD V) 5)) := by
  intro b₁ F_D hinj_prod
  let Ω := PathFiber B b₀ b₀
  let pr₁ : C(ClosedBall 3 × F_D, ClosedBall 3) := ContinuousMap.fst
  let Φ : C(ClosedBall 3 × F_D, PullbackPath b₀ fD) :=
    ⟨fun xf =>
      have hjoin : xf.2.1.1 1 = radPath3 fD xf.1 0 := xf.2.2.trans (radPath3_zero fD xf.1).symm
      ⟨(xf.1, ⟨pathConcatFun xf.2.1.1 (radPath3 fD xf.1) hjoin, by
        rw [pathConcatFun_zero]; exact xf.2.1.2⟩), by
        change fD xf.1 = pathConcatFun xf.2.1.1 (radPath3 fD xf.1) hjoin 1
        rw [pathConcatFun_one, radPath3_one]⟩, by
      have hγ : Continuous (fun xf : ClosedBall 3 × F_D => xf.2.1.1) :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
      have hcat := continuous_pathConcatFun _ _ hγ ((continuous_radPath3 fD).comp continuous_fst)
        (fun xf => xf.2.2.trans (radPath3_zero fD xf.1).symm)
      exact Continuous.subtype_mk (continuous_fst.prod_mk (Continuous.subtype_mk hcat _)) _⟩
  let Ψ : C(PullbackPath b₀ fD, ClosedBall 3 × F_D) :=
    ⟨fun e =>
      have hjoin : e.1.2.1 1 = pathRev (radPath3 fD e.1.1) 0 := by
        rw [pathRev_zero, radPath3_one]; exact e.2.symm
      (e.1.1, ⟨⟨pathConcatFun e.1.2.1 (pathRev (radPath3 fD e.1.1)) hjoin, by
        rw [pathConcatFun_zero]; exact e.1.2.2⟩, by
        change pathConcatFun e.1.2.1 (pathRev (radPath3 fD e.1.1)) hjoin 1 = b₁
        rw [pathConcatFun_one, pathRev_one, radPath3_zero]⟩), by
      have hx : Continuous (fun e : PullbackPath b₀ fD => e.1.1) :=
        continuous_fst.comp continuous_subtype_val
      have hγ : Continuous (fun e : PullbackPath b₀ fD => e.1.2.1) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      have hrev := continuous_pathRev _ ((continuous_radPath3 fD).comp hx)
      have hcat := continuous_pathConcatFun _ _ hγ hrev (fun e => by
        rw [pathRev_zero]; dsimp only [Function.comp_apply]; rw [radPath3_one]; exact e.2.symm)
      exact hx.prod_mk (Continuous.subtype_mk (Continuous.subtype_mk hcat _) _)⟩
  have hΦ : Set.MapsTo Φ (pr₁ ⁻¹' V) (pullbackProj b₀ fD ⁻¹' V) := fun _ hx => hx
  have hΨ : Set.MapsTo Ψ (pullbackProj b₀ fD ⁻¹' V) (pr₁ ⁻¹' V) := fun _ he => he
  -- Total and subspace homotopy equivalences for `Φ, Ψ`
  have hleft_tot : ContinuousMap.Homotopic (Ψ.comp Φ) (ContinuousMap.id _) := by
    have h := fiberwise_cancel3 (Z := ClosedBall 3 × F_D) b₀
      (fun xf => xf.2.1) (continuous_subtype_val.comp continuous_snd)
      (fun xf => radPath3 fD xf.1) ((continuous_radPath3 fD).comp continuous_fst)
      (fun xf => xf.2.2.trans (radPath3_zero fD xf.1).symm)
      (fun ψ hψ he => ⟨fun xf => (xf.1, ⟨ψ xf, (he xf).trans xf.2.2⟩),
        continuous_fst.prod_mk (Continuous.subtype_mk hψ _)⟩)
      (fun H hHc hHe => ⟨{
        toContinuousMap := ⟨fun txf => (txf.2.1, ⟨H txf, (hHe txf.1 txf.2).trans txf.2.2.2⟩),
          (continuous_fst.comp continuous_snd).prod_mk (Continuous.subtype_mk hHc _)⟩
        map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }⟩)
      (fun _ _ _ _ _ _ hEq => by subst hEq; rfl)
    convert h using 1
  have hright_tot : ContinuousMap.Homotopic (Φ.comp Ψ) (ContinuousMap.id _) := by
    have h := fiberwise_cancel3 (Z := PullbackPath b₀ fD) b₀
      (fun e => e.1.2) (continuous_snd.comp continuous_subtype_val)
      (fun e => pathRev (radPath3 fD e.1.1))
      (continuous_pathRev _ ((continuous_radPath3 fD).comp (continuous_fst.comp continuous_subtype_val)))
      (fun e => by rw [pathRev_zero, radPath3_one]; exact e.2.symm)
      (fun ψ hψ he => ⟨fun e => ⟨(e.1.1, ψ e), e.2.trans (he e).symm⟩,
        Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prod_mk hψ) _⟩)
      (fun H hHc hHe => ⟨{
        toContinuousMap := ⟨fun te => ⟨(te.2.1.1, H te), te.2.2.trans (hHe te.1 te.2).symm⟩,
          Continuous.subtype_mk ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prod_mk hHc) _⟩
        map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }⟩)
      (fun _ _ _ _ _ _ hEq => by subst hEq; rfl)
    convert h using 1
    apply ContinuousMap.ext; intro e; apply Subtype.ext; apply Prod.ext
    · rfl
    · apply Subtype.ext; ext u
      change (if (u : ℝ) ≤ 1 / 2 then _ else radPath3 fD e.1.1 (rightHalfCoord u)) =
        (if (u : ℝ) ≤ 1 / 2 then _ else pathRev (pathRev (radPath3 fD e.1.1)) (rightHalfCoord u))
      congr 1; simp [pathRev]
  have hleft_sub : ContinuousMap.Homotopic
      ((restrictPairMap Ψ hΨ).comp (restrictPairMap Φ hΦ)) (ContinuousMap.id _) := by
    let Z := (pr₁ ⁻¹' V : Set (ClosedBall 3 × F_D))
    have h := fiberwise_cancel3 (Z := Z) b₀
      (fun xf => xf.1.2.1) (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
      (fun xf => radPath3 fD xf.1.1)
      ((continuous_radPath3 fD).comp (continuous_fst.comp continuous_subtype_val))
      (fun xf => xf.1.2.2.trans (radPath3_zero fD xf.1.1).symm)
      (fun ψ hψ he => ⟨fun xf => ⟨(xf.1.1, ⟨ψ xf, (he xf).trans xf.1.2.2⟩), xf.2⟩,
        Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prod_mk
          (Continuous.subtype_mk hψ _)) _⟩)
      (fun H hHc hHe => ⟨{
        toContinuousMap := ⟨fun txf => ⟨(txf.2.1.1, ⟨H txf, (hHe txf.1 txf.2).trans txf.2.1.2.2⟩), txf.2.2⟩,
          Continuous.subtype_mk ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prod_mk
            (Continuous.subtype_mk hHc _)) _⟩
        map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }⟩)
      (fun _ _ _ _ _ _ hEq => by subst hEq; rfl)
    convert h using 1
  have hright_sub : ContinuousMap.Homotopic
      ((restrictPairMap Φ hΦ).comp (restrictPairMap Ψ hΨ)) (ContinuousMap.id _) := by
    let Z := (pullbackProj b₀ fD ⁻¹' V : Set (PullbackPath b₀ fD))
    have h := fiberwise_cancel3 (Z := Z) b₀
      (fun e => e.1.1.2) (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      (fun e => pathRev (radPath3 fD e.1.1.1))
      (continuous_pathRev _ ((continuous_radPath3 fD).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))))
      (fun e => by rw [pathRev_zero, radPath3_one]; exact e.1.2.symm)
      (fun ψ hψ he => ⟨fun e => ⟨⟨(e.1.1.1, ψ e), e.1.2.trans (he e).symm⟩, e.2⟩,
        Continuous.subtype_mk (Continuous.subtype_mk
          ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prod_mk hψ) _) _⟩)
      (fun H hHc hHe => ⟨{
        toContinuousMap := ⟨fun te => ⟨⟨(te.2.1.1.1, H te), te.2.1.2.trans (hHe te.1 te.2).symm⟩, te.2.2⟩,
          Continuous.subtype_mk (Continuous.subtype_mk
            ((continuous_fst.comp (continuous_subtype_val.comp
              (continuous_subtype_val.comp continuous_snd))).prod_mk hHc) _) _⟩
        map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }⟩)
      (fun _ _ _ _ _ _ hEq => by subst hEq; rfl)
    convert h using 1
    apply ContinuousMap.ext; intro e; apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · rfl
    · apply Subtype.ext; ext u
      change (if (u : ℝ) ≤ 1 / 2 then _ else radPath3 fD e.1.1.1 (rightHalfCoord u)) =
        (if (u : ℝ) ≤ 1 / 2 then _ else pathRev (pathRev (radPath3 fD e.1.1.1)) (rightHalfCoord u))
      congr 1; simp [pathRev]
  have hbi_rel : ∀ q, Function.Bijective (relCohomologyMap Φ hΦ q) := fun q =>
    bijective_relCohomologyMap_of_abs_and_sub_bijective Φ hΦ
      (fun k => bijective_cohomologyMap_of_homotopyEquiv
        { toFun := Φ, invFun := Ψ, left_inv := hleft_tot, right_inv := hright_tot } k)
      (fun k => bijective_cohomologyMap_of_homotopyEquiv
        { toFun := restrictPairMap Φ hΦ, invFun := restrictPairMap Ψ hΨ,
          left_inv := hleft_sub, right_inv := hright_sub } k) q
  -- Surjectivity of `connectingMap : H^4(π_D⁻¹ V) → H^5(PullbackPath b₀ fD, π_D⁻¹ V)`
  have hδ_surj : Function.Surjective (connectingMap (PullbackPath b₀ fD) (pullbackProj b₀ fD ⁻¹' V) 4) := by
    rcases hV_nonempty with ⟨x₀, hx₀⟩
    let ι₀ : C(F_D, ClosedBall 3 × F_D) := ⟨fun γ => (x₀, γ), continuous_const.prod_mk continuous_id⟩
    let ιV : C(F_D, ↥(pullbackProj b₀ fD ⁻¹' V)) :=
      ⟨fun γ => ⟨Φ (x₀, γ), hx₀⟩, (Φ.continuous.comp ι₀.continuous).subtype_mk _⟩
    let r : C(PullbackPath b₀ fD, F_D) := ContinuousMap.snd.comp Ψ
    have hr_bi : Function.Bijective (cohomologyMap r 5) := by
      have hΨ_bi : Function.Bijective (cohomologyMap Ψ 5) :=
        bijective_cohomologyMap_of_homotopyEquiv
          { toFun := Ψ, invFun := Φ, left_inv := hright_tot, right_inv := hleft_tot } 5
      have hsnd_bi : Function.Bijective (cohomologyMap (ContinuousMap.snd : C(ClosedBall 3 × F_D, F_D)) 5) := by
        let c0 : ContinuousMap.Homotopy (ContinuousMap.const (ClosedBall 3) x₀) (ContinuousMap.id (ClosedBall 3)) :=
          { toFun := fun tx =>
              ⟨(1 - (tx.1 : ℝ)) • x₀.1 + (tx.1 : ℝ) • tx.2.1, by
                have hx0 : ‖x₀.1‖ ≤ 1 := by have h := x₀.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
                have hx2 : ‖tx.2.1‖ ≤ 1 := by have h := tx.2.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
                rw [Metric.mem_closedBall, dist_zero_right]
                calc ‖(1 - (tx.1 : ℝ)) • x₀.1 + (tx.1 : ℝ) • tx.2.1‖
                    ≤ ‖(1 - (tx.1 : ℝ)) • x₀.1‖ + ‖(tx.1 : ℝ) • tx.2.1‖ := norm_add_le _ _
                  _ = (1 - (tx.1 : ℝ)) * ‖x₀.1‖ + (tx.1 : ℝ) * ‖tx.2.1‖ := by
                      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                        abs_of_nonneg (sub_nonneg.mpr tx.1.2.2), abs_of_nonneg tx.1.2.1]
                  _ ≤ (1 - (tx.1 : ℝ)) * 1 + (tx.1 : ℝ) * 1 := by nlinarith [tx.1.2.1, tx.1.2.2]
                  _ = 1 := by ring⟩
            continuous_toFun := continuous_induced_rng.mpr
              (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
                ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)))
            map_zero_left := fun _ => by apply Subtype.ext; simp
            map_one_left := fun _ => by apply Subtype.ext; simp }
        exact bijective_cohomologyMap_of_homotopyEquiv
          { toFun := ContinuousMap.snd, invFun := ι₀,
            left_inv := ⟨prodIdHomotopy c0⟩,
            right_inv := by rw [show (ContinuousMap.snd : C(ClosedBall 3 × F_D, F_D)).comp ι₀ = ContinuousMap.id F_D by ext; rfl] } 5
      rw [HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp]
      exact hΨ_bi.comp hsnd_bi
    have hr_sec : ContinuousMap.Homotopic (r.comp ((subtypeIncl (pullbackProj b₀ fD ⁻¹' V)).comp ιV)) (ContinuousMap.id F_D) := by
      have heq : r.comp ((subtypeIncl (pullbackProj b₀ fD ⁻¹' V)).comp ιV) =
          ContinuousMap.snd.comp ((Ψ.comp Φ).comp ι₀) := by ext γ; rfl
      rw [heq]
      rcases hleft_tot with ⟨H⟩
      refine ⟨{
        toContinuousMap := ContinuousMap.snd.comp (H.toContinuousMap.comp
          ((ContinuousMap.id unitInterval).prodMap ι₀))
        map_zero_left := fun γ => congrArg Prod.snd (H.map_zero_left (x₀, γ))
        map_one_left := fun γ => congrArg Prod.snd (H.map_one_left (x₀, γ)) }⟩
    have hinj_sub : Function.Injective (cohomologyMap (subtypeIncl (pullbackProj b₀ fD ⁻¹' V)) 5) := by
      have hsec : cohomologyMap ((subtypeIncl (pullbackProj b₀ fD ⁻¹' V)).comp ιV) 5 ∘
          cohomologyMap r 5 = id := by
        rcases hr_sec with ⟨Hsec⟩
        funext x
        change ((cohomologyMap ((subtypeIncl _).comp ιV) 5).comp (cohomologyMap r 5)) x = x
        rw [← HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp,
          HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance Hsec 5,
          HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_id]; rfl
      intro a b hab
      rcases hr_bi.2 a with ⟨a', rfl⟩
      rcases hr_bi.2 b with ⟨b', rfl⟩
      have h1 : cohomologyMap ιV 5 (cohomologyMap (subtypeIncl _) 5 (cohomologyMap r 5 a')) = a' := by
        rw [← LinearMap.comp_apply, ← HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp]
        exact congrFun hsec a'
      have h2 : cohomologyMap ιV 5 (cohomologyMap (subtypeIncl _) 5 (cohomologyMap r 5 b')) = b' := by
        rw [← LinearMap.comp_apply, ← HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp]
        exact congrFun hsec b'
      rw [← h1, ← h2, hab]
    intro y
    have hy0 : relToAbsMap (PullbackPath b₀ fD) (pullbackProj b₀ fD ⁻¹' V) 5 y = 0 := by
      apply hinj_sub
      rw [map_zero]
      have hmem : relToAbsMap (PullbackPath b₀ fD) (pullbackProj b₀ fD ⁻¹' V) 5 y ∈
          LinearMap.ker (cohomologyMap (subtypeIncl (pullbackProj b₀ fD ⁻¹' V)) 5) := by
        rw [← HopfInvariantOne.Impl.Cohomology.PairLES.range_relToAbsMap_eq_ker_pullback
          (PullbackPath b₀ fD) (pullbackProj b₀ fD ⁻¹' V) 5]
        exact ⟨y, rfl⟩
      exact hmem
    have hy_mem : y ∈ LinearMap.range (connectingMap (PullbackPath b₀ fD) (pullbackProj b₀ fD ⁻¹' V) 4) := by
      rw [HopfInvariantOne.Impl.Cohomology.PairLES.range_connectingMap_eq_ker_relToAbsMap _ _ 4]
      exact hy0
    exact hy_mem
  -- Relative equivariance in degree 5 via `hδ_surj` + `connectingMap_natural` + `assocCoord`
  have hΦprod : Set.MapsTo (Φ.prodMap (ContinuousMap.id Ω))
      ((pr₁ ⁻¹' V) ×ˢ Set.univ) ((pullbackProj b₀ fD ⁻¹' V) ×ˢ Set.univ) :=
    fun _ h => ⟨hΦ h.1, trivial⟩
  have hcomm : relCohomologyMap (Φ.comp (prodLoopAct b₀ b₁ 3))
        (hΦ.comp (prodLoopAct_mapsTo b₀ b₁ 3 V)) 5 =
      relCohomologyMap ((leftLoopAct b₀ fD).comp (Φ.prodMap (ContinuousMap.id Ω)))
        ((leftLoopAct_mapsTo b₀ fD V).comp hΦprod) 5 := by
    let F₁ := Φ.comp (prodLoopAct b₀ b₁ 3)
    let hF₁ := hΦ.comp (prodLoopAct_mapsTo b₀ b₁ 3 V)
    let F₂ := (leftLoopAct b₀ fD).comp (Φ.prodMap (ContinuousMap.id Ω))
    let hF₂ := (leftLoopAct_mapsTo b₀ fD V).comp hΦprod
    have hhtpy : ContinuousMap.Homotopic (restrictPairMap F₁ hF₁) (restrictPairMap F₂ hF₂) := by
      refine ⟨{
        toFun := fun tp =>
          let t := tp.1
          let x := tp.2.1.1.1
          let γ := tp.2.1.1.2
          let ω := tp.2.1.2
          have h1 : ω.1.1 1 = γ.1.1 0 := ω.2.trans γ.1.2.symm
          let p1 := pathConcatFun ω.1.1 γ.1.1 h1
          have h2 : p1 1 = radPath3 fD x 0 := by
            rw [pathConcatFun_one]; exact γ.2.trans (radPath3_zero fD x).symm
          let p := pathConcatFun p1 (radPath3 fD x) h2
          let pt : C(unitInterval, B) :=
            ⟨fun u => p (assocCoord t u),
              p.continuous.comp (continuous_assocCoord.comp (continuous_const.prod_mk continuous_id))⟩
          ⟨⟨(x, ⟨pt, by
            change p (assocCoord t 0) = b₀
            rw [assocCoord_at_zero, pathConcatFun_zero, pathConcatFun_zero]; exact ω.1.2⟩), by
            change fD x = p (assocCoord t 1)
            rw [assocCoord_at_one, pathConcatFun_one, radPath3_one]⟩, tp.2.2.1⟩
        continuous_toFun := by
          have hx : Continuous (fun tp : unitInterval × ↥((pr₁ ⁻¹' V) ×ˢ (Set.univ : Set Ω)) => tp.2.1.1.1) :=
            continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
          have hγ : Continuous (fun tp : unitInterval × ↥((pr₁ ⁻¹' V) ×ˢ (Set.univ : Set Ω)) => tp.2.1.1.2.1.1) :=
            continuous_subtype_val.comp (continuous_subtype_val.comp
              (continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))))
          have hω : Continuous (fun tp : unitInterval × ↥((pr₁ ⁻¹' V) ×ˢ (Set.univ : Set Ω)) => tp.2.1.2.1.1) :=
            continuous_subtype_val.comp (continuous_subtype_val.comp
              (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
          have hp1 := continuous_pathConcatFun _ _ hω hγ (fun tp => tp.2.1.2.2.trans tp.2.1.1.2.1.2.symm)
          have hrad := (continuous_radPath3 fD).comp hx
          have hp := continuous_pathConcatFun _ _ hp1 hrad (fun tp => by
            rw [pathConcatFun_one]; exact tp.2.1.1.2.2.trans (radPath3_zero fD tp.2.1.1.1).symm)
          refine Continuous.subtype_mk (Continuous.subtype_mk (hx.prod_mk (Continuous.subtype_mk ?_ _)) _) _
          exact ContinuousMap.continuous_of_continuous_uncurry _
            (continuous_eval.comp ((hp.comp continuous_fst).prod_mk
              (continuous_assocCoord.comp ((continuous_fst.comp continuous_fst).prod_mk continuous_snd))))
        map_zero_left := fun p => by
          apply Subtype.ext; apply Subtype.ext; apply Prod.ext
          · rfl
          · apply Subtype.ext; ext u; simp only [ContinuousMap.coe_mk, assocCoord_zero_t]; rfl
        map_one_left := fun p => by
          apply Subtype.ext; apply Subtype.ext; apply Prod.ext
          · rfl
          · apply Subtype.ext; ext u
            exact pathConcat_assoc_at_one p.1.2.1.1 p.1.1.2.1.1 (radPath3 fD p.1.1.1)
              (p.1.2.2.trans p.1.1.2.1.2.symm) (p.1.1.2.2.trans (radPath3_zero fD p.1.1.1).symm)
              (by rw [pathConcatFun_one]; exact p.1.1.2.2.trans (radPath3_zero fD p.1.1.1).symm)
              (by rw [pathConcatFun_zero]; exact p.1.2.2.trans p.1.1.2.1.2.symm) u }⟩
    rcases hhtpy with ⟨Hhtpy⟩
    ext y
    rcases hδ_surj y with ⟨z, rfl⟩
    rw [connectingMap_natural F₁ hF₁ 4 z, connectingMap_natural F₂ hF₂ 4 z,
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance Hhtpy 4]
  exact (transfer_slant_inj (prodLoopAct b₀ b₁ 3) (prodLoopAct_mapsTo b₀ b₁ 3 V)
    (leftLoopAct b₀ fD) (leftLoopAct_mapsTo b₀ fD V) Φ hΦ (hbi_rel 3) (hbi_rel 5) c₂ hcomm).mp hinj_prod

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.CWSurj
