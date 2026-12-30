import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Hofib.BocksteinCohom
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.SuspSimp
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.LoopConj
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.LoopEquiv
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic
import HopfInvariantOne.Impl.Cohomology.Main

/-!
# Commutative Square Homotopy for `emBocksteinSimp23` vs `Ωk_0`

Proves that
`(etaEMLoop 3 (psiK0Map S σ ι ψ (emBasepoint 3))).comp (geomRealMap emBocksteinSimp23)`
is homotopic to
`(loopMap (psiK0Map S σ ι ψ) (emBasepoint 3)).comp (etaEMBase 2)`
as maps `emSpace 2 → LoopSpace (emSpace 4) (psiK0Map S σ ι ψ (emBasepoint 3))`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Hofib.SquareHtpy

open scoped Classical
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltModelSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho (cohomologyMap_comp)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Prism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SimplexProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj (pathConnectedSpace_pathFiber_of_pi1_trivial)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.ProdHomeo
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.DoubleSuspSwap
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.SuspSimp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Susp.LoopConj
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.LoopEquiv
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Hofib.BocksteinCohom

noncomputable section

private def constLoopOf {Y : Type} [TopologicalSpace Y] (b₀ : Y) :
    Specs.SecOpsCosetModelSplit.LoopSpace Y b₀ :=
  ⟨ContinuousMap.const unitInterval b₀, rfl, rfl⟩

private lemma clamp01_eq_zero {x : ℝ} (hx : x ≤ 0) : clamp01 x = 0 := by
  apply Subtype.ext
  change max 0 (min 1 x) = 0
  rw [min_eq_right (le_trans hx zero_le_one), max_eq_left hx]

private lemma clamp01_eq_one {x : ℝ} (hx : 1 ≤ x) : clamp01 x = 1 := by
  apply Subtype.ext
  change max 0 (min 1 x) = 1
  rw [min_eq_left hx, max_eq_right zero_le_one]

lemma continuous_seg3_I {Y : Type*} [TopologicalSpace Y]
    {f₁ f₂ f₃ : unitInterval → Y}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃)
    (h12 : f₁ 1 = f₂ 0) (h23 : f₂ 1 = f₃ 0) :
    Continuous (seg3 f₁ f₂ f₃) :=
  (continuous_seg3 (A := Unit) (hf₁.comp continuous_snd) (hf₂.comp continuous_snd)
    (hf₃.comp continuous_snd) (fun _ => h12) (fun _ => h23)).comp
    ((continuous_const (y := ())).prod_mk continuous_id)

private def pathFiberToLoop (B : Type) [TopologicalSpace B] (b₀ : B) :
    PathFiber B b₀ b₀ ≃ₜ Specs.SecOpsCosetModelSplit.LoopSpace B b₀ where
  toFun γ := ⟨γ.1.1, γ.1.2, γ.2⟩
  invFun γ := ⟨⟨γ.1, γ.2.1⟩, γ.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _

private lemma emAdd_cancel_right (n : ℕ) (x y : emSpace n) :
    emAdd n (emAdd n (x, y), y) = x := by
  let S := emSimpSet n
  let hfin : ∀ d, Finite (S.obj d) := fun d => instFiniteEMCocycle n d
  set z : GeomReal (simpProd S S) := geomRealProdToSimp S hfin (x, y)
  have hxy := geomRealProdFromSimp_toSimp S hfin (x, y)
  have hx : x = (geomRealProdFromSimp S z).1 := (congrArg Prod.fst hxy).symm
  have hy : y = (geomRealProdFromSimp S z).2 := (congrArg Prod.snd hxy).symm
  rw [hx, hy]
  refine Quot.inductionOn z fun ⟨⟨d, ⟨c₁, c₂⟩⟩, t⟩ => ?_
  let z₀ : GeomReal (simpProd S S) := Quot.mk (GeomRealRel (simpProd S S)) ⟨⟨d, (c₁, c₂)⟩, t⟩
  have h1 : emAdd n ((geomRealProdFromSimp S z₀).1, (geomRealProdFromSimp S z₀).2) =
      Quot.mk (GeomRealRel S) ⟨⟨d, addEMCocycle c₁ c₂⟩, t⟩ := by
    change geomRealMap (emAddSimp n) (geomRealProdToSimp S hfin (geomRealProdFromSimp S z₀)) = _
    rw [geomRealProdToSimp_fromSimp S hfin z₀]; rfl
  rw [h1]
  let z₁ : GeomReal (simpProd S S) :=
    Quot.mk (GeomRealRel (simpProd S S)) ⟨⟨d, (addEMCocycle c₁ c₂, c₂)⟩, t⟩
  have hz₁ : geomRealProdFromSimp S z₁ =
      (Quot.mk (GeomRealRel S) ⟨⟨d, addEMCocycle c₁ c₂⟩, t⟩, (geomRealProdFromSimp S z₀).2) := rfl
  change geomRealMap (emAddSimp n) (geomRealProdToSimp S hfin _) = _
  rw [← hz₁, geomRealProdToSimp_fromSimp S hfin z₁]
  change Quot.mk (GeomRealRel S) ⟨⟨d, addEMCocycle (addEMCocycle c₁ c₂) c₂⟩, t⟩ = _
  have hcc : addEMCocycle (addEMCocycle c₁ c₂) c₂ = c₁ := by
    apply Subtype.ext; funext α
    change (c₁.1 α + c₂.1 α) + c₂.1 α = c₁.1 α
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hcc]; rfl

lemma pathConnectedSpace_loopSpace_emSpace (n : ℕ) (hn : 2 ≤ n) (b₀ : emSpace n) :
    PathConnectedSpace (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace n) b₀) := by
  haveI : PathConnectedSpace (emSpace n) := emSpaceHomotopy.1 n (by omega)
  haveI : PathConnectedSpace (PathFiber (emSpace n) (Specs.SecOpsCosetModelSplit.emBasepoint n)
      (Specs.SecOpsCosetModelSplit.emBasepoint n)) :=
    pathConnectedSpace_pathFiber_of_pi1_trivial _ _
      ⟨(pathFiberToLoop (emSpace n) (Specs.SecOpsCosetModelSplit.emBasepoint n)).symm
        (constLoopOf (Specs.SecOpsCosetModelSplit.emBasepoint n))⟩
      (emSpaceHomotopy.2.1 n (by omega) 1 (by omega))
  haveI : PathConnectedSpace (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace n)
      (Specs.SecOpsCosetModelSplit.emBasepoint n)) :=
    (pathFiberToLoop (emSpace n) (Specs.SecOpsCosetModelSplit.emBasepoint n)).surjective.pathConnectedSpace
      (pathFiberToLoop (emSpace n) (Specs.SecOpsCosetModelSplit.emBasepoint n)).continuous
  have hsurj : Function.Surjective (translateLoop n b₀) := by
    intro γ
    have h0 : translateEM n b₀ (Specs.SecOpsCosetModelSplit.emBasepoint n) = b₀ :=
      (translateLoop n b₀ (constLoopOf (Specs.SecOpsCosetModelSplit.emBasepoint n))).2.1
    refine ⟨⟨(translateEM n b₀).comp γ.1, ?_, ?_⟩, ?_⟩
    · change translateEM n b₀ (γ.1 0) = Specs.SecOpsCosetModelSplit.emBasepoint n
      rw [γ.2.1]; conv_lhs => arg 2; rw [← h0]
      exact emAdd_cancel_right n (Specs.SecOpsCosetModelSplit.emBasepoint n) b₀
    · change translateEM n b₀ (γ.1 1) = Specs.SecOpsCosetModelSplit.emBasepoint n
      rw [γ.2.2]; conv_lhs => arg 2; rw [← h0]
      exact emAdd_cancel_right n (Specs.SecOpsCosetModelSplit.emBasepoint n) b₀
    · apply Subtype.ext; ext t
      exact emAdd_cancel_right n (γ.1 t) b₀
  exact hsurj.pathConnectedSpace (translateLoop n b₀).continuous

/-- `seg3 (const b₀) γ (const b₀)` is homotopic to `γ` in `LoopSpace Y b₀` (uniformly in `γ`). -/
private def seg3_const_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (b₀ : Y)
    (f : C(X, Specs.SecOpsCosetModelSplit.LoopSpace Y b₀)) :
    ContinuousMap.Homotopy
      (⟨fun x =>
        ⟨⟨fun t => seg3 (fun _ => b₀) (fun u => (f x).1 u) (fun _ => b₀) t,
          continuous_seg3_I continuous_const (f x).1.continuous continuous_const
            (f x).2.1.symm (f x).2.2⟩,
         by simp only [ContinuousMap.coe_mk]; exact seg3_zero _ _ _,
         by simp only [ContinuousMap.coe_mk]; exact seg3_one _ _ _⟩,
        by
          refine Continuous.subtype_mk ?_ _
          refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
          exact continuous_seg3 continuous_const
            (ContinuousEval.continuous_eval.comp
              ((continuous_subtype_val.comp (f.continuous.comp continuous_fst)).prod_mk continuous_snd))
            continuous_const (fun x => (f x).2.1.symm) (fun x => (f x).2.2)⟩ :
        C(X, Specs.SecOpsCosetModelSplit.LoopSpace Y b₀))
      f where
  toFun p :=
    let s : ℝ := p.1
    let x := p.2
    ⟨⟨fun t => (f x).1 (clamp01 ((3 - 2 * s) * (t : ℝ) - (1 - s))),
      (f x).1.continuous.comp (continuous_clamp01.comp
        ((continuous_const.mul continuous_subtype_val).sub continuous_const))⟩,
     by
       simp only [ContinuousMap.coe_mk]
       have h0 : clamp01 ((3 - 2 * s) * ((0 : unitInterval) : ℝ) - (1 - s)) = 0 := by
         apply clamp01_eq_zero; have := p.1.2.2; simp; linarith
       rw [h0, (f x).2.1],
     by
       simp only [ContinuousMap.coe_mk]
       have h1 : clamp01 ((3 - 2 * s) * ((1 : unitInterval) : ℝ) - (1 - s)) = 1 := by
         apply clamp01_eq_one; have := p.1.2.2; simp; linarith
       rw [h1, (f x).2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hf : Continuous (fun q : (unitInterval × X) × unitInterval => (f q.1.2).1) :=
      continuous_subtype_val.comp (f.continuous.comp (continuous_snd.comp continuous_fst))
    have hs : Continuous (fun q : (unitInterval × X) × unitInterval => (q.1.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have ht : Continuous (fun q : (unitInterval × X) × unitInterval => (q.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact ContinuousEval.continuous_eval.comp
      (hf.prod_mk (continuous_clamp01.comp
        (((continuous_const.sub (continuous_const.mul hs)).mul ht).sub (continuous_const.sub hs))))
  map_zero_left x := by
    apply Subtype.ext; apply ContinuousMap.ext; intro t
    change (f x).1 (clamp01 ((3 - 2 * (0 : ℝ)) * (t : ℝ) - (1 - (0 : ℝ)))) =
      seg3 (fun _ => b₀) (fun u => (f x).1 u) (fun _ => b₀) t
    unfold seg3
    split_ifs with h1 h2
    · rw [clamp01_eq_zero (by linarith), (f x).2.1]
    · congr 1; apply Subtype.ext; simp [clamp01]
    · rw [clamp01_eq_one (by linarith), (f x).2.2]
  map_one_left x := by
    apply Subtype.ext; apply ContinuousMap.ext; intro t
    change (f x).1 (clamp01 ((3 - 2 * (1 : ℝ)) * (t : ℝ) - (1 - (1 : ℝ)))) = (f x).1 t
    congr 1; apply Subtype.ext
    change max 0 (min 1 ((3 - 2 * (1 : ℝ)) * (t : ℝ) - (1 - (1 : ℝ)))) = (t : ℝ)
    rw [show (3 - 2 * (1 : ℝ)) * (t : ℝ) - (1 - (1 : ℝ)) = (t : ℝ) by ring,
      min_eq_right t.2.2, max_eq_right t.2.1]

/-- Main square homotopy: `etaEMLoop 3 b₀ ∘ geomRealMap emBocksteinSimp23 ≃ Ωk_0 ∘ etaEMBase 2`. -/
theorem psiK0_square_homotopic
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    ContinuousMap.Homotopic
      ((etaEMLoop 3 (psiK0Map S σ ι ψ (Specs.SecOpsCosetModelSplit.emBasepoint 3))).comp
        (geomRealMap emBocksteinSimp23))
      ((loopMap (psiK0Map S σ ι ψ) (Specs.SecOpsCosetModelSplit.emBasepoint 3)).comp
        (etaEMBase 2)) := by
  let k := geomRealMap emBocksteinSimp23
  let k₀ := psiK0Map S σ ι ψ
  let b₃ := Specs.SecOpsCosetModelSplit.emBasepoint 3
  let b₀ := k₀ b₃
  let F₁ : C(Suspension (emSpace 2), emSpace 4) :=
    (translateEM 4 b₀).comp ((suspEps 3).comp (suspMap k))
  let F₂ : C(Suspension (emSpace 2), emSpace 4) :=
    k₀.comp (suspEps 2)
  have hcohom : cohomologyMap F₁ 4 (ι.ι 4) = cohomologyMap F₂ 4 (ι.ι 4) := by
    dsimp only [F₁, F₂]
    rw [cohomologyMap_comp, LinearMap.comp_apply, cohomologyMap_translateEM ι 4 (by decide) b₀,
      cohomologyMap_comp, LinearMap.comp_apply,
      suspEps_pullback_eq_susp S σ ι 3 (by decide),
      ← hσ.natural k 3 (by decide) (ι.ι 3),
      cohomologyMap_emBocksteinSimp23_fund S hS ι]
    rw [cohomologyMap_comp, LinearMap.comp_apply]
    have hk0 : cohomologyMap k₀ 4 (ι.ι 4) = S.sq 1 3 (ι.ι 3) :=
      (ψ.univ 3 (by decide)).hkMap 0
    rw [hk0, ← hS.natural 1 (suspEps 2) 3 (ι.ι 3),
      suspEps_pullback_eq_susp S σ ι 2 (by decide)]
    have hsq := hσ.props.susp_sq 1 2 (by decide) (ι.ι 2)
    simpa [cohomologyCast] using hsq
  obtain ⟨H⟩ := emSuspHomotopicOfCohomEq ι 2 4 (by decide) F₁ F₂ hcohom
  let s₀ : Suspension (emSpace 2) := Quot.mk (SuspRel (X := emSpace 2)) (Specs.SecOpsCosetModelSplit.emBasepoint 2, 0)
  let s₁ : Suspension (emSpace 2) := Quot.mk (SuspRel (X := emSpace 2)) (Specs.SecOpsCosetModelSplit.emBasepoint 2, 1)
  have hs₀ : ∀ x : emSpace 2, Quot.mk (SuspRel (X := emSpace 2)) (x, 0) = s₀ := fun x =>
    Quot.sound (SuspRel.zero x (Specs.SecOpsCosetModelSplit.emBasepoint 2))
  have hs₁ : ∀ x : emSpace 2, Quot.mk (SuspRel (X := emSpace 2)) (x, 1) = s₁ := fun x =>
    Quot.sound (SuspRel.one x (Specs.SecOpsCosetModelSplit.emBasepoint 2))
  have htr0 : translateEM 4 b₀ (Specs.SecOpsCosetModelSplit.emBasepoint 4) = b₀ :=
    (translateLoop 4 b₀ (constLoopOf (Specs.SecOpsCosetModelSplit.emBasepoint 4))).2.1
  have hF1_s0 : F₁ s₀ = b₀ := by
    simp only [F₁, s₀, suspMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [CPLift.NullHtpy.Obs.LoopFund.suspEps_pole_zero]
    exact htr0
  have hF1_s1 : F₁ s₁ = b₀ := by
    simp only [F₁, s₁, suspMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [CPLift.NullHtpy.Obs.LoopFund.suspEps_pole_one]
    exact htr0
  have hF2_s0 : F₂ s₀ = b₀ := by
    dsimp only [F₂, s₀, ContinuousMap.comp_apply]
    rw [CPLift.NullHtpy.Obs.LoopFund.suspEps_pole_zero]
  have hF2_s1 : F₂ s₁ = b₀ := by
    dsimp only [F₂, s₁, ContinuousMap.comp_apply]
    rw [CPLift.NullHtpy.Obs.LoopFund.suspEps_pole_one]
  let f₁ : C(emSpace 2, Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) :=
    (etaEMLoop 3 b₀).comp k
  let f₂ : C(emSpace 2, Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) :=
    (loopMap k₀ b₃).comp (etaEMBase 2)
  have hf1_eq : ∀ x t, (f₁ x).1 t = F₁ (Quot.mk (SuspRel (X := emSpace 2)) (x, t)) := fun x t => by
    simp only [f₁, F₁, etaEMLoop, translateLoop, etaEMBase, suspMap,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.curry_apply]
  have hf2_eq : ∀ x t, (f₂ x).1 t = F₂ (Quot.mk (SuspRel (X := emSpace 2)) (x, t)) := fun _ _ => rfl
  let segA : (unitInterval × emSpace 2) × unitInterval → emSpace 4 := fun p =>
    H (⟨(p.1.1 : ℝ) * (p.2 : ℝ), mul_nonneg p.1.1.2.1 p.2.2.1, mul_le_one₀ p.1.1.2.2 p.2.2.1 p.2.2.2⟩, s₀)
  let segB : (unitInterval × emSpace 2) × unitInterval → emSpace 4 := fun p =>
    H (p.1.1, Quot.mk (SuspRel (X := emSpace 2)) (p.1.2, p.2))
  let segC : (unitInterval × emSpace 2) × unitInterval → emSpace 4 := fun p =>
    H (⟨(p.1.1 : ℝ) * (1 - (p.2 : ℝ)), mul_nonneg p.1.1.2.1 (sub_nonneg.mpr p.2.2.2),
      mul_le_one₀ p.1.1.2.2 (sub_nonneg.mpr p.2.2.2) (by linarith [p.2.2.1])⟩, s₁)
  let Lfun : (unitInterval × emSpace 2) × unitInterval → emSpace 4 := fun q =>
    seg3 (fun r => segA (q.1, r)) (fun r => segB (q.1, r)) (fun r => segC (q.1, r)) q.2
  have hL_cont : Continuous Lfun := by
    refine continuous_seg3 (f₁ := segA) (f₂ := segB) (f₃ := segC) ?_ ?_ ?_ ?_ ?_
    · exact H.continuous.comp
        ((Continuous.subtype_mk ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
          (continuous_subtype_val.comp continuous_snd)) _).prod_mk continuous_const)
    · exact H.continuous.comp
        ((continuous_fst.comp continuous_fst).prod_mk
          (continuous_quot_mk.comp ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)))
    · exact H.continuous.comp
        ((Continuous.subtype_mk ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
          (continuous_const.sub (continuous_subtype_val.comp continuous_snd))) _).prod_mk continuous_const)
    · intro p
      dsimp only [segA, segB]
      have h1 : ∀ h, (⟨(p.1 : ℝ) * ((1 : unitInterval) : ℝ), h⟩ : unitInterval) = p.1 := fun _ =>
        Subtype.ext (by simp)
      rw [h1, hs₀ p.2]
    · intro p
      dsimp only [segB, segC]
      have h0 : ∀ h, (⟨(p.1 : ℝ) * (1 - ((0 : unitInterval) : ℝ)), h⟩ : unitInterval) = p.1 := fun _ =>
        Subtype.ext (by simp)
      rw [h0, hs₁ p.2]
  let L0 : C(emSpace 2, Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) :=
    ⟨fun x =>
      ⟨⟨fun t => seg3 (fun _ => b₀) (fun u => (f₁ x).1 u) (fun _ => b₀) t,
        continuous_seg3_I continuous_const (f₁ x).1.continuous continuous_const
          (f₁ x).2.1.symm (f₁ x).2.2⟩,
       by simp only [ContinuousMap.coe_mk]; exact seg3_zero _ _ _,
       by simp only [ContinuousMap.coe_mk]; exact seg3_one _ _ _⟩,
      by
        refine Continuous.subtype_mk ?_ _
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact continuous_seg3 continuous_const
          (ContinuousEval.continuous_eval.comp
            ((continuous_subtype_val.comp (f₁.continuous.comp continuous_fst)).prod_mk continuous_snd))
          continuous_const (fun x => (f₁ x).2.1.symm) (fun x => (f₁ x).2.2)⟩
  let p₀ : Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀ :=
    ⟨⟨fun r => H (r, s₀), H.continuous.comp (continuous_id.prod_mk continuous_const)⟩,
     by change H (0, s₀) = b₀; rw [H.apply_zero, hF1_s0],
     by change H (1, s₀) = b₀; rw [H.apply_one, hF2_s0]⟩
  let p₁ : Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀ :=
    ⟨⟨fun r => H (unitInterval.symm r, s₁),
      H.continuous.comp (((continuous_const.sub continuous_subtype_val).subtype_mk _).prod_mk continuous_const)⟩,
     by simp only [ContinuousMap.coe_mk, unitInterval.symm_zero, H.apply_one, hF2_s1],
     by simp only [ContinuousMap.coe_mk, unitInterval.symm_one, H.apply_zero, hF1_s1]⟩
  let L1 : C(emSpace 2, Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) :=
    ⟨fun x =>
      ⟨⟨fun t => seg3 (fun r => p₀.1 r) (fun u => (f₂ x).1 u) (fun r => p₁.1 r) t,
        continuous_seg3_I p₀.1.continuous (f₂ x).1.continuous p₁.1.continuous
          (p₀.2.2.trans (f₂ x).2.1.symm) ((f₂ x).2.2.trans p₁.2.1.symm)⟩,
       (seg3_zero _ _ _).trans p₀.2.1,
       (seg3_one _ _ _).trans p₁.2.2⟩,
      by
        refine Continuous.subtype_mk ?_ _
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact continuous_seg3 (p₀.1.continuous.comp continuous_snd)
          (ContinuousEval.continuous_eval.comp
            ((continuous_subtype_val.comp (f₂.continuous.comp continuous_fst)).prod_mk continuous_snd))
          (p₁.1.continuous.comp continuous_snd)
          (fun x => p₀.2.2.trans (f₂ x).2.1.symm)
          (fun x => (f₂ x).2.2.trans p₁.2.1.symm)⟩
  have hL0_L1 : ContinuousMap.Homotopic L0 L1 :=
    ⟨{ toFun := fun p =>
        ⟨⟨fun t => Lfun (p, t), hL_cont.comp (continuous_const.prod_mk continuous_id)⟩,
         by
           change Lfun (p, 0) = b₀
           dsimp only [Lfun]; rw [seg3_zero]; dsimp only [segA]
           have hz : ∀ h, (⟨(p.1 : ℝ) * ((0 : unitInterval) : ℝ), h⟩ : unitInterval) = 0 := fun _ =>
             Subtype.ext (by simp)
           rw [hz, H.apply_zero, hF1_s0],
         by
           change Lfun (p, 1) = b₀
           dsimp only [Lfun]; rw [seg3_one]; dsimp only [segC]
           have hz : ∀ h, (⟨(p.1 : ℝ) * (1 - ((1 : unitInterval) : ℝ)), h⟩ : unitInterval) = 0 := fun _ =>
             Subtype.ext (by simp)
           rw [hz, H.apply_zero, hF1_s1]⟩
       continuous_toFun := Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ hL_cont) _
       map_zero_left := fun x => by
         apply Subtype.ext; apply ContinuousMap.ext; intro t
         change Lfun ((0, x), t) = _
         dsimp only [Lfun, segA, segB, segC, L0, ContinuousMap.coe_mk]
         have h0 : ∀ (r : unitInterval) h,
             (⟨((0 : unitInterval) : ℝ) * (r : ℝ), h⟩ : unitInterval) = 0 := fun _ _ =>
           Subtype.ext (by simp)
         have h0' : ∀ (r : unitInterval) h,
             (⟨((0 : unitInterval) : ℝ) * (1 - (r : ℝ)), h⟩ : unitInterval) = 0 := fun _ _ =>
           Subtype.ext (by simp)
         unfold seg3
         split_ifs
         · dsimp only; rw [h0, H.apply_zero, hF1_s0]
         · dsimp only; rw [H.apply_zero, hf1_eq]
         · dsimp only; rw [h0', H.apply_zero, hF1_s1]
       map_one_left := fun x => by
         apply Subtype.ext; apply ContinuousMap.ext; intro t
         change Lfun ((1, x), t) = _
         dsimp only [Lfun, segA, segB, segC, L1, p₀, p₁, ContinuousMap.coe_mk]
         have h1 : ∀ (r : unitInterval) h,
             (⟨((1 : unitInterval) : ℝ) * (r : ℝ), h⟩ : unitInterval) = r := fun _ _ =>
           Subtype.ext (by simp)
         have h1' : ∀ (r : unitInterval) h,
             (⟨((1 : unitInterval) : ℝ) * (1 - (r : ℝ)), h⟩ : unitInterval) = unitInterval.symm r := fun _ _ =>
           Subtype.ext (by simp [unitInterval.symm])
         unfold seg3
         split_ifs
         · dsimp only; rw [h1]
         · dsimp only; rw [H.apply_one, hf2_eq]
         · dsimp only; rw [h1'] }⟩
  haveI : PathConnectedSpace (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) :=
    pathConnectedSpace_loopSpace_emSpace 4 (by decide) b₀
  obtain ⟨P₀⟩ := PathConnectedSpace.joined p₀ (constLoopOf b₀)
  obtain ⟨P₁⟩ := PathConnectedSpace.joined p₁ (constLoopOf b₀)
  let L2 : C(emSpace 2, Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) :=
    ⟨fun x =>
      ⟨⟨fun t => seg3 (fun _ => b₀) (fun u => (f₂ x).1 u) (fun _ => b₀) t,
        continuous_seg3_I continuous_const (f₂ x).1.continuous continuous_const
          (f₂ x).2.1.symm (f₂ x).2.2⟩,
       by simp only [ContinuousMap.coe_mk]; exact seg3_zero _ _ _,
       by simp only [ContinuousMap.coe_mk]; exact seg3_one _ _ _⟩,
      by
        refine Continuous.subtype_mk ?_ _
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact continuous_seg3 continuous_const
          (ContinuousEval.continuous_eval.comp
            ((continuous_subtype_val.comp (f₂.continuous.comp continuous_fst)).prod_mk continuous_snd))
          continuous_const (fun x => (f₂ x).2.1.symm) (fun x => (f₂ x).2.2)⟩
  have hL1_L2 : ContinuousMap.Homotopic L1 L2 :=
    ⟨{ toFun := fun p =>
        ⟨⟨fun t => seg3 (fun r => (P₀ p.1).1 r) (fun u => (f₂ p.2).1 u) (fun r => (P₁ p.1).1 r) t,
          continuous_seg3_I (P₀ p.1).1.continuous (f₂ p.2).1.continuous (P₁ p.1).1.continuous
            ((P₀ p.1).2.2.trans (f₂ p.2).2.1.symm)
            ((f₂ p.2).2.2.trans (P₁ p.1).2.1.symm)⟩,
         (seg3_zero _ _ _).trans (P₀ p.1).2.1,
         (seg3_one _ _ _).trans (P₁ p.1).2.2⟩
       continuous_toFun := by
         refine Continuous.subtype_mk ?_ _
         refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
         exact continuous_seg3
           (ContinuousEval.continuous_eval.comp
             ((continuous_subtype_val.comp (P₀.continuous.comp (continuous_fst.comp continuous_fst))).prod_mk
               continuous_snd))
           (ContinuousEval.continuous_eval.comp
             ((continuous_subtype_val.comp (f₂.continuous.comp (continuous_snd.comp continuous_fst))).prod_mk
               continuous_snd))
           (ContinuousEval.continuous_eval.comp
             ((continuous_subtype_val.comp (P₁.continuous.comp (continuous_fst.comp continuous_fst))).prod_mk
               continuous_snd))
           (fun p => (P₀ p.1).2.2.trans (f₂ p.2).2.1.symm)
           (fun p => (f₂ p.2).2.2.trans (P₁ p.1).2.1.symm)
       map_zero_left := fun x => by
         apply Subtype.ext; apply ContinuousMap.ext; intro t
         change seg3 (fun r => (P₀ 0).1 r) _ (fun r => (P₁ 0).1 r) t = _
         rw [P₀.source, P₁.source]; rfl
       map_one_left := fun x => by
         apply Subtype.ext; apply ContinuousMap.ext; intro t
         change seg3 (fun r => (P₀ 1).1 r) _ (fun r => (P₁ 1).1 r) t = _
         rw [P₀.target, P₁.target]; rfl }⟩
  exact (ContinuousMap.Homotopic.symm ⟨seg3_const_homotopy b₀ f₁⟩).trans
    (hL0_L1.trans (hL1_L2.trans ⟨seg3_const_homotopy b₀ f₂⟩))

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Hofib.SquareHtpy
