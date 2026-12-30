import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltModelSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Hofib.HofibBallLift
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Geom
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.PathFiberConn
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj.HemiAdj

/-!
# Homotopy-Fiber Comparison for `ΩF'_2 → ΩE'_2 → ΩK(ℤ₂, 3)` along the Simplicial Bockstein Map

Constructs `psiLoopE2PrimeHofibComp : PsiLoopE2PrimeHofibComp` by combining:
1. The simplicial Bockstein cohomology computation `cohomologyMap_emBocksteinSimp23_fund`
   (`BocksteinCohom.lean`),
2. The homotopy-commutative square `psiK0_square_homotopic` (`SquareHtpy.lean`),
3. The induced homotopy-fiber and loop-fiber cohomology equivalences (`HofibBallLift.lean`),
4. The homeomorphism `loopToHofibHomeo : ΩE'_2 ≃ₜ HomotopyFiber (Ωk_0) (constLoop b₀)`
   and coordinate-swap involution `swapLoop` (`Geom.lean`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Hofib.Basic

open scoped Classical
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux (PathFiber)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjAdj (pathConnectedSpace_pathFiber_of_pi1_trivial sphere_pathFiber_nullhomotopic_of_adj_nullhomotopic)
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6FiltModelSplit
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.Geom
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.LoopBallLift
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.LoopEquiv
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Hofib.BocksteinCohom
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Hofib.SquareHtpy
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Hofib.HofibBallLift

noncomputable section

/-! ## Section 1: Homeomorphism `Ω(HomotopyFiber k (k x₀)) ≃ₜ HomotopyFiber (Ωk) (Ωk (constLoop x₀))` -/

/-- Inverse map `HomotopyFiber (Ω k) (Ω k (constLoop x₀)) → Ω(HomotopyFiber k (k x₀))`. -/
def hofibToLoop {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (x₀ : B) :
    C(HomotopyFiber (loopMap k x₀) ((loopMap k x₀) (constLoop x₀)),
      MLoopSpace (HomotopyFiber k (k x₀)) ⟨(x₀, ContinuousMap.const _ (k x₀)), rfl, rfl⟩) where
  toFun z :=
    ⟨⟨fun t =>
        ⟨(z.1.1.1 t,
          ⟨fun s => (z.1.2 s).1 t,
           ContinuousEval.continuous_eval.comp
             ((continuous_subtype_val.comp z.1.2.continuous).prod_mk continuous_const)⟩),
         by
           change (z.1.2 0).1 t = k x₀
           exact congrArg (fun γ => γ.1 t) z.2.1,
         by
           change (z.1.2 1).1 t = k (z.1.1.1 t)
           exact congrArg (fun γ => γ.1 t) z.2.2⟩,
      by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.prod_mk z.1.1.1.continuous ?_
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        change Continuous (fun q : unitInterval × unitInterval => (z.1.2 q.2).1 q.1)
        exact ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp (z.1.2.continuous.comp continuous_snd)).prod_mk
            continuous_fst)⟩,
     by
       apply Subtype.ext; apply Prod.ext z.1.1.2.1; apply ContinuousMap.ext; intro s
       exact (z.1.2 s).2.1,
     by
       apply Subtype.ext; apply Prod.ext z.1.1.2.2; apply ContinuousMap.ext; intro s
       exact (z.1.2 s).2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prod_mk ?_ ?_
    · change Continuous (fun q : HomotopyFiber (loopMap k x₀) ((loopMap k x₀) (constLoop x₀)) × unitInterval =>
        q.1.1.1.1 q.2)
      exact ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp
          (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prod_mk continuous_snd)
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      change Continuous (fun q : (HomotopyFiber (loopMap k x₀) ((loopMap k x₀) (constLoop x₀)) × unitInterval) × unitInterval =>
        (q.1.1.1.2 q.2).1 q.1.2)
      exact ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp
          (ContinuousEval.continuous_eval.comp
            ((continuous_snd.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prod_mk
              continuous_snd))).prod_mk
          (continuous_snd.comp continuous_fst))

/-- Homeomorphism `Ω(HomotopyFiber k (k x₀)) ≃ₜ HomotopyFiber (Ωk) (Ωk (constLoop x₀))`. -/
def loopToHofibHomeo {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (x₀ : B) :
    MLoopSpace (HomotopyFiber k (k x₀)) ⟨(x₀, ContinuousMap.const _ (k x₀)), rfl, rfl⟩ ≃ₜ
      HomotopyFiber (loopMap k x₀) ((loopMap k x₀) (constLoop x₀)) where
  toFun := loopToHofib k x₀
  invFun := hofibToLoop k x₀
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (loopToHofib k x₀).continuous
  continuous_invFun := (hofibToLoop k x₀).continuous

/-- Self-inverse homeomorphism `swapLoop K b₀ : Ω²(K, b₀) ≃ₜ Ω²(K, b₀)`. -/
def swapLoopHomeo (K : Type) [TopologicalSpace K] (b₀ : K) :
    MLoopSpace (MLoopSpace K b₀) (constLoop b₀) ≃ₜ
      MLoopSpace (MLoopSpace K b₀) (constLoop b₀) where
  toFun := swapLoop K b₀
  invFun := swapLoop K b₀
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (swapLoop K b₀).continuous
  continuous_invFun := (swapLoop K b₀).continuous

lemma loopMap_proj_comp_hofibToLoop {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (x₀ : B) :
    (loopMap (homotopyFiberProj k (k x₀))
      ⟨(x₀, ContinuousMap.const _ (k x₀)), rfl, rfl⟩).comp (hofibToLoop k x₀) =
      homotopyFiberProj (loopMap k x₀) ((loopMap k x₀) (constLoop x₀)) := by
  ext z; rfl

lemma hofibToLoop_comp_incl {B K : Type} [TopologicalSpace B] [TopologicalSpace K]
    (k : C(B, K)) (x₀ : B) :
    (hofibToLoop k x₀).comp (homotopyFiberIncl (loopMap k x₀) (constLoop x₀)) =
      (loopMap (homotopyFiberIncl k x₀) (constLoop (k x₀))).comp (swapLoop K (k x₀)) := by
  ext α; rfl

/-! ## Section 2: Path-Connectedness and Cohomology Helpers -/

private lemma cohomologyMap_cupProduct {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (p q : ℕ) (x : SingCohomology Y p) (y : SingCohomology Y q) :
    cohomologyMap f (p + q) (cupProduct p q x y) =
      cupProduct p q (cohomologyMap f p x) (cohomologyMap f q y) := by
  cases p with
  | zero =>
    cases q with
    | zero => rfl
    | succ q' =>
      induction y using Submodule.Quotient.induction_on with
      | _ ψ => rfl
  | succ p' =>
    cases q with
    | zero =>
      induction x using Submodule.Quotient.induction_on with
      | _ φ => rfl
    | succ q' =>
      induction x using Submodule.Quotient.induction_on with
      | _ φ =>
        induction y using Submodule.Quotient.induction_on with
        | _ ψ => rfl

private lemma pathConnectedSpace_doubleLoop_emSpace4 (b₀ : emSpace 4)
    (y : Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) :
    PathConnectedSpace
      (Specs.SecOpsCosetModelSplit.LoopSpace
        (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) y) := by
  haveI : PathConnectedSpace (emSpace 4) := emSpaceHomotopy.1 4 (by decide)
  haveI : PathConnectedSpace (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) :=
    pathConnectedSpace_loopSpace_emSpace 4 (by decide) b₀
  let toLoop0 :
      PathFiber (emSpace 4) b₀ b₀ ≃ₜ Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀ :=
    { toFun := fun γ => ⟨γ.1.1, γ.1.2, γ.2⟩
      invFun := fun γ => ⟨⟨γ.1, γ.2.1⟩, γ.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
  have hpi1 : ∀ f : C(Sphere 1, Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀),
      ContinuousMap.Homotopic f (ContinuousMap.const (Sphere 1) (constLoop b₀)) := fun f => by
    let Φ : C(Sphere 1, PathFiber (emSpace 4) b₀ b₀) :=
      ⟨fun x => toLoop0.symm (f x), toLoop0.symm.continuous.comp f.continuous⟩
    obtain ⟨c', ⟨H⟩⟩ := sphere_pathFiber_nullhomotopic_of_adj_nullhomotopic Φ
      ⟨b₀, emSpaceHomotopy.2.1 4 (by decide) 2 (by decide) _ (ContinuousMap.const (Sphere 2) b₀)⟩
    have hc : ContinuousMap.Homotopic f (ContinuousMap.const (Sphere 1) (toLoop0 c')) :=
      ⟨{ toFun := fun p => toLoop0 (H p)
         continuous_toFun := toLoop0.continuous.comp H.continuous
         map_zero_left := fun x => by
           have h0 : H (0, x) = Φ x := H.map_zero_left x
           change toLoop0 (H (0, x)) = f x
           rw [h0]
           exact toLoop0.apply_symm_apply (f x)
         map_one_left := fun x => by
           have h1 : H (1, x) = c' := H.map_one_left x
           change toLoop0 (H (1, x)) = toLoop0 c'
           rw [h1] }⟩
    obtain ⟨γ⟩ := PathConnectedSpace.joined (toLoop0 c') (constLoop b₀)
    exact hc.trans ⟨{
      toFun := fun p => γ p.1
      continuous_toFun := γ.continuous.comp continuous_fst
      map_zero_left := fun _ => γ.source
      map_one_left := fun _ => γ.target }⟩
  let toLoop :
      PathFiber (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) y y ≃ₜ
        Specs.SecOpsCosetModelSplit.LoopSpace
          (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) y :=
    { toFun := fun γ => ⟨γ.1.1, γ.1.2, γ.2⟩
      invFun := fun γ => ⟨⟨γ.1, γ.2.1⟩, γ.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
  haveI : PathConnectedSpace
      (PathFiber (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) y y) :=
    pathConnectedSpace_pathFiber_of_pi1_trivial y y
      ⟨toLoop.symm (constLoop y)⟩
      (fun f g => (hpi1 f).trans (hpi1 g).symm)
  exact toLoop.surjective.pathConnectedSpace toLoop.continuous

private lemma etaEMBase2_basepoint :
    etaEMBase 2 (emBasepoint 2) = constLoop (emBasepoint 3) := by
  apply Subtype.ext; apply ContinuousMap.ext; intro t
  exact CPLift.NullHtpy.Obs.LoopFund.suspEps_basepoint 2 (by decide) t

private lemma emFund_two_ne_zero (ι : EMFundClasses) : ι.ι 2 ≠ 0 := by
  intro h0
  exact (emSimpCohoAndNorm.1 2 (by decide)).1 (by rw [← ι.hι 2, h0, map_zero])

/-! ## Section 3: Main Theorem `psiLoopE2PrimeHofibComp` -/

theorem psiLoopE2PrimeHofibComp : PsiLoopE2PrimeHofibComp := by
  intro S σ hS hσ ι ψ
  let k : C(emSpace 2, emSpace 3) := geomRealMap emBocksteinSimp23
  let x₀ : emSpace 2 := emBasepoint 2
  let k₀ : C(emSpace 3, emSpace 4) := psiK0Map S σ ι ψ
  let b₃ : emSpace 3 := emBasepoint 3
  let b₀ : emSpace 4 := k₀ b₃
  let y₀ : psiLoopEM3 := constLoop b₃
  have hg0 : etaEMBase 2 x₀ = y₀ := etaEMBase2_basepoint
  obtain ⟨H⟩ := psiK0_square_homotopic S σ hS hσ ι ψ
  -- Path-connectedness instances
  haveI : PathConnectedSpace (emSpace 2) := emSpaceHomotopy.1 2 (by decide)
  haveI : PathConnectedSpace (emSpace 3) := emSpaceHomotopy.1 3 (by decide)
  haveI : PathConnectedSpace (emSpace 4) := emSpaceHomotopy.1 4 (by decide)
  haveI : PathConnectedSpace psiLoopEM3 := pathConnectedSpace_loopSpace_emSpace 3 (by decide) b₃
  haveI : PathConnectedSpace (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 3) (k x₀)) :=
    pathConnectedSpace_loopSpace_emSpace 3 (by decide) (k x₀)
  haveI : PathConnectedSpace (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) :=
    pathConnectedSpace_loopSpace_emSpace 4 (by decide) b₀
  haveI : PathConnectedSpace
      (Specs.SecOpsCosetModelSplit.LoopSpace
        (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace (3 + 1)) b₀)
        (((etaEMLoop 3 b₀).comp k) x₀)) :=
    pathConnectedSpace_doubleLoop_emSpace4 b₀ (((etaEMLoop 3 b₀).comp k) x₀)
  haveI : PathConnectedSpace
      (Specs.SecOpsCosetModelSplit.LoopSpace
        (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) (k₀ b₃))
        ((etaEMLoop 3 b₀) (k x₀))) :=
    pathConnectedSpace_doubleLoop_emSpace4 (k₀ b₃) ((etaEMLoop 3 b₀) (k x₀))
  haveI : PathConnectedSpace
      (Specs.SecOpsCosetModelSplit.LoopSpace
        (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀)
        (((loopMap k₀ b₃).comp (etaEMBase 2)) x₀)) :=
    pathConnectedSpace_doubleLoop_emSpace4 b₀ (((loopMap k₀ b₃).comp (etaEMBase 2)) x₀)
  haveI : PathConnectedSpace
      (Specs.SecOpsCosetModelSplit.LoopSpace
        (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) ((loopMap k₀ b₃) y₀)) :=
    pathConnectedSpace_doubleLoop_emSpace4 b₀ ((loopMap k₀ b₃) y₀)
  haveI : PathConnectedSpace (HomotopyFiber k (k x₀)) :=
    pathConnectedSpace_homotopyFiber k x₀
  haveI : PathConnectedSpace
      (HomotopyFiber ((etaEMLoop 3 b₀).comp k) ((etaEMLoop 3 b₀) (k x₀))) :=
    pathConnectedSpace_homotopyFiber ((etaEMLoop 3 b₀).comp k) x₀
  haveI : PathConnectedSpace
      (HomotopyFiber ((loopMap k₀ b₃).comp (etaEMBase 2))
        ((loopMap k₀ b₃) ((etaEMBase 2) x₀))) :=
    pathConnectedSpace_homotopyFiber ((loopMap k₀ b₃).comp (etaEMBase 2)) x₀
  haveI : PathConnectedSpace
      (HomotopyFiber ((loopMap k₀ b₃).comp (etaEMBase 2))
        ((loopMap k₀ b₃) y₀)) := by
    let e := hofibEqHomeo ((loopMap k₀ b₃).comp (etaEMBase 2)) (congrArg (loopMap k₀ b₃) hg0)
    exact e.surjective.pathConnectedSpace e.continuous
  haveI : PathConnectedSpace (HomotopyFiber (loopMap k₀ b₃) ((loopMap k₀ b₃) y₀)) :=
    pathConnectedSpace_homotopyFiber (loopMap k₀ b₃) y₀
  -- Continuous comparison maps
  let fB : C(emSpace 2, psiLoopEM3) := etaEMBase 2
  let F_E : C(HomotopyFiber k (k x₀), HomotopyFiber (loopMap k₀ b₃) ((loopMap k₀ b₃) y₀)) :=
    fiberInducedMap k (loopMap k₀ b₃) fB (etaEMLoop 3 b₀) x₀ y₀ hg0 H
  let F_F : C(Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 3) (k x₀),
      Specs.SecOpsCosetModelSplit.LoopSpace
        (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 4) b₀) ((loopMap k₀ b₃) y₀)) :=
    fiberLoopInducedMap k (loopMap k₀ b₃) fB (etaEMLoop 3 b₀) x₀ y₀ hg0 H
  let fE : C(HomotopyFiber k (k x₀), psiLoopE2Prime S σ ι ψ) :=
    (hofibToLoop k₀ b₃).comp F_E
  let fF : C(Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 3) (k x₀),
      psiLoopF2Prime S σ ι ψ) :=
    (swapLoop (emSpace 4) b₀).comp F_F
  -- Bijectivity in all degrees
  have hB_bij : ∀ m, Function.Bijective (cohomologyMap fB m) := fun m => by
    cases m with
    | zero => exact cohomologyMap_bijective_zero_of_pathConnected fB
    | succ m' => exact etaEMBase_cohomology_bijective 2 (by decide) (m' + 1) (Nat.succ_pos m')
  have hF_bij : ∀ n, Function.Bijective (cohomologyMap fF n) := fun n => by
    change Function.Bijective (cohomologyMap ((swapLoop (emSpace 4) b₀).comp F_F) n)
    rw [cohomologyMap_comp]
    have h1 : Function.Bijective (cohomologyMap (swapLoop (emSpace 4) b₀) n) :=
      bijective_cohomologyMap_of_homotopyEquiv
        HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
        (swapLoopHomeo (emSpace 4) b₀).toHomotopyEquiv n
    have h2 : Function.Bijective (cohomologyMap F_F n) :=
      fiberLoopInducedMap_cohomology_bijective k (loopMap k₀ b₃) fB (etaEMLoop 3 b₀) x₀ y₀ hg0 H
        (etaEMLoop_hasBallLift 3 (by decide) b₀) n
    exact h2.comp h1
  have hE_bij : ∀ n, Function.Bijective (cohomologyMap fE n) := fun n => by
    change Function.Bijective (cohomologyMap ((hofibToLoop k₀ b₃).comp F_E) n)
    rw [cohomologyMap_comp]
    have h1 : Function.Bijective (cohomologyMap (hofibToLoop k₀ b₃) n) :=
      bijective_cohomologyMap_of_homotopyEquiv
        HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
        (loopToHofibHomeo k₀ b₃).symm.toHomotopyEquiv n
    have h2 : Function.Bijective (cohomologyMap F_E n) :=
      fiberInducedMap_cohomology_bijective k (loopMap k₀ b₃) fB (etaEMLoop 3 b₀) x₀ y₀ hg0 H
        (etaEMBase_hasBallLift 2 (by decide))
        (etaEMLoop_hasBallLift 3 (by decide) b₀) n
    exact h2.comp h1
  -- Linear equivalences
  let eB : ∀ m, SingCohomology psiLoopEM3 m ≃ₗ[ZMod 2] SingCohomology (emSpace 2) m :=
    fun m => LinearEquiv.ofBijective (cohomologyMap fB m) (hB_bij m)
  let eF₁ : ∀ n, SingCohomology (psiLoopF2Prime S σ ι ψ) n ≃ₗ[ZMod 2]
      SingCohomology (Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 3) (k x₀)) n :=
    fun n => LinearEquiv.ofBijective (cohomologyMap fF n) (hF_bij n)
  let eE₁ : ∀ n, SingCohomology (psiLoopE2Prime S σ ι ψ) n ≃ₗ[ZMod 2]
      SingCohomology (HomotopyFiber k (k x₀)) n :=
    fun n => LinearEquiv.ofBijective (cohomologyMap fE n) (hE_bij n)
  -- Commutativity of projection and fiber inclusion
  have hproj_map : (psiLoopE2PrimeProj S σ ι ψ).comp fE = fB.comp (homotopyFiberProj k (k x₀)) := by
    calc (psiLoopE2PrimeProj S σ ι ψ).comp ((hofibToLoop k₀ b₃).comp F_E)
        = ((psiLoopE2PrimeProj S σ ι ψ).comp (hofibToLoop k₀ b₃)).comp F_E := rfl
      _ = (homotopyFiberProj (loopMap k₀ b₃) ((loopMap k₀ b₃) y₀)).comp F_E := by
          ext z; rfl
      _ = fB.comp (homotopyFiberProj k (k x₀)) :=
          homotopyFiberProj_comp_fiberInducedMap k (loopMap k₀ b₃) fB (etaEMLoop 3 b₀) x₀ y₀ hg0 H
  have hincl_map : fE.comp (homotopyFiberIncl k x₀) = (psiLoopE2PrimeIncl S σ ι ψ).comp fF := by
    calc ((hofibToLoop k₀ b₃).comp F_E).comp (homotopyFiberIncl k x₀)
        = (hofibToLoop k₀ b₃).comp (F_E.comp (homotopyFiberIncl k x₀)) := rfl
      _ = (hofibToLoop k₀ b₃).comp ((homotopyFiberIncl (loopMap k₀ b₃) y₀).comp F_F) := by
          rw [fiberInducedMap_comp_homotopyFiberIncl]
      _ = ((hofibToLoop k₀ b₃).comp (homotopyFiberIncl (loopMap k₀ b₃) y₀)).comp F_F := rfl
      _ = ((psiLoopE2PrimeIncl S σ ι ψ).comp (swapLoop (emSpace 4) b₀)).comp F_F := by
          rw [hofibToLoop_comp_incl]; rfl
      _ = (psiLoopE2PrimeIncl S σ ι ψ).comp fF := rfl
  -- Property 7
  have hprop7 : eB 3 (S.sq 1 2 (psiLoopEM3Class2 S σ ι)) = cohomologyMap k 3 (ι.ι 3) := by
    change cohomologyMap fB 3 (S.sq 1 2 (psiLoopEM3Class2 S σ ι)) = cohomologyMap k 3 (ι.ι 3)
    rw [← hS.natural 1 fB 2 (psiLoopEM3Class2 S σ ι),
      cohomologyMap_etaEMBase_psiLoopEM3Class2 S σ hσ ι,
      cohomologyMap_emBocksteinSimp23_fund S hS ι]
  -- Assemble all 8 properties
  refine ⟨eB, eF₁, eE₁, ?_, ?_, ?_, ?_, ?_, ?_, hprop7, ?_⟩
  · intro m₁ m₂ b₁ b₂
    exact cohomologyMap_cupProduct fB m₁ m₂ b₁ b₂
  · intro n₁ n₂ c₁ c₂
    exact cohomologyMap_cupProduct fF n₁ n₂ c₁ c₂
  · intro n b
    change cohomologyMap fE n (cohomologyMap (psiLoopE2PrimeProj S σ ι ψ) n b) =
      cohomologyMap (homotopyFiberProj k (k x₀)) n (cohomologyMap fB n b)
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hproj_map, cohomologyMap_comp,
      LinearMap.comp_apply]
  · intro n c
    change cohomologyMap fF n (cohomologyMap (psiLoopE2PrimeIncl S σ ι ψ) n c) =
      cohomologyMap (homotopyFiberIncl k x₀) n (cohomologyMap fE n c)
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, ← hincl_map, cohomologyMap_comp,
      LinearMap.comp_apply]
  · intro h0
    have hcl0 : psiLoopF2PrimeClass2 S σ ι ψ = 0 := (eF₁ 2).injective (by simpa using h0)
    have hι0 : ι.ι 2 = 0 := by
      rw [← cohomologyMap_etaEMLoop2_psiLoopF2PrimeClass2 S σ hσ ι ψ, hcl0, map_zero]
    exact emFund_two_ne_zero ι hι0
  · change cohomologyMap fF 3 (S.sq 1 2 (psiLoopF2PrimeClass2 S σ ι ψ)) =
      S.sq 1 2 (cohomologyMap fF 2 (psiLoopF2PrimeClass2 S σ ι ψ))
    exact (hS.natural 1 fF 2 (psiLoopF2PrimeClass2 S σ ι ψ)).symm
  · change cohomologyMap fB 5 (S.sq 2 3 (S.sq 1 2 (psiLoopEM3Class2 S σ ι))) =
      cohomologyMap k 5 (S.sq 2 3 (ι.ι 3))
    rw [← hS.natural 2 fB 3 (S.sq 1 2 (psiLoopEM3Class2 S σ ι)),
      show cohomologyMap fB 3 (S.sq 1 2 (psiLoopEM3Class2 S σ ι)) = cohomologyMap k 3 (ι.ι 3) from hprop7,
      hS.natural 2 k 3 (ι.ι 3)]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.SerreSS.Filt.Model.Hofib.Basic
