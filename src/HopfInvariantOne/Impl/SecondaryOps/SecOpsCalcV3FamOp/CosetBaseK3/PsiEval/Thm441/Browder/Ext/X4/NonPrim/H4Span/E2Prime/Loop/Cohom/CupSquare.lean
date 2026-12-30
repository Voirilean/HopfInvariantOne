import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeLoopSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.Cohom.CrossProdAsym42
import HopfInvariantOne.Impl.ProjectiveSpaces.Main
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLift.CoordLift
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftSkel.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNull.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux

/-!
# Nontrivial cup square `u_3 ∪ u_3 ≠ 0` on `E'_2`

Witnesses `u_3 ∪ u_3 ≠ 0` in `H^6(E'_2; ℤ₂)` by lifting `w = x^2 × x^1 + x^1 × x^2`
on `ℝP^∞ × ℝP^∞` (for which `Sq^1(w) = 0` and `w ∪ w = Sq^3(w) = x^4 × x^2 + x^2 × x^4 ≠ 0`)
into `E'_2 = HomotopyFiber (psiK0Map S σ ι ψ) _`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.Cohom

open scoped Classical
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeLoopSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.HomotopyInvariance
open HopfInvariantOne.Impl.Cohomology.SphereCoho (cohomologyMap_comp)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLift.CoordLift
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftSkel.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNull.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
  (counit_cohomology_bijective)

noncomputable section

private lemma add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h : x + x = ((2 : ZMod 2) • x) := by
    rw [show (2 : ZMod 2) = 1 + 1 from rfl, add_smul, one_smul]
  rw [h, show (2 : ZMod 2) = 0 by decide, zero_smul]

private lemma eq_of_add_eq_zero_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {x y : M} (h : x + y = 0) : x = y := by
  have h1 := congrArg (· + y) h
  dsimp only at h1
  rw [add_assoc, add_self_zmod2, add_zero, zero_add] at h1
  exact h1

private lemma cohomologyMap_cup {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (p q : ℕ) (x : SingCohomology Y p) (y : SingCohomology Y q) :
    cohomologyMap f (p + q) (cupProduct p q x y) =
      cupProduct p q (cohomologyMap f p x) (cohomologyMap f q y) :=
  cupProduct_natural f p q x y

private lemma sq1_rp_w (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (RP : RealProjectiveSpaceData) (hRP : RealProjectiveSpaceAxioms S RP) :
    let x₁ := cupPowOdd RP.x 1
    let w : SingCohomology (RP.space × RP.space) 3 :=
      crossProd 2 1 (cupPowOdd RP.x 2) x₁ + crossProd 1 2 x₁ (cupPowOdd RP.x 2)
    S.sq 1 3 w = 0 := by
  intro x₁ w
  dsimp only [w]
  rw [map_add]
  have hsq1_x : S.sq 1 1 x₁ = cupPowOdd RP.x 2 := by
    have h := hRP.sq 1 1
    rw [show ((Nat.choose 1 1 : ℕ) : ZMod 2) = 1 by decide, one_smul] at h
    exact h
  have hsq1_x2 : S.sq 1 2 (cupPowOdd RP.x 2) = 0 := by
    have h := hRP.sq 2 1
    rw [show ((Nat.choose 2 1 : ℕ) : ZMod 2) = 0 by decide, zero_smul] at h
    exact h
  have hsq0_2 : S.sq 0 2 (cupPowOdd RP.x 2) = cupPowOdd RP.x 2 := hS.sq_zero 2 (cupPowOdd RP.x 2)
  have hsq0_1 : S.sq 0 1 x₁ = x₁ := hS.sq_zero 1 x₁
  have hterm1 : S.sq 1 3 (crossProd 2 1 (cupPowOdd RP.x 2) x₁) =
      crossProd 2 2 (cupPowOdd RP.x 2) (cupPowOdd RP.x 2) := by
    change S.sq 1 (2 + 1) (cupProduct 2 1 (cohomologyMap ContinuousMap.fst 2 (cupPowOdd RP.x 2))
      (cohomologyMap ContinuousMap.snd 1 x₁)) = _
    rw [hS.sq_cartan 1 2 1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      show (0 : ℕ) ≤ 1 by decide, show (1 : ℕ) ≤ 1 by decide, ↓reduceDIte,
      hS.natural, hsq0_2, hsq1_x, hsq1_x2, hsq0_1, map_zero, LinearMap.zero_apply,
      cohomologyCast, add_zero]
    rfl
  have hterm2 : S.sq 1 3 (crossProd 1 2 x₁ (cupPowOdd RP.x 2)) =
      crossProd 2 2 (cupPowOdd RP.x 2) (cupPowOdd RP.x 2) := by
    change S.sq 1 (1 + 2) (cupProduct 1 2 (cohomologyMap ContinuousMap.fst 1 x₁)
      (cohomologyMap ContinuousMap.snd 2 (cupPowOdd RP.x 2))) = _
    rw [hS.sq_cartan 1 1 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      show (0 : ℕ) ≤ 1 by decide, show (1 : ℕ) ≤ 1 by decide, ↓reduceDIte,
      hS.natural, hsq0_1, hsq1_x2, hsq1_x, hsq0_2, map_zero, LinearMap.zero_apply,
      cohomologyCast, zero_add]
    rfl
  rw [hterm1, hterm2, add_self_zmod2]

private lemma cup_sq_rp_w_ne_zero (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (RP : RealProjectiveSpaceData) (hRP : RealProjectiveSpaceAxioms S RP) :
    let x₁ := cupPowOdd RP.x 1
    let w : SingCohomology (RP.space × RP.space) 3 :=
      crossProd 2 1 (cupPowOdd RP.x 2) x₁ + crossProd 1 2 x₁ (cupPowOdd RP.x 2)
    cupProduct 3 3 w w ≠ 0 := by
  intro x₁ w
  rw [← hS.sq_degree_eq_cup 3 w]
  dsimp only [w]
  rw [map_add]
  have hsq1_x : S.sq 1 1 x₁ = cupPowOdd RP.x 2 := by
    have h := hRP.sq 1 1
    rw [show ((Nat.choose 1 1 : ℕ) : ZMod 2) = 1 by decide, one_smul] at h
    exact h
  have hsq2_x2 : S.sq 2 2 (cupPowOdd RP.x 2) = cupPowOdd RP.x 4 := by
    have h := hRP.sq 2 2
    rw [show ((Nat.choose 2 2 : ℕ) : ZMod 2) = 1 by decide, one_smul] at h
    exact h
  have hterm1 : S.sq 3 3 (crossProd 2 1 (cupPowOdd RP.x 2) x₁) =
      crossProd 4 2 (cupPowOdd RP.x 4) (cupPowOdd RP.x 2) := by
    change S.sq 3 (2 + 1) (cupProduct 2 1 (cohomologyMap ContinuousMap.fst 2 (cupPowOdd RP.x 2))
      (cohomologyMap ContinuousMap.snd 1 x₁)) = _
    rw [hS.sq_cartan 3 2 1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      show (0 : ℕ) ≤ 3 by decide, show (1 : ℕ) ≤ 3 by decide,
      show (2 : ℕ) ≤ 3 by decide, show (3 : ℕ) ≤ 3 by decide, ↓reduceDIte,
      hS.natural, hS.sq_instability 3 x₁ (by decide), hS.sq_instability 2 x₁ (by decide),
      hS.sq_instability 3 (cupPowOdd RP.x 2) (by decide), hsq2_x2, hsq1_x,
      map_zero, LinearMap.zero_apply, cohomologyCast, zero_add, add_zero]
    rfl
  have hterm2 : S.sq 3 3 (crossProd 1 2 x₁ (cupPowOdd RP.x 2)) =
      cohomologyCast (by omega : 2 + 4 = 4 + 2)
        (crossProd 2 4 (cupPowOdd RP.x 2) (cupPowOdd RP.x 4)) := by
    change S.sq 3 (1 + 2) (cupProduct 1 2 (cohomologyMap ContinuousMap.fst 1 x₁)
      (cohomologyMap ContinuousMap.snd 2 (cupPowOdd RP.x 2))) = _
    rw [hS.sq_cartan 3 1 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      show (0 : ℕ) ≤ 3 by decide, show (1 : ℕ) ≤ 3 by decide,
      show (2 : ℕ) ≤ 3 by decide, show (3 : ℕ) ≤ 3 by decide, ↓reduceDIte,
      hS.natural, hS.sq_instability 3 (cupPowOdd RP.x 2) (by decide),
      hS.sq_instability 2 x₁ (by decide), hS.sq_instability 3 x₁ (by decide),
      hsq1_x, hsq2_x2, map_zero, LinearMap.zero_apply, zero_add, add_zero]
    rfl
  rw [hterm1, hterm2]
  intro h0
  exact crossProd_asym_4_2 (cupPowOdd RP.x 4) (cupPowOdd RP.x 2)
    (hRP.pow_ne_zero 4) (hRP.pow_ne_zero 2) (eq_of_add_eq_zero_zmod2 h0)

/-- `u_3 ∪ u_3 ≠ 0` in `H^6(E'_2; ℤ₂)`. -/
theorem psiE2Prime_u3_cup_sq_ne_zero
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    cupProduct 3 3 (psiE2PrimeU3 S σ ι ψ) (psiE2PrimeU3 S σ ι ψ) ≠ 0 := by
  obtain ⟨RP, hRP⟩ := (HopfInvariantOne.Impl.ProjectiveSpaces.Main.projectiveSpacesStatement S hS).2
  let X := RP.space × RP.space
  let x₁ := cupPowOdd RP.x 1
  let w : SingCohomology X 3 :=
    crossProd 2 1 (cupPowOdd RP.x 2) x₁ + crossProd 1 2 x₁ (cupPowOdd RP.x 2)
  obtain ⟨φ, hφ⟩ := rep_on_cwApprox ι 3 (by decide) w
  let f : C(GeomReal (singSimpSet X), emSpace 3) := geomRealMap φ
  let k0 := psiK0Map S σ ι ψ
  have hk0_cohom : cohomologyMap (k0.comp f) 4 (ι.ι 4) = 0 := by
    rw [cohomologyMap_comp, LinearMap.comp_apply]
    have hk0_iota : cohomologyMap k0 4 (ι.ι 4) = S.sq 1 3 (ι.ι 3) :=
      (ψ.univ 3 (by decide)).hkMap 0
    rw [hk0_iota]
    change cohomologyMap f (3 + 1) (S.sq 1 3 (ι.ι 3)) = 0
    rw [← hS.natural, hφ, hS.natural, sq1_rp_w S hS RP hRP, map_zero]
  obtain ⟨h', hhom, hskel⟩ := emSkelCollapse (singSimpSet X) 4 (by decide) (k0.comp f)
  obtain ⟨H⟩ := hhom
  have hzero' : cohomologyMap h' 4 (ι.ι 4) = 0 := by
    have heq := congrArg (fun L => L (ι.ι 4)) (bundle.homotopy_invariance H 4)
    exact heq.symm.trans hk0_cohom
  have hnull : ContinuousMap.Homotopic (k0.comp f)
      (ContinuousMap.const (GeomReal (singSimpSet X)) (emBasepoint 4)) :=
    ContinuousMap.Homotopic.trans ⟨H⟩
      (emNullOfSkelTriv (singSimpSet X) 4 (by decide) (ι.ι 4) (ι.hι 4) h' hskel hzero')
  haveI : PathConnectedSpace (emSpace 4) := emSpacePathConn 4 (by decide)
  have hrev : ContinuousMap.Homotopic
      (ContinuousMap.const (GeomReal (singSimpSet X)) (k0 (emBasepoint 3))) (k0.comp f) :=
    (const_homotopic_const (k0 (emBasepoint 3)) (emBasepoint 4)).trans hnull.symm
  obtain ⟨Hrev⟩ := hrev
  let Hmap : C(GeomReal (singSimpSet X) × unitInterval, emSpace 4) :=
    ⟨fun p => Hrev (p.2, p.1), Hrev.continuous.comp (continuous_snd.prod_mk continuous_fst)⟩
  let g : C(GeomReal (singSimpSet X), psiE2Prime S σ ι ψ) :=
    ⟨fun y => ⟨(f y, Hmap.curry y), Hrev.map_zero_left y, Hrev.map_one_left y⟩,
      (f.continuous.prod_mk Hmap.curry.continuous).subtype_mk _⟩
  have hg_proj : (homotopyFiberProj k0 (k0 (emBasepoint 3))).comp g = f := by ext y; rfl
  have hg_u3 : cohomologyMap g 3 (psiE2PrimeU3 S σ ι ψ) =
      cohomologyMap (geomRealCounit X) 3 w := by
    dsimp only [psiE2PrimeU3]
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hg_proj]
    exact hφ
  intro h0
  have hpull : cohomologyMap (geomRealCounit X) 6 (cupProduct 3 3 w w) = 0 := by
    change cohomologyMap (geomRealCounit X) (3 + 3) (cupProduct 3 3 w w) = 0
    rw [cohomologyMap_cup, ← hg_u3, ← cohomologyMap_cup, h0, map_zero]
  have hw0 : cupProduct 3 3 w w = 0 :=
    (counit_cohomology_bijective X 6).1 (by rw [hpull, map_zero])
  exact cup_sq_rp_w_ne_zero S hS RP hRP hw0

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.Loop.Cohom
