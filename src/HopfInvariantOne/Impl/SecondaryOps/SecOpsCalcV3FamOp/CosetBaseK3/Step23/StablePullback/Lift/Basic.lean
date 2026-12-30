import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
import HopfInvariantOne.Specs.SecOpsCosetExistLiftSplit
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Lift.Skel.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Lift.Null.Basic

/-!
# CW-approximation lift `|Sing(Σ^{16} ℂP^∞)| → E''` (Adams 1960, Theorem 3.7.2 / §4.5)

Reduces `Step23StablePullbackLift` to the two Eilenberg–MacLane nullhomotopy obligations
`EMSkelCollapseStatement` and `EMNullOfSkelTrivStatement`:
1. Represent `Σ^{16}(y^4) ∈ H^{24}(Σ^{16} ℂP^∞; ℤ₂)` by a map `f : |Sing(Σ^{16} ℂP^∞)| → K(ℤ₂, 24)`
   via `emSimpCohoAndNorm` and `geomRealCohomIso`.
2. Show `Sq^d(Σ^{16}(y^4)) = 0` for all `d ∈ {1, 2, 4, 9, 10, 12}` by suspension commutativity
   and the mod 2 binomial coefficients `C(4, k) ≡ 0 (mod 2)` for `k ∈ {1, 2, 5, 6}`.
3. Deduce each coordinate `(proj_i ∘ k'') ∘ f : |Sing(Σ^{16} ℂP^∞)| → K(ℤ₂, 24 + deg6 i)` induces
   `0` on `H^{24 + deg6 i}`, hence is homotopic to the constant map at `(k''(emBasepoint 24))_i`
   using `emSkelCollapse`, `emNullOfSkelTriv`, and `emSpacePathConn`.
4. Assemble the 6 coordinate homotopies into a continuous lift
   `g : |Sing(Σ^{16} ℂP^∞)| → HomotopyFiber k''.kMap (k''.kMap (emBasepoint 24))`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Lift.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
open HopfInvariantOne.Specs.SecOpsCosetExistLiftSplit

private lemma cohomologyCast_comp {X : Type} [TopologicalSpace X] {m n p : ℕ}
    (h1 : m = n) (h2 : n = p) (x : SingCohomology X m) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1
  subst h2
  rfl

private lemma susp_cohomologyCast (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    {X : Type} [TopologicalSpace X] {m n : ℕ} (h : m = n) (hm : 1 ≤ m)
    (x : SingCohomology X m) :
    σ.susp n (by omega) (cohomologyCast h x) =
      cohomologyCast (by omega : m + 1 = n + 1) (σ.susp m hm x) := by
  subst h
  rfl

private lemma iterSuspEquiv_sq (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hσ : SuspensionProps S σ) :
    ∀ (n : ℕ) {X : Type} [TopologicalSpace X] (k m : ℕ) (hm : 1 ≤ m)
      (x : SingCohomology X m),
      S.sq k (m + n) (iterSuspEquiv S σ n m hm x) =
        cohomologyCast (by omega : (m + k) + n = (m + n) + k)
          (iterSuspEquiv S σ n (m + k) (by omega) (S.sq k m x))
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, X, _, k, m, hm, x => by
    have ih := iterSuspEquiv_sq S σ hσ n k m hm x
    change S.sq k ((m + n) + 1) (σ.susp (m + n) (by omega) (iterSuspEquiv S σ n m hm x)) =
      cohomologyCast (by omega : (m + k) + (n + 1) = (m + (n + 1)) + k)
        (σ.susp ((m + k) + n) (by omega) (iterSuspEquiv S σ n (m + k) (by omega) (S.sq k m x)))
    rw [← hσ.susp_sq k (m + n) (by omega) (iterSuspEquiv S σ n m hm x)]
    rw [ih]
    rw [susp_cohomologyCast S σ (by omega : (m + k) + n = (m + n) + k) (by omega)]
    exact cohomologyCast_comp _ _ _

private lemma cp_y4_sq_deg6_eq_zero (S : SteenrodSquareOperations)
    (CP : ComplexProjectiveSpaceData) (hCP : ComplexProjectiveSpaceAxioms S CP)
    (i : Fin 6) :
    S.sq (deg6 i) 8 (cupPowEven CP.y 4) = 0 := by
  fin_cases i
  · exact hCP.sq_odd 4 0
  · have h := hCP.sq_even 4 1
    have hc : ((Nat.choose 4 1 : ℕ) : ZMod 2) = 0 := by decide
    rw [hc, zero_smul, map_zero] at h
    exact h
  · have h := hCP.sq_even 4 2
    have hc : ((Nat.choose 4 2 : ℕ) : ZMod 2) = 0 := by decide
    rw [hc, zero_smul, map_zero] at h
    exact h
  · exact hCP.sq_odd 4 4
  · have h := hCP.sq_even 4 5
    have hc : ((Nat.choose 4 5 : ℕ) : ZMod 2) = 0 := by decide
    rw [hc, zero_smul, map_zero] at h
    exact h
  · have h := hCP.sq_even 4 6
    have hc : ((Nat.choose 4 6 : ℕ) : ZMod 2) = 0 := by decide
    rw [hc, zero_smul, map_zero] at h
    exact h

private lemma susp16_cp_y4_sq_deg6_eq_zero (S : SteenrodSquareOperations)
    (σ : SuspensionStructure S) (hσ : SuspensionPropsV3 S σ)
    (CP : ComplexProjectiveSpaceData) (hCP : ComplexProjectiveSpaceAxioms S CP)
    (i : Fin 6) :
    S.sq (deg6 i) 24 (iterSuspEquiv S σ 16 8 (by omega) (cupPowEven CP.y 4)) = 0 := by
  rw [iterSuspEquiv_sq S σ hσ.props 16 (deg6 i) 8 (by omega) (cupPowEven CP.y 4)]
  rw [cp_y4_sq_deg6_eq_zero S CP hCP i, map_zero, map_zero]

private lemma rep_on_cwApprox (X : Type) [TopologicalSpace X] (m : ℕ) (hm : 1 ≤ m)
    (ι : EMFundClasses) (x : SingCohomology X m) :
    ∃ f : C(GeomReal (singSimpSet X), emSpace m),
      cohomologyMap f m (ι.ι m) = cohomologyMap (geomRealCounit X) m x := by
  obtain ⟨φ, hφ⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm.2
      m hm x
  refine ⟨geomRealMap φ, ?_⟩
  apply (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
    (singSimpSet X) m).1
  rw [geomRealUnitCohom_natural, ι.hι m, hφ, geomRealUnitCohom_counit]

private lemma emNull_to_point (S_ss : SimpSet) (q : ℕ) (hq : 1 ≤ q) (ι : EMFundClasses)
    (h : C(GeomReal S_ss, emSpace q)) (b : emSpace q)
    (hh : cohomologyMap h q (ι.ι q) = 0) :
    Nonempty (ContinuousMap.Homotopy (ContinuousMap.const (GeomReal S_ss) b) h) := by
  obtain ⟨h', hh', h'_skel⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Lift.Skel.Basic.emSkelCollapse
      S_ss q hq h
  obtain ⟨H₁⟩ := hh'
  have hh'_zero : cohomologyMap h' q (ι.ι q) = 0 := by
    have heq := HopfInvariantOne.Impl.Cohomology.Main.homotopy_invariance H₁ q
    rw [← hh]
    exact (congrFun (congrArg DFunLike.coe heq) (ι.ι q)).symm
  have hnull :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Lift.Null.Basic.emNullOfSkelTriv
      S_ss q hq (ι.ι q) (ι.hι q) h' h'_skel hh'_zero
  obtain ⟨H₂⟩ := hnull
  haveI : PathConnectedSpace (emSpace q) :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic.emSpacePathConn
      q hq
  obtain ⟨γ⟩ := PathConnectedSpace.joined b (emBasepoint q)
  let H_const : ContinuousMap.Homotopy
      (ContinuousMap.const (GeomReal S_ss) b)
      (ContinuousMap.const (GeomReal S_ss) (emBasepoint q)) :=
    { toFun := fun p => γ p.1
      continuous_toFun := γ.continuous.comp continuous_fst
      map_zero_left := fun _ => γ.source
      map_one_left := fun _ => γ.target }
  exact ⟨H_const.trans (H₂.symm.trans H₁.symm)⟩

/-- Main theorem for `M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_PULLBACK_LIFT`. -/
theorem step23StablePullbackLift : Step23StablePullbackLift := by
  intro S σ hS hσ ι CP hCP k''
  let X : Type := iterSusp 16 CP.space
  let x : SingCohomology X 24 := iterSuspEquiv S σ 16 8 (by omega) (cupPowEven CP.y 4)
  obtain ⟨f, hf⟩ := rep_on_cwApprox X 24 (by omega) ι x
  have hcoord : ∀ i : Fin 6,
      Nonempty (ContinuousMap.Homotopy
        (ContinuousMap.const (GeomReal (singSimpSet X)) (k''.kMap (emBasepoint 24) i))
        (((emSixProdProj 24 i).comp k''.kMap).comp f)) := by
    intro i
    apply emNull_to_point (singSimpSet X) (24 + deg6 i) (by have := deg6_pos i; omega) ι
    rw [HopfInvariantOne.Specs.ConeRelAux.cohomologyMap_comp, LinearMap.comp_apply]
    rw [k''.hkMap i]
    rw [← hS.natural (deg6 i) f 24 (ι.ι 24)]
    rw [hf, hS.natural (deg6 i) (geomRealCounit X) 24 x]
    rw [susp16_cp_y4_sq_deg6_eq_zero S σ hσ CP hCP i, map_zero]
  let H : ∀ i : Fin 6, ContinuousMap.Homotopy
      (ContinuousMap.const (GeomReal (singSimpSet X)) (k''.kMap (emBasepoint 24) i))
      (((emSixProdProj 24 i).comp k''.kMap).comp f) :=
    fun i => Classical.choice (hcoord i)
  let pathOf : GeomReal (singSimpSet X) →
      C(unitInterval, ∀ i : Fin 6, emSpace (24 + deg6 i)) := fun z =>
    { toFun := fun t i => H i (t, z)
      continuous_toFun := continuous_pi fun i =>
        (H i).continuous.comp (continuous_id.prod_mk continuous_const) }
  have hpathOf_cont : Continuous pathOf := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_pi fun i =>
      (H i).continuous.comp (continuous_snd.prod_mk continuous_fst)
  let g : C(GeomReal (singSimpSet X),
      HomotopyFiber k''.kMap (k''.kMap (emBasepoint 24))) :=
    { toFun := fun z =>
        ⟨(f z, pathOf z),
          ⟨funext fun i => (H i).map_zero_left z,
           funext fun i => (H i).map_one_left z⟩⟩
      continuous_toFun := (f.continuous.prod_mk hpathOf_cont).subtype_mk _ }
  refine ⟨g, ?_⟩
  have hproj : (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint 24))).comp g = f := by
    ext z
    rfl
  rw [hproj, hf]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Lift.Basic
