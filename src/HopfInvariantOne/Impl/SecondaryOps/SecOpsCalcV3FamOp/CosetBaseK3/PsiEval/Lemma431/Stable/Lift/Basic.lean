import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSplit
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftSkel.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNull.Basic

/-!
# Adams §4.3 Lemma 4.3.1: CW-approximation lift `|Sing(Σ¹² X)| → E_{Ψ,14}`

Constructs a continuous lift `g : |Sing(Σ¹² X)| → HomotopyFiber U.kMap (U.kMap (emBasepoint 14))`
representing `counit^*(Σ¹² u)` for any `u ∈ H²(X; ℤ₂)` in `InDomainPsi S 2 u`, using:
1. CW-approximation representability (`emSimpCohoAndNorm`, `geomRealCohomIso`).
2. Suspension stability of Steenrod squares (`iterSuspEquiv_sq`) to show
   `Sq^{psiDeg i}(Σ¹² u) = 0` for all `i : Fin 3`.
3. Coordinatewise nullhomotopy of `(emPsiProdProj 14 i ∘ U.kMap) ∘ f` via `emSkelCollapse`,
   `emNullOfSkelTriv`, and `emSpacePathConn`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Lift.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSplit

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
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftSkel.Basic.emSkelCollapse
      S_ss q hq h
  obtain ⟨H₁⟩ := hh'
  have hh'_zero : cohomologyMap h' q (ι.ι q) = 0 := by
    have heq := HopfInvariantOne.Impl.Cohomology.Main.homotopy_invariance H₁ q
    rw [← hh]
    exact (congrFun (congrArg DFunLike.coe heq) (ι.ι q)).symm
  have hnull :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNull.Basic.emNullOfSkelTriv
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

/-- Main theorem for `M10M_SQFAM_COSET_BASE_K3_PSI_L431_STABLE_LIFT`. -/
theorem lemma431StableLift : Lemma431StableLift := by
  intro S σ hS hσ ι ψ X _ u hu
  dsimp only
  let U := ψ.univ 14 (by omega)
  let Y : Type := iterSusp 12 X
  let x : SingCohomology Y 14 := iterSuspEquiv S σ 12 2 (by omega) u
  obtain ⟨f, hf⟩ := rep_on_cwApprox Y 14 (by omega) ι x
  have hcoord : ∀ i : Fin 3,
      Nonempty (ContinuousMap.Homotopy
        (ContinuousMap.const (GeomReal (singSimpSet Y)) (U.kMap (emBasepoint 14) i))
        (((emPsiProdProj 14 i).comp U.kMap).comp f)) := by
    intro i
    apply emNull_to_point (singSimpSet Y) (14 + psiDeg i) (by have := psiDeg_pos i; omega) ι
    rw [HopfInvariantOne.Specs.ConeRelAux.cohomologyMap_comp, LinearMap.comp_apply]
    rw [U.hkMap i]
    rw [← hS.natural (psiDeg i) f 14 (ι.ι 14)]
    rw [hf, hS.natural (psiDeg i) (geomRealCounit Y) 14 x]
    have hsq : S.sq (psiDeg i) 14 x = 0 := by
      rw [iterSuspEquiv_sq S σ hσ.props 12 (psiDeg i) 2 (by omega) u]
      rw [hu i, map_zero, map_zero]
    rw [hsq, map_zero]
  let H : ∀ i : Fin 3, ContinuousMap.Homotopy
      (ContinuousMap.const (GeomReal (singSimpSet Y)) (U.kMap (emBasepoint 14) i))
      (((emPsiProdProj 14 i).comp U.kMap).comp f) :=
    fun i => Classical.choice (hcoord i)
  let pathOf : GeomReal (singSimpSet Y) →
      C(unitInterval, ∀ i : Fin 3, emSpace (14 + psiDeg i)) := fun z =>
    { toFun := fun t i => H i (t, z)
      continuous_toFun := continuous_pi fun i =>
        (H i).continuous.comp (continuous_id.prod_mk continuous_const) }
  have hpathOf_cont : Continuous pathOf := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_pi fun i =>
      (H i).continuous.comp (continuous_snd.prod_mk continuous_fst)
  let g : C(GeomReal (singSimpSet Y),
      HomotopyFiber U.kMap (U.kMap (emBasepoint 14))) :=
    { toFun := fun z =>
        ⟨(f z, pathOf z),
          ⟨funext fun i => (H i).map_zero_left z,
           funext fun i => (H i).map_one_left z⟩⟩
      continuous_toFun := (f.continuous.prod_mk hpathOf_cont).subtype_mk _ }
  refine ⟨g, ?_⟩
  have hproj : (homotopyFiberProj U.kMap (U.kMap (emBasepoint 14))).comp g = f := by
    ext z
    rfl
  rw [hproj, hf]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Lift.Basic
