import Mathlib.Topology.CompactOpen
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.IterSusp
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.CPDom

/-!
# CW-approximation lift for `M10M_SQFAM_COSET_SQUARING_CONG_STABLE_PULLBACK`

Constructs a continuous map
`g : |Sing(Σ^{2^{k+2}} ℂP^∞)| → E''` lifting `Σ^{2^{k+2}}(y^{2^k}) ∈ H^{3·2^{k+1}}(Σ^{2^{k+2}} ℂP^∞; ℤ₂)`
into the `2(k + 1)`-stage Postnikov space `E'' = HomotopyFiber k''.kMap _`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Pullback.Lift

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StablePullbackSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableSplit
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.IterSusp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Desusp.CPDom

noncomputable section

private lemma homotopic_const_of_pathConnected {Y Z : Type}
    [TopologicalSpace Y] [TopologicalSpace Z] [PathConnectedSpace Z] (z₀ z₁ : Z) :
    ContinuousMap.Homotopic (ContinuousMap.const Y z₀) (ContinuousMap.const Y z₁) := by
  let p : Path z₀ z₁ := PathConnectedSpace.somePath z₀ z₁
  exact ⟨{
    toFun := fun q => p q.1
    continuous_toFun := p.continuous.comp continuous_fst
    map_zero_left := fun _ => p.source
    map_one_left := fun _ => p.target
  }⟩

private lemma two_dvd_choose_two_pow :
    ∀ (k b : ℕ), 0 < b → b < 2 ^ k → 2 ∣ Nat.choose (2 ^ k) b
  | 0, _, hb0, hblt => by omega
  | k + 1, b, hb0, hblt => by
    have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 2 ^ (k + 1)) (k := b) (p := 2)
    have hmul2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
    have hmod : (2 ^ (k + 1)) % 2 = 0 := by rw [hmul2]; exact Nat.mul_mod_right 2 _
    have hdiv : (2 ^ (k + 1)) / 2 = 2 ^ k := by
      rw [hmul2]; exact Nat.mul_div_right _ (by omega)
    rw [hmod, hdiv] at hL
    rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
    · rw [h0, Nat.choose_zero_right, one_mul] at hL
      have ih := two_dvd_choose_two_pow k (b / 2) (by omega)
        (by rw [Nat.pow_succ] at hblt; omega)
      exact Nat.dvd_of_mod_eq_zero (by rw [hL, Nat.mod_eq_zero_of_dvd ih])
    · rw [h1, Nat.choose_zero_succ, zero_mul] at hL
      exact Nat.dvd_of_mod_eq_zero hL

/-- `Sq^{degC0'' k i}(y^{2^k}) = 0` on `ℂP^∞` for every `i < 2(k + 1)`:
for `i < k + 1` we have `0 < 2^i < 2·2^k` (Lucas's theorem), and for `i ≥ k + 1` we have
`2^{k+1} + 2^{i-(k+1)} > 2·2^k` (degree exceeds `2·2^k`). -/
lemma sq_degC0''_cupPowEven_eq_zero {S : SteenrodSquareOperations}
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k : ℕ) (i : Fin (2 * (k + 1))) :
    S.sq (degC0'' k i) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k)) = 0 := by
  have hpos := degC0''_pos k i
  rcases Nat.mod_two_eq_zero_or_one (degC0'' k i) with h0 | h1
  · obtain ⟨b, hb⟩ : ∃ b, degC0'' k i = 2 * b := ⟨degC0'' k i / 2, by omega⟩
    have hb_pos : 0 < b := by omega
    rw [hb]
    have hsq := hCP.sq_even (2 ^ k) b
    have hch : ((Nat.choose (2 ^ k) b : ℕ) : ZMod 2) = 0 := by
      unfold degC0'' at hb
      split_ifs at hb with hi
      · have hlt : b < 2 ^ k := by
          have : 2 ^ i.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 0 < 2 ^ k := Nat.two_pow_pos k
          omega
        rcases two_dvd_choose_two_pow k b hb_pos hlt with ⟨q, hq⟩
        rw [hq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      · have hgt : 2 ^ k < b := by
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
          have hp : 1 ≤ 2 ^ (i.1 - (k + 1)) := Nat.one_le_two_pow
          omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero]
    rw [hch, zero_smul, map_zero] at hsq
    exact hsq
  · obtain ⟨b, hb⟩ : ∃ b, degC0'' k i = 2 * b + 1 := ⟨degC0'' k i / 2, by omega⟩
    rw [hb]
    exact hCP.sq_odd (2 ^ k) b

private lemma sq_cast_deg {S : SteenrodSquareOperations} {X : Type} [TopologicalSpace X]
    {a b n : ℕ} (hab : a = b) (x : SingCohomology X n) :
    cohomologyCast (congrArg (n + ·) hab) (S.sq a n x) = S.sq b n x := by
  subst hab; rfl

/-- `Sq^{2^{k+1}}(y^{2^k}) = y^{2^{k+1}}` on `ℂP^∞`. -/
lemma sq_two_pow_succ_cupPowEven {S : SteenrodSquareOperations}
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP) (k : ℕ) :
    cohomologyCast (by rw [Nat.pow_succ]; ring : 2 * 2 ^ k + 2 ^ (k + 1) = 2 * 2 ^ (k + 1))
      (S.sq (2 ^ (k + 1)) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))) =
      cupPowEven CP.y (2 ^ (k + 1)) := by
  have h := hCP.sq_even (2 ^ k) (2 ^ k)
  rw [Nat.choose_self, Nat.cast_one, one_smul] at h
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
  have hadd : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
  have hstep1 :
      cohomologyCast (by rw [Nat.pow_succ]; ring : 2 * 2 ^ k + 2 ^ (k + 1) = 2 * 2 ^ (k + 1))
        (S.sq (2 ^ (k + 1)) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))) =
      cohomologyCast (by rw [Nat.pow_succ]; ring : 2 * 2 ^ k + 2 * 2 ^ k = 2 * 2 ^ (k + 1))
        (S.sq (2 * 2 ^ k) (2 * 2 ^ k) (cupPowEven CP.y (2 ^ k))) := by
    rw [← sq_cast_deg h2 (cupPowEven CP.y (2 ^ k)), cohomologyCast_comp]
  rw [hstep1, h]
  have hcoh : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (heq1 : 2 * 2 ^ k + 2 * 2 ^ k = 2 * n₁)
      (heq2 : 2 * 2 ^ k + 2 * 2 ^ k = 2 * n₂),
      cohomologyCast heq2 (cohomologyCast heq1.symm (cupPowEven CP.y n₁)) =
        cupPowEven CP.y n₂ := by
    intro n₁ n₂ hn heq1 heq2
    subst hn
    rw [cohomologyCast_comp]
    rfl
  exact hcoh hadd (by omega) (by rw [Nat.pow_succ]; ring)

/-- Constructs the CW-approximation lift `g : |Sing(Σ^{2^{k+2}} ℂP^∞)| → E''` representing
`Σ^{2^{k+2}}(y^{2^k})`. -/
theorem multiStageLiftExists {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionProps S σ)
    (ι : EMFundClasses) (k : ℕ)
    {CP : ComplexProjectiveSpaceData} (hCP : ComplexProjectiveSpaceAxioms S CP)
    (k'' : MultiStageBase S ι k (3 * 2 ^ (k + 1))) :
    ∃ g : C(GeomReal (singSimpSet (iterSusp (2 ^ (k + 2)) CP.space)),
        HomotopyFiber k''.kMap (k''.kMap (emBasepoint (3 * 2 ^ (k + 1))))),
      cohomologyMap ((homotopyFiberProj _ _).comp g) (3 * 2 ^ (k + 1))
          (ι.ι (3 * 2 ^ (k + 1))) =
        cohomologyMap (geomRealCounit (iterSusp (2 ^ (k + 2)) CP.space)) (3 * 2 ^ (k + 1))
          (cohomologyCast
            (by rw [Nat.pow_succ, Nat.pow_succ]; ring :
              2 * 2 ^ k + 2 ^ (k + 2) = 3 * 2 ^ (k + 1))
            (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k)
              (by have := Nat.two_pow_pos k; omega) (cupPowEven CP.y (2 ^ k)))) := by
  let m := 3 * 2 ^ (k + 1)
  have hm : 1 ≤ m := by dsimp only [m]; have := Nat.two_pow_pos (k + 1); omega
  let X := iterSusp (2 ^ (k + 2)) CP.space
  let u : SingCohomology X m :=
    cohomologyCast
      (by rw [Nat.pow_succ, Nat.pow_succ]; ring : 2 * 2 ^ k + 2 ^ (k + 2) = m)
      (iterSuspEquiv S σ (2 ^ (k + 2)) (2 * 2 ^ k)
        (by have := Nat.two_pow_pos k; omega) (cupPowEven CP.y (2 ^ k)))
  obtain ⟨φ, hφ⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm.2
      m hm u
  let f : C(GeomReal (singSimpSet X), emSpace m) := geomRealMap φ
  have hf : cohomologyMap f m (ι.ι m) = cohomologyMap (geomRealCounit X) m u := by
    apply (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
      (singSimpSet X) m).1
    rw [geomRealUnitCohom_natural, ι.hι m, hφ, geomRealUnitCohom_counit]
  have hsq_u : ∀ i : Fin (2 * (k + 1)), S.sq (degC0'' k i) m u = 0 := by
    intro i
    dsimp only [u]
    have hsq_cast : ∀ {a b : ℕ} (hab : a = b) (d : ℕ) (x : SingCohomology X a),
        S.sq d b (cohomologyCast hab x) = cohomologyCast (congrArg (· + d) hab) (S.sq d a x) := by
      intro a b hab d x; subst hab; rfl
    rw [hsq_cast, ← iterSuspEquiv_sq hσ (2 ^ (k + 2)) (degC0'' k i) (2 * 2 ^ k)
        (by have := Nat.two_pow_pos k; omega),
      sq_degC0''_cupPowEven_eq_zero hCP k i, map_zero, map_zero, map_zero]
  have hcoord : ∀ i : Fin (2 * (k + 1)),
      ContinuousMap.Homotopic
        (ContinuousMap.const (GeomReal (singSimpSet X)) (k''.kMap (emBasepoint m) i))
        ((emMultiProdProj k m i).comp (k''.kMap.comp f)) := by
    intro i
    have hq : 1 ≤ m + degC0'' k i := le_trans hm (Nat.le_add_right m _)
    have hzero :
        cohomologyMap ((emMultiProdProj k m i).comp (k''.kMap.comp f)) (m + degC0'' k i)
          (ι.ι (m + degC0'' k i)) = 0 := by
      have hassoc :
          (emMultiProdProj k m i).comp (k''.kMap.comp f) =
            ((emMultiProdProj k m i).comp k''.kMap).comp f := rfl
      rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply, k''.hkMap i,
        ← hS.natural (degC0'' k i) f m (ι.ι m), hf,
        hS.natural (degC0'' k i) (geomRealCounit X) m u, hsq_u i, map_zero]
    have hnull :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.FiberAction.EMNullhom.Basic.emNullhomotopicOfZero
        ι (m + degC0'' k i) hq (singSimpSet X)
        ((emMultiProdProj k m i).comp (k''.kMap.comp f)) hzero
    haveI : PathConnectedSpace (emSpace (m + degC0'' k i)) :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.Basic.emSpaceHomotopy.1
        (m + degC0'' k i) hq
    exact (homotopic_const_of_pathConnected (k''.kMap (emBasepoint m) i)
        (emBasepoint (m + degC0'' k i))).trans hnull.symm
  let H : ∀ i : Fin (2 * (k + 1)),
      ContinuousMap.Homotopic
        (ContinuousMap.const (GeomReal (singSimpSet X)) (k''.kMap (emBasepoint m) i))
        ((emMultiProdProj k m i).comp (k''.kMap.comp f)) := hcoord
  let Hhom : ∀ i : Fin (2 * (k + 1)),
      ContinuousMap.Homotopy
        (ContinuousMap.const (GeomReal (singSimpSet X)) (k''.kMap (emBasepoint m) i))
        ((emMultiProdProj k m i).comp (k''.kMap.comp f)) :=
    fun i => Classical.choice (H i)
  let Hprod : C(GeomReal (singSimpSet X) × unitInterval,
      ∀ i : Fin (2 * (k + 1)), emSpace (m + degC0'' k i)) :=
    ⟨fun p i => (Hhom i) (p.2, p.1),
      continuous_pi fun i => (Hhom i).continuous.comp (continuous_snd.prod_mk continuous_fst)⟩
  let pathMap : C(GeomReal (singSimpSet X),
      C(unitInterval, ∀ i : Fin (2 * (k + 1)), emSpace (m + degC0'' k i))) :=
    ContinuousMap.curry Hprod
  let g : C(GeomReal (singSimpSet X), HomotopyFiber k''.kMap (k''.kMap (emBasepoint m))) :=
    { toFun := fun y =>
        ⟨(f y, pathMap y),
          ⟨funext fun i => (Hhom i).map_zero_left y, funext fun i => (Hhom i).map_one_left y⟩⟩
      continuous_toFun := (f.continuous.prod_mk pathMap.continuous).subtype_mk _ }
  refine ⟨g, ?_⟩
  have hproj : (homotopyFiberProj k''.kMap (k''.kMap (emBasepoint m))).comp g = f := by
    ext y; rfl
  rw [hproj, hf]

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.Pullback.Lift
