import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
import HopfInvariantOne.Specs.SecOpsCosetExistLiftSplit
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Lift.Skel.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Lift.Null.Basic

/-!
# CW-approximation lift `g₈ : |Sing(ℂP^∞)| → E₈` (Adams 1960, §4.5)

Proves `Step23PsiLift`: for any `k = 2` universal coset secondary operation `u₂` and any model
`CP` of `ℂP^∞`, lifts `q*(y^4) ∈ H^8(|Sing(ℂP^∞)|; ℤ₂)` into the universal two-stage Postnikov
space `E₈ = HomotopyFiber (u₂.univ 8 _).kMap ((u₂.univ 8 _).kMap (emBasepoint 8))`:
1. Represent `y^4 ∈ H^8(ℂP^∞; ℤ₂)` on `|Sing(ℂP^∞)|` by a continuous map `f : |Sing(ℂP^∞)| → K(ℤ₂, 8)`
   via `emSimpCohoAndNorm` and `geomRealCohomIso`.
2. Show `Sq^{2^r}(y^4) = 0` for all `r ≤ d₂.J ≤ 2` (`r = 0, 1, 2`: `Sq^1(y^4) = 0`,
   `C(4, 1) ≡ 0 (mod 2)`, `C(4, 2) ≡ 0 (mod 2)`).
3. Deduce each coordinate `(emProdProj 8 d₂.J r ∘ kMap) ∘ f` induces `0` on `H^{8 + 2^r}`,
   hence is homotopic to the constant map at `kMap (emBasepoint 8) r` via `emSkelCollapse`,
   `emNullOfSkelTriv`, and `emSpacePathConn`.
4. Assemble the coordinate homotopies into `g₈ : |Sing(ℂP^∞)| → E₈` with `p ∘ g₈ = f`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Lift.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Specs.SecOpsCosetExistLiftSplit

private lemma cp_y4_sq_two_pow_eq_zero (S : SteenrodSquareOperations)
    (CP : ComplexProjectiveSpaceData) (hCP : ComplexProjectiveSpaceAxioms S CP)
    (r : ℕ) (hr : r ≤ 2) :
    S.sq (2 ^ r) 8 (cupPowEven CP.y 4) = 0 := by
  interval_cases r
  · exact hCP.sq_odd 4 0
  · have h := hCP.sq_even 4 1
    have hc : ((Nat.choose 4 1 : ℕ) : ZMod 2) = 0 := by decide
    rw [hc, zero_smul, map_zero] at h
    exact h
  · have h := hCP.sq_even 4 2
    have hc : ((Nat.choose 4 2 : ℕ) : ZMod 2) = 0 := by decide
    rw [hc, zero_smul, map_zero] at h
    exact h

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

/-- Main theorem for `M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_LIFT`. -/
theorem step23PsiLift : Step23PsiLift := by
  intro S α σ hS _hα _hσ ι d₂ u₂ CP hCP
  let E₈_data := u₂.univ 8 (by omega)
  let X : Type := CP.space
  let x : SingCohomology X 8 := cupPowEven CP.y 4
  obtain ⟨f, hf⟩ := rep_on_cwApprox X 8 (by omega) ι x
  have hcoord : ∀ r : Fin (d₂.J + 1),
      Nonempty (ContinuousMap.Homotopy
        (ContinuousMap.const (GeomReal (singSimpSet X)) (E₈_data.kMap (emBasepoint 8) r))
        (((emProdProj 8 d₂.J r).comp E₈_data.kMap).comp f)) := by
    intro r
    have hr : r.1 ≤ 2 := by
      have hlt := Nat.lt_succ_iff.mp r.2
      have hJk := d₂.hJk
      omega
    apply emNull_to_point (singSimpSet X) (8 + 2 ^ r.1) (by have := Nat.two_pow_pos r.1; omega) ι
    rw [HopfInvariantOne.Specs.ConeRelAux.cohomologyMap_comp, LinearMap.comp_apply]
    rw [E₈_data.hkMap r]
    rw [← hS.natural (2 ^ r.1) f 8 (ι.ι 8)]
    rw [hf, hS.natural (2 ^ r.1) (geomRealCounit X) 8 x]
    rw [cp_y4_sq_two_pow_eq_zero S CP hCP r.1 hr, map_zero]
  let H : ∀ r : Fin (d₂.J + 1), ContinuousMap.Homotopy
      (ContinuousMap.const (GeomReal (singSimpSet X)) (E₈_data.kMap (emBasepoint 8) r))
      (((emProdProj 8 d₂.J r).comp E₈_data.kMap).comp f) :=
    fun r => Classical.choice (hcoord r)
  let pathOf : GeomReal (singSimpSet X) →
      C(unitInterval, ∀ r : Fin (d₂.J + 1), emSpace (8 + 2 ^ r.1)) := fun z =>
    { toFun := fun t r => H r (t, z)
      continuous_toFun := continuous_pi fun r =>
        (H r).continuous.comp (continuous_id.prod_mk continuous_const) }
  have hpathOf_cont : Continuous pathOf := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_pi fun r =>
      (H r).continuous.comp (continuous_snd.prod_mk continuous_fst)
  let g₈ : C(GeomReal (singSimpSet X),
      HomotopyFiber E₈_data.kMap (E₈_data.kMap (emBasepoint 8))) :=
    { toFun := fun z =>
        ⟨(f z, pathOf z),
          ⟨funext fun r => (H r).map_zero_left z,
           funext fun r => (H r).map_one_left z⟩⟩
      continuous_toFun := (f.continuous.prod_mk hpathOf_cont).subtype_mk _ }
  refine ⟨g₈, ?_⟩
  have hproj : (homotopyFiberProj E₈_data.kMap (E₈_data.kMap (emBasepoint 8))).comp g₈ = f := by
    ext z
    rfl
  rw [hproj, hf]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Lift.Basic
