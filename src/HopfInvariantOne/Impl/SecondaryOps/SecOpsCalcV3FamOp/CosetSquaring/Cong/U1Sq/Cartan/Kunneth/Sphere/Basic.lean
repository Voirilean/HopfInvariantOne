import HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanKunnethSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Pin.FundNonzero
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity

/-!
# Sphere Section Detecting the Fundamental Class on the Universal Two-Stage Fiber

Proves `UniversalFiberSphereSection`: for `m > 2^k + 1`, the fundamental sphere map
`f = emFundSphereMap m : S^m → K(ℤ₂, m)` lifts to `s : S^m → E = HomotopyFiber kMap (kMap x₀)`
with `(p ∘ s)* (ι_m) ≠ 0`, because each coordinate `proj_r ∘ kMap ∘ f : S^m → K(ℤ₂, m + 2^r)`
is nullhomotopic by `(m + 2^r - 1)`-connectivity of `K(ℤ₂, m + 2^r)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Sphere.Basic

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringU1SqCartanKunnethSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Pin.FundNonzero
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth

noncomputable section

theorem universalFiberSphereSection : UniversalFiberSphereSection := by
  intro _S _α _σ _hS _hα _hσ ι k _hk d u m _hm hm_pos kMap E p
  let f : C(Sphere m, emSpace m) :=
    HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emFundSphereMap m hm_pos
  let H : ∀ r : Fin (d.J + 1),
      ContinuousMap.Homotopy
        (ContinuousMap.const (Sphere m) (kMap (emBasepoint m) r))
        ((emProdProj m d.J r).comp (kMap.comp f)) := fun r =>
    Classical.choice
      ((isNConnected_emSpace (m + 2 ^ r.1) (by have := Nat.two_pow_pos r.1; omega)).2
        m hm_pos (by have := Nat.two_pow_pos r.1; omega)
        (ContinuousMap.const (Sphere m) (kMap (emBasepoint m) r))
        ((emProdProj m d.J r).comp (kMap.comp f)))
  let pathOf : C(Sphere m, C(unitInterval, ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1))) :=
    { toFun := fun x =>
        { toFun := fun t r => H r (t, x)
          continuous_toFun :=
            continuous_pi fun r => (H r).continuous.comp (continuous_id.prod_mk continuous_const) }
      continuous_toFun :=
        ContinuousMap.continuous_of_continuous_uncurry _
          (continuous_pi fun r => (H r).continuous.comp (continuous_snd.prod_mk continuous_fst)) }
  let s : C(Sphere m, E) :=
    { toFun := fun x =>
        ⟨(f x, pathOf x),
          funext fun r => (H r).map_zero_left x,
          funext fun r => (H r).map_one_left x⟩
      continuous_toFun := (f.continuous.prod_mk pathOf.continuous).subtype_mk _ }
  refine ⟨s, ?_⟩
  have hps : p.comp s = f := by
    ext x
    rfl
  rw [hps]
  exact cohomologyMap_emFundSphereMap_ne_zero m hm_pos (ι.ι m) (ι.hι m)

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.U1Sq.Cartan.Kunneth.Sphere.Basic
