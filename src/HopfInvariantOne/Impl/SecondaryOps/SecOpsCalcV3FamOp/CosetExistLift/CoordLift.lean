import HopfInvariantOne.Specs.SecOpsCosetExistSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic

/-!
# Coordinatewise null-homotopy reduction for `M10M_SQFAM_COSET_EXIST_LIFT`

Reduces `HomotopyFiberLiftStatement` to showing that any continuous map
`h : C(GeomReal S, emSpace q)` (`q ≥ 1`) with `cohomologyMap h q (ι.ι q) = 0` is homotopic to
`ContinuousMap.const _ (emBasepoint q)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLift.CoordLift

open scoped Classical
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCanonicalModel
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetExistSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic

/-- CW-approximation representability for any `ι : EMFundClasses`. -/
theorem rep_on_cwApprox (ι : EMFundClasses) (n : ℕ) (hn : 1 ≤ n)
    {X : Type} [TopologicalSpace X] (u : SingCohomology X n) :
    ∃ φ : SimpMap (singSimpSet X) (emSimpSet n),
      cohomologyMap (geomRealMap φ) n (ι.ι n) =
        cohomologyMap (geomRealCounit X) n u := by
  obtain ⟨φ, hφ⟩ := emSimpCohoAndNorm.2 n hn u
  refine ⟨φ, ?_⟩
  apply (geomRealCohomIso (singSimpSet X) n).1
  rw [geomRealUnitCohom_natural, ι.hι, hφ, geomRealUnitCohom_counit]

/-- If `f : |Sing(X)| → emSpace m` represents `u ∈ InDomain S d.J m u`, then each coordinate
`(emProdProj m d.J r) ∘ U.kMap ∘ f` induces `0` on `H^{m + 2^r}`. -/
theorem coord_cohomology_zero {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} (hS : SteenrodSquaresAxioms S)
    {ι : EMFundClasses} {k : ℕ} {d : StdCycle S α k}
    {m : ℕ} {hm : 1 ≤ m} (U : TwoStageUniversalData S α σ ι d m hm)
    {X : Type} [TopologicalSpace X] (u : SingCohomology X m) (hu : InDomain S d.J m u)
    (f : C(GeomReal (singSimpSet X), emSpace m))
    (hf : cohomologyMap f m (ι.ι m) = cohomologyMap (geomRealCounit X) m u)
    (r : Fin (d.J + 1)) :
    cohomologyMap ((emProdProj m d.J r).comp (U.kMap.comp f)) (m + 2 ^ r.1)
      (ι.ι (m + 2 ^ r.1)) = 0 := by
  have hassoc : (emProdProj m d.J r).comp (U.kMap.comp f) =
      ((emProdProj m d.J r).comp U.kMap).comp f := by ext _; rfl
  rw [hassoc, cohomologyMap_comp, LinearMap.comp_apply, U.hkMap r, ← hS.natural, hf,
    hS.natural, hu r.1 (Nat.lt_succ_iff.mp r.2), map_zero]

/-- In a path-connected space, a constant map is homotopic to any other constant map. -/
theorem const_homotopic_const {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace Y] (y₀ y₁ : Y) :
    ContinuousMap.Homotopic (ContinuousMap.const X y₀) (ContinuousMap.const X y₁) := by
  let γ : Path y₀ y₁ := PathConnectedSpace.somePath y₀ y₁
  exact ⟨{
    toFun := fun p => γ p.1
    continuous_toFun := γ.continuous.comp continuous_fst
    map_zero_left := fun _ => γ.source
    map_one_left := fun _ => γ.target }⟩

/-- Coordinatewise null-homotopy of `U.kMap ∘ f` yields a continuous lift of `f` into
`HomotopyFiber U.kMap (U.kMap (emBasepoint m))`. -/
theorem lift_of_coord_nullhomotopic {S : SteenrodSquareOperations} {α : SteenrodAction S}
    {σ : SuspensionStructure S} {ι : EMFundClasses} {k : ℕ} {d : StdCycle S α k}
    {m : ℕ} {hm : 1 ≤ m} (U : TwoStageUniversalData S α σ ι d m hm)
    {Y : Type} [TopologicalSpace Y] (f : C(Y, emSpace m))
    (hnull : ∀ r : Fin (d.J + 1),
      ContinuousMap.Homotopic ((emProdProj m d.J r).comp (U.kMap.comp f))
        (ContinuousMap.const Y (emBasepoint (m + 2 ^ r.1)))) :
    ∃ g : C(Y, HomotopyFiber U.kMap (U.kMap (emBasepoint m))),
      (homotopyFiberProj _ _).comp g = f := by
  have hrev : ∀ r : Fin (d.J + 1),
      ContinuousMap.Homotopic (ContinuousMap.const Y (U.kMap (emBasepoint m) r))
        ((emProdProj m d.J r).comp (U.kMap.comp f)) := by
    intro r
    haveI : PathConnectedSpace (emSpace (m + 2 ^ r.1)) :=
      emSpacePathConn (m + 2 ^ r.1) (by have := Nat.two_pow_pos r.1; omega)
    exact (const_homotopic_const (U.kMap (emBasepoint m) r) (emBasepoint (m + 2 ^ r.1))).trans
      (hnull r).symm
  let Hr : ∀ r : Fin (d.J + 1),
      ContinuousMap.Homotopic (ContinuousMap.const Y (U.kMap (emBasepoint m) r))
        ((emProdProj m d.J r).comp (U.kMap.comp f)) →
      ContinuousMap.Homotopy (ContinuousMap.const Y (U.kMap (emBasepoint m) r))
        ((emProdProj m d.J r).comp (U.kMap.comp f)) := fun _ h => Classical.choice h
  let H : C(Y × unitInterval, ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1)) := {
    toFun := fun p r => Hr r (hrev r) (p.2, p.1)
    continuous_toFun := continuous_pi fun r =>
      (Hr r (hrev r)).continuous.comp (continuous_snd.prod_mk continuous_fst) }
  let pathOf : C(Y, C(unitInterval, ∀ r : Fin (d.J + 1), emSpace (m + 2 ^ r.1))) := H.curry
  refine ⟨{
    toFun := fun y => ⟨(f y, pathOf y),
      funext fun r => (Hr r (hrev r)).map_zero_left y,
      funext fun r => (Hr r (hrev r)).map_one_left y⟩
    continuous_toFun := (f.continuous.prod_mk pathOf.continuous).subtype_mk _ }, ?_⟩
  ext y
  rfl

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLift.CoordLift
