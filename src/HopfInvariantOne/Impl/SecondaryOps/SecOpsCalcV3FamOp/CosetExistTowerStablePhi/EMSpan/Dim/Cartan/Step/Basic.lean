import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
import HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.FinAdditive
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Step.Transg.Basic

/-!
# Borel Transgression Step for `H*(K(ℤ₂, n); ℤ₂)` (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EMSPAN_DIM_CARTAN_STEP`)

Proves `EMSpaceCartanPolyStep` by combining:
1. `HasTrivialH0 (emSpace m)` for `m ≥ 1` (since `emSimpSet m` has a unique 0-simplex and
   `geomRealCohomIso` identifies `H^0(emSpace m; ℤ₂)` with `H^0_simp(emSimpSet m; ℤ₂)`),
2. `borelTransgressionSimpleSys` (the completed algebraic Borel transgression theorem from
   `M10M_STEP23_EM16_BOREL_ALG`), and
3. `emPathLoopSimpleTransgressive` (the child obligation `M10M_CARTAN_STEP_TRANSG_REEXPORT`,
   which re-exports `M10M_STEP23_EM16_BOREL_TRANSG`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Step.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
open HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.FinAdditive
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Step.Transg.Basic

private def zeroEMCocycle (m : ℕ) : EMCocycle m 0 :=
  ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩

private lemma emCocycle_zero_eq (m : ℕ) (hm : 1 ≤ m) (c : EMCocycle m 0) :
    c = zeroEMCocycle m := by
  apply Subtype.ext
  funext α
  apply c.2.1 α
  intro hinj
  let i0 : Fin (m + 1) := ⟨0, by omega⟩
  let i1 : Fin (m + 1) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := Fin.ne_of_val_ne Nat.zero_ne_one
  have h0 : (α.toOrderHom i0).1 < 1 := (α.toOrderHom i0).2
  have h1 : (α.toOrderHom i1).1 < 1 := (α.toOrderHom i1).2
  have heq : α.toOrderHom i0 = α.toOrderHom i1 := Fin.ext (by omega)
  exact h01 (hinj heq)

private lemma emSpace_hasTrivialH0 (m : ℕ) (hm : 1 ≤ m) :
    HasTrivialH0 (emSpace m) := by
  let t0 : StdSimplex 0 := ⟨fun _ => 1, Fin.sum_univ_one (fun _ : Fin 1 => 1)⟩
  let x0 : emSpace m := Quot.mk (GeomRealRel (emSimpSet m)) ⟨⟨0, zeroEMCocycle m⟩, t0⟩
  refine ⟨cohomologyOne_ne_zero x0, fun x => ?_⟩
  have hinj := (geomRealCohomIso (emSimpSet m) 0).1
  have hv2 : (geomRealUnitCohom (emSimpSet m) 0 x).1 (zeroEMCocycle m) = 0 ∨
      (geomRealUnitCohom (emSimpSet m) 0 x).1 (zeroEMCocycle m) = 1 := by
    generalize (geomRealUnitCohom (emSimpSet m) 0 x).1 (zeroEMCocycle m) = v
    fin_cases v <;> simp
  rcases hv2 with hv0 | hv1
  · left
    apply hinj
    apply Subtype.ext
    funext c
    rw [emCocycle_zero_eq m hm c]
    exact hv0
  · right
    apply hinj
    apply Subtype.ext
    funext c
    rw [emCocycle_zero_eq m hm c]
    exact hv1

theorem emSpaceCartanPolyStep : EMSpaceCartanPolyStep := by
  intro n hn hpoly
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨ss, g, hsimp, htransg⟩ := emPathLoopSimpleTransgressive (k + 1) hn hpoly
    have hH0 : HasTrivialH0 (emSpace (k + 2)) := emSpace_hasTrivialH0 (k + 2) (by omega)
    have hc0 : cartanGenCount (k + 2) (0 + 1) = 0 := by
      simp [cartanGenCount, cartanStep]
    have hres := borelTransgressionSimpleSys ss (fun d => cartanGenCount (k + 2) (d + 1))
      hH0 hc0 ⟨g, hsimp, htransg⟩
    have hcount :
        (fun d => if d < 2 then 0 else cartanGenCount (k + 2) (d - 1 + 1)) =
        cartanGenCount (k + 2) := by
      funext d
      split_ifs with hd
      · simp [cartanGenCount, cartanStep, hd]
      · congr 1; omega
    rw [hcount] at hres
    exact hres

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Step.Basic
