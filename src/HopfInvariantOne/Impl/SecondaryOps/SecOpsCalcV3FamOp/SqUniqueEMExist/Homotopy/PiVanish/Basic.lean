import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomVanishSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Basic

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomSplit

private theorem sphere0_coord_eq {x : Sphere 0} : x.1 0 = 1 ∨ x.1 0 = -1 := by
  have hx := x.2
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq] at hx
  simp at hx
  exact hx

private theorem sphere0_eq_of_coord {x y : Sphere 0} (h : x.1 0 = y.1 0) : x = y := by
  apply Subtype.ext
  ext i
  fin_cases i
  exact h

private theorem homotopic_sphere0_of_pathConnected {Y : Type*} [TopologicalSpace Y]
    [PathConnectedSpace Y] (f g : C(Sphere 0, Y)) : ContinuousMap.Homotopic f g := by
  let ePos : Sphere 0 := ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => 1), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp⟩
  let eNeg : Sphere 0 := ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => -1), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp⟩
  let γPos : Path (f ePos) (g ePos) := PathConnectedSpace.somePath (f ePos) (g ePos)
  let γNeg : Path (f eNeg) (g eNeg) := PathConnectedSpace.somePath (f eNeg) (g eNeg)
  let Hfun : unitInterval × Sphere 0 → Y := fun p =>
    if 0 ≤ p.2.1 0 then γPos p.1 else γNeg p.1
  have hcont : Continuous Hfun := by
    rw [continuous_iff_continuousAt]
    intro ⟨t, x⟩
    rcases sphere0_coord_eq (x := x) with hx | hx
    · have hopen : IsOpen {p : unitInterval × Sphere 0 | (0 : ℝ) < p.2.1 0} :=
        isOpen_lt continuous_const
          ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_subtype_val.comp continuous_snd))
      have hmem : (t, x) ∈ {p : unitInterval × Sphere 0 | (0 : ℝ) < p.2.1 0} := by
        show (0 : ℝ) < x.1 0; linarith
      have hev : Hfun =ᶠ[nhds (t, x)] fun p => γPos p.1 := by
        filter_upwards [hopen.mem_nhds hmem] with p hp
        dsimp only [Hfun]
        rw [if_pos (le_of_lt hp)]
      exact (γPos.continuous.comp continuous_fst).continuousAt.congr hev.symm
    · have hopen : IsOpen {p : unitInterval × Sphere 0 | p.2.1 0 < (0 : ℝ)} :=
        isOpen_lt
          ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_subtype_val.comp continuous_snd))
          continuous_const
      have hmem : (t, x) ∈ {p : unitInterval × Sphere 0 | p.2.1 0 < (0 : ℝ)} := by
        show x.1 0 < (0 : ℝ); linarith
      have hev : Hfun =ᶠ[nhds (t, x)] fun p => γNeg p.1 := by
        filter_upwards [hopen.mem_nhds hmem] with p hp
        dsimp only [Hfun]
        rw [if_neg (not_le.mpr hp)]
      exact (γNeg.continuous.comp continuous_fst).continuousAt.congr hev.symm
  refine ⟨⟨⟨Hfun, hcont⟩, ?_, ?_⟩⟩
  · intro x
    rcases sphere0_coord_eq (x := x) with hx | hx
    · have hxe : x = ePos := sphere0_eq_of_coord (by simp [ePos, hx])
      subst hxe
      dsimp only [Hfun]
      rw [if_pos (by simp [ePos])]
      exact γPos.source
    · have hxe : x = eNeg := sphere0_eq_of_coord (by simp [eNeg, hx])
      subst hxe
      dsimp only [Hfun]
      rw [if_neg (by simp [eNeg])]
      exact γNeg.source
  · intro x
    rcases sphere0_coord_eq (x := x) with hx | hx
    · have hxe : x = ePos := sphere0_eq_of_coord (by simp [ePos, hx])
      subst hxe
      dsimp only [Hfun]
      rw [if_pos (by simp [ePos])]
      exact γPos.target
    · have hxe : x = eNeg := sphere0_eq_of_coord (by simp [eNeg, hx])
      subst hxe
      dsimp only [Hfun]
      rw [if_neg (by simp [eNeg])]
      exact γNeg.target

theorem emSpacePiVanish : EMSpacePiVanishStatement := by
  intro n hn m hne f g
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · haveI : PathConnectedSpace (emSpace n) :=
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic.emSpacePathConn n hn
    exact homotopic_sphere0_of_pathConnected f g
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.Basic.emSpacePiVanishLow n hn m hmpos hlt f g
    · exact HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.Basic.emSpacePiVanishHigh n hn m hgt f g

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Basic
