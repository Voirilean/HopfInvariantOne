import HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.Toolkit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.BallCube

/-!
# Nullhomotopy of `H^q`-trivial maps `S^q → emSpace q`

Proves `SphereNullhomotopicInEM`: for every `q ≥ 1`, every fundamental class
`ι_q ∈ H^q(emSpace q; ℤ₂)` matching `emFundSimpClass q`, and every continuous map
`f : S^q → emSpace q` with `f^* ι_q = 0`, `f` is homotopic to the constant map at `emBasepoint q`.

## Proof Outline
1. **Nonvanishing on `emFundSphereMap`**: Evaluating the cocycle difference on `oneEMSimplex q`
   and `zeroEMCocycle q q` (whose faces coincide) shows `(emFundSphereMap q hq)^* ι_q ≠ 0`.
2. **At most two homotopy classes in `[S^q, emSpace q]`** (by induction on `q ≥ 1`):
   - Deform any `f : S^{n+1} → emSpace (n+1)` to a based map `f'` with
     `f' (southPole n) = emBasePt (n + 1)` using `emSpacePathConn`.
   - Lift `f' ∘ sphereCollapse n : D^{n+1} → emSpace (n+1)` across `|pathProj n|` and shift by
     `e₀ = g(u₀)` via `pathAddSk`, producing a lift `g̃` whose boundary `S^n` lands in the fiber
     `emSpace n` via a map `h : S^n → emSpace n` with `h u₀ = emBasePt n`.
   - If two lifts have homotopic boundary maps `h₁ ≃ h₂`, the contractibility of `|pathEM n|`
     extends the boundary data on `∂(I × D^{n+1})` to `I × D^{n+1}` via radial projection from
     `(1/2, 0)`, and projecting by `|pathProj n|` descends to a homotopy `f₁' ≃ f₂'`.
   - Base case `q = 1`: `S^0` has two points (`±u₀`) and `emSpace 0` has two points
     (`emSpaceZeroEval` is injective into `Bool`), so among any three based boundary maps
     `h₁, h₂, h₃ : S^0 → emSpace 0` with `hᵢ u₀ = emBasePt 0`, two are equal.
3. **Conclusion**: Among `{const (emBasepoint q), emFundSphereMap q hq, f}`, two must be homotopic.
   Homotopy invariance of `cohomologyMap` rules out `const ≃ emFundSphereMap` and
   `emFundSphereMap ≃ f`, leaving `f ≃ const (emBasepoint q)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullPin.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PathConn.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.PathBundle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.FiberAction
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.SerreLift
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.High.BallCube

/-! ### Part 1: Nonvanishing of `(emFundSphereMap q hq)^* ι_q` and cohomology invariance -/

private lemma faceMap_mem_stdSimplexBoundary {k : ℕ} (i : Fin (k + 2)) (s : StdSimplex k) :
    faceMap i s ∈ HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.stdSimplexBoundary (k + 1) := by
  refine ⟨i, ?_⟩
  change (SimplexCategory.toTopMap (SimplexCategory.δ i) s).1 i = 0
  simp only [SimplexCategory.toTopMap, Finset.sum_filter]
  apply Finset.sum_eq_zero
  intro j _
  rw [if_neg]
  exact Fin.succAbove_ne i j

private lemma emFundSphereMap_south (k : ℕ) :
    HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emFundSphereMap (k + 1) (Nat.succ_pos k)
      (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.sphereSouth (k + 1)) =
      HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emBasepoint (k + 1) := by
  let t0 : StdSimplex (k + 1) :=
    faceMap (0 : Fin (k + 2))
      (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.stdSimplexVertex0 k)
  have ht0 : t0 ∈ HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.stdSimplexBoundary (k + 1) :=
    faceMap_mem_stdSimplexBoundary 0 _
  have hs : HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.stdSimplexToSphere (k + 1) t0 =
      HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.sphereSouth (k + 1) :=
    HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.stdSimplexToSphere_boundary (k + 1) t0 ht0
  rw [← hs]
  have hcomp := congrArg (fun g : C(StdSimplex (k + 1), emSpace (k + 1)) => g t0)
    (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emFundSphereMap_comp_stdSimplexToSphere
      (k + 1) (Nat.succ_pos k))
  exact hcomp.trans
    (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.geomRealUnit_oneEMSimplex_boundary
      (k + 1) (Nat.succ_pos k) t0 ht0)

private lemma emFundSphereMap_cohomologyMap_ne_zero (q : ℕ) (hq : 1 ≤ q)
    (ι_q : SingCohomology (emSpace q) q)
    (hι : geomRealUnitCohom (emSimpSet q) q ι_q = emFundSimpClass q) :
    cohomologyMap
      (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emFundSphereMap q hq) q ι_q ≠ 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨k, rfl⟩
  refine Submodule.Quotient.induction_on _ ι_q (fun c hι hzero => ?_) hι
  have hc_simp : simpCoboundary (singSimpSet (emSpace (k + 1))) (k + 1) c.1 = 0 := c.2
  have hdiff_simp : (⟨simpCochainPullback (geomRealUnit (emSimpSet (k + 1))) (k + 1) c.1, by
      change simpCoboundary (emSimpSet (k + 1)) (k + 1)
        (simpCochainPullback (geomRealUnit (emSimpSet (k + 1))) (k + 1) c.1) = 0
      rw [simpCoboundary_pullback, hc_simp, map_zero]⟩ :
      LinearMap.ker (simpCoboundary (emSimpSet (k + 1)) (k + 1))) -
      emFundSimpCocycle (k + 1) ∈
      LinearMap.range (simpCoboundaryToKer (emSimpSet (k + 1)) k) :=
    (Submodule.Quotient.eq _).mp hι
  rcases hdiff_simp with ⟨β, hβ⟩
  have hβ_eval : ∀ x : EMCocycle (k + 1) (k + 1),
      c.1 (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emSimplexMap x) -
        (emFundSimpCocycle (k + 1)).1 x =
      simpCoboundary (emSimpSet (k + 1)) k β x := by
    intro x
    have h := congrFun (congrArg Subtype.val hβ) x
    exact h.symm
  have hfaces_eq :
      simpCoboundary (emSimpSet (k + 1)) k β
        (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.oneEMSimplex (k + 1)) =
      simpCoboundary (emSimpSet (k + 1)) k β
        (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.zeroEMCocycle (k + 1) (k + 1)) := by
    change ∑ i : Fin (k + 2),
        β ((emSimpSet (k + 1)).map (SimplexCategory.δ i)
          (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.oneEMSimplex (k + 1))) =
      ∑ i : Fin (k + 2),
        β ((emSimpSet (k + 1)).map (SimplexCategory.δ i)
          (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.zeroEMCocycle (k + 1) (k + 1)))
    refine Finset.sum_congr rfl fun i _ => congrArg β ?_
    rw [HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.oneEMSimplex_face_eq_zero k i]
    rfl
  have hone_val :
      (emFundSimpCocycle (k + 1)).1
        (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.oneEMSimplex (k + 1)) = 1 := by
    simp [emFundSimpCocycle,
      HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.oneEMSimplex]
  have hzero_val :
      (emFundSimpCocycle (k + 1)).1
        (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.zeroEMCocycle (k + 1) (k + 1)) = 0 :=
    rfl
  have hc_diff_one :
      c.1 (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emSimplexMap
          (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.oneEMSimplex (k + 1))) -
      c.1 (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emSimplexMap
          (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.zeroEMCocycle (k + 1) (k + 1))) = 1 := by
    have h1 := hβ_eval (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.oneEMSimplex (k + 1))
    have h0 := hβ_eval (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.zeroEMCocycle (k + 1) (k + 1))
    rw [hone_val] at h1
    rw [hzero_val, sub_zero] at h0
    have heq := h1.trans (hfaces_eq.trans h0.symm)
    exact sub_eq_of_eq_add' (by rw [← heq]; ring)
  -- Now use `hzero` to get a singular coboundary on `Sphere (k + 1)`.
  have hsing_cob : (⟨cochainPullback
      (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emFundSphereMap (k + 1) hq) (k + 1) c.1,
      by
        change coboundary (Sphere (k + 1)) (k + 1)
          (cochainPullback
            (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emFundSphereMap (k + 1) hq)
            (k + 1) c.1) = 0
        rw [coboundary_pullback, c.2, map_zero]⟩ :
      LinearMap.ker (coboundary (Sphere (k + 1)) (k + 1))) ∈
      LinearMap.range (coboundaryToKer (Sphere (k + 1)) k) :=
    (Submodule.Quotient.mk_eq_zero _).mp hzero
  rcases hsing_cob with ⟨b, hb⟩
  have hb_eval : ∀ σ : SingSimplex (Sphere (k + 1)) (k + 1),
      c.1 ((HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emFundSphereMap (k + 1) hq).comp σ) =
      coboundary (Sphere (k + 1)) k b σ := by
    intro σ
    have h := congrFun (congrArg Subtype.val hb) σ
    exact h.symm
  let σ₁ : SingSimplex (Sphere (k + 1)) (k + 1) :=
    HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.stdSimplexToSphere (k + 1)
  let σ₀ : SingSimplex (Sphere (k + 1)) (k + 1) :=
    ContinuousMap.const (StdSimplex (k + 1))
      (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.sphereSouth (k + 1))
  have hσ₁ :
      (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emFundSphereMap (k + 1) hq).comp σ₁ =
      HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emSimplexMap
        (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.oneEMSimplex (k + 1)) :=
    HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emFundSphereMap_comp_stdSimplexToSphere (k + 1) hq
  have hσ₀ :
      (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emFundSphereMap (k + 1) hq).comp σ₀ =
      HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emSimplexMap
        (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.zeroEMCocycle (k + 1) (k + 1)) := by
    ext t
    change HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emFundSphereMap (k + 1) hq
        (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.sphereSouth (k + 1)) =
      HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emSimplexMap
        (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.zeroEMCocycle (k + 1) (k + 1)) t
    rw [emFundSphereMap_south k,
      HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.geomRealUnit_zeroEMCocycle]
  have hsing_faces :
      coboundary (Sphere (k + 1)) k b σ₁ = coboundary (Sphere (k + 1)) k b σ₀ := by
    change ∑ i : Fin (k + 2), b (σ₁.comp (faceMap i)) = ∑ i : Fin (k + 2), b (σ₀.comp (faceMap i))
    refine Finset.sum_congr rfl fun i _ => congrArg b ?_
    apply ContinuousMap.ext
    intro s
    exact HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.stdSimplexToSphere_boundary
      (k + 1) (faceMap i s) (faceMap_mem_stdSimplexBoundary i s)
  have h01 : (1 : ZMod 2) = 0 := by
    calc (1 : ZMod 2)
        = c.1 (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emSimplexMap
            (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.oneEMSimplex (k + 1))) -
          c.1 (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emSimplexMap
            (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.zeroEMCocycle (k + 1) (k + 1))) :=
          hc_diff_one.symm
      _ = coboundary (Sphere (k + 1)) k b σ₁ - coboundary (Sphere (k + 1)) k b σ₀ := by
          rw [← hσ₁, ← hσ₀, hb_eval σ₁, hb_eval σ₀]
      _ = 0 := by rw [hsing_faces, sub_self]
  exact one_ne_zero h01

private lemma cohomologyMap_const_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y₀ : Y) (q : ℕ) (hq : 1 ≤ q) (x : SingCohomology Y q) :
    cohomologyMap (ContinuousMap.const X y₀) q x = 0 := by
  have hfac : ContinuousMap.const X y₀ =
      (ContinuousMap.const Unit y₀).comp (ContinuousMap.const X ()) := by
    ext _; rfl
  rw [hfac, HopfInvariantOne.Impl.Cohomology.TwoCell.cohomologyMap_comp, LinearMap.comp_apply]
  haveI : Subsingleton (SingCohomology Unit q) :=
    HopfInvariantOne.Impl.Cohomology.TwoCell.subsingleton_cohomology_of_contractible
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle Unit q hq
  rw [Subsingleton.elim (cohomologyMap (ContinuousMap.const Unit y₀) q x) 0, map_zero]

/-! ### Part 2: Deforming a map `S^{n+1} → emSpace (n+1)` to send `southPole n` to `emBasePt (n+1)` -/

private lemma based_deform (n : ℕ) (f : C(Sphere (n + 1), emSpace (n + 1))) :
    ∃ f' : C(Sphere (n + 1), emSpace (n + 1)),
      ContinuousMap.Homotopic f f' ∧ f' (southPole n) = emBasePt (n + 1) := by
  haveI : PathConnectedSpace (emSpace (n + 1)) := emSpacePathConn (n + 1) (Nat.succ_pos n)
  haveI : CompactSpace (ClosedBall (n + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  obtain ⟨γ⟩ := PathConnectedSpace.joined (f (southPole n)) (emBasePt (n + 1))
  let clamp2 : C(ClosedBall (n + 1), ClosedBall (n + 1)) :=
    ⟨fun w => radialClamp 2 (by norm_num) w, by
      refine Continuous.subtype_mk ?_ _
      have hden : Continuous (fun w : ClosedBall (n + 1) => max (1 : ℝ) (2 * ‖w.1‖)) :=
        continuous_const.max (continuous_const.mul continuous_subtype_val.norm)
      have hne : ∀ w : ClosedBall (n + 1), max (1 : ℝ) (2 * ‖w.1‖) ≠ 0 :=
        fun w => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
      exact (continuous_const.div hden hne).smul continuous_subtype_val⟩
  let A : Set (unitInterval × ClosedBall (n + 1)) := { p | ‖p.2.1‖ ≤ (1 : ℝ) / 2 }
  let B : Set (unitInterval × ClosedBall (n + 1)) := { p | (1 : ℝ) / 2 ≤ ‖p.2.1‖ }
  have hA_closed : IsClosed A :=
    isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const
  have hB_closed : IsClosed B :=
    isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd).norm
  have hAB_univ : A ∪ B = Set.univ := by
    ext p; simp only [A, B, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact le_total ‖p.2.1‖ (1 / 2)
  let fA : C(A, emSpace (n + 1)) :=
    ⟨fun p => f (sphereCollapse n (clamp2 p.1.2)),
      f.continuous.comp ((sphereCollapse n).continuous.comp
        (clamp2.continuous.comp (continuous_snd.comp continuous_subtype_val)))⟩
  let sParam : C(B, unitInterval) :=
    ⟨fun p => ⟨(p.1.1 : ℝ) * (2 * ‖p.1.2.1‖ - 1), by
      have hs0 : (0 : ℝ) ≤ p.1.1 := p.1.1.2.1
      have hw1 : (1 : ℝ) / 2 ≤ ‖p.1.2.1‖ := p.2
      nlinarith, by
      have hs0 : (0 : ℝ) ≤ p.1.1 := p.1.1.2.1
      have hs1 : (p.1.1 : ℝ) ≤ 1 := p.1.1.2.2
      have hw1 : (1 : ℝ) / 2 ≤ ‖p.1.2.1‖ := p.2
      have hw2 : ‖p.1.2.1‖ ≤ 1 := closedBall_norm_le p.1.2
      nlinarith⟩,
      Continuous.subtype_mk
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul
          ((continuous_const.mul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).norm).sub
            continuous_const)) _⟩
  let fB : C(B, emSpace (n + 1)) :=
    ⟨fun p => γ (sParam p), γ.continuous.comp sParam.continuous⟩
  have hagree : ∀ p (hpA : p ∈ A) (hpB : p ∈ B), fA ⟨p, hpA⟩ = fB ⟨p, hpB⟩ := by
    intro p hpA hpB
    have hnorm : ‖p.2.1‖ = (1 : ℝ) / 2 := le_antisymm hpA hpB
    have hs0 : sParam ⟨p, hpB⟩ = 0 := by
      apply Subtype.ext
      change (p.1 : ℝ) * (2 * ‖p.2.1‖ - 1) = 0
      rw [hnorm]; ring
    have hcl_norm : ‖(clamp2 p.2).1‖ = 1 :=
      norm_radialClamp_eq_one (by norm_num) p.2 (by rw [hnorm]; norm_num)
    change f (sphereCollapse n (clamp2 p.2)) = γ (sParam ⟨p, hpB⟩)
    rw [sphereCollapse_of_norm_eq_one n _ hcl_norm, hs0, γ.source]
  obtain ⟨Hp, hHpA, hHpB⟩ := continuous_paste_closed hA_closed hB_closed fA fB hagree
  let Hball : C(unitInterval × ClosedBall (n + 1), emSpace (n + 1)) :=
    ⟨fun p => Hp ⟨p, hAB_univ.symm ▸ Set.mem_univ p⟩,
      Hp.continuous.comp (Continuous.subtype_mk continuous_id _)⟩
  have hHball_bdry : ∀ (s : unitInterval) (w : ClosedBall (n + 1)), ‖w.1‖ = 1 →
      Hball (s, w) = γ s := by
    intro s w hw
    have hB : (s, w) ∈ B := by change (1 : ℝ) / 2 ≤ ‖w.1‖; rw [hw]; norm_num
    have hEq : Hball (s, w) = fB ⟨(s, w), hB⟩ := hHpB (s, w) hB
    rw [hEq]
    have hsp : sParam ⟨(s, w), hB⟩ = s := by
      apply Subtype.ext; change (s : ℝ) * (2 * ‖w.1‖ - 1) = (s : ℝ); rw [hw]; ring
    change γ (sParam ⟨(s, w), hB⟩) = γ s
    rw [hsp]
  have hHball_zero : ∀ w : ClosedBall (n + 1),
      Hball (0, w) = f (sphereCollapse n (clamp2 w)) := by
    intro w
    by_cases hA : ((0 : unitInterval), w) ∈ A
    · exact hHpA (0, w) hA
    · have hB : ((0 : unitInterval), w) ∈ B := by
        change (1 : ℝ) / 2 ≤ ‖w.1‖
        have : ¬ ‖w.1‖ ≤ (1 : ℝ) / 2 := hA
        linarith
      have hEq : Hball (0, w) = fB ⟨(0, w), hB⟩ := hHpB (0, w) hB
      rw [hEq]
      have hsp : sParam ⟨(0, w), hB⟩ = 0 := by
        apply Subtype.ext; change ((0 : unitInterval) : ℝ) * (2 * ‖w.1‖ - 1) = 0; simp
      change γ (sParam ⟨(0, w), hB⟩) = f (sphereCollapse n (clamp2 w))
      rw [hsp, γ.source]
      have hge : 1 ≤ 2 * ‖w.1‖ := by change (1 : ℝ) / 2 ≤ ‖w.1‖ at hB; linarith
      have hcl_norm : ‖(clamp2 w).1‖ = 1 := norm_radialClamp_eq_one (by norm_num) w hge
      rw [sphereCollapse_of_norm_eq_one n (clamp2 w) hcl_norm]
  -- Descend `Hball` along `(s, w) ↦ (s, sphereCollapse n w)`.
  let Hfun : unitInterval × Sphere (n + 1) → emSpace (n + 1) :=
    fun p => Hball (p.1, Classical.choose (sphereCollapse_surjective n p.2))
  have hH_comp : ∀ (s : unitInterval) (w : ClosedBall (n + 1)),
      Hfun (s, sphereCollapse n w) = Hball (s, w) := by
    intro s w
    have hspec := Classical.choose_spec (sphereCollapse_surjective n (sphereCollapse n w))
    rcases (sphereCollapse_eq_iff n _ w).mp hspec with heq | ⟨h1, h2⟩
    · exact congrArg (fun x => Hball (s, x)) heq
    · dsimp only [Hfun]; rw [hHball_bdry s _ h1, hHball_bdry s w h2]
  have hquot_prod : Topology.IsQuotientMap
      (fun p : unitInterval × ClosedBall (n + 1) => (p.1, sphereCollapse n p.2)) := by
    have hq := isQuotientMap_prod_map_id (Z := unitInterval)
      (sphereCollapse n) (sphereCollapse n).continuous (sphereCollapse_surjective n)
    have hswap1 : Topology.IsQuotientMap
        (Prod.swap : unitInterval × ClosedBall (n + 1) → ClosedBall (n + 1) × unitInterval) :=
      (Homeomorph.prodComm unitInterval (ClosedBall (n + 1))).isQuotientMap
    have hswap2 : Topology.IsQuotientMap
        (Prod.swap : Sphere (n + 1) × unitInterval → unitInterval × Sphere (n + 1)) :=
      (Homeomorph.prodComm (Sphere (n + 1)) unitInterval).isQuotientMap
    exact hswap2.comp (hq.comp hswap1)
  have hH_cont : Continuous Hfun := by
    rw [hquot_prod.continuous_iff]
    exact Hball.continuous.congr fun p => (hH_comp p.1 p.2).symm
  let Hbar : C(unitInterval × Sphere (n + 1), emSpace (n + 1)) := ⟨Hfun, hH_cont⟩
  let f' : C(Sphere (n + 1), emSpace (n + 1)) :=
    ⟨fun y => Hbar (1, y), Hbar.continuous.comp (continuous_const.prod_mk continuous_id)⟩
  obtain ⟨r, hr_eq, hr_hom⟩ := exists_reparamMap_homotopic_id n
  have hf'_south : f' (southPole n) = emBasePt (n + 1) := by
    let w0 : ClosedBall (n + 1) :=
      ⟨EuclideanSpace.single (0 : Fin (n + 1)) 1, by simp [Metric.mem_closedBall]⟩
    have hw0 : ‖w0.1‖ = 1 := by simp [w0]
    have hs : sphereCollapse n w0 = southPole n := sphereCollapse_of_norm_eq_one n w0 hw0
    change Hfun (1, southPole n) = emBasePt (n + 1)
    rw [← hs, hH_comp 1 w0, hHball_bdry 1 w0 hw0, γ.target]
  have hfr_f' : ContinuousMap.Homotopic (f.comp r) f' := by
    refine ⟨⟨Hbar, fun y => ?_, fun _ => rfl⟩⟩
    obtain ⟨w, rfl⟩ := sphereCollapse_surjective n y
    change Hfun (0, sphereCollapse n w) = f (r (sphereCollapse n w))
    rw [hH_comp 0 w, hHball_zero w, hr_eq w]
    rfl
  have hf_fr : ContinuousMap.Homotopic (f.comp r) f := by
    obtain ⟨Hr⟩ := hr_hom
    exact ⟨⟨⟨fun p => f (Hr p), f.continuous.comp Hr.continuous⟩,
      fun y => congrArg f (Hr.map_zero_left y),
      fun y => congrArg f (Hr.map_one_left y)⟩⟩
  exact ⟨f', hf_fr.symm.trans hfr_f', hf'_south⟩

/-! ### Part 3: Lifting a based map `S^{n+1} → emSpace (n+1)` and cylinder homotopy extension -/

private lemma lift_based_map (n : ℕ) (f : C(Sphere (n + 1), emSpace (n + 1)))
    (hf_south : f (southPole n) = emBasePt (n + 1)) :
    ∃ (g : C(ClosedBall (n + 1), GeomReal (pathEM n))) (h : C(Sphere n, emSpace n)),
      (∀ w : ClosedBall (n + 1), geomRealMap (pathProj n) (g w) = f (sphereCollapse n w)) ∧
      (∀ u : Sphere n, g (sphereToClosedBall n u) = geomRealMap (fiberIncl n) (h u)) ∧
      h ⟨EuclideanSpace.single (0 : Fin (n + 1)) 1, by simp⟩ = emBasePt n := by
  classical
  haveI : CompactSpace (ClosedBall (n + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  let fComp : C(ClosedBall (n + 1), emSpace (n + 1)) := f.comp (sphereCollapse n)
  obtain ⟨K, hK⟩ := geomReal_compact_subset_skSet (emSimpSet (n + 1)) (fComp '' Set.univ)
    (isCompact_univ.image fComp.continuous)
  let fSk : C(ClosedBall (n + 1), skSet (emSimpSet (n + 1)) K) :=
    ⟨fun w => ⟨fComp w, hK ⟨w, Set.mem_univ w, rfl⟩⟩, fComp.continuous.subtype_mk _⟩
  obtain ⟨g0, hg0⟩ := lift_ball_sk n K (n + 1) fSk
  let u₀ : Sphere n := ⟨EuclideanSpace.single (0 : Fin (n + 1)) 1, by simp⟩
  let e₀ : GeomReal (pathEM n) := g0 (sphereToClosedBall n u₀)
  obtain ⟨L₀, hL₀_sub⟩ := geomReal_compact_subset_skSet (pathEM n) {e₀} isCompact_singleton
  have hL₀ : e₀ ∈ skSet (pathEM n) L₀ := hL₀_sub (Set.mem_singleton e₀)
  have he₀_proj : geomRealMap (pathProj n) e₀ = emBasePt (n + 1) := by
    dsimp only [e₀]
    rw [hg0 (sphereToClosedBall n u₀)]
    change f (sphereCollapse n (sphereToClosedBall n u₀)) = emBasePt (n + 1)
    have hu0 : ‖(sphereToClosedBall n u₀).1‖ = 1 := by
      have h := Metric.mem_sphere.mp u₀.2; rwa [dist_zero_right] at h
    rw [sphereCollapse_of_norm_eq_one n _ hu0, hf_south]
  let g : C(ClosedBall (n + 1), GeomReal (pathEM n)) :=
    ⟨fun w => pathAddSk n L₀ (⟨e₀, hL₀⟩, g0 w),
      (pathAddSk n L₀).continuous.comp (continuous_const.prod_mk g0.continuous)⟩
  have hg_proj : ∀ w : ClosedBall (n + 1), geomRealMap (pathProj n) (g w) = f (sphereCollapse n w) := by
    intro w
    change geomRealMap (pathProj n) (pathAddFun n e₀ (g0 w)) = _
    rw [pathProj_pathAddFun_fiber n e₀ (g0 w) he₀_proj, hg0 w]
    rfl
  have hfib_mem : ∀ u : Sphere n,
      g (sphereToClosedBall n u) ∈ Set.range (geomRealMap (fiberIncl n)) := by
    intro u
    rw [mem_range_fiberIncl_iff, hg_proj]
    have hu : ‖(sphereToClosedBall n u).1‖ = 1 := by
      have h := Metric.mem_sphere.mp u.2; rwa [dist_zero_right] at h
    rw [sphereCollapse_of_norm_eq_one n _ hu, hf_south]
  let hFun : Sphere n → emSpace n := fun u => Classical.choose (hfib_mem u)
  have hh_spec : ∀ u : Sphere n,
      geomRealMap (fiberIncl n) (hFun u) = g (sphereToClosedBall n u) :=
    fun u => Classical.choose_spec (hfib_mem u)
  have hh_cont : Continuous hFun := by
    rw [(isClosedEmbedding_fiberIncl n).isInducing.continuous_iff]
    exact (g.continuous.comp (sphereToClosedBall n).continuous).congr fun u => (hh_spec u).symm
  have hh_u0 : hFun u₀ = emBasePt n := by
    apply (isClosedEmbedding_fiberIncl n).injective
    rw [hh_spec u₀]
    change pathAddFun n e₀ e₀ = geomRealMap (fiberIncl n) (emBasePt n)
    rw [pathAddFun_self]
    rfl
  exact ⟨g, ⟨hFun, hh_cont⟩, hg_proj, fun u => (hh_spec u).symm, hh_u0⟩

private lemma cylinder_lift_homotopy (n : ℕ)
    (f₁ f₂ : C(Sphere (n + 1), emSpace (n + 1)))
    (g₁ g₂ : C(ClosedBall (n + 1), GeomReal (pathEM n)))
    (h₁ h₂ : C(Sphere n, emSpace n))
    (hg₁_proj : ∀ w : ClosedBall (n + 1), geomRealMap (pathProj n) (g₁ w) = f₁ (sphereCollapse n w))
    (hg₂_proj : ∀ w : ClosedBall (n + 1), geomRealMap (pathProj n) (g₂ w) = f₂ (sphereCollapse n w))
    (hg₁_bdry : ∀ u : Sphere n, g₁ (sphereToClosedBall n u) = geomRealMap (fiberIncl n) (h₁ u))
    (hg₂_bdry : ∀ u : Sphere n, g₂ (sphereToClosedBall n u) = geomRealMap (fiberIncl n) (h₂ u))
    (hh : ContinuousMap.Homotopic h₁ h₂) :
    ContinuousMap.Homotopic f₁ f₂ := by
  haveI : CompactSpace (ClosedBall (n + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  obtain ⟨H⟩ := hh
  -- Step 1: Build the boundary map `Φ : ∂(I × D^{n+1}) → |pathEM n|` by pasting 3 closed pieces.
  let P := unitInterval × ClosedBall (n + 1)
  let S₀ : Set P := { p | p.1 = 0 }
  let S₁ : Set P := { p | p.1 = 1 }
  let Sside : Set P := { p | ‖p.2.1‖ = 1 }
  have hS₀_cl : IsClosed S₀ := isClosed_eq continuous_fst continuous_const
  have hS₁_cl : IsClosed S₁ := isClosed_eq continuous_fst continuous_const
  have hSside_cl : IsClosed Sside :=
    isClosed_eq (continuous_subtype_val.comp continuous_snd).norm continuous_const
  let φ₀ : C(S₀, GeomReal (pathEM n)) :=
    ⟨fun p => g₁ p.1.2, g₁.continuous.comp (continuous_snd.comp continuous_subtype_val)⟩
  let φ₁ : C(S₁, GeomReal (pathEM n)) :=
    ⟨fun p => g₂ p.1.2, g₂.continuous.comp (continuous_snd.comp continuous_subtype_val)⟩
  let φside : C(Sside, GeomReal (pathEM n)) :=
    ⟨fun p => geomRealMap (fiberIncl n)
        (H (p.1.1, ⟨p.1.2.1, by rw [Metric.mem_sphere, dist_zero_right]; exact p.2⟩)),
      (geomRealMap (fiberIncl n)).continuous.comp
        (H.continuous.comp
          ((continuous_fst.comp continuous_subtype_val).prod_mk
            (Continuous.subtype_mk
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
              (fun p => by rw [Metric.mem_sphere, dist_zero_right]; exact p.2))))⟩
  have hagree01 : ∀ p (h0 : p ∈ S₀) (h1 : p ∈ S₁), φ₀ ⟨p, h0⟩ = φ₁ ⟨p, h1⟩ := by
    intro p h0 h1
    have : (0 : unitInterval) = 1 := h0.symm.trans h1
    exact absurd (congrArg Subtype.val this) (by norm_num)
  obtain ⟨φ01, hφ01_0, hφ01_1⟩ := continuous_paste_closed hS₀_cl hS₁_cl φ₀ φ₁ hagree01
  have hagree01_side : ∀ p (h01 : p ∈ S₀ ∪ S₁) (hs : p ∈ Sside),
      φ01 ⟨p, h01⟩ = φside ⟨p, hs⟩ := by
    intro p h01 hs
    let u : Sphere n := ⟨p.2.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hs⟩
    have hu_eq : sphereToClosedBall n u = p.2 := Subtype.ext rfl
    rcases h01 with h0 | h1
    · rw [hφ01_0 p h0]
      change g₁ p.2 = geomRealMap (fiberIncl n) (H (p.1, u))
      have h0' : H (0, u) = h₁ u := H.map_zero_left u
      rw [← hu_eq, hg₁_bdry u, h0, h0']
    · rw [hφ01_1 p h1]
      change g₂ p.2 = geomRealMap (fiberIncl n) (H (p.1, u))
      have h1' : H (1, u) = h₂ u := H.map_one_left u
      rw [← hu_eq, hg₂_bdry u, h1, h1']
  obtain ⟨Φ, hΦ_01, hΦ_side⟩ :=
    continuous_paste_closed (hS₀_cl.union hS₁_cl) hSside_cl φ01 φside hagree01_side
  -- Step 2: Extend `Φ` from `∂(I × D^{n+1})` to `I × D^{n+1}` using `pathEM_contractible n`.
  let ρFun : P → ℝ := fun p => max |2 * (p.1 : ℝ) - 1| ‖p.2.1‖
  have hρ_cont : Continuous ρFun :=
    ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).abs.max
      (continuous_subtype_val.comp continuous_snd).norm
  have hρ_le_one : ∀ p : P, ρFun p ≤ 1 := by
    intro p
    refine max_le ?_ (closedBall_norm_le p.2)
    rw [abs_le]
    exact ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩
  let A : Set P := { p | ρFun p ≤ (1 : ℝ) / 2 }
  let B : Set P := { p | (1 : ℝ) / 2 ≤ ρFun p }
  have hA_cl : IsClosed A := isClosed_le hρ_cont continuous_const
  have hB_cl : IsClosed B := isClosed_le continuous_const hρ_cont
  have hAB_univ : A ∪ B = Set.univ := by
    ext p; simp only [A, B, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact le_total (ρFun p) (1 / 2)
  have hρ_pos : ∀ p : B, 0 < ρFun p.1 := fun p => lt_of_lt_of_le (by norm_num) p.2
  have hρ_ne : ∀ p : B, ρFun p.1 ≠ 0 := fun p => ne_of_gt (hρ_pos p)
  -- Radial projection `radProj : B → ∂(I × D^{n+1})`.
  have hrad_t_mem : ∀ p : B,
      (1 + (2 * (p.1.1 : ℝ) - 1) / ρFun p.1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    intro p
    have hpos := hρ_pos p
    have habs : |2 * (p.1.1 : ℝ) - 1| ≤ ρFun p.1 := le_max_left _ _
    have h1 : -ρFun p.1 ≤ 2 * (p.1.1 : ℝ) - 1 := (abs_le.mp habs).1
    have h2 : 2 * (p.1.1 : ℝ) - 1 ≤ ρFun p.1 := (abs_le.mp habs).2
    have hdiv1 : -1 ≤ (2 * (p.1.1 : ℝ) - 1) / ρFun p.1 := by
      rw [le_div_iff₀ hpos]; linarith
    have hdiv2 : (2 * (p.1.1 : ℝ) - 1) / ρFun p.1 ≤ 1 := by
      rw [div_le_iff₀ hpos]; linarith
    exact ⟨by linarith, by linarith⟩
  have hrad_w_mem : ∀ p : B,
      (ρFun p.1)⁻¹ • p.1.2.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    intro p
    have hpos := hρ_pos p
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos, mul_one]
    exact le_max_right _ _
  have hrad_bdry : ∀ p : B,
      ((⟨(1 + (2 * (p.1.1 : ℝ) - 1) / ρFun p.1) / 2, hrad_t_mem p⟩ : unitInterval),
       (⟨(ρFun p.1)⁻¹ • p.1.2.1, hrad_w_mem p⟩ : ClosedBall (n + 1))) ∈ (S₀ ∪ S₁) ∪ Sside := by
    intro p
    have hpos := hρ_pos p
    rcases max_choice |2 * (p.1.1 : ℝ) - 1| ‖p.1.2.1‖ with hmax | hmax
    · left
      rcases abs_cases (2 * (p.1.1 : ℝ) - 1) with ⟨hab, _⟩ | ⟨hab, _⟩
      · right
        apply Subtype.ext
        change (1 + (2 * (p.1.1 : ℝ) - 1) / ρFun p.1) / 2 = 1
        have hEq : ρFun p.1 = 2 * (p.1.1 : ℝ) - 1 := hmax.trans hab
        rw [hEq, div_self (ne_of_gt (hEq ▸ hpos))]; norm_num
      · left
        apply Subtype.ext
        change (1 + (2 * (p.1.1 : ℝ) - 1) / ρFun p.1) / 2 = 0
        have hEq : ρFun p.1 = -(2 * (p.1.1 : ℝ) - 1) := hmax.trans hab
        have hdiv : (2 * (p.1.1 : ℝ) - 1) / ρFun p.1 = -1 := by
          rw [div_eq_iff (ne_of_gt hpos)]; linarith
        rw [hdiv]; norm_num
    · right
      change ‖(ρFun p.1)⁻¹ • p.1.2.1‖ = 1
      have hEq : ρFun p.1 = ‖p.1.2.1‖ := hmax
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), hEq,
        inv_mul_cancel₀ (ne_of_gt (hEq ▸ hpos))]
  let radProj : C(B, ↥((S₀ ∪ S₁) ∪ Sside)) :=
    ⟨fun p => ⟨(⟨(1 + (2 * (p.1.1 : ℝ) - 1) / ρFun p.1) / 2, hrad_t_mem p⟩,
        ⟨(ρFun p.1)⁻¹ • p.1.2.1, hrad_w_mem p⟩), hrad_bdry p⟩,
      Continuous.subtype_mk
        ((Continuous.subtype_mk
          ((continuous_const.add
            (((continuous_const.mul
              (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).sub
              continuous_const).div (hρ_cont.comp continuous_subtype_val) hρ_ne)).div_const 2) _).prod_mk
          (Continuous.subtype_mk
            (((hρ_cont.comp continuous_subtype_val).inv₀ hρ_ne).smul
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))) _)) _⟩
  let sCone : C(B, unitInterval) :=
    ⟨fun p => ⟨2 - 2 * ρFun p.1,
      by linarith [hρ_le_one p.1],
      by have hp2 : (1 : ℝ) / 2 ≤ ρFun p.1 := p.2; linarith⟩,
      Continuous.subtype_mk
        (continuous_const.sub (continuous_const.mul (hρ_cont.comp continuous_subtype_val))) _⟩
  obtain ⟨Hc⟩ := pathEM_contractible n
  let ψA : C(A, GeomReal (pathEM n)) := ContinuousMap.const A (pathBasePt n)
  let ψB : C(B, GeomReal (pathEM n)) :=
    ⟨fun p => Hc (sCone p, Φ (radProj p)),
      Hc.continuous.comp (sCone.continuous.prod_mk (Φ.continuous.comp radProj.continuous))⟩
  have hagree_cone : ∀ p (hpA : p ∈ A) (hpB : p ∈ B), ψA ⟨p, hpA⟩ = ψB ⟨p, hpB⟩ := by
    intro p hpA hpB
    have hρ : ρFun p = (1 : ℝ) / 2 := le_antisymm hpA hpB
    have hs1 : sCone ⟨p, hpB⟩ = 1 := by
      apply Subtype.ext; change 2 - 2 * ρFun p = 1; rw [hρ]; norm_num
    change pathBasePt n = Hc (sCone ⟨p, hpB⟩, Φ (radProj ⟨p, hpB⟩))
    have hHc1 : Hc (1, Φ (radProj ⟨p, hpB⟩)) = pathBasePt n := Hc.map_one_left _
    rw [hs1, hHc1]
  obtain ⟨Ψp, hΨA, hΨB⟩ := continuous_paste_closed hA_cl hB_cl ψA ψB hagree_cone
  let Ψ : C(P, GeomReal (pathEM n)) :=
    ⟨fun p => Ψp ⟨p, hAB_univ.symm ▸ Set.mem_univ p⟩,
      Ψp.continuous.comp (Continuous.subtype_mk continuous_id _)⟩
  have hΨ_bdry : ∀ (p : P) (hp : p ∈ (S₀ ∪ S₁) ∪ Sside), Ψ p = Φ ⟨p, hp⟩ := by
    intro p hp
    have hρ1 : ρFun p = 1 := by
      refine le_antisymm (hρ_le_one p) ?_
      rcases hp with (h0 | h1) | hs
      · refine le_trans ?_ (le_max_left _ _)
        change (1 : ℝ) ≤ |2 * (p.1 : ℝ) - 1|
        rw [h0]; norm_num
      · refine le_trans ?_ (le_max_left _ _)
        change (1 : ℝ) ≤ |2 * (p.1 : ℝ) - 1|
        rw [h1]; norm_num
      · refine le_trans ?_ (le_max_right _ _)
        exact le_of_eq hs.symm
    have hpB : p ∈ B := by change (1 : ℝ) / 2 ≤ ρFun p; rw [hρ1]; norm_num
    have hEq : Ψ p = ψB ⟨p, hpB⟩ := hΨB p hpB
    rw [hEq]
    have hs0 : sCone ⟨p, hpB⟩ = 0 := by
      apply Subtype.ext; change 2 - 2 * ρFun p = 0; rw [hρ1]; norm_num
    have hrad_eq : radProj ⟨p, hpB⟩ = ⟨p, hp⟩ := by
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        change (1 + (2 * (p.1 : ℝ) - 1) / ρFun p) / 2 = (p.1 : ℝ)
        rw [hρ1]; ring
      · apply Subtype.ext
        change (ρFun p)⁻¹ • p.2.1 = p.2.1
        rw [hρ1, inv_one, one_smul]
    change Hc (sCone ⟨p, hpB⟩, Φ (radProj ⟨p, hpB⟩)) = Φ ⟨p, hp⟩
    have hHc0 : Hc (0, Φ ⟨p, hp⟩) = Φ ⟨p, hp⟩ := Hc.map_zero_left _
    rw [hs0, hrad_eq, hHc0]
  -- Step 3: Project `Ψ` by `pathProj n` and descend along `id_I × sphereCollapse n`.
  let projΨ : C(P, emSpace (n + 1)) := (geomRealMap (pathProj n)).comp Ψ
  have hprojΨ_side : ∀ (t : unitInterval) (w : ClosedBall (n + 1)), ‖w.1‖ = 1 →
      projΨ (t, w) = emBasePt (n + 1) := by
    intro t w hw
    have hmem : (t, w) ∈ (S₀ ∪ S₁) ∪ Sside := Or.inr hw
    change geomRealMap (pathProj n) (Ψ (t, w)) = emBasePt (n + 1)
    rw [hΨ_bdry (t, w) hmem, hΦ_side (t, w) hw]
    exact (mem_range_fiberIncl_iff n _).mp ⟨_, rfl⟩
  have hprojΨ_zero : ∀ w : ClosedBall (n + 1), projΨ (0, w) = f₁ (sphereCollapse n w) := by
    intro w
    have hmem : ((0 : unitInterval), w) ∈ (S₀ ∪ S₁) ∪ Sside := Or.inl (Or.inl rfl)
    change geomRealMap (pathProj n) (Ψ (0, w)) = f₁ (sphereCollapse n w)
    rw [hΨ_bdry (0, w) hmem, hΦ_01 (0, w) (Or.inl rfl), hφ01_0 (0, w) rfl]
    exact hg₁_proj w
  have hprojΨ_one : ∀ w : ClosedBall (n + 1), projΨ (1, w) = f₂ (sphereCollapse n w) := by
    intro w
    have hmem : ((1 : unitInterval), w) ∈ (S₀ ∪ S₁) ∪ Sside := Or.inl (Or.inr rfl)
    change geomRealMap (pathProj n) (Ψ (1, w)) = f₂ (sphereCollapse n w)
    rw [hΨ_bdry (1, w) hmem, hΦ_01 (1, w) (Or.inr rfl), hφ01_1 (1, w) rfl]
    exact hg₂_proj w
  let Hfun : unitInterval × Sphere (n + 1) → emSpace (n + 1) :=
    fun p => projΨ (p.1, Classical.choose (sphereCollapse_surjective n p.2))
  have hH_comp : ∀ (t : unitInterval) (w : ClosedBall (n + 1)),
      Hfun (t, sphereCollapse n w) = projΨ (t, w) := by
    intro t w
    have hspec := Classical.choose_spec (sphereCollapse_surjective n (sphereCollapse n w))
    rcases (sphereCollapse_eq_iff n _ w).mp hspec with heq | ⟨h1, h2⟩
    · exact congrArg (fun x => projΨ (t, x)) heq
    · dsimp only [Hfun]; rw [hprojΨ_side t _ h1, hprojΨ_side t w h2]
  have hquot_prod : Topology.IsQuotientMap
      (fun p : unitInterval × ClosedBall (n + 1) => (p.1, sphereCollapse n p.2)) := by
    have hq := isQuotientMap_prod_map_id (Z := unitInterval)
      (sphereCollapse n) (sphereCollapse n).continuous (sphereCollapse_surjective n)
    have hswap1 : Topology.IsQuotientMap
        (Prod.swap : unitInterval × ClosedBall (n + 1) → ClosedBall (n + 1) × unitInterval) :=
      (Homeomorph.prodComm unitInterval (ClosedBall (n + 1))).isQuotientMap
    have hswap2 : Topology.IsQuotientMap
        (Prod.swap : Sphere (n + 1) × unitInterval → unitInterval × Sphere (n + 1)) :=
      (Homeomorph.prodComm (Sphere (n + 1)) unitInterval).isQuotientMap
    exact hswap2.comp (hq.comp hswap1)
  have hH_cont : Continuous Hfun := by
    rw [hquot_prod.continuous_iff]
    exact projΨ.continuous.congr fun p => (hH_comp p.1 p.2).symm
  refine ⟨⟨⟨Hfun, hH_cont⟩, fun y => ?_, fun y => ?_⟩⟩
  · obtain ⟨w, rfl⟩ := sphereCollapse_surjective n y
    exact (hH_comp 0 w).trans (hprojΨ_zero w)
  · obtain ⟨w, rfl⟩ := sphereCollapse_surjective n y
    exact (hH_comp 1 w).trans (hprojΨ_one w)

/-! ### Part 4: Base case (`emSpace 0` has at most 2 points) and induction on `q ≥ 1` -/

private lemma emCocycle0_const_aux {d : ℕ} (c : EMCocycle 0 d)
    (α : SimplexCategory.mk 0 ⟶ SimplexCategory.mk d) :
    c.1 α = c.1 (SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩) := by
  let edge : SimplexCategory.mk 1 ⟶ SimplexCategory.mk d :=
    SimplexCategory.mkHom ⟨fun i => if i = 0 then 0 else α.toOrderHom 0, by
      intro i j hij; dsimp only
      by_cases hi : i = 0
      · rw [if_pos hi]; exact Fin.zero_le _
      · have hj : j ≠ 0 := fun h0 => hi (Fin.le_zero_iff.mp (h0 ▸ hij))
        rw [if_neg hi, if_neg hj]⟩
  have hcoc := c.2.2 edge
  rw [Fin.sum_univ_two] at hcoc
  have hd0 : SimplexCategory.δ 0 ≫ edge = α := by
    apply SimplexCategory.Hom.ext; ext i; have := Fin.eq_zero i; subst this; rfl
  have hd1 : SimplexCategory.δ 1 ≫ edge =
      SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩ := by
    apply SimplexCategory.Hom.ext; ext i; have := Fin.eq_zero i; subst this; rfl
  rw [hd0, hd1] at hcoc
  have h2 := congrArg (fun z : ZMod 2 => c.1 α + z) hcoc
  simpa [← add_assoc, CharTwo.add_self_eq_zero] using h2.symm

private lemma emSpaceZeroEval_injective : Function.Injective emSpaceZeroEval := by
  intro y₁ y₂
  refine Quot.inductionOn y₁ fun p₁ => Quot.inductionOn y₂ fun p₂ h => ?_
  let const0 : ∀ d, SimplexCategory.mk d ⟶ SimplexCategory.mk 0 := fun d =>
    SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩
  let mk0 : ZMod 2 → EMCocycle 0 0 := fun z =>
    ⟨fun _ => z,
     fun _ hni => False.elim (hni (fun a b _ => (Fin.eq_zero a).trans (Fin.eq_zero b).symm)),
     fun _ => by rw [Fin.sum_univ_two]; exact CharTwo.add_self_eq_zero z⟩
  have hred : ∀ p : (Σ k : (Σ n : ℕ, (emSimpSet 0).obj n), StdSimplex k.1),
      Quot.mk (GeomRealRel (emSimpSet 0)) p =
      Quot.mk (GeomRealRel (emSimpSet 0)) ⟨⟨0, mk0 (p.1.2.1 (SimplexCategory.mkHom
        ⟨fun _ => 0, fun _ _ _ => le_refl _⟩))⟩, stdSimplex0Pt⟩ := by
    intro p
    have hc : p.1.2 = (emSimpSet 0).map (const0 p.1.1) (mk0 (p.1.2.1 (SimplexCategory.mkHom
        ⟨fun _ => 0, fun _ _ _ => le_refl _⟩))) :=
      Subtype.ext (funext fun α => emCocycle0_const_aux p.1.2 α)
    have ht : SimplexCategory.toTop.map (const0 p.1.1) p.2 = stdSimplex0Pt := by
      apply Subtype.ext; funext i; have := Fin.eq_zero i; subst this
      have hsum : ∑ j : Fin 1, ((SimplexCategory.toTop.map (const0 p.1.1) p.2).1 j) = 1 :=
        (SimplexCategory.toTop.map (const0 p.1.1) p.2).2
      rw [Fin.sum_univ_one] at hsum; exact hsum
    conv_lhs => rw [show p = ⟨⟨p.1.1, p.1.2⟩, p.2⟩ from rfl, hc]
    exact (Quot.sound (GeomRealRel.glue (const0 p.1.1) _ p.2)).trans (by rw [ht])
  rw [hred p₁, hred p₂]
  have hz : p₁.1.2.1 (SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩) =
      p₂.1.2.1 (SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩) := by
    change decide (_ = (1 : ZMod 2)) = decide (_ = (1 : ZMod 2)) at h
    generalize p₁.1.2.1 (SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩) = z₁ at h ⊢
    generalize p₂.1.2.1 (SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_refl _⟩) = z₂ at h ⊢
    fin_cases z₁ <;> fin_cases z₂ <;> simp_all
  rw [hz]

private lemma sphere0_eq_pos_or_neg (u : Sphere 0) :
    u = ⟨EuclideanSpace.single (0 : Fin 1) 1, by simp⟩ ∨
    u = ⟨EuclideanSpace.single (0 : Fin 1) (-1), by simp⟩ := by
  have hu : ‖u.1‖ = 1 := by
    have h := Metric.mem_sphere.mp u.2; rwa [dist_zero_right] at h
  have hsq : (u.1 0) ^ 2 = 1 := by
    have h : ‖u.1‖ ^ 2 = 1 := by rw [hu, one_pow]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at h
    exact h
  rcases sq_eq_one_iff.mp hsq with hpos | hneg
  · left; apply Subtype.ext; ext i; fin_cases i; simpa using hpos
  · right; apply Subtype.ext; ext i; fin_cases i; simpa using hneg

private lemma emSpace_at_most_two_homotopy_classes :
    ∀ (q : ℕ), 1 ≤ q →
      ∀ f₁ f₂ f₃ : C(Sphere q, emSpace q),
        ContinuousMap.Homotopic f₁ f₂ ∨
        ContinuousMap.Homotopic f₁ f₃ ∨
        ContinuousMap.Homotopic f₂ f₃ := by
  intro q hq
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨n, rfl⟩
  induction n with
  | zero =>
    intro f₁ f₂ f₃
    obtain ⟨f₁', hf₁, hb₁⟩ := based_deform 0 f₁
    obtain ⟨f₂', hf₂, hb₂⟩ := based_deform 0 f₂
    obtain ⟨f₃', hf₃, hb₃⟩ := based_deform 0 f₃
    obtain ⟨g₁, h₁, hp₁, hbd₁, hu₁⟩ := lift_based_map 0 f₁' hb₁
    obtain ⟨g₂, h₂, hp₂, hbd₂, hu₂⟩ := lift_based_map 0 f₂' hb₂
    obtain ⟨g₃, h₃, hp₃, hbd₃, hu₃⟩ := lift_based_map 0 f₃' hb₃
    let uNeg : Sphere 0 := ⟨EuclideanSpace.single (0 : Fin 1) (-1), by simp⟩
    have hEq_of_eval : ∀ {a b : C(Sphere 0, emSpace 0)},
        a ⟨EuclideanSpace.single (0 : Fin 1) 1, by simp⟩ = emBasePt 0 →
        b ⟨EuclideanSpace.single (0 : Fin 1) 1, by simp⟩ = emBasePt 0 →
        emSpaceZeroEval (a uNeg) = emSpaceZeroEval (b uNeg) →
        ContinuousMap.Homotopic a b := by
      intro a b ha hb hev
      have heq : a = b := by
        ext u
        rcases sphere0_eq_pos_or_neg u with rfl | rfl
        · exact ha.trans hb.symm
        · exact emSpaceZeroEval_injective hev
      exact heq ▸ ContinuousMap.Homotopic.refl _
    have hpigeon :
        emSpaceZeroEval (h₁ uNeg) = emSpaceZeroEval (h₂ uNeg) ∨
        emSpaceZeroEval (h₁ uNeg) = emSpaceZeroEval (h₃ uNeg) ∨
        emSpaceZeroEval (h₂ uNeg) = emSpaceZeroEval (h₃ uNeg) := by
      cases emSpaceZeroEval (h₁ uNeg) <;>
        cases emSpaceZeroEval (h₂ uNeg) <;>
        cases emSpaceZeroEval (h₃ uNeg) <;> simp
    rcases hpigeon with h12 | h13 | h23
    · left
      exact hf₁.trans ((cylinder_lift_homotopy 0 f₁' f₂' g₁ g₂ h₁ h₂ hp₁ hp₂ hbd₁ hbd₂
        (hEq_of_eval hu₁ hu₂ h12)).trans hf₂.symm)
    · right; left
      exact hf₁.trans ((cylinder_lift_homotopy 0 f₁' f₃' g₁ g₃ h₁ h₃ hp₁ hp₃ hbd₁ hbd₃
        (hEq_of_eval hu₁ hu₃ h13)).trans hf₃.symm)
    · right; right
      exact hf₂.trans ((cylinder_lift_homotopy 0 f₂' f₃' g₂ g₃ h₂ h₃ hp₂ hp₃ hbd₂ hbd₃
        (hEq_of_eval hu₂ hu₃ h23)).trans hf₃.symm)
  | succ m ih =>
    intro f₁ f₂ f₃
    obtain ⟨f₁', hf₁, hb₁⟩ := based_deform (m + 1) f₁
    obtain ⟨f₂', hf₂, hb₂⟩ := based_deform (m + 1) f₂
    obtain ⟨f₃', hf₃, hb₃⟩ := based_deform (m + 1) f₃
    obtain ⟨g₁, h₁, hp₁, hbd₁, _⟩ := lift_based_map (m + 1) f₁' hb₁
    obtain ⟨g₂, h₂, hp₂, hbd₂, _⟩ := lift_based_map (m + 1) f₂' hb₂
    obtain ⟨g₃, h₃, hp₃, hbd₃, _⟩ := lift_based_map (m + 1) f₃' hb₃
    rcases ih (Nat.succ_pos m) h₁ h₂ h₃ with h12 | h13 | h23
    · left
      exact hf₁.trans ((cylinder_lift_homotopy (m + 1) f₁' f₂' g₁ g₂ h₁ h₂ hp₁ hp₂ hbd₁ hbd₂
        h12).trans hf₂.symm)
    · right; left
      exact hf₁.trans ((cylinder_lift_homotopy (m + 1) f₁' f₃' g₁ g₃ h₁ h₃ hp₁ hp₃ hbd₁ hbd₃
        h13).trans hf₃.symm)
    · right; right
      exact hf₂.trans ((cylinder_lift_homotopy (m + 1) f₂' f₃' g₂ g₃ h₂ h₃ hp₂ hp₃ hbd₂ hbd₃
        h23).trans hf₃.symm)

/-! ### Part 5: Main Theorem `sphereNullhomotopicInEM` -/

theorem sphereNullhomotopicInEM : SphereNullhomotopicInEM := by
  intro q hq ι_q hι f hf
  let cMap : C(Sphere q, emSpace q) := ContinuousMap.const (Sphere q) (emBasepoint q)
  let uMap : C(Sphere q, emSpace q) :=
    HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emFundSphereMap q hq
  have hu_ne : cohomologyMap uMap q ι_q ≠ 0 :=
    emFundSphereMap_cohomologyMap_ne_zero q hq ι_q hι
  have hc_eq : cohomologyMap cMap q ι_q = 0 :=
    cohomologyMap_const_eq_zero (emBasepoint q) q hq ι_q
  rcases emSpace_at_most_two_homotopy_classes q hq cMap uMap f with hcu | hcf | huf
  · exfalso
    obtain ⟨H⟩ := hcu
    have heq := congrArg (fun φ => φ ι_q)
      (HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance H q)
    exact hu_ne (heq.symm.trans hc_eq)
  · exact hcf.symm
  · exfalso
    obtain ⟨H⟩ := huf
    have heq := congrArg (fun φ => φ ι_q)
      (HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance H q)
    exact hu_ne (heq.trans hf)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullPin.Basic
