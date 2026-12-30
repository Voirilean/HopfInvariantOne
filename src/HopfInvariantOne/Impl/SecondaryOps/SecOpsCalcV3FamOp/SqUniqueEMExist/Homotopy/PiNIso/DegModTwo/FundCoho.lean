import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.Toolkit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic

/-!
# Fundamental Sphere Map Non-Nullhomotopy in `emSpace n`

Shows that for every `n ≥ 1`, `emFundSphereMap n hn : C(Sphere n, emSpace n)` is not homotopic
to the constant map `ContinuousMap.const (Sphere n) (emBasepoint n)` by evaluating the
fundamental cohomology class `ι_n ∈ H^n(emSpace n; ℤ₂)` obtained from `geomRealCohomIso`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.DegModTwo

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit

private lemma faceMap_mem_stdSimplexBoundary {k : ℕ} (i : Fin (k + 2)) (s : StdSimplex k) :
    faceMap i s ∈ stdSimplexBoundary (k + 1) := by
  refine ⟨i, ?_⟩
  change (SimplexCategory.toTopMap (SimplexCategory.δ i) s).1 i = 0
  simp only [SimplexCategory.toTopMap, Finset.sum_filter]
  apply Finset.sum_eq_zero
  intro j _
  rw [if_neg]
  exact Fin.succAbove_ne i j

private lemma emFundSphereMap_south (k : ℕ) :
    emFundSphereMap (k + 1) (Nat.succ_pos k) (sphereSouth (k + 1)) = emBasepoint (k + 1) := by
  let t0 : StdSimplex (k + 1) := faceMap (0 : Fin (k + 2)) (stdSimplexVertex0 k)
  have ht0 : t0 ∈ stdSimplexBoundary (k + 1) := faceMap_mem_stdSimplexBoundary 0 _
  have hs : stdSimplexToSphere (k + 1) t0 = sphereSouth (k + 1) :=
    stdSimplexToSphere_boundary (k + 1) t0 ht0
  rw [← hs]
  have hcomp := congrArg (fun g : C(StdSimplex (k + 1), emSpace (k + 1)) => g t0)
    (emFundSphereMap_comp_stdSimplexToSphere (k + 1) (Nat.succ_pos k))
  exact hcomp.trans (geomRealUnit_oneEMSimplex_boundary (k + 1) (Nat.succ_pos k) t0 ht0)

private lemma emFundSphereMap_cohomologyMap_ne_zero (q : ℕ) (hq : 1 ≤ q)
    (ι_q : SingCohomology (emSpace q) q)
    (hι : geomRealUnitCohom (emSimpSet q) q ι_q = emFundSimpClass q) :
    cohomologyMap (emFundSphereMap q hq) q ι_q ≠ 0 := by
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
      c.1 (emSimplexMap x) - (emFundSimpCocycle (k + 1)).1 x =
      simpCoboundary (emSimpSet (k + 1)) k β x := by
    intro x
    exact (congrFun (congrArg Subtype.val hβ) x).symm
  have hfaces_eq :
      simpCoboundary (emSimpSet (k + 1)) k β (oneEMSimplex (k + 1)) =
      simpCoboundary (emSimpSet (k + 1)) k β (zeroEMCocycle (k + 1) (k + 1)) := by
    change ∑ i : Fin (k + 2),
        β ((emSimpSet (k + 1)).map (SimplexCategory.δ i) (oneEMSimplex (k + 1))) =
      ∑ i : Fin (k + 2),
        β ((emSimpSet (k + 1)).map (SimplexCategory.δ i) (zeroEMCocycle (k + 1) (k + 1)))
    refine Finset.sum_congr rfl fun i _ => congrArg β ?_
    rw [oneEMSimplex_face_eq_zero k i]
    rfl
  have hone_val : (emFundSimpCocycle (k + 1)).1 (oneEMSimplex (k + 1)) = 1 := by
    simp [emFundSimpCocycle, oneEMSimplex]
  have hzero_val : (emFundSimpCocycle (k + 1)).1 (zeroEMCocycle (k + 1) (k + 1)) = 0 := rfl
  have hc_diff_one :
      c.1 (emSimplexMap (oneEMSimplex (k + 1))) -
      c.1 (emSimplexMap (zeroEMCocycle (k + 1) (k + 1))) = 1 := by
    have h1 := hβ_eval (oneEMSimplex (k + 1))
    have h0 := hβ_eval (zeroEMCocycle (k + 1) (k + 1))
    rw [hone_val] at h1
    rw [hzero_val, sub_zero] at h0
    have heq := h1.trans (hfaces_eq.trans h0.symm)
    exact sub_eq_of_eq_add' (by rw [← heq]; ring)
  have hsing_cob : (⟨cochainPullback (emFundSphereMap (k + 1) hq) (k + 1) c.1, by
      change coboundary (Sphere (k + 1)) (k + 1)
        (cochainPullback (emFundSphereMap (k + 1) hq) (k + 1) c.1) = 0
      rw [coboundary_pullback, c.2, map_zero]⟩ :
      LinearMap.ker (coboundary (Sphere (k + 1)) (k + 1))) ∈
      LinearMap.range (coboundaryToKer (Sphere (k + 1)) k) :=
    (Submodule.Quotient.mk_eq_zero _).mp hzero
  rcases hsing_cob with ⟨b, hb⟩
  have hb_eval : ∀ σ : SingSimplex (Sphere (k + 1)) (k + 1),
      c.1 ((emFundSphereMap (k + 1) hq).comp σ) = coboundary (Sphere (k + 1)) k b σ := by
    intro σ
    exact (congrFun (congrArg Subtype.val hb) σ).symm
  let σ₁ : SingSimplex (Sphere (k + 1)) (k + 1) := stdSimplexToSphere (k + 1)
  let σ₀ : SingSimplex (Sphere (k + 1)) (k + 1) :=
    ContinuousMap.const (StdSimplex (k + 1)) (sphereSouth (k + 1))
  have hσ₁ : (emFundSphereMap (k + 1) hq).comp σ₁ = emSimplexMap (oneEMSimplex (k + 1)) :=
    emFundSphereMap_comp_stdSimplexToSphere (k + 1) hq
  have hσ₀ : (emFundSphereMap (k + 1) hq).comp σ₀ =
      emSimplexMap (zeroEMCocycle (k + 1) (k + 1)) := by
    ext t
    change emFundSphereMap (k + 1) hq (sphereSouth (k + 1)) =
      emSimplexMap (zeroEMCocycle (k + 1) (k + 1)) t
    rw [emFundSphereMap_south k, geomRealUnit_zeroEMCocycle]
  have hsing_faces :
      coboundary (Sphere (k + 1)) k b σ₁ = coboundary (Sphere (k + 1)) k b σ₀ := by
    change ∑ i : Fin (k + 2), b (σ₁.comp (faceMap i)) = ∑ i : Fin (k + 2), b (σ₀.comp (faceMap i))
    refine Finset.sum_congr rfl fun i _ => congrArg b ?_
    apply ContinuousMap.ext
    intro s
    exact stdSimplexToSphere_boundary (k + 1) (faceMap i s) (faceMap_mem_stdSimplexBoundary i s)
  have h01 : (1 : ZMod 2) = 0 := by
    calc (1 : ZMod 2)
        = c.1 (emSimplexMap (oneEMSimplex (k + 1))) -
          c.1 (emSimplexMap (zeroEMCocycle (k + 1) (k + 1))) := hc_diff_one.symm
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

lemma const_not_homotopic_emFundSphereMap (n : ℕ) (hn : 1 ≤ n) :
    ¬ ContinuousMap.Homotopic
      (ContinuousMap.const (Sphere n) (emBasepoint n))
      (emFundSphereMap n hn) := by
  intro hcu
  obtain ⟨ι_n, hι⟩ :=
    (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
      (emSimpSet n) n).2 (emFundSimpClass n)
  have hu_ne : cohomologyMap (emFundSphereMap n hn) n ι_n ≠ 0 :=
    emFundSphereMap_cohomologyMap_ne_zero n hn ι_n hι
  have hc_eq : cohomologyMap (ContinuousMap.const (Sphere n) (emBasepoint n)) n ι_n = 0 :=
    cohomologyMap_const_eq_zero (emBasepoint n) n hn ι_n
  obtain ⟨H⟩ := hcu
  have heq := congrArg (fun ψ => ψ ι_n)
    (HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance H n)
  exact hu_ne (heq.symm.trans hc_eq)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.DegModTwo
