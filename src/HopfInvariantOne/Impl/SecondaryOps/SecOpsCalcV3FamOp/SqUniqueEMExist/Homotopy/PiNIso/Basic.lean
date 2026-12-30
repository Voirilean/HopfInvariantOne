import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.CellApprox.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.DegModTwo.Basic

/-!
# Reduction of `M10M_SQFAM_EM_HOM_PIN`

Assembles `EMSpacePiNIsoStatement` from its two independent flat `PROOF` child cards:
1. `M10M_SQFAM_EM_HOM_PIN_CELL`: `EMSpacePiNCellApproxStatement`
2. `M10M_SQFAM_EM_HOM_PIN_DEG`: `EMSpacePiNDegModTwoStatement`

The two child cards yield the homotopy dichotomy: every `f : C(Sphere n, emSpace n)` is homotopic
to either `const (emBasepoint n)` or `emFundSphereMap n hn`. Using `H^n(PUnit; ℤ₂) = 0` for `n ≥ 1`,
`cohomologyMap (const (emBasepoint n)) n ι = 0`, whereas direct cochain evaluation on
`stdSimplexToSphere n` shows `cohomologyMap (emFundSphereMap n hn) n ι ≠ 0`. By homotopy
invariance, equal cohomology pullbacks force `f` and `g` into the same homotopy class.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMHomSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho

/-- Every map `f : S^n → |emSimpSet n|` (`n ≥ 1`) is homotopic to either the constant basepoint map
or `emFundSphereMap n hn`. -/
private theorem emSpacePiN_dichotomy (n : ℕ) (hn : 1 ≤ n) (f : C(Sphere n, emSpace n)) :
    ContinuousMap.Homotopic f (ContinuousMap.const (Sphere n) (emBasepoint n)) ∨
      ContinuousMap.Homotopic f (emFundSphereMap n hn) := by
  rcases HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.CellApprox.Basic.emSpacePiNCellApprox
      n hn f with ⟨φ, hφ⟩
  rcases HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.DegModTwo.Basic.emSpacePiNDegModTwo
      n hn φ with h0 | h1
  · exact Or.inl (hφ.trans h0)
  · exact Or.inr (hφ.trans h1)

/-- A constant map induces the zero homomorphism on `H^n(-; ℤ₂)` for `n ≥ 1`. -/
private theorem cohomologyMap_const_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y₀ : Y) (n : ℕ) (hn : 1 ≤ n) (x : SingCohomology Y n) :
    cohomologyMap (ContinuousMap.const X y₀) n x = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  let p : C(X, PUnit.{1}) := ContinuousMap.const X PUnit.unit
  let q : C(PUnit.{1}, Y) := ContinuousMap.const PUnit.{1} y₀
  have hfac : ContinuousMap.const X y₀ = q.comp p := by ext t; rfl
  rw [hfac, cohomologyMap_comp, LinearMap.comp_apply]
  haveI := subsingleton_singCohomology_punit_succ k
  rw [Subsingleton.elim (cohomologyMap q (k + 1) x) 0, map_zero]

/-- The fundamental sphere map `emFundSphereMap n hn` pulls back any fundamental cohomology class
`ι` (`geomRealUnitCohom (emSimpSet n) n ι = emFundSimpClass n`) to a nonzero class in
`H^n(S^n; ℤ₂)`. -/
private theorem cohomologyMap_emFundSphereMap_ne_zero (n : ℕ) (hn : 1 ≤ n)
    (ι : SingCohomology (emSpace n) n)
    (hι : geomRealUnitCohom (emSimpSet n) n ι = emFundSimpClass n) :
    cohomologyMap (emFundSphereMap n hn) n ι ≠ 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  refine Submodule.Quotient.induction_on _ ι (fun c => ?_) hι
  intro hι hzero
  -- From `geomRealUnitCohom ... [c] = [emFundSimpCocycle (k+1)]`, extract a simplicial `k`-cochain `β`.
  have hsub : Submodule.Quotient.mk
      (p := LinearMap.range (simpCoboundaryToKer (emSimpSet (k + 1)) k))
      (⟨simpCochainPullback (geomRealUnit (emSimpSet (k + 1))) (k + 1) c.1, by
        change simpCoboundary (emSimpSet (k + 1)) (k + 1)
          (simpCochainPullback (geomRealUnit (emSimpSet (k + 1))) (k + 1) c.1) = 0
        rw [simpCoboundary_pullback]
        have hc : simpCoboundary (singSimpSet (emSpace (k + 1))) (k + 1) c.1 = 0 := c.2
        rw [hc, map_zero]⟩ : LinearMap.ker (simpCoboundary (emSimpSet (k + 1)) (k + 1))) =
      Submodule.Quotient.mk
        (p := LinearMap.range (simpCoboundaryToKer (emSimpSet (k + 1)) k))
        (emFundSimpCocycle (k + 1)) := hι
  rw [Submodule.Quotient.eq] at hsub
  rcases hsub with ⟨β, hβ⟩
  have hβ_one : c.1 ((geomRealUnit (emSimpSet (k + 1))).toFun (k + 1) (oneEMSimplex (k + 1))) -
      (1 : ZMod 2) =
      ∑ i : Fin (k + 2), β ((emSimpSet (k + 1)).map (SimplexCategory.δ i) (oneEMSimplex (k + 1))) := by
    have hval := congrFun (congrArg Subtype.val hβ) (oneEMSimplex (k + 1))
    change simpCoboundary (emSimpSet (k + 1)) k β (oneEMSimplex (k + 1)) =
      c.1 ((geomRealUnit (emSimpSet (k + 1))).toFun (k + 1) (oneEMSimplex (k + 1))) -
      (oneEMSimplex (k + 1)).1 (𝟙 (SimplexCategory.mk (k + 1))) at hval
    rw [oneEMSimplex_id] at hval
    exact hval.symm
  have hβ_zero : c.1 ((geomRealUnit (emSimpSet (k + 1))).toFun (k + 1) (zeroEMCocycle (k + 1) (k + 1))) =
      ∑ i : Fin (k + 2), β (zeroEMCocycle (k + 1) k) := by
    have hval := congrFun (congrArg Subtype.val hβ) (zeroEMCocycle (k + 1) (k + 1))
    change simpCoboundary (emSimpSet (k + 1)) k β (zeroEMCocycle (k + 1) (k + 1)) =
      c.1 ((geomRealUnit (emSimpSet (k + 1))).toFun (k + 1) (zeroEMCocycle (k + 1) (k + 1))) -
      (zeroEMCocycle (k + 1) (k + 1)).1 (𝟙 (SimplexCategory.mk (k + 1))) at hval
    have h0 : (zeroEMCocycle (k + 1) (k + 1)).1 (𝟙 (SimplexCategory.mk (k + 1))) = 0 := rfl
    rw [h0, sub_zero] at hval
    have hface0 : ∀ i : Fin (k + 2),
        (emSimpSet (k + 1)).map (SimplexCategory.δ i) (zeroEMCocycle (k + 1) (k + 1)) =
          zeroEMCocycle (k + 1) k := fun _ => Subtype.ext (funext fun _ => rfl)
    simpa only [simpCoboundary, LinearMap.coe_mk, AddHom.coe_mk, hface0] using hval.symm
  have hβ_one' : c.1 ((geomRealUnit (emSimpSet (k + 1))).toFun (k + 1) (oneEMSimplex (k + 1))) -
      (1 : ZMod 2) =
      ∑ i : Fin (k + 2), β (zeroEMCocycle (k + 1) k) := by
    rw [hβ_one]
    exact Finset.sum_congr rfl fun i _ => by rw [oneEMSimplex_face_eq_zero k i]
  have hdiff_c : c.1 ((geomRealUnit (emSimpSet (k + 1))).toFun (k + 1) (oneEMSimplex (k + 1))) -
      c.1 ((geomRealUnit (emSimpSet (k + 1))).toFun (k + 1) (zeroEMCocycle (k + 1) (k + 1))) =
      (1 : ZMod 2) := by
    rw [hβ_zero, ← hβ_one']
    ring
  -- Now use `hzero : cohomologyMap (emFundSphereMap (k+1) hn) (k+1) [c] = 0` to extract a singular `k`-cochain `γ`.
  have hzero' : Submodule.Quotient.mk
      (p := LinearMap.range (coboundaryToKer (Sphere (k + 1)) k))
      (⟨cochainPullback (emFundSphereMap (k + 1) hn) (k + 1) c.1, by
        change coboundary (Sphere (k + 1)) (k + 1)
          (cochainPullback (emFundSphereMap (k + 1) hn) (k + 1) c.1) = 0
        rw [coboundary_pullback, c.2, map_zero]⟩ :
        LinearMap.ker (coboundary (Sphere (k + 1)) (k + 1))) = 0 := hzero
  rw [Submodule.Quotient.mk_eq_zero] at hzero'
  rcases hzero' with ⟨γ, hγ⟩
  let σ₁ : SingSimplex (Sphere (k + 1)) (k + 1) := stdSimplexToSphere (k + 1)
  let σ₀ : SingSimplex (Sphere (k + 1)) (k + 1) :=
    ContinuousMap.const (StdSimplex (k + 1)) (sphereSouth (k + 1))
  have hface_eq : ∀ i : Fin (k + 2),
      σ₁.comp (faceMap i) = ContinuousMap.const (StdSimplex k) (sphereSouth (k + 1)) := by
    intro i
    apply ContinuousMap.ext
    intro s
    exact stdSimplexToSphere_boundary (k + 1) (faceMap i s) (faceMap_mem_boundary i s)
  have hface_eq0 : ∀ i : Fin (k + 2),
      σ₀.comp (faceMap i) = ContinuousMap.const (StdSimplex k) (sphereSouth (k + 1)) :=
    fun _ => ContinuousMap.ext fun _ => rfl
  have hγ1 : c.1 ((emFundSphereMap (k + 1) hn).comp σ₁) =
      ∑ _i : Fin (k + 2), γ (ContinuousMap.const (StdSimplex k) (sphereSouth (k + 1))) := by
    have hval := congrFun (congrArg Subtype.val hγ) σ₁
    change ∑ i : Fin (k + 2), γ (σ₁.comp (faceMap i)) =
      c.1 ((emFundSphereMap (k + 1) hn).comp σ₁) at hval
    simp_rw [hface_eq] at hval
    exact hval.symm
  have hγ0 : c.1 ((emFundSphereMap (k + 1) hn).comp σ₀) =
      ∑ _i : Fin (k + 2), γ (ContinuousMap.const (StdSimplex k) (sphereSouth (k + 1))) := by
    have hval := congrFun (congrArg Subtype.val hγ) σ₀
    change ∑ i : Fin (k + 2), γ (σ₀.comp (faceMap i)) =
      c.1 ((emFundSphereMap (k + 1) hn).comp σ₀) at hval
    simp_rw [hface_eq0] at hval
    exact hval.symm
  have hcomp1 : (emFundSphereMap (k + 1) hn).comp σ₁ =
      emSimplexMap (oneEMSimplex (k + 1)) :=
    emFundSphereMap_comp_stdSimplexToSphere (k + 1) hn
  have hcomp0 : (emFundSphereMap (k + 1) hn).comp σ₀ =
      emSimplexMap (zeroEMCocycle (k + 1) (k + 1)) := by
    apply ContinuousMap.ext
    intro t
    have hbd : stdSimplexVertex0 (k + 1) ∈ stdSimplexBoundary (k + 1) := by
      refine ⟨Fin.last (k + 1), ?_⟩
      simp [stdSimplexVertex0, Fin.ext_iff]
    have hsouth : emFundSphereMap (k + 1) hn (sphereSouth (k + 1)) = emBasepoint (k + 1) := by
      rw [← stdSimplexToSphere_boundary (k + 1) (stdSimplexVertex0 (k + 1)) hbd]
      have hcomp := congrArg (fun σ : SingSimplex (emSpace (k + 1)) (k + 1) =>
        σ (stdSimplexVertex0 (k + 1))) (emFundSphereMap_comp_stdSimplexToSphere (k + 1) hn)
      change emFundSphereMap (k + 1) hn (stdSimplexToSphere (k + 1) (stdSimplexVertex0 (k + 1))) =
        emSimplexMap (oneEMSimplex (k + 1)) (stdSimplexVertex0 (k + 1)) at hcomp
      rw [hcomp, geomRealUnit_oneEMSimplex_boundary (k + 1) hn _ hbd]
    change emFundSphereMap (k + 1) hn (sphereSouth (k + 1)) = emSimplexMap (zeroEMCocycle (k + 1) (k + 1)) t
    rw [hsouth, geomRealUnit_zeroEMCocycle (k + 1) (k + 1) t]
  rw [hcomp1] at hγ1
  rw [hcomp0] at hγ0
  have heq : c.1 ((geomRealUnit (emSimpSet (k + 1))).toFun (k + 1) (oneEMSimplex (k + 1))) =
      c.1 ((geomRealUnit (emSimpSet (k + 1))).toFun (k + 1) (zeroEMCocycle (k + 1) (k + 1))) :=
    hγ1.trans hγ0.symm
  rw [heq, sub_self] at hdiff_c
  exact zero_ne_one hdiff_c

/-- Main theorem for `M10M_SQFAM_EM_HOM_PIN`: maps `Sphere n → emSpace n` with equal pullback of
the fundamental class are homotopic. -/
theorem emSpacePiNIso : EMSpacePiNIsoStatement := by
  intro n hn ι hι f g hfg
  have hconst : cohomologyMap (ContinuousMap.const (Sphere n) (emBasepoint n)) n ι = 0 :=
    cohomologyMap_const_eq_zero (emBasepoint n) n hn ι
  have hfund : cohomologyMap (emFundSphereMap n hn) n ι ≠ 0 :=
    cohomologyMap_emFundSphereMap_ne_zero n hn ι hι
  rcases emSpacePiN_dichotomy n hn f with hf | hf <;>
  rcases emSpacePiN_dichotomy n hn g with hg | hg
  · exact hf.trans hg.symm
  · exfalso
    rcases hf with ⟨Hf⟩
    rcases hg with ⟨Hg⟩
    have hf0 : cohomologyMap f n ι = 0 := by
      rw [HopfInvariantOne.Impl.Cohomology.Main.homotopy_invariance Hf n, hconst]
    have hg1 : cohomologyMap g n ι = cohomologyMap (emFundSphereMap n hn) n ι := by
      rw [HopfInvariantOne.Impl.Cohomology.Main.homotopy_invariance Hg n]
    exact hfund (hg1.symm.trans (hfg.symm.trans hf0))
  · exfalso
    rcases hf with ⟨Hf⟩
    rcases hg with ⟨Hg⟩
    have hf1 : cohomologyMap f n ι = cohomologyMap (emFundSphereMap n hn) n ι := by
      rw [HopfInvariantOne.Impl.Cohomology.Main.homotopy_invariance Hf n]
    have hg0 : cohomologyMap g n ι = 0 := by
      rw [HopfInvariantOne.Impl.Cohomology.Main.homotopy_invariance Hg n, hconst]
    exact hfund (hf1.symm.trans (hfg.trans hg0))
  · exact hf.trans hg.symm

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.Basic
