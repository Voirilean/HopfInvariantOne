import HopfInvariantOne.Specs.SecOpsCosetCartanLiftObsSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.CellApprox.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.DegModTwo.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.PrismOp
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.FundPrism

/-!
# Killing the `q`-Dimensional Obstruction Cocycle (`KillDimQCocycleWitness`)

Constructs the `(q - 1)`-cell self-homotopy family `g` witnessing `KillDimQCocycleWitness`:
using a normalized singular cocycle representative `c'` of `ι_q` (vanishing on the constant
basepoint simplex and evaluating to `1` on `oneEMSimplex q`), we solve `δ_simp b = h^* c'`
in normalized simplicial cochains via `normSimpCohomIso`, attach the fundamental prism map
`gFund` on cells with `b x = 1`, and apply `PrismOp.prism_homotopy_succ` together with the
`π_q(K(ℤ₂, q))` dichotomy to show every `q`-simplex of `H(1, -)` induces `0` on `H^q`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.KillCocycle

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftObsSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit hiding emBasepoint
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.PrismOp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.FundPrism

/-- Every map `f : S^n → emSpace n` (`n ≥ 1`) is homotopic to either the constant basepoint map
or `emFundSphereMap n hn`. -/
private theorem emSpacePiN_dichotomy (n : ℕ) (hn : 1 ≤ n) (f : C(Sphere n, emSpace n)) :
    ContinuousMap.Homotopic f (ContinuousMap.const (Sphere n) (emBasepoint n)) ∨
      ContinuousMap.Homotopic f (emFundSphereMap n hn) := by
  rcases HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.CellApprox.Basic.emSpacePiNCellApprox
      n hn f with ⟨φ, hφ⟩
  rcases HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiNIso.DegModTwo.Basic.emSpacePiNDegModTwo
      n hn φ with h0 | h1
  · rw [emBasepoint_pin_eq n] at h0
    exact Or.inl (hφ.trans h0)
  · exact Or.inr (hφ.trans h1)

/-- A constant map induces `0` on `H^n(-; ℤ₂)` for `n ≥ 1`. -/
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

/-- Normalized cocycle representative of `ι_{k+1}` vanishing on the constant basepoint simplex
and evaluating to `1` on `emSimplexMap (oneEMSimplex (k + 1))`. -/
private lemma exists_norm_cocycle_rep (k : ℕ) (ι_q : SingCohomology (emSpace (k + 1)) (k + 1))
    (hι : geomRealUnitCohom (emSimpSet (k + 1)) (k + 1) ι_q = emFundSimpClass (k + 1)) :
    ∃ c : LinearMap.ker (coboundary (emSpace (k + 1)) (k + 1)),
      Submodule.Quotient.mk c = ι_q ∧
      c.1 (ContinuousMap.const (StdSimplex (k + 1)) (emBasepoint (k + 1))) = 0 ∧
      c.1 (emSimplexMap (oneEMSimplex (k + 1))) = 1 := by
  let σ₀ : SingSimplex (emSpace (k + 1)) (k + 1) :=
    ContinuousMap.const (StdSimplex (k + 1)) (emBasepoint (k + 1))
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : LinearMap.ker (coboundary (emSpace (k + 1)) (k + 1)),
      (Submodule.Quotient.mk c₀ : SingCohomology (emSpace (k + 1)) (k + 1)) = ι_q :=
    Submodule.Quotient.mk_surjective _ ι_q
  have hc_norm : ∃ c : LinearMap.ker (coboundary (emSpace (k + 1)) (k + 1)),
      Submodule.Quotient.mk c = ι_q ∧ c.1 σ₀ = 0 := by
    by_cases he : Even k
    · refine ⟨c₀, hc₀, ?_⟩
      have h0 : coboundary (emSpace (k + 1)) (k + 1) c₀.1
          (ContinuousMap.const (StdSimplex (k + 2)) (emBasepoint (k + 1))) = 0 :=
        congrFun c₀.2 _
      change ∑ _i : Fin (k + 3), c₀.1 σ₀ = 0 at h0
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h0
      rcases he with ⟨m, rfl⟩
      have hodd : ((m + m + 3 : ℕ) : ZMod 2) = 1 := by
        rw [show m + m + 3 = 2 * (m + 1) + 1 by omega]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [h2, zero_mul, zero_add]
      rw [hodd, one_mul] at h0
      exact h0
    · let β : SingCochain (emSpace (k + 1)) k := fun _ => c₀.1 σ₀
      let c := c₀ + coboundaryToKer (emSpace (k + 1)) k β
      refine ⟨c, ?_, ?_⟩
      · rw [← hc₀]
        rw [Submodule.Quotient.eq]
        exact ⟨β, (add_sub_cancel_left c₀ (coboundaryToKer (emSpace (k + 1)) k β)).symm⟩
      · change c₀.1 σ₀ + ∑ _i : Fin (k + 2), c₀.1 σ₀ = 0
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hodd : ((k + 2 : ℕ) : ZMod 2) = 1 := by
          obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp he
          rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega]
          push_cast
          have h2 : (2 : ZMod 2) = 0 := rfl
          rw [h2, zero_mul, zero_add]
        rw [hodd, one_mul]
        exact CharTwo.add_self_eq_zero _
  rcases hc_norm with ⟨c, hc_mk, hc_zero⟩
  refine ⟨c, hc_mk, hc_zero, ?_⟩
  rw [← hc_mk] at hι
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
  have hβ_one : c.1 (emSimplexMap (oneEMSimplex (k + 1))) - (1 : ZMod 2) =
      ∑ i : Fin (k + 2), β (zeroEMCocycle (k + 1) k) := by
    have hval := congrFun (congrArg Subtype.val hβ) (oneEMSimplex (k + 1))
    change simpCoboundary (emSimpSet (k + 1)) k β (oneEMSimplex (k + 1)) =
      c.1 (emSimplexMap (oneEMSimplex (k + 1))) -
      (oneEMSimplex (k + 1)).1 (𝟙 (SimplexCategory.mk (k + 1))) at hval
    rw [oneEMSimplex_id] at hval
    rw [← hval]
    change ∑ i : Fin (k + 2), β ((emSimpSet (k + 1)).map (SimplexCategory.δ i) (oneEMSimplex (k + 1))) = _
    exact Finset.sum_congr rfl fun i _ => by rw [oneEMSimplex_face_eq_zero k i]
  have hβ_zero : c.1 (emSimplexMap (zeroEMCocycle (k + 1) (k + 1))) =
      ∑ i : Fin (k + 2), β (zeroEMCocycle (k + 1) k) := by
    have hval := congrFun (congrArg Subtype.val hβ) (zeroEMCocycle (k + 1) (k + 1))
    change simpCoboundary (emSimpSet (k + 1)) k β (zeroEMCocycle (k + 1) (k + 1)) =
      c.1 (emSimplexMap (zeroEMCocycle (k + 1) (k + 1))) -
      (zeroEMCocycle (k + 1) (k + 1)).1 (𝟙 (SimplexCategory.mk (k + 1))) at hval
    have h0 : (zeroEMCocycle (k + 1) (k + 1)).1 (𝟙 (SimplexCategory.mk (k + 1))) = 0 := rfl
    rw [h0, sub_zero] at hval
    have hface0 : ∀ i : Fin (k + 2),
        (emSimpSet (k + 1)).map (SimplexCategory.δ i) (zeroEMCocycle (k + 1) (k + 1)) =
          zeroEMCocycle (k + 1) k := fun _ => Subtype.ext (funext fun _ => rfl)
    simpa only [simpCoboundary, LinearMap.coe_mk, AddHom.coe_mk, hface0] using hval.symm
  have hzero_eq : emSimplexMap (zeroEMCocycle (k + 1) (k + 1)) = σ₀ :=
    ContinuousMap.ext fun t => (geomRealUnit_zeroEMCocycle (k + 1) (k + 1) t).trans (emBasepoint_pin_eq (k + 1))
  rw [hzero_eq, hc_zero] at hβ_zero
  rw [← hβ_zero] at hβ_one
  exact sub_eq_zero.mp hβ_one

/-- If a sphere map `fS : S^{k+1} → emSpace (k+1)` sends `sphereSouth` to `emBasepoint` and
annihilates the normalized cocycle `c` on `stdSimplexToSphere (k+1)`, then `fS^*(ι) = 0`. -/
private lemma sphere_cohom_zero_of_eval_zero (k : ℕ)
    (ι_q : SingCohomology (emSpace (k + 1)) (k + 1))
    (c : LinearMap.ker (coboundary (emSpace (k + 1)) (k + 1)))
    (hc_mk : Submodule.Quotient.mk c = ι_q)
    (hc_zero : c.1 (ContinuousMap.const (StdSimplex (k + 1)) (emBasepoint (k + 1))) = 0)
    (hc_one : c.1 (emSimplexMap (oneEMSimplex (k + 1))) = 1)
    (fS : C(Sphere (k + 1), emSpace (k + 1)))
    (hsouth : fS (sphereSouth (k + 1)) = emBasepoint (k + 1))
    (heval : c.1 (fS.comp (stdSimplexToSphere (k + 1))) = 0) :
    cohomologyMap fS (k + 1) ι_q = 0 := by
  have hq : 1 ≤ k + 1 := Nat.succ_pos k
  rcases emSpacePiN_dichotomy (k + 1) hq fS with h0 | h1
  · rcases h0 with ⟨H0⟩
    rw [HopfInvariantOne.Impl.Cohomology.Main.homotopy_invariance H0 (k + 1),
      cohomologyMap_const_eq_zero (emBasepoint (k + 1)) (k + 1) hq ι_q]
  · exfalso
    rcases h1 with ⟨H1⟩
    have hcohom : cohomologyMap fS (k + 1) ι_q =
        cohomologyMap (emFundSphereMap (k + 1) hq) (k + 1) ι_q := by
      rw [HopfInvariantOne.Impl.Cohomology.Main.homotopy_invariance H1 (k + 1)]
    rw [← hc_mk] at hcohom
    have hsub : Submodule.Quotient.mk
        (p := LinearMap.range (coboundaryToKer (Sphere (k + 1)) k))
        (⟨cochainPullback fS (k + 1) c.1, by
          change coboundary (Sphere (k + 1)) (k + 1) (cochainPullback fS (k + 1) c.1) = 0
          rw [coboundary_pullback, c.2, map_zero]⟩ :
          LinearMap.ker (coboundary (Sphere (k + 1)) (k + 1))) =
        Submodule.Quotient.mk
          (p := LinearMap.range (coboundaryToKer (Sphere (k + 1)) k))
          (⟨cochainPullback (emFundSphereMap (k + 1) hq) (k + 1) c.1, by
            change coboundary (Sphere (k + 1)) (k + 1)
              (cochainPullback (emFundSphereMap (k + 1) hq) (k + 1) c.1) = 0
            rw [coboundary_pullback, c.2, map_zero]⟩ :
            LinearMap.ker (coboundary (Sphere (k + 1)) (k + 1))) := hcohom
    rw [Submodule.Quotient.eq] at hsub
    rcases hsub with ⟨γ, hγ⟩
    let σ₁ : SingSimplex (Sphere (k + 1)) (k + 1) := stdSimplexToSphere (k + 1)
    let σ₀ : SingSimplex (Sphere (k + 1)) (k + 1) :=
      ContinuousMap.const (StdSimplex (k + 1)) (sphereSouth (k + 1))
    have hface1 : ∀ i : Fin (k + 2),
        σ₁.comp (faceMap i) = ContinuousMap.const (StdSimplex k) (sphereSouth (k + 1)) := fun i =>
      ContinuousMap.ext fun s => stdSimplexToSphere_boundary (k + 1) (faceMap i s) (faceMap_mem_boundary i s)
    have hface0 : ∀ i : Fin (k + 2),
        σ₀.comp (faceMap i) = ContinuousMap.const (StdSimplex k) (sphereSouth (k + 1)) :=
      fun _ => ContinuousMap.ext fun _ => rfl
    have hval1 := congrFun (congrArg Subtype.val hγ) σ₁
    have hval0 := congrFun (congrArg Subtype.val hγ) σ₀
    change ∑ i : Fin (k + 2), γ (σ₁.comp (faceMap i)) =
      c.1 (fS.comp σ₁) - c.1 ((emFundSphereMap (k + 1) hq).comp σ₁) at hval1
    change ∑ i : Fin (k + 2), γ (σ₀.comp (faceMap i)) =
      c.1 (fS.comp σ₀) - c.1 ((emFundSphereMap (k + 1) hq).comp σ₀) at hval0
    simp_rw [hface1] at hval1
    simp_rw [hface0] at hval0
    have hfs0 : fS.comp σ₀ = ContinuousMap.const (StdSimplex (k + 1)) (emBasepoint (k + 1)) :=
      ContinuousMap.ext fun _ => hsouth
    have hfund0 : (emFundSphereMap (k + 1) hq).comp σ₀ =
        ContinuousMap.const (StdSimplex (k + 1)) (emBasepoint (k + 1)) := by
      apply ContinuousMap.ext; intro _
      have hbd : stdSimplexVertex0 (k + 1) ∈ stdSimplexBoundary (k + 1) :=
        ⟨Fin.last (k + 1), by simp [stdSimplexVertex0, Fin.ext_iff]⟩
      change emFundSphereMap (k + 1) hq (sphereSouth (k + 1)) = emBasepoint (k + 1)
      rw [← stdSimplexToSphere_boundary (k + 1) (stdSimplexVertex0 (k + 1)) hbd]
      have hcomp := congrArg (fun σ : SingSimplex (emSpace (k + 1)) (k + 1) =>
        σ (stdSimplexVertex0 (k + 1))) (emFundSphereMap_comp_stdSimplexToSphere (k + 1) hq)
      change emFundSphereMap (k + 1) hq (stdSimplexToSphere (k + 1) (stdSimplexVertex0 (k + 1))) =
        emSimplexMap (oneEMSimplex (k + 1)) (stdSimplexVertex0 (k + 1)) at hcomp
      rw [hcomp, geomRealUnit_oneEMSimplex_boundary (k + 1) hq _ hbd, emBasepoint_pin_eq]
    rw [hfs0, hfund0, hc_zero, sub_self] at hval0
    rw [heval, emFundSphereMap_comp_stdSimplexToSphere (k + 1) hq, hc_one, zero_sub] at hval1
    have hneg : (-1 : ZMod 2) = 0 := hval1.symm.trans hval0
    exact one_ne_zero (neg_eq_zero.mp hneg)

/-- Main theorem: `KillDimQCocycleWitness`. -/
theorem killDimQCocycleWitness : KillDimQCocycleWitness := by
  intro S q hq ι_q hι h hh hh_cohom
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨k, rfl⟩
  have hk_sub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  rw [hk_sub] at hh ⊢
  obtain ⟨c, hc_mk, hc_zero, hc_one⟩ := exists_norm_cocycle_rep k ι_q hι
  let cell : ∀ {d : ℕ}, S.obj d → C(StdSimplex d, GeomReal S) := fun x =>
    (geomRealUnit S).toFun _ x
  let ψ_raw : SimpCochain S (k + 1) :=
    simpCochainPullback (geomRealUnit S) (k + 1) (cochainPullback h (k + 1) c.1)
  have hψ_norm : ψ_raw ∈ NormSimpCochain S (k + 1) := by
    rintro x ⟨m, α, y, hm, rfl⟩
    have hconst : h.comp (cell (S.map α y)) =
        ContinuousMap.const (StdSimplex (k + 1)) (emBasepoint (k + 1)) := by
      ext t
      have hglue : Quot.mk (GeomRealRel S) ⟨⟨k + 1, S.map α y⟩, t⟩ =
          Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, SimplexCategory.toTop.map α t⟩ :=
        Quot.sound (GeomRealRel.glue α y t)
      change h (Quot.mk (GeomRealRel S) ⟨⟨k + 1, S.map α y⟩, t⟩) = emBasepoint (k + 1)
      rw [hglue]
      exact hh _ ⟨m, Nat.lt_succ_iff.mp hm, y, SimplexCategory.toTop.map α t, rfl⟩
    change c.1 (h.comp (cell (S.map α y))) = 0
    rw [hconst, hc_zero]
  let ψ_ker : LinearMap.ker (normSimpCoboundary S (k + 1)) :=
    ⟨⟨ψ_raw, hψ_norm⟩, by
      apply Subtype.ext
      change simpCoboundary S (k + 1) ψ_raw = 0
      rw [simpCoboundary_pullback]
      have hco : simpCoboundary (singSimpSet (GeomReal S)) (k + 1)
          (cochainPullback h (k + 1) c.1) = 0 := by
        change coboundary (GeomReal S) (k + 1) (cochainPullback h (k + 1) c.1) = 0
        rw [coboundary_pullback, c.2, map_zero]
      rw [hco, map_zero]⟩
  have hψ_zero : normToSimpCohom S (k + 1) (Submodule.Quotient.mk ψ_ker) = 0 := by
    have heq : normToSimpCohom S (k + 1) (Submodule.Quotient.mk ψ_ker) =
        geomRealUnitCohom S (k + 1) (cohomologyMap h (k + 1) ι_q) := by
      rw [← hc_mk]; rfl
    rw [heq, hh_cohom, map_zero]
  have hψ_mk_zero : (Submodule.Quotient.mk ψ_ker : NormSimpCohomology S (k + 1)) = 0 :=
    (normSimpCohomIso S (k + 1)).1 (hψ_zero.trans (map_zero _).symm)
  rw [Submodule.Quotient.mk_eq_zero] at hψ_mk_zero
  rcases hψ_mk_zero with ⟨b, hb⟩
  have hb_eq : simpCoboundary S k b.1 = ψ_raw := congrArg (fun u => u.1.1) hb
  let g : ∀ (x : S.obj k), ¬ IsDegenerate S x → C(unitInterval × StdSimplex k, emSpace (k + 1)) :=
    fun x _ => if b.1 x = 0 then ContinuousMap.const _ (emBasepoint (k + 1)) else gFund k
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro x hx t
    dsimp only [g]
    split_ifs
    · rfl
    · exact gFund_zero k t
  · intro x hx t
    dsimp only [g]
    split_ifs
    · rfl
    · exact gFund_one k t
  · intro x hx s t ht
    dsimp only [g]
    split_ifs
    · rfl
    · exact gFund_bdry k s t ht
  · intro H hH0 hHlt hH_eq x fS hfS
    let h1 : C(GeomReal S, emSpace (k + 1)) :=
      H.comp (ContinuousMap.prodMk (ContinuousMap.const (GeomReal S) 1) (ContinuousMap.id (GeomReal S)))
    have hprism_id := congrFun (prism_homotopy_succ H k c.1) (cell x)
    have hc_cb : coboundary (emSpace (k + 1)) (k + 1) c.1 = 0 := c.2
    rw [hc_cb, map_zero, add_zero] at hprism_id
    have hH0_comp : H.comp (ContinuousMap.prodMk (ContinuousMap.const (GeomReal S) 0)
        (ContinuousMap.id (GeomReal S))) = h := ContinuousMap.ext hH0
    rw [hH0_comp] at hprism_id
    have hprism_cell : ∀ y : S.obj k, prismOp H k c.1 (cell y) = b.1 y := by
      intro y
      by_cases hdeg : IsDegenerate S y
      · rw [b.2 y hdeg]
        rcases hdeg with ⟨m, α, z, hm, rfl⟩
        change ∑ j : Fin (k + 1), c.1 (prismSimplex H (cell (S.map α z)) j) = 0
        apply Finset.sum_eq_zero; intro j _
        have hconst : prismSimplex H (cell (S.map α z)) j =
            ContinuousMap.const (StdSimplex (k + 1)) (emBasepoint (k + 1)) := by
          ext t
          have hglue : Quot.mk (GeomRealRel S) ⟨⟨k, S.map α z⟩, degenMap j t⟩ =
              Quot.mk (GeomRealRel S) ⟨⟨m, z⟩, SimplexCategory.toTop.map α (degenMap j t)⟩ :=
            Quot.sound (GeomRealRel.glue α z (degenMap j t))
          change H (prismTime j t, Quot.mk (GeomRealRel S) ⟨⟨k, S.map α z⟩, degenMap j t⟩) =
            emBasepoint (k + 1)
          rw [hglue]
          exact hHlt m hm z _ (prismTime j t)
        rw [hconst, hc_zero]
      · change ∑ j : Fin (k + 1), c.1 (prismSimplex H (cell y) j) = b.1 y
        have hterm : ∀ j : Fin (k + 1), prismSimplex H (cell y) j =
            (g y hdeg).comp (ContinuousMap.prodMk (prismTime j) (degenMap j)) := fun j =>
          ContinuousMap.ext fun t => hH_eq y hdeg (prismTime j t) (degenMap j t)
        simp_rw [hterm]
        by_cases hby : b.1 y = 0
        · rw [hby]
          apply Finset.sum_eq_zero; intro j _
          have hconst : (g y hdeg).comp (ContinuousMap.prodMk (prismTime j) (degenMap j)) =
              ContinuousMap.const (StdSimplex (k + 1)) (emBasepoint (k + 1)) := by
            ext t; simp only [g, if_pos hby]; rfl
          rw [hconst, hc_zero]
        · have hby1 : b.1 y = 1 := by
            generalize hbval : b.1 y = v at hby ⊢
            fin_cases v
            · exact (hby rfl).elim
            · rfl
          rw [hby1, Fin.sum_univ_succ]
          have h0 : (g y hdeg).comp (ContinuousMap.prodMk (prismTime 0) (degenMap 0)) =
              emSimplexMap (oneEMSimplex (k + 1)) := by
            ext t
            change (if b.1 y = 0 then ContinuousMap.const _ (emBasepoint (k + 1)) else gFund k)
              (prismTime 0 t, degenMap 0 t) = _
            rw [if_neg hby]
            exact gFund_prism_zero k t
          have hrest : ∀ j : Fin k,
              c.1 ((g y hdeg).comp (ContinuousMap.prodMk (prismTime j.succ) (degenMap j.succ))) = 0 := by
            intro j
            have hconst : (g y hdeg).comp (ContinuousMap.prodMk (prismTime j.succ) (degenMap j.succ)) =
                ContinuousMap.const (StdSimplex (k + 1)) (emBasepoint (k + 1)) := by
              ext t
              change (if b.1 y = 0 then ContinuousMap.const _ (emBasepoint (k + 1)) else gFund k)
                (prismTime j.succ t, degenMap j.succ t) = _
              rw [if_neg hby]
              exact gFund_prism_ne_zero k j.succ (Fin.succ_ne_zero j) t
            rw [hconst, hc_zero]
          rw [h0, hc_one, Finset.sum_eq_zero (fun j _ => hrest j), add_zero]
    have hface_cell : ∀ i : Fin (k + 2),
        (cell x).comp (faceMap i) = cell (S.map (SimplexCategory.δ i) x) := fun i =>
      ContinuousMap.ext fun t => (Quot.sound (GeomRealRel.glue (SimplexCategory.δ i) x t)).symm
    have hcb_eq : coboundary (GeomReal S) k (prismOp H k c.1) (cell x) = ψ_raw x := by
      change ∑ i : Fin (k + 2), prismOp H k c.1 ((cell x).comp (faceMap i)) = ψ_raw x
      simp_rw [hface_cell, hprism_cell]
      exact congrFun hb_eq x
    have hc_h1 : c.1 (h1.comp (cell x)) = 0 := by
      have h1_eq : c.1 (h1.comp (cell x)) + ψ_raw x = ψ_raw x :=
        hprism_id.symm.trans hcb_eq
      have hadd := congrArg (· + ψ_raw x) h1_eq
      dsimp only at hadd
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hadd
      exact hadd
    have hfS_eq : fS.comp (stdSimplexToSphere (k + 1)) = h1.comp (cell x) :=
      ContinuousMap.ext hfS
    have hsouth : fS (sphereSouth (k + 1)) = emBasepoint (k + 1) := by
      have hbd : stdSimplexVertex0 (k + 1) ∈ stdSimplexBoundary (k + 1) :=
        ⟨Fin.last (k + 1), by simp [stdSimplexVertex0, Fin.ext_iff]⟩
      rw [← stdSimplexToSphere_boundary (k + 1) (stdSimplexVertex0 (k + 1)) hbd, hfS]
      have hmem : Quot.mk (GeomRealRel S) ⟨⟨k + 1, x⟩, stdSimplexVertex0 (k + 1)⟩ ∈ skel S (k + 1) :=
        charMapInSkel_mapsTo_bdry S (k + 1) x hbd
      rcases hmem with ⟨m, hm, z, u, hzu⟩
      rw [hzu]
      by_cases hmk : m < k
      · exact hHlt m hmk z u 1
      · rcases (show k = m by omega) with rfl
        by_cases hdeg : IsDegenerate S z
        · rcases hdeg with ⟨m', α, z', hm', rfl⟩
          rw [Quot.sound (GeomRealRel.glue α z' u)]
          exact hHlt m' hm' z' _ 1
        · rw [hH_eq z hdeg 1 u]
          dsimp only [g]
          split_ifs
          · rfl
          · exact gFund_one k u
    exact sphere_cohom_zero_of_eval_zero k ι_q c hc_mk hc_zero hc_one fS hsouth (by rw [hfS_eq, hc_h1])

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.KillCocycle
