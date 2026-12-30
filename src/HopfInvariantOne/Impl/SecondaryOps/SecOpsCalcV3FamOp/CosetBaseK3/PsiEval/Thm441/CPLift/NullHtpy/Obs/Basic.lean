import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftNullHtpySplit
import HopfInvariantOne.Specs.SecOpsCosetCartanLiftObsSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Impl.Cohomology.Excision.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.CellHEP
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.PrismOp
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.FundPrism
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.RelNull
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund

/-!
# Killing the `(q - 1)`-Dimensional Obstruction Cocycle in `Ω(emSpace q, b₀)`

Proves `KillDimPObstructionLoopEM` (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_CPLIFT_NULLHTPY_OBS`):
given `SphereNullhomotopicInLoopEM`, any map `f : GeomReal S → Ω(emSpace q, b₀)` (`q ≥ 2`) that is
constant `constLoop b₀` on the `(q - 2)`-skeleton and satisfies `(evalLoop ∘ Σf)^*(ι_q) = 0` is
homotopic to a map constant `constLoop b₀` on the `(q - 1)`-skeleton.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.Basic

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSimpCohoSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftObsSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit hiding emBasepoint
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441CPLiftNullHtpySplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Norm.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.CellHEP
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.PrismOp
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.FundPrism
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.RelNull
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund

/-- Normalized cocycle representative of `loopFundClass ι (k + 1) _ b₀` vanishing on the constant
simplex at `constLoop b₀` and evaluating to `1` on `etaEMLoop (k + 1) b₀ ∘ oneEMSimplex (k + 1)`. -/
private lemma exists_norm_cocycle_rep_loop (ι : EMFundClasses) (k : ℕ) (b₀ : emSpace (k + 2)) :
    ∃ c : LinearMap.ker (coboundary (LoopSpace (emSpace (k + 2)) b₀) (k + 1)),
      Submodule.Quotient.mk c = loopFundClass ι (k + 1) (Nat.succ_pos k) b₀ ∧
      c.1 (ContinuousMap.const (StdSimplex (k + 1)) (constLoop b₀)) = 0 ∧
      c.1 ((etaEMLoop (k + 1) b₀).comp (emSimplexMap (oneEMSimplex (k + 1)))) = 1 := by
  let Z := LoopSpace (emSpace (k + 2)) b₀
  let κ := loopFundClass ι (k + 1) (Nat.succ_pos k) b₀
  let σ₀ : SingSimplex Z (k + 1) := ContinuousMap.const (StdSimplex (k + 1)) (constLoop b₀)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : LinearMap.ker (coboundary Z (k + 1)),
      (Submodule.Quotient.mk c₀ : SingCohomology Z (k + 1)) = κ :=
    Submodule.Quotient.mk_surjective _ κ
  have hc_norm : ∃ c : LinearMap.ker (coboundary Z (k + 1)),
      Submodule.Quotient.mk c = κ ∧ c.1 σ₀ = 0 := by
    by_cases he : Even k
    · refine ⟨c₀, hc₀, ?_⟩
      have h0 : coboundary Z (k + 1) c₀.1 (ContinuousMap.const (StdSimplex (k + 2)) (constLoop b₀)) = 0 :=
        congrFun c₀.2 _
      change ∑ _i : Fin (k + 3), c₀.1 σ₀ = 0 at h0
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h0
      rcases he with ⟨m, rfl⟩
      have hodd : ((m + m + 3 : ℕ) : ZMod 2) = 1 := by
        rw [show m + m + 3 = 2 * (m + 1) + 1 by omega]; push_cast
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [h2, zero_mul, zero_add]
      rw [hodd, one_mul] at h0; exact h0
    · let β : SingCochain Z k := fun _ => c₀.1 σ₀
      let c := c₀ + coboundaryToKer Z k β
      refine ⟨c, ?_, ?_⟩
      · rw [← hc₀, Submodule.Quotient.eq]
        exact ⟨β, (add_sub_cancel_left c₀ (coboundaryToKer Z k β)).symm⟩
      · change c₀.1 σ₀ + ∑ _i : Fin (k + 2), c₀.1 σ₀ = 0
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hodd : ((k + 2 : ℕ) : ZMod 2) = 1 := by
          obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp he
          rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega]; push_cast
          have h2 : (2 : ZMod 2) = 0 := rfl
          rw [h2, zero_mul, zero_add]
        rw [hodd, one_mul]; exact CharTwo.add_self_eq_zero _
  rcases hc_norm with ⟨c, hc_mk, hc_zero⟩
  refine ⟨c, hc_mk, hc_zero, ?_⟩
  have hη_cohom : geomRealUnitCohom (emSimpSet (k + 1)) (k + 1)
      (cohomologyMap (etaEMLoop (k + 1) b₀) (k + 1) κ) = emFundSimpClass (k + 1) := by
    rw [cohomologyMap_etaEMLoop ι (k + 1) (Nat.succ_pos k) b₀, ι.hι (k + 1)]
  rw [← hc_mk] at hη_cohom
  have hsub : Submodule.Quotient.mk
      (p := LinearMap.range (simpCoboundaryToKer (emSimpSet (k + 1)) k))
      (⟨simpCochainPullback (geomRealUnit (emSimpSet (k + 1))) (k + 1)
          (cochainPullback (etaEMLoop (k + 1) b₀) (k + 1) c.1), by
        change simpCoboundary (emSimpSet (k + 1)) (k + 1) _ = 0
        rw [simpCoboundary_pullback]
        have hc : simpCoboundary (singSimpSet (emSpace (k + 1))) (k + 1)
            (cochainPullback (etaEMLoop (k + 1) b₀) (k + 1) c.1) = 0 := by
          change coboundary (emSpace (k + 1)) (k + 1)
            (cochainPullback (etaEMLoop (k + 1) b₀) (k + 1) c.1) = 0
          rw [coboundary_pullback, c.2, map_zero]
        rw [hc, map_zero]⟩ :
        LinearMap.ker (simpCoboundary (emSimpSet (k + 1)) (k + 1))) =
      Submodule.Quotient.mk
        (p := LinearMap.range (simpCoboundaryToKer (emSimpSet (k + 1)) k))
        (emFundSimpCocycle (k + 1)) := hη_cohom
  rw [Submodule.Quotient.eq] at hsub
  rcases hsub with ⟨β, hβ⟩
  have hβ_one : c.1 ((etaEMLoop (k + 1) b₀).comp (emSimplexMap (oneEMSimplex (k + 1)))) - (1 : ZMod 2) =
      ∑ i : Fin (k + 2), β (zeroEMCocycle (k + 1) k) := by
    have hval := congrFun (congrArg Subtype.val hβ) (oneEMSimplex (k + 1))
    change simpCoboundary (emSimpSet (k + 1)) k β (oneEMSimplex (k + 1)) =
      c.1 ((etaEMLoop (k + 1) b₀).comp (emSimplexMap (oneEMSimplex (k + 1)))) -
      (oneEMSimplex (k + 1)).1 (𝟙 (SimplexCategory.mk (k + 1))) at hval
    rw [oneEMSimplex_id] at hval
    rw [← hval]
    change ∑ i : Fin (k + 2), β ((emSimpSet (k + 1)).map (SimplexCategory.δ i) (oneEMSimplex (k + 1))) = _
    exact Finset.sum_congr rfl fun i _ => by rw [oneEMSimplex_face_eq_zero k i]
  have hβ_zero : c.1 ((etaEMLoop (k + 1) b₀).comp (emSimplexMap (zeroEMCocycle (k + 1) (k + 1)))) =
      ∑ i : Fin (k + 2), β (zeroEMCocycle (k + 1) k) := by
    have hval := congrFun (congrArg Subtype.val hβ) (zeroEMCocycle (k + 1) (k + 1))
    change simpCoboundary (emSimpSet (k + 1)) k β (zeroEMCocycle (k + 1) (k + 1)) =
      c.1 ((etaEMLoop (k + 1) b₀).comp (emSimplexMap (zeroEMCocycle (k + 1) (k + 1)))) -
      (zeroEMCocycle (k + 1) (k + 1)).1 (𝟙 (SimplexCategory.mk (k + 1))) at hval
    have h0 : (zeroEMCocycle (k + 1) (k + 1)).1 (𝟙 (SimplexCategory.mk (k + 1))) = 0 := rfl
    rw [h0, sub_zero] at hval
    have hface0 : ∀ i : Fin (k + 2),
        (emSimpSet (k + 1)).map (SimplexCategory.δ i) (zeroEMCocycle (k + 1) (k + 1)) =
          zeroEMCocycle (k + 1) k := fun _ => Subtype.ext (funext fun _ => rfl)
    simpa only [simpCoboundary, LinearMap.coe_mk, AddHom.coe_mk, hface0] using hval.symm
  have hzero_eq : (etaEMLoop (k + 1) b₀).comp (emSimplexMap (zeroEMCocycle (k + 1) (k + 1))) = σ₀ := by
    ext t
    change etaEMLoop (k + 1) b₀ (emSimplexMap (zeroEMCocycle (k + 1) (k + 1)) t) = constLoop b₀
    rw [geomRealUnit_zeroEMCocycle (k + 1) (k + 1) t, emBasepoint_pin_eq (k + 1),
      etaEMLoop_basepoint (k + 1) (Nat.succ_pos k) b₀]
  rw [hzero_eq, hc_zero] at hβ_zero
  rw [← hβ_zero] at hβ_one
  exact sub_eq_zero.mp hβ_one

/-- In a 1-dimensional `ZMod 2`-vector space, every vector is either `0` or equal to any nonzero vector. -/
private lemma eq_zero_or_eq_of_finrank_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (hfin : Module.finrank (ZMod 2) V = 1) {y : V} (hy : y ≠ 0) (x : V) :
    x = 0 ∨ x = y := by
  haveI : FiniteDimensional (ZMod 2) V := Module.finite_of_finrank_pos (by omega)
  have hspan_top : Submodule.span (ZMod 2) ({y} : Set V) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hy, hfin]
  have hx : x ∈ Submodule.span (ZMod 2) ({y} : Set V) := by rw [hspan_top]; trivial
  rw [Submodule.mem_span_singleton] at hx
  rcases hx with ⟨r, rfl⟩
  fin_cases r
  · left; simp
  · right; simp

/-- If `fS : S^{k+1} → Ω(emSpace (k+2), b₀)` sends `sphereSouth` to `constLoop b₀` and annihilates
the normalized cocycle `c` on `stdSimplexToSphere (k+1)`, then `fS^*(κ) = 0`. -/
private lemma sphere_cohom_zero_of_eval_zero_loop (ι : EMFundClasses) (k : ℕ) (b₀ : emSpace (k + 2))
    (c : LinearMap.ker (coboundary (LoopSpace (emSpace (k + 2)) b₀) (k + 1)))
    (hc_mk : Submodule.Quotient.mk c = loopFundClass ι (k + 1) (Nat.succ_pos k) b₀)
    (hc_zero : c.1 (ContinuousMap.const (StdSimplex (k + 1)) (constLoop b₀)) = 0)
    (hc_one : c.1 ((etaEMLoop (k + 1) b₀).comp (emSimplexMap (oneEMSimplex (k + 1)))) = 1)
    (fS : C(Sphere (k + 1), LoopSpace (emSpace (k + 2)) b₀))
    (hsouth : fS (sphereSouth (k + 1)) = constLoop b₀)
    (heval : c.1 (fS.comp (stdSimplexToSphere (k + 1))) = 0) :
    cohomologyMap fS (k + 1) (loopFundClass ι (k + 1) (Nat.succ_pos k) b₀) = 0 := by
  let hp : 1 ≤ k + 1 := Nat.succ_pos k
  let κ := loopFundClass ι (k + 1) hp b₀
  let fundS : C(Sphere (k + 1), LoopSpace (emSpace (k + 2)) b₀) :=
    (etaEMLoop (k + 1) b₀).comp (emFundSphereMap (k + 1) hp)
  have hfund0 : fundS.comp (ContinuousMap.const (StdSimplex (k + 1)) (sphereSouth (k + 1))) =
      ContinuousMap.const (StdSimplex (k + 1)) (constLoop b₀) := by
    apply ContinuousMap.ext; intro _
    have hbd : stdSimplexVertex0 (k + 1) ∈ stdSimplexBoundary (k + 1) :=
      ⟨Fin.last (k + 1), by simp [stdSimplexVertex0, Fin.ext_iff]⟩
    change etaEMLoop (k + 1) b₀ (emFundSphereMap (k + 1) hp (sphereSouth (k + 1))) = constLoop b₀
    rw [← stdSimplexToSphere_boundary (k + 1) (stdSimplexVertex0 (k + 1)) hbd]
    have hcomp := congrArg (fun σ : SingSimplex (emSpace (k + 1)) (k + 1) =>
      σ (stdSimplexVertex0 (k + 1))) (emFundSphereMap_comp_stdSimplexToSphere (k + 1) hp)
    change emFundSphereMap (k + 1) hp (stdSimplexToSphere (k + 1) (stdSimplexVertex0 (k + 1))) =
      emSimplexMap (oneEMSimplex (k + 1)) (stdSimplexVertex0 (k + 1)) at hcomp
    rw [hcomp, geomRealUnit_oneEMSimplex_boundary (k + 1) hp _ hbd, emBasepoint_pin_eq,
      etaEMLoop_basepoint (k + 1) hp b₀]
  have hfund1 : fundS.comp (stdSimplexToSphere (k + 1)) =
      (etaEMLoop (k + 1) b₀).comp (emSimplexMap (oneEMSimplex (k + 1))) := by
    rw [ContinuousMap.comp_assoc, emFundSphereMap_comp_stdSimplexToSphere (k + 1) hp]
  have hfund_ne : cohomologyMap fundS (k + 1) κ ≠ 0 := by
    intro h0
    dsimp only [κ] at h0
    rw [← hc_mk] at h0
    have hmem := (Submodule.Quotient.mk_eq_zero _).mp h0
    rcases hmem with ⟨γ, hγ⟩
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
    change ∑ i : Fin (k + 2), γ (σ₁.comp (faceMap i)) = c.1 (fundS.comp σ₁) at hval1
    change ∑ i : Fin (k + 2), γ (σ₀.comp (faceMap i)) = c.1 (fundS.comp σ₀) at hval0
    simp_rw [hface1] at hval1; simp_rw [hface0] at hval0
    rw [hfund1, hc_one] at hval1
    rw [hfund0, hc_zero] at hval0
    exact one_ne_zero (hval1.symm.trans hval0)
  have hfin : Module.finrank (ZMod 2) (SingCohomology (Sphere (k + 1)) (k + 1)) = 1 :=
    (HopfInvariantOne.Impl.Cohomology.SphereCoho.sphere_cohomology_aux
      HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle
      HopfInvariantOne.Impl.Cohomology.PairLES.bundle
      HopfInvariantOne.Impl.Cohomology.Excision.bundle
      (k + 1) hp (k + 1)).1 (Or.inr rfl)
  rcases eq_zero_or_eq_of_finrank_one hfin hfund_ne (cohomologyMap fS (k + 1) κ) with h0 | h1
  · exact h0
  · exfalso
    dsimp only [κ] at h1
    rw [← hc_mk] at h1
    have hsub : Submodule.Quotient.mk
        (p := LinearMap.range (coboundaryToKer (Sphere (k + 1)) k))
        (⟨cochainPullback fS (k + 1) c.1, by
          change coboundary (Sphere (k + 1)) (k + 1) (cochainPullback fS (k + 1) c.1) = 0
          rw [coboundary_pullback, c.2, map_zero]⟩ :
          LinearMap.ker (coboundary (Sphere (k + 1)) (k + 1))) =
        Submodule.Quotient.mk
          (p := LinearMap.range (coboundaryToKer (Sphere (k + 1)) k))
          (⟨cochainPullback fundS (k + 1) c.1, by
            change coboundary (Sphere (k + 1)) (k + 1) (cochainPullback fundS (k + 1) c.1) = 0
            rw [coboundary_pullback, c.2, map_zero]⟩ :
            LinearMap.ker (coboundary (Sphere (k + 1)) (k + 1))) := h1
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
      c.1 (fS.comp σ₁) - c.1 (fundS.comp σ₁) at hval1
    change ∑ i : Fin (k + 2), γ (σ₀.comp (faceMap i)) =
      c.1 (fS.comp σ₀) - c.1 (fundS.comp σ₀) at hval0
    simp_rw [hface1] at hval1; simp_rw [hface0] at hval0
    have hfs0 : fS.comp σ₀ = ContinuousMap.const (StdSimplex (k + 1)) (constLoop b₀) :=
      ContinuousMap.ext fun _ => hsouth
    rw [hfs0, hfund0, hc_zero, sub_self] at hval0
    rw [heval, hfund1, hc_one, zero_sub] at hval1
    exact one_ne_zero (neg_eq_zero.mp (hval1.symm.trans hval0))

/-- Main theorem for `M10M_SQFAM_COSET_BASE_K3_PSI_THM441_CPLIFT_NULLHTPY_OBS`. -/
theorem killDimPObstructionLoopEM : KillDimPObstructionLoopEM := by
  intro hpin ι S q hq b₀ f hf hf_cohom
  rcases Nat.exists_eq_add_of_le' hq with ⟨k, rfl⟩
  -- Now `q = k + 2`, `q - 1 = k + 1`, `q - 2 = k`.
  have hq1 : k + 2 - 1 = k + 1 := by omega
  have hq2 : k + 2 - 2 = k := by omega
  rw [hq2] at hf
  rw [hq1]
  let Z := LoopSpace (emSpace (k + 2)) b₀
  let κ := loopFundClass ι (k + 1) (Nat.succ_pos k) b₀
  have hf_κ : cohomologyMap f (k + 1) κ = 0 :=
    (cohomologyMap_loopFundClass_eq_zero_iff ι (k + 1) (Nat.succ_pos k) b₀ f).mpr hf_cohom
  obtain ⟨c, hc_mk, hc_zero, hc_one⟩ := exists_norm_cocycle_rep_loop ι k b₀
  let cell : ∀ {d : ℕ}, S.obj d → C(StdSimplex d, GeomReal S) := fun x =>
    (geomRealUnit S).toFun _ x
  let ψ_raw : SimpCochain S (k + 1) :=
    simpCochainPullback (geomRealUnit S) (k + 1) (cochainPullback f (k + 1) c.1)
  have hψ_norm : ψ_raw ∈ NormSimpCochain S (k + 1) := by
    rintro x ⟨m, α, y, hm, rfl⟩
    have hconst : f.comp (cell (S.map α y)) =
        ContinuousMap.const (StdSimplex (k + 1)) (constLoop b₀) := by
      ext t
      have hglue : Quot.mk (GeomRealRel S) ⟨⟨k + 1, S.map α y⟩, t⟩ =
          Quot.mk (GeomRealRel S) ⟨⟨m, y⟩, SimplexCategory.toTop.map α t⟩ :=
        Quot.sound (GeomRealRel.glue α y t)
      change f (Quot.mk (GeomRealRel S) ⟨⟨k + 1, S.map α y⟩, t⟩) = constLoop b₀
      rw [hglue]
      exact hf _ ⟨m, Nat.lt_succ_iff.mp hm, y, SimplexCategory.toTop.map α t, rfl⟩
    change c.1 (f.comp (cell (S.map α y))) = 0
    rw [hconst, hc_zero]
  let ψ_ker : LinearMap.ker (normSimpCoboundary S (k + 1)) :=
    ⟨⟨ψ_raw, hψ_norm⟩, by
      apply Subtype.ext
      change simpCoboundary S (k + 1) ψ_raw = 0
      rw [simpCoboundary_pullback]
      have hco : simpCoboundary (singSimpSet (GeomReal S)) (k + 1)
          (cochainPullback f (k + 1) c.1) = 0 := by
        change coboundary (GeomReal S) (k + 1) (cochainPullback f (k + 1) c.1) = 0
        rw [coboundary_pullback, c.2, map_zero]
      rw [hco, map_zero]⟩
  have hψ_zero : normToSimpCohom S (k + 1) (Submodule.Quotient.mk ψ_ker) = 0 := by
    have heq : normToSimpCohom S (k + 1) (Submodule.Quotient.mk ψ_ker) =
        geomRealUnitCohom S (k + 1) (cohomologyMap f (k + 1) κ) := by
      dsimp only [κ]; rw [← hc_mk]; rfl
    rw [heq, hf_κ, map_zero]
  have hψ_mk_zero : (Submodule.Quotient.mk ψ_ker : NormSimpCohomology S (k + 1)) = 0 :=
    (normSimpCohomIso S (k + 1)).1 (hψ_zero.trans (map_zero _).symm)
  rw [Submodule.Quotient.mk_eq_zero] at hψ_mk_zero
  rcases hψ_mk_zero with ⟨b, hb⟩
  have hb_eq : simpCoboundary S k b.1 = ψ_raw := congrArg (fun u => u.1.1) hb
  let g : ∀ (x : S.obj k), ¬ IsDegenerate S x → C(unitInterval × StdSimplex k, Z) :=
    fun x _ => if b.1 x = 0 then ContinuousMap.const _ (constLoop b₀) else gFundLoop k b₀
  have hg0 : ∀ (x : S.obj k) (hx : ¬ IsDegenerate S x) (t : StdSimplex k),
      g x hx (0, t) = constLoop b₀ := by
    intro x hx t; dsimp only [g]; split_ifs
    · rfl
    · exact gFundLoop_zero k b₀ t
  have hg1 : ∀ (x : S.obj k) (hx : ¬ IsDegenerate S x) (t : StdSimplex k),
      g x hx (1, t) = constLoop b₀ := by
    intro x hx t; dsimp only [g]; split_ifs
    · rfl
    · exact gFundLoop_one k b₀ t
  have hgb : ∀ (x : S.obj k) (hx : ¬ IsDegenerate S x) (s : unitInterval) (t : StdSimplex k),
      (∃ i : Fin (k + 1), t.1 i = 0) → g x hx (s, t) = constLoop b₀ := by
    intro x hx s t ht; dsimp only [g]; split_ifs
    · rfl
    · exact gFundLoop_bdry k b₀ s t ht
  obtain ⟨H₁, hH₁_0, hH₁_lt, hH₁_eq⟩ := geomRealCellHEP S k (constLoop b₀) f
    (fun d hd x t => hf _ ⟨d, Nat.le_of_lt hd, x, t, rfl⟩)
    g
    (fun x hx t => (hg0 x hx t).trans (hf _ ⟨k, le_refl _, x, t, rfl⟩).symm)
    hgb
  let f₁ : C(GeomReal S, Z) :=
    H₁.comp (ContinuousMap.prodMk (ContinuousMap.const (GeomReal S) 1) (ContinuousMap.id (GeomReal S)))
  have hH₁_hom : ContinuousMap.Homotopic f f₁ :=
    ⟨{ toFun := fun p => H₁ p
       continuous_toFun := H₁.continuous
       map_zero_left := hH₁_0
       map_one_left := fun _ => rfl }⟩
  have hf₁_lt : ∀ (d : ℕ), d < k + 1 → ∀ (x : S.obj d) (t : StdSimplex d),
      f₁ (Quot.mk (GeomRealRel S) ⟨⟨d, x⟩, t⟩) = constLoop b₀ := by
    intro d hd x t
    by_cases hlt : d < k
    · exact hH₁_lt d hlt x t 1
    · rcases (show k = d by omega) with rfl
      by_cases hdeg : IsDegenerate S x
      · rcases hdeg with ⟨m, α, z, hm, rfl⟩
        change H₁ (1, Quot.mk (GeomRealRel S) ⟨⟨k, S.map α z⟩, t⟩) = constLoop b₀
        rw [Quot.sound (GeomRealRel.glue α z t)]
        exact hH₁_lt m hm z _ 1
      · change H₁ (1, Quot.mk (GeomRealRel S) ⟨⟨k, x⟩, t⟩) = constLoop b₀
        rw [hH₁_eq x hdeg 1 t, hg1 x hdeg t]
  have hprism_cell : ∀ y : S.obj k, prismOp H₁ k c.1 (cell y) = b.1 y := by
    intro y
    by_cases hdeg : IsDegenerate S y
    · rw [b.2 y hdeg]
      rcases hdeg with ⟨m, α, z, hm, rfl⟩
      change ∑ j : Fin (k + 1), c.1 (prismSimplex H₁ (cell (S.map α z)) j) = 0
      apply Finset.sum_eq_zero; intro j _
      have hconst : prismSimplex H₁ (cell (S.map α z)) j =
          ContinuousMap.const (StdSimplex (k + 1)) (constLoop b₀) := by
        ext t
        have hglue : Quot.mk (GeomRealRel S) ⟨⟨k, S.map α z⟩, degenMap j t⟩ =
            Quot.mk (GeomRealRel S) ⟨⟨m, z⟩, SimplexCategory.toTop.map α (degenMap j t)⟩ :=
          Quot.sound (GeomRealRel.glue α z (degenMap j t))
        change H₁ (prismTime j t, Quot.mk (GeomRealRel S) ⟨⟨k, S.map α z⟩, degenMap j t⟩) = constLoop b₀
        rw [hglue]; exact hH₁_lt m hm z _ (prismTime j t)
      rw [hconst, hc_zero]
    · change ∑ j : Fin (k + 1), c.1 (prismSimplex H₁ (cell y) j) = b.1 y
      have hterm : ∀ j : Fin (k + 1), prismSimplex H₁ (cell y) j =
          (g y hdeg).comp (ContinuousMap.prodMk (prismTime j) (degenMap j)) := fun j =>
        ContinuousMap.ext fun t => hH₁_eq y hdeg (prismTime j t) (degenMap j t)
      simp_rw [hterm]
      by_cases hby : b.1 y = 0
      · rw [hby]
        apply Finset.sum_eq_zero; intro j _
        have hconst : (g y hdeg).comp (ContinuousMap.prodMk (prismTime j) (degenMap j)) =
            ContinuousMap.const (StdSimplex (k + 1)) (constLoop b₀) := by
          ext t; simp only [g, if_pos hby]; rfl
        rw [hconst, hc_zero]
      · have hby1 : b.1 y = 1 := by
          generalize hbval : b.1 y = v at hby ⊢
          fin_cases v
          · exact (hby rfl).elim
          · rfl
        rw [hby1, Fin.sum_univ_succ]
        have h0 : (g y hdeg).comp (ContinuousMap.prodMk (prismTime 0) (degenMap 0)) =
            (etaEMLoop (k + 1) b₀).comp (emSimplexMap (oneEMSimplex (k + 1))) := by
          ext t
          change (if b.1 y = 0 then ContinuousMap.const _ (constLoop b₀) else gFundLoop k b₀)
            (prismTime 0 t, degenMap 0 t) = _
          rw [if_neg hby]; exact gFundLoop_prism_zero k b₀ t
        have hrest : ∀ j : Fin k,
            c.1 ((g y hdeg).comp (ContinuousMap.prodMk (prismTime j.succ) (degenMap j.succ))) = 0 := by
          intro j
          have hconst : (g y hdeg).comp (ContinuousMap.prodMk (prismTime j.succ) (degenMap j.succ)) =
              ContinuousMap.const (StdSimplex (k + 1)) (constLoop b₀) := by
            ext t
            change (if b.1 y = 0 then ContinuousMap.const _ (constLoop b₀) else gFundLoop k b₀)
              (prismTime j.succ t, degenMap j.succ t) = _
            rw [if_neg hby]; exact gFundLoop_prism_ne_zero k b₀ j.succ (Fin.succ_ne_zero j) t
          rw [hconst, hc_zero]
        rw [h0, hc_one, Finset.sum_eq_zero (fun j _ => hrest j), add_zero]
  have hrel_exists : ∀ (x : S.obj (k + 1)), ¬ IsDegenerate S x →
      ∃ Hx : C(unitInterval × StdSimplex (k + 1), Z),
        (∀ t, Hx (0, t) = f₁ (Quot.mk (GeomRealRel S) ⟨⟨k + 1, x⟩, t⟩)) ∧
        (∀ t, Hx (1, t) = constLoop b₀) ∧
        (∀ s t, (∃ i : Fin (k + 2), t.1 i = 0) → Hx (s, t) = constLoop b₀) := by
    intro x _hx
    let fx : C(StdSimplex (k + 1), Z) := f₁.comp (cell x)
    apply simplexRelNullOfFreeNull (Nat.succ_pos k) (constLoop b₀) fx
    · intro t ht
      rcases charMapInSkel_mapsTo_bdry S (k + 1) x ht with ⟨m, hm, z, u, hzu⟩
      change f₁ (charMapInSkel S (k + 1) x t).1 = constLoop b₀
      rw [hzu]; exact hf₁_lt m hm z u
    · intro fS hfS
      have hprism_id := congrFun (prism_homotopy_succ H₁ k c.1) (cell x)
      have hc_cb : coboundary Z (k + 1) c.1 = 0 := c.2
      rw [hc_cb, map_zero, add_zero] at hprism_id
      have hH0_comp : H₁.comp (ContinuousMap.prodMk (ContinuousMap.const (GeomReal S) 0)
          (ContinuousMap.id (GeomReal S))) = f := ContinuousMap.ext hH₁_0
      rw [hH0_comp] at hprism_id
      have hface_cell : ∀ i : Fin (k + 2),
          (cell x).comp (faceMap i) = cell (S.map (SimplexCategory.δ i) x) := fun i =>
        ContinuousMap.ext fun t => (Quot.sound (GeomRealRel.glue (SimplexCategory.δ i) x t)).symm
      have hcb_eq : coboundary (GeomReal S) k (prismOp H₁ k c.1) (cell x) = ψ_raw x := by
        change ∑ i : Fin (k + 2), prismOp H₁ k c.1 ((cell x).comp (faceMap i)) = ψ_raw x
        simp_rw [hface_cell, hprism_cell]
        exact congrFun hb_eq x
      have hc_f1 : c.1 (f₁.comp (cell x)) = 0 := by
        have h1_eq : c.1 (f₁.comp (cell x)) + ψ_raw x = ψ_raw x := hprism_id.symm.trans hcb_eq
        have hadd := congrArg (· + ψ_raw x) h1_eq
        dsimp only at hadd
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hadd
        exact hadd
      have hsouth : fS (sphereSouth (k + 1)) = constLoop b₀ := by
        have hbd : stdSimplexVertex0 (k + 1) ∈ stdSimplexBoundary (k + 1) :=
          ⟨Fin.last (k + 1), by simp [stdSimplexVertex0, Fin.ext_iff]⟩
        rw [← stdSimplexToSphere_boundary (k + 1) (stdSimplexVertex0 (k + 1)) hbd]
        have hfS_pt := ContinuousMap.congr_fun hfS (stdSimplexVertex0 (k + 1))
        change fS (stdSimplexToSphere (k + 1) (stdSimplexVertex0 (k + 1))) = fx (stdSimplexVertex0 (k + 1)) at hfS_pt
        rw [hfS_pt]
        rcases charMapInSkel_mapsTo_bdry S (k + 1) x hbd with ⟨m, hm, z, u, hzu⟩
        change f₁ (charMapInSkel S (k + 1) x (stdSimplexVertex0 (k + 1))).1 = constLoop b₀
        rw [hzu]; exact hf₁_lt m hm z u
      have hfS_κ : cohomologyMap fS (k + 1) κ = 0 :=
        sphere_cohom_zero_of_eval_zero_loop ι k b₀ c hc_mk hc_zero hc_one fS hsouth
          (by rw [hfS]; exact hc_f1)
      have hfS_eval : cohomologyMap ((evalLoop (emSpace (k + 2)) b₀).comp (suspMap fS)) (k + 2)
          (ι.ι (k + 2)) = 0 :=
        (cohomologyMap_loopFundClass_eq_zero_iff ι (k + 1) (Nat.succ_pos k) b₀ fS).mp hfS_κ
      exact hpin ι (k + 2) hq b₀ fS hfS_eval
  let g₂ : ∀ (x : S.obj (k + 1)), ¬ IsDegenerate S x → C(unitInterval × StdSimplex (k + 1), Z) :=
    fun x hx => (hrel_exists x hx).choose
  obtain ⟨H₂, hH₂_0, hH₂_lt, hH₂_eq⟩ := geomRealCellHEP S (k + 1) (constLoop b₀) f₁ hf₁_lt g₂
    (fun x hx t => (hrel_exists x hx).choose_spec.1 t)
    (fun x hx s t ht => (hrel_exists x hx).choose_spec.2.2 s t ht)
  let f₂ : C(GeomReal S, Z) :=
    H₂.comp (ContinuousMap.prodMk (ContinuousMap.const (GeomReal S) 1) (ContinuousMap.id (GeomReal S)))
  have hH₂_hom : ContinuousMap.Homotopic f₁ f₂ :=
    ⟨{ toFun := fun p => H₂ p
       continuous_toFun := H₂.continuous
       map_zero_left := hH₂_0
       map_one_left := fun _ => rfl }⟩
  refine ⟨f₂, hH₁_hom.trans hH₂_hom, ?_⟩
  rintro _ ⟨d, hd, x, t, rfl⟩
  by_cases hlt : d < k + 1
  · exact hH₂_lt d hlt x t 1
  · rcases (show k + 1 = d by omega) with rfl
    by_cases hdeg : IsDegenerate S x
    · rcases hdeg with ⟨m, α, z, hm, rfl⟩
      change H₂ (1, Quot.mk (GeomRealRel S) ⟨⟨k + 1, S.map α z⟩, t⟩) = constLoop b₀
      rw [Quot.sound (GeomRealRel.glue α z t)]
      exact hH₂_lt m hm z _ 1
    · change H₂ (1, Quot.mk (GeomRealRel S) ⟨⟨k + 1, x⟩, t⟩) = constLoop b₀
      rw [hH₂_eq x hdeg 1 t]
      exact (hrel_exists x hdeg).choose_spec.2.1 t

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.Basic
