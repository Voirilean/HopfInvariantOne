import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSerreSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.TwoCell.LES
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathTrans

/-!
# Adams §4.3 Lemma 4.3.1: Serre Fiber Lifts `θ₀, θ₁, θ₂` and `ker(incl*) ⊆ im(proj*)`

Proves `Lemma431StableSerreLifts` for the universal two-stage Postnikov fibration
`F → E_{Ψ,14} → K(ℤ₂, 14)` classifying `(Sq^1, Sq^3, Sq^4)` on `K(ℤ₂, 14)`:
1. Lifts `Sq^1(v₀) ∈ H^{15}(F)`, `Sq^1(v₁) ∈ H^{17}(F)`, and `Sq^7(v₁) + Sq^6(v₂) ∈ H^{23}(F)`
   along `incl^*` via `exact_fiber_of_evalSuspLoop` and the Adem relations
   `Sq^1 Sq^1 = 0`, `Sq^1 Sq^3 = 0`, `Sq^7 Sq^3 + Sq^6 Sq^4 = 0`.
2. Proves `ker(incl*) ⊆ im(proj*)` in `H^{24}(E_{Ψ,14}; ℤ₂)` via the stable-range Serre
   relative surjectivity theorem `homotopyFiberProj_relCohomologyMap_surjective` (`n = 13`,
   `24 = 23 + 1 ≤ 2 * 13`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.Lifts.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSerreSplit
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans

private lemma cohomologyCast_comp' {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  cases h1
  cases h2
  rfl

private lemma cohomologyMap_cast' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by
  cases h
  rfl

private lemma cohomologyMap_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (x : SingCohomology Z n) :
    cohomologyMap f n (cohomologyMap g n x) = cohomologyMap (g.comp f) n x := by
  rw [cohomologyMap_comp, LinearMap.comp_apply]

private lemma sq_cohomologyCast (S : SteenrodSquareOperations) (r : ℕ)
    {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b) (x : SingCohomology X a) :
    S.sq r b (cohomologyCast h x) = cohomologyCast (by omega : a + r = b + r) (S.sq r a x) := by
  cases h
  rfl

private lemma evalSuspLoop_sq_proj
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (b₀ : ∀ j : Fin 3, emSpace (14 + psiDeg j))
    (i : Fin 3) (r q : ℕ) (hq : 1 ≤ q)
    (hdeg : (14 + psiDeg i) + r = q + 1)
    (hdeg' : (14 + psiDeg i - 1) + r = q) :
    evalSuspLoop S σ b₀ q hq
      (cohomologyCast hdeg
        (S.sq r (14 + psiDeg i)
          (cohomologyMap (emPsiProdProj 14 i) (14 + psiDeg i) (ι.ι (14 + psiDeg i))))) =
      cohomologyCast hdeg'
        (S.sq r (14 + psiDeg i - 1)
          (psiLoopClass S σ ι 14 (by omega) b₀ i)) := by
  subst hdeg'
  apply (σ.susp ((14 + psiDeg i - 1) + r) hq).injective
  change σ.susp _ hq ((σ.susp _ hq).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  have hpos : 1 ≤ psiDeg i := psiDeg_pos i
  have hm1 : 1 ≤ 14 + psiDeg i - 1 := by omega
  have hcast_rfl : cohomologyCast rfl
      (S.sq r (14 + psiDeg i - 1) (psiLoopClass S σ ι 14 (by omega) b₀ i)) =
      S.sq r (14 + psiDeg i - 1) (psiLoopClass S σ ι 14 (by omega) b₀ i) := by
    simp [cohomologyCast]
  rw [hcast_rfl]
  have hsusp := hσ.props.susp_sq r (14 + psiDeg i - 1) hm1
    (psiLoopClass S σ ι 14 (by omega) b₀ i)
  have hloop : σ.susp (14 + psiDeg i - 1) hm1 (psiLoopClass S σ ι 14 (by omega) b₀ i) =
      cohomologyCast (by omega : 14 + psiDeg i = (14 + psiDeg i - 1) + 1)
        (cohomologyMap
          ((emPsiProdProj 14 i).comp (evalLoop (∀ j : Fin 3, emSpace (14 + psiDeg j)) b₀))
          (14 + psiDeg i) (ι.ι (14 + psiDeg i))) := by
    unfold psiLoopClass
    exact (σ.susp (14 + psiDeg i - 1) hm1).apply_symm_apply _
  rw [hloop, sq_cohomologyCast S r] at hsusp
  have hsusp' := congrArg
    (cohomologyCast (by omega : (14 + psiDeg i - 1) + 1 + r = (14 + psiDeg i - 1) + r + 1)) hsusp
  rw [cohomologyCast_comp', cohomologyCast_comp'] at hsusp'
  have hleft : cohomologyCast
      (by omega : (14 + psiDeg i - 1) + r + 1 = (14 + psiDeg i - 1) + r + 1)
      (σ.susp ((14 + psiDeg i - 1) + r) hq
        (S.sq r (14 + psiDeg i - 1) (psiLoopClass S σ ι 14 (by omega) b₀ i))) =
      σ.susp ((14 + psiDeg i - 1) + r) hq
        (S.sq r (14 + psiDeg i - 1) (psiLoopClass S σ ι 14 (by omega) b₀ i)) := by
    simp [cohomologyCast]
  rw [hleft] at hsusp'
  rw [hsusp']
  rw [cohomologyMap_cast', ← hS.natural, cohomologyMap_comp_apply]

private lemma sq1_sq1_zero (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    S.sq 1 (n + 1) (S.sq 1 n x) = 0 := by
  have h := hS.sq_adem (a := 1) (b := 1) (by omega) (by omega) n x
  rw [show Finset.range (1 / 2 + 1) = Finset.range 1 from rfl] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hc : ((Nat.choose (1 - 0 - 1) (1 - 2 * 0) : ℕ) : ZMod 2) = 0 := by decide
  simpa [hc] using h

private lemma sq1_sq3_zero (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    S.sq 1 (n + 3) (S.sq 3 n x) = 0 := by
  have h := hS.sq_adem (a := 1) (b := 3) (by omega) (by omega) n x
  rw [show Finset.range (1 / 2 + 1) = Finset.range 1 from rfl] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hc : (2 : ZMod 2) = 0 := by decide
  simpa [hc] using h

private lemma sq6_sq4_eq_sq7_sq3 (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    S.sq 6 (n + 4) (S.sq 4 n x) =
      cohomologyCast (by omega : (n + 3) + 7 = (n + 4) + 6) (S.sq 7 (n + 3) (S.sq 3 n x)) := by
  have h := hS.sq_adem (a := 6) (b := 4) (by omega) (by omega) n x
  rw [show Finset.range (6 / 2 + 1) = Finset.range 4 from rfl] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hc0 : ((Nat.choose (4 - 0 - 1) (6 - 2 * 0) : ℕ) : ZMod 2) = 0 := by decide
  have hc1 : ((Nat.choose (4 - 1 - 1) (6 - 2 * 1) : ℕ) : ZMod 2) = 0 := by decide
  have hc2 : ((Nat.choose (4 - 2 - 1) (6 - 2 * 2) : ℕ) : ZMod 2) = 0 := by decide
  have hc3 : ((Nat.choose (4 - 3 - 1) (6 - 2 * 3) : ℕ) : ZMod 2) = 1 := by decide
  simpa [hc0, hc1, hc2, hc3] using h

/-- Main target theorem (`M10M_SQFAM_COSET_BASE_K3_PSI_L431_STABLE_SERRE_LIFTS`). -/
theorem lemma431StableSerreLifts : Lemma431StableSerreLifts := by
  intro S σ hS hσ ι ψ
  let U := ψ.univ 14 (by omega)
  let k := U.kMap
  let x₀ := emBasepoint 14
  let b₀ := k x₀
  let K := ∀ j : Fin 3, emSpace (14 + psiDeg j)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Lift θ₀ ∈ H¹⁵(E_{Ψ,14}) restricting to Sq¹(v₀)
    have hdeg0 : (14 + psiDeg 0) + 1 = 15 + 1 := by decide
    let z₀ : SingCohomology K (15 + 1) :=
      cohomologyCast hdeg0
        (S.sq 1 (14 + psiDeg 0)
          (cohomologyMap (emPsiProdProj 14 0) (14 + psiDeg 0) (ι.ι (14 + psiDeg 0))))
    have hkz₀ : cohomologyMap k (15 + 1) z₀ = 0 := by
      dsimp only [z₀]
      rw [cohomologyMap_cast', ← hS.natural, cohomologyMap_comp_apply, U.hkMap 0]
      have h0 : S.sq 1 (14 + 1) (S.sq 1 14 (ι.ι 14)) = 0 := sq1_sq1_zero S hS 14 (ι.ι 14)
      change cohomologyCast hdeg0 (S.sq 1 (14 + 1) (S.sq 1 14 (ι.ι 14))) = 0
      rw [h0, map_zero]
    obtain ⟨θ₀, hθ₀⟩ := exact_fiber_of_evalSuspLoop S σ hS hσ k x₀ (q := 15) (by omega) z₀ hkz₀
    refine ⟨θ₀, ?_⟩
    rw [hθ₀]
    exact evalSuspLoop_sq_proj S σ hS hσ ι b₀ 0 1 15 (by omega) hdeg0 deg_psi0
  · -- Lift θ₁ ∈ H¹⁷(E_{Ψ,14}) restricting to Sq¹(v₁)
    have hdeg1 : (14 + psiDeg 1) + 1 = 17 + 1 := by decide
    let z₁ : SingCohomology K (17 + 1) :=
      cohomologyCast hdeg1
        (S.sq 1 (14 + psiDeg 1)
          (cohomologyMap (emPsiProdProj 14 1) (14 + psiDeg 1) (ι.ι (14 + psiDeg 1))))
    have hkz₁ : cohomologyMap k (17 + 1) z₁ = 0 := by
      dsimp only [z₁]
      rw [cohomologyMap_cast', ← hS.natural, cohomologyMap_comp_apply, U.hkMap 1]
      have h1 : S.sq 1 (14 + 3) (S.sq 3 14 (ι.ι 14)) = 0 := sq1_sq3_zero S hS 14 (ι.ι 14)
      change cohomologyCast hdeg1 (S.sq 1 (14 + 3) (S.sq 3 14 (ι.ι 14))) = 0
      rw [h1, map_zero]
    obtain ⟨θ₁, hθ₁⟩ := exact_fiber_of_evalSuspLoop S σ hS hσ k x₀ (q := 17) (by omega) z₁ hkz₁
    refine ⟨θ₁, ?_⟩
    rw [hθ₁]
    exact evalSuspLoop_sq_proj S σ hS hσ ι b₀ 1 1 17 (by omega) hdeg1 deg_psi1
  · -- Lift θ₂ ∈ H²³(E_{Ψ,14}) restricting to Sq⁷(v₁) + Sq⁶(v₂)
    have hdeg1_7 : (14 + psiDeg 1) + 7 = 23 + 1 := by decide
    have hdeg2_6 : (14 + psiDeg 2) + 6 = 23 + 1 := by decide
    let z₂a : SingCohomology K (23 + 1) :=
      cohomologyCast hdeg1_7
        (S.sq 7 (14 + psiDeg 1)
          (cohomologyMap (emPsiProdProj 14 1) (14 + psiDeg 1) (ι.ι (14 + psiDeg 1))))
    let z₂b : SingCohomology K (23 + 1) :=
      cohomologyCast hdeg2_6
        (S.sq 6 (14 + psiDeg 2)
          (cohomologyMap (emPsiProdProj 14 2) (14 + psiDeg 2) (ι.ι (14 + psiDeg 2))))
    have hkz₂ : cohomologyMap k (23 + 1) (z₂a + z₂b) = 0 := by
      rw [map_add]
      dsimp only [z₂a, z₂b]
      rw [cohomologyMap_cast', cohomologyMap_cast', ← hS.natural, ← hS.natural,
        cohomologyMap_comp_apply, cohomologyMap_comp_apply, U.hkMap 1, U.hkMap 2]
      change cohomologyCast (by decide : (14 + 3) + 7 = 23 + 1) (S.sq 7 (14 + 3) (S.sq 3 14 (ι.ι 14))) +
        cohomologyCast (by decide : (14 + 4) + 6 = 23 + 1) (S.sq 6 (14 + 4) (S.sq 4 14 (ι.ι 14))) = 0
      rw [sq6_sq4_eq_sq7_sq3 S hS 14 (ι.ι 14), cohomologyCast_comp']
      rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
    obtain ⟨θ₂, hθ₂⟩ :=
      exact_fiber_of_evalSuspLoop S σ hS hσ k x₀ (q := 23) (by omega) (z₂a + z₂b) hkz₂
    refine ⟨θ₂, ?_⟩
    rw [hθ₂, map_add]
    rw [evalSuspLoop_sq_proj S σ hS hσ ι b₀ 1 7 23 (by omega) hdeg1_7 deg_psi1_7,
      evalSuspLoop_sq_proj S σ hS hσ ι b₀ 2 6 23 (by omega) hdeg2_6 deg_psi2_6]
  · -- ker(incl*) ⊆ im(proj*) in H²⁴(E_{Ψ,14}; ℤ₂)
    intro D hD
    let E := HomotopyFiber k b₀
    let p := homotopyFiberProj k b₀
    let F : Set E := p ⁻¹' {x₀}
    have hB : IsNConnected 13 (emSpace 14) := isNConnected_emSpace 14 (by omega)
    have hK : IsNConnected 13 K := by
      refine isNConnected_pi (fun j => ?_)
      have hpos : 1 ≤ psiDeg j := psiDeg_pos j
      exact isNConnected_mono (by omega : 13 ≤ 14 + psiDeg j - 1)
        (isNConnected_emSpace (14 + psiDeg j) (by omega))
    let toLoop : C(↥F, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace K b₀) :=
      ⟨fun e => ⟨e.1.1.2, ⟨e.1.2.1, e.1.2.2.trans (congrArg k e.2)⟩⟩,
       (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
    have hfact : (homotopyFiberIncl k x₀).comp toLoop = subtypeIncl F := by
      apply ContinuousMap.ext; intro e
      apply Subtype.ext; apply Prod.ext
      · exact e.2.symm
      · rfl
    have hD_F : cohomologyMap (subtypeIncl F) 24 D = 0 := by
      rw [← hfact, cohomologyMap_comp, LinearMap.comp_apply, hD, map_zero]
    have hD_mem : D ∈ LinearMap.range (relToAbsMap E F 24) := by
      rw [les_range_relToAbs HopfInvariantOne.Impl.Cohomology.PairLES.bundle E F 24,
        LinearMap.mem_ker]
      exact hD_F
    obtain ⟨u, hu⟩ := hD_mem
    have hsurj : Function.Surjective
        (relCohomologyMap p (Set.mapsTo_preimage p {x₀}) 24) :=
      homotopyFiberProj_relCohomologyMap_surjective 13 (by omega) hB hK k x₀ (r := 23) (by omega)
    obtain ⟨v, hv⟩ := hsurj u
    refine ⟨relToAbsMap (emSpace 14) {x₀} 24 v, ?_⟩
    have hnat : ∀ (q : ℕ) (w : RelSingCohomology (emSpace 14) {x₀} q),
        cohomologyMap p q (relToAbsMap (emSpace 14) {x₀} q w) =
        relToAbsMap E F q (relCohomologyMap p (Set.mapsTo_preimage p {x₀}) q w) := by
      intro q w
      cases q with
      | zero => rfl
      | succ r =>
        obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ w
        rfl
    symm
    rw [hnat 24 v, hv, hu]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.Lifts.Basic
