import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerStablePhiSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathTrans

/-!
# Stable-Range Serre Fiber Lifting for `Ψ` (`StableSerreLiftPsi`)

Proves `StableSerreLiftPsi` directly via `exact_fiber_of_evalSuspLoop`:
given `T : KMapTowerPsi S σ ι` and `m ≥ 6`, we define
`z = ∑ i : Fin 3, Sq^{psiCoefDeg i}((emPsiProdProj m i)^* ι_{m + psiDeg i}) ∈ H^{m + 5}(K; ℤ₂)`
on `K = ∏_{j : Fin 3} K(ℤ₂, m + psiDeg j)`.
1. By `T.hkMap`, `hS.natural`, and the Adem relations `Sq^2 Sq^3 = Sq^5 + Sq^4 Sq^1` and
   `Sq^1 Sq^4 = Sq^5`, we have `(T.kMap m _)^* z = 0`.
2. By `hσ.props.susp_sq` and `hS.natural`, `evalSuspLoop z` equals the target fiber sum
   `∑ i : Fin 3, Sq^{psiCoefDeg i}(psiLoopClass m i)`.
3. Applying `exact_fiber_of_evalSuspLoop` yields the required universal class
   `φ ∈ H^{m + 4}(E_m; ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StablePhi.Lift.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerStablePhiSplit
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans

private lemma cohomologyCast_comp_eq {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma cohomologyMap_cast_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by
  subst h; rfl

private lemma susp_cast_eq {S : SteenrodSquareOperations} (σ : SuspensionStructure S)
    {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (x : SingCohomology X a) :
    σ.susp b hb (cohomologyCast h x) =
      cohomologyCast (congrArg (· + 1) h) (σ.susp a ha x) := by
  subst h; rfl

private lemma sq_cast_eq {S : SteenrodSquareOperations} (k : ℕ)
    {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b) (x : SingCohomology X a) :
    S.sq k b (cohomologyCast h x) =
      cohomologyCast (congrArg (· + k) h) (S.sq k a x) := by
  subst h; rfl

private lemma psi_adem_zero {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (m : ℕ) (x : SingCohomology X m) :
    cohomologyCast (by omega : (m + 1) + 4 = (m + 4) + 1) (S.sq 4 (m + 1) (S.sq 1 m x)) +
    cohomologyCast (by omega : (m + 3) + 2 = (m + 4) + 1) (S.sq 2 (m + 3) (S.sq 3 m x)) +
    S.sq 1 (m + 4) (S.sq 4 m x) = 0 := by
  have hadem23 := hS.sq_adem (a := 2) (b := 3) (by omega) (by omega) m x
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hadem23
  have hc0 : ((Nat.choose (3 - 0 - 1) (2 - 2 * 0) : ℕ) : ZMod 2) = 1 := by decide
  have hc1 : ((Nat.choose (3 - 1 - 1) (2 - 2 * 1) : ℕ) : ZMod 2) = 1 := by decide
  have h23 : S.sq 2 (m + 3) (S.sq 3 m x) =
      cohomologyCast (by omega : m + 5 = (m + 3) + 2) (S.sq 5 m x) +
      cohomologyCast (by omega : (m + 1) + 4 = (m + 3) + 2) (S.sq 4 (m + 1) (S.sq 1 m x)) := by
    rw [hadem23]
    simp only [Nat.reduceDiv, Nat.zero_le, ↓reduceDIte, Nat.le_refl, hc0, hc1, one_smul]
    rw [hS.sq_zero]
    rfl
  have hadem14 := hS.sq_adem (a := 1) (b := 4) (by omega) (by omega) m x
  simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hadem14
  have hc14 : ((Nat.choose (4 - 0 - 1) (1 - 2 * 0) : ℕ) : ZMod 2) = 1 := by decide
  have h14 : S.sq 1 (m + 4) (S.sq 4 m x) =
      cohomologyCast (by omega : m + 5 = (m + 4) + 1) (S.sq 5 m x) := by
    rw [hadem14]
    simp only [Nat.le_refl, ↓reduceDIte, hc14, one_smul]
    rw [hS.sq_zero]
    rfl
  rw [h23, h14, map_add, cohomologyCast_comp_eq, cohomologyCast_comp_eq]
  set a := cohomologyCast (by omega : (m + 1) + 4 = (m + 4) + 1) (S.sq 4 (m + 1) (S.sq 1 m x))
  set b := cohomologyCast (by omega : m + 5 = (m + 4) + 1) (S.sq 5 m x)
  have h2a : a + a = 0 := by
    have : (2 : ZMod 2) • a = 0 := by
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_smul]
    simpa [two_smul] using this
  have h2b : b + b = 0 := by
    have : (2 : ZMod 2) • b = 0 := by
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_smul]
    simpa [two_smul] using this
  calc a + (b + a) + b = (a + a) + (b + b) := by abel
    _ = 0 + 0 := by rw [h2a, h2b]
    _ = 0 := add_zero 0

theorem stableSerreLiftPsi : StableSerreLiftPsi := by
  intro S σ hS hσ ι T m hm
  have hm1 : 1 ≤ m := by omega
  have hq : 1 ≤ m + 4 := by omega
  let K := ∀ i : Fin 3, emSpace (m + psiDeg i)
  let kMap : C(emSpace m, K) := T.kMap m hm1
  let y₀ : K := kMap (emBasepoint m)
  let zTerm : Fin 3 → SingCohomology K ((m + 4) + 1) := fun i =>
    cohomologyCast
      (by have := psiDeg_add_psiCoefDeg i; omega : (m + psiDeg i) + psiCoefDeg i = (m + 4) + 1)
      (S.sq (psiCoefDeg i) (m + psiDeg i)
        (cohomologyMap (emPsiProdProj m i) (m + psiDeg i) (ι.ι (m + psiDeg i))))
  let z : SingCohomology K ((m + 4) + 1) := ∑ i : Fin 3, zTerm i
  -- Step 1: `kMap^* z = 0` by `T.hkMap`, `hS.natural`, and `psi_adem_zero`.
  have hkz : cohomologyMap kMap ((m + 4) + 1) z = 0 := by
    have hterm : ∀ i : Fin 3,
        cohomologyMap kMap ((m + 4) + 1) (zTerm i) =
          cohomologyCast
            (by have := psiDeg_add_psiCoefDeg i; omega : (m + psiDeg i) + psiCoefDeg i = (m + 4) + 1)
            (S.sq (psiCoefDeg i) (m + psiDeg i) (S.sq (psiDeg i) m (ι.ι m))) := by
      intro i
      dsimp only [zTerm]
      rw [cohomologyMap_cast_eq]
      congr 1
      rw [← hS.natural]
      congr 1
      have hcomp := LinearMap.congr_fun
        (cohomologyMap_comp (f := kMap) (g := emPsiProdProj m i) (m + psiDeg i))
        (ι.ι (m + psiDeg i))
      simp only [LinearMap.comp_apply] at hcomp
      rw [← hcomp]
      exact T.hkMap m hm1 i
    dsimp only [z]
    rw [map_sum]
    simp_rw [hterm]
    rw [Fin.sum_univ_three]
    simpa [psiDeg, psiCoefDeg, cohomologyCast] using psi_adem_zero hS m (ι.ι m)
  -- Step 2: `evalSuspLoop z` equals the target fiber sum.
  have heval :
      evalSuspLoop S σ y₀ (m + 4) hq z =
        ∑ i : Fin 3,
          cohomologyCast
            (by
              have hsum := psiDeg_add_psiCoefDeg i
              have hpos := psiDeg_pos i
              omega : (m + psiDeg i - 1) + psiCoefDeg i = m + 4)
            (S.sq (psiCoefDeg i) (m + psiDeg i - 1)
              (psiLoopClass S σ ι m hm1 y₀ i)) := by
    dsimp only [z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply (σ.susp (m + 4) hq).injective
    have hlhs :
        σ.susp (m + 4) hq (evalSuspLoop S σ y₀ (m + 4) hq (zTerm i)) =
          cohomologyMap (evalLoop K y₀) ((m + 4) + 1) (zTerm i) :=
      (σ.susp (m + 4) hq).apply_symm_apply _
    rw [hlhs]
    dsimp only [zTerm]
    have hpos := psiDeg_pos i
    have hsum := psiDeg_add_psiCoefDeg i
    have hdeg_i : 1 ≤ m + psiDeg i - 1 := by omega
    rw [cohomologyMap_cast_eq, ← hS.natural]
    have hcomp := LinearMap.congr_fun
      (cohomologyMap_comp (f := evalLoop K y₀) (g := emPsiProdProj m i) (m + psiDeg i))
      (ι.ι (m + psiDeg i))
    simp only [LinearMap.comp_apply] at hcomp
    rw [← hcomp]
    rw [susp_cast_eq σ _ (by omega : 1 ≤ (m + psiDeg i - 1) + psiCoefDeg i) hq]
    have hsusp_sq := hσ.props.susp_sq (psiCoefDeg i) (m + psiDeg i - 1) hdeg_i
      (psiLoopClass S σ ι m hm1 y₀ i)
    have hsusp_inv := congrArg
      (cohomologyCast (by omega : ((m + psiDeg i - 1) + 1) + psiCoefDeg i =
        ((m + psiDeg i - 1) + psiCoefDeg i) + 1)) hsusp_sq
    rw [cohomologyCast_comp_eq] at hsusp_inv
    have hsusp_eq :
        σ.susp ((m + psiDeg i - 1) + psiCoefDeg i) (by omega)
          (S.sq (psiCoefDeg i) (m + psiDeg i - 1) (psiLoopClass S σ ι m hm1 y₀ i)) =
        cohomologyCast (by omega : ((m + psiDeg i - 1) + 1) + psiCoefDeg i =
          ((m + psiDeg i - 1) + psiCoefDeg i) + 1)
          (S.sq (psiCoefDeg i) ((m + psiDeg i - 1) + 1)
            (σ.susp (m + psiDeg i - 1) hdeg_i (psiLoopClass S σ ι m hm1 y₀ i))) := by
      simpa [cohomologyCast] using hsusp_inv
    rw [hsusp_eq, cohomologyCast_comp_eq]
    have hloop :
        σ.susp (m + psiDeg i - 1) hdeg_i (psiLoopClass S σ ι m hm1 y₀ i) =
          cohomologyCast (by omega : m + psiDeg i = (m + psiDeg i - 1) + 1)
            (cohomologyMap ((emPsiProdProj m i).comp (evalLoop K y₀))
              (m + psiDeg i) (ι.ι (m + psiDeg i))) :=
      (σ.susp (m + psiDeg i - 1) hdeg_i).apply_symm_apply _
    rw [hloop, sq_cast_eq, cohomologyCast_comp_eq]
  -- Step 3: Lift `evalSuspLoop z` along `(homotopyFiberIncl kMap (emBasepoint m))^*`.
  obtain ⟨φ, hφ⟩ := exact_fiber_of_evalSuspLoop S σ hS hσ kMap (emBasepoint m) hq z hkz
  exact ⟨φ, hφ.trans heval⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StablePhi.Lift.Basic
