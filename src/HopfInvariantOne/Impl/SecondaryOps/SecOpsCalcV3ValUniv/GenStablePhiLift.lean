import HopfInvariantOne.Specs.SecOpsSysValSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans.PathTrans
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth.Connectivity
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenKMapSusp

/-!
# Stable-Range Serre Lifting and Exactness for Arbitrary Minimal Cycles

Generalizes `CosetExistTowerStablePhi.Lift.Basic.stableSerreLift` and
`CosetExistTowerStablePhi.Exact.Basic.stableSerreKerSubIm` to arbitrary minimal cycles
`(z, N, hN, J, hcut, hrel)` with `2 ≤ N`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenStablePhiLift

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.Chapter2Ext
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsSysValSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.TwoCell
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.Trans
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StableProps.Kunneth
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.Exact.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenKMapSusp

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

private lemma act_cast_eq {S : SteenrodSquareOperations} (α : SteenrodAction S)
    {X : Type} [TopologicalSpace X] (d : ℕ) (a : ↥(steenrodDegreePiece d))
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : SingCohomology X m₁) :
    α.act d a m₂ (cohomologyCast h x) =
      cohomologyCast (congrArg (· + d) h) (α.act d a m₁ x) := by
  subst h; rfl

private lemma relTerm_zero_of_not_mem_support {S : SteenrodSquareOperations}
    {α : SteenrodAction S} (hα : SteenrodActionProps S α)
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N)
    {X : Type} [TopologicalSpace X] (m r : ℕ) (x : SingCohomology X m)
    (hr : r ∉ z.support) :
    relTerm S α z N hN m r x = 0 := by
  have hz0 : z r = 0 := Finsupp.not_mem_support_iff.mp hr
  unfold relTerm
  split_ifs with hle
  · unfold coefActHigh
    have hsub : (⟨z r, (hN r).2⟩ : ↥(steenrodDegreePiece (N - 2 ^ r))) = 0 :=
      Subtype.ext hz0
    rw [hsub, act_zero_elem hα, map_zero]
  · rfl

theorem genStableSerreLift (S : SteenrodSquareOperations) (α : SteenrodAction S)
    (σ : SuspensionStructure S) (hS : SteenrodSquaresAxioms S)
    (hα : SteenrodActionProps S α) (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses)
    (sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r)))
    (z : ℕ →₀ SteenrodAlgebra) (N : ℕ) (hN : FreeHomogDeg z N) (hN_pos : 1 ≤ N)
    (J : ℕ) (hcut : ∀ r : ℕ, J < r → z r = 0) (hrel : RelHolds S α z N hN)
    (T : GenKMapTower S σ ι sqMap J) (m : ℕ) (hm1 : 1 ≤ m) :
    ∃ φ : SingCohomology
        (HomotopyFiber (prodSqMap sqMap m hm1 J) ((prodSqMap sqMap m hm1 J) (emBasepoint m)))
        (m + (N - 1)),
      cohomologyMap (homotopyFiberIncl (prodSqMap sqMap m hm1 J) (emBasepoint m))
          (m + (N - 1)) φ =
        ∑ r : Fin (J + 1),
          if hr : 2 ^ r.1 ≤ N then
            coefActLow S α z N hN m r.1 hr
              (loopClass S σ ι m J hm1 ((prodSqMap sqMap m hm1 J) (emBasepoint m)) r)
          else 0 := by
  have hq : 1 ≤ m + (N - 1) := by omega
  have hq_succ : m + N = (m + (N - 1)) + 1 := by omega
  let K := ∀ r : Fin (J + 1), emSpace (m + 2 ^ r.1)
  let kMap : C(emSpace m, K) := prodSqMap sqMap m hm1 J
  let y₀ : K := kMap (emBasepoint m)
  let zTerm : Fin (J + 1) → SingCohomology K ((m + (N - 1)) + 1) := fun r =>
    if hr : 2 ^ r.1 ≤ N then
      cohomologyCast hq_succ
        (coefActHigh S α z N hN m r.1 hr
          (cohomologyMap (emProdProj m J r) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1))))
    else 0
  let zK : SingCohomology K ((m + (N - 1)) + 1) := ∑ r : Fin (J + 1), zTerm r
  have hkz : cohomologyMap kMap ((m + (N - 1)) + 1) zK = 0 := by
    have hterm : ∀ r : Fin (J + 1),
        cohomologyMap kMap ((m + (N - 1)) + 1) (zTerm r) =
          cohomologyCast hq_succ (relTerm S α z N hN m r.1 (ι.ι m)) := by
      intro r
      dsimp only [zTerm]
      by_cases hr : 2 ^ r.1 ≤ N
      · rw [dif_pos hr, cohomologyMap_cast_eq]
        congr 1
        unfold relTerm
        rw [dif_pos hr]
        unfold coefActHigh
        rw [cohomologyMap_cast_eq]
        congr 1
        rw [← hα.act_natural]
        congr 1
        have hcomp := LinearMap.congr_fun
          (HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp (f := kMap) (g := emProdProj m J r) (m + 2 ^ r.1))
          (ι.ι (m + 2 ^ r.1))
        simp only [LinearMap.comp_apply] at hcomp
        rw [← hcomp]
        exact T.hkMap m hm1 r
      · rw [dif_neg hr, map_zero]
        unfold relTerm
        rw [dif_neg hr, map_zero]
    dsimp only [zK]
    rw [map_sum]
    simp_rw [hterm, ← map_sum]
    have hsum_fin :
        (∑ r : Fin (J + 1), relTerm S α z N hN m r.1 (ι.ι m)) =
          ∑ r ∈ Finset.range (J + 1), relTerm S α z N hN m r (ι.ι m) :=
      Fin.sum_univ_eq_sum_range (fun r => relTerm S α z N hN m r (ι.ι m)) (J + 1)
    have hsub : z.support ⊆ Finset.range (J + 1) := by
      intro r hr
      rw [Finset.mem_range]
      by_contra hlt
      exact Finsupp.mem_support_iff.mp hr (hcut r (by omega))
    have hsum_eq :
        (∑ r ∈ Finset.range (J + 1), relTerm S α z N hN m r (ι.ι m)) =
          ∑ r ∈ z.support, relTerm S α z N hN m r (ι.ι m) := by
      symm
      exact Finset.sum_subset hsub fun r _ hr_not =>
        relTerm_zero_of_not_mem_support hα z N hN m r (ι.ι m) hr_not
    rw [hsum_fin, hsum_eq, hrel m (ι.ι m), map_zero]
  have heval :
      evalSuspLoop S σ y₀ (m + (N - 1)) hq zK =
        ∑ r : Fin (J + 1),
          if hr : 2 ^ r.1 ≤ N then
            coefActLow S α z N hN m r.1 hr (loopClass S σ ι m J hm1 y₀ r)
          else 0 := by
    dsimp only [zK]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [zTerm]
    by_cases hr : 2 ^ r.1 ≤ N
    · rw [dif_pos hr, dif_pos hr]
      apply (σ.susp (m + (N - 1)) hq).injective
      have hlhs :
          σ.susp (m + (N - 1)) hq
            (evalSuspLoop S σ y₀ (m + (N - 1)) hq
              (cohomologyCast hq_succ
                (coefActHigh S α z N hN m r.1 hr
                  (cohomologyMap (emProdProj m J r) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)))))) =
          cohomologyMap (evalLoop K y₀) ((m + (N - 1)) + 1)
            (cohomologyCast hq_succ
              (coefActHigh S α z N hN m r.1 hr
                (cohomologyMap (emProdProj m J r) (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1))))) :=
        (σ.susp (m + (N - 1)) hq).apply_symm_apply _
      rw [hlhs]
      unfold coefActHigh coefActLow
      have h2pos : 0 < 2 ^ r.1 := Nat.two_pow_pos r.1
      have hdeg_r : 1 ≤ m + 2 ^ r.1 - 1 := by omega
      rw [cohomologyMap_cast_eq, cohomologyMap_cast_eq, cohomologyCast_comp_eq,
          ← hα.act_natural]
      have hcomp := LinearMap.congr_fun
        (HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp (f := evalLoop K y₀) (g := emProdProj m J r) (m + 2 ^ r.1))
        (ι.ι (m + 2 ^ r.1))
      simp only [LinearMap.comp_apply] at hcomp
      rw [← hcomp]
      rw [susp_cast_eq σ _ (by omega : 1 ≤ (m + 2 ^ r.1 - 1) + (N - 2 ^ r.1)) hq]
      have hsusp_act := susp_act hα hσ.props (N - 2 ^ r.1) ⟨z r.1, (hN r.1).2⟩
        (m + 2 ^ r.1 - 1) hdeg_r (loopClass S σ ι m J hm1 y₀ r)
      have hsusp_inv := congrArg
        (cohomologyCast (by omega : ((m + 2 ^ r.1 - 1) + 1) + (N - 2 ^ r.1) =
          ((m + 2 ^ r.1 - 1) + (N - 2 ^ r.1)) + 1)) hsusp_act
      rw [cohomologyCast_comp_eq] at hsusp_inv
      have hsusp_eq :
          σ.susp ((m + 2 ^ r.1 - 1) + (N - 2 ^ r.1)) (by omega)
            (α.act (N - 2 ^ r.1) ⟨z r.1, (hN r.1).2⟩ (m + 2 ^ r.1 - 1)
              (loopClass S σ ι m J hm1 y₀ r)) =
          cohomologyCast (by omega : ((m + 2 ^ r.1 - 1) + 1) + (N - 2 ^ r.1) =
            ((m + 2 ^ r.1 - 1) + (N - 2 ^ r.1)) + 1)
            (α.act (N - 2 ^ r.1) ⟨z r.1, (hN r.1).2⟩ ((m + 2 ^ r.1 - 1) + 1)
              (σ.susp (m + 2 ^ r.1 - 1) hdeg_r (loopClass S σ ι m J hm1 y₀ r))) := by
        simpa [cohomologyCast] using hsusp_inv
      rw [hsusp_eq, cohomologyCast_comp_eq]
      have hloop :
          σ.susp (m + 2 ^ r.1 - 1) hdeg_r (loopClass S σ ι m J hm1 y₀ r) =
            cohomologyCast (by omega : m + 2 ^ r.1 = (m + 2 ^ r.1 - 1) + 1)
              (cohomologyMap ((emProdProj m J r).comp (evalLoop K y₀))
                (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1))) :=
        (σ.susp (m + 2 ^ r.1 - 1) hdeg_r).apply_symm_apply _
      rw [hloop, act_cast_eq, cohomologyCast_comp_eq]
    · rw [dif_neg hr, dif_neg hr, map_zero]
  obtain ⟨φ, hφ⟩ := exact_fiber_of_evalSuspLoop S σ hS hσ kMap (emBasepoint m) hq zK hkz
  exact ⟨φ, hφ.trans heval⟩

theorem genStableSerreKerSubIm
    (sqMap : ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℕ), C(emSpace m, emSpace (m + 2 ^ r)))
    (N J : ℕ) (hN2 : 2 ≤ N) (m : ℕ) (hm : N + 1 ≤ m)
    (x : SingCohomology
      (HomotopyFiber (prodSqMap sqMap m (by omega) J)
        ((prodSqMap sqMap m (by omega) J) (emBasepoint m))) (m + (N - 1)))
    (hx : cohomologyMap (homotopyFiberIncl (prodSqMap sqMap m (by omega) J) (emBasepoint m))
      (m + (N - 1)) x = 0) :
    ∃ b : SingCohomology (emSpace m) (m + (N - 1)),
      cohomologyMap (homotopyFiberProj (prodSqMap sqMap m (by omega) J)
        ((prodSqMap sqMap m (by omega) J) (emBasepoint m))) (m + (N - 1)) b = x := by
  have hm1 : 1 ≤ m := by omega
  have hn : 1 ≤ m - 1 := by omega
  let kMap := prodSqMap sqMap m hm1 J
  let x₀ := emBasepoint m
  let b₀ := kMap x₀
  let E := HomotopyFiber kMap b₀
  let p := homotopyFiberProj kMap b₀
  let F : Set E := p ⁻¹' {x₀}
  have hB : IsNConnected (m - 1) (emSpace m) := isNConnected_emSpace m hm1
  have hK : IsNConnected (m - 1) (∀ r : Fin (J + 1), emSpace (m + 2 ^ r.1)) := by
    refine isNConnected_pi (fun r => ?_)
    have hpow : 1 ≤ 2 ^ r.1 := Nat.two_pow_pos r.1
    exact isNConnected_mono (by omega : m - 1 ≤ m + 2 ^ r.1 - 1)
      (isNConnected_emSpace (m + 2 ^ r.1) (by omega))
  let toLoop : C(↥F, HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace
      (∀ r : Fin (J + 1), emSpace (m + 2 ^ r.1)) b₀) :=
    ⟨fun e => ⟨e.1.1.2, ⟨e.1.2.1, e.1.2.2.trans (congrArg kMap e.2)⟩⟩,
     (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  have hfact : (homotopyFiberIncl kMap x₀).comp toLoop = subtypeIncl F := by
    apply ContinuousMap.ext; intro e
    apply Subtype.ext; apply Prod.ext
    · exact e.2.symm
    · rfl
  have hx_F : cohomologyMap (subtypeIncl F) (m + (N - 1)) x = 0 := by
    rw [← hfact, HopfInvariantOne.Impl.Cohomology.SphereCoho.cohomologyMap_comp, LinearMap.comp_apply, hx, map_zero]
  have hx_mem : x ∈ LinearMap.range (relToAbsMap E F (m + (N - 1))) := by
    rw [les_range_relToAbs HopfInvariantOne.Impl.Cohomology.PairLES.bundle E F (m + (N - 1)),
      LinearMap.mem_ker]
    exact hx_F
  obtain ⟨u, hu⟩ := hx_mem
  have hq_eq : m + (N - 1) = (m + (N - 2)) + 1 := by omega
  have hq_le : (m + (N - 2)) + 1 ≤ 2 * (m - 1) := by omega
  have hsurj : Function.Surjective
      (relCohomologyMap p (Set.mapsTo_preimage p {x₀}) (m + (N - 1))) := by
    rw [hq_eq]
    exact homotopyFiberProj_relCohomologyMap_surjective (m - 1) hn hB hK kMap x₀ hq_le
  obtain ⟨v, hv⟩ := hsurj u
  refine ⟨relToAbsMap (emSpace m) {x₀} (m + (N - 1)) v, ?_⟩
  have hnat : ∀ (q : ℕ) (w : RelSingCohomology (emSpace m) {x₀} q),
      cohomologyMap p q (relToAbsMap (emSpace m) {x₀} q w) =
      relToAbsMap E F q (relCohomologyMap p (Set.mapsTo_preimage p {x₀}) q w) := by
    intro q w
    cases q with
    | zero => rfl
    | succ r =>
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rfl
  rw [hnat (m + (N - 1)) v, hv, hu]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3ValUniv.GenStablePhiLift
