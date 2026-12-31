import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Compat.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Prim.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Indep.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Compat.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Prim.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Indep.Basic

noncomputable section

private lemma add_self_z2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h : (2 : ZMod 2) • x = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_smul]
  rwa [two_smul] at h

private lemma sub_eq_add_z2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  have h : y + y = 0 := add_self_z2 y
  have hneg : -y = y := neg_eq_iff_add_eq_zero.mpr h
  rw [sub_eq_add_neg, hneg]

private lemma cohomologyCast_comp' {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma cupProduct_cohomologyCast_right {X : Type} [TopologicalSpace X]
    {a b b' : ℕ} (h : b = b') (x : SingCohomology X a) (y : SingCohomology X b) :
    cupProduct a b' x (cohomologyCast h y) =
      cohomologyCast (congrArg (a + ·) h) (cupProduct a b x y) := by
  subst h; rfl

private lemma cohomologyCast_eq_iff {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b)
    (x : SingCohomology X a) (y : SingCohomology X b) :
    cohomologyCast h x = y ↔ x = cohomologyCast h.symm y := by
  subst h; rfl

private lemma cohomologyMap_cast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by
  subst h; rfl

private lemma cupPowEven_one {X : Type} [TopologicalSpace X] (u : SingCohomology X 2) :
    cohomologyCast (by norm_num : 2 * 1 = 2) (cupPowEven u 1) = u := by
  simp only [cupPowEven]
  rw [cohomologyCast_comp']
  exact (cupProduct_one X 2 u).2

private lemma cupPowEven_two {X : Type} [TopologicalSpace X] (u : SingCohomology X 2) :
    cohomologyCast (by norm_num : 2 * 2 = 4) (cupPowEven u 2) = cupProduct 2 2 u u := by
  have h1 : cupPowEven u 1 = cohomologyCast (by norm_num : 2 = 2 * 1) u :=
    (cohomologyCast_eq_iff _ _ _).mp (cupPowEven_one u)
  change cohomologyCast (by norm_num : 2 * 2 = 4)
    (cohomologyCast _ (cupProduct 2 (2 * 1) u (cupPowEven u 1))) = _
  rw [h1, cupProduct_cohomologyCast_right, cohomologyCast_comp', cohomologyCast_comp']
  rfl

private lemma cupPowEven_three {X : Type} [TopologicalSpace X] (u : SingCohomology X 2) :
    cohomologyCast (by norm_num : 2 * 3 = 6) (cupPowEven u 3) =
      cupProduct 2 4 u (cupProduct 2 2 u u) := by
  have h2 : cupPowEven u 2 = cohomologyCast (by norm_num : 4 = 2 * 2) (cupProduct 2 2 u u) :=
    (cohomologyCast_eq_iff _ _ _).mp (cupPowEven_two u)
  change cohomologyCast (by norm_num : 2 * 3 = 6)
    (cohomologyCast _ (cupProduct 2 (2 * 2) u (cupPowEven u 2))) = _
  rw [h2, cupProduct_cohomologyCast_right, cohomologyCast_comp', cohomologyCast_comp']
  rfl

private lemma evalLoop_comp_suspMap_loopMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x₀ : X) :
    (evalLoop Y (f x₀)).comp (suspMap (loopMap f x₀)) = f.comp (evalLoop X x₀) := by
  ext z
  refine Quot.inductionOn z ?_
  rintro ⟨γ, t⟩
  dsimp [evalLoop, suspMap, loopMap]

private lemma psiLoopV6_fiber_restr
    {S : SteenrodSquareOperations} {σ : SuspensionStructure S}
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    cohomologyMap (psiOmegaFiberIncl S σ ι ψ) 6 (psiLoopV6 S σ ι ψ) =
      S.sq 2 4 (psiOmegaFiberClass S σ ι ψ 1) +
        S.sq 1 5 (psiOmegaFiberClass S σ ι ψ 2) := by
  apply (σ.susp 6 (by decide)).injective
  rw [hσ.natural (psiOmegaFiberIncl S σ ι ψ) 6 (by decide) (psiLoopV6 S σ ι ψ)]
  unfold psiLoopV6
  rw [(σ.susp 6 (by decide)).apply_symm_apply]
  rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
  change cohomologyMap
      ((evalLoop (psiE3 S σ ι ψ)
          (homotopyFiberIncl (ψ.univ 3 (by decide)).kMap (emBasepoint 3) (psiFiber3Base S σ ι ψ))).comp
        (suspMap (loopMap (homotopyFiberIncl (ψ.univ 3 (by decide)).kMap (emBasepoint 3))
          (psiFiber3Base S σ ι ψ)))) 7 (ψ.univ 3 (by decide)).φ = _
  rw [evalLoop_comp_suspMap_loopMap, cohomologyMap_comp, LinearMap.comp_apply]
  rw [(ψ.univ 3 (by decide)).hφ_fiber]
  rw [map_sum, Fin.sum_univ_three]
  have hterm0 :
      cohomologyMap (evalLoop (psiFiber3 S σ ι ψ) (psiFiber3Base S σ ι ψ)) 7
        (cohomologyCast (by decide : (3 + psiDeg 0 - 1) + psiCoefDeg 0 = 3 + 4)
          (S.sq (psiCoefDeg 0) (3 + psiDeg 0 - 1)
            (psiLoopClass S σ ι 3 (by decide) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3)) 0))) =
        0 := by
    rw [cohomologyMap_cast, ← hS.natural]
    have hev : cohomologyMap (evalLoop (psiFiber3 S σ ι ψ) (psiFiber3Base S σ ι ψ)) 3
        (psiLoopClass S σ ι 3 (by decide) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3)) 0) =
        σ.susp 2 (by decide) (psiOmegaFiberClass S σ ι ψ 0) := by
      unfold psiOmegaFiberClass
      simp only [psiDeg]
      rw [(σ.susp 2 (by decide)).apply_symm_apply]
      rfl
    change cohomologyCast (by decide : 3 + 4 = 7)
      (S.sq 4 3 (cohomologyMap (evalLoop (psiFiber3 S σ ι ψ) (psiFiber3Base S σ ι ψ)) 3
        (psiLoopClass S σ ι 3 (by decide) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3)) 0))) = 0
    rw [hev, ← hσ.props.susp_sq 4 2 (by decide) (psiOmegaFiberClass S σ ι ψ 0)]
    rw [hS.sq_instability 4 (n := 2) (psiOmegaFiberClass S σ ι ψ 0) (by decide)]
    simp
  have hterm1 :
      cohomologyMap (evalLoop (psiFiber3 S σ ι ψ) (psiFiber3Base S σ ι ψ)) 7
        (cohomologyCast (by decide : (3 + psiDeg 1 - 1) + psiCoefDeg 1 = 3 + 4)
          (S.sq (psiCoefDeg 1) (3 + psiDeg 1 - 1)
            (psiLoopClass S σ ι 3 (by decide) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3)) 1))) =
        σ.susp 6 (by decide) (S.sq 2 4 (psiOmegaFiberClass S σ ι ψ 1)) := by
    rw [cohomologyMap_cast, ← hS.natural]
    have hev : cohomologyMap (evalLoop (psiFiber3 S σ ι ψ) (psiFiber3Base S σ ι ψ)) 5
        (psiLoopClass S σ ι 3 (by decide) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3)) 1) =
        σ.susp 4 (by decide) (psiOmegaFiberClass S σ ι ψ 1) := by
      unfold psiOmegaFiberClass
      simp only [psiDeg]
      rw [(σ.susp 4 (by decide)).apply_symm_apply]
      rfl
    change cohomologyCast (by decide : 5 + 2 = 7)
      (S.sq 2 5 (cohomologyMap (evalLoop (psiFiber3 S σ ι ψ) (psiFiber3Base S σ ι ψ)) 5
        (psiLoopClass S σ ι 3 (by decide) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3)) 1))) = _
    rw [hev, ← hσ.props.susp_sq 2 4 (by decide) (psiOmegaFiberClass S σ ι ψ 1)]
    rw [cohomologyCast_comp']; rfl
  have hterm2 :
      cohomologyMap (evalLoop (psiFiber3 S σ ι ψ) (psiFiber3Base S σ ι ψ)) 7
        (cohomologyCast (by decide : (3 + psiDeg 2 - 1) + psiCoefDeg 2 = 3 + 4)
          (S.sq (psiCoefDeg 2) (3 + psiDeg 2 - 1)
            (psiLoopClass S σ ι 3 (by decide) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3)) 2))) =
        σ.susp 6 (by decide) (S.sq 1 5 (psiOmegaFiberClass S σ ι ψ 2)) := by
    rw [cohomologyMap_cast, ← hS.natural]
    have hev : cohomologyMap (evalLoop (psiFiber3 S σ ι ψ) (psiFiber3Base S σ ι ψ)) 6
        (psiLoopClass S σ ι 3 (by decide) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3)) 2) =
        σ.susp 5 (by decide) (psiOmegaFiberClass S σ ι ψ 2) := by
      unfold psiOmegaFiberClass
      simp only [psiDeg]
      rw [(σ.susp 5 (by decide)).apply_symm_apply]
      rfl
    change cohomologyCast (by decide : 6 + 1 = 7)
      (S.sq 1 6 (cohomologyMap (evalLoop (psiFiber3 S σ ι ψ) (psiFiber3Base S σ ι ψ)) 6
        (psiLoopClass S σ ι 3 (by decide) ((ψ.univ 3 (by decide)).kMap (emBasepoint 3)) 2))) = _
    rw [hev, ← hσ.props.susp_sq 1 5 (by decide) (psiOmegaFiberClass S σ ι ψ 2)]
    rw [cohomologyCast_comp']; rfl
  rw [hterm0, hterm1, hterm2, zero_add, map_add]

private def rcop {X : Type} [TopologicalSpace X] (μ : C(X × X, X)) (n : ℕ)
    (x : SingCohomology X n) : SingCohomology (X × X) n :=
  cohomologyMap μ n x -
    (cohomologyMap ContinuousMap.fst n x + cohomologyMap ContinuousMap.snd n x)

private lemma rcop_add {X : Type} [TopologicalSpace X] (μ : C(X × X, X)) (n : ℕ)
    (x y : SingCohomology X n) :
    rcop μ n (x + y) = rcop μ n x + rcop μ n y := by
  simp only [rcop, map_add]; abel

private lemma rcop_sub {X : Type} [TopologicalSpace X] (μ : C(X × X, X)) (n : ℕ)
    (x y : SingCohomology X n) :
    rcop μ n (x - y) = rcop μ n x - rcop μ n y := by
  simp only [rcop, map_sub]; abel

private lemma rcop_smul {X : Type} [TopologicalSpace X] (μ : C(X × X, X)) (n : ℕ)
    (c : ZMod 2) (x : SingCohomology X n) :
    rcop μ n (c • x) = c • rcop μ n x := by
  simp only [rcop, map_smul, smul_sub, smul_add]

private lemma cup_add_left {X : Type} [TopologicalSpace X] {p q : ℕ}
    (a₁ a₂ : SingCohomology X p) (b : SingCohomology X q) :
    cupProduct p q (a₁ + a₂) b = cupProduct p q a₁ b + cupProduct p q a₂ b := by
  rw [map_add, LinearMap.add_apply]

private lemma cup_add_right {X : Type} [TopologicalSpace X] {p q : ℕ}
    (a : SingCohomology X p) (b₁ b₂ : SingCohomology X q) :
    cupProduct p q a (b₁ + b₂) = cupProduct p q a b₁ + cupProduct p q a b₂ :=
  map_add (cupProduct p q a) b₁ b₂

private lemma husq_prim_aux {X : Type} [TopologicalSpace X] (μ : C(X × X, X))
    (u : SingCohomology X 2)
    (hu_prim : cohomologyMap μ 2 u =
      cohomologyMap ContinuousMap.fst 2 u + cohomologyMap ContinuousMap.snd 2 u) :
    cohomologyMap μ 4 (cupProduct 2 2 u u) =
      cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u) +
        cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u) := by
  rw [cupProduct_natural μ 2 2 u u, hu_prim, cup_add_left, cup_add_right, cup_add_right]
  have hcomm : cupProduct 2 2 (cohomologyMap ContinuousMap.snd 2 u)
      (cohomologyMap ContinuousMap.fst 2 u) =
      cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u)
        (cohomologyMap ContinuousMap.snd 2 u) := by
    rw [cupProduct_comm]; rfl
  rw [hcomm, ← cupProduct_natural ContinuousMap.fst 2 2 u u,
    ← cupProduct_natural ContinuousMap.snd 2 2 u u]
  have hcancel :
      cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u)
        (cohomologyMap ContinuousMap.snd 2 u) +
      cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u)
        (cohomologyMap ContinuousMap.snd 2 u) = 0 := add_self_z2 _
  calc
    (cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u) +
        cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u)
          (cohomologyMap ContinuousMap.snd 2 u)) +
      (cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u)
          (cohomologyMap ContinuousMap.snd 2 u) +
        cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u))
      = cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u) +
          (cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u)
              (cohomologyMap ContinuousMap.snd 2 u) +
            cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u)
              (cohomologyMap ContinuousMap.snd 2 u)) +
          cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u) := by abel
    _ = cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u) +
          cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u) := by rw [hcancel, add_zero]

private lemma rcop_u3_aux {X : Type} [TopologicalSpace X] (μ : C(X × X, X))
    (u : SingCohomology X 2)
    (hu_prim : cohomologyMap μ 2 u =
      cohomologyMap ContinuousMap.fst 2 u + cohomologyMap ContinuousMap.snd 2 u) :
    rcop μ 6 (cupProduct 2 4 u (cupProduct 2 2 u u)) =
      cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u))
        (cohomologyMap ContinuousMap.snd 2 u) +
      cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
        (cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u)) := by
  have husq_prim := husq_prim_aux μ u hu_prim
  unfold rcop
  rw [cupProduct_natural μ 2 4 u (cupProduct 2 2 u u), hu_prim, husq_prim,
    cup_add_left, cup_add_right, cup_add_right]
  rw [← cupProduct_natural (ContinuousMap.fst : C(X × X, X)) 2 4 u (cupProduct 2 2 u u),
    ← cupProduct_natural (ContinuousMap.snd : C(X × X, X)) 2 4 u (cupProduct 2 2 u u)]
  have hcomm : cupProduct 2 4 (cohomologyMap ContinuousMap.snd 2 u)
      (cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u)) =
      cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u))
        (cohomologyMap ContinuousMap.snd 2 u) := by
    rw [cupProduct_comm]; rfl
  rw [hcomm, sub_eq_add_z2]
  have h1 : cohomologyMap (ContinuousMap.fst : C(X × X, X)) 6 (cupProduct 2 4 u (cupProduct 2 2 u u)) +
      cohomologyMap (ContinuousMap.fst : C(X × X, X)) 6 (cupProduct 2 4 u (cupProduct 2 2 u u)) = 0 :=
    add_self_z2 _
  have h2 : cohomologyMap (ContinuousMap.snd : C(X × X, X)) 6 (cupProduct 2 4 u (cupProduct 2 2 u u)) +
      cohomologyMap (ContinuousMap.snd : C(X × X, X)) 6 (cupProduct 2 4 u (cupProduct 2 2 u u)) = 0 :=
    add_self_z2 _
  calc
    ((cohomologyMap ContinuousMap.fst 6 (cupProduct 2 4 u (cupProduct 2 2 u u)) +
        cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
          (cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u))) +
      (cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u))
          (cohomologyMap ContinuousMap.snd 2 u) +
        cohomologyMap ContinuousMap.snd 6 (cupProduct 2 4 u (cupProduct 2 2 u u)))) +
      (cohomologyMap ContinuousMap.fst 6 (cupProduct 2 4 u (cupProduct 2 2 u u)) +
        cohomologyMap ContinuousMap.snd 6 (cupProduct 2 4 u (cupProduct 2 2 u u)))
      = (cohomologyMap ContinuousMap.fst 6 (cupProduct 2 4 u (cupProduct 2 2 u u)) +
          cohomologyMap ContinuousMap.fst 6 (cupProduct 2 4 u (cupProduct 2 2 u u))) +
        (cohomologyMap ContinuousMap.snd 6 (cupProduct 2 4 u (cupProduct 2 2 u u)) +
          cohomologyMap ContinuousMap.snd 6 (cupProduct 2 4 u (cupProduct 2 2 u u))) +
        (cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u))
            (cohomologyMap ContinuousMap.snd 2 u) +
          cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
            (cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u))) := by abel
    _ = cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u))
          (cohomologyMap ContinuousMap.snd 2 u) +
        cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
          (cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u)) := by
        rw [h1, h2, zero_add, zero_add]

private lemma rcop_ux4_aux {X : Type} [TopologicalSpace X] (μ : C(X × X, X))
    (u : SingCohomology X 2) (x₄ : SingCohomology X 4)
    (hu_prim : cohomologyMap μ 2 u =
      cohomologyMap ContinuousMap.fst 2 u + cohomologyMap ContinuousMap.snd 2 u)
    (hx₄_coprod : rcop μ 4 x₄ =
      cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u)
        (cohomologyMap ContinuousMap.snd 2 u)) :
    rcop μ 6 (cupProduct 2 4 u x₄) =
      (cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u))
          (cohomologyMap ContinuousMap.snd 2 u) +
        cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
          (cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u))) +
      (cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
          (cohomologyMap ContinuousMap.snd 4 x₄) +
        cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 x₄)
          (cohomologyMap ContinuousMap.snd 2 u)) := by
  have hx4_cop : cohomologyMap μ 4 x₄ =
      cohomologyMap ContinuousMap.fst 4 x₄ + cohomologyMap ContinuousMap.snd 4 x₄ +
      cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u)
        (cohomologyMap ContinuousMap.snd 2 u) := by
    unfold rcop at hx₄_coprod
    rw [sub_eq_iff_eq_add] at hx₄_coprod
    rw [hx₄_coprod]; abel
  unfold rcop
  rw [cupProduct_natural μ 2 4 u x₄, hu_prim, hx4_cop,
    cup_add_left, cup_add_right, cup_add_right, cup_add_right, cup_add_right]
  rw [← cupProduct_natural ContinuousMap.fst 2 4 u x₄,
    ← cupProduct_natural ContinuousMap.snd 2 4 u x₄]
  have hcomm1 : cupProduct 2 4 (cohomologyMap ContinuousMap.snd 2 u)
      (cohomologyMap ContinuousMap.fst 4 x₄) =
      cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 x₄)
        (cohomologyMap ContinuousMap.snd 2 u) := by
    rw [cupProduct_comm]; rfl
  have hterm_u1 : cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
      (cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u)
        (cohomologyMap ContinuousMap.snd 2 u)) =
      cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u))
        (cohomologyMap ContinuousMap.snd 2 u) := by
    have ha := cupProduct_assoc (X × X) 2 2 2
      (cohomologyMap ContinuousMap.fst 2 u)
      (cohomologyMap ContinuousMap.fst 2 u)
      (cohomologyMap ContinuousMap.snd 2 u)
    have hcast : cohomologyCast (Nat.add_assoc 2 2 2).symm
        (cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
          (cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u)
            (cohomologyMap ContinuousMap.snd 2 u))) =
        cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
          (cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u)
            (cohomologyMap ContinuousMap.snd 2 u)) := rfl
    rw [hcast] at ha
    rw [← ha, ← cupProduct_natural (ContinuousMap.fst : C(X × X, X)) 2 2 u u]
  have hterm_u2 : cupProduct 2 4 (cohomologyMap ContinuousMap.snd 2 u)
      (cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u)
        (cohomologyMap ContinuousMap.snd 2 u)) =
      cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
        (cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u)) := by
    have hcu : cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u)
        (cohomologyMap ContinuousMap.snd 2 u) =
        cupProduct 2 2 (cohomologyMap ContinuousMap.snd 2 u)
          (cohomologyMap ContinuousMap.fst 2 u) := by
      rw [cupProduct_comm]; rfl
    rw [hcu]
    have ha := cupProduct_assoc (X × X) 2 2 2
      (cohomologyMap ContinuousMap.snd 2 u)
      (cohomologyMap ContinuousMap.snd 2 u)
      (cohomologyMap ContinuousMap.fst 2 u)
    have hcast : cohomologyCast (Nat.add_assoc 2 2 2).symm
        (cupProduct 2 4 (cohomologyMap ContinuousMap.snd 2 u)
          (cupProduct 2 2 (cohomologyMap ContinuousMap.snd 2 u)
            (cohomologyMap ContinuousMap.fst 2 u))) =
        cupProduct 2 4 (cohomologyMap ContinuousMap.snd 2 u)
          (cupProduct 2 2 (cohomologyMap ContinuousMap.snd 2 u)
            (cohomologyMap ContinuousMap.fst 2 u)) := rfl
    rw [hcast] at ha
    rw [← ha, ← cupProduct_natural ContinuousMap.snd 2 2 u u, cupProduct_comm]
    rfl
  rw [hcomm1, hterm_u1, hterm_u2, sub_eq_add_z2]
  have h1 : cohomologyMap (ContinuousMap.fst : C(X × X, X)) 6 (cupProduct 2 4 u x₄) +
      cohomologyMap (ContinuousMap.fst : C(X × X, X)) 6 (cupProduct 2 4 u x₄) = 0 := add_self_z2 _
  have h2 : cohomologyMap (ContinuousMap.snd : C(X × X, X)) 6 (cupProduct 2 4 u x₄) +
      cohomologyMap (ContinuousMap.snd : C(X × X, X)) 6 (cupProduct 2 4 u x₄) = 0 := add_self_z2 _
  calc
    (((cohomologyMap ContinuousMap.fst 6 (cupProduct 2 4 u x₄) +
        cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
          (cohomologyMap ContinuousMap.snd 4 x₄)) +
        cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u))
          (cohomologyMap ContinuousMap.snd 2 u)) +
     ((cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 x₄)
          (cohomologyMap ContinuousMap.snd 2 u) +
        cohomologyMap ContinuousMap.snd 6 (cupProduct 2 4 u x₄)) +
        cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
          (cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u)))) +
      (cohomologyMap ContinuousMap.fst 6 (cupProduct 2 4 u x₄) +
        cohomologyMap ContinuousMap.snd 6 (cupProduct 2 4 u x₄))
      = (cohomologyMap ContinuousMap.fst 6 (cupProduct 2 4 u x₄) +
          cohomologyMap ContinuousMap.fst 6 (cupProduct 2 4 u x₄)) +
        (cohomologyMap ContinuousMap.snd 6 (cupProduct 2 4 u x₄) +
          cohomologyMap ContinuousMap.snd 6 (cupProduct 2 4 u x₄)) +
        ((cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u))
            (cohomologyMap ContinuousMap.snd 2 u) +
          cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
            (cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u))) +
         (cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
            (cohomologyMap ContinuousMap.snd 4 x₄) +
          cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 x₄)
            (cohomologyMap ContinuousMap.snd 2 u))) := by abel
    _ = (cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u))
            (cohomologyMap ContinuousMap.snd 2 u) +
          cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
            (cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u))) +
        (cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
            (cohomologyMap ContinuousMap.snd 4 x₄) +
          cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 x₄)
            (cohomologyMap ContinuousMap.snd 2 u)) := by
        rw [h1, h2, zero_add, zero_add]

private lemma rcop_sq2_x4_aux {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (μ : C(X × X, X))
    (u : SingCohomology X 2) (x₄ : SingCohomology X 4)
    (hsq1_u : S.sq 1 2 u = 0)
    (hx₄_coprod : rcop μ 4 x₄ =
      cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u)
        (cohomologyMap ContinuousMap.snd 2 u)) :
    rcop μ 6 (S.sq 2 4 x₄) =
      cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u))
        (cohomologyMap ContinuousMap.snd 2 u) +
      cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
        (cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u)) := by
  unfold rcop at hx₄_coprod ⊢
  rw [← hS.natural 2 μ 4 x₄, ← hS.natural 2 ContinuousMap.fst 4 x₄,
    ← hS.natural 2 ContinuousMap.snd 4 x₄, ← map_add, ← map_sub, hx₄_coprod]
  rw [hS.sq_cartan 2 2 2 (cohomologyMap ContinuousMap.fst 2 u)
    (cohomologyMap ContinuousMap.snd 2 u)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : (0 : ℕ) ≤ 2 := by decide
  have h1 : (1 : ℕ) ≤ 2 := by decide
  have h2 : (2 : ℕ) ≤ 2 := by decide
  simp only [h0, h1, h2, ↓reduceDIte]
  have hsq1_u1 : S.sq 1 2 (cohomologyMap (ContinuousMap.fst : C(X × X, X)) 2 u) = 0 := by
    rw [hS.natural 1 (ContinuousMap.fst : C(X × X, X)) 2 u, hsq1_u, map_zero]
  have hsq1_u2 : S.sq 1 2 (cohomologyMap (ContinuousMap.snd : C(X × X, X)) 2 u) = 0 := by
    rw [hS.natural 1 (ContinuousMap.snd : C(X × X, X)) 2 u, hsq1_u, map_zero]
  rw [hsq1_u1, hsq1_u2, map_zero, map_zero, add_zero]
  rw [hS.sq_zero 2 (cohomologyMap ContinuousMap.fst 2 u),
    hS.sq_zero 2 (cohomologyMap ContinuousMap.snd 2 u),
    hS.sq_degree_eq_cup 2 (cohomologyMap ContinuousMap.fst 2 u),
    hS.sq_degree_eq_cup 2 (cohomologyMap ContinuousMap.snd 2 u)]
  rw [← cupProduct_natural (ContinuousMap.fst : C(X × X, X)) 2 2 u u,
    ← cupProduct_natural (ContinuousMap.snd : C(X × X, X)) 2 2 u u]
  change cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
      (cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u)) +
    cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u))
      (cohomologyMap ContinuousMap.snd 2 u) = _
  abel

private lemma rcop_sq1_x5_aux {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (μ : C(X × X, X))
    (x₅ : SingCohomology X 5)
    (hx₅_prim : cohomologyMap μ 5 x₅ =
      cohomologyMap ContinuousMap.fst 5 x₅ + cohomologyMap ContinuousMap.snd 5 x₅) :
    rcop μ 6 (S.sq 1 5 x₅) = 0 := by
  unfold rcop
  rw [← hS.natural 1 μ 5 x₅, ← hS.natural 1 ContinuousMap.fst 5 x₅,
    ← hS.natural 1 ContinuousMap.snd 5 x₅, ← map_add, ← map_sub, hx₅_prim, sub_self, map_zero]

private lemma browder_alg_core {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (μ : C(X × X, X))
    (u : SingCohomology X 2) (v : SingCohomology X 6)
    (x₄ : SingCohomology X 4) (x₅ : SingCohomology X 5)
    (c₁ c₂ : ZMod 2)
    (hu_prim : cohomologyMap μ 2 u =
      cohomologyMap ContinuousMap.fst 2 u + cohomologyMap ContinuousMap.snd 2 u)
    (hv_prim : cohomologyMap μ 6 v =
      cohomologyMap ContinuousMap.fst 6 v + cohomologyMap ContinuousMap.snd 6 v)
    (hsq1_u : S.sq 1 2 u = 0)
    (hx₄_coprod : rcop μ 4 x₄ =
      cupProduct 2 2 (cohomologyMap ContinuousMap.fst 2 u)
        (cohomologyMap ContinuousMap.snd 2 u))
    (hx₅_prim : cohomologyMap μ 5 x₅ =
      cohomologyMap ContinuousMap.fst 5 x₅ + cohomologyMap ContinuousMap.snd 5 x₅)
    (hw_eq : v - (S.sq 2 4 x₄ + S.sq 1 5 x₅) =
      c₁ • cohomologyCast (by norm_num : 2 * 3 = 6) (cupPowEven u 3) +
      c₂ • cupProduct 2 4 u x₄)
    (hindep : ∀ a b : ZMod 2,
      a • (cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u))
            (cohomologyMap ContinuousMap.snd 2 u) +
           cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
            (cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u))) +
      b • (cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
            (cohomologyMap ContinuousMap.snd 4 x₄) +
           cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 x₄)
            (cohomologyMap ContinuousMap.snd 2 u)) = 0 →
      a = 0 ∧ b = 0) :
    v - cohomologyCast (by norm_num : 2 * 3 = 2 + 4) (cupPowEven u 3) =
      S.sq 2 4 x₄ + S.sq 1 5 x₅ := by
  set α : SingCohomology (X × X) 6 :=
    cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 (cupProduct 2 2 u u))
      (cohomologyMap ContinuousMap.snd 2 u) +
    cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
      (cohomologyMap ContinuousMap.snd 4 (cupProduct 2 2 u u))
  set β : SingCohomology (X × X) 6 :=
    cupProduct 2 4 (cohomologyMap ContinuousMap.fst 2 u)
      (cohomologyMap ContinuousMap.snd 4 x₄) +
    cupProduct 4 2 (cohomologyMap ContinuousMap.fst 4 x₄)
      (cohomologyMap ContinuousMap.snd 2 u)
  have hu3_rcop : rcop μ 6 (cupProduct 2 4 u (cupProduct 2 2 u u)) = α :=
    rcop_u3_aux μ u hu_prim
  have hux4_rcop : rcop μ 6 (cupProduct 2 4 u x₄) = α + β :=
    rcop_ux4_aux μ u x₄ hu_prim hx₄_coprod
  have hsq2_rcop : rcop μ 6 (S.sq 2 4 x₄) = α :=
    rcop_sq2_x4_aux hS μ u x₄ hsq1_u hx₄_coprod
  have hsq1_rcop : rcop μ 6 (S.sq 1 5 x₅) = 0 :=
    rcop_sq1_x5_aux hS μ x₅ hx₅_prim
  have hv_rcop : rcop μ 6 v = 0 := by
    unfold rcop; rw [hv_prim, sub_self]
  have hw_lhs : rcop μ 6 (v - (S.sq 2 4 x₄ + S.sq 1 5 x₅)) = α := by
    rw [rcop_sub, rcop_add, hv_rcop, hsq2_rcop, hsq1_rcop, add_zero, zero_sub]
    exact neg_eq_iff_add_eq_zero.mpr (add_self_z2 α)
  have hw_rhs : rcop μ 6 (v - (S.sq 2 4 x₄ + S.sq 1 5 x₅)) = (c₁ + c₂) • α + c₂ • β := by
    rw [hw_eq, cupPowEven_three, rcop_add, rcop_smul, rcop_smul, hu3_rcop, hux4_rcop,
      smul_add c₂ α β, add_smul c₁ c₂ α]
    abel
  have hcomb : (c₁ + c₂ + 1) • α + c₂ • β = 0 := by
    have heq : (c₁ + c₂) • α + c₂ • β = α := hw_rhs.symm.trans hw_lhs
    have hsub : ((c₁ + c₂) • α + c₂ • β) + α = 0 := by
      rw [heq]; exact add_self_z2 α
    calc
      (c₁ + c₂ + 1) • α + c₂ • β
        = ((c₁ + c₂) • α + (1 : ZMod 2) • α) + c₂ • β := by rw [add_smul (c₁ + c₂) 1 α]
      _ = ((c₁ + c₂) • α + c₂ • β) + α := by rw [one_smul]; abel
      _ = 0 := hsub
  obtain ⟨hc12, hc2⟩ := hindep (c₁ + c₂ + 1) c₂ hcomb
  have hc1 : c₁ = 1 := by
    rw [hc2, add_zero] at hc12
    fin_cases c₁
    · exfalso; revert hc12; decide
    · rfl
  rw [hc1, hc2, one_smul, zero_smul, add_zero] at hw_eq
  have hw_eq' : v - (S.sq 2 4 x₄ + S.sq 1 5 x₅) =
      cohomologyCast (by norm_num : 2 * 3 = 2 + 4) (cupPowEven u 3) := hw_eq
  rw [sub_eq_add_z2] at hw_eq' ⊢
  calc
    v + cohomologyCast (by norm_num : 2 * 3 = 2 + 4) (cupPowEven u 3)
      = v + (v + (S.sq 2 4 x₄ + S.sq 1 5 x₅)) := by rw [hw_eq']
    _ = (v + v) + (S.sq 2 4 x₄ + S.sq 1 5 x₅) := by abel
    _ = S.sq 2 4 x₄ + S.sq 1 5 x₅ := by rw [add_self_z2 v, zero_add]

theorem psiLoopBrowderCongr : PsiLoopBrowderCongr := by
  intro S σ hS hσ ι ψ
  obtain ⟨ext⟩ := psiLoopFiberExtExists S σ hS hσ ι ψ
  have hu_prim : cohomologyMap (loopMul (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)) 2
      (psiLoopU2 S σ ι ψ) =
      cohomologyMap ContinuousMap.fst 2 (psiLoopU2 S σ ι ψ) +
        cohomologyMap ContinuousMap.snd 2 (psiLoopU2 S σ ι ψ) := by
    have h := loopSuspPrimitive S σ hS hσ (psiE3Base S σ ι ψ) 2 (by decide)
      (cohomologyMap (homotopyFiberProj (ψ.univ 3 (by decide)).kMap
        ((ψ.univ 3 (by decide)).kMap (emBasepoint 3))) 3 (ι.ι 3))
    have hu_eq : (σ.susp 2 (by decide)).symm
        (cohomologyMap (evalLoop (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)) 3
          (cohomologyMap (homotopyFiberProj (ψ.univ 3 (by decide)).kMap
            ((ψ.univ 3 (by decide)).kMap (emBasepoint 3))) 3 (ι.ι 3))) =
        psiLoopU2 S σ ι ψ := by
      unfold psiLoopU2
      rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
    dsimp only at h
    rw [hu_eq] at h
    exact h
  have hv_prim : cohomologyMap (loopMul (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)) 6
      (psiLoopV6 S σ ι ψ) =
      cohomologyMap ContinuousMap.fst 6 (psiLoopV6 S σ ι ψ) +
        cohomologyMap ContinuousMap.snd 6 (psiLoopV6 S σ ι ψ) :=
    loopSuspPrimitive S σ hS hσ (psiE3Base S σ ι ψ) 6 (by decide) (ψ.univ 3 (by decide)).φ
  have hsq1_u : S.sq 1 2 (psiLoopU2 S σ ι ψ) = 0 :=
    (psiLoopCompat S σ hS hσ ι ψ).1 0
  have hw_fiber : cohomologyMap (psiOmegaFiberIncl S σ ι ψ) 6
      (psiLoopV6 S σ ι ψ - (S.sq 2 4 ext.x₄ + S.sq 1 5 ext.x₅)) = 0 := by
    rw [map_sub, map_add, psiLoopV6_fiber_restr hS hσ ι ψ]
    have h1 := (hS.natural 2 (psiOmegaFiberIncl S σ ι ψ) 4 ext.x₄).symm
    have h2 := (hS.natural 1 (psiOmegaFiberIncl S σ ι ψ) 5 ext.x₅).symm
    rw [h1, h2, ext.hx₄_fiber, ext.hx₅_fiber, sub_self]
  obtain ⟨c₁, c₂, hw_eq⟩ :=
    psiLoopFiberKerSpan S σ hS hσ ι ψ ext
      (psiLoopV6 S σ ι ψ - (S.sq 2 4 ext.x₄ + S.sq 1 5 ext.x₅)) hw_fiber
  have hdiff := browder_alg_core hS
    (loopMul (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ))
    (psiLoopU2 S σ ι ψ) (psiLoopV6 S σ ι ψ) ext.x₄ ext.x₅ c₁ c₂
    hu_prim hv_prim hsq1_u ext.hx₄_coprod ext.hx₅_prim hw_eq
    (psiLoopCrossIndep S σ hS hσ ι ψ ext)
  rw [hdiff]
  refine Submodule.add_mem (indeterminacyPsi S 2) ?_ ?_
  · exact Submodule.mem_iSup_of_mem 1 ⟨ext.x₄, rfl⟩
  · exact Submodule.mem_iSup_of_mem 2 ⟨ext.x₅, rfl⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Basic
