import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic
import HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Main
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Main
import HopfInvariantOne.Impl.ProjectiveSpaces.SteenrodFormulas.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1.CrossNonzero
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.K2H6.LoopInj
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.K2H6.Cartan.Basic

/-!
# Span of `H^6(ΩK(ℤ₂, 3); ℤ₂)` by `b_2^3` and `(Sq^1 b_2)^2`

Reduces `PsiLoopEM3H6Span` (`M10M_BROWDER_KER_E2PRIME_K2_H6`) to the Cartan monomial
dimension bound `emSimpCartanDimBound2_6` (`M10M_BROWDER_KER_E2PRIME_K2_H6_CARTAN`):
1. `CartanMonomial 2 6` has only two elements (`g_2^3` and `g_3^2`), so
   `H^6(ΩK(ℤ₂, 3); ℤ₂)` injects linearly into `Fin 2 → ZMod 2` via `LoopInj`,
   `geomRealCohomIso`, and `emSimpCartanDimBound2_6`.
2. `etaEMBase 2 : emSpace 2 → ΩK(ℤ₂, 3)` pulls back `b_2` to `ι_2`.
3. `b_2^3` and `(Sq^1 b_2)^2` are linearly independent over `ℤ₂`: testing via
   `emSimpCohoAndNorm` on `ℂP^∞` kills the `b_2^3` coefficient and testing on
   `ℝP^∞ × ℝP^∞` via `cross_sum_ne_zero` kills the `(Sq^1 b_2)^2` coefficient.
4. A cardinality-4 counting argument over `ℤ₂` shows `{b_2^3, (Sq^1 b_2)^2}` spans.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.K2H6.Basic

open scoped Classical BigOperators
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.ProjectiveSpacesSplit
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho (cohomologyMap_comp)
open HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Main
open HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Main
open HopfInvariantOne.Impl.ProjectiveSpaces.SteenrodFormulas.Main
open HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq (suspCohomMap_bijective)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.LoopFund
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.K2H6.LoopInj
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.K2H6.Cartan.Basic

noncomputable section

/-! ### Part 1: `CartanMonomial 2 6` has at most 2 elements -/

private abbrev Gen2 := Σ d : ℕ, Fin (cartanGenCount 2 d)

private def gen2Deg2 : Gen2 := ⟨2, ⟨0, by decide⟩⟩
private def gen2Deg3 : Gen2 := ⟨3, ⟨0, by decide⟩⟩
private def gen2Deg5 : Gen2 := ⟨5, ⟨0, by decide⟩⟩

private def mon2_3 : CartanMonomial 2 6 :=
  ⟨Finsupp.single gen2Deg2 3, by simp [Finsupp.sum_single_index, gen2Deg2]⟩

private def mon3_2 : CartanMonomial 2 6 :=
  ⟨Finsupp.single gen2Deg3 2, by simp [Finsupp.sum_single_index, gen2Deg3]⟩

private lemma gen2_eq_of_le_six (x : Gen2) (hx : x.1 ≤ 6) :
    x = gen2Deg2 ∨ x = gen2Deg3 ∨ x = gen2Deg5 := by
  rcases x with ⟨d, i⟩
  dsimp only at hx
  interval_cases d
  · exfalso; have := i.2; have h0 : cartanGenCount 2 0 = 0 := (by decide); omega
  · exfalso; have := i.2; have h0 : cartanGenCount 2 1 = 0 := (by decide); omega
  · left
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by
      have := i.2; have h1 : cartanGenCount 2 2 = 1 := (by decide); change i.1 = 0; omega)
    subst hi; rfl
  · right; left
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by
      have := i.2; have h1 : cartanGenCount 2 3 = 1 := (by decide); change i.1 = 0; omega)
    subst hi; rfl
  · exfalso; have := i.2; have h0 : cartanGenCount 2 4 = 0 := (by decide); omega
  · right; right
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by
      have := i.2; have h1 : cartanGenCount 2 5 = 1 := (by decide); change i.1 = 0; omega)
    subst hi; rfl
  · exfalso; have := i.2; have h0 : cartanGenCount 2 6 = 0 := (by decide); omega

private lemma cartanMonomial2_6_eq (m : CartanMonomial 2 6) :
    m = mon2_3 ∨ m = mon3_2 := by
  have hsub : m.1.support ⊆ ({gen2Deg2, gen2Deg3, gen2Deg5} : Finset Gen2) := by
    intro x hx
    have hpos : 1 ≤ m.1 x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
    have hle : m.1 x * x.1 ≤ 6 :=
      (Finset.single_le_sum (f := fun y => m.1 y * y.1) (fun _ _ => Nat.zero_le _) hx).trans
        (le_of_eq m.2)
    have hx6 : x.1 ≤ 6 := by nlinarith
    rcases gen2_eq_of_le_six x hx6 with rfl | rfl | rfl <;> simp
  have hsum : m.1 gen2Deg2 * 2 + m.1 gen2Deg3 * 3 + m.1 gen2Deg5 * 5 = 6 := by
    have h1 : m.1.sum (fun x e => e * x.1) =
        ∑ x ∈ ({gen2Deg2, gen2Deg3, gen2Deg5} : Finset Gen2), m.1 x * x.1 := by
      rw [Finsupp.sum]
      exact Finset.sum_subset hsub fun x _ hx => by
        rw [Finsupp.not_mem_support_iff.mp hx, zero_mul]
    have h23 : gen2Deg2 ≠ gen2Deg3 := by intro h; cases h
    have h25 : gen2Deg2 ≠ gen2Deg5 := by intro h; cases h
    have h35 : gen2Deg3 ≠ gen2Deg5 := by intro h; cases h
    rw [m.2] at h1
    rw [Finset.sum_insert (by simp [h23, h25]), Finset.sum_insert (by simp [h35]),
      Finset.sum_singleton] at h1
    have h2 : gen2Deg2.1 = 2 := rfl
    have h3 : gen2Deg3.1 = 3 := rfl
    have h5 : gen2Deg5.1 = 5 := rfl
    rw [h2, h3, h5] at h1
    omega
  have hc0 : m.1 gen2Deg5 = 0 := by omega
  have hab : (m.1 gen2Deg2 = 3 ∧ m.1 gen2Deg3 = 0) ∨ (m.1 gen2Deg2 = 0 ∧ m.1 gen2Deg3 = 2) := by
    omega
  have hzero : ∀ x : Gen2, x ≠ gen2Deg2 → x ≠ gen2Deg3 → m.1 x = 0 := by
    intro x hx2 hx3
    by_cases hx : x ∈ m.1.support
    · have hmem := hsub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact absurd rfl hx2
      · exact absurd rfl hx3
      · exact hc0
    · exact Finsupp.not_mem_support_iff.mp hx
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left
    apply Subtype.ext; ext x
    by_cases hx2 : x = gen2Deg2
    · subst hx2; simp [mon2_3, ha]
    · by_cases hx3 : x = gen2Deg3
      · subst hx3; simp [mon2_3, Finsupp.single_eq_of_ne (Ne.symm hx2), hb]
      · simp [mon2_3, Finsupp.single_eq_of_ne (Ne.symm hx2), hzero x hx2 hx3]
  · right
    apply Subtype.ext; ext x
    by_cases hx3 : x = gen2Deg3
    · subst hx3; simp [mon3_2, hb]
    · by_cases hx2 : x = gen2Deg2
      · subst hx2; simp [mon3_2, Finsupp.single_eq_of_ne (Ne.symm hx3), ha]
      · simp [mon3_2, Finsupp.single_eq_of_ne (Ne.symm hx3), hzero x hx2 hx3]

private def evalTwo : (CartanMonomial 2 6 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun φ i := if i.1 = 0 then φ mon2_3 else φ mon3_2
  map_add' φ ψ := by ext i; dsimp; split_ifs <;> rfl
  map_smul' r φ := by ext i; dsimp; split_ifs <;> rfl

private lemma evalTwo_injective : Function.Injective evalTwo := by
  intro φ ψ h
  ext m
  rcases cartanMonomial2_6_eq m with rfl | rfl
  · exact congrFun h 0
  · exact congrFun h 1

private theorem exists_loopEM3_H6_inj_fin2 :
    ∃ Φ : SingCohomology psiLoopEM3 6 →ₗ[ZMod 2] (Fin 2 → ZMod 2),
      Function.Injective Φ := by
  obtain ⟨g, hg⟩ := exists_loopEM3_to_emSpace2_inj
  obtain ⟨fC, hfC⟩ := emSimpCartanDimBound2_6
  refine ⟨evalTwo.comp (fC.comp ((geomRealUnitCohom (emSimpSet 2) 6).comp g)), ?_⟩
  exact evalTwo_injective.comp (hfC.comp ((geomRealCohomIso (emSimpSet 2) 6).1.comp hg))

/-! ### Part 2: Cup-product and cohomology-cast helpers -/

private lemma cohomologyCast_rfl {X : Type} [TopologicalSpace X] {n : ℕ}
    (h : n = n) (u : SingCohomology X n) : cohomologyCast h u = u := by
  rw [Subsingleton.elim h rfl]; rfl

private lemma cohomologyCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (u : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 u) = cohomologyCast (h1.trans h2) u := by
  subst h1; subst h2; rfl

private lemma cohomologyMap_cohomologyCast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (u : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h u) = cohomologyCast h (cohomologyMap f a u) := by
  subst h; rfl

private lemma cohomologyMap_cohomologyOne {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    cohomologyMap f 0 (cohomologyOne Y) = cohomologyOne X := by
  apply Subtype.ext; ext σ; rfl

private lemma cohomologyMap_cupPowEven {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (y : SingCohomology Y 2) :
    ∀ t : ℕ, cohomologyMap f (2 * t) (cupPowEven y t) = cupPowEven (cohomologyMap f 2 y) t
  | 0 => by simp only [cupPowEven]; rw [cohomologyMap_cohomologyCast, cohomologyMap_cohomologyOne]
  | t + 1 => by
      simp only [cupPowEven]
      rw [cohomologyMap_cohomologyCast, cupProduct_natural, cohomologyMap_cupPowEven f y t]

private lemma cupProduct_cast_left {X : Type} [TopologicalSpace X] {p p' q : ℕ}
    (h : p = p') (u : SingCohomology X p) (v : SingCohomology X q) :
    cupProduct p' q (cohomologyCast h u) v =
      cohomologyCast (by subst h; rfl) (cupProduct p q u v) := by
  subst h; rfl

private lemma cupProduct_cast_right {X : Type} [TopologicalSpace X] {p q q' : ℕ}
    (h : q = q') (u : SingCohomology X p) (v : SingCohomology X q) :
    cupProduct p q' u (cohomologyCast h v) =
      cohomologyCast (by subst h; rfl) (cupProduct p q u v) := by
  subst h; rfl

private lemma cupProduct_swap4 {X : Type} [TopologicalSpace X] {p q r s : ℕ}
    (a : SingCohomology X p) (b : SingCohomology X q)
    (c : SingCohomology X r) (d : SingCohomology X s) :
    cupProduct (p + q) (r + s) (cupProduct p q a b) (cupProduct r s c d) =
      cohomologyCast (by omega : (p + r) + (q + s) = (p + q) + (r + s))
        (cupProduct (p + r) (q + s) (cupProduct p r a c) (cupProduct q s b d)) := by
  rw [cupProduct_assoc X p q (r + s) a b (cupProduct r s c d)]
  have hbc : cupProduct q (r + s) b (cupProduct r s c d) =
      cohomologyCast (by omega : r + (q + s) = q + (r + s))
        (cupProduct r (q + s) c (cupProduct q s b d)) := by
    have h1 := (cupProduct_assoc X q r s b c d).symm
    have h2 : cupProduct q (r + s) b (cupProduct r s c d) =
        cohomologyCast (Nat.add_assoc q r s) (cupProduct (q + r) s (cupProduct q r b c) d) := by
      rw [← h1, cohomologyCast_trans, cohomologyCast_rfl]
    rw [h2, cupProduct_comm X q r b c, cupProduct_cast_left, cupProduct_assoc X r q s c b d,
      cohomologyCast_trans, cohomologyCast_trans]
  rw [hbc, cupProduct_cast_right, cohomologyCast_trans]
  have h3 : cupProduct p (r + (q + s)) a (cupProduct r (q + s) c (cupProduct q s b d)) =
      cohomologyCast (Nat.add_assoc p r (q + s))
        (cupProduct (p + r) (q + s) (cupProduct p r a c) (cupProduct q s b d)) := by
    rw [cupProduct_assoc X p r (q + s) a c (cupProduct q s b d), cohomologyCast_trans,
      cohomologyCast_rfl]
  rw [h3, cohomologyCast_trans]

private lemma cupPowOdd_one {X : Type} [TopologicalSpace X] (x : SingCohomology X 1) :
    cupPowOdd x 1 = x := by
  simp only [cupPowOdd]
  rw [cohomologyCast_rfl, cohomologyCast_rfl, (cupProduct_one X 1 x).2]

private lemma cupPowOdd_two {X : Type} [TopologicalSpace X] (x : SingCohomology X 1) :
    cupPowOdd x 2 = cupProduct 1 1 x x := by
  change cohomologyCast (by omega : 1 + 1 = 2) (cupProduct 1 1 x (cupPowOdd x 1)) = _
  rw [cupPowOdd_one, cohomologyCast_rfl]

private lemma cupPowOdd_four {X : Type} [TopologicalSpace X] (x : SingCohomology X 1) :
    cupProduct 2 2 (cupPowOdd x 2) (cupPowOdd x 2) = cupPowOdd x 4 := by
  have h2 : cupPowOdd x 2 = cupProduct 1 1 x x := cupPowOdd_two x
  change cupProduct (1 + 1) 2 (cupPowOdd x 2) (cupPowOdd x 2) = _
  conv_lhs => arg 1; arg 2; rw [h2]
  rw [cupProduct_assoc X 1 1 2 x x (cupPowOdd x 2)]
  change cohomologyCast (Nat.add_assoc 1 1 2).symm
      (cupProduct 1 (1 + 2) x (cupProduct 1 2 x (cupPowOdd x 2))) =
    cohomologyCast (by omega : 1 + 3 = 4)
      (cupProduct 1 3 x (cohomologyCast (by omega : 1 + 2 = 3) (cupProduct 1 2 x (cupPowOdd x 2))))
  rw [cupProduct_cast_right, cohomologyCast_trans]

/-! ### Part 3: Pullback of `b_2` along `etaEMBase 2` -/

private lemma cohomologyMap_etaEMBase_b2
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hσ : SuspensionPropsV3 S σ) (ι : EMFundClasses) :
    cohomologyMap (etaEMBase 2) 2 (psiLoopEM3Class2 S σ ι) = ι.ι 2 := by
  have hbij := geomRealCohomIso (emSimpSet 2) 2
  rcases (emSimpCohoAndNorm.1 2 (by omega)).2
      (geomRealUnitCohom (emSimpSet 2) 2 (cohomologyMap (etaEMBase 2) 2 (psiLoopEM3Class2 S σ ι)))
    with h0 | h1
  · exfalso
    have hzero : cohomologyMap (etaEMBase 2) 2 (psiLoopEM3Class2 S σ ι) = 0 :=
      hbij.1 (by rw [h0, map_zero])
    have hs := congrArg (σ.susp 2 (by decide)) hzero
    rw [map_zero, hσ.natural (etaEMBase 2) 2 (by decide) (psiLoopEM3Class2 S σ ι)] at hs
    have hcancel : σ.susp 2 (by decide) (psiLoopEM3Class2 S σ ι) =
        cohomologyMap (evalLoop (emSpace 3) (emBasepoint 3)) 3 (ι.ι 3) :=
      (σ.susp 2 (by decide)).apply_symm_apply _
    rw [hcancel, ← LinearMap.comp_apply, ← cohomologyMap_comp, evalLoop_comp_suspMap_etaEMBase 2,
      suspEps_pullback_eq_suspCohomMap ι 2 (by omega)] at hs
    have hι2_zero : ι.ι 2 = 0 :=
      (suspCohomMap_bijective (X := emSpace 2) 2 (by omega)).1 (by rw [hs, map_zero])
    exact (emSimpCohoAndNorm.1 2 (by omega)).1 (by rw [← ι.hι 2, hι2_zero, map_zero])
  · exact hbij.1 (by rw [h1, ι.hι 2])

/-! ### Part 4: Linear independence of `b_2^3` and `(Sq^1 b_2)^2` -/

private lemma em2_rel_pullback_all
    (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (ι : EMFundClasses) (a b : ZMod 2)
    (hrel : a • cohomologyCast (by norm_num : 2 * 3 = 6) (cupPowEven (ι.ι 2) 3) +
        b • cupProduct 3 3 (S.sq 1 2 (ι.ι 2)) (S.sq 1 2 (ι.ι 2)) = 0)
    {X : Type} [TopologicalSpace X] (z : SingCohomology X 2) :
    a • cohomologyCast (by norm_num : 2 * 3 = 6) (cupPowEven z 3) +
      b • cupProduct 3 3 (S.sq 1 2 z) (S.sq 1 2 z) = 0 := by
  obtain ⟨φ, hφ⟩ := emSimpCohoAndNorm.2 2 (by omega) z
  have hcounit_inj : ∀ q, Function.Injective (cohomologyMap (geomRealCounit X) q) := by
    intro q u₁ u₂ hu
    rw [← geomRealUnitCohom_counit X q u₁, ← geomRealUnitCohom_counit X q u₂, hu]
  have hrep : cohomologyMap (geomRealMap φ) 2 (ι.ι 2) = cohomologyMap (geomRealCounit X) 2 z := by
    apply (geomRealCohomIso (singSimpSet X) 2).1
    rw [geomRealUnitCohom_counit, geomRealUnitCohom_natural, ι.hι 2, hφ]
  have h1 : cohomologyMap (geomRealCounit X) 6
      (a • cohomologyCast (by norm_num : 2 * 3 = 6) (cupPowEven z 3) +
        b • cupProduct 3 3 (S.sq 1 2 z) (S.sq 1 2 z)) =
      cohomologyMap (geomRealMap φ) 6
        (a • cohomologyCast (by norm_num : 2 * 3 = 6) (cupPowEven (ι.ι 2) 3) +
          b • cupProduct 3 3 (S.sq 1 2 (ι.ι 2)) (S.sq 1 2 (ι.ι 2))) := by
    simp only [map_add, map_smul, cohomologyMap_cohomologyCast, cohomologyMap_cupPowEven,
      cupProduct_natural _ 3 3, ← hS.natural 1 _ 2, hrep]
  apply hcounit_inj 6
  rw [h1, hrel, map_zero, map_zero]

private lemma sq1_cross_sq_ne_zero
    (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (RP : RealProjectiveSpaceData) (hRP : RealProjectiveSpaceAxioms S RP) :
    let x1 : SingCohomology (RP.space × RP.space) 1 := cohomologyMap ContinuousMap.fst 1 RP.x
    let x2 : SingCohomology (RP.space × RP.space) 1 := cohomologyMap ContinuousMap.snd 1 RP.x
    let z : SingCohomology (RP.space × RP.space) 2 := cupProduct 1 1 x1 x2
    cupProduct 3 3 (S.sq 1 2 z) (S.sq 1 2 z) ≠ 0 := by
  intro x1 x2 z
  have hsq1_x1 : S.sq 1 1 x1 = cohomologyMap ContinuousMap.fst 2 (cupPowOdd RP.x 2) := by
    rw [hS.sq_degree_eq_cup 1 x1, cupPowOdd_two, cupProduct_natural ContinuousMap.fst 1 1]
  have hsq1_x2 : S.sq 1 1 x2 = cohomologyMap ContinuousMap.snd 2 (cupPowOdd RP.x 2) := by
    rw [hS.sq_degree_eq_cup 1 x2, cupPowOdd_two, cupProduct_natural ContinuousMap.snd 1 1]
  have hsq0_x1 : S.sq 0 1 x1 = x1 := by rw [hS.sq_zero 1 x1, cohomologyCast_rfl]
  have hsq0_x2 : S.sq 0 1 x2 = x2 := by rw [hS.sq_zero 1 x2, cohomologyCast_rfl]
  let A : SingCohomology (RP.space × RP.space) 3 :=
    cohomologyCast (by omega : 1 + 2 = 3)
      (cupProduct 1 2 x1 (cohomologyMap ContinuousMap.snd 2 (cupPowOdd RP.x 2)))
  let B : SingCohomology (RP.space × RP.space) 3 :=
    cohomologyCast (by omega : 2 + 1 = 3)
      (cupProduct 2 1 (cohomologyMap ContinuousMap.fst 2 (cupPowOdd RP.x 2)) x2)
  have hsq1_z : S.sq 1 2 z = A + B := by
    have hc := hS.sq_cartan 1 1 1 x1 x2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hc
    simp only [Nat.zero_le, le_refl, ↓reduceDIte, Nat.sub_zero, Nat.sub_self,
      hsq0_x1, hsq0_x2, hsq1_x1, hsq1_x2] at hc
    exact hc
  have hAB_sq : cupProduct 3 3 (A + B) (A + B) = cupProduct 3 3 A A + cupProduct 3 3 B B := by
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
    have hcomm : cupProduct 3 3 B A = cupProduct 3 3 A B := by
      rw [cupProduct_comm _ 3 3 B A, cohomologyCast_rfl]
    have h2 : cupProduct 3 3 A B + cupProduct 3 3 A B = 0 := by
      calc cupProduct 3 3 A B + cupProduct 3 3 A B
          = ((1 : ZMod 2) + 1) • cupProduct 3 3 A B := by rw [add_smul, one_smul]
        _ = (0 : ZMod 2) • cupProduct 3 3 A B := by rw [show (1 : ZMod 2) + 1 = 0 by decide]
        _ = 0 := zero_smul _ _
    rw [hcomm]
    calc (cupProduct 3 3 A A + cupProduct 3 3 A B) + (cupProduct 3 3 A B + cupProduct 3 3 B B)
        = cupProduct 3 3 A A + ((cupProduct 3 3 A B + cupProduct 3 3 A B) + cupProduct 3 3 B B) := by
          abel
      _ = cupProduct 3 3 A A + cupProduct 3 3 B B := by
          rw [h2, zero_add]
  have hAA : cupProduct 3 3 A A =
      cohomologyCast (by omega : 2 + 4 = 4 + 2)
        (cupProduct 2 4
          (cohomologyMap ContinuousMap.fst 2 (cupPowOdd RP.x 2))
          (cohomologyMap ContinuousMap.snd 4 (cupPowOdd RP.x 4))) := by
    dsimp only [A]
    rw [cupProduct_cast_left, cupProduct_cast_right, cohomologyCast_trans,
      cupProduct_swap4, cohomologyCast_trans, ← cupProduct_natural ContinuousMap.fst 1 1,
      ← cupProduct_natural ContinuousMap.snd 2 2, ← cupPowOdd_two, cupPowOdd_four]
  have hBB : cupProduct 3 3 B B =
      cupProduct 4 2
        (cohomologyMap ContinuousMap.fst 4 (cupPowOdd RP.x 4))
        (cohomologyMap ContinuousMap.snd 2 (cupPowOdd RP.x 2)) := by
    dsimp only [B]
    rw [cupProduct_cast_left, cupProduct_cast_right, cohomologyCast_trans,
      cupProduct_swap4, cohomologyCast_trans, cohomologyCast_rfl,
      ← cupProduct_natural ContinuousMap.fst 2 2, ← cupProduct_natural ContinuousMap.snd 1 1,
      cupPowOdd_four, ← cupPowOdd_two]
  rw [hsq1_z, hAB_sq, hAA, hBB]
  exact cross_sum_ne_zero (p := 3) (q := 1) (p₁ := 1) (q₁ := 3)
    (by omega) (by omega)
    (cupPowOdd RP.x 2) (cupPowOdd RP.x 4) (cupPowOdd RP.x 4) (cupPowOdd RP.x 2)
    (hRP.pow_ne_zero 4) (hRP.pow_ne_zero 2)

private lemma b2_classes_lin_indep
    (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (hS : SteenrodSquaresAxioms S) (hσ : SuspensionPropsV3 S σ)
    (ι : EMFundClasses) (a b : ZMod 2)
    (h : a • cohomologyCast (by norm_num : 2 * 3 = 6)
            (cupPowEven (psiLoopEM3Class2 S σ ι) 3) +
          b • cupProduct 3 3
            (S.sq 1 2 (psiLoopEM3Class2 S σ ι))
            (S.sq 1 2 (psiLoopEM3Class2 S σ ι)) = 0) :
    a = 0 ∧ b = 0 := by
  have hem2 : a • cohomologyCast (by norm_num : 2 * 3 = 6) (cupPowEven (ι.ι 2) 3) +
      b • cupProduct 3 3 (S.sq 1 2 (ι.ι 2)) (S.sq 1 2 (ι.ι 2)) = 0 := by
    have hp := congrArg (cohomologyMap (etaEMBase 2) 6) h
    rw [map_zero, map_add, map_smul, map_smul, cohomologyMap_cohomologyCast,
      cohomologyMap_cupPowEven, cupProduct_natural (etaEMBase 2) 3 3,
      ← hS.natural 1 (etaEMBase 2) 2 (psiLoopEM3Class2 S σ ι),
      cohomologyMap_etaEMBase_b2 S σ hσ ι] at hp
    exact hp
  have ha : a = 0 := by
    obtain ⟨CP, hCP_ring⟩ := cpInfRing
    have hCP := (steenrodFormulas S hS).1 CP hCP_ring
    have hrel := em2_rel_pullback_all S hS ι a b hem2 CP.y
    haveI : Subsingleton (SingCohomology CP.space 3) := hCP.odd_subsingleton 1
    have hsq0 : S.sq 1 2 CP.y = 0 := Subsingleton.elim _ _
    rw [hsq0, cupProduct_zero_left, smul_zero, add_zero] at hrel
    by_contra ha0
    have ha1 : a = 1 := by fin_cases a <;> simp_all
    rw [ha1, one_smul] at hrel
    exact hCP.pow_ne_zero 3
      ((cohomologyCast (by norm_num : 2 * 3 = 6)).injective (by rw [hrel, map_zero]))
  have hb : b = 0 := by
    subst ha
    rw [zero_smul, zero_add] at hem2
    obtain ⟨RP, hRP_ring⟩ := rpInfRing
    have hRP := (steenrodFormulas S hS).2 RP hRP_ring
    let x1 : SingCohomology (RP.space × RP.space) 1 := cohomologyMap ContinuousMap.fst 1 RP.x
    let x2 : SingCohomology (RP.space × RP.space) 1 := cohomologyMap ContinuousMap.snd 1 RP.x
    let z : SingCohomology (RP.space × RP.space) 2 := cupProduct 1 1 x1 x2
    have hrel := em2_rel_pullback_all S hS ι 0 b (by simpa using hem2) z
    rw [zero_smul, zero_add] at hrel
    by_contra hb0
    have hb1 : b = 1 := by fin_cases b <;> simp_all
    rw [hb1, one_smul] at hrel
    exact sq1_cross_sq_ne_zero S hS RP hRP hrel
  exact ⟨ha, hb⟩

/-! ### Part 5: Main assembly -/

/-- `H^6(ΩK(ℤ₂, 3); ℤ₂)` is spanned by `b_2^3` and `(Sq^1 b_2)^2`. -/
theorem psiLoopEM3H6Span : PsiLoopEM3H6Span := by
  intro S σ hS hσ ι w
  obtain ⟨Φ, hΦ⟩ := exists_loopEM3_H6_inj_fin2
  let u : SingCohomology psiLoopEM3 6 :=
    cohomologyCast (by norm_num : 2 * 3 = 6) (cupPowEven (psiLoopEM3Class2 S σ ι) 3)
  let v : SingCohomology psiLoopEM3 6 :=
    cupProduct 3 3 (S.sq 1 2 (psiLoopEM3Class2 S σ ι)) (S.sq 1 2 (psiLoopEM3Class2 S σ ι))
  let ψ : ZMod 2 × ZMod 2 → (Fin 2 → ZMod 2) := fun p => Φ (p.1 • u + p.2 • v)
  have hψ_inj : Function.Injective ψ := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
    have hlin : (a₁ - a₂) • u + (b₁ - b₂) • v = 0 := by
      have h0 : (a₁ • u + b₁ • v) - (a₂ • u + b₂ • v) = 0 := sub_eq_zero.mpr (hΦ hEq)
      calc (a₁ - a₂) • u + (b₁ - b₂) • v
          = (a₁ • u + b₁ • v) - (a₂ • u + b₂ • v) := by
            rw [sub_smul, sub_smul]; abel
        _ = 0 := h0
    obtain ⟨ha, hb⟩ := b2_classes_lin_indep S σ hS hσ ι (a₁ - a₂) (b₁ - b₂) hlin
    exact Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb)
  have hcard : Fintype.card (ZMod 2 × ZMod 2) = Fintype.card (Fin 2 → ZMod 2) := by decide
  have hψ_surj : Function.Surjective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard⟩ |>.2
  obtain ⟨⟨a, b⟩, hab⟩ := hψ_surj (Φ w)
  exact ⟨a, b, (hΦ hab).symm⟩

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.K2H6.Basic
