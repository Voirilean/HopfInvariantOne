import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeSplit
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.ProjectiveSpaces.Main
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1.CrossNonzero

/-!
# Nonvanishing of `Sq^2(ι_3)`, `Sq^2(ι_4)`, and `Sq^2(Sq^1(ι_3))`

Witnesses:
- `Sq^2(ι_3) ≠ 0` via `Sq^2(x^3) = x^5 ≠ 0` on `ℝP^∞`.
- `Sq^2(Sq^1(ι_3)) ≠ 0` and `Sq^2(ι_4) ≠ 0` via `Sq^2(Sq^1(a ⌣ b^2)) = a^4 ⌣ b^2 + a^2 ⌣ b^4 ≠ 0`
  on `ℝP^∞ × ℝP^∞` using `cross_sum_ne_zero`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Aux
  (counit_cohomology_bijective)
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.Sq3Sq1

private lemma cohomologyCast_rfl' {X : Type} [TopologicalSpace X] {n : ℕ}
    (x : SingCohomology X n) : cohomologyCast rfl x = x := rfl

private lemma cohomologyCast_trans' {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (x : SingCohomology X a) :
    cohomologyCast h₂ (cohomologyCast h₁ x) = cohomologyCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

private lemma sq_cohomologyCast' (S : SteenrodSquareOperations) {X : Type} [TopologicalSpace X]
    (k : ℕ) {m n : ℕ} (h : m = n) (x : SingCohomology X m) :
    S.sq k n (cohomologyCast h x) = cohomologyCast (congrArg (· + k) h) (S.sq k m x) := by
  subst h; rfl

private lemma cupProduct_cohomologyCast_left' {X : Type} [TopologicalSpace X]
    {p p' q : ℕ} (h : p = p') (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p' q (cohomologyCast h x) y =
      cohomologyCast (congrArg (· + q) h) (cupProduct p q x y) := by
  subst h; rfl

private lemma cupProduct_cohomologyCast_right' {X : Type} [TopologicalSpace X]
    {p q q' : ℕ} (h : q = q') (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p q' x (cohomologyCast h y) =
      cohomologyCast (congrArg (p + ·) h) (cupProduct p q x y) := by
  subst h; rfl

private lemma cupProduct_smul_right' {X : Type} [TopologicalSpace X] (p q : ℕ)
    (r : ZMod 2) (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p q x (r • y) = r • cupProduct p q x y :=
  (cupProduct p q x).map_smul r y

private lemma cupPowOdd_cast' {X : Type} [TopologicalSpace X]
    (x : SingCohomology X 1) {a b : ℕ} (h : a = b) :
    cohomologyCast h (cupPowOdd x a) = cupPowOdd x b := by
  subst h; rfl

private lemma cupPowOdd_sq_one_step' {X : Type} [TopologicalSpace X]
    (x : SingCohomology X 1) {m n : ℕ} (h : m + 1 = n) :
    cohomologyCast (by omega : 1 + m = n) (cupProduct 1 m x (cupPowOdd x m)) =
      cupPowOdd x n := by
  calc
    cohomologyCast (by omega : 1 + m = n) (cupProduct 1 m x (cupPowOdd x m))
      = cohomologyCast h (cohomologyCast (by omega : 1 + m = m + 1) (cupProduct 1 m x (cupPowOdd x m))) := by
          rw [cohomologyCast_trans']
    _ = cupPowOdd x n := cupPowOdd_cast' x h

private lemma cupPowOdd_sq_two_step' {X : Type} [TopologicalSpace X]
    (x : SingCohomology X 1) {m n : ℕ} (h : m + 2 = n) :
    cohomologyCast (by omega : (1 + 1) + m = n)
      (cupProduct (1 + 1) m (cupProduct 1 1 x x) (cupPowOdd x m)) =
      cupPowOdd x n := by
  rw [cupProduct_assoc X 1 1 m x x (cupPowOdd x m), cohomologyCast_trans']
  have h1 : cupProduct 1 m x (cupPowOdd x m) =
      cohomologyCast (by omega : m + 1 = 1 + m) (cupPowOdd x (m + 1)) := by
    change cupProduct 1 m x (cupPowOdd x m) =
      cohomologyCast (by omega : m + 1 = 1 + m)
        (cohomologyCast (by omega : 1 + m = m + 1) (cupProduct 1 m x (cupPowOdd x m)))
    rw [cohomologyCast_trans', cohomologyCast_rfl']
  rw [h1, cupProduct_cohomologyCast_right', cohomologyCast_trans']
  exact cupPowOdd_sq_one_step' x h

private lemma sq_cupPowOdd' (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (x : SingCohomology X 1) :
    ∀ t k : ℕ, S.sq k t (cupPowOdd x t) = ((Nat.choose t k : ℕ) : ZMod 2) • cupPowOdd x (t + k) := by
  intro t
  induction t with
  | zero =>
    intro k; cases k with
    | zero =>
      simp only [Nat.choose_self, Nat.cast_one, one_smul, Nat.add_zero]
      rw [hS.sq_zero 0 (cupPowOdd x 0), cohomologyCast_rfl']
    | succ k' =>
      simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_smul]
      exact hS.sq_instability (k' + 1) (cupPowOdd x 0) (by omega)
  | succ t ih =>
    intro k; cases k with
    | zero =>
      simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.add_zero]
      rw [hS.sq_zero (t + 1) (cupPowOdd x (t + 1)), cohomologyCast_rfl']
    | succ k' =>
      change S.sq (k' + 1) (t + 1)
        (cohomologyCast (by omega : 1 + t = t + 1) (cupProduct 1 t x (cupPowOdd x t))) = _
      rw [sq_cohomologyCast' S (k' + 1) (by omega : 1 + t = t + 1),
        hS.sq_cartan (k' + 1) 1 t x (cupPowOdd x t), map_sum,
        Finset.sum_range_succ', Finset.sum_range_succ']
      have htail :
          (∑ j ∈ Finset.range k',
            cohomologyCast (by omega : (1 + t) + (k' + 1) = (t + 1) + (k' + 1))
              (if hi : j + 1 + 1 ≤ k' + 1 then
                cohomologyCast
                  (by omega : (1 + (j + 1 + 1)) + (t + (k' + 1 - (j + 1 + 1))) = (1 + t) + (k' + 1))
                  (cupProduct (1 + (j + 1 + 1)) (t + (k' + 1 - (j + 1 + 1)))
                    (S.sq (j + 1 + 1) 1 x) (S.sq (k' + 1 - (j + 1 + 1)) t (cupPowOdd x t)))
              else 0)) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        split_ifs with hj
        · rw [hS.sq_instability (j + 1 + 1) x (by omega), cupProduct_zero_left, map_zero, map_zero]
        · exact map_zero _
      rw [htail, zero_add]
      have h0le : (0 : ℕ) ≤ k' + 1 := Nat.zero_le _
      have h1le : (1 : ℕ) ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le _)
      simp only [h0le, h1le, dite_true, Nat.sub_zero, Nat.add_sub_cancel]
      rw [cohomologyCast_trans', cohomologyCast_trans']
      have hterm0 :
          cohomologyCast (by omega : (1 + 0) + (t + (k' + 1)) = (t + 1) + (k' + 1))
            (cupProduct (1 + 0) (t + (k' + 1)) (S.sq 0 1 x)
              (S.sq (k' + 1) t (cupPowOdd x t))) =
          ((Nat.choose t (k' + 1) : ℕ) : ZMod 2) • cupPowOdd x (t + 1 + (k' + 1)) := by
        rw [hS.sq_zero 1 x, ih (k' + 1), cupProduct_smul_right', map_smul,
          cupProduct_cohomologyCast_left', cohomologyCast_trans']
        congr 1; exact cupPowOdd_sq_one_step' x (by omega)
      have hterm1 :
          cohomologyCast (by omega : (1 + (0 + 1)) + (t + (k' + 1 - (0 + 1))) = (t + 1) + (k' + 1))
            (cupProduct (1 + (0 + 1)) (t + (k' + 1 - (0 + 1))) (S.sq (0 + 1) 1 x)
              (S.sq (k' + 1 - (0 + 1)) t (cupPowOdd x t))) =
          ((Nat.choose t k' : ℕ) : ZMod 2) • cupPowOdd x (t + 1 + (k' + 1)) := by
        change cohomologyCast (by omega : (1 + 1) + (t + k') = (t + 1) + (k' + 1))
            (cupProduct (1 + 1) (t + k') (S.sq 1 1 x) (S.sq k' t (cupPowOdd x t))) = _
        rw [hS.sq_degree_eq_cup 1 x, ih k', cupProduct_smul_right', map_smul]
        congr 1; exact cupPowOdd_sq_two_step' x (by omega)
      rw [hterm0, hterm1, ← add_smul, ← Nat.cast_add, ← Nat.choose_succ_succ t k']

private lemma cohomologyMap_cupPowOdd' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : SingCohomology Y 1) :
    ∀ t : ℕ, cohomologyMap f t (cupPowOdd x t) = cupPowOdd (cohomologyMap f 1 x) t := by
  intro t
  induction t with
  | zero =>
    simp only [cupPowOdd, cohomologyCast_rfl']
    apply Subtype.ext; ext σ; rfl
  | succ t ih =>
    simp only [cupPowOdd]
    have hcast : ∀ {m n : ℕ} (h : m = n) (z : SingCohomology Y m),
        cohomologyMap f n (cohomologyCast h z) = cohomologyCast h (cohomologyMap f m z) := by
      intro m n h z; subst h; rfl
    rw [hcast, cupProduct_natural f 1 t x (cupPowOdd x t), ih]

private lemma cupPowOdd_one' {X : Type} [TopologicalSpace X] (x : SingCohomology X 1) :
    cupPowOdd x 1 = x := by
  change cohomologyCast (by omega : 1 + 0 = 1) (cupProduct 1 0 x (cohomologyOne X)) = x
  rw [(cupProduct_one X 1 x).2, cohomologyCast_rfl']

/-- `Sq^2(ι_3) ≠ 0` in `H^5(K(ℤ₂, 3); ℤ₂)`, witnessed by `x^3 ∈ H^3(ℝP^∞; ℤ₂)`. -/
lemma sq2_iota3_ne_zero
    (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (ι : EMFundClasses) :
    S.sq 2 3 (ι.ι 3) ≠ 0 := by
  obtain ⟨RP, hRP⟩ := (HopfInvariantOne.Impl.ProjectiveSpaces.Main.projectiveSpacesStatement S hS).2
  obtain ⟨φ, hφ⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm.2
      3 (by decide) (cupPowOdd RP.x 3)
  let f : C(GeomReal (singSimpSet RP.space), emSpace 3) := geomRealMap φ
  have hf : cohomologyMap f 3 (ι.ι 3) =
      cohomologyMap (geomRealCounit RP.space) 3 (cupPowOdd RP.x 3) := by
    apply (geomRealCohomIso (singSimpSet RP.space) 3).1
    rw [geomRealUnitCohom_natural, ι.hι 3, hφ, geomRealUnitCohom_counit]
  intro h0
  have hpull : cohomologyMap (geomRealCounit RP.space) 5 (S.sq 2 3 (cupPowOdd RP.x 3)) = 0 := by
    rw [← hS.natural 2 (geomRealCounit RP.space) 3 (cupPowOdd RP.x 3), ← hf,
      hS.natural 2 f 3 (ι.ι 3), h0, map_zero]
  have hsq : S.sq 2 3 (cupPowOdd RP.x 3) = 0 :=
    (counit_cohomology_bijective RP.space 5).1 (by rw [hpull, map_zero])
  rw [hRP.sq 3 2] at hsq
  have hch : ((Nat.choose 3 2 : ℕ) : ZMod 2) = 1 := by decide
  rw [hch, one_smul] at hsq
  exact hRP.pow_ne_zero 5 hsq

private lemma sq1_a_b2 (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (a b : SingCohomology X 1) :
    S.sq 1 3 (cohomologyCast (by omega : 1 + 2 = 3) (cupProduct 1 2 a (cupPowOdd b 2))) =
      cohomologyCast (by omega : 2 + 2 = 4) (cupProduct 2 2 (cupPowOdd a 2) (cupPowOdd b 2)) := by
  have ha1 : cupPowOdd a 1 = a := cupPowOdd_one' a
  rw [sq_cohomologyCast' S 1 (by omega : 1 + 2 = 3), hS.sq_cartan 1 1 2 a (cupPowOdd b 2), map_sum,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.zero_le, le_refl, dite_true, Nat.sub_zero, Nat.sub_self]
  rw [cohomologyCast_trans', cohomologyCast_trans']
  have h0 : cohomologyCast (by omega : (1 + 0) + (2 + 1) = 4)
      (cupProduct (1 + 0) (2 + 1) (S.sq 0 1 a) (S.sq 1 2 (cupPowOdd b 2))) = 0 := by
    rw [sq_cupPowOdd' S hS b 2 1]
    have : ((Nat.choose 2 1 : ℕ) : ZMod 2) = 0 := by decide
    rw [this, zero_smul, map_zero, map_zero]
  rw [h0, zero_add]
  congr 1
  rw [← ha1, sq_cupPowOdd' S hS a 1 1, sq_cupPowOdd' S hS b 2 0]
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_smul, ha1]

private lemma sq2_a2_b2 (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (a b : SingCohomology X 1) :
    S.sq 2 4 (cohomologyCast (by omega : 2 + 2 = 4) (cupProduct 2 2 (cupPowOdd a 2) (cupPowOdd b 2))) =
      cohomologyCast (by omega : 2 + 4 = 6) (cupProduct 2 4 (cupPowOdd a 2) (cupPowOdd b 4)) +
      cohomologyCast (by omega : 4 + 2 = 6) (cupProduct 4 2 (cupPowOdd a 4) (cupPowOdd b 2)) := by
  rw [sq_cohomologyCast' S 2 (by omega : 2 + 2 = 4),
    hS.sq_cartan 2 2 2 (cupPowOdd a 2) (cupPowOdd b 2), map_sum,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.zero_le, le_refl, dite_true, Nat.sub_zero, Nat.sub_self, show (1 : ℕ) ≤ 2 by omega]
  have h1 : cohomologyCast (by omega : (2 + 2) + 2 = 4 + 2)
      (cohomologyCast (by omega : (2 + 1) + (2 + (2 - 1)) = (2 + 2) + 2)
        (cupProduct (2 + 1) (2 + (2 - 1)) (S.sq 1 2 (cupPowOdd a 2))
          (S.sq (2 - 1) 2 (cupPowOdd b 2)))) = 0 := by
    rw [sq_cupPowOdd' S hS a 2 1]
    have : ((Nat.choose 2 1 : ℕ) : ZMod 2) = 0 := by decide
    rw [this, zero_smul, cupProduct_zero_left, map_zero, map_zero]
  rw [h1, add_zero, cohomologyCast_trans', cohomologyCast_trans']
  congr 1
  · rw [sq_cupPowOdd' S hS a 2 0, sq_cupPowOdd' S hS b 2 2]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul]
  · rw [sq_cupPowOdd' S hS a 2 2, sq_cupPowOdd' S hS b 2 0]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul]

private lemma sq2_a2_b2_ne_zero_rpInf (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S) :
    ∃ (X : Type) (_ : TopologicalSpace X) (x : SingCohomology X 3),
      S.sq 2 4 (S.sq 1 3 x) ≠ 0 := by
  obtain ⟨RP, hRP⟩ := rpInfRing
  letI : TopologicalSpace RP.space := RP.top
  let a : SingCohomology (RP.space × RP.space) 1 := cohomologyMap ContinuousMap.fst 1 RP.x
  let b : SingCohomology (RP.space × RP.space) 1 := cohomologyMap ContinuousMap.snd 1 RP.x
  let x : SingCohomology (RP.space × RP.space) 3 :=
    cohomologyCast (by omega : 1 + 2 = 3) (cupProduct 1 2 a (cupPowOdd b 2))
  refine ⟨RP.space × RP.space, inferInstance, x, ?_⟩
  rw [sq1_a_b2 S hS a b, sq2_a2_b2 S hS a b]
  have ha2 : cupPowOdd a 2 = cohomologyMap ContinuousMap.fst 2 (cupPowOdd RP.x 2) :=
    (cohomologyMap_cupPowOdd' ContinuousMap.fst RP.x 2).symm
  have hb4 : cupPowOdd b 4 = cohomologyMap ContinuousMap.snd 4 (cupPowOdd RP.x 4) :=
    (cohomologyMap_cupPowOdd' ContinuousMap.snd RP.x 4).symm
  have ha4 : cupPowOdd a 4 = cohomologyMap ContinuousMap.fst 4 (cupPowOdd RP.x 4) :=
    (cohomologyMap_cupPowOdd' ContinuousMap.fst RP.x 4).symm
  have hb2 : cupPowOdd b 2 = cohomologyMap ContinuousMap.snd 2 (cupPowOdd RP.x 2) :=
    (cohomologyMap_cupPowOdd' ContinuousMap.snd RP.x 2).symm
  rw [ha2, hb4, ha4, hb2, cohomologyCast_rfl']
  exact cross_sum_ne_zero (p := 3) (q := 1) (p₁ := 1) (q₁ := 3) (by omega) (by omega)
    (cupPowOdd RP.x 2) (cupPowOdd RP.x 4) (cupPowOdd RP.x 4) (cupPowOdd RP.x 2)
    (hRP.pow_ne_zero 4) (hRP.pow_ne_zero 2)

/-- `Sq^2(Sq^1(ι_3)) ≠ 0` in `H^6(K(ℤ₂, 3); ℤ₂)`. -/
lemma sq2_sq1_iota3_ne_zero
    (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (ι : EMFundClasses) :
    S.sq 2 4 (S.sq 1 3 (ι.ι 3)) ≠ 0 := by
  obtain ⟨X, htop, x, hx⟩ := sq2_a2_b2_ne_zero_rpInf S hS
  letI : TopologicalSpace X := htop
  obtain ⟨φ, hφ⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm.2
      3 (by decide) x
  let f : C(GeomReal (singSimpSet X), emSpace 3) := geomRealMap φ
  have hf : cohomologyMap f 3 (ι.ι 3) = cohomologyMap (geomRealCounit X) 3 x := by
    apply (geomRealCohomIso (singSimpSet X) 3).1
    rw [geomRealUnitCohom_natural, ι.hι 3, hφ, geomRealUnitCohom_counit]
  intro h0
  have hpull : cohomologyMap (geomRealCounit X) 6 (S.sq 2 4 (S.sq 1 3 x)) = 0 := by
    rw [← hS.natural 2 (geomRealCounit X) 4 (S.sq 1 3 x),
      ← hS.natural 1 (geomRealCounit X) 3 x, ← hf,
      hS.natural 1 f 3 (ι.ι 3), hS.natural 2 f 4 (S.sq 1 3 (ι.ι 3)), h0, map_zero]
  exact hx ((counit_cohomology_bijective X 6).1 (by rw [hpull, map_zero]))

/-- `Sq^2(ι_4) ≠ 0` in `H^6(K(ℤ₂, 4); ℤ₂)`. -/
lemma sq2_iota4_ne_zero
    (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (ι : EMFundClasses) :
    S.sq 2 4 (ι.ι 4) ≠ 0 := by
  obtain ⟨X, htop, x, hx⟩ := sq2_a2_b2_ne_zero_rpInf S hS
  letI : TopologicalSpace X := htop
  obtain ⟨φ, hφ⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic.emSimpCohoAndNorm.2
      4 (by decide) (S.sq 1 3 x)
  let f : C(GeomReal (singSimpSet X), emSpace 4) := geomRealMap φ
  have hf : cohomologyMap f 4 (ι.ι 4) = cohomologyMap (geomRealCounit X) 4 (S.sq 1 3 x) := by
    apply (geomRealCohomIso (singSimpSet X) 4).1
    rw [geomRealUnitCohom_natural, ι.hι 4, hφ, geomRealUnitCohom_counit]
  intro h0
  have hpull : cohomologyMap (geomRealCounit X) 6 (S.sq 2 4 (S.sq 1 3 x)) = 0 := by
    rw [← hS.natural 2 (geomRealCounit X) 4 (S.sq 1 3 x), ← hf,
      hS.natural 2 f 4 (ι.ι 4), h0, map_zero]
  exact hx ((counit_cohomology_bijective X 6).1 (by rw [hpull, map_zero]))

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.H4Span.E2Prime.H5
