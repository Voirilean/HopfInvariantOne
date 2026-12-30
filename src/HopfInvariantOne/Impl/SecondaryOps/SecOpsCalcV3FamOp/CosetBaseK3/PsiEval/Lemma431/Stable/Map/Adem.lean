import Mathlib.Topology.CompactOpen
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.SecondaryOpsV3
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.RadialRetract

/-!
# Helpers for `M10M_SQFAM_COSET_BASE_K3_PSI_L431_STABLE_MAP`

Provides:
1. The three Adem identities for `Sq^{2^r} (Sq^4 Sq^2)` (`r = 0, 1, 2`).
2. `exists_emMap_realizing`: any cohomology class in `H^q(emSpace m; ℤ₂)` (`q ≥ 1`) is realized
   by a continuous map `emSpace m → emSpace q`.
3. Path concatenation (`concat2`) and the free-homotopy conjugation lemma
   `evalLoop_conj_homotopic` on `Suspension (LoopSpace B₁ b₁)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Map.Adem

open CategoryTheory
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.ConeRelAux
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop

lemma cohomologyCast_comp_eq {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

lemma cohomologyCast_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : SingCohomology Y a) :
    cohomologyMap f b (cohomologyCast h x) = cohomologyCast h (cohomologyMap f a x) := by
  subst h; rfl

lemma cohomologyCast_sq {S : SteenrodSquareOperations} {X : Type} [TopologicalSpace X]
    (k : ℕ) {a b : ℕ} (h : a = b) (x : SingCohomology X a) :
    S.sq k b (cohomologyCast h x) =
      cohomologyCast (congrArg (· + k) h) (S.sq k a x) := by
  subst h; rfl

private lemma zmod2_two_eq_zero : (2 : ZMod 2) = 0 := rfl

private lemma sq_zero_eq {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    S.sq 0 n x = x := by
  rw [hS.sq_zero]; rfl

private lemma sq1_sq4 {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    S.sq 1 (n + 4) (S.sq 4 n x) =
      cohomologyCast (by omega : n + 5 = (n + 4) + 1) (S.sq 5 n x) := by
  have h := hS.sq_adem (a := 1) (b := 4) (by omega) (by omega) n x
  simp only [show (1 : ℕ) / 2 = 0 by decide, Nat.zero_add, Finset.sum_range_one, le_refl,
    ↓reduceDIte, Nat.sub_zero, Nat.mul_zero] at h
  have hc : ((Nat.choose 3 1 : ℕ) : ZMod 2) = 1 := by decide
  rw [hc, one_smul, sq_zero_eq hS] at h
  exact h

private lemma sq1_sq2 {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    S.sq 1 (n + 2) (S.sq 2 n x) =
      cohomologyCast (by omega : n + 3 = (n + 2) + 1) (S.sq 3 n x) := by
  have h := hS.sq_adem (a := 1) (b := 2) (by omega) (by omega) n x
  simp only [show (1 : ℕ) / 2 = 0 by decide, Nat.zero_add, Finset.sum_range_one, le_refl,
    ↓reduceDIte, Nat.sub_zero, Nat.mul_zero] at h
  have hc : ((Nat.choose 1 1 : ℕ) : ZMod 2) = 1 := by decide
  rw [hc, one_smul, sq_zero_eq hS] at h
  exact h

private lemma sq2_sq2 {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    S.sq 2 (n + 2) (S.sq 2 n x) =
      cohomologyCast (by omega : (n + 1) + 3 = (n + 2) + 2) (S.sq 3 (n + 1) (S.sq 1 n x)) := by
  have h := hS.sq_adem (a := 2) (b := 2) (by omega) (by omega) n x
  simp only [show (2 : ℕ) / 2 = 1 by decide, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.zero_le, le_refl, ↓reduceDIte] at h
  have hc0 : ((Nat.choose 1 2 : ℕ) : ZMod 2) = 0 := by decide
  have hc1 : ((Nat.choose 0 0 : ℕ) : ZMod 2) = 1 := by decide
  rw [hc0, zero_smul, zero_add, hc1, one_smul] at h
  exact h

private lemma sq4_sq3 {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    S.sq 4 (n + 3) (S.sq 3 n x) =
      cohomologyCast (by omega : (n + 2) + 5 = (n + 3) + 4) (S.sq 5 (n + 2) (S.sq 2 n x)) := by
  have h := hS.sq_adem (a := 4) (b := 3) (by omega) (by omega) n x
  simp only [show (4 : ℕ) / 2 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.zero_le, show (1 : ℕ) ≤ 2 by decide, le_refl, ↓reduceDIte] at h
  have hc0 : ((Nat.choose 2 4 : ℕ) : ZMod 2) = 0 := by decide
  have hc1 : ((Nat.choose 1 2 : ℕ) : ZMod 2) = 0 := by decide
  have hc2 : ((Nat.choose 0 0 : ℕ) : ZMod 2) = 1 := by decide
  rw [hc0, hc1, hc2, zero_smul, zero_smul, zero_add, zero_add, one_smul] at h
  exact h

private lemma sq2_sq4 {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    S.sq 2 (n + 4) (S.sq 4 n x) =
      cohomologyCast (by omega : n + 6 = (n + 4) + 2) (S.sq 6 n x) +
      cohomologyCast (by omega : (n + 1) + 5 = (n + 4) + 2) (S.sq 5 (n + 1) (S.sq 1 n x)) := by
  have h := hS.sq_adem (a := 2) (b := 4) (by omega) (by omega) n x
  simp only [show (2 : ℕ) / 2 = 1 by decide, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.zero_le, le_refl, ↓reduceDIte, Nat.sub_zero] at h
  have hc0 : ((Nat.choose 3 2 : ℕ) : ZMod 2) = 1 := by decide
  have hc1 : ((Nat.choose 2 0 : ℕ) : ZMod 2) = 1 := by decide
  rw [hc0, hc1, one_smul, one_smul, sq_zero_eq hS] at h
  exact h

private lemma sq4_sq4 {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (n : ℕ) (x : SingCohomology X n) :
    S.sq 4 (n + 4) (S.sq 4 n x) =
      cohomologyCast (by omega : (n + 1) + 7 = (n + 4) + 4) (S.sq 7 (n + 1) (S.sq 1 n x)) +
      cohomologyCast (by omega : (n + 2) + 6 = (n + 4) + 4) (S.sq 6 (n + 2) (S.sq 2 n x)) := by
  have h := hS.sq_adem (a := 4) (b := 4) (by omega) (by omega) n x
  simp only [show (4 : ℕ) / 2 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.zero_le, show (1 : ℕ) ≤ 2 by decide, le_refl, ↓reduceDIte] at h
  have hc0 : ((Nat.choose 3 4 : ℕ) : ZMod 2) = 0 := by decide
  have hc1 : ((Nat.choose 2 2 : ℕ) : ZMod 2) = 1 := by decide
  have hc2 : ((Nat.choose 1 0 : ℕ) : ZMod 2) = 1 := by decide
  rw [hc0, hc1, hc2, zero_smul, zero_add, one_smul, one_smul] at h
  exact h

/-- `Sq^1 (Sq^4 (Sq^2 x)) = Sq^4 (Sq^3 x)` in degree `n = 14`. -/
lemma sq1_sq4_sq2 {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (x : SingCohomology X 14) :
    S.sq 1 20 (S.sq 4 16 (S.sq 2 14 x)) = S.sq 4 17 (S.sq 3 14 x) := by
  rw [sq1_sq4 hS 16 (S.sq 2 14 x), sq4_sq3 hS 14 x]

/-- `Sq^2 (Sq^4 (Sq^2 x)) = Sq^7 (Sq^1 x) + Sq^5 (Sq^3 x) + Sq^4 (Sq^4 x)` in degree `n = 14`. -/
lemma sq2_sq4_sq2 {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (x : SingCohomology X 14) :
    S.sq 2 20 (S.sq 4 16 (S.sq 2 14 x)) =
      S.sq 7 15 (S.sq 1 14 x) + S.sq 5 17 (S.sq 3 14 x) + S.sq 4 18 (S.sq 4 14 x) := by
  rw [sq2_sq4 hS 16 (S.sq 2 14 x)]
  have h12 : S.sq 5 17 (S.sq 1 16 (S.sq 2 14 x)) = S.sq 5 17 (S.sq 3 14 x) := by
    rw [sq1_sq2 hS 14 x]; rfl
  have h44 := sq4_sq4 hS 14 x
  change S.sq 4 18 (S.sq 4 14 x) = S.sq 7 15 (S.sq 1 14 x) + S.sq 6 16 (S.sq 2 14 x) at h44
  have h62 : S.sq 6 16 (S.sq 2 14 x) = S.sq 7 15 (S.sq 1 14 x) + S.sq 4 18 (S.sq 4 14 x) := by
    rw [h44, ← add_assoc]
    have hself : S.sq 7 15 (S.sq 1 14 x) + S.sq 7 15 (S.sq 1 14 x) = 0 := by
      rw [← two_smul (ZMod 2), zmod2_two_eq_zero, zero_smul]
    rw [hself, zero_add]
  change S.sq 6 16 (S.sq 2 14 x) + S.sq 5 17 (S.sq 1 16 (S.sq 2 14 x)) = _
  rw [h12, h62]
  abel

/-- `Sq^4 (Sq^4 (Sq^2 x)) = Sq^6 (Sq^3 (Sq^1 x)) + Sq^7 (Sq^3 x)` in degree `n = 14`. -/
lemma sq4_sq4_sq2 {S : SteenrodSquareOperations} (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (x : SingCohomology X 14) :
    S.sq 4 20 (S.sq 4 16 (S.sq 2 14 x)) =
      S.sq 6 18 (S.sq 3 15 (S.sq 1 14 x)) + S.sq 7 17 (S.sq 3 14 x) := by
  rw [sq4_sq4 hS 16 (S.sq 2 14 x)]
  have h12 : S.sq 7 17 (S.sq 1 16 (S.sq 2 14 x)) = S.sq 7 17 (S.sq 3 14 x) := by
    rw [sq1_sq2 hS 14 x]; rfl
  have h22 : S.sq 6 18 (S.sq 2 16 (S.sq 2 14 x)) = S.sq 6 18 (S.sq 3 15 (S.sq 1 14 x)) := by
    rw [sq2_sq2 hS 14 x]; rfl
  change S.sq 7 17 (S.sq 1 16 (S.sq 2 14 x)) + S.sq 6 18 (S.sq 2 16 (S.sq 2 14 x)) = _
  rw [h12, h22]
  exact add_comm _ _

/-- Any cohomology class `u ∈ H^q(emSpace m; ℤ₂)` (`q ≥ 1`) is realized by a continuous map
`emSpace m → emSpace q`. -/
lemma exists_emMap_realizing (ι : EMFundClasses) (m q : ℕ) (hq : 1 ≤ q)
    (u : SingCohomology (emSpace m) q) :
    ∃ f : C(emSpace m, emSpace q), cohomologyMap f q (ι.ι q) = u := by
  obtain ⟨φ, hφ⟩ := rep_by_simpMap q hq u
  let ψ : SimpMap (emSimpSet m) (emSimpSet q) :=
    { toFun := fun k x => φ.toFun k ((geomRealUnit (emSimpSet m)).toFun k x)
      naturality := fun α x => by
        dsimp only
        rw [(geomRealUnit (emSimpSet m)).naturality, φ.naturality] }
  refine ⟨geomRealMap ψ, ?_⟩
  apply (geomRealCohomIso (emSimpSet m) q).1
  rw [geomRealUnitCohom_natural, ι.hι q]
  have hcomp : simpCohomologyMap ψ q (emFundSimpClass q) =
      simpCohomologyMap (geomRealUnit (emSimpSet m)) q (simpCohomologyMap φ q (emFundSimpClass q)) := by
    cases q with
    | zero => omega
    | succ k =>
      refine Submodule.Quotient.induction_on _ (emFundSimpClass (k + 1)) fun c => rfl
  rw [hcomp, hφ]
  rfl

/-- Clamp a real number into `unitInterval = [0, 1]`. -/
def clampI (r : ℝ) : unitInterval :=
  ⟨max 0 (min 1 r), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

lemma continuous_clampI : Continuous clampI :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

lemma clampI_of_le_zero {r : ℝ} (h : r ≤ 0) : clampI r = 0 := by
  apply Subtype.ext; change max 0 (min 1 r) = 0
  rw [min_eq_right (le_trans h zero_le_one), max_eq_left h]

lemma clampI_of_one_le {r : ℝ} (h : 1 ≤ r) : clampI r = 1 := by
  apply Subtype.ext; change max 0 (min 1 r) = 1
  rw [min_eq_left h, max_eq_right zero_le_one]

/-- Concatenation of two paths `p, q : C(unitInterval, X)` with `p 1 = q 0`. -/
noncomputable def concat2 {X : Type} [TopologicalSpace X]
    (p q : C(unitInterval, X)) (hpq : p 1 = q 0) : C(unitInterval, X) where
  toFun t := if (t : ℝ) ≤ 1 / 2 then p (clampI (2 * (t : ℝ))) else q (clampI (2 * (t : ℝ) - 1))
  continuous_toFun := by
    apply Continuous.if_le
    · exact p.continuous.comp (continuous_clampI.comp (continuous_const.mul continuous_subtype_val))
    · exact q.continuous.comp (continuous_clampI.comp
        ((continuous_const.mul continuous_subtype_val).sub continuous_const))
    · exact continuous_subtype_val
    · exact continuous_const
    · intro t ht
      have h1 : clampI (2 * (t : ℝ)) = 1 := by
        rw [ht]; exact clampI_of_one_le (by norm_num)
      have h0 : clampI (2 * (t : ℝ) - 1) = 0 := by
        rw [ht]; exact clampI_of_le_zero (by norm_num)
      rw [h1, h0, hpq]

lemma concat2_zero {X : Type} [TopologicalSpace X]
    (p q : C(unitInterval, X)) (hpq : p 1 = q 0) :
    concat2 p q hpq 0 = p 0 := by
  have hz : ((0 : unitInterval) : ℝ) = 0 := rfl
  change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [hz, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1; exact clampI_of_le_zero (by norm_num)

lemma concat2_one {X : Type} [TopologicalSpace X]
    (p q : C(unitInterval, X)) (hpq : p 1 = q 0) :
    concat2 p q hpq 1 = q 1 := by
  have ho : ((1 : unitInterval) : ℝ) = 1 := rfl
  change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [ho, if_neg (by norm_num : ¬((1 : ℝ) ≤ 1 / 2))]
  congr 1; exact clampI_of_one_le (by norm_num)

/-- Reversal of a path `p : C(unitInterval, X)`. -/
def revPath {X : Type} [TopologicalSpace X] (p : C(unitInterval, X)) : C(unitInterval, X) where
  toFun t := p (unitInterval.symm t)
  continuous_toFun :=
    p.continuous.comp ((continuous_const.sub continuous_subtype_val).subtype_mk _)

/-- Conjugating a loop `h ∘ γ` by a path `α` from `h b₁` to `b₂` gives a map `LoopSpace B₁ b₁ → LoopSpace B₂ b₂`
whose evaluation on `Σ(LoopSpace B₁ b₁)` is homotopic to `h ∘ evalLoop B₁ b₁`. -/
lemma evalLoop_conj_homotopic {B₁ B₂ : Type} [TopologicalSpace B₁] [TopologicalSpace B₂]
    (h : C(B₁, B₂)) (b₁ : B₁) (b₂ : B₂)
    (α : C(unitInterval, B₂)) (hα0 : α 0 = h b₁) (_hα1 : α 1 = b₂)
    (fLoop : C(LoopSpace B₁ b₁, LoopSpace B₂ b₂))
    (hfLoop : ∀ γ : LoopSpace B₁ b₁, (fLoop γ).1 =
      concat2 (concat2 (revPath α) (h.comp γ.1) (by
        change α (unitInterval.symm 1) = h (γ.1 0)
        rw [unitInterval.symm_one, hα0, γ.2.1])) α (by
        rw [concat2_one]; exact (congrArg h γ.2.2).trans hα0.symm)) :
    ContinuousMap.Homotopic ((evalLoop B₂ b₂).comp (suspMap fLoop))
      (h.comp (evalLoop B₁ b₁)) := by
  have hz : ((0 : unitInterval) : ℝ) = 0 := rfl
  have ho : ((1 : unitInterval) : ℝ) = 1 := rfl
  let midMap : C(Suspension (LoopSpace B₁ b₁), B₂) :=
    { toFun := Quot.lift (fun p : LoopSpace B₁ b₁ × unitInterval =>
        h (p.1.1 (clampI (4 * (p.2 : ℝ) - 1)))) (by
        intro a b hab
        cases hab with
        | zero γ₁ γ₂ =>
          change h (γ₁.1 (clampI (4 * (0 : ℝ) - 1))) = h (γ₂.1 (clampI (4 * (0 : ℝ) - 1)))
          rw [clampI_of_le_zero (by norm_num), γ₁.2.1, γ₂.2.1]
        | one γ₁ γ₂ =>
          change h (γ₁.1 (clampI (4 * (1 : ℝ) - 1))) = h (γ₂.1 (clampI (4 * (1 : ℝ) - 1)))
          rw [clampI_of_one_le (by norm_num), γ₁.2.2, γ₂.2.2])
      continuous_toFun := by
        apply continuous_quot_lift
        exact h.continuous.comp (ContinuousEval.continuous_eval.comp
          ((continuous_subtype_val.comp continuous_fst).prod_mk
            (continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)))) }
  let raw1 : C((unitInterval × LoopSpace B₁ b₁) × unitInterval, B₂) :=
    { toFun := fun q =>
        let s := q.1.1
        let γ := q.1.2
        let t := q.2
        if (t : ℝ) ≤ 1 / 2 then
          if (2 * (t : ℝ)) ≤ 1 / 2 then
            α (clampI ((1 - (s : ℝ)) * (1 - 4 * (t : ℝ))))
          else
            h (γ.1 (clampI (4 * (t : ℝ) - 1)))
        else
          α (clampI ((1 - (s : ℝ)) * (2 * (t : ℝ) - 1)))
      continuous_toFun := by
        apply Continuous.if_le
        · apply Continuous.if_le
          · exact α.continuous.comp (continuous_clampI.comp
              ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
                (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))))
          · exact h.continuous.comp (ContinuousEval.continuous_eval.comp
              ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk
                (continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const))))
          · exact continuous_const.mul (continuous_subtype_val.comp continuous_snd)
          · exact continuous_const
          · intro q hq
            have ht : (q.2 : ℝ) = 1 / 4 := by linarith
            rw [ht]
            have h0a : clampI ((1 - (q.1.1 : ℝ)) * (1 - 4 * (1 / 4 : ℝ))) = 0 :=
              clampI_of_le_zero (by norm_num)
            have h0b : clampI (4 * (1 / 4 : ℝ) - 1) = 0 := clampI_of_le_zero (by norm_num)
            rw [h0a, h0b, hα0, q.1.2.2.1]
        · exact α.continuous.comp (continuous_clampI.comp
            ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
              ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)))
        · exact continuous_subtype_val.comp continuous_snd
        · exact continuous_const
        · intro q hq
          rw [hq, if_neg (by norm_num : ¬((2 : ℝ) * (1 / 2) ≤ 1 / 2))]
          have h1 : clampI (4 * (1 / 2 : ℝ) - 1) = 1 := clampI_of_one_le (by norm_num)
          have h0 : clampI ((1 - (q.1.1 : ℝ)) * (2 * (1 / 2 : ℝ) - 1)) = 0 :=
            clampI_of_le_zero (by norm_num)
          rw [h1, h0, q.1.2.2.2, hα0] }
  have h1 : ContinuousMap.Homotopic ((evalLoop B₂ b₂).comp (suspMap fLoop)) midMap := by
    let quotMap : C(unitInterval × Suspension (LoopSpace B₁ b₁), B₂) :=
      { toFun := fun p =>
          Quot.lift (fun z : LoopSpace B₁ b₁ × unitInterval => raw1 ((p.1, z.1), z.2))
            (by
              intro a b hab
              cases hab with
              | zero γ₁ γ₂ =>
                change raw1 ((p.1, γ₁), 0) = raw1 ((p.1, γ₂), 0)
                dsimp only [raw1, ContinuousMap.coe_mk]
                rw [hz, if_pos (by norm_num), if_pos (by norm_num),
                  if_pos (by norm_num), if_pos (by norm_num)]
              | one γ₁ γ₂ =>
                change raw1 ((p.1, γ₁), 1) = raw1 ((p.1, γ₂), 1)
                dsimp only [raw1, ContinuousMap.coe_mk]
                rw [ho, if_neg (by norm_num), if_neg (by norm_num)])
            p.2
        continuous_toFun := by
          let e : (unitInterval × LoopSpace B₁ b₁) × unitInterval ≃ₜ
              unitInterval × (LoopSpace B₁ b₁ × unitInterval) := Homeomorph.prodAssoc _ _ _
          have hq : Topology.IsQuotientMap (Prod.map (id : unitInterval → unitInterval)
              (Quot.mk (SuspRel (X := LoopSpace B₁ b₁)))) :=
            isQuotientMap_id_prod_unitInterval ⟨Quot.exists_rep, rfl⟩
          rw [hq.continuous_iff]
          exact raw1.continuous.comp e.symm.continuous }
    refine ⟨{
      toFun := quotMap
      continuous_toFun := quotMap.continuous
      map_zero_left := fun z => by
        refine Quot.inductionOn z fun ⟨γ, t⟩ => ?_
        dsimp only [quotMap, ContinuousMap.coe_mk, ContinuousMap.comp_apply, suspMap, evalLoop]
        rw [hfLoop γ]
        dsimp only [raw1, concat2, revPath, ContinuousMap.coe_mk, ContinuousMap.comp_apply]
        by_cases ht1 : (t : ℝ) ≤ 1 / 2
        · rw [if_pos ht1, if_pos ht1]
          have h2t : (clampI (2 * (t : ℝ)) : ℝ) = 2 * (t : ℝ) := by
            have ht0 : 0 ≤ (t : ℝ) := t.2.1
            change max 0 (min 1 (2 * (t : ℝ))) = 2 * (t : ℝ)
            rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          rw [h2t]
          by_cases ht2 : 2 * (t : ℝ) ≤ 1 / 2
          · rw [if_pos ht2, if_pos ht2]
            congr 1; apply Subtype.ext
            have ht0 : 0 ≤ (t : ℝ) := t.2.1
            have h4t : (clampI (2 * (2 * (t : ℝ))) : ℝ) = 4 * (t : ℝ) := by
              change max 0 (min 1 (2 * (2 * (t : ℝ)))) = 4 * (t : ℝ)
              rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
            change max 0 (min 1 ((1 - ((0 : unitInterval) : ℝ)) * (1 - 4 * (t : ℝ)))) = 1 - (clampI (2 * (2 * (t : ℝ))) : ℝ)
            rw [hz, h4t, sub_zero, one_mul, min_eq_right (by linarith), max_eq_right (by linarith)]
          · rw [if_neg ht2, if_neg ht2]
            congr 2; apply Subtype.ext
            change max 0 (min 1 (4 * (t : ℝ) - 1)) = max 0 (min 1 (2 * (2 * (t : ℝ)) - 1))
            ring_nf
        · rw [if_neg ht1, if_neg ht1]
          congr 1; apply Subtype.ext
          change max 0 (min 1 ((1 - ((0 : unitInterval) : ℝ)) * (2 * (t : ℝ) - 1))) = max 0 (min 1 (2 * (t : ℝ) - 1))
          rw [hz, sub_zero, one_mul]
      map_one_left := fun z => by
        refine Quot.inductionOn z fun ⟨γ, t⟩ => ?_
        change raw1 ((1, γ), t) = h (γ.1 (clampI (4 * (t : ℝ) - 1)))
        dsimp only [raw1, ContinuousMap.coe_mk]
        by_cases ht1 : (t : ℝ) ≤ 1 / 2
        · rw [if_pos ht1]
          by_cases ht2 : 2 * (t : ℝ) ≤ 1 / 2
          · rw [if_pos ht2, ho, sub_self, zero_mul,
              clampI_of_le_zero (by norm_num), hα0, clampI_of_le_zero (by linarith), γ.2.1]
          · rw [if_neg ht2]
        · rw [if_neg ht1, ho, sub_self, zero_mul,
            clampI_of_le_zero (by norm_num), hα0, clampI_of_one_le (by linarith), γ.2.2]
    }⟩
  have h2 : ContinuousMap.Homotopic midMap (h.comp (evalLoop B₁ b₁)) := by
    let raw2 : C((unitInterval × LoopSpace B₁ b₁) × unitInterval, B₂) :=
      { toFun := fun q =>
          let s := q.1.1
          let γ := q.1.2
          let t := q.2
          h (γ.1 (clampI ((1 - (s : ℝ)) * (clampI (4 * (t : ℝ) - 1) : ℝ) + (s : ℝ) * (t : ℝ))))
        continuous_toFun :=
          h.continuous.comp (ContinuousEval.continuous_eval.comp
            ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk
              (continuous_clampI.comp
                (((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
                  (continuous_subtype_val.comp (continuous_clampI.comp
                    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)))).add
                  ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
                    (continuous_subtype_val.comp continuous_snd)))))) }
    let quotMap2 : C(unitInterval × Suspension (LoopSpace B₁ b₁), B₂) :=
      { toFun := fun p =>
          Quot.lift (fun z : LoopSpace B₁ b₁ × unitInterval => raw2 ((p.1, z.1), z.2))
            (by
              intro a b hab
              cases hab with
              | zero γ₁ γ₂ =>
                change raw2 ((p.1, γ₁), 0) = raw2 ((p.1, γ₂), 0)
                dsimp only [raw2, ContinuousMap.coe_mk]
                rw [clampI_of_le_zero (by norm_num : 4 * ((0 : unitInterval) : ℝ) - 1 ≤ 0)]
                have h0 : clampI ((1 - (p.1 : ℝ)) * ((0 : unitInterval) : ℝ) + (p.1 : ℝ) * ((0 : unitInterval) : ℝ)) = 0 :=
                  clampI_of_le_zero (by simp)
                rw [h0, γ₁.2.1, γ₂.2.1]
              | one γ₁ γ₂ =>
                change raw2 ((p.1, γ₁), 1) = raw2 ((p.1, γ₂), 1)
                dsimp only [raw2, ContinuousMap.coe_mk]
                rw [clampI_of_one_le (by norm_num : (1 : ℝ) ≤ 4 * ((1 : unitInterval) : ℝ) - 1)]
                have h1 : clampI ((1 - (p.1 : ℝ)) * ((1 : unitInterval) : ℝ) + (p.1 : ℝ) * ((1 : unitInterval) : ℝ)) = 1 :=
                  clampI_of_one_le (by simp)
                rw [h1, γ₁.2.2, γ₂.2.2])
            p.2
        continuous_toFun := by
          let e : (unitInterval × LoopSpace B₁ b₁) × unitInterval ≃ₜ
              unitInterval × (LoopSpace B₁ b₁ × unitInterval) := Homeomorph.prodAssoc _ _ _
          have hq : Topology.IsQuotientMap (Prod.map (id : unitInterval → unitInterval)
              (Quot.mk (SuspRel (X := LoopSpace B₁ b₁)))) :=
            isQuotientMap_id_prod_unitInterval ⟨Quot.exists_rep, rfl⟩
          rw [hq.continuous_iff]
          exact raw2.continuous.comp e.symm.continuous }
    refine ⟨{
      toFun := quotMap2
      continuous_toFun := quotMap2.continuous
      map_zero_left := fun z => by
        refine Quot.inductionOn z fun ⟨γ, t⟩ => ?_
        change h (γ.1 (clampI ((1 - ((0 : unitInterval) : ℝ)) * (clampI (4 * (t : ℝ) - 1) : ℝ) + ((0 : unitInterval) : ℝ) * (t : ℝ)))) =
          h (γ.1 (clampI (4 * (t : ℝ) - 1)))
        congr 2; apply Subtype.ext
        have hc := (clampI (4 * (t : ℝ) - 1)).2
        change max 0 (min 1 ((1 - 0) * (clampI (4 * (t : ℝ) - 1) : ℝ) + 0 * (t : ℝ))) = _
        rw [sub_zero, one_mul, zero_mul, add_zero, min_eq_right hc.2, max_eq_right hc.1]
      map_one_left := fun z => by
        refine Quot.inductionOn z fun ⟨γ, t⟩ => ?_
        change h (γ.1 (clampI ((1 - ((1 : unitInterval) : ℝ)) * (clampI (4 * (t : ℝ) - 1) : ℝ) + ((1 : unitInterval) : ℝ) * (t : ℝ)))) =
          h (γ.1 t)
        congr 2; apply Subtype.ext
        change max 0 (min 1 ((1 - 1) * _ + 1 * (t : ℝ))) = (t : ℝ)
        rw [sub_self, zero_mul, zero_add, one_mul, min_eq_right t.2.2, max_eq_right t.2.1]
    }⟩
  exact h1.trans h2

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Map.Adem
