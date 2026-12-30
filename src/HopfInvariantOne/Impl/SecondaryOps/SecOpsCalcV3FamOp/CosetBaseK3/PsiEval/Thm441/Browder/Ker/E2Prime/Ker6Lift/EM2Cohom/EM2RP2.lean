import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeKer6Split
import HopfInvariantOne.Impl.ProjectiveSpaces.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.EM2Deg13
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.EM2Deg4
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.IterProd
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.SqCupPow

/-!
# Pullback of `emSpace 2` to `ℝP^∞ × ℝP^∞`: Degrees 3, 4, and 7

Uses `IterProd 2 ℝP^∞` and `iterMonom_coeff_eq_zero` to establish:
- `emSpace2_H3_span`: `H^3(emSpace 2; ℤ₂) = ℤ₂ · Sq^1(ι_2)`
- `emSpace2_H4_span`: `H^4(emSpace 2; ℤ₂) = ℤ₂ · ι_2^2`
- `emSpace2_H7_indep`: `ι_2^2 ⌣ Sq^1(ι_2)` and `ι_2 ⌣ Sq^2(Sq^1(ι_2))` are linearly independent.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.EM2RP2

open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.ProjectiveSpaces.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Deg10.EM2Deg4
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.IterProd
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.SqCupPow
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.EM2Deg13

noncomputable section

private lemma cohCast_trans {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma cohCast_rfl {X : Type} [TopologicalSpace X] {a : ℕ} (h : a = a)
    (x : SingCohomology X a) : cohomologyCast h x = x := rfl

private lemma cohMap_one {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    cohomologyMap f 0 (cohomologyOne Y) = cohomologyOne X := by
  apply Subtype.ext; ext _; rfl

private lemma cohMap_cast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {m n : ℕ} (h : m = n) (x : SingCohomology Y m) :
    cohomologyMap f n (cohomologyCast h x) = cohomologyCast h (cohomologyMap f m x) := by
  subst h; rfl

private lemma cup_cast_left {X : Type} [TopologicalSpace X] {p p' q : ℕ}
    (h : p = p') (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p' q (cohomologyCast h x) y =
      cohomologyCast (congrArg (· + q) h) (cupProduct p q x y) := by
  subst h; rfl

private lemma cup_cast_right {X : Type} [TopologicalSpace X] {p q q' : ℕ}
    (h : q = q') (x : SingCohomology X p) (y : SingCohomology X q) :
    cupProduct p q' x (cohomologyCast h y) =
      cohomologyCast (congrArg (p + ·) h) (cupProduct p q x y) := by
  subst h; rfl

private lemma sq_cast (S : SteenrodSquareOperations) {X : Type} [TopologicalSpace X]
    (k : ℕ) {m n : ℕ} (h : m = n) (x : SingCohomology X m) :
    S.sq k n (cohomologyCast h x) = cohomologyCast (congrArg (· + k) h) (S.sq k m x) := by
  subst h; rfl

private lemma cup_assoc_right {X : Type} [TopologicalSpace X] (p q r : ℕ)
    (x : SingCohomology X p) (y : SingCohomology X q) (z : SingCohomology X r) :
    cupProduct p (q + r) x (cupProduct q r y z) =
      cohomologyCast (Nat.add_assoc p q r) (cupProduct (p + q) r (cupProduct p q x y) z) := by
  rw [cupProduct_assoc X p q r x y z, cohCast_trans]; rfl

private lemma cohMap_cupPowOdd {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : SingCohomology Y 1) :
    ∀ k : ℕ, cohomologyMap f k (cupPowOdd x k) = cupPowOdd (cohomologyMap f 1 x) k
  | 0 => by simp [cupPowOdd, cohMap_cast, cohMap_one]
  | k + 1 => by
      simp only [cupPowOdd, cohMap_cast, cupProduct_natural, cohMap_cupPowOdd f x k]

private lemma iterMonom2_eq {X : Type} [TopologicalSpace X] (u : SingCohomology X 1) (i j : ℕ) :
    let π₁ : C(IterProd 2 X, X) := ContinuousMap.fst
    let π₂ : C(IterProd 2 X, X) := ContinuousMap.fst.comp (ContinuousMap.snd : C(IterProd 2 X, X × PUnit))
    cohomologyCast (by simp : (∑ t : Fin 2, ![i, j] t) = i + j) (iterMonom u 2 ![i, j]) =
      cupProduct i j (cupPowOdd (cohomologyMap π₁ 1 u) i) (cupPowOdd (cohomologyMap π₂ 1 u) j) := by
  intro π₁ π₂
  have h1 : iterMonom u 1 (fun t => ![i, j] t.succ) =
      cohomologyCast (by simp : j = ∑ t : Fin 1, ![i, j] t.succ)
        (cohomologyMap (ContinuousMap.fst : C(X × PUnit, X)) j (cupPowOdd u j)) := by
    change cohomologyCast (by simp : j + 0 = ∑ t : Fin 1, ![i, j] t.succ)
      (cupProduct j 0 (cohomologyMap (ContinuousMap.fst : C(X × PUnit, X)) j (cupPowOdd u j))
        (cohomologyMap (ContinuousMap.snd : C(X × PUnit, PUnit)) 0 (cohomologyOne PUnit))) = _
    rw [cohMap_one (ContinuousMap.snd : C(X × PUnit, PUnit)), (cupProduct_one (X × PUnit) j _).2]; rfl
  have h2 : iterMonom u 2 ![i, j] =
      cohomologyCast (by simp : i + (∑ t : Fin 1, ![i, j] t.succ) = ∑ t : Fin 2, ![i, j] t)
        (cupProduct i (∑ t : Fin 1, ![i, j] t.succ)
          (cohomologyMap (ContinuousMap.fst : C(X × (X × PUnit), X)) i (cupPowOdd u i))
          (cohomologyMap (ContinuousMap.snd : C(X × (X × PUnit), X × PUnit)) (∑ t : Fin 1, ![i, j] t.succ)
            (iterMonom u 1 (fun t => ![i, j] t.succ)))) := rfl
  rw [h2, h1, cohMap_cast, cup_cast_right]; dsimp only [IterProd, π₁]
  simp only [cohCast_trans, cohCast_rfl]
  have hπ₂ : ∀ (k : ℕ) (v : SingCohomology X k),
      cohomologyMap (ContinuousMap.snd : C(X × (X × PUnit), X × PUnit)) k
        (cohomologyMap (ContinuousMap.fst : C(X × PUnit, X)) k v) = cohomologyMap π₂ k v := by
    intro k v; cases k with | zero => apply Subtype.ext; ext σ; rfl | succ k => induction v using Submodule.Quotient.induction_on with | _ φ => rfl
  rw [hπ₂ j (cupPowOdd u j), cohMap_cupPowOdd, cohMap_cupPowOdd]; rfl

private lemma cup_monom_mul {X : Type} [TopologicalSpace X] (a b : SingCohomology X 1)
    (i₁ j₁ i₂ j₂ : ℕ) :
    cupProduct (i₁ + j₁) (i₂ + j₂)
      (cupProduct i₁ j₁ (cupPowOdd a i₁) (cupPowOdd b j₁))
      (cupProduct i₂ j₂ (cupPowOdd a i₂) (cupPowOdd b j₂)) =
    cohomologyCast (by omega : (i₁ + i₂) + (j₁ + j₂) = (i₁ + j₁) + (i₂ + j₂))
      (cupProduct (i₁ + i₂) (j₁ + j₂) (cupPowOdd a (i₁ + i₂)) (cupPowOdd b (j₁ + j₂))) := by
  rw [cupProduct_assoc X i₁ j₁ (i₂ + j₂),
    cup_assoc_right j₁ i₂ j₂, cupProduct_comm X j₁ i₂,
    cup_cast_left, cupProduct_assoc X i₂ j₁ j₂]
  dsimp only
  simp only [cohCast_trans, cup_cast_right]
  rw [cup_assoc_right i₁ i₂ (j₁ + j₂), cohCast_trans,
    cupPowOdd_add a i₁ i₂, cupPowOdd_add b j₁ j₂]

private lemma sq_cup_pow_1 (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (a b : SingCohomology X 1) :
    S.sq 1 2 (cupProduct 1 1 a b) =
      cohomologyCast (by omega : 2 + 1 = 2 + 1) (cupProduct 2 1 (cupPowOdd a 2) (cupPowOdd b 1)) +
      cohomologyCast (by omega : 1 + 2 = 2 + 1) (cupProduct 1 2 (cupPowOdd a 1) (cupPowOdd b 2)) := by
  rw [hS.sq_cartan 1 1 1 a b, Finset.sum_range_succ, Finset.sum_range_one]
  rw [hS.sq_zero 1 a, hS.sq_zero 1 b, hS.sq_degree_eq_cup 1 a, hS.sq_degree_eq_cup 1 b]
  have ha2 : cupProduct 1 1 a a = cupPowOdd a 2 := by
    change cupProduct 1 1 a a = cohomologyCast (by omega : 1 + 1 = 2) (cupProduct 1 1 a (cupPowOdd a 1))
    rw [cupPowOdd_one a]; rfl
  have hb2 : cupProduct 1 1 b b = cupPowOdd b 2 := by
    change cupProduct 1 1 b b = cohomologyCast (by omega : 1 + 1 = 2) (cupProduct 1 1 b (cupPowOdd b 1))
    rw [cupPowOdd_one b]; rfl
  simp only [Nat.le_refl, Nat.zero_le, ↓reduceDIte, Nat.sub_zero, Nat.sub_self,
    ha2, hb2, cupPowOdd_one a, cupPowOdd_one b, cohCast_rfl, add_comm]

private lemma sq2_a2_b (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (a b : SingCohomology X 1) :
    S.sq 2 3 (cupProduct 2 1 (cupPowOdd a 2) (cupPowOdd b 1)) =
      cohomologyCast (by omega : 4 + 1 = 3 + 2) (cupProduct 4 1 (cupPowOdd a 4) (cupPowOdd b 1)) := by
  rw [hS.sq_cartan 2 2 1 (cupPowOdd a 2) (cupPowOdd b 1),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : S.sq 2 1 (cupPowOdd b 1) = 0 := hS.sq_instability 2 (cupPowOdd b 1) (by omega)
  have h1 : S.sq 1 2 (cupPowOdd a 2) = 0 := by
    have := sq_cupPowOdd_pow_two S hS a 1 1; simpa using this
  have h2 : S.sq 2 2 (cupPowOdd a 2) = cupPowOdd a 4 := by
    rw [hS.sq_degree_eq_cup 2 (cupPowOdd a 2), cupPowOdd_add a 2 2]
  rw [h0, h1, h2, hS.sq_zero 1 (cupPowOdd b 1)]
  simp [cupProduct_zero_left, cohCast_rfl]

private lemma sq2_a_b2 (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    {X : Type} [TopologicalSpace X] (a b : SingCohomology X 1) :
    S.sq 2 3 (cohomologyCast (by omega : 1 + 2 = 3) (cupProduct 1 2 (cupPowOdd a 1) (cupPowOdd b 2))) =
      cohomologyCast (by omega : 1 + 4 = 3 + 2) (cupProduct 1 4 (cupPowOdd a 1) (cupPowOdd b 4)) := by
  rw [sq_cast S 2 (by omega : 1 + 2 = 3),
    hS.sq_cartan 2 1 2 (cupPowOdd a 1) (cupPowOdd b 2), map_sum,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h2a : S.sq 2 1 (cupPowOdd a 1) = 0 := hS.sq_instability 2 (cupPowOdd a 1) (by omega)
  have h1b : S.sq 1 2 (cupPowOdd b 2) = 0 := by
    have := sq_cupPowOdd_pow_two S hS b 1 1; simpa using this
  have h2b : S.sq 2 2 (cupPowOdd b 2) = cupPowOdd b 4 := by
    rw [hS.sq_degree_eq_cup 2 (cupPowOdd b 2), cupPowOdd_add b 2 2]
  rw [h2a, h1b, h2b, hS.sq_zero 1 (cupPowOdd a 1)]
  simp [cupProduct_zero_left, cohCast_trans, cohCast_rfl]

private lemma emSpace2_pullback_rp2 (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (ι : EMFundClasses) :
    ∃ (RP : RealProjectiveSpaceData), RealProjectiveSpaceAxioms S RP ∧
      ∃ (Z : Type) (_ : TopologicalSpace Z)
        (p : C(Z, IterProd 2 RP.space)) (f : C(Z, emSpace 2)),
        (∀ q, Function.Injective (cohomologyMap p q)) ∧
        cohomologyMap f 2 (ι.ι 2) =
          cohomologyMap p 2 (cupProduct 1 1
            (cohomologyMap (ContinuousMap.fst : C(IterProd 2 RP.space, RP.space)) 1 RP.x)
            (cohomologyMap ((ContinuousMap.fst : C(RP.space × PUnit, RP.space)).comp
              (ContinuousMap.snd : C(IterProd 2 RP.space, RP.space × PUnit))) 1 RP.x)) := by
  obtain ⟨RP, hRP⟩ := (projectiveSpacesStatement S hS).2
  let X := IterProd 2 RP.space
  let π₁ : C(X, RP.space) := ContinuousMap.fst
  let π₂ : C(X, RP.space) := ContinuousMap.fst.comp (ContinuousMap.snd : C(X, RP.space × PUnit))
  let u : SingCohomology X 2 := cupProduct 1 1 (cohomologyMap π₁ 1 RP.x) (cohomologyMap π₂ 1 RP.x)
  obtain ⟨φ, hφ⟩ := emSimpCohoAndNorm.2 2 (by decide) u
  refine ⟨RP, hRP, GeomReal (singSimpSet X), inferInstance, geomRealCounit X, geomRealMap φ, ?_, ?_⟩
  · intro q x y hxy
    rw [← geomRealUnitCohom_counit X q x, ← geomRealUnitCohom_counit X q y, hxy]
  · apply (geomRealCohomIso (singSimpSet X) 2).1
    rw [geomRealUnitCohom_counit, geomRealUnitCohom_natural, ι.hι 2, hφ]; rfl

theorem emSpace2_H3_span (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (ι : EMFundClasses) (x : SingCohomology (emSpace 2) 3) :
    ∃ a : ZMod 2, x = a • S.sq 1 2 (ι.ι 2) := by
  have hne : S.sq 1 2 (ι.ι 2) ≠ 0 := by
    obtain ⟨RP, hRP, Z, _, p, f, hp_inj, hf⟩ := emSpace2_pullback_rp2 S hS ι
    intro h0
    let a : SingCohomology (IterProd 2 RP.space) 1 :=
      cohomologyMap (ContinuousMap.fst : C(IterProd 2 RP.space, RP.space)) 1 RP.x
    let b : SingCohomology (IterProd 2 RP.space) 1 :=
      cohomologyMap ((ContinuousMap.fst : C(RP.space × PUnit, RP.space)).comp
        (ContinuousMap.snd : C(IterProd 2 RP.space, RP.space × PUnit))) 1 RP.x
    have hf' : cohomologyMap p 2 (cupProduct 1 1 a b) = cohomologyMap f 2 (ι.ι 2) := hf.symm
    have h1 : S.sq 1 2 (cupProduct 1 1 a b) = 0 := by
      apply hp_inj 3; rw [map_zero]
      change cohomologyMap p (2 + 1) (S.sq 1 2 (cupProduct 1 1 a b)) = 0
      rw [← hS.natural 1 p 2, hf', hS.natural 1 f 2, h0, map_zero]
    rw [sq_cup_pow_1 S hS a b] at h1
    let e₁ : Fin 2 → ℕ := ![2, 1]
    let e₂ : Fin 2 → ℕ := ![1, 2]
    have hne12 : e₁ ≠ e₂ := fun h => by have := congrFun h 0; simp [e₁, e₂] at this
    let Sset : Finset (Fin 2 → ℕ) := {e₁, e₂}
    have hSdeg : ∀ e ∈ Sset, (∑ t, e t) = 3 := fun e he => by
      simp only [Sset, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [e₁, e₂]
    have hsum : ∑ e ∈ Sset.attach, (1 : ZMod 2) • cohomologyCast (hSdeg e.1 e.2) (iterMonom RP.x 2 e.1) = 0 := by
      have hpair : Sset.attach = {⟨e₁, by simp [Sset]⟩, ⟨e₂, by simp [Sset]⟩} := by
        ext ⟨e, he⟩; simp [Sset]; tauto
      rw [hpair, Finset.sum_pair (fun h => hne12 (congrArg Subtype.val h))]
      simp only [one_smul]
      have hm1 := iterMonom2_eq RP.x 2 1
      have hm2 := iterMonom2_eq RP.x 1 2
      simpa [e₁, e₂, a, b, hm1, hm2, cohCast_trans] using h1
    have hc := iterMonom_coeff_eq_zero RP.x hRP.pow_ne_zero 2 3 Sset hSdeg (fun _ => 1) hsum e₁ (by simp [Sset])
    exact one_ne_zero hc
  rcases emSpace2_H3_dim_le_one x (S.sq 1 2 (ι.ι 2)) hne with rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

theorem emSpace2_H4_span (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (ι : EMFundClasses) (x : SingCohomology (emSpace 2) 4) :
    ∃ a : ZMod 2, x = a • cupProduct 2 2 (ι.ι 2) (ι.ι 2) := by
  have hne : cupProduct 2 2 (ι.ι 2) (ι.ι 2) ≠ 0 := by
    obtain ⟨RP, hRP, Z, _, p, f, hp_inj, hf⟩ := emSpace2_pullback_rp2 S hS ι
    intro h0
    let a : SingCohomology (IterProd 2 RP.space) 1 :=
      cohomologyMap (ContinuousMap.fst : C(IterProd 2 RP.space, RP.space)) 1 RP.x
    let b : SingCohomology (IterProd 2 RP.space) 1 :=
      cohomologyMap ((ContinuousMap.fst : C(RP.space × PUnit, RP.space)).comp
        (ContinuousMap.snd : C(IterProd 2 RP.space, RP.space × PUnit))) 1 RP.x
    have hf' : cohomologyMap p 2 (cupProduct 1 1 a b) = cohomologyMap f 2 (ι.ι 2) := hf.symm
    have h1 : cupProduct 2 2 (cupProduct 1 1 a b) (cupProduct 1 1 a b) = 0 := by
      apply hp_inj 4; rw [map_zero]
      change cohomologyMap p (2 + 2) (cupProduct 2 2 (cupProduct 1 1 a b) (cupProduct 1 1 a b)) = 0
      rw [cupProduct_natural, hf', ← cupProduct_natural, h0, map_zero]
    have h2 : cupProduct 2 2 (cupPowOdd a 2) (cupPowOdd b 2) = 0 := by
      have hm := cup_monom_mul a b 1 1 1 1
      rw [cupPowOdd_one a, cupPowOdd_one b] at hm
      simpa [hm] using h1
    let e₀ : Fin 2 → ℕ := ![2, 2]
    let Sset : Finset (Fin 2 → ℕ) := {e₀}
    have hSdeg : ∀ e ∈ Sset, (∑ t, e t) = 4 := fun e he => by
      simp only [Sset, Finset.mem_singleton] at he; subst he; simp [e₀]
    have hsum : ∑ e ∈ Sset.attach, (1 : ZMod 2) • cohomologyCast (hSdeg e.1 e.2) (iterMonom RP.x 2 e.1) = 0 := by
      have hsing : Sset.attach = {⟨e₀, by simp [Sset]⟩} := by ext ⟨e, he⟩; simp [Sset] at he ⊢; exact he
      rw [hsing, Finset.sum_singleton, one_smul]
      simpa [e₀, a, b, iterMonom2_eq RP.x 2 2] using h2
    have hc := iterMonom_coeff_eq_zero RP.x hRP.pow_ne_zero 2 4 Sset hSdeg (fun _ => 1) hsum e₀ (by simp [Sset])
    exact one_ne_zero hc
  rcases emSpace2_deg4_dim_le_one x (cupProduct 2 2 (ι.ι 2) (ι.ι 2)) hne with rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

theorem emSpace2_H7_indep (S : SteenrodSquareOperations) (hS : SteenrodSquaresAxioms S)
    (ι : EMFundClasses) (a c : ZMod 2)
    (h0 : a • cupProduct 4 3 (cupProduct 2 2 (ι.ι 2) (ι.ι 2)) (S.sq 1 2 (ι.ι 2)) +
          c • cupProduct 2 5 (ι.ι 2) (S.sq 2 3 (S.sq 1 2 (ι.ι 2))) = 0) :
    a = 0 ∧ c = 0 := by
  obtain ⟨RP, hRP, Z, _, p, f, hp_inj, hf⟩ := emSpace2_pullback_rp2 S hS ι
  let x₁ : SingCohomology (IterProd 2 RP.space) 1 :=
    cohomologyMap (ContinuousMap.fst : C(IterProd 2 RP.space, RP.space)) 1 RP.x
  let x₂ : SingCohomology (IterProd 2 RP.space) 1 :=
    cohomologyMap ((ContinuousMap.fst : C(RP.space × PUnit, RP.space)).comp
      (ContinuousMap.snd : C(IterProd 2 RP.space, RP.space × PUnit))) 1 RP.x
  let u : SingCohomology (IterProd 2 RP.space) 2 := cupProduct 1 1 x₁ x₂
  have hf' : cohomologyMap p 2 u = cohomologyMap f 2 (ι.ι 2) := hf.symm
  have hnat1 : ∀ {Y} [TopologicalSpace Y] (g : C(Z, Y)) (v : SingCohomology Y 2),
      cohomologyMap g 3 (S.sq 1 2 v) = S.sq 1 2 (cohomologyMap g 2 v) := fun g v => (hS.natural 1 g 2 v).symm
  have hnat2 : ∀ {Y} [TopologicalSpace Y] (g : C(Z, Y)) (v : SingCohomology Y 3),
      cohomologyMap g 5 (S.sq 2 3 v) = S.sq 2 3 (cohomologyMap g 3 v) := fun g v => (hS.natural 2 g 3 v).symm
  have hcup43 : ∀ {Y} [TopologicalSpace Y] (g : C(Z, Y)) (v : SingCohomology Y 4) (w : SingCohomology Y 3),
      cohomologyMap g 7 (cupProduct 4 3 v w) = cupProduct 4 3 (cohomologyMap g 4 v) (cohomologyMap g 3 w) :=
    fun g v w => cupProduct_natural g 4 3 v w
  have hcup25 : ∀ {Y} [TopologicalSpace Y] (g : C(Z, Y)) (v : SingCohomology Y 2) (w : SingCohomology Y 5),
      cohomologyMap g 7 (cupProduct 2 5 v w) = cupProduct 2 5 (cohomologyMap g 2 v) (cohomologyMap g 5 w) :=
    fun g v w => cupProduct_natural g 2 5 v w
  have hcup22 : ∀ {Y} [TopologicalSpace Y] (g : C(Z, Y)) (v w : SingCohomology Y 2),
      cohomologyMap g 4 (cupProduct 2 2 v w) = cupProduct 2 2 (cohomologyMap g 2 v) (cohomologyMap g 2 w) :=
    fun g v w => cupProduct_natural g 2 2 v w
  have hu : a • cupProduct 4 3 (cupProduct 2 2 u u) (S.sq 1 2 u) +
            c • cupProduct 2 5 u (S.sq 2 3 (S.sq 1 2 u)) = 0 := by
    apply hp_inj 7
    rw [map_zero, map_add, map_smul, map_smul, hcup43, hcup22, hnat1, hcup25, hnat2, hnat1,
      hf', ← hnat1, ← hnat2, ← hcup22, ← hcup43, ← hcup25,
      ← (cohomologyMap f 7).map_smul, ← (cohomologyMap f 7).map_smul, ← (cohomologyMap f 7).map_add, h0, map_zero]
  have hu2 : cupProduct 2 2 u u = cupProduct 2 2 (cupPowOdd x₁ 2) (cupPowOdd x₂ 2) := by
    have hm := cup_monom_mul x₁ x₂ 1 1 1 1
    rw [cupPowOdd_one x₁, cupPowOdd_one x₂] at hm; simpa [u] using hm
  have hterm1 : cupProduct 4 3 (cupProduct 2 2 u u) (S.sq 1 2 u) =
      cohomologyCast (by omega : 4 + 3 = 7) (cupProduct 4 3 (cupPowOdd x₁ 4) (cupPowOdd x₂ 3)) +
      cohomologyCast (by omega : 3 + 4 = 7) (cupProduct 3 4 (cupPowOdd x₁ 3) (cupPowOdd x₂ 4)) := by
    rw [hu2]; dsimp only [u]
    rw [sq_cup_pow_1 S hS x₁ x₂, map_add, cup_cast_right, cup_cast_right,
      cup_monom_mul x₁ x₂ 2 2 2 1, cup_monom_mul x₁ x₂ 2 2 1 2, cohCast_trans, cohCast_trans]
  have hsq21 : S.sq 2 3 (S.sq 1 2 u) =
      cohomologyCast (by omega : 4 + 1 = 5) (cupProduct 4 1 (cupPowOdd x₁ 4) (cupPowOdd x₂ 1)) +
      cohomologyCast (by omega : 1 + 4 = 5) (cupProduct 1 4 (cupPowOdd x₁ 1) (cupPowOdd x₂ 4)) := by
    dsimp only [u]
    rw [sq_cup_pow_1 S hS x₁ x₂, map_add, cohCast_rfl, sq2_a2_b S hS x₁ x₂, sq2_a_b2 S hS x₁ x₂]
  have hterm2 : cupProduct 2 5 u (S.sq 2 3 (S.sq 1 2 u)) =
      cohomologyCast (by omega : 5 + 2 = 7) (cupProduct 5 2 (cupPowOdd x₁ 5) (cupPowOdd x₂ 2)) +
      cohomologyCast (by omega : 2 + 5 = 7) (cupProduct 2 5 (cupPowOdd x₁ 2) (cupPowOdd x₂ 5)) := by
    have hu1 : u = cupProduct 1 1 (cupPowOdd x₁ 1) (cupPowOdd x₂ 1) := by simp only [u, cupPowOdd_one]
    rw [hsq21, map_add, cup_cast_right, cup_cast_right, hu1,
      cup_monom_mul x₁ x₂ 1 1 4 1, cup_monom_mul x₁ x₂ 1 1 1 4, cohCast_trans, cohCast_trans]
  rw [hterm1, hterm2, smul_add, smul_add] at hu
  let e1 : Fin 2 → ℕ := ![4, 3]; let e2 : Fin 2 → ℕ := ![3, 4]
  let e3 : Fin 2 → ℕ := ![5, 2]; let e4 : Fin 2 → ℕ := ![2, 5]
  let Sset : Finset (Fin 2 → ℕ) := {e1, e2, e3, e4}
  have hSdeg : ∀ e ∈ Sset, (∑ t, e t) = 7 := fun e he => by
    simp only [Sset, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [e1, e2, e3, e4]
  let coeff : (Fin 2 → ℕ) → ZMod 2 := fun e => if e 0 = 4 ∨ e 0 = 3 then a else c
  let p1 : {e // e ∈ Sset} := ⟨e1, by simp [Sset]⟩; let p2 : {e // e ∈ Sset} := ⟨e2, by simp [Sset]⟩
  let p3 : {e // e ∈ Sset} := ⟨e3, by simp [Sset]⟩; let p4 : {e // e ∈ Sset} := ⟨e4, by simp [Sset]⟩
  have hsum : ∑ e ∈ Sset.attach, coeff e.1 • cohomologyCast (hSdeg e.1 e.2) (iterMonom RP.x 2 e.1) = 0 := by
    have h4 : Sset.attach = {p1, p2, p3, p4} := by
      ext ⟨e, he⟩; simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton,
        Subtype.mk.injEq, true_iff, p1, p2, p3, p4]; simpa [Sset] using he
    have hn1 : p1 ∉ ({p2, p3, p4} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, p1, p2, p3, p4]
      rintro (h | h | h) <;> (have := congrFun h 0; simp [e1, e2, e3, e4] at this)
    have hn2 : p2 ∉ ({p3, p4} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, p2, p3, p4]
      rintro (h | h) <;> (have := congrFun h 0; simp [e2, e3, e4] at this)
    have hn3 : p3 ≠ p4 := fun h => by have := congrFun (congrArg Subtype.val h) 0; simp [p3, p4, e3, e4] at this
    rw [h4, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_pair hn3]
    have hm1 := iterMonom2_eq RP.x 4 3; have hm2 := iterMonom2_eq RP.x 3 4
    have hm3 := iterMonom2_eq RP.x 5 2; have hm4 := iterMonom2_eq RP.x 2 5
    simpa [p1, p2, p3, p4, coeff, e1, e2, e3, e4, x₁, x₂, hm1, hm2, hm3, hm4, cohCast_trans, add_assoc] using hu
  have hall := iterMonom_coeff_eq_zero RP.x hRP.pow_ne_zero 2 7 Sset hSdeg coeff hsum
  exact ⟨by simpa [coeff, e1] using hall e1 (by simp [Sset]), by simpa [coeff, e3] using hall e3 (by simp [Sset])⟩
end
end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.Ker6Lift.EM2Cohom.EM2RP2
