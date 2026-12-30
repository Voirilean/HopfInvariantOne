import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderIndepSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleBoundary

/-!
# Linear independence of symmetric cross-terms via the Eilenberg–Zilber shuffle product

Proves `CupCrossLinearIndep` by representing cohomology classes of degree `≥ 1` by normalized
cocycles (via `NormRep.rep_by_simpMap`) and pairing the linear relation against Eilenberg–Zilber
shuffle cycles `ezShuffleCycle p' q' zᵢ z_u`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.Basic

open CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderIndepSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Impl.Cohomology.Excision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.Duality
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleEval
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleBoundary

/-- Every singular cohomology class of degree `m + 1 ≥ 1` has a normalized cocycle representative. -/
private lemma exists_normalized_cocycle {X : Type} [TopologicalSpace X] (m : ℕ)
    (x : SingCohomology X (m + 1)) :
    ∃ z : LinearMap.ker (coboundary X (m + 1)),
      toCohomologyClass (m + 1) z = x ∧ IsNormalizedCochain z.1 := by
  obtain ⟨φ, hφ⟩ := rep_by_simpMap (m + 1) (Nat.succ_pos m) x
  let z : LinearMap.ker (coboundary X (m + 1)) :=
    ⟨fun σ => (φ.toFun (m + 1) σ).1 (𝟙 (SimplexCategory.mk (m + 1))), by
      ext σ
      change ∑ i : Fin (m + 3), (φ.toFun (m + 1) ((singSimpSet X).map (SimplexCategory.δ i) σ)).1
        (𝟙 (SimplexCategory.mk (m + 1))) = 0
      have hsum : (∑ i : Fin (m + 3),
          (φ.toFun (m + 1) ((singSimpSet X).map (SimplexCategory.δ i) σ)).1
            (𝟙 (SimplexCategory.mk (m + 1)))) =
          ∑ i : Fin (m + 3),
            (φ.toFun (m + 2) σ).1 (SimplexCategory.δ i ≫ 𝟙 (SimplexCategory.mk (m + 2))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [φ.naturality (SimplexCategory.δ i) σ]
        change (φ.toFun (m + 2) σ).1 (𝟙 _ ≫ SimplexCategory.δ i) = _
        rw [Category.id_comp, Category.comp_id]
      rw [hsum]
      exact (φ.toFun (m + 2) σ).2.2 (𝟙 (SimplexCategory.mk (m + 2)))⟩
  refine ⟨z, hφ, ?_⟩
  intro k σ α hnotinj
  change (φ.toFun (m + 1) ((singSimpSet X).map α σ)).1 (𝟙 (SimplexCategory.mk (m + 1))) = 0
  rw [φ.naturality α σ]
  change (φ.toFun k σ).1 (𝟙 _ ≫ α) = 0
  rw [Category.id_comp]
  exact (φ.toFun k σ).2.1 α hnotinj

private lemma cochainCast_trans {Z : Type} [TopologicalSpace Z] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (f : SingCochain Z a) :
    cochainCast h2 (cochainCast h1 f) = cochainCast (h1.trans h2) f := by
  subst h1; subst h2; rfl

private lemma cochainCast_rfl {Z : Type} [TopologicalSpace Z] {a : ℕ}
    (h : a = a) (f : SingCochain Z a) :
    cochainCast h f = f := rfl

private lemma evalClass_cohomologyCast {Z : Type} [TopologicalSpace Z] {m n : ℕ}
    (h : m = n + 1) (c : LinearMap.ker (boundary Z n)) (φ : LinearMap.ker (coboundary Z m)) :
    evalClass Z n c (cohomologyCast h (toCohomologyClass m φ)) =
    evalCochain Z (n + 1) (cochainCast h φ.1) c.1 := by
  subst h
  rfl

private lemma evalClass_cohomologyCast_cup {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a b n : ℕ} (hdeg : (a + 1) + (b + 1) = n + 1)
    (c : LinearMap.ker (boundary (X × Y) n))
    (φ : LinearMap.ker (coboundary X (a + 1))) (ψ : LinearMap.ker (coboundary Y (b + 1))) :
    evalClass (X × Y) n c
      (cohomologyCast hdeg
        (cupProduct (a + 1) (b + 1)
          (cohomologyMap ContinuousMap.fst (a + 1) (toCohomologyClass (a + 1) φ))
          (cohomologyMap ContinuousMap.snd (b + 1) (toCohomologyClass (b + 1) ψ)))) =
    evalCochain (X × Y) (n + 1)
      (cochainCast hdeg
        (cupCochain (a + 1) (b + 1)
          (cochainPullback ContinuousMap.fst (a + 1) φ.1)
          (cochainPullback ContinuousMap.snd (b + 1) ψ.1)))
      c.1 := by
  exact evalClass_cohomologyCast hdeg c _

private lemma evalClass_ezShuffle_matching {X : Type} [TopologicalSpace X]
    (p' q' : ℕ)
    (φ : LinearMap.ker (coboundary X (p' + 1))) (hφ : IsNormalizedCochain φ.1)
    (ψ : LinearMap.ker (coboundary X (q' + 1))) (hψ : IsNormalizedCochain ψ.1)
    (z : LinearMap.ker (boundary X p')) (w : LinearMap.ker (boundary X q')) :
    evalClass (X × X) (p' + q' + 1) (ezShuffleCycle p' q' z w)
      (cohomologyCast (by omega : (p' + 1) + (q' + 1) = (p' + q' + 1) + 1)
        (cupProduct (p' + 1) (q' + 1)
          (cohomologyMap ContinuousMap.fst (p' + 1) (toCohomologyClass (p' + 1) φ))
          (cohomologyMap ContinuousMap.snd (q' + 1) (toCohomologyClass (q' + 1) ψ)))) =
    evalClass X p' z (toCohomologyClass (p' + 1) φ) *
      evalClass X q' w (toCohomologyClass (q' + 1) ψ) := by
  rw [evalClass_cohomologyCast_cup]
  change evalCochain (X × X) ((p' + q' + 1) + 1) _ (chainCast _ (ezShuffle (p' + 1) (q' + 1) z.1 w.1)) = _
  rw [evalCochain_chainCast, cochainCast_trans, cochainCast_rfl]
  exact evalCochain_cup_ezShuffle_eq (p' + 1) (q' + 1) φ.1 hφ ψ.1 hψ z.1 w.1

private lemma evalClass_ezShuffle_swapped {X : Type} [TopologicalSpace X]
    (p' q' : ℕ) (hne : p' ≠ q')
    (φ : LinearMap.ker (coboundary X (q' + 1))) (hφ : IsNormalizedCochain φ.1)
    (ψ : LinearMap.ker (coboundary X (p' + 1))) (hψ : IsNormalizedCochain ψ.1)
    (z : LinearMap.ker (boundary X p')) (w : LinearMap.ker (boundary X q')) :
    evalClass (X × X) (p' + q' + 1) (ezShuffleCycle p' q' z w)
      (cohomologyCast (by omega : (q' + 1) + (p' + 1) = (p' + q' + 1) + 1)
        (cupProduct (q' + 1) (p' + 1)
          (cohomologyMap ContinuousMap.fst (q' + 1) (toCohomologyClass (q' + 1) φ))
          (cohomologyMap ContinuousMap.snd (p' + 1) (toCohomologyClass (p' + 1) ψ)))) = 0 := by
  rw [evalClass_cohomologyCast_cup]
  change evalCochain (X × X) ((p' + q' + 1) + 1) _ (chainCast _ (ezShuffle (p' + 1) (q' + 1) z.1 w.1)) = 0
  rw [evalCochain_chainCast, cochainCast_trans]
  exact evalCochain_cup_ezShuffle_ne (Nat.add_comm (q' + 1) (p' + 1)) (by omega) φ.1 hφ ψ.1 hψ z.1 w.1

private lemma cohomologyCast_trans {Z : Type} [TopologicalSpace Z] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : SingCohomology Z a) :
    cohomologyCast h2 (cohomologyCast h1 x) = cohomologyCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

/-- Eilenberg–Zilber linear independence of symmetric cross-terms in `H^{p+q}(X × X; ℤ₂)`. -/
theorem cupCrossLinearIndep : CupCrossLinearIndep := by
  intro X _ p q hp hq hpq u v₁ v₂ hu hindep a b hrel
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hne : p' ≠ q' := by omega
  obtain ⟨φ_u, hφ_u, hnorm_u⟩ := exists_normalized_cocycle q' u
  obtain ⟨φ₁, hφ₁, hnorm₁⟩ := exists_normalized_cocycle p' v₁
  obtain ⟨φ₂, hφ₂, hnorm₂⟩ := exists_normalized_cocycle p' v₂
  obtain ⟨z_u, hz_u⟩ := exists_cycle_of_ne_zero X q' u hu
  obtain ⟨z₁, z₂, hz11, hz12, hz21, hz22⟩ := exists_dual_cycles_of_linearIndep X p' v₁ v₂ hindep
  have hdeg : (p' + 1) + (q' + 1) = (p' + q' + 1) + 1 := by omega
  have hrel' := congrArg (cohomologyCast hdeg) hrel
  simp only [map_add, map_smul, map_zero, cohomologyCast_trans] at hrel'
  rw [← hφ_u] at hrel' hz_u
  rw [← hφ₁] at hrel' hz11 hz21
  rw [← hφ₂] at hrel' hz12 hz22
  have heval1 := congrArg (evalClass (X × X) (p' + q' + 1) (ezShuffleCycle p' q' z₁ z_u)) hrel'
  simp only [map_add, map_smul, map_zero, smul_eq_mul,
    evalClass_ezShuffle_matching p' q' φ₁ hnorm₁ φ_u hnorm_u z₁ z_u,
    evalClass_ezShuffle_matching p' q' φ₂ hnorm₂ φ_u hnorm_u z₁ z_u,
    evalClass_ezShuffle_swapped p' q' hne φ_u hnorm_u φ₁ hnorm₁ z₁ z_u,
    evalClass_ezShuffle_swapped p' q' hne φ_u hnorm_u φ₂ hnorm₂ z₁ z_u,
    hz11, hz12, hz_u, mul_one, mul_zero, add_zero, zero_add] at heval1
  have heval2 := congrArg (evalClass (X × X) (p' + q' + 1) (ezShuffleCycle p' q' z₂ z_u)) hrel'
  simp only [map_add, map_smul, map_zero, smul_eq_mul,
    evalClass_ezShuffle_matching p' q' φ₁ hnorm₁ φ_u hnorm_u z₂ z_u,
    evalClass_ezShuffle_matching p' q' φ₂ hnorm₂ φ_u hnorm_u z₂ z_u,
    evalClass_ezShuffle_swapped p' q' hne φ_u hnorm_u φ₁ hnorm₁ z₂ z_u,
    evalClass_ezShuffle_swapped p' q' hne φ_u hnorm_u φ₂ hnorm₂ z₂ z_u,
    hz21, hz22, hz_u, mul_one, mul_zero, add_zero, zero_add] at heval2
  exact ⟨heval1, heval2⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.Basic
