import HopfInvariantOne.Specs.ProjectiveSpaces
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZLeibniz

/-!
# Iterated Products and Linear Independence of Cross-Product Monomials

Defines the iterated product `IterProd m X = X × (X × (... × PUnit))`, the cross-product
monomials `iterMonom u m e ∈ H^{∑ e}(X^m; ℤ₂)`, and the iterated Eilenberg–Zilber cycles
`iterCycle m d c`. Uses `evalCohom_crossProd_ezShuffle` to prove that when `u^k ≠ 0` for all `k`,
the monomials `iterMonom u m e` of fixed total degree are linearly independent over `ℤ₂`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.IterProd

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.CyclePairing
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZShuffle
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.EZLeibniz

/-- Iterated product `X^m = X × (X × (... × PUnit))`. -/
def IterProd : ℕ → Type → Type
  | 0, _ => PUnit
  | m + 1, X => X × IterProd m X

instance instTopIterProd (m : ℕ) (X : Type) [TopologicalSpace X] :
    TopologicalSpace (IterProd m X) :=
  match m with
  | 0 => inferInstanceAs (TopologicalSpace PUnit)
  | m + 1 => @instTopologicalSpaceProd X (IterProd m X) _ (instTopIterProd m X)

/-- Iterated cross-product monomial `u^{e 0} × u^{e 1} × ⋯ × u^{e (m-1)}` on `IterProd m X`. -/
noncomputable def iterMonom {X : Type} [TopologicalSpace X] (u : SingCohomology X 1) :
    ∀ (m : ℕ) (e : Fin m → ℕ), SingCohomology (IterProd m X) (∑ t : Fin m, e t)
  | 0, _ => cohomologyOne PUnit
  | m + 1, e =>
      cohomologyCast (Fin.sum_univ_succ e).symm
        (crossProd (e 0) (∑ t : Fin m, e t.succ)
          (cupPowOdd u (e 0)) (iterMonom u m (fun t => e t.succ)))

/-- Iterated Eilenberg–Zilber shuffle chain on `IterProd m X`. -/
noncomputable def iterCycle {X : Type} [TopologicalSpace X] :
    ∀ (m : ℕ) (d : Fin m → ℕ) (c : ∀ t : Fin m, SingChain X (d t)),
      SingChain (IterProd m X) (∑ t : Fin m, d t)
  | 0, _, _ => Finsupp.single (ContinuousMap.const _ PUnit.unit) (1 : ZMod 2)
  | m + 1, d, c =>
      (Fin.sum_univ_succ d).symm ▸
        ezShuffle (d 0) (∑ t : Fin m, d t.succ) (c 0)
          (iterCycle m (fun t => d t.succ) (fun t => c t.succ))

private lemma isSingCycle_cast {Z : Type} [TopologicalSpace Z] {a b : ℕ} (h : a = b)
    (c : SingChain Z a) (hc : IsSingCycle a c) : IsSingCycle b (h ▸ c) := by
  subst h; exact hc

lemma isSingCycle_iterCycle {X : Type} [TopologicalSpace X] :
    ∀ (m : ℕ) (d : Fin m → ℕ) (c : ∀ t : Fin m, SingChain X (d t)),
      (∀ t, IsSingCycle (d t) (c t)) →
      IsSingCycle (∑ t : Fin m, d t) (iterCycle m d c)
  | 0, _, _, _ => trivial
  | m + 1, d, c, hc =>
      isSingCycle_cast (Fin.sum_univ_succ d).symm _
        (isSingCycle_ezShuffle (c 0) (iterCycle m (fun t => d t.succ) (fun t => c t.succ))
          (hc 0) (isSingCycle_iterCycle m (fun t => d t.succ) (fun t => c t.succ) (fun t => hc t.succ)))

private lemma evalCohom_cast_chain {Z : Type} [TopologicalSpace Z] {a b : ℕ} (h : a = b)
    (c : SingChain Z a) (hc : IsSingCycle a c) (α : SingCohomology Z b) :
    evalCohom b (h ▸ c) (isSingCycle_cast h c hc) α =
      evalCohom a c hc (cohomologyCast h.symm α) := by
  subst h; rfl

private lemma cohomologyCast_trans {Z : Type} [TopologicalSpace Z] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (α : SingCohomology Z a) :
    cohomologyCast h2 (cohomologyCast h1 α) = cohomologyCast (h1.trans h2) α := by
  subst h1; subst h2; rfl

private lemma cohomCast_eq_cohomologyCast {Z : Type} [TopologicalSpace Z] {a b : ℕ}
    (h : a = b) (α : SingCohomology Z a) :
    cohomCast h α = cohomologyCast h α := by
  subst h; rfl

/-- Diagonal pairing of `iterMonom` against `iterCycle`. -/
theorem evalCohom_iterMonom_iterCycle {X : Type} [TopologicalSpace X]
    (u : SingCohomology X 1) :
    ∀ (m : ℕ) (e d : Fin m → ℕ) (h : (∑ t, e t) = ∑ t, d t)
      (c : ∀ t : Fin m, SingChain X (d t)) (hc : ∀ t, IsSingCycle (d t) (c t)),
      evalCohom (∑ t, d t) (iterCycle m d c) (isSingCycle_iterCycle m d c hc)
        (cohomologyCast h (iterMonom u m e)) =
      if e = d then ∏ t : Fin m, evalCohom (d t) (c t) (hc t) (cupPowOdd u (d t)) else 0
  | 0, e, d, h, _, _ => by
      have hed : e = d := Subsingleton.elim e d
      simp only [hed, ↓reduceIte, Finset.univ_eq_empty, Finset.prod_empty, iterMonom, iterCycle]
      have h0 : h = rfl := Subsingleton.elim _ _
      subst h0
      change evalCochain 0 (cohomologyOne PUnit).1
        (Finsupp.single (ContinuousMap.const _ PUnit.unit) 1) = 1
      rw [evalCochain_single]
      rfl
  | m + 1, e, d, h, c, hc => by
      simp only [iterMonom, iterCycle, isSingCycle_iterCycle]
      have hstep := evalCohom_cast_chain (Fin.sum_univ_succ d).symm
        (ezShuffle (d 0) (∑ t : Fin m, d t.succ) (c 0)
          (iterCycle m (fun t => d t.succ) (fun t => c t.succ)))
        (isSingCycle_ezShuffle (c 0) (iterCycle m (fun t => d t.succ) (fun t => c t.succ))
          (hc 0) (isSingCycle_iterCycle m (fun t => d t.succ) (fun t => c t.succ) (fun t => hc t.succ)))
        (cohomologyCast h (cohomologyCast (Fin.sum_univ_succ e).symm
          (crossProd (e 0) (∑ t : Fin m, e t.succ)
            (cupPowOdd u (e 0)) (iterMonom u m (fun t => e t.succ)))))
      refine hstep.trans ?_
      rw [cohomologyCast_trans, cohomologyCast_trans]
      have hpq : e 0 + ∑ t : Fin m, e t.succ = d 0 + ∑ t : Fin m, d t.succ := by
        rw [← Fin.sum_univ_succ e, ← Fin.sum_univ_succ d]; exact h
      rw [← cohomCast_eq_cohomologyCast hpq]
      rw [evalCohom_crossProd_ezShuffle hpq (cupPowOdd u (e 0)) (iterMonom u m (fun t => e t.succ))
        (c 0) (iterCycle m (fun t => d t.succ) (fun t => c t.succ))
        (hc 0) (isSingCycle_iterCycle m (fun t => d t.succ) (fun t => c t.succ) (fun t => hc t.succ))]
      by_cases h0 : e 0 = d 0
      · simp only [h0, ↓reduceDIte]
        rw [cohomCast_eq_cohomologyCast, cohomCast_eq_cohomologyCast]
        have htail : (∑ t : Fin m, e t.succ) = ∑ t : Fin m, d t.succ := by omega
        rw [evalCohom_iterMonom_iterCycle u m (fun t => e t.succ) (fun t => d t.succ) htail
          (fun t => c t.succ) (fun t => hc t.succ)]
        have hcast0 : ∀ {a b : ℕ} (hab : a = b), cohomologyCast hab (cupPowOdd u a) = cupPowOdd u b := by
          intro a b hab; subst hab; rfl
        rw [hcast0 h0]
        by_cases ht : (fun t : Fin m => e t.succ) = (fun t : Fin m => d t.succ)
        · have hed : e = d := by
            ext t; refine Fin.cases ?_ ?_ t
            · exact h0
            · intro j; exact congrFun ht j
          simp only [ht, hed, ↓reduceIte, Fin.prod_univ_succ]
        · have hed : e ≠ d := fun heq => ht (by ext t; exact congrFun heq t.succ)
          simp only [ht, hed, ↓reduceIte, mul_zero]
      · have hed : e ≠ d := fun heq => h0 (congrFun heq 0)
        simp only [h0, hed, ↓reduceDIte, ↓reduceIte]

/-- If every odd cup power `u^k` is nonzero, then cross-product monomials `iterMonom u m e` of
fixed total degree `D` are linearly independent over `ℤ₂`. -/
theorem iterMonom_coeff_eq_zero {X : Type} [TopologicalSpace X]
    (u : SingCohomology X 1) (hu : ∀ k : ℕ, cupPowOdd u k ≠ 0)
    (m D : ℕ) (S : Finset (Fin m → ℕ)) (hS : ∀ e ∈ S, (∑ t, e t) = D)
    (coeff : (Fin m → ℕ) → ZMod 2)
    (hsum : ∑ e ∈ S.attach, coeff e.1 • cohomologyCast (hS e.1 e.2) (iterMonom u m e.1) = 0) :
    ∀ d ∈ S, coeff d = 0 := by
  intro d hd
  have hcyc : ∀ t : Fin m, ∃ (c : SingChain X (d t)) (hc : IsSingCycle (d t) c),
      evalCohom (d t) c hc (cupPowOdd u (d t)) = 1 :=
    fun t => exists_cycle_eval_eq_one (d t) (cupPowOdd u (d t)) (hu (d t))
  choose c hc heval using hcyc
  let hdD : (∑ t, d t) = D := hS d hd
  have h0 : evalCohom (∑ t, d t) (iterCycle m d c) (isSingCycle_iterCycle m d c hc)
      (cohomologyCast hdD.symm
        (∑ e ∈ S.attach, coeff e.1 • cohomologyCast (hS e.1 e.2) (iterMonom u m e.1))) = 0 := by
    rw [hsum, map_zero, map_zero]
  rw [map_sum, map_sum] at h0
  have hterm : ∀ e ∈ S.attach,
      evalCohom (∑ t, d t) (iterCycle m d c) (isSingCycle_iterCycle m d c hc)
        (cohomologyCast hdD.symm (coeff e.1 • cohomologyCast (hS e.1 e.2) (iterMonom u m e.1))) =
      if e.1 = d then coeff d else 0 := by
    intro e _
    rw [map_smul, map_smul, cohomologyCast_trans,
      evalCohom_iterMonom_iterCycle u m e.1 d ((hS e.1 e.2).trans hdD.symm) c hc]
    split_ifs with hed
    · subst hed
      simp [heval, smul_eq_mul]
    · simp
  rw [Finset.sum_congr rfl hterm] at h0
  rw [Finset.sum_eq_single ⟨d, hd⟩] at h0
  · simpa using h0
  · intro e _ hne
    have : e.1 ≠ d := fun h => hne (Subtype.ext h)
    simp [this]
  · intro hnot; exact absurd (Finset.mem_attach S ⟨d, hd⟩) hnot

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Indep.IterProd
