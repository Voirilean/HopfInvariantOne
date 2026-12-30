import HopfInvariantOne.Specs.CupSquareFromSlicesAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleBoundary
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleEval

/-!
# Relative Cross-Product Non-Vanishing via Eilenberg–Zilber Shuffles

Proves that for any two pairs `(A, A₀)` and `(B, B₀)` and nonzero relative cohomology classes
`x ∈ H^{p+1}(A, A₀; ℤ₂)` and `y ∈ H^{q+1}(B, B₀; ℤ₂)` admitting normalized relative cocycle
representatives, their relative cup product `relCupToSumSucc p q (fst^* x) (snd^* y)` is nonzero
in `RelSumCohomology (A × B) (A₀ × B) (A × B₀) ((p + 1) + (q + 1))`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Cup.RelCrossCup

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CupSquareFromSlicesAux
open HopfInvariantOne.Impl.Cohomology.Excision
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.Duality
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleBoundary
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.IndepEZ.ShuffleEval

noncomputable section

/-- Submodule of singular `n`-chains supported in `A₀ ⊆ A`. -/
def chainSubmodule {A : Type} [TopologicalSpace A] (A₀ : Set A) (n : ℕ) :
    Submodule (ZMod 2) (SingChain A n) where
  carrier := { c | ∀ σ : SingSimplex A n, c σ ≠ 0 → Set.range σ ⊆ A₀ }
  add_mem' {c₁ c₂} h₁ h₂ σ hne := by
    by_cases h1 : c₁ σ = 0
    · apply h₂ σ
      intro h2; exact hne (by simp [h1, h2])
    · exact h₁ σ h1
  zero_mem' σ hne := absurd rfl hne
  smul_mem' r c hc σ hne := by
    apply hc σ
    intro h0; exact hne (by simp [h0])

lemma single_mem_chainSubmodule {A : Type} [TopologicalSpace A] {A₀ : Set A} {n : ℕ}
    {σ : SingSimplex A n} (hσ : Set.range σ ⊆ A₀) :
    Finsupp.single σ (1 : ZMod 2) ∈ chainSubmodule A₀ n := by
  intro τ hne
  by_cases h : τ = σ
  · rw [h]; exact hσ
  · exfalso; exact hne (Finsupp.single_eq_of_ne (Ne.symm h))

/-- Every nonzero relative cohomology class in `H^{p+1}(A, A₀; ℤ₂)` admits a relative `(p + 1)`-chain
with boundary in `A₀` on which its cocycle representative evaluates to `1`. -/
theorem exists_rel_cycle_eval_one {A : Type} [TopologicalSpace A] {A₀ : Set A} {p : ℕ}
    (φ : LinearMap.ker (relCoboundary A A₀ (p + 1)))
    (hne : (Submodule.Quotient.mk φ : RelSingCohomology A A₀ (p + 1)) ≠ 0) :
    ∃ c : SingChain A (p + 1),
      boundary A p c ∈ chainSubmodule A₀ p ∧
      evalCochain A (p + 1) φ.1.1 c = 1 := by
  let q := Submodule.mkQ (chainSubmodule A₀ p)
  let dRel : SingChain A (p + 1) →ₗ[ZMod 2] (SingChain A p ⧸ chainSubmodule A₀ p) :=
    q.comp (boundary A p)
  by_contra hnone
  push_neg at hnone
  have hker : LinearMap.ker dRel ≤ LinearMap.ker (evalCochain A (p + 1) φ.1.1) := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have hmem : boundary A p c ∈ chainSubmodule A₀ p :=
      (Submodule.Quotient.mk_eq_zero _).mp hc
    have hne1 := hnone c hmem
    generalize hval : evalCochain A (p + 1) φ.1.1 c = v at hne1 ⊢
    fin_cases v
    · rfl
    · exact absurd rfl hne1
  let liftF : (SingChain A (p + 1) ⧸ LinearMap.ker dRel) →ₗ[ZMod 2] ZMod 2 :=
    Submodule.liftQ (LinearMap.ker dRel) (evalCochain A (p + 1) φ.1.1) hker
  let L0 : LinearMap.range dRel →ₗ[ZMod 2] ZMod 2 :=
    liftF.comp (LinearMap.quotKerEquivRange dRel).symm.toLinearMap
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range dRel)
  let L : (SingChain A p ⧸ chainSubmodule A₀ p) →ₗ[ZMod 2] ZMod 2 :=
    L0.comp (Submodule.linearProjOfIsCompl (LinearMap.range dRel) W hW)
  let ψFun : SingCochain A p := fun τ => L (q (Finsupp.single τ 1))
  have hψA₀ : ∀ τ : SingSimplex A p, Set.range τ ⊆ A₀ → ψFun τ = 0 := by
    intro τ hτ
    change L (Submodule.Quotient.mk (Finsupp.single τ 1)) = 0
    have h0 : (Submodule.Quotient.mk (Finsupp.single τ 1) :
        SingChain A p ⧸ chainSubmodule A₀ p) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (single_mem_chainSubmodule hτ)
    rw [h0, map_zero]
  let ψ : RelSingCochain A A₀ p := ⟨ψFun, hψA₀⟩
  have hL_eval : ∀ d : SingChain A p, evalCochain A p ψFun d = L (q d) := by
    intro d
    induction d using Finsupp.induction_linear with
    | h0 => simp
    | hadd d₁ d₂ h₁ h₂ => simp [h₁, h₂]
    | hsingle τ r =>
        have hr : Finsupp.single τ r = r • Finsupp.single τ (1 : ZMod 2) := by
          simp [Finsupp.smul_single]
        rw [hr, map_smul, map_smul, map_smul, evalCochain_single]
  have hcob : relCoboundaryToKer A A₀ p ψ = φ := by
    apply Subtype.ext; apply Subtype.ext; ext σ
    have h1 : coboundary A p ψFun σ = evalCochain A p ψFun (boundary A p (Finsupp.single σ 1)) := by
      rw [← evalCochain_coboundary, evalCochain_single]
    change coboundary A p ψFun σ = φ.1.1 σ
    rw [h1, hL_eval]
    have hmem : dRel (Finsupp.single σ 1) ∈ LinearMap.range dRel := ⟨Finsupp.single σ 1, rfl⟩
    have hproj : Submodule.linearProjOfIsCompl (LinearMap.range dRel) W hW
        (dRel (Finsupp.single σ 1)) = ⟨dRel (Finsupp.single σ 1), hmem⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hW ⟨dRel (Finsupp.single σ 1), hmem⟩
    change L0 (Submodule.linearProjOfIsCompl _ W hW (dRel (Finsupp.single σ 1))) = φ.1.1 σ
    rw [hproj]
    have hsymm : (LinearMap.quotKerEquivRange dRel).symm ⟨dRel (Finsupp.single σ 1), hmem⟩ =
        Submodule.Quotient.mk (Finsupp.single σ 1) := by
      apply (LinearMap.quotKerEquivRange dRel).injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [LinearMap.quotKerEquivRange_apply_mk]
    change liftF ((LinearMap.quotKerEquivRange dRel).symm _) = φ.1.1 σ
    rw [hsymm]
    simp [liftF]
  apply hne
  change Submodule.Quotient.mk φ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨ψ, hcob⟩

/-- Bilinear Leibniz rule for `boundary` of `ezShuffle`. -/
lemma boundary_ezShuffle_bilinear {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (p q : ℕ) (c : SingChain A (p + 1)) (d : SingChain B (q + 1)) :
    boundary (A × B) (p + q + 1)
      (chainCast (by omega : (p + 1) + (q + 1) = (p + q + 1) + 1)
        (ezShuffle (p + 1) (q + 1) c d)) =
    chainCast (by omega : p + (q + 1) = p + q + 1)
      (ezShuffle p (q + 1) (boundary A p c) d) +
    chainCast (by omega : (p + 1) + q = p + q + 1)
      (ezShuffle (p + 1) q c (boundary B q d)) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c₁ c₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel
  | hsingle σ r =>
      have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
      rcases hr with rfl | rfl
      · simp
      · induction d using Finsupp.induction_linear with
        | h0 => simp
        | hadd d₁ d₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel
        | hsingle τ s =>
            have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
            rcases hs with rfl | rfl
            · simp
            · exact boundary_ezShuffle_single p q σ τ

/-- Evaluating a cochain vanishing on `U` against a chain supported in `U` gives `0`. -/
lemma evalCochain_zero_of_support_subset {X : Type} [TopologicalSpace X] {U : Set X} {n : ℕ}
    (η : SingCochain X n) (hη : ∀ σ : SingSimplex X n, Set.range σ ⊆ U → η σ = 0)
    (c : SingChain X n) (hc : c ∈ chainSubmodule U n) :
    evalCochain X n η c = 0 := by
  change Finsupp.linearCombination (ZMod 2) η c = 0
  rw [Finsupp.linearCombination_apply]
  apply Finset.sum_eq_zero
  intro σ hσ
  have hne : c σ ≠ 0 := Finsupp.mem_support_iff.mp hσ
  dsimp only
  rw [hη σ (hc σ hne), smul_zero]

lemma ezShuffle_mem_left {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {A₀ : Set A} (p q : ℕ) (c : SingChain A p) (d : SingChain B q)
    (hc : c ∈ chainSubmodule A₀ p) :
    ezShuffle p q c d ∈ chainSubmodule (A₀ ×ˢ (Set.univ : Set B)) (p + q) := by
  have h1 : c = ∑ σ ∈ c.support, c σ • Finsupp.single σ (1 : ZMod 2) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have h2 : d = ∑ τ ∈ d.support, d τ • Finsupp.single τ (1 : ZMod 2) := by
    conv_lhs => rw [← Finsupp.sum_single d]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h2, map_sum]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [h1, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  rw [map_smul, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  rw [ezShuffle_single]
  refine Submodule.sum_mem _ fun π _ => ?_
  apply single_mem_chainSubmodule
  rintro _ ⟨t, rfl⟩
  refine ⟨hc σ (Finsupp.mem_support_iff.mp hσ) ⟨_, rfl⟩, trivial⟩

lemma ezShuffle_mem_right {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {B₀ : Set B} (p q : ℕ) (c : SingChain A p) (d : SingChain B q)
    (hd : d ∈ chainSubmodule B₀ q) :
    ezShuffle p q c d ∈ chainSubmodule ((Set.univ : Set A) ×ˢ B₀) (p + q) := by
  have h1 : c = ∑ σ ∈ c.support, c σ • Finsupp.single σ (1 : ZMod 2) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have h2 : d = ∑ τ ∈ d.support, d τ • Finsupp.single τ (1 : ZMod 2) := by
    conv_lhs => rw [← Finsupp.sum_single d]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h2, map_sum]
  refine Submodule.sum_mem _ fun τ hτ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [h1, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [map_smul, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  rw [ezShuffle_single]
  refine Submodule.sum_mem _ fun π _ => ?_
  apply single_mem_chainSubmodule
  rintro _ ⟨t, rfl⟩
  refine ⟨trivial, hd τ (Finsupp.mem_support_iff.mp hτ) ⟨_, rfl⟩⟩

lemma chainCast_mem_chainSubmodule {X : Type} [TopologicalSpace X] {U : Set X} {m n : ℕ}
    (h : m = n) {c : SingChain X m} (hc : c ∈ chainSubmodule U m) :
    chainCast h c ∈ chainSubmodule U n := by
  subst h; exact hc

lemma boundary_chainCast_symm {X : Type} [TopologicalSpace X] {m n : ℕ}
    (h : m = n) (c : SingChain X (m + 1)) :
    boundary X m c =
      chainCast h.symm (boundary X n (chainCast (congrArg Nat.succ h) c)) := by
  subst h; rfl

/-- Main theorem of this file: relative cup product of pullbacks of two nonzero normalized
relative classes on a product `(A × B; A₀ × B, A × B₀)` is nonzero. -/
theorem relCupToSumSucc_cross_ne_zero {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {A₀ : Set A} {B₀ : Set B} (p q : ℕ)
    (φ : LinearMap.ker (relCoboundary A A₀ (p + 1))) (hφ_norm : IsNormalizedCochain φ.1.1)
    (hφ_ne : (Submodule.Quotient.mk φ : RelSingCohomology A A₀ (p + 1)) ≠ 0)
    (ψ : LinearMap.ker (relCoboundary B B₀ (q + 1))) (hψ_norm : IsNormalizedCochain ψ.1.1)
    (hψ_ne : (Submodule.Quotient.mk ψ : RelSingCohomology B B₀ (q + 1)) ≠ 0) :
    relCupToSumSucc p q
      (relCohomologyMap (ContinuousMap.fst : C(A × B, A))
        (fun _ (hp : _ ∈ A₀ ×ˢ (Set.univ : Set B)) => hp.1) (p + 1)
        (Submodule.Quotient.mk φ : RelSingCohomology A A₀ (p + 1)))
      (relCohomologyMap (ContinuousMap.snd : C(A × B, B))
        (fun _ (hp : _ ∈ (Set.univ : Set A) ×ˢ B₀) => hp.2) (q + 1)
        (Submodule.Quotient.mk ψ : RelSingCohomology B B₀ (q + 1))) ≠ 0 := by
  obtain ⟨c, hc_bdry, hc_eval⟩ := exists_rel_cycle_eval_one φ hφ_ne
  obtain ⟨d, hd_bdry, hd_eval⟩ := exists_rel_cycle_eval_one ψ hψ_ne
  intro hzero
  have hmem : (⟨⟨cupCochain (p + 1) (q + 1)
      (cochainPullback (ContinuousMap.fst : C(A × B, A)) (p + 1) φ.1.1)
      (cochainPullback (ContinuousMap.snd : C(A × B, B)) (q + 1) ψ.1.1), _⟩, _⟩ :
      LinearMap.ker (relSumCoboundary (A × B) (A₀ ×ˢ Set.univ) (Set.univ ×ˢ B₀)
        ((p + 1) + (q + 1)))) ∈
      LinearMap.range (relSumCoboundaryToKer (A × B) (A₀ ×ˢ Set.univ) (Set.univ ×ˢ B₀)
        ((p + 1) + q)) :=
    (Submodule.Quotient.mk_eq_zero _).mp hzero
  rcases hmem with ⟨η, hη⟩
  have hcob_eq : coboundary (A × B) ((p + 1) + q) η.1 =
      cupCochain (p + 1) (q + 1)
        (cochainPullback (ContinuousMap.fst : C(A × B, A)) (p + 1) φ.1.1)
        (cochainPullback (ContinuousMap.snd : C(A × B, B)) (q + 1) ψ.1.1) :=
    congrArg (fun z => z.1.1) hη
  have heval1 : evalCochain (A × B) ((p + 1) + (q + 1))
      (cupCochain (p + 1) (q + 1)
        (cochainPullback (ContinuousMap.fst : C(A × B, A)) (p + 1) φ.1.1)
        (cochainPullback (ContinuousMap.snd : C(A × B, B)) (q + 1) ψ.1.1))
      (ezShuffle (p + 1) (q + 1) c d) = 1 := by
    rw [evalCochain_cup_ezShuffle_eq (p + 1) (q + 1) φ.1.1 hφ_norm ψ.1.1 hψ_norm c d,
      hc_eval, hd_eval, one_mul]
  have hdeg : (p + 1) + q = p + q + 1 := by omega
  have heval0 : evalCochain (A × B) ((p + 1) + (q + 1))
      (coboundary (A × B) ((p + 1) + q) η.1)
      (ezShuffle (p + 1) (q + 1) c d) = 0 := by
    change evalCochain (A × B) (((p + 1) + q) + 1) (coboundary (A × B) ((p + 1) + q) η.1)
      (ezShuffle (p + 1) (q + 1) c d) = 0
    rw [evalCochain_coboundary]
    have hbdry : boundary (A × B) ((p + 1) + q) (ezShuffle (p + 1) (q + 1) c d) =
        chainCast hdeg.symm
          (chainCast (by omega : p + (q + 1) = p + q + 1)
            (ezShuffle p (q + 1) (boundary A p c) d) +
          chainCast (by omega : (p + 1) + q = p + q + 1)
            (ezShuffle (p + 1) q c (boundary B q d))) := by
      have h := boundary_ezShuffle_bilinear p q c d
      have h1 : boundary (A × B) ((p + 1) + q) (ezShuffle (p + 1) (q + 1) c d) =
          chainCast hdeg.symm (boundary (A × B) (p + q + 1)
            (chainCast (by omega : (p + 1) + (q + 1) = (p + q + 1) + 1)
              (ezShuffle (p + 1) (q + 1) c d))) :=
        boundary_chainCast_symm hdeg (ezShuffle (p + 1) (q + 1) c d)
      rw [h1, h]
    rw [hbdry, map_add, map_add]
    have hA0 : evalCochain (A × B) ((p + 1) + q) η.1
        (chainCast hdeg.symm (chainCast (by omega : p + (q + 1) = p + q + 1)
          (ezShuffle p (q + 1) (boundary A p c) d))) = 0 :=
      evalCochain_zero_of_support_subset η.1 η.2.1 _
        (chainCast_mem_chainSubmodule _ (chainCast_mem_chainSubmodule _
          (ezShuffle_mem_left p (q + 1) _ d hc_bdry)))
    have hB0 : evalCochain (A × B) ((p + 1) + q) η.1
        (chainCast hdeg.symm (chainCast (by omega : (p + 1) + q = p + q + 1)
          (ezShuffle (p + 1) q c (boundary B q d)))) = 0 :=
      evalCochain_zero_of_support_subset η.1 η.2.2 _
        (chainCast_mem_chainSubmodule _ (chainCast_mem_chainSubmodule _
          (ezShuffle_mem_right (p + 1) q c _ hd_bdry)))
    rw [hA0, hB0, add_zero]
  rw [hcob_eq] at heval0
  rw [heval1] at heval0
  exact one_ne_zero heval0

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ext.X4.NonPrim.P2.Cup.RelCrossCup
