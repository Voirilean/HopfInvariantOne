import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSerreEMSpanSplit
import HopfInvariantOne.Impl.ProjectiveSpaces.Main
import HopfInvariantOne.Impl.SteenrodMilnor.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ActZero
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.SingChain
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleBase
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleBoundary
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.RPAction

/-!
# Serre–Cartan Faithfulness: `A_{16}` Acts Injectively on `ι_{24} ∈ H^{24}(K(ℤ₂, 24); ℤ₂)`

Combines:
1. `ActZero.act_eq_zero_of_fund`: if `c ∈ A_{16}` kills `ι_{24}`, then `c` kills every
   class `u ∈ H^{24}(X; ℤ₂)`.
2. `RPAction.act_monomClass`: the action of `c` on `x_1 ⋯ x_{24} ∈ H^{24}((ℝP^∞)^{24}; ℤ₂)`
   expands as `∑_r P(∏_j ξ_{r_j}, c) · (∏_j x_j^{2^{r_j}})`.
3. `ShuffleBoundary.evalCohomLinear_cup_shuffle`: iterated shuffle cycles in `(ℝP^∞)^{24}`
   detect individual monomial classes `∏_j x_j^{2^{r_j}}`, forcing `P(m, c) = 0` for every
   weight-16 Milnor monomial `m`, hence `P(p, c) = 0` for all `p ∈ A*_{16}`.
4. `SteenrodMilnor.Main.pairing_bijective 16`: nondegeneracy of the Milnor pairing yields `c = 0`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSerreEMSpanSplit
open HopfInvariantOne.Impl.ProjectiveSpaces.Main
open HopfInvariantOne.Impl.SteenrodMilnor.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ActZero
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.SingChain
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleBase
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleBoundary
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.RPAction

noncomputable section

private lemma cohomologyCast_trans' {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (u : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 u) = cohomologyCast (h1.trans h2) u := by
  subst h1; subst h2; rfl

/-- Iterated shuffle cycles on `(ℝP^∞)^m` dual to the monomial classes `monomClass RP m s`. -/
private theorem exists_iterCycle (RP : RealProjectiveSpaceData) {S : SteenrodSquareOperations}
    (hRP : RealProjectiveSpaceAxioms S RP) :
    ∀ (m : ℕ) (s : Fin m → ℕ) (d : ℕ) (hd : monomDeg m s = d),
      ∃ (z : SingChain (RPProd RP m) d) (hz : IsCycle z),
        ∀ (r : Fin m → ℕ) (h : monomDeg m r = d),
          evalCohomLinear z hz (cohomologyCast h (monomClass RP m r)) =
            if r = s then 1 else 0
  | 0, s, d, hd => by
    have hd0 : d = 0 := by rw [← hd]; simp [monomDeg]
    subst hd0
    let σ₀ : SingSimplex PUnit 0 := ContinuousMap.const _ PUnit.unit
    refine ⟨Finsupp.single σ₀ 1, trivial, fun r h => ?_⟩
    have hrs : r = s := funext fun j => Fin.elim0 j
    rw [if_pos hrs]
    change evalCochain (cohomologyCast h (monomClass RP 0 r)).1 (Finsupp.single σ₀ 1) = 1
    rw [evalCochain_single]
    simp only [monomClass, cohomologyCast_trans']
    rfl
  | m + 1, s, d, hd => by
    letI : TopologicalSpace RP.space := RP.top
    have hd' : 2 ^ (s 0) + monomDeg m (Fin.tail s) = d := by
      rw [← monomDeg_succ, hd]
    subst hd'
    obtain ⟨z₁, hz₁, hev₁⟩ := exists_cycle_eval_eq_one (hRP.pow_ne_zero (2 ^ (s 0)))
    obtain ⟨z₂, hz₂, hev₂⟩ := exists_iterCycle RP hRP m (Fin.tail s) (monomDeg m (Fin.tail s)) rfl
    refine ⟨shuffleChain (2 ^ (s 0)) (monomDeg m (Fin.tail s)) z₁ z₂,
      isCycle_shuffleChain hz₁ hz₂, fun r h => ?_⟩
    have hcast :
        cohomologyCast h (monomClass RP (m + 1) r) =
          cohomologyCast (by rw [← monomDeg_succ, h])
            (cupProduct (2 ^ (r 0)) (monomDeg m (Fin.tail r))
              (cohomologyMap ContinuousMap.fst (2 ^ (r 0)) (cupPowOdd RP.x (2 ^ (r 0))))
              (cohomologyMap ContinuousMap.snd (monomDeg m (Fin.tail r))
                (monomClass RP m (Fin.tail r)))) := by
      simp only [monomClass, cohomologyCast_trans']; rfl
    rw [hcast]
    have hdeg_r : 2 ^ (r 0) + monomDeg m (Fin.tail r) = 2 ^ (s 0) + monomDeg m (Fin.tail s) := by
      rw [← monomDeg_succ, h]
    trans (if hap : 2 ^ (r 0) = 2 ^ (s 0) then
      evalCohomLinear z₁ hz₁ (cohomologyCast hap (cupPowOdd RP.x (2 ^ (r 0)))) *
        evalCohomLinear z₂ hz₂
          (cohomologyCast (by omega : monomDeg m (Fin.tail r) = monomDeg m (Fin.tail s))
            (monomClass RP m (Fin.tail r)))
    else 0)
    · exact @evalCohomLinear_cup_shuffle RP.space (RPProd RP m) RP.top (instTopRPProd RP m)
        _ _ _ _ hdeg_r
        (cupPowOdd RP.x (2 ^ (r 0))) (monomClass RP m (Fin.tail r)) z₁ hz₁ z₂ hz₂
    by_cases hap : 2 ^ (r 0) = 2 ^ (s 0)
    · rw [dif_pos hap]
      have hr0 : r 0 = s 0 := Nat.pow_right_injective (by omega : 2 ≤ 2) hap
      have h1 : evalCohomLinear z₁ hz₁ (cohomologyCast hap (cupPowOdd RP.x (2 ^ (r 0)))) = 1 := by
        have hcup : cohomologyCast hap (cupPowOdd RP.x (2 ^ (r 0))) = cupPowOdd RP.x (2 ^ (s 0)) := by
          generalize hq : r 0 = a at hr0 hap ⊢
          subst hr0; rfl
        rw [hcup, hev₁]
      rw [h1, one_mul, hev₂]
      by_cases htail : Fin.tail r = Fin.tail s
      · have hrs : r = s := by
          ext j
          refine Fin.cases ?_ ?_ j
          · exact hr0
          · intro k; exact congrFun htail k
        rw [if_pos htail, if_pos hrs]
      · have hrs : r ≠ s := fun hc => htail (by rw [hc])
        rw [if_neg htail, if_neg hrs]
    · rw [dif_neg hap]
      have hrs : r ≠ s := fun hc => hap (by rw [hc])
      rw [if_neg hrs]

/-- Every weight-16 Milnor monomial `m : ℕ+ →₀ ℕ` is realized by a tuple `s : Fin 24 → Fin 17`
with `xiDeg 24 (fun _ => 0) (fun j => (s j).1) = 16` and `xiPowProd 24 (fun _ => 0) _ = monomial m 1`. -/
private lemma exists_tuple_of_monomial_deg16 (m : ℕ+ →₀ ℕ)
    (hm : ∑ i ∈ m.support, m i * milnorVarDeg i = 16) :
    ∃ s : Fin 24 → Fin 17,
      xiDeg 24 (fun _ => 0) (fun j => (s j).1) = 16 ∧
      xiPowProd 24 (fun _ => 0) (fun j => (s j).1) = MvPolynomial.monomial m (1 : ZMod 2) := by
  obtain ⟨L, hL_eq⟩ : ∃ L : List ℕ,
      L = m.support.toList.flatMap fun i => List.replicate (m i) (i : ℕ) := ⟨_, rfl⟩
  have hvar_pos : ∀ i : ℕ+, 1 ≤ milnorVarDeg i := by
    intro i
    have hi : 1 ≤ (i : ℕ) := i.2
    have hpow : 2 ≤ 2 ^ (i : ℕ) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (i : ℕ) := Nat.pow_le_pow_right (by omega) hi
    change 1 ≤ 2 ^ (i : ℕ) - 1
    omega
  have hL_len : L.length = ∑ i ∈ m.support, m i := by
    rw [hL_eq]
    simp only [List.length_flatMap, List.map_map, Function.comp_def, List.length_replicate]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  have hL_le : L.length ≤ 24 := by
    rw [hL_len]
    have hle : ∑ i ∈ m.support, m i ≤ ∑ i ∈ m.support, m i * milnorVarDeg i :=
      Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (hvar_pos i)
    omega
  have hL_lt : ∀ a ∈ L, a < 17 := by
    intro a ha
    rw [hL_eq] at ha
    simp only [List.mem_flatMap, Finset.mem_toList, List.mem_replicate] at ha
    rcases ha with ⟨i, hi, hne, rfl⟩
    have hmi : 1 ≤ m i := Nat.pos_of_ne_zero hne
    have hle1 : milnorVarDeg i ≤ m i * milnorVarDeg i := Nat.le_mul_of_pos_left _ hmi
    have hle2 : m i * milnorVarDeg i ≤ ∑ j ∈ m.support, m j * milnorVarDeg j :=
      Finset.single_le_sum (f := fun j => m j * milnorVarDeg j) (fun _ _ => Nat.zero_le _) hi
    have hdeg_le : 2 ^ (i : ℕ) - 1 ≤ 16 := by
      change milnorVarDeg i ≤ 16; omega
    have hi_le : (i : ℕ) ≤ 2 ^ (i : ℕ) - 1 := by
      induction (i : ℕ) with
      | zero => omega
      | succ n ih =>
        have : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
        rw [pow_succ]; omega
    omega
  let s : Fin 24 → Fin 17 := fun j =>
    if hj : j.1 < L.length then ⟨L[j.1], hL_lt _ (List.getElem_mem hj)⟩ else ⟨0, by omega⟩
  refine ⟨s, ?_, ?_⟩
  · -- Degree equality: `xiDeg 24 (fun _ => 0) (fun j => (s j).1) = 16`
    unfold xiDeg
    simp only [pow_zero, mul_one]
    have hsplit : (∑ j : Fin 24, (2 ^ (s j).1 - 1)) =
        ∑ j : Fin L.length, (2 ^ L[j.1] - 1) := by
      refine (Finset.sum_bij_ne_zero (fun (j : Fin L.length) _ _ => (⟨j.1, by omega⟩ : Fin 24))
        ?_ ?_ ?_ ?_).symm
      · intro j _ _; exact Finset.mem_univ _
      · intro j₁ _ _ j₂ _ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j _ hne
        have hj : j.1 < L.length := by
          by_contra hc
          apply hne
          simp [s, hc]
        refine ⟨⟨j.1, hj⟩, Finset.mem_univ _, ?_, by ext; rfl⟩
        simpa [s, hj] using hne
      · intro j _ _
        simp [s, j.2]
    rw [hsplit, ← List.sum_ofFn]
    have hofFn : List.ofFn (fun j : Fin L.length => 2 ^ L[j.1]'j.2 - 1) = L.map (fun a => 2 ^ a - 1) := by
      apply List.ext_getElem
      · simp
      · intro n h1 h2; simp
    rw [hofFn, hL_eq]
    rw [List.map_flatMap]
    have hsum_flat : ∀ (l : List ℕ+) (f : ℕ+ → List ℕ),
        (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
      intro l f; induction l with
      | nil => rfl
      | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]
    rw [hsum_flat]
    simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
    have hsum_eq : (m.support.toList.map (fun i : ℕ+ => m i * (2 ^ (i : ℕ) - 1))).sum =
        ∑ i ∈ m.support, m i * milnorVarDeg i := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [hsum_eq, hm]
  · -- Product equality: `xiPowProd 24 (fun _ => 0) (fun j => (s j).1) = MvPolynomial.monomial m 1`
    have hpow : ∀ j : Fin 24, xi (s j).1 ^ 2 ^ (0 : ℕ) = xi (s j).1 := fun j => by
      rw [pow_zero, pow_one]
    change (∏ j : Fin 24, xi (s j).1 ^ 2 ^ (0 : ℕ)) = MvPolynomial.monomial m (1 : ZMod 2)
    simp_rw [hpow]
    have hsplit : (∏ j : Fin 24, xi (s j).1) = ∏ j : Fin L.length, xi (L[j.1]'j.2) := by
      refine (Finset.prod_bij_ne_one (fun (j : Fin L.length) _ _ => (⟨j.1, by omega⟩ : Fin 24))
        ?_ ?_ ?_ ?_).symm
      · intro j _ _; exact Finset.mem_univ _
      · intro j₁ _ _ j₂ _ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j _ hne
        have hj : j.1 < L.length := by
          by_contra hc
          apply hne
          simp [s, hc, xi_zero]
        refine ⟨⟨j.1, hj⟩, Finset.mem_univ _, ?_, by ext; rfl⟩
        simpa [s, hj] using hne
      · intro j _ _
        simp [s, j.2]
    rw [hsplit, ← List.prod_ofFn]
    have hofFn : List.ofFn (fun j : Fin L.length => xi (L[j.1]'j.2)) = L.map xi := by
      apply List.ext_getElem
      · simp
      · intro n h1 h2; simp
    rw [hofFn, hL_eq]
    rw [List.map_flatMap]
    have hprod_flat : ∀ (l : List ℕ+) (f : ℕ+ → List (MvPolynomial ℕ+ (ZMod 2))),
        (l.flatMap f).prod = (l.map (fun a => (f a).prod)).prod := by
      intro l f; induction l with
      | nil => rfl
      | cons a t ih => simp [List.flatMap_cons, List.prod_append, ih]
    rw [hprod_flat]
    simp only [List.map_replicate, List.prod_replicate]
    have hprod_eq : (m.support.toList.map (fun i : ℕ+ => xi (i : ℕ) ^ m i)).prod =
        ∏ i ∈ m.support, xi (i : ℕ) ^ m i := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [hprod_eq]
    have hxi_var : ∀ i : ℕ+, xi (i : ℕ) = MvPolynomial.X i := fun i => xi_pos i.2
    simp_rw [hxi_var]
    rw [MvPolynomial.monomial_eq, map_one, one_mul]
    rfl

/-- Keeping the product length `n` abstract avoids unfolding `RPProd RP 24` during elaboration. -/
private lemma kill_monomials
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    {RP : RealProjectiveSpaceData} (hRP : RealProjectiveSpaceAxioms S RP)
    (P : MilnorDual →ₗ[ZMod 2] SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (hP : MilnorPairingProps P)
    (ι : Specs.SecOpsCosetModelSplit.EMFundClasses) (c : ↥(steenrodDegreePiece 16))
    (hc : α.act 16 c 24 (ι.ι 24) = 0)
    (n : ℕ) (hn : n = 24) :
    ∀ (s : Fin n → Fin 17),
      xiDeg n (fun _ => 0) (fun j => (s j).1) = 16 →
      P (xiPowProd n (fun _ => 0) (fun j => (s j).1)) c.1 = 0 := by
  letI : TopologicalSpace (RPProd RP n) := instTopRPProd RP n
  let e₀ : Fin n → ℕ := fun _ => 0
  have he₀_deg : monomDeg n e₀ = 24 := by
    simp [monomDeg, e₀, hn]
  have hkill_cast : α.act 16 c 24 (cohomologyCast he₀_deg (monomClass RP n e₀)) = 0 :=
    @act_eq_zero_of_fund S α hα ι c hc (RPProd RP n) (instTopRPProd RP n)
      (cohomologyCast he₀_deg (monomClass RP n e₀))
  have hkill : α.act 16 c (monomDeg n e₀) (monomClass RP n e₀) = 0 := by
    have hcast_act : ∀ {k k' : ℕ} (h : k = k') (u : SingCohomology (RPProd RP n) k),
        α.act 16 c k' (cohomologyCast h u) =
          cohomologyCast (by rw [h] : k + 16 = k' + 16) (α.act 16 c k u) := by
      intro k k' h u; subst h; rfl
    rw [hcast_act he₀_deg] at hkill_cast
    have h0 := congrArg (cohomologyCast (by rw [he₀_deg] : 24 + 16 = monomDeg n e₀ + 16)) hkill_cast
    rw [cohomologyCast_trans', map_zero] at h0
    exact h0
  have hsum0 :
      (∑ r : Fin n → Fin 17,
        if h : xiDeg n e₀ (fun j => (r j).1) = 16 then
          P (xiPowProd n e₀ (fun j => (r j).1)) c.1 •
            cohomologyCast (by rw [monomDeg_add, h]) (monomClass RP n (fun j => e₀ j + (r j).1))
        else 0) = 0 := by
    rw [← act_monomClass P hP hS hα hRP 16 c n e₀, hkill]
  intro s hs
  have hdeg_s : monomDeg n (fun j => e₀ j + (s j).1) = monomDeg n e₀ + 16 := by
    rw [monomDeg_add, hs]
  obtain ⟨z, hz, hev⟩ := exists_iterCycle RP hRP n (fun j => e₀ j + (s j).1)
    (monomDeg n e₀ + 16) hdeg_s
  have h0 := congrArg (evalCohomLinear z hz) hsum0
  rw [map_zero, map_sum] at h0
  rw [Finset.sum_eq_single s] at h0
  · rw [dif_pos hs, map_smul, hev, if_pos rfl, smul_eq_mul, mul_one] at h0
    exact h0
  · intro r _ hrs
    split_ifs with hr
    · rw [map_smul, hev]
      have hne : (fun j => e₀ j + (r j).1) ≠ (fun j => e₀ j + (s j).1) := by
        intro heq
        apply hrs; ext j
        have := congrFun heq j
        simp only [e₀, zero_add] at this
        exact this
      rw [if_neg hne, smul_zero]
    · exact map_zero _
  · intro h; exact absurd (Finset.mem_univ s) h

/-- Main theorem: `A_{16}` acts injectively on the fundamental class `ι_{24} ∈ H^{24}(K(ℤ₂, 24); ℤ₂)`. -/
theorem step23EMActionInj : Step23EMActionInj := by
  intro S α hS hα ι c hc
  obtain ⟨_, RP, hRP⟩ := projectiveSpacesStatement S hS
  let P := Classical.choose pairing_exists
  have hP : MilnorPairingProps P := Classical.choose_spec pairing_exists
  have hbij := pairing_bijective 16
  have hP_tuple : ∀ (s : Fin 24 → Fin 17),
      xiDeg 24 (fun _ => 0) (fun j => (s j).1) = 16 →
      P (xiPowProd 24 (fun _ => 0) (fun j => (s j).1)) c.1 = 0 :=
    kill_monomials hS hα hRP P hP ι c hc 24 rfl
  -- Hence `P p.1 c.1 = 0` for all `p ∈ milnorDegreePiece 16`
  have hP_all : ∀ p : milnorDegreePiece 16, P p.1 c.1 = 0 := by
    intro ⟨p, hp⟩
    dsimp only
    rw [MvPolynomial.as_sum p, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hdeg_m : ∑ i ∈ m.support, m i * milnorVarDeg i = 16 := by
      have hwh := hp (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using hwh
    obtain ⟨s, hs_deg, hs_prod⟩ := exists_tuple_of_monomial_deg16 m hdeg_m
    have hmon : MvPolynomial.monomial m (p.coeff m) =
        p.coeff m • MvPolynomial.monomial m (1 : ZMod 2) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, ← hs_prod, map_smul, LinearMap.smul_apply, hP_tuple s hs_deg, smul_zero]
  -- By surjectivity of `pairing_bijective 16`, every linear functional kills `c`, so `c = 0`
  have hall_func : ∀ f : steenrodDegreePiece 16 →ₗ[ZMod 2] ZMod 2, f c = 0 := by
    intro f
    obtain ⟨p, hp⟩ := hbij.2 f
    have := LinearMap.congr_fun hp c
    simpa [P, hP_all p] using this.symm
  by_contra hc_ne
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span (ZMod 2) {c})
  let proj : steenrodDegreePiece 16 →ₗ[ZMod 2] Submodule.span (ZMod 2) {c} :=
    (Submodule.span (ZMod 2) {c}).linearProjOfIsCompl W hW
  let coord : Submodule.span (ZMod 2) {c} →ₗ[ZMod 2] ZMod 2 :=
    (LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton (ZMod 2) (steenrodDegreePiece 16) c |>.codRestrict
        (Submodule.span (ZMod 2) {c}) fun a => Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      ⟨fun a b hab => by
        have h1 : a • c = b • c := congrArg Subtype.val hab
        fin_cases a <;> fin_cases b <;> simp_all,
       fun ⟨y, hy⟩ => by
        rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
        exact ⟨a, rfl⟩⟩).symm.toLinearMap
  have h1 : (coord.comp proj) c = 1 := by
    have hproj : proj c = ⟨c, Submodule.subset_span rfl⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hW ⟨c, Submodule.subset_span rfl⟩
    change coord (proj c) = 1
    rw [hproj]
    have hc_eq : (⟨c, Submodule.subset_span rfl⟩ : Submodule.span (ZMod 2) {c}) =
        (LinearMap.toSpanSingleton (ZMod 2) (steenrodDegreePiece 16) c |>.codRestrict
          (Submodule.span (ZMod 2) {c}) fun a => Submodule.smul_mem _ _ (Submodule.subset_span rfl)) 1 := by
      apply Subtype.ext; simp
    rw [hc_eq]
    exact LinearEquiv.symm_apply_apply _ 1
  have h0 : (coord.comp proj) c = 0 := hall_func (coord.comp proj)
  rw [h0] at h1
  exact zero_ne_one h1

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.Basic
