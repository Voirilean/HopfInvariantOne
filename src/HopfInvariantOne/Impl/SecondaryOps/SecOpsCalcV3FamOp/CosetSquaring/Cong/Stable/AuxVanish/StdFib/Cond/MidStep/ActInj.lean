import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Impl.ProjectiveSpaces.Main
import HopfInvariantOne.Impl.SteenrodMilnor.Main
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.SingChain
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleBase
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleBoundary
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.RPAction

/-!
# General Serre–Cartan Faithfulness (`A_d` Injectivity on `ι_m` for `d ≤ m`)

Generalizes `Step23EMActionInj` to arbitrary `m ≥ 1` and `d ≤ m`: if `c ∈ A_d` satisfies
`α.act d c m (ι.ι m) = 0`, then `c = 0`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidStep.ActInj

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SteenrodMilnorFacts
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Impl.ProjectiveSpaces.Main
open HopfInvariantOne.Impl.SteenrodMilnor.Main
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.SingChain
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleBase
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.ShuffleBoundary
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.ActInj.RPAction

noncomputable section

private lemma cohomologyCast_trans' {X : Type} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (u : SingCohomology X a) :
    cohomologyCast h2 (cohomologyCast h1 u) = cohomologyCast (h1.trans h2) u := by
  subst h1; subst h2; rfl

private lemma act_cast' {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (d : ℕ) (a : ↥(steenrodDegreePiece d)) {X : Type} [TopologicalSpace X]
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (u : SingCohomology X m₁) :
    α.act d a m₂ (cohomologyCast h u) =
      cohomologyCast (by omega : m₁ + d = m₂ + d) (α.act d a m₁ u) := by
  subst h; rfl

private theorem act_eq_zero_of_fund_gen
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hα : SteenrodActionProps S α) (ι : EMFundClasses)
    {m d : ℕ} (hm : 1 ≤ m) (c : ↥(steenrodDegreePiece d))
    (hc : α.act d c m (ι.ι m) = 0)
    {X : Type} [TopologicalSpace X] (u : SingCohomology X m) :
    α.act d c m u = 0 := by
  obtain ⟨φ, hφ⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.CohoRep.NormRep.rep_by_simpMap
      m hm u
  have hrep : cohomologyMap (geomRealMap φ) m (ι.ι m) =
      cohomologyMap (geomRealCounit X) m u := by
    have hinj :=
      (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.SimpCoho.Basic.geomRealCohomIso
        (singSimpSet X) m).1
    apply hinj
    rw [geomRealUnitCohom_natural φ m (ι.ι m), ι.hι m, hφ, geomRealUnitCohom_counit X m u]
  have hmd : cohomologyMap (geomRealCounit X) (m + d) (α.act d c m u) = 0 := by
    rw [← hα.act_natural d c (geomRealCounit X) m u, ← hrep,
      hα.act_natural d c (geomRealMap φ) m (ι.ι m), hc, map_zero]
  have hres := congrArg (geomRealUnitCohom (singSimpSet X) (m + d)) hmd
  rw [geomRealUnitCohom_counit X (m + d), map_zero] at hres
  exact hres

private theorem exists_iterCycle (RP : RealProjectiveSpaceData) {S : SteenrodSquareOperations}
    (hRP : RealProjectiveSpaceAxioms S RP) :
    ∀ (m : ℕ) (s : Fin m → ℕ) (d : ℕ) (_hd : monomDeg m s = d),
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

private lemma exists_tuple_of_monomial_deg {n d : ℕ} (hdn : d ≤ n) (m : ℕ+ →₀ ℕ)
    (hm : ∑ i ∈ m.support, m i * milnorVarDeg i = d) :
    ∃ s : Fin n → Fin (d + 1),
      xiDeg n (fun _ => 0) (fun j => (s j).1) = d ∧
      xiPowProd n (fun _ => 0) (fun j => (s j).1) = MvPolynomial.monomial m (1 : ZMod 2) := by
  obtain ⟨L, hL_eq⟩ : ∃ L : List ℕ,
      L = m.support.toList.flatMap fun i => List.replicate (m i) (i : ℕ) := ⟨_, rfl⟩
  have hvar_pos : ∀ i : ℕ+, 1 ≤ milnorVarDeg i := by
    intro i
    have hi : 1 ≤ (i : ℕ) := i.2
    have hpow : 2 ≤ 2 ^ (i : ℕ) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (i : ℕ) := Nat.pow_le_pow_right (by omega) hi
    change 1 ≤ 2 ^ (i : ℕ) - 1; omega
  have hL_len : L.length = ∑ i ∈ m.support, m i := by
    rw [hL_eq]
    simp only [List.length_flatMap, List.map_map, Function.comp_def, List.length_replicate]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  have hL_le : L.length ≤ n := by
    rw [hL_len]
    have hle : ∑ i ∈ m.support, m i ≤ ∑ i ∈ m.support, m i * milnorVarDeg i :=
      Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (hvar_pos i)
    omega
  have hL_lt : ∀ a ∈ L, a < d + 1 := by
    intro a ha
    rw [hL_eq] at ha
    simp only [List.mem_flatMap, Finset.mem_toList, List.mem_replicate] at ha
    rcases ha with ⟨i, hi, hne, rfl⟩
    have hmi : 1 ≤ m i := Nat.pos_of_ne_zero hne
    have hle1 : milnorVarDeg i ≤ m i * milnorVarDeg i := Nat.le_mul_of_pos_left _ hmi
    have hle2 : m i * milnorVarDeg i ≤ ∑ j ∈ m.support, m j * milnorVarDeg j :=
      Finset.single_le_sum (f := fun j => m j * milnorVarDeg j) (fun _ _ => Nat.zero_le _) hi
    have hdeg_le : 2 ^ (i : ℕ) - 1 ≤ d := by change milnorVarDeg i ≤ d; omega
    have hi_le : (i : ℕ) ≤ 2 ^ (i : ℕ) - 1 := by
      induction (i : ℕ) with
      | zero => omega
      | succ k ih =>
        have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
        rw [pow_succ]; omega
    omega
  let s : Fin n → Fin (d + 1) := fun j =>
    if hj : j.1 < L.length then ⟨L[j.1], hL_lt _ (List.getElem_mem hj)⟩ else ⟨0, by omega⟩
  refine ⟨s, ?_, ?_⟩
  · unfold xiDeg
    simp only [pow_zero, mul_one]
    have hsplit : (∑ j : Fin n, (2 ^ (s j).1 - 1)) =
        ∑ j : Fin L.length, (2 ^ L[j.1] - 1) := by
      refine (Finset.sum_bij_ne_zero (fun (j : Fin L.length) _ _ => (⟨j.1, by omega⟩ : Fin n))
        ?_ ?_ ?_ ?_).symm
      · intro j _ _; exact Finset.mem_univ _
      · intro j₁ _ _ j₂ _ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j _ hne
        have hj : j.1 < L.length := by
          by_contra hc; apply hne; simp [s, hc]
        refine ⟨⟨j.1, hj⟩, Finset.mem_univ _, ?_, by ext; rfl⟩
        simpa [s, hj] using hne
      · intro j _ _; simp [s, j.2]
    rw [hsplit, ← List.sum_ofFn]
    have hofFn : List.ofFn (fun j : Fin L.length => 2 ^ L[j.1]'j.2 - 1) = L.map (fun a => 2 ^ a - 1) := by
      apply List.ext_getElem <;> simp
    rw [hofFn, hL_eq, List.map_flatMap]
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
  · have hpow : ∀ j : Fin n, xi (s j).1 ^ 2 ^ (0 : ℕ) = xi (s j).1 := fun j => by
      rw [pow_zero, pow_one]
    change (∏ j : Fin n, xi (s j).1 ^ 2 ^ (0 : ℕ)) = MvPolynomial.monomial m (1 : ZMod 2)
    simp_rw [hpow]
    have hsplit : (∏ j : Fin n, xi (s j).1) = ∏ j : Fin L.length, xi (L[j.1]'j.2) := by
      refine (Finset.prod_bij_ne_one (fun (j : Fin L.length) _ _ => (⟨j.1, by omega⟩ : Fin n))
        ?_ ?_ ?_ ?_).symm
      · intro j _ _; exact Finset.mem_univ _
      · intro j₁ _ _ j₂ _ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j _ hne
        have hj : j.1 < L.length := by
          by_contra hc; apply hne; simp [s, hc, xi_zero]
        refine ⟨⟨j.1, hj⟩, Finset.mem_univ _, ?_, by ext; rfl⟩
        simpa [s, hj] using hne
      · intro j _ _; simp [s, j.2]
    rw [hsplit, ← List.prod_ofFn]
    have hofFn : List.ofFn (fun j : Fin L.length => xi (L[j.1]'j.2)) = L.map xi := by
      apply List.ext_getElem <;> simp
    rw [hofFn, hL_eq, List.map_flatMap]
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
    rw [MvPolynomial.monomial_eq, map_one, one_mul]; rfl

/-- General Serre–Cartan faithfulness: for any `m ≥ 1` and `d ≤ m`, `A_d` acts injectively on
`ι_m ∈ H^m(K(ℤ₂, m); ℤ₂)`. -/
theorem em_act_injective
    {S : SteenrodSquareOperations} {α : SteenrodAction S}
    (hS : SteenrodSquaresAxioms S) (hα : SteenrodActionProps S α)
    (ι : EMFundClasses) {m d : ℕ} (hm : 1 ≤ m) (hdm : d ≤ m)
    (c : ↥(steenrodDegreePiece d)) (hc : α.act d c m (ι.ι m) = 0) :
    c = 0 := by
  obtain ⟨_, RP, hRP⟩ := projectiveSpacesStatement S hS
  let P := Classical.choose pairing_exists
  have hP : MilnorPairingProps P := Classical.choose_spec pairing_exists
  have hbij := pairing_bijective d
  have hP_tuple : ∀ (s : Fin m → Fin (d + 1)),
      xiDeg m (fun _ => 0) (fun j => (s j).1) = d →
      P (xiPowProd m (fun _ => 0) (fun j => (s j).1)) c.1 = 0 := by
    letI : TopologicalSpace (RPProd RP m) := instTopRPProd RP m
    let e₀ : Fin m → ℕ := fun _ => 0
    have he₀_deg : monomDeg m e₀ = m := by simp [monomDeg, e₀]
    have hkill_cast : α.act d c m (cohomologyCast he₀_deg (monomClass RP m e₀)) = 0 :=
      @act_eq_zero_of_fund_gen S α hα ι m d hm c hc (RPProd RP m) (instTopRPProd RP m)
        (cohomologyCast he₀_deg (monomClass RP m e₀))
    have hkill : α.act d c (monomDeg m e₀) (monomClass RP m e₀) = 0 := by
      rw [act_cast' d c he₀_deg] at hkill_cast
      have h0 := congrArg (cohomologyCast (by rw [he₀_deg] : m + d = monomDeg m e₀ + d)) hkill_cast
      rw [cohomologyCast_trans', map_zero] at h0
      exact h0
    have hsum0 :
        (∑ r : Fin m → Fin (d + 1),
          if h : xiDeg m e₀ (fun j => (r j).1) = d then
            P (xiPowProd m e₀ (fun j => (r j).1)) c.1 •
              cohomologyCast (by rw [monomDeg_add, h]) (monomClass RP m (fun j => e₀ j + (r j).1))
          else 0) = 0 := by
      have hact := act_monomClass P hP hS hα hRP d c m e₀
      rw [hkill] at hact
      exact hact.symm
    intro s hs
    have hdeg_s : monomDeg m (fun j => e₀ j + (s j).1) = monomDeg m e₀ + d := by
      rw [monomDeg_add, hs]
    obtain ⟨z, hz, hev⟩ := exists_iterCycle RP hRP m (fun j => e₀ j + (s j).1)
      (monomDeg m e₀ + d) hdeg_s
    have h0 := congrArg (evalCohomLinear z hz) hsum0
    rw [map_zero, map_sum] at h0
    rw [Finset.sum_eq_single s] at h0
    · rw [dif_pos hs, map_smul, hev, if_pos rfl, smul_eq_mul, mul_one] at h0
      exact h0
    · intro r _ hrs
      split_ifs with hr
      · rw [map_smul, hev]
        have hne : (fun j => e₀ j + (r j).1) ≠ (fun j => e₀ j + (s j).1) := by
          intro heq; apply hrs; ext j
          have := congrFun heq j
          simp only [e₀, zero_add] at this; exact this
        rw [if_neg hne, smul_zero]
      · exact map_zero _
    · intro h; exact absurd (Finset.mem_univ s) h
  have hP_all : ∀ p : milnorDegreePiece d, P p.1 c.1 = 0 := by
    intro ⟨p, hp⟩
    dsimp only
    rw [MvPolynomial.as_sum p, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    have hdeg_μ : ∑ i ∈ μ.support, μ i * milnorVarDeg i = d := by
      have hwh := hp (MvPolynomial.mem_support_iff.mp hμ)
      simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using hwh
    obtain ⟨s, hs_deg, hs_prod⟩ := exists_tuple_of_monomial_deg hdm μ hdeg_μ
    have hmon : MvPolynomial.monomial μ (p.coeff μ) =
        p.coeff μ • MvPolynomial.monomial μ (1 : ZMod 2) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, ← hs_prod, map_smul, LinearMap.smul_apply, hP_tuple s hs_deg, smul_zero]
  have hall_func : ∀ f : steenrodDegreePiece d →ₗ[ZMod 2] ZMod 2, f c = 0 := by
    intro f
    obtain ⟨p, hp⟩ := hbij.2 f
    have := LinearMap.congr_fun hp c
    simpa [P, hP_all p] using this.symm
  by_contra hc_ne
  have hinj : Function.Injective (LinearMap.toSpanSingleton (ZMod 2) (steenrodDegreePiece d) c) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨f, hf⟩ :=
    (LinearMap.toSpanSingleton (ZMod 2) (steenrodDegreePiece d) c).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hinj)
  have h1 : f c = 1 := by
    have := LinearMap.congr_fun hf (1 : ZMod 2)
    simpa using this
  have h0 : f c = 0 := hall_func f
  rw [h0] at h1
  exact zero_ne_one h1

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidStep.ActInj
