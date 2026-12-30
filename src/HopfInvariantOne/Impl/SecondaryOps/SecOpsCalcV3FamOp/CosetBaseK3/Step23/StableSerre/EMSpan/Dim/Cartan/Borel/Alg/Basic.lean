import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.KoszulModel
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.SerreHelpers
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.Comparison

/-!
# Borel's Transgression Theorem (`M10M_STEP23_EM16_BOREL_ALG`)

Assembles the Koszul model (`KoszulModel.lean`), Serre spectral sequence helpers and
transgression data (`SerreHelpers.lean`), and the Zeeman base-direction comparison step
(`Comparison.lean`) to prove `BorelTransgressionSimpleSys`: if `H*(F; ℤ₂)` has a simple
system of transgressive generators with counts `c` (`c 0 = 0`) in a `ContractibleSerreSS B F`
with `HasTrivialH0 B`, then `H*(B; ℤ₂)` is a polynomial algebra on shifted counts
`d ↦ if d < 2 then 0 else c (d - 1)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.Basic

open scoped Classical TensorProduct
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.KoszulModel
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.SerreHelpers
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.Comparison

noncomputable section

private lemma list_prod_map_sort {α M : Type*} [CommMonoid M] (r : α → α → Prop)
    [DecidableRel r] [IsTrans α r] [IsAntisymm α r] [IsTotal α r]
    (s : Finset α) (f : α → M) :
    ((s.sort r).map f).prod = ∏ x ∈ s, f x := by
  have h : ((s.sort r : List α) : Multiset α) = s.val := Finset.sort_eq r s
  calc ((s.sort r).map f).prod
      = (((s.sort r).map f : List M) : Multiset M).prod := (Multiset.prod_coe _).symm
    _ = (((s.sort r : List α) : Multiset α).map f).prod := by rw [Multiset.map_coe]
    _ = (s.val.map f).prod := by rw [h]
    _ = ∏ x ∈ s, f x := rfl

section EdgeEval

variable {B F : Type} [TopologicalSpace B] [TopologicalSpace F]

private lemma edgeBase_cohomologyCast (ss : ContractibleSerreSS B F) {p q : ℕ}
    (h : p = q) (x : SingCohomology B p) :
    ss.edgeBase q (cohomologyCast h x) = ss.edgeBase p x := by
  subst h; rfl

private lemma edgeFiber_cohomologyCast (ss : ContractibleSerreSS B F) {p q : ℕ}
    (h : p = q) (x : SingCohomology F p) :
    ss.edgeFiber q (cohomologyCast h x) = ss.edgeFiber p x := by
  subst h; rfl

private lemma edgeBase_cupPow (ss : ContractibleSerreSS B F) {d : ℕ}
    (x : SingCohomology B d) (e : ℕ) :
    letI := ss.ring 2
    ss.edgeBase (e * d) (cupPow x e) = (ss.edgeBase d x) ^ e := by
  letI := ss.ring 2
  induction e with
  | zero =>
    rw [cupPow, edgeBase_cohomologyCast, ss.edgeBase_one, pow_zero]
  | succ k ih =>
    rw [cupPow, edgeBase_cohomologyCast, ss.edgeBase_mul, ih, pow_succ]

private lemma edgeBase_cupProdList (ss : ContractibleSerreSS B F)
    (l : List (Σ d : ℕ, SingCohomology B d)) :
    letI := ss.ring 2
    ss.edgeBase (l.map Sigma.fst).sum (cupProdList l) =
      (l.map (fun a => ss.edgeBase a.1 a.2)).prod := by
  letI := ss.ring 2
  induction l with
  | nil => simp [cupProdList, ss.edgeBase_one]
  | cons a xs ih =>
    rcases a with ⟨d, x⟩
    simp only [List.map_cons, List.sum_cons, List.prod_cons, cupProdList, ss.edgeBase_mul, ih]

private lemma edgeFiber_cupProdList (ss : ContractibleSerreSS B F)
    (l : List (Σ d : ℕ, SingCohomology F d)) :
    letI := ss.ring 2
    ss.edgeFiber (l.map Sigma.fst).sum (cupProdList l) =
      (l.map (fun a => ss.edgeFiber a.1 a.2)).prod := by
  letI := ss.ring 2
  induction l with
  | nil => simp [cupProdList, ss.edgeFiber_one]
  | cons a xs ih =>
    rcases a with ⟨d, x⟩
    simp only [List.map_cons, List.sum_cons, List.prod_cons, cupProdList, ss.edgeFiber_mul, ih]

private lemma edgeBase_evalPolyMonomial (ss : ContractibleSerreSS B F) {c' : ℕ → ℕ} {p : ℕ}
    (h : ∀ d : ℕ, Fin (c' d) → SingCohomology B d) (m : PolyMonomial c' p) :
    letI := ss.ring 2
    ss.edgeBase p (evalPolyMonomial h m) =
      ∏ j ∈ m.1.support, (ss.edgeBase j.1 (h j.1 j.2)) ^ m.1 j := by
  letI := ss.ring 2
  dsimp only [evalPolyMonomial]
  rw [edgeBase_cohomologyCast, edgeBase_cupProdList, List.map_map]
  have hfn : (fun a : Σ d, SingCohomology B d => ss.edgeBase a.1 a.2) ∘
      (fun x : GenIdx c' => (⟨m.1 x * x.1, cupPow (h x.1 x.2) (m.1 x)⟩ : Σ d, SingCohomology B d)) =
      fun x : GenIdx c' => (ss.edgeBase x.1 (h x.1 x.2)) ^ m.1 x := by
    funext x; exact edgeBase_cupPow ss (h x.1 x.2) (m.1 x)
  rw [hfn]
  exact list_prod_map_sort (genIdxLE (c := c')) m.1.support _

private lemma edgeFiber_evalSimpleMonomial (ss : ContractibleSerreSS B F) {c : ℕ → ℕ} {q : ℕ}
    (g : ∀ d : ℕ, Fin (c d) → SingCohomology F d) (s : SimpleMonomial c q) :
    letI := ss.ring 2
    ss.edgeFiber q (evalSimpleMonomial g s) =
      ∏ i ∈ s.1, ss.edgeFiber i.1 (g i.1 i.2) := by
  letI := ss.ring 2
  dsimp only [evalSimpleMonomial]
  rw [edgeFiber_cohomologyCast, edgeFiber_cupProdList, List.map_map]
  exact list_prod_map_sort (genIdxLE (c := c)) s.1 (fun x => ss.edgeFiber x.1 (g x.1 x.2))

end EdgeEval

/-- Shifted generator counts `d ↦ if d < 2 then 0 else c (d - 1)`. -/
private abbrev shiftedCount (c : ℕ → ℕ) (d : ℕ) : ℕ :=
  if d < 2 then 0 else c (d - 1)

private lemma genIdx_pos {c : ℕ → ℕ} (hc0 : c 0 = 0) (i : GenIdx c) : 1 ≤ i.1 := by
  by_contra h
  have hi0 : i.1 = 0 := by omega
  have hfin : Fin (c 0) := hi0 ▸ i.2
  rw [hc0] at hfin
  exact Fin.elim0 hfin

private lemma shiftedGenIdx_ge2 {c : ℕ → ℕ} (j : GenIdx (shiftedCount c)) : 2 ≤ j.1 := by
  by_contra h
  have hlt : j.1 < 2 := by omega
  have hfin : Fin 0 := by simpa [shiftedCount, hlt] using j.2
  exact Fin.elim0 hfin

/-- Bijection between `GenIdx c` and `GenIdx (shiftedCount c)` shifting degree by `+1`. -/
private def genIdxShiftEquiv {c : ℕ → ℕ} (hc0 : c 0 = 0) :
    GenIdx c ≃ GenIdx (shiftedCount c) where
  toFun i :=
    ⟨i.1 + 1, Fin.cast (by
      have h1 := genIdx_pos hc0 i
      have hnot : ¬ (i.1 + 1 < 2) := by omega
      simp [shiftedCount, hnot]) i.2⟩
  invFun j :=
    ⟨j.1 - 1, Fin.cast (by
      have h2 := shiftedGenIdx_ge2 j
      have hnot : ¬ (j.1 < 2) := by omega
      simp [shiftedCount, hnot]) j.2⟩
  left_inv i := by
    rcases i with ⟨d, idx⟩
    refine Sigma.ext (by simp) ?_
    exact (Fin.heq_ext_iff (by simp)).mpr rfl
  right_inv j := by
    rcases j with ⟨d, idx⟩
    have h2 : 2 ≤ d := shiftedGenIdx_ge2 ⟨d, idx⟩
    refine Sigma.ext (by dsimp; omega) ?_
    exact (Fin.heq_ext_iff (by
      have hnot : ¬ (d < 2) := by omega
      simp [shiftedCount, hnot, Nat.sub_add_cancel (by omega : 1 ≤ d)])).mpr rfl

/-- Bijection `KMonom c 2 p q ≃ PolyMonomial (shiftedCount c) p × SimpleMonomial c q`. -/
private def kMonom2Equiv {c : ℕ → ℕ} (hc0 : c 0 = 0) (p q : ℕ) :
    KMonom c 2 p q ≃ PolyMonomial (shiftedCount c) p × SimpleMonomial c q where
  toFun x :=
    (⟨x.m.equivMapDomain (genIdxShiftEquiv hc0), by
      rw [Finsupp.sum_equivMapDomain]
      simpa [genIdxShiftEquiv] using x.hm_deg⟩,
     ⟨x.s, x.hs_deg⟩)
  invFun ms :=
    { m := ms.1.1.equivMapDomain (genIdxShiftEquiv hc0).symm
      s := ms.2.1
      hm_ge := fun i _ => by have := genIdx_pos hc0 i; omega
      hs_ge := fun i _ => by have := genIdx_pos hc0 i; omega
      hm_deg := by
        rw [Finsupp.sum_equivMapDomain]
        have hdeg : ∀ j : GenIdx (shiftedCount c),
            ((genIdxShiftEquiv hc0).symm j).1 + 1 = j.1 := fun j => by
          have := shiftedGenIdx_ge2 j
          dsimp [genIdxShiftEquiv]; omega
        simpa [hdeg] using ms.1.2
      hs_deg := ms.2.2 }
  left_inv x := by
    apply KMonom.ext
    · ext i
      simp [Finsupp.equivMapDomain_apply]
    · rfl
  right_inv ms := by
    rcases ms with ⟨⟨m, hm⟩, ⟨s, hs⟩⟩
    apply Prod.ext
    · apply Subtype.ext
      ext j
      simp [Finsupp.equivMapDomain_apply]
    · rfl

/-- Linear equivalence `KPage c 2 p q ≃ₗ[ℤ₂] (PolyMonomial c' p →₀ ℤ₂) ⊗ (SimpleMonomial c q →₀ ℤ₂)`. -/
private def kPage2TensorEquiv {c : ℕ → ℕ} (hc0 : c 0 = 0) (p q : ℕ) :
    KPage c 2 p q ≃ₗ[ZMod 2]
      (PolyMonomial (shiftedCount c) p →₀ ZMod 2) ⊗[ZMod 2] (SimpleMonomial c q →₀ ZMod 2) :=
  let e := kMonom2Equiv hc0 p q
  let toF : KPage c 2 p q →ₗ[ZMod 2]
      (PolyMonomial (shiftedCount c) p →₀ ZMod 2) ⊗[ZMod 2] (SimpleMonomial c q →₀ ZMod 2) :=
    Finsupp.lsum (ZMod 2) fun x =>
      LinearMap.toSpanSingleton (ZMod 2) _
        (Finsupp.single (e x).1 (1 : ZMod 2) ⊗ₜ[ZMod 2] Finsupp.single (e x).2 (1 : ZMod 2))
  let invF : (PolyMonomial (shiftedCount c) p →₀ ZMod 2) ⊗[ZMod 2] (SimpleMonomial c q →₀ ZMod 2) →ₗ[ZMod 2]
      KPage c 2 p q :=
    TensorProduct.lift
      (Finsupp.lsum (ZMod 2) fun m =>
        LinearMap.toSpanSingleton (ZMod 2) _
          (Finsupp.lsum (ZMod 2) fun s =>
            LinearMap.toSpanSingleton (ZMod 2) _ (Finsupp.single (e.symm (m, s)) (1 : ZMod 2))))
  LinearEquiv.ofLinear toF invF
    (by
      apply TensorProduct.ext'
      intro u v
      induction u using Finsupp.induction_linear with
      | h0 => simp
      | hadd u₁ u₂ ih₁ ih₂ =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at ih₁ ih₂ ⊢
        rw [TensorProduct.add_tmul, map_add, map_add, ih₁, ih₂]
      | hsingle m a =>
        induction v using Finsupp.induction_linear with
        | h0 => simp
        | hadd v₁ v₂ ih₁ ih₂ =>
          simp only [LinearMap.comp_apply, LinearMap.id_apply] at ih₁ ih₂ ⊢
          rw [TensorProduct.tmul_add, map_add, map_add, ih₁, ih₂]
        | hsingle s b =>
          simp only [LinearMap.comp_apply, LinearMap.id_apply]
          fin_cases a <;> fin_cases b <;> simp [invF, toF, Equiv.apply_symm_apply])
    (by
      apply LinearMap.ext
      intro u
      induction u using Finsupp.induction_linear with
      | h0 => simp
      | hadd u₁ u₂ ih₁ ih₂ =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at ih₁ ih₂ ⊢
        rw [map_add, map_add, ih₁, ih₂]
      | hsingle x a =>
        have hx : Finsupp.single x a = a • Finsupp.single x (1 : ZMod 2) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        rw [hx, map_smul, map_smul]
        congr 1
        simp [toF, invF, Equiv.symm_apply_apply])

private lemma evalPolyRing_zero_bijective {B : Type} [TopologicalSpace B]
    (hB : HasTrivialH0 B) (c : ℕ → ℕ)
    (h : ∀ d : ℕ, Fin (shiftedCount c d) → SingCohomology B d) :
    Function.Bijective (evalPolyRing h 0) := by
  have huniq : ∀ m : PolyMonomial (shiftedCount c) 0, m = ⟨0, rfl⟩ := by
    intro ⟨m, hm⟩
    apply Subtype.ext
    ext j
    by_contra hne
    have hmem : j ∈ m.support := Finsupp.mem_support_iff.mpr hne
    have hle : m j * j.1 ≤ m.sum (fun x e => e * x.1) :=
      Finset.single_le_sum (f := fun x => m x * x.1) (fun _ _ => Nat.zero_le _) hmem
    rw [hm] at hle
    have hj2 := shiftedGenIdx_ge2 j
    have hpos : 1 ≤ m j := Nat.pos_of_ne_zero hne
    nlinarith
  have heval0 : evalPolyMonomial h (⟨0, rfl⟩ : PolyMonomial (shiftedCount c) 0) = cohomologyOne B := by
    have hcast_eq : ∀ (l : List (Σ d : ℕ, SingCohomology B d)) (hl : l = [])
        (hdeg : (l.map Sigma.fst).sum = 0),
        cohomologyCast hdeg (cupProdList l) = cohomologyOne B := by
      intro l hl hdeg; subst hl; rfl
    exact hcast_eq _ (by simp) _
  have heval_single : evalPolyRing h 0
      (Finsupp.single (⟨0, rfl⟩ : PolyMonomial (shiftedCount c) 0) (1 : ZMod 2)) =
      cohomologyOne B := by
    simp [evalPolyRing, heval0]
  constructor
  · intro u₁ u₂ hu
    ext m
    rw [huniq m]
    have hval : ∀ u : PolyMonomial (shiftedCount c) 0 →₀ ZMod 2,
        evalPolyRing h 0 u = u ⟨0, rfl⟩ • cohomologyOne B := by
      intro u
      have hv : u = u ⟨0, rfl⟩ • Finsupp.single (⟨0, rfl⟩ : PolyMonomial (shiftedCount c) 0) (1 : ZMod 2) := by
        ext s; rw [huniq s, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      conv_lhs => rw [hv]
      rw [map_smul, heval_single]
    have hu' : u₁ ⟨0, rfl⟩ • cohomologyOne B = u₂ ⟨0, rfl⟩ • cohomologyOne B := by
      rw [← hval u₁, ← hval u₂, hu]
    have h1 := hB.1
    generalize u₁ ⟨0, rfl⟩ = a₁ at hu' ⊢
    generalize u₂ ⟨0, rfl⟩ = a₂ at hu' ⊢
    fin_cases a₁ <;> fin_cases a₂ <;> simp_all [h1, h1.symm]
  · intro x
    rcases hB.2 x with rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact ⟨Finsupp.single ⟨0, rfl⟩ 1, heval_single⟩

/-- Borel's transgression theorem (Borel 1953, Theorem 13.1):
if `H*(F; ℤ₂)` has a simple system of transgressive generators with counts `c` (`c 0 = 0`)
in a `ContractibleSerreSS B F` with `HasTrivialH0 B`, then `H*(B; ℤ₂)` is a polynomial algebra
on shifted generator counts `d ↦ if d < 2 then 0 else c (d - 1)`. -/
theorem borelTransgressionSimpleSys : BorelTransgressionSimpleSys := by
  intro B F _ _ ss c hB hc0 ⟨g, hg_sys, hg_tr⟩
  let td := buildTransgressionData ss hc0 g hg_sys hg_tr
  have hF : HasTrivialH0 F := hasTrivialH0_of_simpleSystem hc0 g hg_sys
  let h : ∀ d : ℕ, Fin (shiftedCount c d) → SingCohomology B d := fun d idx =>
    if hd : d < 2 then
      Fin.elim0 (Fin.cast (by simp [shiftedCount, hd]) idx)
    else
      cohomologyCast (by omega : d - 1 + 1 = d)
        (td.tauGen ⟨d - 1, Fin.cast (by simp [shiftedCount, hd]) idx⟩)
  refine ⟨h, ?_⟩
  letI := ss.ring 2; letI := ss.alg 2
  have hh_shift : ∀ i : GenIdx c,
      ss.edgeBase (genIdxShiftEquiv hc0 i).1
        (h (genIdxShiftEquiv hc0 i).1 (genIdxShiftEquiv hc0 i).2) = td.wGen i 2 := by
    intro i
    have h1 := genIdx_pos hc0 i
    have hnot : ¬ (i.1 + 1 < 2) := by omega
    change ss.edgeBase (i.1 + 1) (h (i.1 + 1) _) = td.wGen i 2
    dsimp only [h]
    rw [dif_neg hnot, edgeBase_cohomologyCast]
    have hcongr : ∀ a b : GenIdx c, a = b →
        ss.edgeBase (a.1 + 1) (td.tauGen a) = ss.edgeBase (b.1 + 1) (td.tauGen b) := by
      intro a b hab; subst hab; rfl
    refine (hcongr _ i ?_).trans (td.wGen_two i).symm
    exact Sigma.ext (by simp) ((Fin.heq_ext_iff (by simp)).mpr rfl)
  let e2map (a b : ℕ) :=
    TensorProduct.lift
      (LinearMap.mk₂ (ZMod 2)
        (fun (x : SingCohomology B a) (y : SingCohomology F b) =>
          (⟨ss.edgeBase a x * ss.edgeFiber b y, by
            simpa only [add_zero, zero_add] using
              ss.mul_mem 2 a 0 0 b (ss.edgeBase_mem a x) (ss.edgeFiber_mem b y)⟩ : ss.piece 2 a b))
        (fun b₁ b₂ f => by ext; simp [map_add, add_mul])
        (fun r b f => by ext; simp [map_smul, smul_mul_assoc])
        (fun b f₁ f₂ => by ext; simp [map_add, mul_add])
        (fun r b f => by ext; simp [map_smul, mul_smul_comm]))
  have hfactor : ∀ (a b : ℕ) (u : KPage c 2 a b),
      phiK td 2 le_rfl a b u =
        e2map a b (TensorProduct.map (evalPolyRing h a) (evalSimpleSys g b)
          (kPage2TensorEquiv hc0 a b u)) := by
    intro a b u
    induction u using Finsupp.induction_linear with
    | h0 => simp
    | hadd u₁ u₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | hsingle x r =>
      have h1 : Finsupp.single x r = r • Finsupp.single x (1 : ZMod 2) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1, map_smul, map_smul, map_smul, map_smul]
      congr 1
      apply Subtype.ext
      show phiKVal td 2 le_rfl a b (Finsupp.single x 1) = _
      rw [phiKVal_single]
      simp only [kPage2TensorEquiv, LinearEquiv.ofLinear_apply, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply, one_smul, TensorProduct.map_tmul, e2map,
        TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      have heval_p : evalPolyRing h a (Finsupp.single (kMonom2Equiv hc0 a b x).1 (1 : ZMod 2)) =
          evalPolyMonomial h (kMonom2Equiv hc0 a b x).1 := by
        simp [evalPolyRing]
      have heval_q : evalSimpleSys g b (Finsupp.single (kMonom2Equiv hc0 a b x).2 (1 : ZMod 2)) =
          evalSimpleMonomial g (kMonom2Equiv hc0 a b x).2 := by
        simp [evalSimpleSys]
      rw [heval_p, heval_q, edgeBase_evalPolyMonomial, edgeFiber_evalSimpleMonomial]
      dsimp only [phiKMonom, kMonom2Equiv, Equiv.coe_fn_mk]
      congr 1
      · refine Finset.prod_bij
          (fun i _ => genIdxShiftEquiv hc0 i)
          (fun i hi => by
            dsimp only
            rw [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply]
            simpa using Finsupp.mem_support_iff.mp hi)
          (fun i₁ _ i₂ _ h => (genIdxShiftEquiv hc0).injective h)
          (fun j hj => ⟨(genIdxShiftEquiv hc0).symm j, by
            rw [Finsupp.mem_support_iff] at hj ⊢
            simpa [Finsupp.equivMapDomain_apply] using hj,
            Equiv.apply_symm_apply _ _⟩)
          (fun i _ => by
            rw [hh_shift i, Finsupp.equivMapDomain_apply]
            simp)
      · refine Finset.prod_congr rfl fun i _ => td.zGen_two i
  have hpoly_to_phiK : ∀ a, Function.Bijective (evalPolyRing h a) →
      ∀ b, Function.Bijective (phiK td 2 le_rfl a b) := by
    intro a ha b
    have hmap : Function.Bijective (TensorProduct.map (evalPolyRing h a) (evalSimpleSys g b)) := by
      let eP := LinearEquiv.ofBijective (evalPolyRing h a) ha
      let eQ := LinearEquiv.ofBijective (evalSimpleSys g b) (hg_sys b)
      exact (TensorProduct.congr eP eQ).bijective
    have hcomp := (ss.e2_tensor_bijective a b).comp (hmap.comp (kPage2TensorEquiv hc0 a b).bijective)
    have hfn : (phiK td 2 le_rfl a b : KPage c 2 a b → ss.piece 2 a b) =
        (e2map a b) ∘ (TensorProduct.map (evalPolyRing h a) (evalSimpleSys g b)) ∘
          (kPage2TensorEquiv hc0 a b) := by
      funext u; exact hfactor a b u
    rw [hfn]
    exact hcomp
  have hphiK_to_poly : ∀ p, Function.Bijective (phiK td 2 le_rfl p 0) →
      Function.Bijective (evalPolyRing h p) := by
    intro p hp
    have hfn : (phiK td 2 le_rfl p 0 : KPage c 2 p 0 → ss.piece 2 p 0) =
        (e2map p 0) ∘ (TensorProduct.map (evalPolyRing h p) (evalSimpleSys g 0)) ∘
          (kPage2TensorEquiv hc0 p 0) := by
      funext u; exact hfactor p 0 u
    rw [hfn] at hp
    have hbij_map : Function.Bijective (TensorProduct.map (evalPolyRing h p) (evalSimpleSys g 0)) := by
      have h1 : Function.Bijective ((TensorProduct.map (evalPolyRing h p) (evalSimpleSys g 0)) ∘
          (kPage2TensorEquiv hc0 p 0)) :=
        (Function.Bijective.of_comp_iff' (ss.e2_tensor_bijective p 0) _).mp hp
      exact (Function.Bijective.of_comp_iff _ (kPage2TensorEquiv hc0 p 0).bijective).mp h1
    let eQ0 := (trivialH0Equiv hF).trans (LinearEquiv.ofBijective (evalSimpleSys g 0) (hg_sys 0)).symm
    let eDom : (PolyMonomial (shiftedCount c) p →₀ ZMod 2) ≃ₗ[ZMod 2]
        (PolyMonomial (shiftedCount c) p →₀ ZMod 2) ⊗[ZMod 2] (SimpleMonomial c 0 →₀ ZMod 2) :=
      (TensorProduct.rid (ZMod 2) _).symm.trans
        (LinearEquiv.lTensor (R := ZMod 2) _ eQ0)
    let eCod : SingCohomology B p ⊗[ZMod 2] SingCohomology F 0 ≃ₗ[ZMod 2] SingCohomology B p :=
      (LinearEquiv.lTensor (R := ZMod 2) (SingCohomology B p) (trivialH0Equiv hF).symm).trans
        (TensorProduct.rid (ZMod 2) (SingCohomology B p))
    have hconj : (evalPolyRing h p : (PolyMonomial (shiftedCount c) p →₀ ZMod 2) → SingCohomology B p) =
        eCod ∘ (TensorProduct.map (evalPolyRing h p) (evalSimpleSys g 0)) ∘ eDom := by
      funext u
      simp only [Function.comp_apply, eDom, eCod, eQ0, LinearEquiv.trans_apply,
        TensorProduct.rid_symm_apply, LinearEquiv.lTensor_tmul, TensorProduct.map_tmul]
      have hact : evalSimpleSys g 0 ((LinearEquiv.ofBijective (evalSimpleSys g 0) (hg_sys 0)).symm
          (trivialH0Equiv hF 1)) = trivialH0Equiv hF 1 :=
        (LinearEquiv.ofBijective (evalSimpleSys g 0) (hg_sys 0)).apply_symm_apply _
      rw [hact, LinearEquiv.symm_apply_apply, TensorProduct.rid_tmul, one_smul]
    rw [hconj]
    exact eCod.bijective.comp (hbij_map.comp eDom.bijective)
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hp0 : p = 0
    · subst hp0
      exact evalPolyRing_zero_bijective hB c h
    · have hp1 : 1 ≤ p := by omega
      have hE2 : ∀ a < p, ∀ b, Function.Bijective (phiK td 2 le_rfl a b) :=
        fun a ha => hpoly_to_phiK a (ih a ha)
      exact hphiK_to_poly p (zeeman_step td hp1 hE2)

end

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Alg.Basic
