import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimTransgSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.BinPow.GradedCoh

/-!
# Binary-Power Simple System for a Mod 2 Polynomial Cohomology Ring

Proves `PolyToBinarySimpleSystem` (`M10M_STEP23_EM16_BOREL_BINPOW`): if `H*(X; ℤ₂)` is a
polynomial algebra on generators `u : ∀ d, Fin (c d) → SingCohomology X d` with `c 0 = 0`,
then the `2^r`-th cup powers of `u` form a simple system of generators with degree counts
`d ↦ cartanStep c (d + 1)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.BinPow.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimCartanSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimBorelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23EM16DimTransgSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.BinPow.GradedCoh

/-! ### 1. Index and Monomial Equivalences -/

private abbrev BinIdxAux (c : ℕ → ℕ) (d : ℕ) : Type :=
  Σ r : Fin (d + 1), Fin (if 2 ^ r.1 ∣ d then c (d / 2 ^ r.1) else 0)

private lemma card_binIdxAux (c : ℕ → ℕ) (hc0 : c 0 = 0) (d : ℕ) :
    Fintype.card (BinIdxAux c d) = cartanStep c (d + 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun r => if 2 ^ r ∣ d then c (d / 2 ^ r) else 0) (d + 1)]
  cases d with
  | zero =>
    simp [cartanStep, hc0]
  | succ m =>
    have hge : ¬ (m + 1 + 1 < 2) := by omega
    simp [cartanStep, hge]

private def binIdxAuxEquiv (c : ℕ → ℕ) (hc0 : c 0 = 0) (d : ℕ) :
    BinIdxAux c d ≃ { p : ℕ × GenIdx c // 2 ^ p.1 * p.2.1 = d } where
  toFun a :=
    have hdiv : 2 ^ a.1.1 ∣ d := by
      by_contra hndiv
      have hlt : a.2.1 < 0 := by simpa [hndiv] using a.2.isLt
      exact Nat.not_lt_zero _ hlt
    ⟨(a.1.1, ⟨d / 2 ^ a.1.1, a.2.cast (if_pos hdiv)⟩), Nat.mul_div_cancel' hdiv⟩
  invFun := fun ⟨⟨r, ⟨d', j⟩⟩, h⟩ =>
    have hd'_pos : 0 < d' := by
      by_contra h0
      have hd0 : d' = 0 := by omega
      subst hd0
      have hlt : j.1 < 0 := by simpa [hc0] using j.isLt
      exact Nat.not_lt_zero _ hlt
    have hr_lt : r < d + 1 := by
      have h1 : r < 2 ^ r := Nat.lt_two_pow_self
      have h2 : 2 ^ r ≤ 2 ^ r * d' := Nat.le_mul_of_pos_right _ hd'_pos
      have h3 : 2 ^ r * d' = d := h
      omega
    have hdiv : 2 ^ r ∣ d := ⟨d', h.symm⟩
    have hq : d / 2 ^ r = d' := by
      have h3 : 2 ^ r * d' = d := h
      rw [← h3, Nat.mul_div_cancel_left _ (Nat.two_pow_pos r)]
    ⟨⟨r, hr_lt⟩, j.cast (by rw [if_pos hdiv, hq])⟩
  left_inv a := by
    rcases a with ⟨r, j⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext
    simp
  right_inv p := by
    rcases p with ⟨⟨r, ⟨d', j⟩⟩, h⟩
    apply Subtype.ext
    dsimp only
    refine Prod.ext rfl ?_
    have hq : d / 2 ^ r = d' := by
      have h3 : 2 ^ r * d' = d := h
      rw [← h3, Nat.mul_div_cancel_left _ (Nat.two_pow_pos r)]
    refine Sigma.ext hq ?_
    exact (Fin.heq_ext_iff (congrArg c hq)).mpr (by simp)

private noncomputable def binIdxEquiv (c : ℕ → ℕ) (hc0 : c 0 = 0) (d : ℕ) :
    Fin (cartanStep c (d + 1)) ≃ { p : ℕ × GenIdx c // 2 ^ p.1 * p.2.1 = d } :=
  (Fintype.equivFinOfCardEq (card_binIdxAux c hc0 d)).symm.trans (binIdxAuxEquiv c hc0 d)

private noncomputable def genIdxBinEquiv (c : ℕ → ℕ) (hc0 : c 0 = 0) :
    GenIdx (fun d => cartanStep c (d + 1)) ≃ ℕ × GenIdx c where
  toFun y := (binIdxEquiv c hc0 y.1 y.2).1
  invFun p := ⟨2 ^ p.1 * p.2.1, (binIdxEquiv c hc0 (2 ^ p.1 * p.2.1)).symm ⟨p, rfl⟩⟩
  left_inv y := by
    rcases y with ⟨d, i⟩
    have hd : 2 ^ (binIdxEquiv c hc0 d i).1.1 * (binIdxEquiv c hc0 d i).1.2.1 = d :=
      (binIdxEquiv c hc0 d i).2
    refine Sigma.ext hd ?_
    have h : ∀ (d' : ℕ) (hd' : d' = d) (p : { p : ℕ × GenIdx c // 2 ^ p.1 * p.2.1 = d' }),
        HEq ((binIdxEquiv c hc0 d').symm p)
          ((binIdxEquiv c hc0 d).symm ⟨p.1, p.2.trans hd'⟩) := by
      intro d' hd' p; subst hd'; rfl
    exact (h _ hd _).trans (heq_of_eq ((binIdxEquiv c hc0 d).symm_apply_apply i))
  right_inv p := by
    simp

private lemma genIdxBinEquiv_deg (c : ℕ → ℕ) (hc0 : c 0 = 0)
    (y : GenIdx (fun d => cartanStep c (d + 1))) :
    2 ^ (genIdxBinEquiv c hc0 y).1 * (genIdxBinEquiv c hc0 y).2.1 = y.1 :=
  (binIdxEquiv c hc0 y.1 y.2).2

private noncomputable def finsetToFinsupp {α : Type*} [DecidableEq α]
    (t : Finset (ℕ × α)) : α →₀ ℕ :=
  ∑ p ∈ t, Finsupp.single p.2 (2 ^ p.1)

private def finsuppToFinset {α : Type*} [DecidableEq α] (m : α →₀ ℕ) : Finset (ℕ × α) :=
  m.support.biUnion (fun x => (bitSet (m x)).image (fun r => (r, x)))

private lemma finsetToFinsupp_apply {α : Type*} [DecidableEq α]
    (t : Finset (ℕ × α)) (x : α) :
    finsetToFinsupp t x = ∑ r ∈ (t.filter (fun p => p.2 = x)).image Prod.fst, 2 ^ r := by
  classical
  unfold finsetToFinsupp
  rw [Finsupp.finset_sum_apply]
  have h1 : (∑ p ∈ t, Finsupp.single p.2 (2 ^ p.1) x) =
      ∑ p ∈ t.filter (fun p => p.2 = x), 2 ^ p.1 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases h : p.2 = x <;> simp [Finsupp.single_apply, h]
  rw [h1]
  symm
  rw [Finset.sum_image]
  intro p hp q hq hpq
  have hp2 : p.2 = x := (Finset.mem_filter.mp hp).2
  have hq2 : q.2 = x := (Finset.mem_filter.mp hq).2
  exact Prod.ext hpq (hp2.trans hq2.symm)

private lemma finsetToFinsupp_right_inv {α : Type*} [DecidableEq α] (m : α →₀ ℕ) :
    finsetToFinsupp (finsuppToFinset m) = m := by
  ext x
  rw [finsetToFinsupp_apply]
  have hfilt : ((finsuppToFinset m).filter (fun p => p.2 = x)).image Prod.fst = bitSet (m x) := by
    ext r
    simp only [finsuppToFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion,
      Finsupp.mem_support_iff]
    constructor
    · rintro ⟨⟨r', x'⟩, ⟨⟨x'', _, ⟨r'', hr'', heq⟩⟩, rfl⟩, rfl⟩
      cases heq
      exact hr''
    · intro hr
      have hmx : m x ≠ 0 := by
        intro h0; rw [h0] at hr; simp [bitSet] at hr
      exact ⟨(r, x), ⟨⟨x, hmx, ⟨r, hr, rfl⟩⟩, rfl⟩, rfl⟩
  rw [hfilt, sum_pow_two_bitSet]

private lemma finsetToFinsupp_left_inv {α : Type*} [DecidableEq α] (t : Finset (ℕ × α)) :
    finsuppToFinset (finsetToFinsupp t) = t := by
  ext ⟨r, x⟩
  simp only [finsuppToFinset, Finset.mem_biUnion, Finset.mem_image, Finsupp.mem_support_iff]
  simp_rw [finsetToFinsupp_apply, bitSet_sum_pow_two]
  constructor
  · rintro ⟨x', _, ⟨r', hr', heq⟩⟩
    cases heq
    rw [Finset.mem_image] at hr'
    rcases hr' with ⟨⟨r'', x''⟩, hmem, rfl⟩
    have hx'' : x'' = x := (Finset.mem_filter.mp hmem).2
    subst hx''
    exact (Finset.mem_filter.mp hmem).1
  · intro hmem
    have hpos : 0 < ∑ r' ∈ (t.filter (fun p => p.2 = x)).image Prod.fst, 2 ^ r' :=
      Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨r, Finset.mem_image.mpr ⟨(r, x), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩,
          Nat.two_pow_pos r⟩
    refine ⟨x, Nat.ne_of_gt hpos, ⟨r, ?_, rfl⟩⟩
    exact Finset.mem_image.mpr ⟨(r, x), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩

private lemma finsetToFinsupp_sum_deg {c : ℕ → ℕ} (t : Finset (ℕ × GenIdx c)) :
    (finsetToFinsupp t).sum (fun x e => e * x.1) = ∑ p ∈ t, 2 ^ p.1 * p.2.1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [finsetToFinsupp]
  | @insert a s ha ih =>
    have hadd : finsetToFinsupp (insert a s) =
        Finsupp.single a.2 (2 ^ a.1) + finsetToFinsupp s := by
      simp [finsetToFinsupp, Finset.sum_insert ha]
    rw [hadd,
      Finsupp.sum_add_index' (fun x => Nat.zero_mul x.1) (fun x b₁ b₂ => Nat.add_mul b₁ b₂ x.1),
      Finsupp.sum_single_index (Nat.zero_mul a.2.1), ih, Finset.sum_insert ha]

private noncomputable def monomialEquiv (c : ℕ → ℕ) (hc0 : c 0 = 0) (k : ℕ) :
    SimpleMonomial (fun d => cartanStep c (d + 1)) k ≃ PolyMonomial c k where
  toFun s :=
    ⟨finsetToFinsupp (s.1.map (genIdxBinEquiv c hc0).toEmbedding), by
      rw [finsetToFinsupp_sum_deg, Finset.sum_map]
      exact (Finset.sum_congr rfl (fun x _ => genIdxBinEquiv_deg c hc0 x)).trans s.2⟩
  invFun m :=
    ⟨(finsuppToFinset m.1).map (genIdxBinEquiv c hc0).symm.toEmbedding, by
      rw [Finset.sum_map]
      have h1 : ∀ p : ℕ × GenIdx c, ((genIdxBinEquiv c hc0).symm p).1 = 2 ^ p.1 * p.2.1 :=
        fun _ => rfl
      simp only [Equiv.toEmbedding_apply, h1]
      rw [← finsetToFinsupp_sum_deg, finsetToFinsupp_right_inv]
      exact m.2⟩
  left_inv s := by
    apply Subtype.ext
    dsimp only
    rw [finsetToFinsupp_left_inv]
    ext y
    simp [Finset.mem_map]
  right_inv m := by
    apply Subtype.ext
    dsimp only
    have hmap : ((finsuppToFinset m.1).map (genIdxBinEquiv c hc0).symm.toEmbedding).map
        (genIdxBinEquiv c hc0).toEmbedding = finsuppToFinset m.1 := by
      ext p; simp [Finset.mem_map]
    rw [hmap, finsetToFinsupp_right_inv]

/-! ### 2. Main Theorem `polyToBinarySimpleSystem` -/

private lemma evalSimpleMonomial_eq_evalPolyMonomial {X : Type} [TopologicalSpace X]
    (c : ℕ → ℕ) (hc0 : c 0 = 0)
    (u : ∀ d : ℕ, Fin (c d) → SingCohomology X d)
    (k : ℕ) (s : SimpleMonomial (fun d => cartanStep c (d + 1)) k) :
    evalSimpleMonomial
        (fun d i => cohomologyCast (binIdxEquiv c hc0 d i).2
          (cupPow (u (binIdxEquiv c hc0 d i).1.2.1 (binIdxEquiv c hc0 d i).1.2.2)
            (2 ^ (binIdxEquiv c hc0 d i).1.1))) s =
      evalPolyMonomial u (monomialEquiv c hc0 k s) := by
  classical
  let g : ∀ d : ℕ, Fin (cartanStep c (d + 1)) → SingCohomology X d :=
    fun d i => cohomologyCast (binIdxEquiv c hc0 d i).2
      (cupPow (u (binIdxEquiv c hc0 d i).1.2.1 (binIdxEquiv c hc0 d i).1.2.2)
        (2 ^ (binIdxEquiv c hc0 d i).1.1))
  let m : PolyMonomial c k := monomialEquiv c hc0 k s
  let t : Finset (ℕ × GenIdx c) := s.1.map (genIdxBinEquiv c hc0).toEmbedding
  apply gradedCoh_val_eq
  have hLHS : (⟨k, evalSimpleMonomial g s⟩ : GradedCoh X) =
      ∏ p ∈ t, (⟨p.2.1, u p.2.1 p.2.2⟩ : GradedCoh X) ^ (2 ^ p.1) := by
    have h1 : (⟨k, evalSimpleMonomial g s⟩ : GradedCoh X) =
        ∏ y ∈ s.1, (⟨y.1, g y.1 y.2⟩ : GradedCoh X) := by
      unfold evalSimpleMonomial
      rw [gradedCoh_cohomologyCast, ← gradedCoh_list_prod_eq, List.map_map]
      exact gradedCoh_sort_prod_eq (genIdxLE (c := fun d => cartanStep c (d + 1))) s.1
        (fun y => ⟨y.1, g y.1 y.2⟩)
    rw [h1, Finset.prod_map]
    refine Finset.prod_congr rfl (fun y _ => ?_)
    rw [gradedCoh_pow_eq]
    exact (gradedCoh_eq_iff.mpr ⟨(binIdxEquiv c hc0 y.1 y.2).2, rfl⟩).symm
  have hRHS : (⟨k, evalPolyMonomial u m⟩ : GradedCoh X) =
      ∏ x ∈ m.1.support, (⟨x.1, u x.1 x.2⟩ : GradedCoh X) ^ (m.1 x) := by
    have h1 : (⟨k, evalPolyMonomial u m⟩ : GradedCoh X) =
        ∏ x ∈ m.1.support, (⟨m.1 x * x.1, cupPow (u x.1 x.2) (m.1 x)⟩ : GradedCoh X) := by
      unfold evalPolyMonomial
      rw [gradedCoh_cohomologyCast, ← gradedCoh_list_prod_eq, List.map_map]
      exact gradedCoh_sort_prod_eq (genIdxLE (c := c)) m.1.support
        (fun x => ⟨m.1 x * x.1, cupPow (u x.1 x.2) (m.1 x)⟩)
    rw [h1]
    refine Finset.prod_congr rfl (fun x _ => (gradedCoh_pow_eq (u x.1 x.2) (m.1 x)).symm)
  rw [hLHS, hRHS]
  have ht_eq : t = finsuppToFinset m.1 := by
    have hm : m.1 = finsetToFinsupp t := rfl
    rw [hm, finsetToFinsupp_left_inv]
  rw [ht_eq]
  unfold finsuppToFinset
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl (fun x _ => ?_)
    rw [Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
    dsimp only
    rw [Finset.prod_pow_eq_pow_sum, sum_pow_two_bitSet]
  · intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).2.symm

theorem polyToBinarySimpleSystem : PolyToBinarySimpleSystem := by
  intro X _ c hc0 u hu
  let g : ∀ d : ℕ, Fin (cartanStep c (d + 1)) → SingCohomology X d :=
    fun d i => cohomologyCast (binIdxEquiv c hc0 d i).2
      (cupPow (u (binIdxEquiv c hc0 d i).1.2.1 (binIdxEquiv c hc0 d i).1.2.2)
        (2 ^ (binIdxEquiv c hc0 d i).1.1))
  refine ⟨g, ?_, ?_⟩
  · intro k
    have hcomp : (evalSimpleSys g k : (SimpleMonomial (fun d => cartanStep c (d + 1)) k →₀ ZMod 2) →
        SingCohomology X k) =
        (evalPolyRing u k) ∘ (Finsupp.equivCongrLeft (monomialEquiv c hc0 k)) := by
      funext v
      simp only [Function.comp_apply, evalSimpleSys, evalPolyRing, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finsupp.equivCongrLeft_apply, Finsupp.sum_equivMapDomain]
      refine Finsupp.sum_congr (fun s _ => ?_)
      rw [evalSimpleMonomial_eq_evalPolyMonomial c hc0 u k s]
    rw [hcomp]
    exact (hu k).comp (Finsupp.equivCongrLeft (monomialEquiv c hc0 k)).bijective
  · intro d i
    exact ⟨(binIdxEquiv c hc0 d i).1.1, (binIdxEquiv c hc0 d i).1.2.1,
      (binIdxEquiv c hc0 d i).2, (binIdxEquiv c hc0 d i).1.2.2, rfl⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableSerre.EMSpan.Dim.Cartan.Borel.Transg.BinPow.Basic
