import HopfInvariantOne.Specs.SecOpsCosetModelSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.PrismOp

/-!
# Fundamental Prism Self-Homotopy `gFund : I × Δ^k → emSpace (k + 1)`

Constructs a continuous map `gFund k : C(unitInterval × StdSimplex k, emSpace (k + 1))` that
is constantly `emBasepoint (k + 1)` on `∂(I × Δ^k)`, evaluates to `emSimplexMap (oneEMSimplex (k + 1))`
on the `j = 0` prism simplex `(prismTime 0, degenMap 0)`, and is constantly `emBasepoint (k + 1)`
on every prism simplex with `j ≠ 0`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.FundPrism

open CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit hiding emBasepoint
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.PrismOp

lemma emBasepoint_pin_eq (n : ℕ) :
    HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emBasepoint n = emBasepoint n := by
  unfold HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit.emBasepoint emBasepoint
  rw [stdSimplex_zero_eq_vertex0 stdSimplexZeroPt]
  rfl

/-- Coordinate map `A → Δ^{k+1}` on the upper triangle `A = {(s, u) | 1 ≤ s + u_0}`. -/
private noncomputable def fundPrismSimplex {k : ℕ} (s : unitInterval) (u : StdSimplex k)
    (h : (1 : ℝ) ≤ (s : ℝ) + (u.1 (0 : Fin (k + 1)) : ℝ)) : StdSimplex (k + 1) :=
  ⟨Fin.cases ⟨1 - (s : ℝ), sub_nonneg.mpr s.2.2⟩
    (Fin.cases ⟨(s : ℝ) + (u.1 (0 : Fin (k + 1)) : ℝ) - 1, sub_nonneg.mpr h⟩
      (fun i : Fin k => u.1 i.succ)), by
    apply NNReal.eq
    rw [NNReal.coe_sum, NNReal.coe_one]
    change (∑ j : Fin (k + 2),
      ((Fin.cases ⟨1 - (s : ℝ), sub_nonneg.mpr s.2.2⟩
        (Fin.cases ⟨(s : ℝ) + (u.1 (0 : Fin (k + 1)) : ℝ) - 1, sub_nonneg.mpr h⟩
          (fun i : Fin k => u.1 i.succ)) j : NNReal) : ℝ)) = 1
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, NNReal.coe_mk]
    have hu : ∑ j : Fin (k + 1), (u.1 j : ℝ) = 1 := by exact_mod_cast u.2
    rw [Fin.sum_univ_succ] at hu
    linarith⟩

private noncomputable def gFundFun (k : ℕ) (p : unitInterval × StdSimplex k) : emSpace (k + 1) :=
  if h : (1 : ℝ) ≤ (p.1 : ℝ) + (p.2.1 (0 : Fin (k + 1)) : ℝ) then
    emSimplexMap (oneEMSimplex (k + 1)) (fundPrismSimplex p.1 p.2 h)
  else
    emBasepoint (k + 1)

private lemma gFundFun_eq_base_of_le (k : ℕ) (p : unitInterval × StdSimplex k)
    (hle : (p.1 : ℝ) + (p.2.1 (0 : Fin (k + 1)) : ℝ) ≤ 1) :
    gFundFun k p = emBasepoint (k + 1) := by
  unfold gFundFun
  split_ifs with h
  · rw [← emBasepoint_pin_eq]
    apply geomRealUnit_oneEMSimplex_boundary (k + 1) (Nat.succ_pos k)
    refine ⟨Fin.succ 0, ?_⟩
    apply NNReal.eq
    simp only [fundPrismSimplex, Fin.cases_succ, Fin.cases_zero, NNReal.coe_mk, NNReal.coe_zero]
    linarith
  · rfl

/-- Fundamental prism self-homotopy `I × Δ^k → emSpace (k + 1)`. -/
noncomputable def gFund (k : ℕ) : C(unitInterval × StdSimplex k, emSpace (k + 1)) where
  toFun := gFundFun k
  continuous_toFun := by
    let φ : unitInterval × StdSimplex k → ℝ := fun p => (p.1 : ℝ) + (p.2.1 (0 : Fin (k + 1)) : ℝ)
    have hφ : Continuous φ :=
      (continuous_subtype_val.comp continuous_fst).add
        (NNReal.continuous_coe.comp ((continuous_apply (0 : Fin (k + 1))).comp
          (continuous_subtype_val.comp continuous_snd)))
    let A : Set (unitInterval × StdSimplex k) := { p | (1 : ℝ) ≤ φ p }
    let B : Set (unitInterval × StdSimplex k) := { p | φ p ≤ 1 }
    have hA : IsClosed A := isClosed_le continuous_const hφ
    have hB : IsClosed B := isClosed_le hφ continuous_const
    have hcontA : Continuous (fun p : A => gFundFun k p.1) := by
      have heq : (fun p : A => gFundFun k p.1) =
          fun p : A => emSimplexMap (oneEMSimplex (k + 1)) (fundPrismSimplex p.1.1 p.1.2 p.2) := by
        funext p; exact dif_pos p.2
      rw [heq]
      refine (emSimplexMap (oneEMSimplex (k + 1))).continuous.comp (Continuous.subtype_mk ?_ _)
      rw [continuous_pi_iff]
      intro j
      refine Fin.cases ?_ (Fin.cases ?_ ?_) j
      · exact Continuous.subtype_mk
          (continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))) _
      · exact Continuous.subtype_mk
          ((hφ.comp continuous_subtype_val).sub continuous_const) _
      · intro i
        exact (continuous_apply i.succ).comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    have hcontB : Continuous (fun p : B => gFundFun k p.1) := by
      have heq : (fun p : B => gFundFun k p.1) = fun _ => emBasepoint (k + 1) :=
        funext fun p => gFundFun_eq_base_of_le k p.1 p.2
      rw [heq]; exact continuous_const
    rw [continuous_iff_isClosed]
    intro F hF
    obtain ⟨TA, hTA_closed, hTA_eq⟩ := isClosed_induced_iff.mp (hF.preimage hcontA)
    obtain ⟨TB, hTB_closed, hTB_eq⟩ := isClosed_induced_iff.mp (hF.preimage hcontB)
    have hcov : gFundFun k ⁻¹' F = (TA ∩ A) ∪ (TB ∩ B) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff]
      constructor
      · intro hp
        rcases le_total (1 : ℝ) (φ p) with h | h
        · left
          have hmem : (⟨p, h⟩ : A) ∈ Subtype.val ⁻¹' TA := by rw [hTA_eq]; exact hp
          exact ⟨hmem, h⟩
        · right
          have hmem : (⟨p, h⟩ : B) ∈ Subtype.val ⁻¹' TB := by rw [hTB_eq]; exact hp
          exact ⟨hmem, h⟩
      · rintro (⟨hpT, hpA⟩ | ⟨hpT, hpB⟩)
        · have hmem : (⟨p, hpA⟩ : A) ∈ (fun q : A => gFundFun k q.1) ⁻¹' F := by
            rw [← hTA_eq]; exact hpT
          exact hmem
        · have hmem : (⟨p, hpB⟩ : B) ∈ (fun q : B => gFundFun k q.1) ⁻¹' F := by
            rw [← hTB_eq]; exact hpT
          exact hmem
    rw [hcov]
    exact (hTA_closed.inter hA).union (hTB_closed.inter hB)

lemma gFund_zero (k : ℕ) (u : StdSimplex k) : gFund k (0, u) = emBasepoint (k + 1) := by
  apply gFundFun_eq_base_of_le
  have hle : (u.1 (0 : Fin (k + 1)) : ℝ) ≤ ∑ j : Fin (k + 1), (u.1 j : ℝ) :=
    Finset.single_le_sum (fun j _ => NNReal.coe_nonneg (u.1 j)) (Finset.mem_univ (0 : Fin (k + 1)))
  have hsum : ∑ j : Fin (k + 1), (u.1 j : ℝ) = 1 := by exact_mod_cast u.2
  simp only [Set.Icc.coe_zero, zero_add]; linarith

lemma gFund_one (k : ℕ) (u : StdSimplex k) : gFund k (1, u) = emBasepoint (k + 1) := by
  change gFundFun k (1, u) = _
  have h1 : (1 : ℝ) ≤ ((1 : unitInterval) : ℝ) + (u.1 (0 : Fin (k + 1)) : ℝ) := by
    simp only [Set.Icc.coe_one]; linarith [NNReal.coe_nonneg (u.1 (0 : Fin (k + 1)))]
  simp only [gFundFun, dif_pos h1]
  rw [← emBasepoint_pin_eq]
  apply geomRealUnit_oneEMSimplex_boundary (k + 1) (Nat.succ_pos k)
  exact ⟨0, by apply NNReal.eq; simp [fundPrismSimplex]⟩

lemma gFund_bdry (k : ℕ) (s : unitInterval) (u : StdSimplex k)
    (hu : ∃ i : Fin (k + 1), u.1 i = 0) : gFund k (s, u) = emBasepoint (k + 1) := by
  rcases hu with ⟨i, hi⟩
  refine Fin.cases ?_ ?_ i hi
  · intro h0
    apply gFundFun_eq_base_of_le
    change (s : ℝ) + (u.1 (0 : Fin (k + 1)) : ℝ) ≤ 1
    rw [h0, NNReal.coe_zero, add_zero]
    exact s.2.2
  · intro i' hi'
    change gFundFun k (s, u) = _
    unfold gFundFun
    split_ifs with h
    · rw [← emBasepoint_pin_eq]
      apply geomRealUnit_oneEMSimplex_boundary (k + 1) (Nat.succ_pos k)
      exact ⟨i'.succ.succ, by simpa [fundPrismSimplex] using hi'⟩
    · rfl

private lemma degenMap_coord_val {k : ℕ} (j : Fin (k + 1)) (t : StdSimplex (k + 1))
    (m : Fin (k + 1)) :
    ((degenMap j t).1 m : ℝ) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin (k + 2) => j.predAbove l = m), (t.1 l : ℝ) := by
  have h : (degenMap j t).1 m =
      ∑ l ∈ Finset.univ.filter (fun l : Fin (k + 2) => j.predAbove l = m), t.1 l := by
    change (SimplexCategory.toTopMap (SimplexCategory.σ j) t).1 m = _
    simp only [SimplexCategory.toTopMap, SimplexCategory.σ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    convert rfl
  rw [h]; push_cast; rfl

lemma gFund_prism_zero (k : ℕ) (t : StdSimplex (k + 1)) :
    gFund k (prismTime (0 : Fin (k + 1)) t, degenMap (0 : Fin (k + 1)) t) =
      emSimplexMap (oneEMSimplex (k + 1)) t := by
  have ht_sum : ∑ l : Fin (k + 2), (t.1 l : ℝ) = 1 := by exact_mod_cast t.2
  have htime : (prismTime (0 : Fin (k + 1)) t : ℝ) = 1 - (t.1 (0 : Fin (k + 2)) : ℝ) := by
    change ∑ l ∈ Finset.univ.filter (fun l : Fin (k + 2) => (0 : Fin (k + 1)).1 < l.1), (t.1 l : ℝ) = _
    have hfilt : Finset.univ.filter (fun l : Fin (k + 2) => (0 : Fin (k + 1)).1 < l.1) =
        Finset.univ.erase (0 : Fin (k + 2)) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, Fin.val_zero]
      exact ⟨fun h => Fin.ne_of_val_ne (by simpa using h.ne'), fun h => Nat.pos_of_ne_zero (Fin.val_ne_of_ne h)⟩
    rw [hfilt, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin (k + 2))), ht_sum]
  have hd0 : ((degenMap (0 : Fin (k + 1)) t).1 (0 : Fin (k + 1)) : ℝ) =
      (t.1 (0 : Fin (k + 2)) : ℝ) + (t.1 (Fin.succ (0 : Fin (k + 1))) : ℝ) := by
    rw [degenMap_coord_val]
    have hfilt : Finset.univ.filter (fun l : Fin (k + 2) => (0 : Fin (k + 1)).predAbove l = (0 : Fin (k + 1))) =
        {(0 : Fin (k + 2)), Fin.succ (0 : Fin (k + 1))} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      refine Fin.cases ?_ (Fin.cases ?_ ?_) l
      · simp
      · simp [Fin.predAbove]
      · intro i
        have hne1 : i.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
        have hne2 : i.succ.succ ≠ Fin.succ (0 : Fin (k + 1)) := fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
        simp only [hne1, hne2, or_self, iff_false]
        have hlt : (0 : Fin (k + 1)).castSucc < i.succ.succ := Fin.lt_def.mpr (by simp)
        rw [Fin.predAbove_of_castSucc_lt _ _ hlt]
        exact Fin.succ_ne_zero i
    rw [hfilt, Finset.sum_pair (Fin.succ_ne_zero (0 : Fin (k + 1))).symm]
  have hge : (1 : ℝ) ≤ (prismTime (0 : Fin (k + 1)) t : ℝ) +
      ((degenMap (0 : Fin (k + 1)) t).1 (0 : Fin (k + 1)) : ℝ) := by
    rw [htime, hd0]; linarith [NNReal.coe_nonneg (t.1 (Fin.succ (0 : Fin (k + 1))))]
  change gFundFun k _ = _
  simp only [gFundFun, dif_pos hge]
  congr 1
  apply Subtype.ext; funext j
  apply NNReal.eq
  refine Fin.cases ?_ (Fin.cases ?_ ?_) j
  · simp only [fundPrismSimplex, Fin.cases_zero, NNReal.coe_mk, htime]; ring
  · simp only [fundPrismSimplex, Fin.cases_succ, Fin.cases_zero, NNReal.coe_mk, htime, hd0]; ring
  · intro i
    simp only [fundPrismSimplex, Fin.cases_succ]
    rw [degenMap_coord_val]
    have hfilt : Finset.univ.filter (fun l : Fin (k + 2) => (0 : Fin (k + 1)).predAbove l = i.succ) =
        {i.succ.succ} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine Fin.cases ?_ (Fin.cases ?_ ?_) l
      · simp [Fin.ext_iff]
      · simp [Fin.predAbove, Fin.ext_iff]
      · intro r
        have hlt : (0 : Fin (k + 1)).castSucc < r.succ.succ := Fin.lt_def.mpr (by simp)
        rw [Fin.predAbove_of_castSucc_lt _ _ hlt]
        simp [Fin.ext_iff]
    rw [hfilt, Finset.sum_singleton]

lemma gFund_prism_ne_zero (k : ℕ) (j : Fin (k + 1)) (hj : j ≠ 0) (t : StdSimplex (k + 1)) :
    gFund k (prismTime j t, degenMap j t) = emBasepoint (k + 1) := by
  apply gFundFun_eq_base_of_le
  have hjpos : 0 < j.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)
  have hd0 : ((degenMap j t).1 (0 : Fin (k + 1)) : ℝ) = (t.1 (0 : Fin (k + 2)) : ℝ) := by
    rw [degenMap_coord_val]
    have hfilt : Finset.univ.filter (fun l : Fin (k + 2) => j.predAbove l = (0 : Fin (k + 1))) =
        {(0 : Fin (k + 2))} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hl
        by_cases hle : l ≤ j.castSucc
        · rw [Fin.predAbove_of_le_castSucc j l hle] at hl
          exact Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val hl)
        · rw [Fin.predAbove_of_castSucc_lt j l (lt_of_not_ge hle)] at hl
          have h1 : j.1 < l.1 := lt_of_not_ge (by simpa [Fin.le_def] using hle)
          have h2 : l.1 - 1 = 0 := by simpa [Fin.coe_pred] using congrArg Fin.val hl
          omega
      · rintro rfl
        rw [Fin.predAbove_of_le_castSucc j (0 : Fin (k + 2)) (Fin.zero_le _)]
        exact Fin.ext rfl
    rw [hfilt, Finset.sum_singleton]
  change (∑ l ∈ Finset.univ.filter (fun l : Fin (k + 2) => j.1 < l.1), (t.1 l : ℝ)) +
    ((degenMap j t).1 (0 : Fin (k + 1)) : ℝ) ≤ 1
  rw [hd0]
  let S := Finset.univ.filter (fun l : Fin (k + 2) => j.1 < l.1)
  have h0_not_mem : (0 : Fin (k + 2)) ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero]; omega
  have hle : (∑ l ∈ insert (0 : Fin (k + 2)) S, (t.1 l : ℝ)) ≤ ∑ l : Fin (k + 2), (t.1 l : ℝ) :=
    Finset.sum_le_univ_sum_of_nonneg fun l => NNReal.coe_nonneg (t.1 l)
  rw [Finset.sum_insert h0_not_mem] at hle
  have ht_sum : ∑ l : Fin (k + 2), (t.1 l : ℝ) = 1 := by exact_mod_cast t.2
  linarith

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.Htpy.FundPrism
