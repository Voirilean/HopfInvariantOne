import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.DisjointUnion
import Mathlib.Topology.Order.Lattice

/-!
# Boundary, Minimum Coordinate, Radial Retraction, and Inner Simplices of `StdSimplex d`

Defines:
1. `bdrySimplex d = {t : StdSimplex d | ∃ i, t.1 i = 0}` and `minCoord t = min_i t.1 i`.
2. `radialRetract d t ht` projecting `StdSimplex d \ {barycenter d}` radially onto `bdrySimplex d`,
   and the collar strong deformation retraction on `simplexCollar d c = {t | minCoord t ≤ c}`.
3. The affine homeomorphism `innerSimplexHomeomorph d c hc : StdSimplex d ≃ₜ innerSimplex d c`
   identifying `innerSimplex d c = {t | c ≤ minCoord t}` with `StdSimplex d`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.Excision (barycenter)
open scoped Classical

/-- The boundary `∂Δ^d` of `StdSimplex d`: points with at least one zero coordinate. -/
def bdrySimplex (d : ℕ) : Set (StdSimplex d) :=
  {t | ∃ i : Fin (d + 1), t.1 i = 0}

/-- Minimum barycentric coordinate `min_i t.1 i` of a point `t : StdSimplex d`. -/
noncomputable def minCoord {d : ℕ} (t : StdSimplex d) : NNReal :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (d + 1) => t.1 i)

lemma minCoord_le {d : ℕ} (t : StdSimplex d) (i : Fin (d + 1)) :
    minCoord t ≤ t.1 i :=
  Finset.inf'_le (f := fun j : Fin (d + 1) => t.1 j) (Finset.mem_univ i)

lemma le_minCoord_iff {d : ℕ} (t : StdSimplex d) (c : NNReal) :
    c ≤ minCoord t ↔ ∀ i : Fin (d + 1), c ≤ t.1 i := by
  simp only [minCoord, Finset.le_inf'_iff, Finset.mem_univ, forall_true_left]

lemma exists_eq_minCoord {d : ℕ} (t : StdSimplex d) :
    ∃ i : Fin (d + 1), t.1 i = minCoord t := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin (d + 1) => t.1 j)
  exact ⟨i, hi.symm⟩

lemma minCoord_eq_zero_iff {d : ℕ} (t : StdSimplex d) :
    minCoord t = 0 ↔ t ∈ bdrySimplex d := by
  constructor
  · intro h0
    obtain ⟨i, hi⟩ := exists_eq_minCoord t
    exact ⟨i, hi.trans h0⟩
  · rintro ⟨i, hi⟩
    exact le_antisymm (hi ▸ minCoord_le t i) (zero_le _)

lemma continuous_minCoord (d : ℕ) : Continuous (minCoord (d := d)) := by
  have hfin : ∀ (S : Finset (Fin (d + 1))) (hS : S.Nonempty),
      Continuous (fun t : StdSimplex d => S.inf' hS (fun i => t.1 i)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro hS; exact absurd hS Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro hS
      by_cases hs : s.Nonempty
      · have heq : (fun t : StdSimplex d => (insert a s).inf' hS (fun i => t.1 i)) =
            fun t => min (t.1 a) (s.inf' hs (fun i => t.1 i)) := by
          funext t; exact Finset.inf'_insert hs _
        rw [heq]
        exact ((continuous_apply a).comp continuous_subtype_val).min (ih hs)
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        have heq : (fun t : StdSimplex d =>
            (insert a (∅ : Finset (Fin (d + 1)))).inf' hS (fun i => t.1 i)) =
            fun t => t.1 a := by
          funext t; exact Finset.inf'_singleton (f := fun i => t.1 i)
        rw [heq]
        exact (continuous_apply a).comp continuous_subtype_val
  exact hfin Finset.univ Finset.univ_nonempty

lemma mul_minCoord_le_one {d : ℕ} (t : StdSimplex d) :
    ((d + 1 : ℕ) : NNReal) * minCoord t ≤ 1 := by
  calc ((d + 1 : ℕ) : NNReal) * minCoord t
      = ∑ _ : Fin (d + 1), minCoord t := by simp
    _ ≤ ∑ i : Fin (d + 1), t.1 i := Finset.sum_le_sum (fun i _ => minCoord_le t i)
    _ = 1 := t.2

lemma mul_minCoord_lt_one_iff {d : ℕ} (t : StdSimplex d) :
    ((d + 1 : ℕ) : NNReal) * minCoord t < 1 ↔ t ≠ barycenter d := by
  constructor
  · intro hlt heq
    subst heq
    have hm : minCoord (barycenter d) = ((d + 1 : ℕ) : NNReal)⁻¹ := by
      obtain ⟨i, hi⟩ := exists_eq_minCoord (barycenter d)
      exact hi.symm
    rw [hm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))] at hlt
    exact lt_irrefl 1 hlt
  · intro hne
    refine lt_of_le_of_ne (mul_minCoord_le_one t) (fun heq => hne ?_)
    have hsum_eq : ∑ i : Fin (d + 1), minCoord t = ∑ i : Fin (d + 1), t.1 i := by
      rw [show (∑ i : Fin (d + 1), t.1 i) = 1 from t.2]
      simpa using heq
    have hall : ∀ i : Fin (d + 1), t.1 i = minCoord t := by
      intro i
      by_contra hne_i
      have hlt_i : minCoord t < t.1 i := lt_of_le_of_ne (minCoord_le t i) (Ne.symm hne_i)
      have hlt_sum : ∑ j : Fin (d + 1), minCoord t < ∑ j : Fin (d + 1), t.1 j :=
        Finset.sum_lt_sum (fun j _ => minCoord_le t j) ⟨i, Finset.mem_univ i, hlt_i⟩
      exact ne_of_lt hlt_sum hsum_eq
    have hm : minCoord t = ((d + 1 : ℕ) : NNReal)⁻¹ := by
      have hne0 : ((d + 1 : ℕ) : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      exact (eq_inv_of_mul_eq_one_right heq)
    apply Subtype.ext; funext i
    rw [hall i, hm]
    rfl

/-! ### Radial retraction of `StdSimplex d \ {barycenter d}` onto `bdrySimplex d` -/

/-- Radial projection from `barycenter d` onto `bdrySimplex d` for `t ≠ barycenter d`. -/
noncomputable def radialRetract {d : ℕ} (t : StdSimplex d) (ht : t ≠ barycenter d) :
    StdSimplex d :=
  ⟨fun i => (t.1 i - minCoord t) / (1 - ((d + 1 : ℕ) : NNReal) * minCoord t), by
    have hlt : ((d + 1 : ℕ) : NNReal) * minCoord t < 1 := (mul_minCoord_lt_one_iff t).mpr ht
    have hpos : (0 : NNReal) < 1 - ((d + 1 : ℕ) : NNReal) * minCoord t := tsub_pos_of_lt hlt
    change ∑ i : Fin (d + 1), (t.1 i - minCoord t) / (1 - ((d + 1 : ℕ) : NNReal) * minCoord t) = 1
    rw [← Finset.sum_div]
    have hnum : ∑ i : Fin (d + 1), (t.1 i - minCoord t) =
        1 - ((d + 1 : ℕ) : NNReal) * minCoord t := by
      apply NNReal.eq
      rw [NNReal.coe_sub (le_of_lt hlt)]
      push_cast
      have hsub : ∀ i : Fin (d + 1), ((t.1 i - minCoord t : NNReal) : ℝ) =
          (t.1 i : ℝ) - (minCoord t : ℝ) := fun i => NNReal.coe_sub (minCoord_le t i)
      simp_rw [hsub, Finset.sum_sub_distrib]
      have htot : (∑ i : Fin (d + 1), (t.1 i : ℝ)) = 1 := by
        exact_mod_cast t.2
      rw [htot]
      simp [Nat.cast_add]
    rw [hnum, div_self (ne_of_gt hpos)]⟩

lemma radialRetract_mem_bdry {d : ℕ} (t : StdSimplex d) (ht : t ≠ barycenter d) :
    radialRetract t ht ∈ bdrySimplex d := by
  obtain ⟨i, hi⟩ := exists_eq_minCoord t
  refine ⟨i, ?_⟩
  change (t.1 i - minCoord t) / _ = 0
  rw [hi, tsub_self, zero_div]

lemma radialRetract_eq_self {d : ℕ} (t : StdSimplex d) (ht : t ∈ bdrySimplex d)
    (hne : t ≠ barycenter d) : radialRetract t hne = t := by
  have hm0 : minCoord t = 0 := (minCoord_eq_zero_iff t).mpr ht
  apply Subtype.ext; funext i
  change (t.1 i - minCoord t) / (1 - ((d + 1 : ℕ) : NNReal) * minCoord t) = t.1 i
  simp [hm0]

/-- Outer collar `{t : StdSimplex d | minCoord t ≤ c}` of width `c`. -/
def simplexCollar (d : ℕ) (c : NNReal) : Set (StdSimplex d) :=
  {t | minCoord t ≤ c}

/-- Inner simplex `{t : StdSimplex d | c ≤ minCoord t}` at margin `c`. -/
def innerSimplex (d : ℕ) (c : NNReal) : Set (StdSimplex d) :=
  {t | c ≤ minCoord t}

lemma ne_barycenter_of_mem_collar {d : ℕ} {c : NNReal}
    (hc : ((d + 1 : ℕ) : NNReal) * c < 1) {t : StdSimplex d} (ht : t ∈ simplexCollar d c) :
    t ≠ barycenter d := by
  rw [← mul_minCoord_lt_one_iff]
  exact lt_of_le_of_lt (mul_le_mul_left' ht _) hc

/-- Continuous radial retraction `simplexCollar d c → StdSimplex d` landing in `bdrySimplex d`. -/
noncomputable def collarRetractMap (d : ℕ) (c : NNReal) (hc : ((d + 1 : ℕ) : NNReal) * c < 1) :
    C(simplexCollar d c, StdSimplex d) where
  toFun t := radialRetract t.1 (ne_barycenter_of_mem_collar hc t.2)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hnum : Continuous (fun t : simplexCollar d c => t.1.1 i - minCoord t.1) :=
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)).sub
        ((continuous_minCoord d).comp continuous_subtype_val)
    have hden : Continuous (fun t : simplexCollar d c =>
        1 - ((d + 1 : ℕ) : NNReal) * minCoord t.1) :=
      continuous_const.sub (continuous_const.mul ((continuous_minCoord d).comp continuous_subtype_val))
    refine hnum.div hden (fun t => ?_)
    have hlt : ((d + 1 : ℕ) : NNReal) * minCoord t.1 < 1 :=
      lt_of_le_of_lt (mul_le_mul_left' t.2 _) hc
    exact ne_of_gt (tsub_pos_of_lt hlt)

/-- Straight-line deformation retraction of `simplexCollar d c` onto `bdrySimplex d` inside
`simplexCollar d c` (fixing `bdrySimplex d` pointwise). -/
noncomputable def collarDefRetract (d : ℕ) (c : NNReal) (hc : ((d + 1 : ℕ) : NNReal) * c < 1) :
    C(unitInterval × simplexCollar d c, simplexCollar d c) where
  toFun p :=
    let s := p.1
    let t := p.2
    let r := collarRetractMap d c hc t
    let x : StdSimplex d := stdSimplexPath t.1 r s
    ⟨x, by
      change minCoord x ≤ c
      obtain ⟨i, hi⟩ := exists_eq_minCoord t.1
      have hri : r.1 i = 0 := by
        change (t.1.1 i - minCoord t.1) / _ = 0
        rw [hi, tsub_self, zero_div]
      calc minCoord x ≤ x.1 i := minCoord_le x i
        _ = Real.toNNReal (1 - (s : ℝ)) * t.1.1 i + Real.toNNReal (s : ℝ) * 0 := by
            change Real.toNNReal (1 - (s : ℝ)) * t.1.1 i + Real.toNNReal (s : ℝ) * r.1 i = _
            rw [hri]
        _ = Real.toNNReal (1 - (s : ℝ)) * minCoord t.1 := by rw [hi, mul_zero, add_zero]
        _ ≤ 1 * minCoord t.1 := by
            refine mul_le_mul_right' ?_ _
            rw [Real.toNNReal_le_iff_le_coe]
            have : (0 : ℝ) ≤ (s : ℝ) := s.2.1
            norm_num; linarith
        _ = minCoord t.1 := one_mul _
        _ ≤ c := t.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
    have hs1 : Continuous (fun p : unitInterval × simplexCollar d c => Real.toNNReal (1 - (p.1 : ℝ))) :=
      continuous_real_toNNReal.comp (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
    have hs2 : Continuous (fun p : unitInterval × simplexCollar d c => Real.toNNReal (p.1 : ℝ)) :=
      continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst)
    have ht : Continuous (fun p : unitInterval × simplexCollar d c => p.2.1.1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have hr : Continuous (fun p : unitInterval × simplexCollar d c => (collarRetractMap d c hc p.2).1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp ((collarRetractMap d c hc).continuous.comp continuous_snd))
    exact (hs1.mul ht).add (hs2.mul hr)

/-! ### Affine homeomorphism `StdSimplex d ≃ₜ innerSimplex d c` -/

/-- Forward affine scaling `StdSimplex d → innerSimplex d c`:
`t ↦ ((d + 1) * c) • barycenter d + (1 - (d + 1) * c) • t`. -/
noncomputable def innerSimplexMap (d : ℕ) (c : NNReal) (hc : ((d + 1 : ℕ) : NNReal) * c < 1) :
    C(StdSimplex d, innerSimplex d c) where
  toFun t :=
    ⟨⟨fun i => c + (1 - ((d + 1 : ℕ) : NNReal) * c) * t.1 i, by
      change ∑ i : Fin (d + 1), (c + (1 - ((d + 1 : ℕ) : NNReal) * c) * t.1 i) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have htot : ∑ i : Fin (d + 1), t.1 i = 1 := t.2
      rw [htot, mul_one]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact add_tsub_cancel_of_le (le_of_lt hc)⟩, by
      rw [innerSimplex, Set.mem_setOf_eq, le_minCoord_iff]
      intro i
      exact le_self_add⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
    exact continuous_const.add (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))

/-- Inverse affine scaling `innerSimplex d c → StdSimplex d`:
`t ↦ (t_i - c) / (1 - (d + 1) * c)`. -/
noncomputable def innerSimplexInv (d : ℕ) (c : NNReal) (hc : ((d + 1 : ℕ) : NNReal) * c < 1) :
    C(innerSimplex d c, StdSimplex d) where
  toFun t :=
    ⟨fun i => (t.1.1 i - c) / (1 - ((d + 1 : ℕ) : NNReal) * c), by
      have hpos : (0 : NNReal) < 1 - ((d + 1 : ℕ) : NNReal) * c := tsub_pos_of_lt hc
      change ∑ i : Fin (d + 1), (t.1.1 i - c) / (1 - ((d + 1 : ℕ) : NNReal) * c) = 1
      rw [← Finset.sum_div]
      have hnum : ∑ i : Fin (d + 1), (t.1.1 i - c) = 1 - ((d + 1 : ℕ) : NNReal) * c := by
        apply NNReal.eq
        rw [NNReal.coe_sub (le_of_lt hc)]
        push_cast
        have hsub : ∀ i : Fin (d + 1), ((t.1.1 i - c : NNReal) : ℝ) = (t.1.1 i : ℝ) - (c : ℝ) :=
          fun i => NNReal.coe_sub (le_trans t.2 (minCoord_le t.1 i))
        simp_rw [hsub, Finset.sum_sub_distrib]
        have htot : (∑ i : Fin (d + 1), (t.1.1 i : ℝ)) = 1 := by exact_mod_cast t.1.2
        rw [htot]
        simp [Nat.cast_add]
      rw [hnum, div_self (ne_of_gt hpos)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)).sub
      continuous_const).div_const _

/-- Affine homeomorphism `StdSimplex d ≃ₜ innerSimplex d c`. -/
noncomputable def innerSimplexHomeomorph (d : ℕ) (c : NNReal)
    (hc : ((d + 1 : ℕ) : NNReal) * c < 1) : StdSimplex d ≃ₜ innerSimplex d c where
  toFun := innerSimplexMap d c hc
  invFun := innerSimplexInv d c hc
  left_inv t := by
    have hpos : (1 : NNReal) - ((d + 1 : ℕ) : NNReal) * c ≠ 0 := ne_of_gt (tsub_pos_of_lt hc)
    apply Subtype.ext; funext i
    change (c + (1 - ((d + 1 : ℕ) : NNReal) * c) * t.1 i - c) /
      (1 - ((d + 1 : ℕ) : NNReal) * c) = t.1 i
    rw [add_tsub_cancel_left, mul_div_cancel_left₀ _ hpos]
  right_inv t := by
    have hpos : (1 : NNReal) - ((d + 1 : ℕ) : NNReal) * c ≠ 0 := ne_of_gt (tsub_pos_of_lt hc)
    apply Subtype.ext; apply Subtype.ext; funext i
    change c + (1 - ((d + 1 : ℕ) : NNReal) * c) *
      ((t.1.1 i - c) / (1 - ((d + 1 : ℕ) : NNReal) * c)) = t.1.1 i
    rw [mul_div_cancel₀ _ hpos, add_tsub_cancel_of_le (le_trans t.2 (minCoord_le t.1 i))]
  continuous_toFun := (innerSimplexMap d c hc).continuous
  continuous_invFun := (innerSimplexInv d c hc).continuous

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique
