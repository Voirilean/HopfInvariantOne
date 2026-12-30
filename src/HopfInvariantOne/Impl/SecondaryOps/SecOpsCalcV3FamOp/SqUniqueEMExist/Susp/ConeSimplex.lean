import Mathlib.Topology.Compactness.Compact
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-!
# Cone-simplex maps and quotient-product continuity for `M10M_SQFAM_SQ_UNIQUE_EM_SUSP`

Provides:
* `suspHom`: extending a simplex morphism `[m] ⟶ [k]` to `[m + 1] ⟶ [k + 1]` fixing the apex;
* `coneMap`: the continuous cone map `Δ^m × I → Δ^{m+1}` and its naturality, boundary values,
  and quotient-map property;
* `continuous_of_quot_prod_id`: Whitehead's continuity lemma for `Quot r × I → Y`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp

open CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology

/-- Coercion `unitInterval → NNReal`. -/
def sNN (s : unitInterval) : NNReal := ⟨s.1, s.2.1⟩

/-- Coercion `s ↦ 1 - s` as an `NNReal`. -/
def oneSubSNN (s : unitInterval) : NNReal := ⟨1 - s.1, sub_nonneg.mpr s.2.2⟩

lemma continuous_sNN : Continuous sNN :=
  Continuous.subtype_mk continuous_subtype_val _

lemma continuous_oneSubSNN : Continuous oneSubSNN :=
  Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _

lemma oneSubSNN_add_sNN (s : unitInterval) : oneSubSNN s + sNN s = 1 := by
  apply NNReal.eq
  change (1 - (s : ℝ)) + (s : ℝ) = 1
  ring

@[simp] lemma sNN_zero : sNN 0 = 0 := by apply NNReal.eq; rfl
@[simp] lemma sNN_one : sNN 1 = 1 := by apply NNReal.eq; rfl
@[simp] lemma oneSubSNN_zero : oneSubSNN 0 = 1 := by apply NNReal.eq; norm_num [oneSubSNN]
@[simp] lemma oneSubSNN_one : oneSubSNN 1 = 0 := by apply NNReal.eq; norm_num [oneSubSNN]

lemma toTopMap_apply {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (t : StdSimplex m) (j : Fin (n + 1)) :
    (SimplexCategory.toTop.map f t).1 j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => f.toOrderHom i = j), t.1 i := by
  change (SimplexCategory.toTopMap f t).1 j = _
  simp [SimplexCategory.toTopMap, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  convert rfl

/-- Extend a morphism `α : [m] ⟶ [k]` to `[m + 1] ⟶ [k + 1]` by sending `m + 1 ↦ k + 1`. -/
def suspHom {m k : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk k) :
    SimplexCategory.mk (m + 1) ⟶ SimplexCategory.mk (k + 1) :=
  SimplexCategory.mkHom
    ⟨fun i : Fin (m + 2) =>
      if h : i.1 < m + 1 then (α.toOrderHom ⟨i.1, h⟩).castSucc else Fin.last (k + 1),
     by
      intro i j hij
      change (if h : i.1 < m + 1 then (α.toOrderHom ⟨i.1, h⟩).castSucc else Fin.last (k + 1)).1 ≤
        (if h : j.1 < m + 1 then (α.toOrderHom ⟨j.1, h⟩).castSucc else Fin.last (k + 1)).1
      by_cases hi : i.1 < m + 1 <;> by_cases hj : j.1 < m + 1 <;> simp only [hi, hj, ↓reduceDIte]
      · exact α.toOrderHom.monotone (show (⟨i.1, hi⟩ : Fin (m + 1)) ≤ ⟨j.1, hj⟩ from hij)
      · exact Nat.le_of_lt (α.toOrderHom ⟨i.1, hi⟩).isLt
      · exfalso; exact hi (lt_of_le_of_lt hij hj)
      · exact le_refl _⟩

lemma suspHom_castSucc {m k : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk k)
    (i : Fin (m + 1)) :
    (suspHom α).toOrderHom i.castSucc = (α.toOrderHom i).castSucc := by
  simp [suspHom, i.isLt]

lemma suspHom_last {m k : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk k) :
    (suspHom α).toOrderHom (Fin.last (m + 1)) = Fin.last (k + 1) := by
  simp [suspHom]

/-- The constant morphism `[0] ⟶ [m]` picking out the last vertex `m`. -/
def constLastHom (m : ℕ) : SimplexCategory.mk 0 ⟶ SimplexCategory.mk m :=
  SimplexCategory.mkHom ⟨fun _ => Fin.last m, fun _ _ _ => le_refl _⟩

/-- The unique point of the 0-simplex `Δ^0`. -/
noncomputable def stdSimplexZeroPt : StdSimplex 0 :=
  ⟨fun _ : Fin 1 => 1, by change ∑ _ : Fin 1, (1 : NNReal) = 1; simp⟩

/-- The 0-th vertex of `Δ^m`. -/
noncomputable def stdSimplexVertex0 (m : ℕ) : StdSimplex m :=
  ⟨fun i : Fin (m + 1) => if i = 0 then 1 else 0, by
    change ∑ i : Fin (m + 1), (if i = 0 then (1 : NNReal) else 0) = 1
    simp⟩

/-- The topological `m`-simplex `StdSimplex m` is compact. -/
instance compactSpace_stdSimplex (m : ℕ) : CompactSpace (StdSimplex m) := by
  let S : Set (Fin (m + 1) → NNReal) := { f | ∑ i : Fin (m + 1), f i = 1 }
  have hclosed : IsClosed S :=
    isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
  have hsub : S ⊆ Set.pi Set.univ (fun _ : Fin (m + 1) => Set.Icc (0 : NNReal) 1) := by
    intro f hf i _
    refine ⟨zero_le _, ?_⟩
    calc f i ≤ ∑ j : Fin (m + 1), f j :=
          Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i)
      _ = 1 := hf
  have hcomp : IsCompact S :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset hclosed hsub
  exact isCompact_iff_compactSpace.mp hcomp

/-- The continuous cone map `Δ^m × [0, 1] → Δ^{m+1}` sending `(t, s)` to
`((1 - s) t_0, ..., (1 - s) t_m, s)`. -/
noncomputable def coneMap (m : ℕ) : C(StdSimplex m × unitInterval, StdSimplex (m + 1)) where
  toFun p :=
    ⟨fun j : Fin (m + 2) =>
      if h : j.1 < m + 1 then oneSubSNN p.2 * p.1.1 ⟨j.1, h⟩ else sNN p.2,
     by
      change ∑ j : Fin (m + 2),
          (if h : j.1 < m + 1 then oneSubSNN p.2 * p.1.1 ⟨j.1, h⟩ else sNN p.2) = 1
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin (m + 1),
          (if h : (i.castSucc : Fin (m + 2)).1 < m + 1
            then oneSubSNN p.2 * p.1.1 ⟨i.castSucc.1, h⟩ else sNN p.2) =
          oneSubSNN p.2 * p.1.1 i := fun i => by
        simp [i.isLt]
      simp_rw [hcast]
      have hlast : (if h : (Fin.last (m + 1)).1 < m + 1
            then oneSubSNN p.2 * p.1.1 ⟨(Fin.last (m + 1)).1, h⟩ else sNN p.2) =
          sNN p.2 := by simp
      have hp1 : ∑ i : Fin (m + 1), p.1.1 i = 1 := p.1.2
      rw [hlast, ← Finset.mul_sum, hp1, mul_one, oneSubSNN_add_sNN]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    by_cases hj : j.1 < m + 1
    · simp only [hj, ↓reduceDIte]
      exact (continuous_oneSubSNN.comp continuous_snd).mul
        ((continuous_apply (⟨j.1, hj⟩ : Fin (m + 1))).comp (continuous_subtype_val.comp continuous_fst))
    · simp only [hj, ↓reduceDIte]
      exact continuous_sNN.comp continuous_snd

lemma coneMap_apply_castSucc (m : ℕ) (t : StdSimplex m) (s : unitInterval) (i : Fin (m + 1)) :
    (coneMap m (t, s)).1 i.castSucc = oneSubSNN s * t.1 i := by
  simp [coneMap, i.isLt]

lemma coneMap_apply_last (m : ℕ) (t : StdSimplex m) (s : unitInterval) :
    (coneMap m (t, s)).1 (Fin.last (m + 1)) = sNN s := by
  simp [coneMap]

lemma coneMap_natural {m k : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk k)
    (t : StdSimplex m) (s : unitInterval) :
    coneMap k (SimplexCategory.toTop.map α t, s) =
      SimplexCategory.toTop.map (suspHom α) (coneMap m (t, s)) := by
  apply Subtype.ext
  funext (j : Fin (k + 2))
  refine Fin.lastCases ?_ ?_ j
  · rw [coneMap_apply_last, toTopMap_apply]
    have hfilt : Finset.univ.filter
        (fun i : Fin (m + 2) => (suspHom α).toOrderHom i = Fin.last (k + 1)) =
        {Fin.last (m + 1)} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine Fin.lastCases (by simp only [iff_true]; exact suspHom_last α) (fun i' => ?_) i
      rw [suspHom_castSucc]
      constructor
      · intro h
        have hlt : (α.toOrderHom i').1 < k + 1 := (α.toOrderHom i').isLt
        have hv := congrArg Fin.val h
        simp [Fin.val_last] at hv; omega
      · intro h
        have hlt : i'.1 < m + 1 := i'.isLt
        have hv := congrArg Fin.val h
        simp [Fin.val_last] at hv; omega
    rw [hfilt, Finset.sum_singleton, coneMap_apply_last]
  · intro j'
    rw [coneMap_apply_castSucc, toTopMap_apply, toTopMap_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ => i.castSucc) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [suspHom_castSucc, hi]
    · intro i₁ _ i₂ _ h
      exact Fin.castSucc_inj.mp h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine Fin.lastCases ?_ ?_ i hi
      · intro h
        rw [suspHom_last] at h
        have hv := congrArg Fin.val h
        simp at hv; omega
      · intro i' hi'
        refine ⟨i', ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [suspHom_castSucc] at hi'
        exact Fin.castSucc_inj.mp hi'
    · intro i _
      rw [coneMap_apply_castSucc]

lemma coneMap_zero (m : ℕ) (t : StdSimplex m) :
    coneMap m (t, 0) = SimplexCategory.toTop.map (SimplexCategory.δ (Fin.last (m + 1))) t := by
  apply Subtype.ext
  funext (j : Fin (m + 2))
  refine Fin.lastCases ?_ ?_ j
  · rw [coneMap_apply_last, sNN_zero, toTopMap_apply]
    have hfilt : Finset.univ.filter
        (fun i : Fin (m + 1) =>
          (SimplexCategory.δ (Fin.last (m + 1))).toOrderHom i = Fin.last (m + 1)) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
      intro h
      have hlt : i.1 < m + 1 := i.isLt
      have hv := congrArg Fin.val h
      simp [SimplexCategory.δ, Fin.succAbove, Fin.lt_def, Fin.val_last, hlt] at hv
      omega
    rw [hfilt, Finset.sum_empty]
  · intro j'
    rw [coneMap_apply_castSucc, oneSubSNN_zero, one_mul, toTopMap_apply]
    have hfilt : Finset.univ.filter
        (fun i : Fin (m + 1) =>
          (SimplexCategory.δ (Fin.last (m + 1))).toOrderHom i = j'.castSucc) = {j'} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hδ : (SimplexCategory.δ (Fin.last (m + 1))).toOrderHom i = i.castSucc := by
        ext; simp [SimplexCategory.δ, Fin.succAbove, Fin.lt_def, i.isLt]
      rw [hδ, Fin.castSucc_inj]
    rw [hfilt, Finset.sum_singleton]

lemma coneMap_one (m : ℕ) (t : StdSimplex m) :
    coneMap m (t, 1) = SimplexCategory.toTop.map (constLastHom (m + 1)) stdSimplexZeroPt := by
  apply Subtype.ext
  funext (j : Fin (m + 2))
  refine Fin.lastCases ?_ ?_ j
  · rw [coneMap_apply_last, sNN_one, toTopMap_apply]
    simp [constLastHom, stdSimplexZeroPt]
  · intro j'
    rw [coneMap_apply_castSucc, oneSubSNN_one, zero_mul, toTopMap_apply]
    have hfilt : Finset.univ.filter
        (fun i : Fin 1 => (constLastHom (m + 1)).toOrderHom i = j'.castSucc) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
      intro h
      have hv := congrArg Fin.val h
      simp [constLastHom] at hv; omega
    rw [hfilt, Finset.sum_empty]

lemma coneMap_surjective (m : ℕ) : Function.Surjective (coneMap m) := by
  intro u
  have hu2 : ∑ i : Fin (m + 2), u.1 i = 1 := u.2
  by_cases h1 : u.1 (Fin.last (m + 1)) = 1
  · refine ⟨(stdSimplexVertex0 m, 1), ?_⟩
    apply Subtype.ext; funext (j : Fin (m + 2))
    refine Fin.lastCases ?_ ?_ j
    · rw [coneMap_apply_last, sNN_one, h1]
    · intro j'
      rw [coneMap_apply_castSucc, oneSubSNN_one, zero_mul]
      have hsum : ∑ i : Fin (m + 1), u.1 i.castSucc = 0 := by
        have htot : (∑ i : Fin (m + 1), u.1 i.castSucc) + 1 = 0 + 1 := by
          calc (∑ i : Fin (m + 1), u.1 i.castSucc) + 1
              = ∑ i : Fin (m + 2), u.1 i := by
                symm; rw [Fin.sum_univ_castSucc, h1]
            _ = 0 + 1 := by rw [hu2, zero_add]
        exact add_right_cancel htot
      exact (Finset.sum_eq_zero_iff.mp hsum j' (Finset.mem_univ _)).symm
  · have hle : u.1 (Fin.last (m + 1)) ≤ 1 := by
      calc u.1 (Fin.last (m + 1)) ≤ ∑ i : Fin (m + 2), u.1 i :=
            Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ _)
        _ = 1 := hu2
    let s : unitInterval := ⟨(u.1 (Fin.last (m + 1)) : ℝ), NNReal.coe_nonneg _, hle⟩
    have hne0 : oneSubSNN s ≠ 0 := by
      intro h0
      have h0R : (1 : ℝ) - (u.1 (Fin.last (m + 1)) : ℝ) = 0 := congrArg NNReal.toReal h0
      have h1R : (u.1 (Fin.last (m + 1)) : ℝ) = 1 := by linarith
      exact h1 (NNReal.eq h1R)
    let t : StdSimplex m :=
      ⟨fun i : Fin (m + 1) => u.1 i.castSucc / oneSubSNN s,
       by
        change ∑ i : Fin (m + 1), u.1 i.castSucc / oneSubSNN s = 1
        rw [← Finset.sum_div]
        have hsum : ∑ i : Fin (m + 1), u.1 i.castSucc = oneSubSNN s := by
          apply NNReal.eq
          have htotR := congrArg NNReal.toReal hu2
          rw [Fin.sum_univ_castSucc] at htotR
          push_cast at htotR ⊢
          change ∑ i : Fin (m + 1), (u.1 i.castSucc : ℝ) = 1 - (u.1 (Fin.last (m + 1)) : ℝ)
          linarith
        rw [hsum, div_self hne0]⟩
    refine ⟨(t, s), ?_⟩
    apply Subtype.ext; funext (j : Fin (m + 2))
    refine Fin.lastCases ?_ ?_ j
    · rw [coneMap_apply_last]; apply NNReal.eq; rfl
    · intro j'
      rw [coneMap_apply_castSucc]
      exact mul_div_cancel₀ _ hne0

lemma coneMap_isQuotientMap (m : ℕ) : Topology.IsQuotientMap (coneMap m) :=
  (coneMap m).continuous.isClosedMap.isQuotientMap (coneMap m).continuous (coneMap_surjective m)

/-- Whitehead's lemma: if `f : Quot r × unitInterval → Y` becomes continuous after precomposing
with `Quot.mk r × id`, then `f` is continuous. -/
lemma continuous_of_quot_prod_id {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    {r : E → E → Prop} (f : Quot r × unitInterval → Y)
    (hf : Continuous (fun p : E × unitInterval => f (Quot.mk r p.1, p.2))) :
    Continuous f := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨x, s⟩ hxs
  obtain ⟨e, rfl⟩ := Quot.exists_rep x
  have hcont_s : Continuous (fun t : unitInterval => f (Quot.mk r e, t)) :=
    hf.comp (continuous_const.prod_mk continuous_id)
  obtain ⟨K, hK_comp, hK_int, hK_sub⟩ := exists_compact_subset (hU.preimage hcont_s) hxs
  let W : Set (Quot r) := {x' | ∀ t ∈ K, f (x', t) ∈ U}
  have hW_open : IsOpen W := by
    rw [isOpen_coinduced]
    rw [isOpen_iff_forall_mem_open]
    intro e' he'
    have hprod_sub : ({e'} : Set E) ×ˢ K ⊆
        (fun p : E × unitInterval => f (Quot.mk r p.1, p.2)) ⁻¹' U := by
      rintro ⟨e'', t⟩ ⟨he'', ht⟩
      dsimp only at he'' ht
      rw [Set.mem_singleton_iff.mp he'']
      exact he' t ht
    obtain ⟨O, V, hO_open, _, he'_O, hK_V, hOV_sub⟩ :=
      generalized_tube_lemma isCompact_singleton hK_comp (hU.preimage hf) hprod_sub
    refine ⟨O, ?_, hO_open, he'_O rfl⟩
    intro e'' he'' t ht
    exact hOV_sub (Set.mk_mem_prod he'' (hK_V ht))
  refine ⟨W ×ˢ interior K, ?_, hW_open.prod isOpen_interior, ?_⟩
  · rintro ⟨x', t⟩ ⟨hx', ht⟩
    exact hx' t (interior_subset ht)
  · exact ⟨fun t ht => hK_sub ht, hK_int⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Susp
