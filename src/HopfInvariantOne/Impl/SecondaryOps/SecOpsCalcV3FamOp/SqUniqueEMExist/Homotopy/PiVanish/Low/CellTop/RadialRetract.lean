import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop.CellClosed

/-!
# Radial Puncture Homotopy and Quotient-Product Pasting

1. Constructs the radial deformation retraction `radMap` of `StdSimplex k \ {p.1}` onto `∂Δ^k`
   for any interior point `p : StdSimplexInt k`.
2. Proves the quotient-product continuity criterion (`continuous_prod_of_quotient`) on
   `unitInterval × Y` for `Y = { y : GeomReal S // y ∈ sk S k ∧ y ≠ charMap S x p }`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop

open CategoryTheory
open scoped BigOperators
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit

/-- Continuous finite supremum of continuous real-valued functions. -/
lemma continuous_finset_sup'_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => s.sup' hs (fun i => f i a)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons i t hi ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun a => (Finset.cons i t hi).sup' hs (fun j => f j a)) =
          (fun a => f i a ⊔ t.sup' ht (fun j => f j a)) := by
        funext a; exact Finset.sup'_cons ht _
      rw [heq]
      exact (hf i (Finset.mem_cons_self i t)).max
        (ih ht (fun j hj => hf j (Finset.mem_cons_of_mem hj)))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      have heq : (fun a => (Finset.cons i ∅ hi).sup' hs (fun j => f j a)) = f i := by
        funext a; simp
      rw [heq]
      exact hf i (Finset.mem_cons_self i ∅)

/-- Radial scaling denominator `μ(u) = max_i ((p_i - u_i) / p_i)` on `StdSimplex k`. -/
noncomputable def radMu {k : ℕ} (p : StdSimplexInt k) (u : StdSimplex k) : ℝ :=
  (Finset.univ : Finset (Fin (k + 1))).sup' Finset.univ_nonempty
    (fun i => ((p.1.1 i : ℝ) - (u.1 i : ℝ)) / (p.1.1 i : ℝ))

lemma continuous_radMu {k : ℕ} (p : StdSimplexInt k) : Continuous (radMu p) :=
  continuous_finset_sup'_real Finset.univ Finset.univ_nonempty _ fun i _ =>
    (continuous_const.sub (NNReal.continuous_coe.comp
      ((continuous_apply i).comp continuous_subtype_val))).div_const _

lemma radMu_le_one {k : ℕ} (p : StdSimplexInt k) (u : StdSimplex k) : radMu p u ≤ 1 := by
  refine Finset.sup'_le _ _ fun i _ => ?_
  have hp : (0 : ℝ) < (p.1.1 i : ℝ) := NNReal.coe_pos.mpr (p.2 i)
  have hu : (0 : ℝ) ≤ (u.1 i : ℝ) := NNReal.coe_nonneg _
  rw [div_le_one hp]
  linarith

lemma radMu_ge_coord {k : ℕ} (p : StdSimplexInt k) (u : StdSimplex k) (i : Fin (k + 1)) :
    ((p.1.1 i : ℝ) - (u.1 i : ℝ)) / (p.1.1 i : ℝ) ≤ radMu p u :=
  Finset.le_sup' (fun j => ((p.1.1 j : ℝ) - (u.1 j : ℝ)) / (p.1.1 j : ℝ)) (Finset.mem_univ i)

lemma radMu_pos {k : ℕ} (p : StdSimplexInt k) {u : StdSimplex k} (hup : u ≠ p.1) :
    0 < radMu p u := by
  have hex : ∃ i : Fin (k + 1), (u.1 i : ℝ) < (p.1.1 i : ℝ) := by
    by_contra h
    push_neg at h
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), p.1.1 i ≤ u.1 i :=
      fun i _ => NNReal.coe_le_coe.mp (h i)
    have hsum : ∑ i : Fin (k + 1), p.1.1 i = ∑ i : Fin (k + 1), u.1 i :=
      p.1.2.trans u.2.symm
    have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
    apply hup
    apply Subtype.ext; funext i
    exact (heq i (Finset.mem_univ i)).symm
  obtain ⟨i, hi⟩ := hex
  have hp : (0 : ℝ) < (p.1.1 i : ℝ) := NNReal.coe_pos.mpr (p.2 i)
  exact lt_of_lt_of_le (div_pos (sub_pos.mpr hi) hp) (radMu_ge_coord p u i)

lemma radMu_eq_one_of_zero {k : ℕ} (p : StdSimplexInt k) {u : StdSimplex k}
    (i₀ : Fin (k + 1)) (hi₀ : u.1 i₀ = 0) : radMu p u = 1 := by
  apply le_antisymm (radMu_le_one p u)
  have h1 := radMu_ge_coord p u i₀
  have hp : ((p.1.1 i₀ : ℝ)) ≠ 0 := ne_of_gt (NNReal.coe_pos.mpr (p.2 i₀))
  rw [hi₀, NNReal.coe_zero, sub_zero, div_self hp] at h1
  exact h1

/-- Interpolation factor `λ(s, u) = 1 - s + s / μ(u)` on `I × (Δ^k \ {p})`. -/
noncomputable def radLam {k : ℕ} (p : StdSimplexInt k)
    (su : unitInterval × { u : StdSimplex k // u ≠ p.1 }) : ℝ :=
  1 - (su.1 : ℝ) + (su.1 : ℝ) / radMu p su.2.1

lemma continuous_radLam {k : ℕ} (p : StdSimplexInt k) : Continuous (radLam p) := by
  unfold radLam
  have hs : Continuous (fun su : unitInterval × { u : StdSimplex k // u ≠ p.1 } => (su.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hmu : Continuous (fun su : unitInterval × { u : StdSimplex k // u ≠ p.1 } => radMu p su.2.1) :=
    (continuous_radMu p).comp (continuous_subtype_val.comp continuous_snd)
  exact (continuous_const.sub hs).add (hs.div hmu fun su => ne_of_gt (radMu_pos p su.2.2))

lemma radLam_nonneg {k : ℕ} (p : StdSimplexInt k)
    (su : unitInterval × { u : StdSimplex k // u ≠ p.1 }) : 0 ≤ radLam p su := by
  unfold radLam
  have hs0 : (0 : ℝ) ≤ (su.1 : ℝ) := su.1.2.1
  have hs1 : (su.1 : ℝ) ≤ 1 := su.1.2.2
  have hmu : 0 < radMu p su.2.1 := radMu_pos p su.2.2
  have hdiv : 0 ≤ (su.1 : ℝ) / radMu p su.2.1 := div_nonneg hs0 hmu.le
  linarith

lemma radLam_le_inv_mu {k : ℕ} (p : StdSimplexInt k)
    (su : unitInterval × { u : StdSimplex k // u ≠ p.1 }) :
    radLam p su ≤ 1 / radMu p su.2.1 := by
  unfold radLam
  have hs1 : (su.1 : ℝ) ≤ 1 := su.1.2.2
  have hmu_pos : 0 < radMu p su.2.1 := radMu_pos p su.2.2
  have hmu_le : radMu p su.2.1 ≤ 1 := radMu_le_one p su.2.1
  have hinv : 1 ≤ 1 / radMu p su.2.1 := (one_le_div hmu_pos).mpr hmu_le
  have h1 : (1 - (su.1 : ℝ)) * 1 ≤ (1 - (su.1 : ℝ)) * (1 / radMu p su.2.1) :=
    mul_le_mul_of_nonneg_left hinv (by linarith)
  have h2 : (su.1 : ℝ) / radMu p su.2.1 = (su.1 : ℝ) * (1 / radMu p su.2.1) := by ring
  linarith

/-- Real barycentric coordinate of the radial homotopy. -/
noncomputable def radCoord {k : ℕ} (p : StdSimplexInt k)
    (su : unitInterval × { u : StdSimplex k // u ≠ p.1 }) (i : Fin (k + 1)) : ℝ :=
  (p.1.1 i : ℝ) + radLam p su * ((su.2.1.1 i : ℝ) - (p.1.1 i : ℝ))

lemma radCoord_nonneg {k : ℕ} (p : StdSimplexInt k)
    (su : unitInterval × { u : StdSimplex k // u ≠ p.1 }) (i : Fin (k + 1)) :
    0 ≤ radCoord p su i := by
  unfold radCoord
  have hp : (0 : ℝ) < (p.1.1 i : ℝ) := NNReal.coe_pos.mpr (p.2 i)
  by_cases h : (su.2.1.1 i : ℝ) ≤ (p.1.1 i : ℝ)
  · have hmu_pos : 0 < radMu p su.2.1 := radMu_pos p su.2.2
    have hge := radMu_ge_coord p su.2.1 i
    have hdiff : (p.1.1 i : ℝ) - (su.2.1.1 i : ℝ) ≤ radMu p su.2.1 * (p.1.1 i : ℝ) :=
      (div_le_iff₀ hp).mp hge
    have hlam := radLam_le_inv_mu p su
    have hprod : radLam p su * ((p.1.1 i : ℝ) - (su.2.1.1 i : ℝ)) ≤
        (1 / radMu p su.2.1) * (radMu p su.2.1 * (p.1.1 i : ℝ)) :=
      mul_le_mul hlam hdiff (by linarith) (div_nonneg zero_le_one hmu_pos.le)
    have hsimp : (1 / radMu p su.2.1) * (radMu p su.2.1 * (p.1.1 i : ℝ)) = (p.1.1 i : ℝ) := by
      field_simp [ne_of_gt hmu_pos]
    linarith
  · push_neg at h
    have hlam := radLam_nonneg p su
    have hmul : 0 ≤ radLam p su * ((su.2.1.1 i : ℝ) - (p.1.1 i : ℝ)) :=
      mul_nonneg hlam (by linarith)
    linarith

lemma radCoord_sum {k : ℕ} (p : StdSimplexInt k)
    (su : unitInterval × { u : StdSimplex k // u ≠ p.1 }) :
    ∑ i : Fin (k + 1), radCoord p su i = 1 := by
  unfold radCoord
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hp : ∑ i : Fin (k + 1), (p.1.1 i : ℝ) = 1 := by
    exact_mod_cast p.1.2
  have hu : ∑ i : Fin (k + 1), (su.2.1.1 i : ℝ) = 1 := by
    exact_mod_cast su.2.1.2
  rw [hp, hu, sub_self, mul_zero, add_zero]

/-- Continuous radial puncture homotopy `I × (Δ^k \ {p}) → Δ^k`. -/
noncomputable def radMap {k : ℕ} (p : StdSimplexInt k) :
    C(unitInterval × { u : StdSimplex k // u ≠ p.1 }, StdSimplex k) where
  toFun su := ⟨fun i => ⟨radCoord p su i, radCoord_nonneg p su i⟩, by
    apply NNReal.coe_injective
    push_cast
    exact radCoord_sum p su⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Continuous.subtype_mk ?_ _
    unfold radCoord
    have hu : Continuous (fun su : unitInterval × { u : StdSimplex k // u ≠ p.1 } =>
        (su.2.1.1 i : ℝ)) :=
      NNReal.continuous_coe.comp ((continuous_apply i).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
    exact continuous_const.add ((continuous_radLam p).mul (hu.sub continuous_const))

lemma radMap_zero {k : ℕ} (p : StdSimplexInt k) (u : { u : StdSimplex k // u ≠ p.1 }) :
    radMap p (0, u) = u.1 := by
  apply Subtype.ext; funext i; apply NNReal.coe_injective
  change radCoord p (0, u) i = (u.1.1 i : ℝ)
  unfold radCoord radLam
  change (p.1.1 i : ℝ) + (1 - 0 + 0 / radMu p u.1) * ((u.1.1 i : ℝ) - (p.1.1 i : ℝ)) = _
  ring

lemma radMap_of_zero_coord {k : ℕ} (p : StdSimplexInt k) (s : unitInterval)
    (u : { u : StdSimplex k // u ≠ p.1 }) (i₀ : Fin (k + 1)) (hi₀ : u.1.1 i₀ = 0) :
    radMap p (s, u) = u.1 := by
  apply Subtype.ext; funext i; apply NNReal.coe_injective
  change radCoord p (s, u) i = (u.1.1 i : ℝ)
  unfold radCoord radLam
  rw [radMu_eq_one_of_zero p i₀ hi₀]
  ring

lemma radMap_one_exists_zero {k : ℕ} (p : StdSimplexInt k)
    (u : { u : StdSimplex k // u ≠ p.1 }) :
    ∃ i₀ : Fin (k + 1), (radMap p (1, u)).1 i₀ = 0 := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Fin (k + 1) => ((p.1.1 i : ℝ) - (u.1.1 i : ℝ)) / (p.1.1 i : ℝ))
  refine ⟨i₀, NNReal.coe_injective ?_⟩
  change radCoord p (1, u) i₀ = 0
  unfold radCoord radLam
  have hmu_eq : radMu p u.1 = ((p.1.1 i₀ : ℝ) - (u.1.1 i₀ : ℝ)) / (p.1.1 i₀ : ℝ) := hi₀
  have hmu_pos : 0 < radMu p u.1 := radMu_pos p u.2
  have hp_pos : (0 : ℝ) < (p.1.1 i₀ : ℝ) := NNReal.coe_pos.mpr (p.2 i₀)
  have hdiff_ne : (p.1.1 i₀ : ℝ) - (u.1.1 i₀ : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hmu_eq
    linarith
  change (p.1.1 i₀ : ℝ) + (1 - 1 + 1 / radMu p u.1) * ((u.1.1 i₀ : ℝ) - (p.1.1 i₀ : ℝ)) = 0
  rw [hmu_eq]
  field_simp [ne_of_gt hp_pos, hdiff_ne]
  ring

/-- Whitehead's theorem for `unitInterval`: if `q : A → B` is a quotient map, then
`Prod.map id q : unitInterval × A → unitInterval × B` is a quotient map. -/
lemma isQuotientMap_id_prod_unitInterval {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {q : A → B} (hq : Topology.IsQuotientMap q) :
    Topology.IsQuotientMap (Prod.map (id : unitInterval → unitInterval) q) := by
  rw [Topology.isQuotientMap_iff]
  refine ⟨Function.Surjective.prodMap Function.surjective_id hq.surjective, fun U => ?_⟩
  constructor
  · intro hU
    exact hU.preimage (continuous_id.prodMap hq.continuous)
  · intro hpre
    rw [isOpen_iff_mem_nhds]
    rintro ⟨s₀, b₀⟩ hmem
    obtain ⟨a₀, rfl⟩ := hq.surjective b₀
    have hmem_pre : (s₀, a₀) ∈ Prod.map id q ⁻¹' U := hmem
    rcases isOpen_prod_iff.mp hpre s₀ a₀ hmem_pre with ⟨V, W₀, hV, _, hs₀V, ha₀W₀, hVW₀⟩
    obtain ⟨K', hK'_comp, hK'_int, hK'V⟩ := exists_compact_subset hV hs₀V
    have hK'_nhds : K' ∈ nhds s₀ := mem_interior_iff_mem_nhds.mp hK'_int
    let W : Set B := { b : B | ∀ s ∈ K', (s, b) ∈ U }
    have hW_open : IsOpen W := by
      rw [← hq.isOpen_preimage]
      rw [isOpen_iff_mem_nhds]
      intro a ha
      have hsub : K' ×ˢ ({a} : Set A) ⊆ Prod.map id q ⁻¹' U := by
        rintro ⟨s, a'⟩ ⟨hs, ha'⟩
        rw [Set.mem_singleton_iff] at ha'
        subst ha'
        exact ha s hs
      obtain ⟨U₁, U₂, _, hU₂, hK'U₁, haU₂, hU₁₂⟩ :=
        generalized_tube_lemma hK'_comp isCompact_singleton hpre hsub
      refine Filter.mem_of_superset (hU₂.mem_nhds (haU₂ (Set.mem_singleton a))) fun a' ha' => ?_
      intro s hs
      exact hU₁₂ (Set.mk_mem_prod (hK'U₁ hs) ha')
    have hb₀W : q a₀ ∈ W := fun s hs => hVW₀ (Set.mk_mem_prod (hK'V hs) ha₀W₀)
    rw [nhds_prod_eq]
    refine Filter.mem_of_superset (Filter.prod_mem_prod hK'_nhds (hW_open.mem_nhds hb₀W)) ?_
    rintro ⟨s, b⟩ ⟨hs, hb⟩
    exact hb s hs

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueEMExist.Homotopy.PiVanish.Low.CellTop
