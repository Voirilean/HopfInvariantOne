import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.SimpApprox.Polyhedron

/-!
# Barycentric Subdivision of Finite Abstract Simplicial Complexes

Defines the barycentric subdivision `sdComplex C` of a finite ordered abstract simplicial complex
`C`, its affine homeomorphism `sdEmb C : Polyhedron (sdComplex C) ≃ₜ Polyhedron C`, iterated
subdivisions `sdIter r C`, and compatibility with subcomplex inclusions.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.SimpApprox

open Classical
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit

/-- Barycentric subdivision `sd(C)` of a finite simplicial complex `C`. -/
noncomputable def sdComplex (C : FinSimpComplex) : FinSimpComplex where
  V := { s : Finset C.V // s.Nonempty ∧ C.isSimplex s }
  fintypeV := inferInstance
  linOrderV :=
    LinearOrder.lift' (Fintype.equivFin { s : Finset C.V // s.Nonempty ∧ C.isSimplex s })
      (Fintype.equivFin _).injective
  isSimplex τ := ∀ a ∈ τ, ∀ b ∈ τ, a.1 ⊆ b.1 ∨ b.1 ⊆ a.1
  isSimplex_mono hsub hτ a ha b hb := hτ a (hsub ha) b (hsub hb)

/-- Barycenter of a nonempty simplex `a` of `C` in `C.V → ℝ`. -/
noncomputable def sdVertexBary (C : FinSimpComplex) (a : (sdComplex C).V) (v : C.V) : ℝ :=
  if v ∈ a.1 then (1 : ℝ) / (a.1.card : ℝ) else 0

lemma sdVertexBary_nonneg (C : FinSimpComplex) (a : (sdComplex C).V) (v : C.V) :
    0 ≤ sdVertexBary C a v := by
  unfold sdVertexBary; split_ifs <;> positivity

lemma sdVertexBary_sum (C : FinSimpComplex) (a : (sdComplex C).V) :
    ∑ v : C.V, sdVertexBary C a v = 1 := by
  unfold sdVertexBary
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have hfilt : Finset.univ.filter (fun v : C.V => v ∈ a.1) = a.1 := by ext v; simp
  rw [hfilt, nsmul_eq_mul]
  have hpos : (a.1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr a.2.1).ne'
  field_simp [hpos]

/-- Affine embedding `Polyhedron (sdComplex C) → (C.V → ℝ)`. -/
noncomputable def sdEmbFun (C : FinSimpComplex) (b : Polyhedron (sdComplex C)) (v : C.V) : ℝ :=
  ∑ a : (sdComplex C).V, b.1 a * sdVertexBary C a v

private lemma chain_exists_max {α : Type*} (τ : Finset (Finset α)) (hne : τ.Nonempty)
    (hchain : ∀ a ∈ τ, ∀ b ∈ τ, a ⊆ b ∨ b ⊆ a) :
    ∃ m ∈ τ, ∀ a ∈ τ, a ⊆ m := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image τ Finset.card hne
  refine ⟨m, hm, fun a ha => ?_⟩
  rcases hchain a ha m hm with h | h
  · exact h
  · have heq : m = a := Finset.eq_of_subset_of_card_le h (hmax a ha)
    exact heq ▸ Finset.Subset.refl _

lemma sdEmbFun_mem (C : FinSimpComplex) (b : Polyhedron (sdComplex C)) :
    sdEmbFun C b ∈ Polyhedron C := by
  refine ⟨fun v => Finset.sum_nonneg fun a _ => mul_nonneg (b.2.1 a) (sdVertexBary_nonneg C a v),
    ?_, ?_⟩
  · unfold sdEmbFun
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sdVertexBary_sum, mul_one]
    exact b.2.2.1
  · let τ := polySupp b
    have hτ_ne : τ.Nonempty := polySupp_nonempty b
    have hτ_ch : ∀ a ∈ τ, ∀ a' ∈ τ, a.1 ⊆ a'.1 ∨ a'.1 ⊆ a.1 := polySupp_isSimplex b
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image τ (fun a => a.1.card) hτ_ne
    refine C.isSimplex_mono ?_ m.2.2
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sdEmbFun] at hv
    obtain ⟨a, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hv)
    have ha_pos : 0 < b.1 a := by
      have hge := b.2.1 a
      have hne0 : b.1 a ≠ 0 := left_ne_zero_of_mul hne
      exact lt_of_le_of_ne hge (Ne.symm hne0)
    have ha_mem : a ∈ τ := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_pos⟩
    have hv_a : v ∈ a.1 := by
      by_contra hnot
      exact hne (by simp [sdVertexBary, hnot])
    rcases hτ_ch a ha_mem m hm with hsub | hsub
    · exact hsub hv_a
    · have heq : m.1 = a.1 := Finset.eq_of_subset_of_card_le hsub (hmax a ha_mem)
      exact heq ▸ hv_a

/-- Continuous affine map `Polyhedron (sdComplex C) → Polyhedron C`. -/
noncomputable def sdEmbMap (C : FinSimpComplex) :
    C(Polyhedron (sdComplex C), Polyhedron C) where
  toFun b := ⟨sdEmbFun C b, sdEmbFun_mem C b⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun v => continuous_finset_sum _ fun a _ => ?_) _
    exact ((continuous_apply a).comp continuous_subtype_val).mul continuous_const

private lemma sdEmbFun_lt_of_mem_supp {C : FinSimpComplex} (b : Polyhedron (sdComplex C))
    {a : (sdComplex C).V} (ha : a ∈ polySupp b) {v u : C.V} (hv : v ∈ a.1) (hu : u ∉ a.1) :
    sdEmbFun C b u < sdEmbFun C b v := by
  have hsub : sdEmbFun C b v - sdEmbFun C b u =
      ∑ a' : (sdComplex C).V, b.1 a' * (sdVertexBary C a' v - sdVertexBary C a' u) := by
    unfold sdEmbFun; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a' _ => by ring
  suffices hpos : 0 < sdEmbFun C b v - sdEmbFun C b u by linarith
  rw [hsub]
  have hnonneg : ∀ a' : (sdComplex C).V,
      0 ≤ b.1 a' * (sdVertexBary C a' v - sdVertexBary C a' u) := by
    intro a'
    by_cases ha' : 0 < b.1 a'
    · have ha'_mem : a' ∈ polySupp b := Finset.mem_filter.mpr ⟨Finset.mem_univ a', ha'⟩
      refine mul_nonneg (b.2.1 a') ?_
      rcases polySupp_isSimplex b a ha a' ha'_mem with h1 | h2
      · have hv' : v ∈ a'.1 := h1 hv
        unfold sdVertexBary; rw [if_pos hv']
        have hpos : (0 : ℝ) ≤ 1 / (a'.1.card : ℝ) := by positivity
        split_ifs <;> linarith
      · have hu' : u ∉ a'.1 := fun h => hu (h2 h)
        unfold sdVertexBary; rw [if_neg hu']
        split_ifs
        · rw [sub_zero]; positivity
        · rw [sub_self]
    · have h0 : b.1 a' = 0 := le_antisymm (not_lt.mp ha') (b.2.1 a')
      rw [h0, zero_mul]
  have hterm : 0 < b.1 a * (sdVertexBary C a v - sdVertexBary C a u) := by
    have hba : 0 < b.1 a := (Finset.mem_filter.mp ha).2
    have hcard : (0 : ℝ) < (a.1.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr a.2.1)
    unfold sdVertexBary; rw [if_pos hv, if_neg hu, sub_zero]
    positivity
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun a' _ => hnonneg a') (Finset.mem_univ a))

private noncomputable def sdCoeff (C : FinSimpComplex) (x : C.V → ℝ)
    (a : (sdComplex C).V) : ℝ :=
  let c_min := a.1.inf' a.2.1 x
  let below := (Finset.univ.filter fun u : C.V => u ∉ a.1).image x
  let c_below := if h : below.Nonempty then below.max' h else 0
  if c_below < c_min then (c_min - c_below) * (a.1.card : ℝ) else 0

private lemma sdCoeff_eq_self (C : FinSimpComplex) (b : Polyhedron (sdComplex C))
    (a : (sdComplex C).V) :
    sdCoeff C (sdEmbFun C b) a = b.1 a := by
  set x := sdEmbFun C b
  let c_min := a.1.inf' a.2.1 x
  let below := (Finset.univ.filter fun u : C.V => u ∉ a.1).image x
  let c_below := if h : below.Nonempty then below.max' h else 0
  obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := Finset.exists_mem_eq_inf' a.2.1 x
  -- Helper: any `a' ∈ polySupp b` with `a' ≠ a` gives zero difference between `v₀` and `c_below`.
  have hlt_all : c_below < c_min → ∀ u, u ∉ a.1 → x u ≤ c_below := by
    intro _ u hu
    have hu_mem : x u ∈ below :=
      Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩
    have hne : below.Nonempty := ⟨x u, hu_mem⟩
    change x u ≤ if h : below.Nonempty then below.max' h else 0
    rw [dif_pos hne]; exact Finset.le_max' below _ hu_mem
  have hdiff_eq : c_below < c_min → c_min - c_below = b.1 a * (1 / (a.1.card : ℝ)) := by
    intro hlt
    have hv₀_le : ∀ w ∈ a.1, x v₀ ≤ x w := fun w hw => by
      rw [← hv₀_eq]; exact Finset.inf'_le x hw
    by_cases hne : below.Nonempty
    · obtain ⟨u₀, hu₀_filt, hu₀_eq⟩ := Finset.mem_image.mp (Finset.max'_mem below hne)
      have hu₀ : u₀ ∉ a.1 := (Finset.mem_filter.mp hu₀_filt).2
      have hcb : c_below = x u₀ := by
        change (if h : below.Nonempty then below.max' h else 0) = x u₀
        rw [dif_pos hne, hu₀_eq]
      have hsub : c_min - c_below =
          ∑ a' : (sdComplex C).V, b.1 a' * (sdVertexBary C a' v₀ - sdVertexBary C a' u₀) := by
        rw [show c_min = x v₀ from hv₀_eq, hcb]; unfold x sdEmbFun; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a' _ => by ring
      rw [hsub]
      have hzero : ∀ a' : (sdComplex C).V, a' ≠ a →
          b.1 a' * (sdVertexBary C a' v₀ - sdVertexBary C a' u₀) = 0 := by
        intro a' hne_a
        by_cases ha' : 0 < b.1 a'
        · have ha'_mem : a' ∈ polySupp b := Finset.mem_filter.mpr ⟨Finset.mem_univ a', ha'⟩
          suffices hiff : v₀ ∈ a'.1 ↔ u₀ ∈ a'.1 by
            unfold sdVertexBary; by_cases h : v₀ ∈ a'.1
            · rw [if_pos h, if_pos (hiff.mp h), sub_self, mul_zero]
            · rw [if_neg h, if_neg (mt hiff.mpr h), sub_self, mul_zero]
          constructor
          · intro hv₀'
            by_contra hu₀'
            by_cases hsub' : a'.1 ⊆ a.1
            · obtain ⟨w, hw_a, hw_not⟩ : ∃ w ∈ a.1, w ∉ a'.1 := by
                by_contra hall; push_neg at hall
                exact hne_a (Subtype.ext (Finset.Subset.antisymm hsub' hall))
              have := sdEmbFun_lt_of_mem_supp b ha'_mem hv₀' hw_not
              linarith [hv₀_le w hw_a]
            · obtain ⟨w, hw_a', hw_not⟩ := Finset.not_subset.mp hsub'
              have hw1 : x w ≤ c_below := hlt_all hlt w hw_not
              have hw2 : x u₀ < x w := sdEmbFun_lt_of_mem_supp b ha'_mem hw_a' hu₀'
              linarith
          · intro hu₀'
            by_contra hv₀'
            have h1 : x v₀ < x u₀ := sdEmbFun_lt_of_mem_supp b ha'_mem hu₀' hv₀'
            linarith
        · have h0 : b.1 a' = 0 := le_antisymm (not_lt.mp ha') (b.2.1 a')
          rw [h0, zero_mul]
      rw [Finset.sum_eq_single a (fun a' _ hne' => hzero a' hne') (fun h => (h (Finset.mem_univ a)).elim)]
      unfold sdVertexBary; rw [if_pos hv₀_mem, if_neg hu₀, sub_zero]
    · have hcb : c_below = 0 := by
        change (if h : below.Nonempty then below.max' h else 0) = 0; rw [dif_neg hne]
      have hall_a : ∀ w : C.V, w ∈ a.1 := fun w => by
        by_contra hw
        exact hne ⟨x w, Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩, rfl⟩⟩
      rw [hcb, sub_zero, show c_min = x v₀ from hv₀_eq]; unfold x sdEmbFun
      have hzero : ∀ a' : (sdComplex C).V, a' ≠ a → b.1 a' * sdVertexBary C a' v₀ = 0 := by
        intro a' hne_a
        by_cases ha' : 0 < b.1 a'
        · have ha'_mem : a' ∈ polySupp b := Finset.mem_filter.mpr ⟨Finset.mem_univ a', ha'⟩
          have hv₀_not : v₀ ∉ a'.1 := by
            intro hv₀'
            obtain ⟨w, hw_not⟩ : ∃ w : C.V, w ∉ a'.1 := by
              by_contra hall; push_neg at hall
              exact hne_a (Subtype.ext (by ext w; simp [hall w, hall_a w]))
            have := sdEmbFun_lt_of_mem_supp b ha'_mem hv₀' hw_not
            linarith [hv₀_le w (hall_a w)]
          unfold sdVertexBary; rw [if_neg hv₀_not, mul_zero]
        · have h0 : b.1 a' = 0 := le_antisymm (not_lt.mp ha') (b.2.1 a')
          rw [h0, zero_mul]
      rw [Finset.sum_eq_single a (fun a' _ hne' => hzero a' hne') (fun h => (h (Finset.mem_univ a)).elim)]
      unfold sdVertexBary; rw [if_pos hv₀_mem]
  have hcard_ne : (a.1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr a.2.1).ne'
  change (if c_below < c_min then (c_min - c_below) * (a.1.card : ℝ) else 0) = b.1 a
  by_cases hlt : c_below < c_min
  · rw [if_pos hlt, hdiff_eq hlt]; field_simp [hcard_ne]
  · rw [if_neg hlt]
    by_contra hne
    have hpos : 0 < b.1 a := lt_of_le_of_ne (b.2.1 a) hne
    have ha_mem : a ∈ polySupp b := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpos⟩
    apply hlt
    by_cases hne_b : below.Nonempty
    · obtain ⟨u₀, hu₀_filt, hu₀_eq⟩ := Finset.mem_image.mp (Finset.max'_mem below hne_b)
      have hu₀ : u₀ ∉ a.1 := (Finset.mem_filter.mp hu₀_filt).2
      have hcb : c_below = x u₀ := by
        change (if h : below.Nonempty then below.max' h else 0) = x u₀
        rw [dif_pos hne_b, hu₀_eq]
      rw [hcb, show c_min = x v₀ from hv₀_eq]; exact sdEmbFun_lt_of_mem_supp b ha_mem hv₀_mem hu₀
    · have hcb : c_below = 0 := by
        change (if h : below.Nonempty then below.max' h else 0) = 0; rw [dif_neg hne_b]
      rw [hcb, show c_min = x v₀ from hv₀_eq]
      unfold x sdEmbFun
      have hterm : 0 < b.1 a * sdVertexBary C a v₀ := by
        unfold sdVertexBary; rw [if_pos hv₀_mem]
        have : (0 : ℝ) < (a.1.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr a.2.1)
        positivity
      exact lt_of_lt_of_le hterm (Finset.single_le_sum
        (fun a' _ => mul_nonneg (b.2.1 a') (sdVertexBary_nonneg C a' v₀)) (Finset.mem_univ a))

lemma sdEmbMap_injective (C : FinSimpComplex) : Function.Injective (sdEmbMap C) := by
  intro b₁ b₂ h
  apply Subtype.ext; funext a
  have hx : sdEmbFun C b₁ = sdEmbFun C b₂ := congrArg Subtype.val h
  rw [← sdCoeff_eq_self C b₁ a, ← sdCoeff_eq_self C b₂ a, hx]

lemma sdEmbMap_surjective (C : FinSimpComplex) : Function.Surjective (sdEmbMap C) := by
  intro x
  let posVals : Finset ℝ := (polySupp x).image x.1
  have hpos_ne : posVals.Nonempty := (polySupp_nonempty x).image x.1
  have hm : posVals.card = posVals.card := rfl
  let c : Fin posVals.card ↪o ℝ := posVals.orderEmbOfFin hm
  let prev : Fin posVals.card → ℝ := fun i =>
    if h : i.1 = 0 then 0 else c ⟨i.1 - 1, by omega⟩
  have hprev_lt : ∀ i : Fin posVals.card, prev i < c i := fun i => by
    dsimp only [prev]
    split_ifs with h0
    · have hmem : c i ∈ posVals := Finset.orderEmbOfFin_mem posVals hm i
      rcases Finset.mem_image.mp hmem with ⟨v, hv, hveq⟩
      rw [← hveq]; exact (Finset.mem_filter.mp hv).2
    · exact c.strictMono (by exact Fin.mk_lt_mk.mpr (by omega))
  let super : Fin posVals.card → (sdComplex C).V := fun i =>
    ⟨Finset.univ.filter (fun v : C.V => c i ≤ x.1 v), by
      have hmem : c i ∈ posVals := Finset.orderEmbOfFin_mem posVals hm i
      rcases Finset.mem_image.mp hmem with ⟨v, hv, hveq⟩
      refine ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hveq.symm.le⟩⟩, C.isSimplex_mono ?_ (polySupp_isSimplex x)⟩
      intro u hu
      have hci_pos : 0 < c i := by rw [← hveq]; exact (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, lt_of_lt_of_le hci_pos (Finset.mem_filter.mp hu).2⟩⟩
  have hsuper_inj : Function.Injective super := by
    have haux : ∀ i₁ i₂, super i₁ = super i₂ → i₁ < i₂ → False := by
      intro i₁ i₂ heq hlt
      have hmem : c i₁ ∈ posVals := Finset.orderEmbOfFin_mem posVals hm i₁
      rcases Finset.mem_image.mp hmem with ⟨v, _, hveq⟩
      have hv1 : v ∈ (super i₁).1 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hveq.symm.le⟩
      rw [heq] at hv1
      have hv2 : c i₂ ≤ c i₁ := hveq ▸ (Finset.mem_filter.mp hv1).2
      linarith [c.strictMono hlt]
    intro i₁ i₂ heq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hlt
    · exact (haux i₁ i₂ heq hlt).elim
    · rfl
    · exact (haux i₂ i₁ heq.symm hlt).elim
  let bFun : (sdComplex C).V → ℝ := fun a =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin posVals.card => super i = a),
      (c i - prev i) * ((super i).1.card : ℝ)
  have htele : ∀ r : Fin posVals.card,
      ∑ i ∈ Finset.univ.filter (fun i : Fin posVals.card => i ≤ r), (c i - prev i) = c r := by
    intro r
    rcases r with ⟨k, hk⟩
    induction k with
    | zero =>
      have hfilt : Finset.univ.filter (fun i : Fin posVals.card => i ≤ ⟨0, hk⟩) = {⟨0, hk⟩} := by
        ext i; simp [Fin.le_iff_val_le_val, Fin.ext_iff]
      rw [hfilt, Finset.sum_singleton]; simp [prev]
    | succ k ih =>
      have hk' : k < posVals.card := by omega
      have hfilt : Finset.univ.filter (fun i : Fin posVals.card => i ≤ ⟨k + 1, hk⟩) =
          insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun i : Fin posVals.card => i ≤ ⟨k, hk'⟩)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_iff_val_le_val, Fin.ext_iff]
        omega
      have hnot : (⟨k + 1, hk⟩ : Fin posVals.card) ∉
          Finset.univ.filter (fun i : Fin posVals.card => i ≤ ⟨k, hk'⟩) := by
        simp [Fin.le_iff_val_le_val]
      rw [hfilt, Finset.sum_insert hnot, ih hk']
      have hpk : prev ⟨k + 1, hk⟩ = c ⟨k, hk'⟩ := by simp [prev]
      rw [hpk]; ring
  have heval : ∀ v : C.V, (∑ a : (sdComplex C).V, bFun a * sdVertexBary C a v) = x.1 v := by
    intro v
    have h1 : (∑ a : (sdComplex C).V, bFun a * sdVertexBary C a v) =
        ∑ i : Fin posVals.card, (c i - prev i) * ((super i).1.card : ℝ) *
          sdVertexBary C (super i) v := by
      unfold bFun
      simp_rw [Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (g := super) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [h1]
    have h2 : ∀ i : Fin posVals.card,
        (c i - prev i) * ((super i).1.card : ℝ) * sdVertexBary C (super i) v =
        if c i ≤ x.1 v then c i - prev i else 0 := by
      intro i
      unfold sdVertexBary
      have hmem_iff : v ∈ (super i).1 ↔ c i ≤ x.1 v := by
        simp [super]
      by_cases h : c i ≤ x.1 v
      · rw [if_pos (hmem_iff.mpr h), if_pos h]
        have hpos : ((super i).1.card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (super i).2.1).ne'
        field_simp [hpos]
      · rw [if_neg (mt hmem_iff.mp h), if_neg h, mul_zero]
    simp_rw [h2, ← Finset.sum_filter]
    by_cases hv : 0 < x.1 v
    · have hv_mem : x.1 v ∈ posVals :=
        Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩
      have hv_rng : x.1 v ∈ Set.range c := by rw [Finset.range_orderEmbOfFin]; exact hv_mem
      rcases hv_rng with ⟨r, hr⟩
      have hfilt : Finset.univ.filter (fun i : Fin posVals.card => c i ≤ x.1 v) =
          Finset.univ.filter (fun i : Fin posVals.card => i ≤ r) := by
        ext i; simp [← hr, c.le_iff_le]
      rw [hfilt, htele r, hr]
    · have hv0 : x.1 v = 0 := le_antisymm (not_lt.mp hv) (x.2.1 v)
      have hfilt : Finset.univ.filter (fun i : Fin posVals.card => c i ≤ x.1 v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hle
        have hmem : c i ∈ posVals := Finset.orderEmbOfFin_mem posVals hm i
        rcases Finset.mem_image.mp hmem with ⟨u, hu, hueq⟩
        have : 0 < c i := hueq ▸ (Finset.mem_filter.mp hu).2
        linarith
      rw [hfilt, Finset.sum_empty, hv0]
  have hb_mem : bFun ∈ Polyhedron (sdComplex C) := by
    refine ⟨fun a => Finset.sum_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hprev_lt i).le) (Nat.cast_nonneg _), ?_, ?_⟩
    · have hsum : (∑ a : (sdComplex C).V, bFun a) =
          ∑ v : C.V, ∑ a : (sdComplex C).V, bFun a * sdVertexBary C a v := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, sdVertexBary_sum, mul_one]
      rw [hsum]
      simp_rw [heval]
      exact x.2.2.1
    · intro a ha a' ha'
      have ha_pos : 0 < bFun a := (Finset.mem_filter.mp ha).2
      have ha'_pos : 0 < bFun a' := (Finset.mem_filter.mp ha').2
      obtain ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt ha_pos)
      obtain ⟨i', hi', _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt ha'_pos)
      rw [← (Finset.mem_filter.mp hi).2, ← (Finset.mem_filter.mp hi').2]
      rcases le_total i i' with hle | hle
      · right; intro v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
          le_trans (c.monotone hle) (Finset.mem_filter.mp hv).2⟩
      · left; intro v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
          le_trans (c.monotone hle) (Finset.mem_filter.mp hv).2⟩
  exact ⟨⟨bFun, hb_mem⟩, Subtype.ext (funext heval)⟩

/-- Affine homeomorphism `Polyhedron (sdComplex C) ≃ₜ Polyhedron C`. -/
noncomputable def sdEmb (C : FinSimpComplex) :
    Polyhedron (sdComplex C) ≃ₜ Polyhedron C :=
  letI : CompactSpace (Polyhedron (sdComplex C)) := compactSpace_polyhedron (sdComplex C)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (sdEmbMap C) ⟨sdEmbMap_injective C, sdEmbMap_surjective C⟩)
    (sdEmbMap C).continuous

/-- `r`-fold iterated barycentric subdivision. -/
noncomputable def sdIter : ℕ → FinSimpComplex → FinSimpComplex
  | 0, C => C
  | r + 1, C => sdComplex (sdIter r C)

/-- Iterated affine homeomorphism `Polyhedron (sdIter r C) ≃ₜ Polyhedron C`. -/
noncomputable def sdIterEmb : ∀ (r : ℕ) (C : FinSimpComplex),
    Polyhedron (sdIter r C) ≃ₜ Polyhedron C
  | 0, C => Homeomorph.refl (Polyhedron C)
  | r + 1, C => (sdEmb (sdIter r C)).trans (sdIterEmb r C)

/-- Induced polyhedron map from an injective simplicial map `f : C₁.V ↪ C₂.V`. -/
def polyMapOfEmb {C₁ C₂ : FinSimpComplex} (f : C₁.V ↪ C₂.V)
    (hf : ∀ s : Finset C₁.V, C₁.isSimplex s → C₂.isSimplex (s.map f)) :
    C(Polyhedron C₁, Polyhedron C₂) where
  toFun b :=
    ⟨fun v₂ => ∑ v₁ ∈ Finset.univ.filter (fun v₁ : C₁.V => f v₁ = v₂), b.1 v₁,
      fun v₂ => Finset.sum_nonneg fun v₁ _ => b.2.1 v₁,
      by
        dsimp only
        rw [Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
        exact b.2.2.1,
      by
        refine C₂.isSimplex_mono ?_ (hf (polySupp b) (polySupp_isSimplex b))
        intro v₂ hv₂
        have hpos : 0 < ∑ v₁ ∈ Finset.univ.filter (fun v₁ : C₁.V => f v₁ = v₂), b.1 v₁ :=
          (Finset.mem_filter.mp hv₂).2
        obtain ⟨v₁, hv₁_filt, hv₁_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
        rw [Finset.mem_filter] at hv₁_filt
        refine Finset.mem_map.mpr ⟨v₁, ?_, hv₁_filt.2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, lt_of_le_of_ne (b.2.1 v₁) (Ne.symm hv₁_pos)⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun v₂ => continuous_finset_sum _ fun v₁ _ => ?_
    exact (continuous_apply v₁).comp continuous_subtype_val

/-- Induced embedding `(sdComplex C₁).V ↪ (sdComplex C₂).V` from `f : C₁.V ↪ C₂.V`. -/
def sdEmbed {C₁ C₂ : FinSimpComplex} (f : C₁.V ↪ C₂.V)
    (hf : ∀ s : Finset C₁.V, C₁.isSimplex s → C₂.isSimplex (s.map f)) :
    (sdComplex C₁).V ↪ (sdComplex C₂).V where
  toFun a := ⟨a.1.map f, a.2.1.map, hf a.1 a.2.2⟩
  inj' a₁ a₂ h := by
    apply Subtype.ext
    exact Finset.map_injective f (congrArg Subtype.val h)

lemma sdEmbed_isSimplex {C₁ C₂ : FinSimpComplex} (f : C₁.V ↪ C₂.V)
    (hf : ∀ s : Finset C₁.V, C₁.isSimplex s → C₂.isSimplex (s.map f))
    (s : Finset (sdComplex C₁).V) (hs : (sdComplex C₁).isSimplex s) :
    (sdComplex C₂).isSimplex (s.map (sdEmbed f hf)) := by
  intro b₁ hb₁ b₂ hb₂
  rcases Finset.mem_map.mp hb₁ with ⟨a₁, ha₁, rfl⟩
  rcases Finset.mem_map.mp hb₂ with ⟨a₂, ha₂, rfl⟩
  rcases hs a₁ ha₁ a₂ ha₂ with h | h
  · left; exact Finset.map_subset_map.mpr h
  · right; exact Finset.map_subset_map.mpr h

lemma sdEmb_polyMapOfEmb {C₁ C₂ : FinSimpComplex} (f : C₁.V ↪ C₂.V)
    (hf : ∀ s : Finset C₁.V, C₁.isSimplex s → C₂.isSimplex (s.map f))
    (b : Polyhedron (sdComplex C₁)) :
    sdEmb C₂ (polyMapOfEmb (sdEmbed f hf) (sdEmbed_isSimplex f hf) b) =
      polyMapOfEmb f hf (sdEmb C₁ b) := by
  apply Subtype.ext; funext v₂
  change sdEmbFun C₂ _ v₂ = ∑ v₁ ∈ Finset.univ.filter (fun v₁ => f v₁ = v₂), sdEmbFun C₁ b v₁
  unfold sdEmbFun
  rw [Finset.sum_comm]
  simp only [polyMapOfEmb, ContinuousMap.coe_mk]
  trans ∑ a₁ : (sdComplex C₁).V, b.1 a₁ * sdVertexBary C₂ (sdEmbed f hf a₁) v₂
  · rw [← Finset.sum_fiberwise_of_maps_to (g := sdEmbed f hf) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
    rw [(Finset.mem_filter.mp ha₁).2]
  · refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    unfold sdVertexBary
    simp only [sdEmbed, Function.Embedding.coeFn_mk, Finset.card_map]
    by_cases hmem : v₂ ∈ a₁.1.map f
    · rcases Finset.mem_map.mp hmem with ⟨v₁, hv₁, rfl⟩
      rw [if_pos hmem]
      rw [Finset.sum_eq_single v₁]
      · rw [if_pos hv₁]
      · intro w hw hne
        exact (hne (f.injective (Finset.mem_filter.mp hw).2)).elim
      · intro hnot
        exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, rfl⟩)).elim
    · rw [if_neg hmem]
      symm
      refine Finset.sum_eq_zero fun v₁ hv₁ => ?_
      rw [if_neg]
      intro hv₁_mem
      exact hmem (Finset.mem_map.mpr ⟨v₁, hv₁_mem, (Finset.mem_filter.mp hv₁).2⟩)

/-- Iterated embedding `(sdIter r C₁).V ↪ (sdIter r C₂).V` together with its simplex-preservation proof. -/
def sdIterEmbedPair : ∀ (r : ℕ) {C₁ C₂ : FinSimpComplex} (f : C₁.V ↪ C₂.V)
    (_ : ∀ s : Finset C₁.V, C₁.isSimplex s → C₂.isSimplex (s.map f)),
    { g : (sdIter r C₁).V ↪ (sdIter r C₂).V //
      ∀ s : Finset (sdIter r C₁).V, (sdIter r C₁).isSimplex s → (sdIter r C₂).isSimplex (s.map g) }
  | 0, _, _, f, hf => ⟨f, hf⟩
  | r + 1, _, _, f, hf =>
    let p := sdIterEmbedPair r f hf
    ⟨sdEmbed p.1 p.2, sdEmbed_isSimplex p.1 p.2⟩

/-- Iterated embedding `(sdIter r C₁).V ↪ (sdIter r C₂).V`. -/
def sdIterEmbed (r : ℕ) {C₁ C₂ : FinSimpComplex} (f : C₁.V ↪ C₂.V)
    (hf : ∀ s : Finset C₁.V, C₁.isSimplex s → C₂.isSimplex (s.map f)) :
    (sdIter r C₁).V ↪ (sdIter r C₂).V :=
  (sdIterEmbedPair r f hf).1

lemma sdIterEmbed_isSimplex (r : ℕ) {C₁ C₂ : FinSimpComplex} (f : C₁.V ↪ C₂.V)
    (hf : ∀ s : Finset C₁.V, C₁.isSimplex s → C₂.isSimplex (s.map f))
    (s : Finset (sdIter r C₁).V) (hs : (sdIter r C₁).isSimplex s) :
    (sdIter r C₂).isSimplex (s.map (sdIterEmbed r f hf)) :=
  (sdIterEmbedPair r f hf).2 s hs

lemma sdIterEmb_polyMapOfEmb : ∀ (r : ℕ) {C₁ C₂ : FinSimpComplex} (f : C₁.V ↪ C₂.V)
    (hf : ∀ s : Finset C₁.V, C₁.isSimplex s → C₂.isSimplex (s.map f))
    (b : Polyhedron (sdIter r C₁)),
    sdIterEmb r C₂ (polyMapOfEmb (sdIterEmbed r f hf) (sdIterEmbed_isSimplex r f hf) b) =
      polyMapOfEmb f hf (sdIterEmb r C₁ b)
  | 0, _, _, _, _, _ => rfl
  | r + 1, C₁, C₂, f, hf, b => by
    have hstep : sdEmb (sdIter r C₂)
        (polyMapOfEmb (sdIterEmbed (r + 1) f hf) (sdIterEmbed_isSimplex (r + 1) f hf) b) =
        polyMapOfEmb (sdIterEmbed r f hf) (sdIterEmbed_isSimplex r f hf) (sdEmb (sdIter r C₁) b) :=
      sdEmb_polyMapOfEmb (sdIterEmbed r f hf) (sdIterEmbed_isSimplex r f hf) b
    change sdIterEmb r C₂ (sdEmb (sdIter r C₂) _) =
      polyMapOfEmb f hf (sdIterEmb r C₁ (sdEmb (sdIter r C₁) b))
    rw [hstep]
    exact sdIterEmb_polyMapOfEmb r f hf (sdEmb (sdIter r C₁) b)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.SimpApprox
