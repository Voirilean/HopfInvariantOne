import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit
import HopfInvariantOne.Impl.Cohomology.Excision.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.KuhnCup

/-!
# Barycentric Polyhedron Realization of a Finite Ordered Abstract Simplicial Complex

Constructs the canonical homeomorphism `baryHomeo K : GeomReal (complexSimpSet K) ≃ₜ Polyhedron K`
into the barycentric polyhedron `Polyhedron K ⊆ (K.V → ℝ)`, together with functoriality for
monotone simplicial maps and linear-order reindexing.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.SimpApprox

open Classical CategoryTheory
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit
open HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.DiskCup.KuhnCup

/-- The barycentric polyhedron `|K|_bary ⊆ (K.V → ℝ)` of a finite simplicial complex `K`. -/
def Polyhedron (K : FinSimpComplex) : Set (K.V → ℝ) :=
  { b | (∀ v, 0 ≤ b v) ∧ (∑ v, b v = 1) ∧ K.isSimplex (Finset.univ.filter fun v => 0 < b v) }

/-- Support finset `{v | 0 < b v}` of a point `b ∈ Polyhedron K`. -/
noncomputable def polySupp {K : FinSimpComplex} (b : Polyhedron K) : Finset K.V :=
  Finset.univ.filter fun v => 0 < b.1 v

lemma polySupp_isSimplex {K : FinSimpComplex} (b : Polyhedron K) :
    K.isSimplex (polySupp b) := b.2.2.2

lemma polySupp_nonempty {K : FinSimpComplex} (b : Polyhedron K) :
    (polySupp b).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h0 : ∀ v : K.V, b.1 v = 0 := fun v => by
    have hnot : ¬ (0 < b.1 v) := fun hpos => by
      have : v ∈ polySupp b := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpos⟩
      rw [h] at this; exact Finset.not_mem_empty v this
    linarith [b.2.1 v]
  have hsum : ∑ v : K.V, b.1 v = 0 := Finset.sum_eq_zero fun v _ => h0 v
  linarith [b.2.2.1]

/-- Barycentric coordinate map on a single simplex `(σ, t)`. -/
noncomputable def baryRaw (K : FinSimpComplex) {n : ℕ}
    (σ : (complexSimpSet K).obj n) (t : StdSimplex n) : K.V → ℝ :=
  fun v => ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => σ.1 i = v), (t.1 i : ℝ)

lemma baryRaw_mem (K : FinSimpComplex) {n : ℕ}
    (σ : (complexSimpSet K).obj n) (t : StdSimplex n) :
    baryRaw K σ t ∈ Polyhedron K := by
  refine ⟨fun v => Finset.sum_nonneg fun i _ => NNReal.coe_nonneg (t.1 i), ?_, ?_⟩
  · have hsum : (∑ v : K.V, baryRaw K σ t v) = ∑ i : Fin (n + 1), (t.1 i : ℝ) := by
      unfold baryRaw
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => σ.1 i)
        (fun _ _ => Finset.mem_univ _)]
    rw [hsum]; exact_mod_cast t.2
  · refine K.isSimplex_mono ?_ σ.2
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, baryRaw] at hv
    obtain ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hv)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩

lemma baryRaw_glue (K : FinSimpComplex) {m n : ℕ}
    (α : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (σ : (complexSimpSet K).obj n) (t : StdSimplex m) :
    baryRaw K ((complexSimpSet K).map α σ) t = baryRaw K σ (SimplexCategory.toTop.map α t) := by
  funext v
  unfold baryRaw
  simp_rw [toTop_map_apply_val]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h => ⟨α.toOrderHom i, h, rfl⟩,
      fun ⟨_, hj, h⟩ => by change σ.1 (α.toOrderHom i) = v; rw [h]; exact hj⟩
  · intro j₁ _ j₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (hi₁.symm.trans hi₂)

/-- Continuous barycentric map `|K| → Polyhedron K`. -/
noncomputable def baryMap (K : FinSimpComplex) :
    C(GeomReal (complexSimpSet K), Polyhedron K) where
  toFun := Quot.lift
    (fun p => ⟨baryRaw K p.1.2 p.2, baryRaw_mem K p.1.2 p.2⟩)
    (by
      intro a b hab
      cases hab with
      | glue α σ t => exact Subtype.ext (baryRaw_glue K α σ t))
  continuous_toFun := by
    refine continuous_quot_lift _ (continuous_sigma fun p => Continuous.subtype_mk ?_ _)
    refine continuous_pi fun v => ?_
    change Continuous (fun t : StdSimplex p.1 =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin (p.1 + 1) => p.2.1 i = v), (t.1 i : ℝ))
    refine continuous_finset_sum _ fun i _ => ?_
    exact NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)

/-- Canonical `k`-simplex of `complexSimpSet K` enumerating a nonempty simplex `s` in order. -/
noncomputable def simplexOfFinset (K : FinSimpComplex) (s : Finset K.V)
    (hs : s.Nonempty) (hsim : K.isSimplex s) :
    (complexSimpSet K).obj (s.card - 1) :=
  let hk : s.card = s.card - 1 + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hs)).symm
  let e : Fin (s.card - 1 + 1) ↪o K.V := s.orderEmbOfFin hk
  ⟨e.toOrderHom, K.isSimplex_mono (by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    exact Finset.orderEmbOfFin_mem s hk i) hsim⟩

/-- Standard simplex coordinates of `b ∈ Polyhedron K` on its support `polySupp b`. -/
noncomputable def baryInvCoords (K : FinSimpComplex) (b : Polyhedron K) :
    StdSimplex ((polySupp b).card - 1) :=
  let s := polySupp b
  let hs := polySupp_nonempty b
  let hk : s.card = s.card - 1 + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hs)).symm
  let e : Fin (s.card - 1 + 1) ↪o K.V := s.orderEmbOfFin hk
  ⟨fun i => ⟨b.1 (e i), b.2.1 (e i)⟩, by
    apply NNReal.eq; push_cast
    change (∑ i : Fin (s.card - 1 + 1), b.1 (e i)) = 1
    have h1 : (∑ i : Fin (s.card - 1 + 1), b.1 (e i)) = ∑ v ∈ s, b.1 v := by
      refine Finset.sum_bij (fun i _ => e i) (fun i _ => Finset.orderEmbOfFin_mem s hk i)
        (fun i₁ _ i₂ _ h => e.injective h) (fun v hv => ?_) (fun _ _ => rfl)
      have hv' : v ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hv
      rcases hv' with ⟨i, rfl⟩; exact ⟨i, Finset.mem_univ i, rfl⟩
    rw [h1]
    have h2 : ∑ v ∈ s, b.1 v = ∑ v : K.V, b.1 v := by
      refine Finset.sum_subset (Finset.subset_univ s) fun v _ hv => ?_
      have hnot : ¬ (0 < b.1 v) := fun hpos =>
        hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpos⟩)
      linarith [b.2.1 v]
    rw [h2, b.2.2.1]⟩

/-- Inverse function `Polyhedron K → |K|`. -/
noncomputable def baryInvFun (K : FinSimpComplex) (b : Polyhedron K) :
    GeomReal (complexSimpSet K) :=
  Quot.mk (GeomRealRel (complexSimpSet K))
    ⟨⟨(polySupp b).card - 1, simplexOfFinset K (polySupp b) (polySupp_nonempty b)
      (polySupp_isSimplex b)⟩, baryInvCoords K b⟩

lemma baryMap_baryInvFun (K : FinSimpComplex) (b : Polyhedron K) :
    baryMap K (baryInvFun K b) = b := by
  apply Subtype.ext; funext v
  let s := polySupp b
  let hs := polySupp_nonempty b
  let hk : s.card = s.card - 1 + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hs)).symm
  let e : Fin (s.card - 1 + 1) ↪o K.V := s.orderEmbOfFin hk
  dsimp only [baryMap, baryInvFun, ContinuousMap.coe_mk, baryRaw, simplexOfFinset, baryInvCoords]
  change ∑ i ∈ Finset.univ.filter (fun i : Fin (s.card - 1 + 1) => e i = v), b.1 (e i) = b.1 v
  by_cases hv : v ∈ s
  · have hv' : v ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hv
    rcases hv' with ⟨i₀, rfl⟩
    have hfilt : Finset.univ.filter (fun i : Fin (s.card - 1 + 1) => e i = e i₀) = {i₀} := by
      ext i; simp [e.injective.eq_iff]
    rw [hfilt, Finset.sum_singleton]
  · have hfilt : Finset.univ.filter (fun i : Fin (s.card - 1 + 1) => e i = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ h; exact hv (h ▸ Finset.orderEmbOfFin_mem s hk i)
    rw [hfilt, Finset.sum_empty]
    have hnot : ¬ (0 < b.1 v) := fun hpos => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpos⟩)
    linarith [b.2.1 v]

lemma baryInvFun_baryMap (K : FinSimpComplex) (x : GeomReal (complexSimpSet K)) :
    baryInvFun K (baryMap K x) = x := by
  refine Quot.inductionOn x ?_
  rintro ⟨⟨n, σ⟩, t⟩
  let b : Polyhedron K := baryMap K (Quot.mk _ ⟨⟨n, σ⟩, t⟩)
  let s := polySupp b
  let hs := polySupp_nonempty b
  have hk : s.card = s.card - 1 + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hs)).symm
  let e : Fin (s.card - 1 + 1) ↪o K.V := s.orderEmbOfFin hk
  -- Step 1: Drop zero-weight coordinates of `t`.
  let I : Finset (Fin (n + 1)) := Finset.univ.filter fun i => 0 < (t.1 i : ℝ)
  have hI_ne : I.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ∀ i : Fin (n + 1), (t.1 i : ℝ) = 0 := fun i => by
      have hnot : ¬ (0 < (t.1 i : ℝ)) := fun hp => by
        have : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩
        rw [h] at this; exact Finset.not_mem_empty i this
      linarith [NNReal.coe_nonneg (t.1 i)]
    have hsum : ∑ i : Fin (n + 1), (t.1 i : ℝ) = 0 := Finset.sum_eq_zero fun i _ => h0 i
    have ht1 : ∑ i : Fin (n + 1), (t.1 i : ℝ) = 1 := by exact_mod_cast t.2
    linarith
  have hm : I.card = I.card - 1 + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hI_ne)).symm
  let eI : Fin (I.card - 1 + 1) ↪o Fin (n + 1) := I.orderEmbOfFin hm
  let α : SimplexCategory.mk (I.card - 1) ⟶ SimplexCategory.mk n :=
    SimplexCategory.Hom.mk eI.toOrderHom
  let tI : StdSimplex (I.card - 1) :=
    ⟨fun i => t.1 (eI i), by
      apply NNReal.eq; push_cast
      change (∑ i : Fin (I.card - 1 + 1), (t.1 (eI i) : ℝ)) = 1
      have h1 : (∑ i : Fin (I.card - 1 + 1), (t.1 (eI i) : ℝ)) = ∑ j ∈ I, (t.1 j : ℝ) := by
        refine Finset.sum_bij (fun i _ => eI i) (fun i _ => Finset.orderEmbOfFin_mem I hm i)
          (fun i₁ _ i₂ _ h => eI.injective h) (fun j hj => ?_) (fun _ _ => rfl)
        have hj' : j ∈ Set.range eI := by rw [Finset.range_orderEmbOfFin]; exact hj
        rcases hj' with ⟨i, rfl⟩; exact ⟨i, Finset.mem_univ i, rfl⟩
      rw [h1]
      have h2 : ∑ j ∈ I, (t.1 j : ℝ) = ∑ j : Fin (n + 1), (t.1 j : ℝ) := by
        refine Finset.sum_subset (Finset.subset_univ I) fun j _ hj => ?_
        have hnot : ¬ (0 < (t.1 j : ℝ)) := fun hp =>
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)
        linarith [NNReal.coe_nonneg (t.1 j)]
      rw [h2]; exact_mod_cast t.2⟩
  have hα_t : SimplexCategory.toTop.map α tI = t := by
    apply Subtype.ext; funext j; apply NNReal.eq
    rw [toTop_map_apply_val]
    by_cases hj : j ∈ I
    · have hj' : j ∈ Set.range eI := by rw [Finset.range_orderEmbOfFin]; exact hj
      rcases hj' with ⟨i₀, rfl⟩
      have hfilt : Finset.univ.filter (fun i : Fin (I.card - 1 + 1) => eI i = eI i₀) = {i₀} := by
        ext i; simp [eI.injective.eq_iff]
      change ∑ i ∈ Finset.univ.filter (fun i : Fin (I.card - 1 + 1) => eI i = eI i₀),
        (t.1 (eI i) : ℝ) = (t.1 (eI i₀) : ℝ)
      rw [hfilt, Finset.sum_singleton]
    · have hfilt : Finset.univ.filter (fun i : Fin (I.card - 1 + 1) => eI i = j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ h; exact hj (h ▸ Finset.orderEmbOfFin_mem I hm i)
      change ∑ i ∈ Finset.univ.filter (fun i : Fin (I.card - 1 + 1) => eI i = j),
        (t.1 (eI i) : ℝ) = (t.1 j : ℝ)
      rw [hfilt, Finset.sum_empty]
      have hnot : ¬ (0 < (t.1 j : ℝ)) := fun hp =>
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)
      linarith [NNReal.coe_nonneg (t.1 j)]
  have hstep1 : Quot.mk (GeomRealRel (complexSimpSet K))
      ⟨⟨I.card - 1, (complexSimpSet K).map α σ⟩, tI⟩ =
      Quot.mk (GeomRealRel (complexSimpSet K)) ⟨⟨n, σ⟩, t⟩ := by
    rw [← hα_t]; exact Quot.sound (GeomRealRel.glue α σ tI)
  -- Step 2: Collapse repeated vertices onto `simplexOfFinset K s hs _`.
  have hmem_s : ∀ i : Fin (I.card - 1 + 1), σ.1 (eI i) ∈ s := fun i => by
    have hi : 0 < (t.1 (eI i) : ℝ) := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem I hm i)).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [b, baryMap, ContinuousMap.coe_mk, baryRaw]
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun j _ => NNReal.coe_nonneg (t.1 j))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (eI i), rfl⟩))
  have hex_β : ∀ i : Fin (I.card - 1 + 1), ∃ j : Fin (s.card - 1 + 1), e j = σ.1 (eI i) := fun i => by
    have : σ.1 (eI i) ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hmem_s i
    exact this
  let βFun : Fin (I.card - 1 + 1) → Fin (s.card - 1 + 1) := fun i => Classical.choose (hex_β i)
  have hβ_spec : ∀ i, e (βFun i) = σ.1 (eI i) := fun i => Classical.choose_spec (hex_β i)
  have hβ_mono : Monotone βFun := fun i₁ i₂ hle => by
    rw [← e.le_iff_le, hβ_spec, hβ_spec]; exact σ.1.monotone (eI.monotone hle)
  let β : SimplexCategory.mk (I.card - 1) ⟶ SimplexCategory.mk (s.card - 1) :=
    SimplexCategory.Hom.mk ⟨βFun, hβ_mono⟩
  have hσ_eq : (complexSimpSet K).map α σ =
      (complexSimpSet K).map β (simplexOfFinset K s hs (polySupp_isSimplex b)) := by
    apply Subtype.ext; ext i; exact (hβ_spec i).symm
  have hstep2 : Quot.mk (GeomRealRel (complexSimpSet K))
      ⟨⟨I.card - 1, (complexSimpSet K).map α σ⟩, tI⟩ = baryInvFun K b := by
    rw [hσ_eq]
    have hgl := Quot.sound (GeomRealRel.glue β (simplexOfFinset K s hs (polySupp_isSimplex b)) tI)
    refine hgl.trans (congrArg (fun u => Quot.mk (GeomRealRel (complexSimpSet K))
      ⟨⟨s.card - 1, simplexOfFinset K s hs (polySupp_isSimplex b)⟩, u⟩) ?_)
    apply Subtype.ext; funext j; apply NNReal.eq
    rw [toTop_map_apply_val]
    dsimp only [baryInvCoords, b, baryMap, ContinuousMap.coe_mk, baryRaw, β, tI]
    have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin (I.card - 1 + 1) => βFun i = j),
        (t.1 (eI i) : ℝ)) =
        ∑ k ∈ I.filter (fun k => σ.1 k = e j), (t.1 k : ℝ) := by
      refine Finset.sum_bij (fun i _ => eI i) ?_ (fun i₁ _ i₂ _ h => eI.injective h) ?_ (fun _ _ => rfl)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨Finset.orderEmbOfFin_mem I hm i, by rw [← hβ_spec i, hi]⟩
      · intro k hk
        simp only [Finset.mem_filter] at hk
        have hk' : k ∈ Set.range eI := by rw [Finset.range_orderEmbOfFin]; exact hk.1
        rcases hk' with ⟨i, rfl⟩
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, rfl⟩
        exact e.injective ((hβ_spec i).trans hk.2)
    change (∑ i ∈ Finset.univ.filter (fun i : Fin (I.card - 1 + 1) => βFun i = j),
      (t.1 (eI i) : ℝ)) = ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => σ.1 k = e j), (t.1 k : ℝ)
    rw [h1]
    refine Finset.sum_subset (fun k hk => ?_) (fun k hk hnot => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hnot
      have hnotI : k ∉ I := fun hI => hnot ⟨hI, hk⟩
      have hnpos : ¬ (0 < (t.1 k : ℝ)) := fun hp =>
        hnotI (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp⟩)
      linarith [NNReal.coe_nonneg (t.1 k)]
  exact hstep2.symm.trans hstep1

/-- `GeomReal (complexSimpSet K)` is compact for every finite simplicial complex `K`. -/
lemma compactSpace_geomReal_complex (K : FinSimpComplex) :
    CompactSpace (GeomReal (complexSimpSet K)) := by
  let S := { s : Finset K.V // s.Nonempty ∧ K.isSimplex s }
  haveI : Finite S := Subtype.finite
  let f : (Σ s : S, StdSimplex (s.1.card - 1)) → GeomReal (complexSimpSet K) :=
    fun p => Quot.mk (GeomRealRel (complexSimpSet K))
      ⟨⟨p.1.1.card - 1, simplexOfFinset K p.1.1 p.1.2.1 p.1.2.2⟩, p.2⟩
  have hf_cont : Continuous f := continuous_sigma fun s =>
    continuous_quot_mk.comp (continuous_sigmaMk
      (σ := fun q : (Σ k : ℕ, (complexSimpSet K).obj k) => StdSimplex q.1)
      (i := ⟨s.1.card - 1, simplexOfFinset K s.1 s.2.1 s.2.2⟩))
  have hf_surj : Function.Surjective f := fun x =>
    let b := baryMap K x
    ⟨⟨⟨polySupp b, polySupp_nonempty b, polySupp_isSimplex b⟩, baryInvCoords K b⟩,
      baryInvFun_baryMap K x⟩
  haveI : ∀ s : S, CompactSpace (StdSimplex (s.1.card - 1)) := fun s =>
    HopfInvariantOne.Impl.Cohomology.Excision.isCompact_stdSimplex (s.1.card - 1)
  rw [← isCompact_univ_iff, ← Set.range_eq_univ.mpr hf_surj]
  exact isCompact_range hf_cont

/-- Canonical homeomorphism `|K| ≃ₜ Polyhedron K`. -/
noncomputable def baryHomeo (K : FinSimpComplex) :
    GeomReal (complexSimpSet K) ≃ₜ Polyhedron K :=
  letI : CompactSpace (GeomReal (complexSimpSet K)) := compactSpace_geomReal_complex K
  Continuous.homeoOfEquivCompactToT2
    (f :=
      { toFun := baryMap K
        invFun := baryInvFun K
        left_inv := baryInvFun_baryMap K
        right_inv := baryMap_baryInvFun K })
    (baryMap K).continuous

lemma compactSpace_polyhedron (K : FinSimpComplex) : CompactSpace (Polyhedron K) :=
  letI : CompactSpace (GeomReal (complexSimpSet K)) := compactSpace_geomReal_complex K
  (baryHomeo K).compactSpace

/-- Simplicial map induced by a monotone simplex-preserving vertex map `φ : K₁.V →o K₂.V`. -/
def simpMapOfMonotone {K₁ K₂ : FinSimpComplex} (φ : K₁.V →o K₂.V)
    (hφ : ∀ s, K₁.isSimplex s → K₂.isSimplex (s.image φ)) :
    SimpMap (complexSimpSet K₁) (complexSimpSet K₂) where
  toFun n σ :=
    ⟨φ.comp σ.1, by
      have himg : Finset.image (φ.comp σ.1) Finset.univ =
          (Finset.image σ.1 Finset.univ).image φ := by ext v; simp
      rw [himg]; exact hφ _ σ.2⟩
  naturality α σ := by apply Subtype.ext; ext i; rfl

lemma baryHomeo_geomRealMap_of_monotone {K₁ K₂ : FinSimpComplex} (φ : K₁.V →o K₂.V)
    (hφ : ∀ s, K₁.isSimplex s → K₂.isSimplex (s.image φ))
    (x : GeomReal (complexSimpSet K₁)) (v : K₂.V) :
    (baryHomeo K₂ (geomRealMap (simpMapOfMonotone φ hφ) x)).1 v =
      ∑ w ∈ Finset.univ.filter (fun w : K₁.V => φ w = v), (baryHomeo K₁ x).1 w := by
  refine Quot.inductionOn x ?_
  rintro ⟨⟨n, σ⟩, t⟩
  have h1 : baryHomeo K₂ (geomRealMap (simpMapOfMonotone φ hφ)
      (Quot.mk (GeomRealRel (complexSimpSet K₁)) ⟨⟨n, σ⟩, t⟩)) =
      baryMap K₂ (geomRealMap (simpMapOfMonotone φ hφ)
        (Quot.mk (GeomRealRel (complexSimpSet K₁)) ⟨⟨n, σ⟩, t⟩)) := rfl
  have h2 : baryHomeo K₁ (Quot.mk (GeomRealRel (complexSimpSet K₁)) ⟨⟨n, σ⟩, t⟩) =
      baryMap K₁ (Quot.mk (GeomRealRel (complexSimpSet K₁)) ⟨⟨n, σ⟩, t⟩) := rfl
  rw [h1, h2]
  dsimp only [baryMap, geomRealMap, simpMapOfMonotone, ContinuousMap.coe_mk, baryRaw]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h => ⟨σ.1 i, h, rfl⟩, fun ⟨_, hw, h⟩ => by
      change φ (σ.1 i) = v
      rw [h]
      exact hw⟩
  · intro w₁ _ w₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (hi₁.symm.trans hi₂)

/-- Reindexing the linear order on `K.V` without changing `Polyhedron K`. -/
def reindexOrder (K : FinSimpComplex) (ord : LinearOrder K.V) : FinSimpComplex where
  V := K.V
  fintypeV := K.fintypeV
  linOrderV := ord
  isSimplex := K.isSimplex
  isSimplex_mono := K.isSimplex_mono

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.SimpApprox
