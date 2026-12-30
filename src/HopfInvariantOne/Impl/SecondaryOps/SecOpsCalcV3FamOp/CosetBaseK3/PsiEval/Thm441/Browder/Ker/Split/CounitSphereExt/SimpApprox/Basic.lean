import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.SimpApprox.SphereTriang

/-!
# Simplicial Approximation on Spheres

Proves `SimplicialApproxSphere`: every continuous map `f : C(Sphere j, GeomReal (complexSimpSet K))`
admits a finite triangulation `(T, L, ι)` of `(ClosedBall (j + 1), Sphere j)` (via iterated
barycentric subdivision of `(Δ^{j+1}, ∂Δ^{j+1})`) and a simplicial map `ψ : SimpMap L (complexSimpSet K)`
homotopic to `f`.
-/

open scoped BigOperators

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.SimpApprox.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplitCounitSphereExtSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.SimpApprox

/-- Reindexing the linear order on `C.V` gives a tautological homeomorphism on `Polyhedron`. -/
private def reindexPolyHomeo (C : FinSimpComplex) (ord : LinearOrder C.V) :
    Polyhedron C ≃ₜ Polyhedron (reindexOrder C ord) where
  toFun b := b
  invFun b := b
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

/-- The sphere `Sphere j` is nonempty (contains the first standard basis vector). -/
private lemma sphere_nonempty (j : ℕ) : Nonempty (Sphere j) := by
  let e0 : EuclideanSpace ℝ (Fin (j + 1)) :=
    (EuclideanSpace.equiv (Fin (j + 1)) ℝ).symm (fun i => if i = 0 then (1 : ℝ) else 0)
  refine ⟨⟨e0, ?_⟩⟩
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin (j + 1), ‖e0 i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (0 : Fin (j + 1))]
    · simp [e0]
    · intro i _ hi
      have h0 : e0 i = 0 := by change (if i = 0 then (1 : ℝ) else 0) = 0; simp [hi]
      simp [h0]
    · intro h; exact (h (Finset.mem_univ 0)).elim
  rw [hsum, Real.sqrt_one]

/-- Barycenter of a nonempty simplex `s` in `Polyhedron C`. -/
private noncomputable def simplexBarycenter (C : FinSimpComplex) (s : Finset C.V)
    (hne : s.Nonempty) (hs : C.isSimplex s) : Polyhedron C :=
  ⟨fun v => if v ∈ s then (s.card : ℝ)⁻¹ else 0,
    fun v => by dsimp only; split_ifs <;> positivity,
    by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : Finset.univ.filter (fun v : C.V => v ∈ s) = s := by ext v; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      have hpos : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
      exact mul_inv_cancel₀ hpos,
    by
      have hsupp : Finset.univ.filter
          (fun v : C.V => (0 : ℝ) < if v ∈ s then (s.card : ℝ)⁻¹ else 0) = s := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hv : v ∈ s
        · rw [if_pos hv]
          have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
          exact ⟨fun _ => hv, fun _ => inv_pos.mpr hpos⟩
        · rw [if_neg hv]; simp [hv]
      rw [hsupp]
      exact hs⟩

private lemma polySupp_simplexBarycenter (C : FinSimpComplex) (s : Finset C.V)
    (hne : s.Nonempty) (hs : C.isSimplex s) :
    polySupp (simplexBarycenter C s hne hs) = s := by
  ext v
  simp only [polySupp, simplexBarycenter, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hv : v ∈ s
  · rw [if_pos hv]
    have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    exact ⟨fun _ => hv, fun _ => inv_pos.mpr hpos⟩
  · rw [if_neg hv]; simp [hv]

/-- Simplicial approximation on `Sphere j` with a compatible triangulation of `ClosedBall (j + 1)`. -/
theorem simplicialApproxSphere : SimplicialApproxSphere := by
  intro j K f
  letI : CompactSpace (Polyhedron (stdBdryComplex j)) := compactSpace_polyhedron (stdBdryComplex j)
  let g : C(Polyhedron (stdBdryComplex j), Polyhedron K) :=
    (baryHomeo K : C(GeomReal (complexSimpSet K), Polyhedron K)).comp
      (f.comp ((sphereToPoly j).symm : C(Polyhedron (stdBdryComplex j), Sphere j)))
  -- Open star cover of `Polyhedron (stdBdryComplex j)` pulled back along `g`.
  let U : K.V → Set (Polyhedron (stdBdryComplex j)) := fun v => { y | 0 < (g y).1 v }
  have hU_open : ∀ v : K.V, IsOpen (U v) := fun v =>
    isOpen_Ioi.preimage ((continuous_apply v).comp (continuous_subtype_val.comp g.continuous))
  have hU_cover : (Set.univ : Set (Polyhedron (stdBdryComplex j))) ⊆ ⋃ v : K.V, U v := by
    intro y _
    obtain ⟨v, hv⟩ := polySupp_nonempty (g y)
    exact Set.mem_iUnion.mpr ⟨v, (Finset.mem_filter.mp hv).2⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU_open hU_cover
  -- Choose subdivision depth `r + 1` so that `(j / (j + 1)) ^ (r + 1) < δ`.
  have hratio_nonneg : (0 : ℝ) ≤ (j : ℝ) / ((j : ℝ) + 1) := by positivity
  have hratio_lt : (j : ℝ) / ((j : ℝ) + 1) < 1 := by
    have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [div_lt_one hpos]; linarith
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt
  obtain ⟨r, hr⟩ := (Metric.tendsto_atTop.mp htend δ hδ_pos)
  have hmesh : ((j : ℝ) / ((j : ℝ) + 1)) ^ (r + 1) < δ := by
    have h1 := hr (r + 1) (Nat.le_succ r)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hratio_nonneg _)] at h1
    exact h1
  -- Subdivided complexes `C_ball` and `C_bdry`, with vertex embedding `ιV : C_bdry.V ↪ C_ball.V`.
  let C_ball := sdIter (r + 1) (stdSimplexComplex j)
  let C_bdry := sdIter (r + 1) (stdBdryComplex j)
  let ιV : C_bdry.V ↪ C_ball.V :=
    sdIterEmbed (r + 1) (stdBdryIncl j) (stdBdryIncl_isSimplex j)
  have hιV : ∀ s : Finset C_bdry.V, C_bdry.isSimplex s → C_ball.isSimplex (s.map ιV) :=
    sdIterEmbed_isSimplex (r + 1) (stdBdryIncl j) (stdBdryIncl_isSimplex j)
  -- Vertex assignment `φ_fun : C_bdry.V → K.V` via the Lebesgue number `δ`.
  have hφ_exists : ∀ w : C_bdry.V, ∃ v : K.V,
      Metric.ball (sdIterEmb (r + 1) (stdBdryComplex j)
        (sdPolyVertex (sdIter r (stdBdryComplex j)) w)) δ ⊆ U v := fun w =>
    hδ _ (Set.mem_univ _)
  choose φ_fun hφ_ball using hφ_exists
  -- Star condition: for every `b : Polyhedron C_bdry` and `w ∈ polySupp b`, `φ_fun w ∈ polySupp (g (sdIterEmb b))`.
  have hstar : ∀ (b : Polyhedron C_bdry) (w : C_bdry.V), w ∈ polySupp b →
      φ_fun w ∈ polySupp (g (sdIterEmb (r + 1) (stdBdryComplex j) b)) := by
    intro b w hw
    have hdist : dist (sdIterEmb (r + 1) (stdBdryComplex j) b)
        (sdIterEmb (r + 1) (stdBdryComplex j)
          (sdPolyVertex (sdIter r (stdBdryComplex j)) w)) < δ :=
      lt_of_le_of_lt (dist_sdIterEmb_vertex_le (stdBdryComplex_dimBound j) r b hw) hmesh
    have hmem : sdIterEmb (r + 1) (stdBdryComplex j) b ∈ U (φ_fun w) :=
      hφ_ball w (Metric.mem_ball.mpr hdist)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
  -- `K.V` is nonempty since `Sphere j` is nonempty.
  obtain ⟨x₀⟩ := sphere_nonempty j
  obtain ⟨v₀, _⟩ := polySupp_nonempty (g (sphereToPoly j x₀))
  -- Extend `φ_fun` to `C_ball.V` and reindex orders lexicographically so `ιV` and `φ_fun` are monotone.
  let φ_ext : C_ball.V → K.V := fun u =>
    if h : ∃ w : C_bdry.V, ιV w = u then φ_fun h.choose else v₀
  have hφ_ext : ∀ w : C_bdry.V, φ_ext (ιV w) = φ_fun w := fun w => by
    have hex : ∃ w' : C_bdry.V, ιV w' = ιV w := ⟨w, rfl⟩
    simp only [φ_ext, dif_pos hex]
    exact congrArg φ_fun (ιV.injective hex.choose_spec)
  letI : LinearOrder K.V := K.linOrderV
  let keyBall : C_ball.V → K.V ×ₗ C_ball.V := fun u => toLex (φ_ext u, u)
  have hkeyBall_inj : Function.Injective keyBall := fun u₁ u₂ h =>
    congrArg (fun p => (ofLex p).2) h
  let ord_ball : LinearOrder C_ball.V :=
    letI : LinearOrder C_ball.V := C_ball.linOrderV
    LinearOrder.lift' keyBall hkeyBall_inj
  let ord_bdry : LinearOrder C_bdry.V :=
    @LinearOrder.lift' C_bdry.V C_ball.V ord_ball ιV ιV.injective
  let C_ball' : FinSimpComplex := reindexOrder C_ball ord_ball
  let C_bdry' : FinSimpComplex := reindexOrder C_bdry ord_bdry
  let ι_mono : @OrderHom C_bdry'.V C_ball'.V C_bdry'.linOrderV.toPreorder C_ball'.linOrderV.toPreorder :=
    @OrderHom.mk C_bdry'.V C_ball'.V C_bdry'.linOrderV.toPreorder C_ball'.linOrderV.toPreorder ιV
      (fun _ _ h => h)
  have hι_simp : ∀ s : Finset C_bdry'.V, C_bdry'.isSimplex s →
      C_ball'.isSimplex (s.image ι_mono) := by
    intro s hs
    have himg : s.image ι_mono = s.map ιV := by
      ext u; simp [ι_mono]; rfl
    rw [himg]
    exact hιV s hs
  let φ_mono : @OrderHom C_bdry'.V K.V C_bdry'.linOrderV.toPreorder K.linOrderV.toPreorder :=
    @OrderHom.mk C_bdry'.V K.V C_bdry'.linOrderV.toPreorder K.linOrderV.toPreorder φ_fun (by
      intro w₁ w₂ hle
      letI : LinearOrder C_ball.V := C_ball.linOrderV
      have hlex : keyBall (ιV w₁) ≤ keyBall (ιV w₂) := hle
      have hfst : φ_ext (ιV w₁) ≤ φ_ext (ιV w₂) := by
        rcases Prod.Lex.le_iff.mp hlex with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
      rwa [hφ_ext w₁, hφ_ext w₂] at hfst)
  have hφ_simp : ∀ s : Finset C_bdry'.V, C_bdry'.isSimplex s →
      K.isSimplex (s.image φ_mono) := by
    intro s hs
    by_cases hne : s.Nonempty
    · let b_s : Polyhedron C_bdry := simplexBarycenter C_bdry s hne hs
      refine K.isSimplex_mono ?_ (polySupp_isSimplex (g (sdIterEmb (r + 1) (stdBdryComplex j) b_s)))
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
      exact hstar b_s w (by rw [polySupp_simplexBarycenter]; exact hw)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.image_empty]
      exact K.isSimplex_mono (Finset.empty_subset _) (polySupp_isSimplex (g (sphereToPoly j x₀)))
  -- Assemble `(T, L, ι, e, eL, ψ)`.
  let T : SimpSet := complexSimpSet C_ball'
  let L : SimpSet := complexSimpSet C_bdry'
  let ι : SimpMap L T := simpMapOfMonotone ι_mono hι_simp
  let ψ : SimpMap L (complexSimpSet K) := simpMapOfMonotone φ_mono hφ_simp
  let e : ClosedBall (j + 1) ≃ₜ GeomReal T :=
    (ballToPoly j).trans
      ((sdIterEmb (r + 1) (stdSimplexComplex j)).symm.trans
        ((reindexPolyHomeo C_ball ord_ball).trans (baryHomeo C_ball').symm))
  let eL : Sphere j ≃ₜ GeomReal L :=
    (sphereToPoly j).trans
      ((sdIterEmb (r + 1) (stdBdryComplex j)).symm.trans
        ((reindexPolyHomeo C_bdry ord_bdry).trans (baryHomeo C_bdry').symm))
  refine ⟨T, L, ι, e, eL, ?_, ψ, ?_⟩
  · -- Compatibility `e (sphereToClosedBall j x) = geomRealMap ι (eL x)`.
    intro x
    apply (baryHomeo C_ball').injective
    apply (reindexPolyHomeo C_ball ord_ball).symm.injective
    apply (sdIterEmb (r + 1) (stdSimplexComplex j)).injective
    have hlhs : sdIterEmb (r + 1) (stdSimplexComplex j)
        ((reindexPolyHomeo C_ball ord_ball).symm
          (baryHomeo C_ball' (e (sphereToClosedBall j x)))) =
        ballToPoly j (sphereToClosedBall j x) := by
      simp only [e, Homeomorph.trans_apply]
      rw [(baryHomeo C_ball').apply_symm_apply,
          (reindexPolyHomeo C_ball ord_ball).symm_apply_apply,
          (sdIterEmb (r + 1) (stdSimplexComplex j)).apply_symm_apply]
    rw [hlhs, ballToPoly_sphereToClosedBall j x]
    have hrhs_bary : (reindexPolyHomeo C_ball ord_ball).symm
        (baryHomeo C_ball' (geomRealMap ι (eL x))) =
        polyMapOfEmb ιV hιV
          ((sdIterEmb (r + 1) (stdBdryComplex j)).symm (sphereToPoly j x)) := by
      apply Subtype.ext; funext u
      change (baryHomeo C_ball' (geomRealMap ι (eL x))).1 u =
        (polyMapOfEmb ιV hιV
          ((sdIterEmb (r + 1) (stdBdryComplex j)).symm (sphereToPoly j x))).1 u
      rw [baryHomeo_geomRealMap_of_monotone ι_mono hι_simp (eL x) u]
      simp only [polyMapOfEmb, ContinuousMap.coe_mk]
      refine Finset.sum_congr ?_ fun w _ => ?_
      · ext w; simp [ι_mono]
      · simp only [eL, Homeomorph.trans_apply]
        rw [(baryHomeo C_bdry').apply_symm_apply]
        rfl
    rw [hrhs_bary, sdIterEmb_polyMapOfEmb (r + 1) (stdBdryIncl j) (stdBdryIncl_isSimplex j)]
    simp only [Homeomorph.apply_symm_apply]
  · -- Straight-line homotopy `f ≃ (geomRealMap ψ).comp eL` via `baryHomeo K`.
    let hMap : C(Sphere j, GeomReal (complexSimpSet K)) :=
      (geomRealMap ψ).comp (eL : C(Sphere j, GeomReal L))
    have hline_mem : ∀ (t : unitInterval) (x : Sphere j),
        (fun v : K.V => (1 - (t : ℝ)) * (baryHomeo K (f x)).1 v +
          (t : ℝ) * (baryHomeo K (hMap x)).1 v) ∈ Polyhedron K := by
      intro t x
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
      refine ⟨fun v => add_nonneg (mul_nonneg ht1 ((baryHomeo K (f x)).2.1 v))
          (mul_nonneg ht0 ((baryHomeo K (hMap x)).2.1 v)),
        by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              (baryHomeo K (f x)).2.2.1, (baryHomeo K (hMap x)).2.2.1]
          ring,
        ?_⟩
      refine K.isSimplex_mono ?_ (polySupp_isSimplex (baryHomeo K (f x)))
      intro v hv
      have hpos : 0 < (1 - (t : ℝ)) * (baryHomeo K (f x)).1 v +
          (t : ℝ) * (baryHomeo K (hMap x)).1 v := (Finset.mem_filter.mp hv).2
      by_cases hfx : 0 < (baryHomeo K (f x)).1 v
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hfx⟩
      · have hfx0 : (baryHomeo K (f x)).1 v = 0 :=
          le_antisymm (not_lt.mp hfx) ((baryHomeo K (f x)).2.1 v)
        rw [hfx0, mul_zero, zero_add] at hpos
        have hgx_pos : 0 < (baryHomeo K (hMap x)).1 v := by
          by_contra hle
          have h0 : (baryHomeo K (hMap x)).1 v = 0 :=
            le_antisymm (not_lt.mp hle) ((baryHomeo K (hMap x)).2.1 v)
          rw [h0, mul_zero] at hpos
          exact lt_irrefl 0 hpos
        change 0 < (baryHomeo K (geomRealMap ψ (eL x))).1 v at hgx_pos
        rw [baryHomeo_geomRealMap_of_monotone φ_mono hφ_simp (eL x) v] at hgx_pos
        obtain ⟨w, hw_filt, hw_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hgx_pos.ne'
        have hφw : φ_fun w = v := (Finset.mem_filter.mp hw_filt).2
        let b : Polyhedron C_bdry := (sdIterEmb (r + 1) (stdBdryComplex j)).symm (sphereToPoly j x)
        have hbw_eq : (baryHomeo C_bdry' (eL x)).1 w = b.1 w := by
          simp only [eL, b, Homeomorph.trans_apply]
          rw [(baryHomeo C_bdry').apply_symm_apply]
          rfl
        rw [hbw_eq] at hw_ne
        have hw_supp : w ∈ polySupp b :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, lt_of_le_of_ne (b.2.1 w) (Ne.symm hw_ne)⟩
        have hstar_v := hstar b w hw_supp
        rw [hφw] at hstar_v
        have hg_eq : g (sdIterEmb (r + 1) (stdBdryComplex j) b) = baryHomeo K (f x) := by
          simp [g, b]
        rwa [hg_eq] at hstar_v
    let H_poly : C(unitInterval × Sphere j, Polyhedron K) :=
      { toFun := fun p =>
          ⟨fun v => (1 - (p.1 : ℝ)) * (baryHomeo K (f p.2)).1 v +
            (p.1 : ℝ) * (baryHomeo K (hMap p.2)).1 v, hline_mem p.1 p.2⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          refine continuous_pi fun v => ?_
          have ht : Continuous (fun p : unitInterval × Sphere j => (p.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have hf1 : Continuous (fun p : unitInterval × Sphere j => (baryHomeo K (f p.2)).1 v) :=
            (continuous_apply v).comp (continuous_subtype_val.comp
              ((baryHomeo K).continuous.comp (f.continuous.comp continuous_snd)))
          have hh1 : Continuous (fun p : unitInterval × Sphere j => (baryHomeo K (hMap p.2)).1 v) :=
            (continuous_apply v).comp (continuous_subtype_val.comp
              ((baryHomeo K).continuous.comp (hMap.continuous.comp continuous_snd)))
          exact ((continuous_const.sub ht).mul hf1).add (ht.mul hh1) }
    refine ⟨{
      toContinuousMap := ((baryHomeo K).symm : C(Polyhedron K, GeomReal (complexSimpSet K))).comp H_poly
      map_zero_left := fun x => by
        change (baryHomeo K).symm (H_poly (0, x)) = f x
        have h0 : H_poly (0, x) = baryHomeo K (f x) := by
          apply Subtype.ext; funext v; simp [H_poly]
        rw [h0, Homeomorph.symm_apply_apply]
      map_one_left := fun x => by
        change (baryHomeo K).symm (H_poly (1, x)) = hMap x
        have h1 : H_poly (1, x) = baryHomeo K (hMap x) := by
          apply Subtype.ext; funext v; simp [H_poly]
        rw [h1, Homeomorph.symm_apply_apply] }⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.Split.CounitSphereExt.SimpApprox.Basic
