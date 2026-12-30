import HopfInvariantOne.Specs.SecOpsCosetCartanLiftObsSplit

/-!
# Polymorphic Relative-Boundary Nullhomotopy on `Δ^p`

Generalizes `CosetCartanLift.Obs.RelNull.Basic` to an arbitrary topological space `Z` and basepoint
`z₀ : Z`: given a continuous map `f : Δ^p → Z` (`p ≥ 1`) sending `∂Δ^p` to `z₀` whose induced sphere
map `fS : S^p → Z` is freely nullhomotopic to `const z₀`, constructs a nullhomotopy
`H : I × Δ^p → Z` relative to `∂Δ^p`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.RelNull

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMPiNSplit hiding emBasepoint
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftObsSplit

private lemma continuous_piecewise_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b)
    {f g : X → Y}
    (hf : ContinuousOn f {x | a x ≤ b x})
    (hg : ContinuousOn g {x | b x ≤ a x})
    (hfg : ∀ x, a x = b x → f x = g x) :
    Continuous (fun x => if a x ≤ b x then f x else g x) := by
  classical
  rw [continuous_iff_isClosed]
  intro s hs
  have h1 : IsClosed ({x | a x ≤ b x} ∩ (fun x => if a x ≤ b x then f x else g x) ⁻¹' s) := by
    have heq : {x | a x ≤ b x} ∩ (fun x => if a x ≤ b x then f x else g x) ⁻¹' s =
        {x | a x ≤ b x} ∩ f ⁻¹' s := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
      constructor <;> rintro ⟨hx, hxs⟩ <;> refine ⟨hx, ?_⟩
      · rwa [if_pos hx] at hxs
      · rwa [if_pos hx]
    rw [heq]
    exact hf.preimage_isClosed_of_isClosed (isClosed_le ha hb) hs
  have h2 : IsClosed ({x | b x ≤ a x} ∩ (fun x => if a x ≤ b x then f x else g x) ⁻¹' s) := by
    have heq : {x | b x ≤ a x} ∩ (fun x => if a x ≤ b x then f x else g x) ⁻¹' s =
        {x | b x ≤ a x} ∩ g ⁻¹' s := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
      constructor <;> rintro ⟨hx, hxs⟩ <;> refine ⟨hx, ?_⟩
      · by_cases h : a x ≤ b x
        · rw [if_pos h, hfg x (le_antisymm h hx)] at hxs; exact hxs
        · rwa [if_neg h] at hxs
      · by_cases h : a x ≤ b x
        · rw [if_pos h, hfg x (le_antisymm h hx)]; exact hxs
        · rwa [if_neg h]
    rw [heq]
    exact hg.preimage_isClosed_of_isClosed (isClosed_le hb ha) hs
  have hunion : (fun x => if a x ≤ b x then f x else g x) ⁻¹' s =
      ({x | a x ≤ b x} ∩ (fun x => if a x ≤ b x then f x else g x) ⁻¹' s) ∪
      ({x | b x ≤ a x} ∩ (fun x => if a x ≤ b x then f x else g x) ⁻¹' s) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · intro hx
      rcases le_total (a x) (b x) with h | h
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨h, hx⟩
    · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
  rw [hunion]
  exact h1.union h2

private noncomputable def unitMulTwo (s : unitInterval) : unitInterval :=
  ⟨min 1 (2 * (s : ℝ)),
    ⟨le_min zero_le_one (by linarith [s.2.1]), min_le_left _ _⟩⟩

private noncomputable def unitMulTwoSubOne (s : unitInterval) : unitInterval :=
  ⟨max 0 (2 * (s : ℝ) - 1),
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [s.2.2])⟩⟩

private lemma continuous_unitMulTwo : Continuous unitMulTwo :=
  Continuous.subtype_mk (continuous_const.min (continuous_const.mul continuous_subtype_val)) _

private lemma continuous_unitMulTwoSubOne : Continuous unitMulTwoSubOne :=
  Continuous.subtype_mk
    (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)) _

private noncomputable def concatHomotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H₁ H₂ : C(unitInterval × X, Y))
    (hmatch : ∀ x : X, H₁ (1, x) = H₂ (0, x)) :
    C(unitInterval × X, Y) where
  toFun p :=
    if (p.1 : ℝ) ≤ (1 / 2 : ℝ) then
      H₁ (unitMulTwo p.1, p.2)
    else
      H₂ (unitMulTwoSubOne p.1, p.2)
  continuous_toFun := by
    refine continuous_piecewise_le (continuous_subtype_val.comp continuous_fst) continuous_const
      ?_ ?_ ?_
    · exact (H₁.continuous.comp
        ((continuous_unitMulTwo.comp continuous_fst).prod_mk continuous_snd)).continuousOn
    · exact (H₂.continuous.comp
        ((continuous_unitMulTwoSubOne.comp continuous_fst).prod_mk continuous_snd)).continuousOn
    · intro p hp
      have hp' : (p.1 : ℝ) = 1 / 2 := hp
      have h1 : unitMulTwo p.1 = (1 : unitInterval) := by
        apply Subtype.ext; simp [unitMulTwo, hp']
      have h2 : unitMulTwoSubOne p.1 = (0 : unitInterval) := by
        apply Subtype.ext; simp [unitMulTwoSubOne, hp']
      rw [h1, h2, hmatch p.2]

private lemma concatHomotopy_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H₁ H₂ : C(unitInterval × X, Y)) (hmatch : ∀ x : X, H₁ (1, x) = H₂ (0, x)) (x : X) :
    concatHomotopy H₁ H₂ hmatch (0, x) = H₁ (0, x) := by
  dsimp [concatHomotopy]
  rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h0 : unitMulTwo 0 = 0 := by apply Subtype.ext; simp [unitMulTwo]
  rw [h0]

private lemma concatHomotopy_one {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H₁ H₂ : C(unitInterval × X, Y)) (hmatch : ∀ x : X, H₁ (1, x) = H₂ (0, x)) (x : X) :
    concatHomotopy H₁ H₂ hmatch (1, x) = H₂ (1, x) := by
  dsimp [concatHomotopy]
  rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
  have h1 : unitMulTwoSubOne 1 = 1 := by
    apply Subtype.ext; simp only [unitMulTwoSubOne, Set.Icc.coe_one]; norm_num
  rw [h1]

private lemma concatHomotopy_const {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H₁ H₂ : C(unitInterval × X, Y)) (hmatch : ∀ x : X, H₁ (1, x) = H₂ (0, x))
    {x : X} {y : Y} (h1 : ∀ s, H₁ (s, x) = y) (h2 : ∀ s, H₂ (s, x) = y) (s : unitInterval) :
    concatHomotopy H₁ H₂ hmatch (s, x) = y := by
  dsimp [concatHomotopy]; split_ifs
  · exact h1 _
  · exact h2 _

private noncomputable def radialScaleCoord {p : ℕ} (lam : ℝ) (t : StdSimplex p)
    (i : Fin (p + 1)) : ℝ :=
  (1 - lam) / (p + 1 : ℝ) + lam * (t.1 i : ℝ)

private lemma radialScaleCoord_nonneg {p : ℕ} {lam : ℝ} {t : StdSimplex p}
    (hlam : 0 ≤ lam) (hbound : lam * simplexRad t ≤ 1) (i : Fin (p + 1)) :
    0 ≤ radialScaleCoord lam t i := by
  unfold radialScaleCoord
  have hpos : (0 : ℝ) < (p + 1 : ℝ) := by positivity
  have hmin : simplexMin t ≤ (t.1 i : ℝ) := simplexMin_le_coord t i
  have hrad : (p + 1 : ℝ) * simplexMin t = 1 - simplexRad t := by unfold simplexRad; ring
  have hmul : lam * simplexMin t ≤ lam * (t.1 i : ℝ) := mul_le_mul_of_nonneg_left hmin hlam
  have hkey : (1 - lam) / (p + 1 : ℝ) + lam * simplexMin t =
      (1 - lam * simplexRad t) / (p + 1 : ℝ) := by
    field_simp [hpos.ne']; nlinarith [hrad]
  have hnn : 0 ≤ (1 - lam * simplexRad t) / (p + 1 : ℝ) := div_nonneg (by linarith) hpos.le
  linarith

private noncomputable def radialScaleFun {p : ℕ} (lam : ℝ) (t : StdSimplex p) :
    Fin (p + 1) → NNReal :=
  fun i => Real.toNNReal (radialScaleCoord lam t i)

private lemma radialScaleFun_sum_eq_one {p : ℕ} {lam : ℝ} {t : StdSimplex p}
    (hlam : 0 ≤ lam) (hbound : lam * simplexRad t ≤ 1) :
    ∑ i : Fin (p + 1), radialScaleFun lam t i = 1 := by
  ext
  simp only [NNReal.coe_sum, NNReal.coe_one, radialScaleFun]
  have hcoe : ∀ i : Fin (p + 1),
      (Real.toNNReal (radialScaleCoord lam t i) : ℝ) = radialScaleCoord lam t i :=
    fun i => Real.coe_toNNReal _ (radialScaleCoord_nonneg hlam hbound i)
  simp_rw [hcoe, radialScaleCoord, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htsum : ∑ i : Fin (p + 1), (t.1 i : ℝ) = 1 := by exact_mod_cast t.2
  rw [htsum, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  have hpos : (p + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hpos]

private noncomputable def radialScaleTotal {p : ℕ} (lam : ℝ) (t : StdSimplex p) : StdSimplex p := by
  classical
  exact if h : 0 ≤ lam ∧ lam * simplexRad t ≤ 1 then
    ⟨radialScaleFun lam t, radialScaleFun_sum_eq_one h.1 h.2⟩
  else
    t

private lemma radialScaleTotal_eq_of_valid {p : ℕ} {lam : ℝ} {t : StdSimplex p}
    (hlam : 0 ≤ lam) (hbound : lam * simplexRad t ≤ 1) :
    (radialScaleTotal lam t).1 = radialScaleFun lam t := by
  classical
  simp [radialScaleTotal, hlam, hbound]

private lemma radialScaleTotal_one {p : ℕ} (t : StdSimplex p) :
    radialScaleTotal 1 t = t := by
  have hbound : (1 : ℝ) * simplexRad t ≤ 1 := by rw [one_mul]; exact simplexRad_le_one t
  apply Subtype.ext
  rw [radialScaleTotal_eq_of_valid zero_le_one hbound]
  funext i; ext; simp [radialScaleFun, radialScaleCoord]

private lemma radialScaleTotal_mem_boundary {p : ℕ} {lam : ℝ} {t : StdSimplex p}
    (hlam : 0 ≤ lam) (heq : lam * simplexRad t = 1) :
    radialScaleTotal lam t ∈ stdSimplexBoundary p := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : Fin (p + 1) => (t.1 j : ℝ))
  refine ⟨i₀, ?_⟩
  rw [radialScaleTotal_eq_of_valid hlam (le_of_eq heq)]
  ext
  simp only [radialScaleFun, NNReal.coe_zero]
  have hval : radialScaleCoord lam t i₀ = 0 := by
    unfold radialScaleCoord
    have hpos : (p + 1 : ℝ) ≠ 0 := by positivity
    have hmin : simplexMin t = (t.1 i₀ : ℝ) := hi₀
    have hrad : (p + 1 : ℝ) * (t.1 i₀ : ℝ) = 1 - simplexRad t := by
      rw [← hmin]; unfold simplexRad; ring
    field_simp [hpos]; nlinarith [hrad, heq]
  rw [hval, Real.toNNReal_zero, NNReal.coe_zero]

private lemma continuousOn_radialScaleTotal {X : Type*} [TopologicalSpace X] {p : ℕ}
    {S : Set X} {lam : X → ℝ} {t : X → StdSimplex p}
    (hlam_cont : ContinuousOn lam S) (ht_cont : ContinuousOn t S)
    (hlam_nn : ∀ x ∈ S, 0 ≤ lam x)
    (hbound : ∀ x ∈ S, lam x * simplexRad (t x) ≤ 1) :
    ContinuousOn (fun x => radialScaleTotal (lam x) (t x)) S := by
  have hval : ContinuousOn (fun x => (radialScaleTotal (lam x) (t x)).1) S := by
    have hfun : ContinuousOn (fun x => radialScaleFun (lam x) (t x)) S := by
      rw [continuousOn_pi]
      intro i
      refine continuous_real_toNNReal.comp_continuousOn ?_
      have h1 : ContinuousOn (fun x => (1 - lam x) / (p + 1 : ℝ)) S :=
        (continuousOn_const.sub hlam_cont).div_const _
      have ht_i : Continuous (fun y : StdSimplex p => (y.1 i : ℝ)) :=
        NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)
      have h2 : ContinuousOn (fun x => lam x * ((t x).1 i : ℝ)) S :=
        hlam_cont.mul (ht_i.comp_continuousOn ht_cont)
      exact h1.add h2
    exact hfun.congr fun x hx => radialScaleTotal_eq_of_valid (hlam_nn x hx) (hbound x hx)
  exact continuousOn_iff_continuous_restrict.mpr
    (Continuous.subtype_mk (continuousOn_iff_continuous_restrict.mp hval) _)

private lemma descendToSphere {Z : Type} [TopologicalSpace Z] {p : ℕ} (hp : 1 ≤ p)
    (z₀ : Z) (f : C(StdSimplex p, Z))
    (hbdry : ∀ t : StdSimplex p, (∃ i : Fin (p + 1), t.1 i = 0) → f t = z₀) :
    ∃ fS : C(Sphere p, Z), fS.comp (stdSimplexToSphere p) = f := by
  haveI : CompactSpace (StdSimplex p) := compactSpace_stdSimplex p
  have hsurj : Function.Surjective (stdSimplexToSphere p) :=
    stdSimplexToSphere_surjective p hp
  have hclosed : IsClosedMap (stdSimplexToSphere p) :=
    (stdSimplexToSphere p).continuous.isClosedMap
  have hquot : Topology.IsQuotientMap (stdSimplexToSphere p) :=
    hclosed.isQuotientMap (stdSimplexToSphere p).continuous hsurj
  let fFun : Sphere p → Z := fun y => f (Classical.choose (hsurj y))
  have hf_comp : ∀ t : StdSimplex p, fFun (stdSimplexToSphere p t) = f t := by
    intro t
    dsimp [fFun]
    set t' := Classical.choose (hsurj (stdSimplexToSphere p t))
    have ht' : stdSimplexToSphere p t' = stdSimplexToSphere p t :=
      Classical.choose_spec (hsurj (stdSimplexToSphere p t))
    by_cases hbd : t ∈ stdSimplexBoundary p
    · have hbd' : t' ∈ stdSimplexBoundary p := by
        by_contra hnot
        have heq := stdSimplexToSphere_inj_off_boundary p hnot ht'
        exact hnot (heq ▸ hbd)
      rw [hbdry t' hbd', hbdry t hbd]
    · have heq := stdSimplexToSphere_inj_off_boundary p hbd ht'.symm
      rw [heq]
  have hf_cont : Continuous fFun := by
    rw [hquot.continuous_iff]
    have heq : fFun ∘ stdSimplexToSphere p = f := funext hf_comp
    rw [heq]; exact f.continuous
  exact ⟨⟨fFun, hf_cont⟩, ContinuousMap.ext hf_comp⟩

/-- Polymorphic relative-boundary nullhomotopy on `Δ^p` from a free sphere nullhomotopy. -/
theorem simplexRelNullOfFreeNull {Z : Type} [TopologicalSpace Z] {p : ℕ} (hp : 1 ≤ p)
    (z₀ : Z) (f : C(StdSimplex p, Z))
    (hbdry : ∀ t : StdSimplex p, (∃ i : Fin (p + 1), t.1 i = 0) → f t = z₀)
    (hfree : ∀ fS : C(Sphere p, Z), fS.comp (stdSimplexToSphere p) = f →
      ContinuousMap.Homotopic fS (ContinuousMap.const (Sphere p) z₀)) :
    ∃ H : C(unitInterval × StdSimplex p, Z),
      (∀ t : StdSimplex p, H (0, t) = f t) ∧
      (∀ t : StdSimplex p, H (1, t) = z₀) ∧
      (∀ (s : unitInterval) (t : StdSimplex p),
        (∃ i : Fin (p + 1), t.1 i = 0) → H (s, t) = z₀) := by
  obtain ⟨fS, hfS⟩ := descendToSphere hp z₀ f hbdry
  have hfS_apply : ∀ t : StdSimplex p, fS (stdSimplexToSphere p t) = f t :=
    fun t => congrArg (fun g : C(StdSimplex p, Z) => g t) hfS
  obtain ⟨G⟩ := hfree fS hfS
  have hG0 : ∀ y : Sphere p, G (0, y) = fS y := G.apply_zero
  have hG1 : ∀ y : Sphere p, G (1, y) = z₀ := G.apply_one
  have hv0_bdry : stdSimplexVertex0 p ∈ stdSimplexBoundary p := by
    refine ⟨Fin.last p, ?_⟩
    simp [stdSimplexVertex0, Fin.ext_iff, show p ≠ 0 by omega]
  have hG0_south : G (0, sphereSouth p) = z₀ := by
    rw [hG0, ← stdSimplexToSphere_boundary p (stdSimplexVertex0 p) hv0_bdry, hfS_apply]
    exact hbdry (stdSimplexVertex0 p) hv0_bdry
  have hG1_south : G (1, sphereSouth p) = z₀ := hG1 (sphereSouth p)
  let c : unitInterval × StdSimplex p → ℝ := fun q => 1 - (q.1 : ℝ) / 2
  have hc_cont : Continuous c :=
    continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)
  have hu_cont : Continuous (fun q : unitInterval × StdSimplex p => simplexRad q.2) :=
    (continuous_simplexRad p).comp continuous_snd
  have hc_pos : ∀ q : unitInterval × StdSimplex p, (0 : ℝ) < c q := fun q => by
    dsimp [c]; linarith [q.1.2.2]
  let H₁ : C(unitInterval × StdSimplex p, Z) :=
    { toFun := fun q =>
        if simplexRad q.2 ≤ c q then f (radialScaleTotal (1 / c q) q.2) else z₀
      continuous_toFun := by
        refine continuous_piecewise_le hu_cont hc_cont ?_ continuousOn_const ?_
        · refine f.continuous.comp_continuousOn ?_
          refine continuousOn_radialScaleTotal ?_ continuousOn_snd ?_ ?_
          · exact continuousOn_const.div hc_cont.continuousOn fun q _ => (hc_pos q).ne'
          · intro q _; exact div_nonneg zero_le_one (hc_pos q).le
          · intro q hq; rw [one_div, inv_mul_le_iff₀ (hc_pos q), mul_one]; exact hq
        · intro q hq
          have hmem : radialScaleTotal (1 / c q) q.2 ∈ stdSimplexBoundary p := by
            refine radialScaleTotal_mem_boundary (div_nonneg zero_le_one (hc_pos q).le) ?_
            rw [one_div, inv_mul_eq_one₀ (hc_pos q).ne']; exact hq.symm
          exact hbdry _ hmem }
  let collarTime : unitInterval × StdSimplex p → unitInterval := fun q =>
    ⟨min 1 (max 0 ((q.1 : ℝ) * (2 - 2 * simplexRad q.2))),
      ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩
  have hcollarTime_cont : Continuous collarTime := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.min (continuous_const.max
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_const.sub (continuous_const.mul hu_cont))))
  let H₂ : C(unitInterval × StdSimplex p, Z) :=
    { toFun := fun q =>
        if simplexRad q.2 ≤ (1 / 2 : ℝ) then
          G (q.1, stdSimplexToSphere p (radialScaleTotal 2 q.2))
        else
          G (collarTime q, sphereSouth p)
      continuous_toFun := by
        refine continuous_piecewise_le hu_cont continuous_const ?_ ?_ ?_
        · have hscale : ContinuousOn (fun q : unitInterval × StdSimplex p =>
              radialScaleTotal 2 q.2) {q | simplexRad q.2 ≤ (1 / 2 : ℝ)} :=
            continuousOn_radialScaleTotal continuousOn_const continuousOn_snd
              (fun _ _ => by norm_num) (fun q hq => by linarith [show simplexRad q.2 ≤ 1 / 2 from hq])
          exact G.continuous.comp_continuousOn
            (continuousOn_fst.prod ((stdSimplexToSphere p).continuous.comp_continuousOn hscale))
        · exact (G.continuous.comp (hcollarTime_cont.prod_mk continuous_const)).continuousOn
        · intro q hq
          have hmem : radialScaleTotal 2 q.2 ∈ stdSimplexBoundary p :=
            radialScaleTotal_mem_boundary (by norm_num) (by linarith)
          rw [stdSimplexToSphere_boundary p _ hmem]
          have hct : collarTime q = q.1 := by
            apply Subtype.ext
            have h2 : (2 : ℝ) - 2 * simplexRad q.2 = 1 := by linarith
            simp only [collarTime, h2, mul_one, max_eq_right q.1.2.1, min_eq_right q.1.2.2]
          rw [hct] }
  let retractTime : unitInterval × StdSimplex p → unitInterval := fun q =>
    ⟨(1 - (q.1 : ℝ)) * min 1 (2 - 2 * simplexRad q.2), by
      have h1 : 0 ≤ 1 - (q.1 : ℝ) := by linarith [q.1.2.2]
      have h2 : 1 - (q.1 : ℝ) ≤ 1 := by linarith [q.1.2.1]
      have h3 : 0 ≤ min (1 : ℝ) (2 - 2 * simplexRad q.2) :=
        le_min zero_le_one (by linarith [simplexRad_le_one q.2])
      have h4 : min (1 : ℝ) (2 - 2 * simplexRad q.2) ≤ 1 := min_le_left _ _
      exact ⟨mul_nonneg h1 h3, by nlinarith⟩⟩
  have hretractTime_cont : Continuous retractTime := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_const.min (continuous_const.sub (continuous_const.mul hu_cont)))
  let H₃ : C(unitInterval × StdSimplex p, Z) :=
    { toFun := fun q => G (retractTime q, sphereSouth p)
      continuous_toFun := G.continuous.comp (hretractTime_cont.prod_mk continuous_const) }
  have hmatch12 : ∀ t : StdSimplex p, H₁ (1, t) = H₂ (0, t) := by
    intro t; dsimp [H₁, H₂, c]
    have hc1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hc1]; split_ifs with h
    · have h12 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
      rw [h12, hG0, hfS_apply]
    · have hct : collarTime (0, t) = (0 : unitInterval) := by
        apply Subtype.ext; simp [collarTime]
      rw [hct, hG0_south]
  have hmatch23 : ∀ t : StdSimplex p, H₂ (1, t) = H₃ (0, t) := by
    intro t; dsimp [H₂, H₃]; split_ifs with h
    · have hrt : retractTime (0, t) = (1 : unitInterval) := by
        apply Subtype.ext
        simp only [retractTime, Set.Icc.coe_zero, sub_zero, one_mul, Set.Icc.coe_one]
        exact min_eq_left (by linarith)
      rw [hG1, hrt, hG1_south]
    · have hct : collarTime (1, t) = retractTime (0, t) := by
        apply Subtype.ext
        simp only [collarTime, retractTime, Set.Icc.coe_one, one_mul, Set.Icc.coe_zero, sub_zero]
        rw [max_eq_right (by linarith [simplexRad_le_one t])]
      rw [hct]
  let H₂₃ := concatHomotopy H₂ H₃ hmatch23
  have hmatch1_23 : ∀ t : StdSimplex p, H₁ (1, t) = H₂₃ (0, t) := fun t =>
    (hmatch12 t).trans (concatHomotopy_zero H₂ H₃ hmatch23 t).symm
  let H := concatHomotopy H₁ H₂₃ hmatch1_23
  refine ⟨H, ?_, ?_, ?_⟩
  · intro t; rw [concatHomotopy_zero]; dsimp [H₁, c]
    have hc0 : (1 : ℝ) - 0 / 2 = 1 := by norm_num
    rw [hc0, if_pos (simplexRad_le_one t), div_one, radialScaleTotal_one]
  · intro t; rw [concatHomotopy_one, concatHomotopy_one]; dsimp [H₃]
    have hrt : retractTime (1, t) = (0 : unitInterval) := by
      apply Subtype.ext; simp [retractTime]
    rw [hrt, hG0_south]
  · intro s t ht
    have hu1 : simplexRad t = 1 := (simplexRad_eq_one_iff t).mpr ht
    refine concatHomotopy_const H₁ H₂₃ hmatch1_23 ?_ ?_ s
    · intro r; dsimp [H₁, c]
      by_cases hle : simplexRad t ≤ 1 - (r : ℝ) / 2
      · rw [if_pos hle]
        have hr0 : (r : ℝ) = 0 := by linarith [r.2.1, hu1]
        have h1 : (1 : ℝ) / (1 - (r : ℝ) / 2) = 1 := by rw [hr0]; norm_num
        rw [h1, radialScaleTotal_one]; exact hbdry t ht
      · rw [if_neg hle]
    · intro r
      refine concatHomotopy_const H₂ H₃ hmatch23 ?_ ?_ r
      · intro r'; dsimp [H₂]; rw [if_neg (by linarith : ¬ simplexRad t ≤ 1 / 2)]
        have hct : collarTime (r', t) = (0 : unitInterval) := by
          apply Subtype.ext; simp [collarTime, hu1]
        rw [hct, hG0_south]
      · intro r'; dsimp [H₃]
        have hrt : retractTime (r', t) = (0 : unitInterval) := by
          apply Subtype.ext; simp [retractTime, hu1]
        rw [hrt, hG0_south]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.CPLift.NullHtpy.Obs.RelNull
