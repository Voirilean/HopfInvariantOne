import HopfInvariantOne.Impl.Cohomology.TwoCell.Topology

/-!
# Structure maps on the 2-cell complex

The radial retraction of the excision subspace onto the base sphere, the
resulting homotopy equivalence, and the excision identifications.
-/

namespace HopfInvariantOne.Impl.Cohomology.TwoCell

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open scoped Classical

variable {p : ℕ} {Y : Type} [TopologicalSpace Y]

/-- The closed outer part of the attached ball `{|x| ≥ a}`. -/
abbrev SD (p : ℕ) (a : ℝ) : Type :=
  {x : ClosedBall (p + 1) // a ≤ ‖x.1‖}

lemma mem_preimage_Aimg_inl (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (x : ClosedBall (p + 1)) :
    (Sum.inl x : ClosedBall (p + 1) ⊕ Y) ∈
        ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a) ↔ a ≤ ‖x.1‖ := by
  have h := Set.ext_iff.mp (preimage_Aimg f ha0 ha1) (Sum.inl x)
  simpa using h

lemma mem_preimage_Aimg_inr (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (y : Y) :
    (Sum.inr y : ClosedBall (p + 1) ⊕ Y) ∈
        ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a) := by
  have h := Set.ext_iff.mp (preimage_Aimg f ha0 ha1) (Sum.inr y)
  simpa using h

/-- Underlying equivalence between `q⁻¹(Aimg)` and `SD ⊕ Y`. -/
noncomputable def equiv_preimage_Aimg_sum (f : C(Sphere p, Y)) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a : Set (ClosedBall (p + 1) ⊕ Y)) ≃
      (SD p a ⊕ Y) where
  toFun s :=
    match h : s.1 with
    | Sum.inl x => Sum.inl ⟨x, (mem_preimage_Aimg_inl f ha0 ha1 x).mp (by simpa [h] using s.2)⟩
    | Sum.inr y => Sum.inr y
  invFun z :=
    match z with
    | Sum.inl x => ⟨Sum.inl x.1, (mem_preimage_Aimg_inl f ha0 ha1 x.1).mpr x.2⟩
    | Sum.inr y => ⟨Sum.inr y, mem_preimage_Aimg_inr f ha0 ha1 y⟩
  left_inv s := by
    rcases s with ⟨a', ha'⟩
    cases a' with
    | inl x => rfl
    | inr y => rfl
  right_inv z := by
    cases z with
    | inl x => rfl
    | inr y => rfl

lemma continuous_equiv_preimage_Aimg_sum (f : C(Sphere p, Y)) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) :
    Continuous (equiv_preimage_Aimg_sum (p := p) (Y := Y) f ha0 ha1) := by
  let e := equiv_preimage_Aimg_sum (p := p) (Y := Y) f ha0 ha1
  rw [continuous_iff_isClosed]
  intro C hC
  rcases (isClosed_sum_iff.mp hC) with ⟨hCD, hCY⟩
  -- `CD` is a closed set of the subtype `SD p a`; lift it to a closed set of `D`.
  let CD : Set (SD p a) := {x | Sum.inl x ∈ C}
  let CY : Set Y := {y | Sum.inr y ∈ C}
  have hCD' : IsClosed CD := hCD
  have hCY' : IsClosed CY := hCY
  obtain ⟨F, hFclosed, hCF⟩ := (isClosed_induced_iff (f := Subtype.val)).mp hCD'
  -- `F` is closed in `ClosedBall (p+1)` and `CD = Subtype.val ⁻¹' F`.
  have hF' : IsClosed (Sum.inl '' F ∪ Sum.inr '' CY :
      Set (ClosedBall (p + 1) ⊕ Y)) := by
    rw [isClosed_sum_iff]
    constructor
    · have h : Sum.inl ⁻¹' (Sum.inl '' F ∪ Sum.inr '' CY :
          Set (ClosedBall (p + 1) ⊕ Y)) = F := by ext x; simp
      rw [h]; exact hFclosed
    · have h : Sum.inr ⁻¹' (Sum.inl '' F ∪ Sum.inr '' CY :
          Set (ClosedBall (p + 1) ⊕ Y)) = CY := by ext y; simp
      rw [h]; exact hCY'
  have hpre : e.toFun ⁻¹' C = Subtype.val ⁻¹'
      (Sum.inl '' F ∪ Sum.inr '' CY : Set (ClosedBall (p + 1) ⊕ Y)) := by
    ext s
    rcases s with ⟨a', ha'⟩
    cases a' with
    | inl x =>
        have hxSD : a ≤ ‖x.1‖ := (mem_preimage_Aimg_inl f ha0 ha1 x).mp ha'
        change (Sum.inl (⟨x, hxSD⟩ : SD p a) ∈ C) ↔
          (Sum.inl x : ClosedBall (p + 1) ⊕ Y) ∈
            (Sum.inl '' F ∪ Sum.inr '' CY : Set (ClosedBall (p + 1) ⊕ Y))
        -- Membership of the subtype in CD is F membership.
        have hFmem : (Sum.inl (⟨x, hxSD⟩ : SD p a) ∈ C) ↔ x ∈ F := by
          have htmp : (⟨x, hxSD⟩ : SD p a) ∈ CD ↔ (⟨x, hxSD⟩ : SD p a) ∈
              (Subtype.val ⁻¹' F : Set (SD p a)) := by rw [hCF]
          simpa [CD] using htmp
        have hFmem' : (Sum.inl x : ClosedBall (p + 1) ⊕ Y) ∈
            (Sum.inl '' F ∪ Sum.inr '' CY : Set (ClosedBall (p + 1) ⊕ Y)) ↔ x ∈ F := by
          simp
        rw [hFmem, hFmem']
    | inr y =>
        change (Sum.inr y ∈ C) ↔
          (Sum.inr y : ClosedBall (p + 1) ⊕ Y) ∈
            (Sum.inl '' F ∪ Sum.inr '' CY : Set (ClosedBall (p + 1) ⊕ Y))
        have hCYmem : (Sum.inr y ∈ C) ↔ y ∈ CY := Iff.rfl
        have hCYmem' : (Sum.inr y : ClosedBall (p + 1) ⊕ Y) ∈
            (Sum.inl '' F ∪ Sum.inr '' CY : Set (ClosedBall (p + 1) ⊕ Y)) ↔ y ∈ CY := by
          simp
        rw [hCYmem, hCYmem']
  have hclosed : IsClosed (e.toFun ⁻¹' C) := by
    rw [hpre]
    exact hF'.preimage continuous_subtype_val
  exact hclosed

/-- Homeomorphism `q⁻¹(Aimg) ≅ SD ⊕ Y`. -/
noncomputable def homeomorph_preimage_Aimg_sum (f : C(Sphere p, Y)) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) [T2Space Y] [CompactSpace Y] :
    ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a : Set (ClosedBall (p + 1) ⊕ Y)) ≃ₜ
      (SD p a ⊕ Y) := by
  haveI : CompactSpace (ClosedBall (p + 1)) := compactSpace_closedBall p
  haveI : CompactSpace (Sphere p) := compactSpace_sphere p
  have hAclosed : IsClosed (Aimg f a) := isClosed_Aimg f ha0 ha1
  have hqcont : Continuous (Quot.mk (MappingConeRel f)) :=
    (isQuotientMap_quot_mk (r := MappingConeRel f)).continuous
  have hSclosed : IsClosed ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a) :=
    hAclosed.preimage hqcont
  have hScompact : IsCompact ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a) :=
    hSclosed.isCompact
  haveI : CompactSpace ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a : Set
      (ClosedBall (p + 1) ⊕ Y)) := isCompact_iff_compactSpace.mp hScompact
  have hcont := continuous_equiv_preimage_Aimg_sum (p := p) (Y := Y) f ha0 ha1
  exact Continuous.homeoOfEquivCompactToT2 (f := equiv_preimage_Aimg_sum f ha0 ha1) hcont


/-! ### The radial map `SD → S^p` and the retraction to the base sphere -/

lemma radialVec_norm (p : ℕ) {a : ℝ} (ha0 : 0 < a) (x : SD p a) :
    ‖(‖(x.1).1‖)⁻¹ • (x.1).1‖ = 1 := by
  have hpos : 0 < ‖(x.1).1‖ := lt_of_lt_of_le ha0 x.2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ (ne_of_gt hpos)]

noncomputable def radialSphere (p : ℕ) {a : ℝ} (ha0 : 0 < a) :
    C(SD p a, Sphere p) where
  toFun x :=
    ⟨(‖(x.1).1‖)⁻¹ • (x.1).1, by
      simpa [Metric.mem_sphere, dist_eq_norm] using radialVec_norm p ha0 x⟩
  continuous_toFun := by
    have h1 : Continuous (fun x : SD p a => ‖(x.1).1‖) :=
      continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)
    have h2 : Continuous (fun x : SD p a => (‖(x.1).1‖)⁻¹) :=
      h1.inv₀ (fun x => ne_of_gt (lt_of_lt_of_le ha0 x.2))
    have h3 : Continuous (fun x : SD p a => (x.1).1) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact Continuous.subtype_mk (h2.smul h3) (fun x => by
      simpa [Metric.mem_sphere, dist_eq_norm] using radialVec_norm p ha0 x)

lemma radialSphere_sb (p : ℕ) {a : ℝ} (ha0 : 0 < a)
    (s : Sphere p) (h : a ≤ ‖(sb p s).1‖) :
    radialSphere p ha0 ⟨sb p s, h⟩ = s := by
  apply Subtype.ext
  change (‖(sb p s).1‖)⁻¹ • (sb p s).1 = s.1
  rw [norm_sb_eq_one p s]
  simp [sb, sphereToClosedBall]

/-- Continuous map `SD ⊕ Y → Y` sending `x` to `f(radial x)` and fixing `Y`. -/
noncomputable def Gsum (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) :
    C(SD p a ⊕ Y, Y) where
  toFun z := Sum.elim (fun x : SD p a => f ((radialSphere p ha0) x)) id z
  continuous_toFun :=
    continuous_sumElim (f.continuous.comp (radialSphere p ha0).continuous) continuous_id

lemma Gsum_inl (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (x : SD p a) :
    Gsum f ha0 (Sum.inl x) = f ((radialSphere p ha0) x) := rfl

lemma Gsum_inr (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (y : Y) :
    Gsum f ha0 (Sum.inr y) = y := rfl

/-- The continuous map from `q⁻¹(Aimg)` to `Yset`, defined on the quotient pieces. -/
noncomputable def gS (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] :
    C(((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a :
        Set (ClosedBall (p + 1) ⊕ Y)), Yset f) :=
  (homeomorph_Y_Yset f).toContinuousMap.comp
    ((Gsum f ha0).comp (homeomorph_preimage_Aimg_sum f ha0 ha1).toContinuousMap)

lemma gS_inl (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] (x : ClosedBall (p + 1)) (hx : a ≤ ‖x.1‖) :
    (gS f ha0 ha1 ⟨Sum.inl x, (mem_preimage_Aimg_inl f ha0 ha1 x).mpr hx⟩).1 =
      (homeomorph_Y_Yset f) (f ((radialSphere p ha0) ⟨x, hx⟩)) := by
  -- unfold the definitions
  rfl

lemma gS_inr (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] (y : Y) :
    (gS f ha0 ha1 ⟨Sum.inr y, mem_preimage_Aimg_inr f ha0 ha1 y⟩).1 =
      (homeomorph_Y_Yset f) y := by
  rfl

/-! ### Evaluation of the retraction map `gS` -/

lemma homeomorph_preimage_Aimg_sum_apply (f : C(Sphere p, Y)) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) [T2Space Y] [CompactSpace Y]
    (s : ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a :
      Set (ClosedBall (p + 1) ⊕ Y))) :
    homeomorph_preimage_Aimg_sum f ha0 ha1 s = equiv_preimage_Aimg_sum f ha0 ha1 s := rfl

lemma equiv_preimage_Aimg_sum_inl (f : C(Sphere p, Y)) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (x : ClosedBall (p + 1)) (hx : a ≤ ‖x.1‖) :
    equiv_preimage_Aimg_sum f ha0 ha1
      ⟨Sum.inl x, (mem_preimage_Aimg_inl f ha0 ha1 x).mpr hx⟩ = Sum.inl ⟨x, hx⟩ := rfl

lemma equiv_preimage_Aimg_sum_inr (f : C(Sphere p, Y)) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (y : Y) :
    equiv_preimage_Aimg_sum f ha0 ha1
      ⟨Sum.inr y, mem_preimage_Aimg_inr f ha0 ha1 y⟩ = Sum.inr y := rfl

lemma gS_val (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y]
    (s : ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a :
      Set (ClosedBall (p + 1) ⊕ Y))) :
    (gS f ha0 ha1 s).1 =
      mappingConeInr f (Gsum f ha0
        (homeomorph_preimage_Aimg_sum f ha0 ha1 s)) := rfl

lemma Gsum_apply_inl (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a)
    (x : SD p a) :
    Gsum f ha0 (Sum.inl x) = f (radialSphere p ha0 x) := rfl

lemma Gsum_apply_inr (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a)
    (y : Y) : Gsum f ha0 (Sum.inr y) = y := rfl

lemma gS_eq_inl_value (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] (x : ClosedBall (p + 1)) (hx : a ≤ ‖x.1‖) :
    (gS f ha0 ha1
      ⟨Sum.inl x, (mem_preimage_Aimg_inl f ha0 ha1 x).mpr hx⟩).1 =
      mappingConeInr f (f (radialSphere p ha0 ⟨x, hx⟩)) := by
  rw [gS_val]
  simp only [homeomorph_preimage_Aimg_sum_apply, equiv_preimage_Aimg_sum_inl]
  rfl

lemma gS_eq_inr_value (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] (y : Y) :
    (gS f ha0 ha1 ⟨Sum.inr y, mem_preimage_Aimg_inr f ha0 ha1 y⟩).1 =
      mappingConeInr f y := by
  rw [gS_val]
  simp only [homeomorph_preimage_Aimg_sum_apply, equiv_preimage_Aimg_sum_inr]
  rfl

lemma radial_eq_of_eq_sb (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a)
    (hx : a ≤ ‖(sb p u).1‖) :
    radialSphere p ha0 ⟨sb p u, hx⟩ = u :=
  radialSphere_sb p ha0 u hx

lemma gS_eq_of_q_eq (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y]
    (s s' : ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a :
      Set (ClosedBall (p + 1) ⊕ Y)))
    (h : Quot.mk (MappingConeRel f) s.1 = Quot.mk (MappingConeRel f) s'.1) :
    gS f ha0 ha1 s = gS f ha0 ha1 s' := by
  have hval : (gS f ha0 ha1 s).1 = (gS f ha0 ha1 s').1 := by
    rw [gS_val, gS_val]
    suffices hY : Gsum f ha0 (homeomorph_preimage_Aimg_sum f ha0 ha1 s) =
        Gsum f ha0 (homeomorph_preimage_Aimg_sum f ha0 ha1 s') by
      rw [hY]
    rcases s with ⟨a1, hs1⟩
    rcases s' with ⟨a2, hs2⟩
    cases a1 with
    | inl x =>
        have hx : a ≤ ‖x.1‖ := (mem_preimage_Aimg_inl f ha0 ha1 x).mp hs1
        cases a2 with
        | inl x' =>
            have hx' : a ≤ ‖x'.1‖ := (mem_preimage_Aimg_inl f ha0 ha1 x').mp hs2
            rw [homeomorph_preimage_Aimg_sum_apply, homeomorph_preimage_Aimg_sum_apply,
              equiv_preimage_Aimg_sum_inl, equiv_preimage_Aimg_sum_inl]
            rw [Gsum_apply_inl, Gsum_apply_inl]
            have hxeq := (inl_eq_inl_iff f x x').mp h
            rcases hxeq with hEq | ⟨u, v, hu, hv, hf⟩
            · have hpt : (⟨x, hx⟩ : SD p a) = ⟨x', hx'⟩ := Subtype.ext hEq
              rw [hpt]
            · have hrad1 : radialSphere p ha0 ⟨x, hx⟩ = u := by
                have hSD : (⟨x, hx⟩ : SD p a) =
                    ⟨sb p u, by simpa [hu] using hx⟩ := Subtype.ext hu
                rw [hSD]
                exact radialSphere_sb p ha0 u (by simpa [hu] using hx)
              have hrad2 : radialSphere p ha0 ⟨x', hx'⟩ = v := by
                have hSD : (⟨x', hx'⟩ : SD p a) =
                    ⟨sb p v, by simpa [hv] using hx'⟩ := Subtype.ext hv
                rw [hSD]
                exact radialSphere_sb p ha0 v (by simpa [hv] using hx')
              rw [hrad1, hrad2, hf]
        | inr y =>
            rw [homeomorph_preimage_Aimg_sum_apply, homeomorph_preimage_Aimg_sum_apply,
              equiv_preimage_Aimg_sum_inl, equiv_preimage_Aimg_sum_inr]
            rw [Gsum_apply_inl, Gsum_apply_inr]
            rcases (inl_eq_inr_iff f x y).mp h with ⟨u, hxeq, hfu⟩
            have hx' : a ≤ ‖(sb p u).1‖ := by
              rw [← hxeq]; exact hx
            have hpt : (⟨x, hx⟩ : SD p a) = ⟨sb p u, hx'⟩ := Subtype.ext hxeq
            rw [hpt, radialSphere_sb p ha0 u hx', hfu]
    | inr y =>
        cases a2 with
        | inl x' =>
            have hx' : a ≤ ‖x'.1‖ := (mem_preimage_Aimg_inl f ha0 ha1 x').mp hs2
            rw [homeomorph_preimage_Aimg_sum_apply, homeomorph_preimage_Aimg_sum_apply,
              equiv_preimage_Aimg_sum_inr, equiv_preimage_Aimg_sum_inl]
            rw [Gsum_apply_inr, Gsum_apply_inl]
            rcases (inl_eq_inr_iff f x' y).mp h.symm with ⟨u, hxeq, hfu⟩
            have hx'' : a ≤ ‖(sb p u).1‖ := by
              rw [← hxeq]; exact hx'
            have hpt : (⟨x', hx'⟩ : SD p a) = ⟨sb p u, hx''⟩ := Subtype.ext hxeq
            rw [hpt, radialSphere_sb p ha0 u hx'', hfu]
        | inr y' =>
            rw [homeomorph_preimage_Aimg_sum_apply, homeomorph_preimage_Aimg_sum_apply,
              equiv_preimage_Aimg_sum_inr, equiv_preimage_Aimg_sum_inr]
            rw [Gsum_apply_inr, Gsum_apply_inr]
            have hy : y = y' := (inr_eq_inr_iff f y y').mp h
            rw [hy]
  exact Subtype.ext hval

/-! ### The retraction of `Aimg` onto `Yset` is actually constructed as a lift -/

lemma t1Space_quot_mk (f : C(Sphere p, Y)) [T2Space Y] :
    T1Space (MappingCone f) where
  t1 z := by
    obtain ⟨c, rfl⟩ := Quot.exists_rep z
    have hsingle : IsClosed ({c} : Set (ClosedBall (p + 1) ⊕ Y)) := isClosed_singleton
    have h := (isClosedMap_quot_mk f) {c} hsingle
    simpa [Set.image_singleton] using h

lemma compactSpace_preimage_of_isClosed (f : C(Sphere p, Y)) [CompactSpace Y]
    {A : Set (MappingCone f)} (hA : IsClosed A) :
    CompactSpace ((Quot.mk (MappingConeRel f)) ⁻¹' A :
      Set (ClosedBall (p + 1) ⊕ Y)) := by
  haveI : CompactSpace (ClosedBall (p + 1)) := compactSpace_closedBall p
  have hqcont : Continuous (Quot.mk (MappingConeRel f)) :=
    (isQuotientMap_quot_mk (r := MappingConeRel f)).continuous
  have hSclosed : IsClosed ((Quot.mk (MappingConeRel f)) ⁻¹' A :
      Set (ClosedBall (p + 1) ⊕ Y)) := hA.preimage hqcont
  exact isCompact_iff_compactSpace.mp hSclosed.isCompact

lemma surjective_quot_preimage (f : C(Sphere p, Y)) (A : Set (MappingCone f)) :
    Function.Surjective (fun s : ((Quot.mk (MappingConeRel f)) ⁻¹' A :
      Set (ClosedBall (p + 1) ⊕ Y)) =>
      (⟨Quot.mk (MappingConeRel f) s.1, s.2⟩ : A)) := by
  intro z
  obtain ⟨a, ha⟩ := Quot.exists_rep z.1
  have haA : Quot.mk (MappingConeRel f) a ∈ A := by
    rw [ha]; exact z.2
  refine ⟨⟨a, haA⟩, ?_⟩
  exact Subtype.ext ha

/-- A continuous retraction `Aimg ≅ Yset` (constructed by lifting through the quotient). -/
theorem exists_rho (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] :
    ∃ rho : {z : MappingCone f // z ∈ Aimg f a} →
        {z : MappingCone f // z ∈ Yset f}, Continuous rho ∧
      ∀ s : ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a :
        Set (ClosedBall (p + 1) ⊕ Y)),
        rho ⟨Quot.mk (MappingConeRel f) s.1, s.2⟩ = gS f ha0 ha1 s := by
  let A : Set (MappingCone f) := Aimg f a
  have hAclosed : IsClosed A := isClosed_Aimg f ha0 ha1
  let S : Set (ClosedBall (p + 1) ⊕ Y) :=
    (Quot.mk (MappingConeRel f)) ⁻¹' A
  haveI : CompactSpace S := compactSpace_preimage_of_isClosed f hAclosed
  let qA : S → A := fun s => ⟨Quot.mk (MappingConeRel f) s.1, s.2⟩
  have hqAcont : Continuous qA := by
    have h1 : Continuous (fun s : S => Quot.mk (MappingConeRel f) s.1) :=
      (isQuotientMap_quot_mk (r := MappingConeRel f)).continuous.comp continuous_subtype_val
    exact Continuous.subtype_mk h1 (fun s => s.2)
  have hqAclosed : IsClosedMap qA := isClosedMap_quot_preimage f hAclosed
  have hqAsurj : Function.Surjective qA := surjective_quot_preimage f A
  haveI : T1Space (MappingCone f) := t1Space_quot_mk f
  have hfibcompact : ∀ z : A, IsCompact (qA ⁻¹' {z}) := by
    intro z
    have hclosed : IsClosed (qA ⁻¹' {z}) :=
      isClosed_singleton.preimage hqAcont
    exact hclosed.isCompact
  let g : PUnit × S → {z : MappingCone f // z ∈ Yset f} :=
    fun pt => gS f ha0 ha1 pt.2
  have hgcont : Continuous g :=
    (gS f ha0 ha1).continuous.comp continuous_snd
  have hconst : ∀ (x : PUnit) (s s' : S), qA s = qA s' → g (x, s) = g (x, s') := by
    intro x s s' hq
    have hq' : Quot.mk (MappingConeRel f) s.1 = Quot.mk (MappingConeRel f) s'.1 :=
      congrArg Subtype.val hq
    exact gS_eq_of_q_eq f ha0 ha1 s s' hq'
  obtain ⟨h, hhcont, hhwell⟩ := exists_continuous_lift_prod qA hqAcont hqAclosed
    hqAsurj hfibcompact g hgcont hconst
  let rho : {z : MappingCone f // z ∈ Aimg f a} →
      {z : MappingCone f // z ∈ Yset f} := fun z => h (PUnit.unit, z)
  have hrho : Continuous rho := by
    have hcontPair : Continuous (fun z : {z : MappingCone f // z ∈ Aimg f a} =>
        (PUnit.unit, (z : A))) :=
      Continuous.prod_mk continuous_const continuous_id
    exact hhcont.comp hcontPair
  refine ⟨rho, hrho, ?_⟩
  intro s
  exact hhwell PUnit.unit s

/-! ### The chosen retraction and the inclusion of the base sphere -/

noncomputable def rho (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] :
    {z : MappingCone f // z ∈ Aimg f a} → {z : MappingCone f // z ∈ Yset f} :=
  Classical.choose (exists_rho f ha0 ha1)

lemma rho_continuous (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] :
    Continuous (rho f ha0 ha1) :=
  (Classical.choose_spec (exists_rho f ha0 ha1)).1

lemma rho_apply_q (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y]
    (s : ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a :
      Set (ClosedBall (p + 1) ⊕ Y))) :
    rho f ha0 ha1 ⟨Quot.mk (MappingConeRel f) s.1, s.2⟩ = gS f ha0 ha1 s :=
  (Classical.choose_spec (exists_rho f ha0 ha1)).2 s

noncomputable def inclAY (f : C(Sphere p, Y)) (a : ℝ) :
    C({z : MappingCone f // z ∈ Yset f}, {z : MappingCone f // z ∈ Aimg f a}) where
  toFun z := ⟨z.1, Or.inl z.2⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_subtype_val : Continuous
        (Subtype.val : {z : MappingCone f // z ∈ Yset f} → MappingCone f))
      (fun z => Or.inl z.2)

lemma rho_comp_incl (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] (z : {z : MappingCone f // z ∈ Yset f}) :
    rho f ha0 ha1 (inclAY f a z) = z := by
  rcases z with ⟨z, hz⟩
  rcases hz with ⟨y, rfl⟩
  let s : ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a :
      Set (ClosedBall (p + 1) ⊕ Y)) :=
    ⟨Sum.inr y, mem_preimage_Aimg_inr f ha0 ha1 y⟩
  have hqA : (⟨Quot.mk (MappingConeRel f) s.1, s.2⟩ :
      {z : MappingCone f // z ∈ Aimg f a}) = inclAY f a
      ⟨mappingConeInr f y, ⟨y, rfl⟩⟩ := by
    apply Subtype.ext
    dsimp [s, inclAY, mappingConeInr]
  rw [← hqA, rho_apply_q]
  apply Subtype.ext
  rw [gS_eq_inr_value]

lemma rho_comp_incl_continuousMap (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] :
    (⟨rho f ha0 ha1, rho_continuous f ha0 ha1⟩ :
      C({z : MappingCone f // z ∈ Aimg f a}, {z : MappingCone f // z ∈ Yset f})).comp
      (inclAY f a) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro z
  exact rho_comp_incl f ha0 ha1 z

/-! ### The radial homotopy on `Aimg` -/

lemma norm_le_one_closedBall {p : ℕ} (x : ClosedBall (p + 1)) : ‖x.1‖ ≤ 1 := by
  have hx := x.2
  simp only [Metric.mem_closedBall, dist_eq_norm] at hx
  simpa using hx

/-- Radial interpolation coefficient at time `t` and radius `r`: `(1-t) + t/r`. -/
noncomputable def scaleCoeff (t : unitInterval) (r : ℝ) : ℝ :=
  (1 - (t : ℝ)) + (t : ℝ) * r⁻¹

lemma scaleCoeff_mul (t : unitInterval) {r : ℝ} (hr : r ≠ 0) :
    scaleCoeff t r * r = (1 - (t : ℝ)) * r + (t : ℝ) := by
  unfold scaleCoeff
  field_simp [hr]

lemma scaleCoeff_nonneg (t : unitInterval) {r : ℝ} (hr : 0 < r) :
    0 ≤ scaleCoeff t r := by
  unfold scaleCoeff
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hinv : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  have h1 : 0 ≤ 1 - (t : ℝ) := by linarith
  exact add_nonneg h1 (mul_nonneg ht0 hinv)

lemma scaled_norm_ge (p : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (t : unitInterval) (x : SD p a) :
    a ≤ scaleCoeff t ‖(x.1).1‖ * ‖(x.1).1‖ := by
  have hr : a ≤ ‖(x.1).1‖ := x.2
  have hrpos : 0 < ‖(x.1).1‖ := lt_of_lt_of_le ha0 hr
  have hr1 : ‖(x.1).1‖ ≤ 1 := norm_le_one_closedBall x.1
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  rw [scaleCoeff_mul t (ne_of_gt hrpos)]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hr),
    mul_nonneg ht0 (sub_nonneg.mpr ha1)]

lemma scaled_norm_le (p : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (t : unitInterval) (x : SD p a) :
    ‖scaleCoeff t ‖(x.1).1‖ • (x.1).1‖ ≤ 1 := by
  have hrpos : 0 < ‖(x.1).1‖ := lt_of_lt_of_le ha0 x.2
  have hr1 : ‖(x.1).1‖ ≤ 1 := norm_le_one_closedBall x.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (scaleCoeff_nonneg t hrpos),
    scaleCoeff_mul t (ne_of_gt hrpos)]
  have hprod : (1 - (t : ℝ)) * (‖(x.1).1‖ - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  nlinarith

noncomputable def scaledClosedBall (p : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    C(unitInterval × SD p a, ClosedBall (p + 1)) where
  toFun pt :=
    ⟨scaleCoeff pt.1 ‖(pt.2.1).1‖ • (pt.2.1).1, by
      have hle : ‖scaleCoeff pt.1 ‖(pt.2.1).1‖ • (pt.2.1).1‖ ≤ 1 :=
        scaled_norm_le p ha0 ha1 pt.1 pt.2
      simpa [Metric.mem_closedBall, dist_eq_norm] using hle⟩
  continuous_toFun := by
    have hx : Continuous (fun pt : unitInterval × SD p a => (pt.2.1).1) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have hr : Continuous (fun pt : unitInterval × SD p a => ‖(pt.2.1).1‖) :=
      continuous_norm.comp hx
    have hrne : ∀ pt : unitInterval × SD p a, ‖(pt.2.1).1‖ ≠ 0 := fun pt =>
      ne_of_gt (lt_of_lt_of_le ha0 pt.2.2)
    have hrinv : Continuous (fun pt : unitInterval × SD p a => (‖(pt.2.1).1‖)⁻¹) :=
      hr.inv₀ hrne
    have ht : Continuous (fun pt : unitInterval × SD p a => (pt.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hscale : Continuous (fun pt : unitInterval × SD p a =>
        scaleCoeff pt.1 ‖(pt.2.1).1‖) := by
      unfold scaleCoeff
      exact (continuous_const.sub ht).add (ht.mul hrinv)
    have hvec : Continuous (fun pt : unitInterval × SD p a =>
        scaleCoeff pt.1 ‖(pt.2.1).1‖ • (pt.2.1).1) := hscale.smul hx
    exact Continuous.subtype_mk hvec (fun pt => by
      have hle : ‖scaleCoeff pt.1 ‖(pt.2.1).1‖ • (pt.2.1).1‖ ≤ 1 :=
        scaled_norm_le p ha0 ha1 pt.1 pt.2
      simpa [Metric.mem_closedBall, dist_eq_norm] using hle)

lemma scaledClosedBall_zero (p : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (x : SD p a) :
    scaledClosedBall p ha0 ha1 (0, x) = x.1 := by
  apply Subtype.ext
  change scaleCoeff 0 ‖(x.1).1‖ • (x.1).1 = (x.1).1
  have h0 : scaleCoeff (0 : unitInterval) ‖(x.1).1‖ = 1 := by
    unfold scaleCoeff; simp
  rw [h0, one_smul]

lemma scaledClosedBall_one (p : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (x : SD p a) :
    scaledClosedBall p ha0 ha1 (1, x) = sb p (radialSphere p ha0 x) := by
  apply Subtype.ext
  change scaleCoeff 1 ‖(x.1).1‖ • (x.1).1 = (sb p (radialSphere p ha0 x)).1
  have h1 : scaleCoeff (1 : unitInterval) ‖(x.1).1‖ = (‖(x.1).1‖)⁻¹ := by
    unfold scaleCoeff; simp
  rw [h1]
  rfl

lemma scaledClosedBall_boundary (p : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (s : Sphere p) (h : a ≤ ‖(sb p s).1‖) :
    scaledClosedBall p ha0 ha1 (0, ⟨sb p s, h⟩) = sb p s :=
  scaledClosedBall_zero p ha0 ha1 ⟨sb p s, h⟩

lemma scaledClosedBall_boundary_one (p : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (s : Sphere p) (h : a ≤ ‖(sb p s).1‖) :
    scaledClosedBall p ha0 ha1 (1, ⟨sb p s, h⟩) = sb p s := by
  rw [scaledClosedBall_one]
  have hr : radialSphere p ha0 ⟨sb p s, h⟩ = s := radialSphere_sb p ha0 s h
  rw [hr]

lemma scaled_norm_eq (p : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (t : unitInterval) (x : SD p a) :
    ‖(scaledClosedBall p ha0 ha1 (t, x)).1‖ =
      scaleCoeff t ‖(x.1).1‖ * ‖(x.1).1‖ := by
  have hrpos : 0 < ‖(x.1).1‖ := lt_of_lt_of_le ha0 x.2
  change ‖scaleCoeff t ‖(x.1).1‖ • (x.1).1‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (scaleCoeff_nonneg t hrpos)]

lemma scaledClosedBall_boundary_any (p : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (t : unitInterval) (s : Sphere p) (h : a ≤ ‖(sb p s).1‖) :
    scaledClosedBall p ha0 ha1 (t, ⟨sb p s, h⟩) = sb p s := by
  apply Subtype.ext
  change scaleCoeff t ‖(sb p s).1‖ • (sb p s).1 = (sb p s).1
  rw [norm_sb_eq_one p s]
  have hc : scaleCoeff t 1 = 1 := by
    unfold scaleCoeff; ring
  rw [hc, one_smul]

/-- The first piece of the homotopy: inside the attached ball. -/
noncomputable def gL (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    C(unitInterval × SD p a, {z : MappingCone f // z ∈ Aimg f a}) where
  toFun pt :=
    ⟨mappingConeInl f (scaledClosedBall p ha0 ha1 pt),
      (mem_Aimg_iff_of_inl f ha0 ha1 (scaledClosedBall p ha0 ha1 pt)).mpr (by
        rw [scaled_norm_eq p ha0 ha1]
        exact scaled_norm_ge p ha0 ha1 pt.1 pt.2)⟩
  continuous_toFun := by
    have hcont : Continuous (fun pt : unitInterval × SD p a =>
        mappingConeInl f (scaledClosedBall p ha0 ha1 pt)) :=
      (mappingConeInl f).continuous.comp (scaledClosedBall p ha0 ha1).continuous
    exact Continuous.subtype_mk hcont (fun pt => by
      rw [mem_Aimg_iff_of_inl f ha0 ha1]
      rw [scaled_norm_eq p ha0 ha1]
      exact scaled_norm_ge p ha0 ha1 pt.1 pt.2)

/-- The second piece of the homotopy: the fixed base sphere. -/
noncomputable def gR (f : C(Sphere p, Y)) (a : ℝ) :
    C(unitInterval × Y, {z : MappingCone f // z ∈ Aimg f a}) where
  toFun pt := ⟨mappingConeInr f pt.2, Or.inl ⟨pt.2, rfl⟩⟩
  continuous_toFun :=
    Continuous.subtype_mk ((mappingConeInr f).continuous.comp continuous_snd)
      (fun pt => Or.inl ⟨pt.2, rfl⟩)

/-- Continuous map on `unitInterval × q⁻¹(Aimg)` used to build the radial homotopy. -/
noncomputable def gHom (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] :
    C(unitInterval × ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a :
        Set (ClosedBall (p + 1) ⊕ Y)),
      {z : MappingCone f // z ∈ Aimg f a}) := by
  let eD : unitInterval × ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a :
      Set (ClosedBall (p + 1) ⊕ Y)) ≃ₜ unitInterval × (SD p a ⊕ Y) :=
    Homeomorph.prodCongr (Homeomorph.refl unitInterval)
      (homeomorph_preimage_Aimg_sum f ha0 ha1)
  let e := eD.trans Homeomorph.prodSumDistrib
  let G : C((unitInterval × SD p a) ⊕ (unitInterval × Y),
      {z : MappingCone f // z ∈ Aimg f a}) :=
    ⟨Sum.elim (gL f ha0 ha1) (gR f a),
      continuous_sumElim (gL f ha0 ha1).continuous (gR f a).continuous⟩
  exact G.comp e.toContinuousMap

lemma gHom_apply_inl (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] (t : unitInterval) (x : ClosedBall (p + 1))
    (hx : a ≤ ‖x.1‖) :
    gHom f ha0 ha1 (t, ⟨Sum.inl x, (mem_preimage_Aimg_inl f ha0 ha1 x).mpr hx⟩) =
      gL f ha0 ha1 (t, ⟨x, hx⟩) := by
  dsimp [gHom]
  rfl

lemma gHom_apply_inr (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] (t : unitInterval) (y : Y) :
    gHom f ha0 ha1 (t, ⟨Sum.inr y, mem_preimage_Aimg_inr f ha0 ha1 y⟩) =
      gR f a (t, y) := by
  dsimp [gHom]
  rfl

lemma gL_val (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (pt : unitInterval × SD p a) :
    (gL f ha0 ha1 pt).1 =
      mappingConeInl f (scaledClosedBall p ha0 ha1 pt) := rfl

lemma gR_val (f : C(Sphere p, Y)) (a : ℝ) (pt : unitInterval × Y) :
    (gR f a pt).1 = mappingConeInr f pt.2 := rfl

lemma gHom_eq_of_q_eq (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] (t : unitInterval)
    (s s' : ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a :
      Set (ClosedBall (p + 1) ⊕ Y)))
    (h : Quot.mk (MappingConeRel f) s.1 = Quot.mk (MappingConeRel f) s'.1) :
    gHom f ha0 ha1 (t, s) = gHom f ha0 ha1 (t, s') := by
  rcases s with ⟨a1, hs1⟩
  rcases s' with ⟨a2, hs2⟩
  cases a1 with
  | inl x =>
      have hx : a ≤ ‖x.1‖ := (mem_preimage_Aimg_inl f ha0 ha1 x).mp hs1
      cases a2 with
      | inl x' =>
          have hx' : a ≤ ‖x'.1‖ := (mem_preimage_Aimg_inl f ha0 ha1 x').mp hs2
          rw [gHom_apply_inl, gHom_apply_inl]
          rcases (inl_eq_inl_iff f x x').mp h with hEq | ⟨u, v, hu, hv, hf⟩
          · have hpt : (⟨x, hx⟩ : SD p a) = ⟨x', hx'⟩ := Subtype.ext hEq
            rw [hpt]
          · apply Subtype.ext
            rw [gL_val, gL_val]
            change (Quot.mk (MappingConeRel f) (Sum.inl
              (scaledClosedBall p ha0 ha1 (t, ⟨x, hx⟩)))) =
              Quot.mk (MappingConeRel f) (Sum.inl
              (scaledClosedBall p ha0 ha1 (t, ⟨x', hx'⟩)))
            have hsx : scaledClosedBall p ha0 ha1 (t, ⟨x, hx⟩) = sb p u := by
              have hpt : (⟨x, hx⟩ : SD p a) =
                  ⟨sb p u, by simpa [hu] using hx⟩ := Subtype.ext hu
              rw [hpt]
              exact scaledClosedBall_boundary_any p ha0 ha1 t u _
            have hsx' : scaledClosedBall p ha0 ha1 (t, ⟨x', hx'⟩) = sb p v := by
              have hpt : (⟨x', hx'⟩ : SD p a) =
                  ⟨sb p v, by simpa [hv] using hx'⟩ := Subtype.ext hv
              rw [hpt]
              exact scaledClosedBall_boundary_any p ha0 ha1 t v _
            rw [hsx, hsx']
            exact (inl_eq_inl_iff f (sb p u) (sb p v)).mpr
              (Or.inr ⟨u, v, rfl, rfl, hf⟩)
      | inr y =>
          rw [gHom_apply_inl, gHom_apply_inr]
          apply Subtype.ext
          rw [gL_val, gR_val]
          rcases (inl_eq_inr_iff f x y).mp h with ⟨u, hu, hfu⟩
          have hsx : scaledClosedBall p ha0 ha1 (t, ⟨x, hx⟩) = sb p u := by
            have hpt : (⟨x, hx⟩ : SD p a) =
                ⟨sb p u, by simpa [hu] using hx⟩ := Subtype.ext hu
            rw [hpt]
            exact scaledClosedBall_boundary_any p ha0 ha1 t u _
          have hxc : mappingConeInl f (scaledClosedBall p ha0 ha1 (t, ⟨x, hx⟩)) =
              mappingConeInr f y := by
            rw [hsx, ← hfu]
            exact inl_boundary_eq_inr f u
          simpa using hxc
  | inr y =>
      cases a2 with
      | inl x' =>
          have hx' : a ≤ ‖x'.1‖ := (mem_preimage_Aimg_inl f ha0 ha1 x').mp hs2
          rw [gHom_apply_inr, gHom_apply_inl]
          apply Subtype.ext
          rw [gL_val, gR_val]
          rcases (inl_eq_inr_iff f x' y).mp h.symm with ⟨u, hu, hfu⟩
          have hsx : scaledClosedBall p ha0 ha1 (t, ⟨x', hx'⟩) = sb p u := by
            have hpt : (⟨x', hx'⟩ : SD p a) =
                ⟨sb p u, by simpa [hu] using hx'⟩ := Subtype.ext hu
            rw [hpt]
            exact scaledClosedBall_boundary_any p ha0 ha1 t u _
          have hxc : mappingConeInr f y =
              mappingConeInl f (scaledClosedBall p ha0 ha1 (t, ⟨x', hx'⟩)) := by
            rw [hsx, ← hfu]
            exact (inl_boundary_eq_inr f u).symm
          simpa using hxc
      | inr y' =>
          rw [gHom_apply_inr, gHom_apply_inr]
          have hy : y = y' := (inr_eq_inr_iff f y y').mp h
          rw [hy]

/-- Existence of a continuous lift of `gHom` to `unitInterval × Aimg`. -/
theorem exists_homotopyLift (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] :
    ∃ H : unitInterval × {z : MappingCone f // z ∈ Aimg f a} →
        {z : MappingCone f // z ∈ Aimg f a},
      Continuous H ∧
      ∀ (t : unitInterval) (s : ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a :
        Set (ClosedBall (p + 1) ⊕ Y))),
        H (t, ⟨Quot.mk (MappingConeRel f) s.1, s.2⟩) = gHom f ha0 ha1 (t, s) := by
  let A : Set (MappingCone f) := Aimg f a
  have hAclosed : IsClosed A := isClosed_Aimg f ha0 ha1
  let S : Set (ClosedBall (p + 1) ⊕ Y) :=
    (Quot.mk (MappingConeRel f)) ⁻¹' A
  haveI : CompactSpace S := compactSpace_preimage_of_isClosed f hAclosed
  let qA : S → A := fun s => ⟨Quot.mk (MappingConeRel f) s.1, s.2⟩
  have hqAcont : Continuous qA := by
    have h1 : Continuous (fun s : S => Quot.mk (MappingConeRel f) s.1) :=
      (isQuotientMap_quot_mk (r := MappingConeRel f)).continuous.comp continuous_subtype_val
    exact Continuous.subtype_mk h1 (fun s => s.2)
  have hqAclosed : IsClosedMap qA := isClosedMap_quot_preimage f hAclosed
  have hqAsurj : Function.Surjective qA := surjective_quot_preimage f A
  haveI : T1Space (MappingCone f) := t1Space_quot_mk f
  have hfibcompact : ∀ z : A, IsCompact (qA ⁻¹' {z}) := by
    intro z
    have hclosed : IsClosed (qA ⁻¹' {z}) :=
      isClosed_singleton.preimage hqAcont
    exact hclosed.isCompact
  have hconst : ∀ (t : unitInterval) (s s' : S), qA s = qA s' →
      gHom f ha0 ha1 (t, s) = gHom f ha0 ha1 (t, s') := by
    intro t s s' hq
    have hq' : Quot.mk (MappingConeRel f) s.1 = Quot.mk (MappingConeRel f) s'.1 :=
      congrArg Subtype.val hq
    exact gHom_eq_of_q_eq f ha0 ha1 t s s' hq'
  exact exists_continuous_lift_prod qA hqAcont hqAclosed hqAsurj hfibcompact
    (gHom f ha0 ha1) (gHom f ha0 ha1).continuous hconst

noncomputable def Hlift (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] :
    unitInterval × {z : MappingCone f // z ∈ Aimg f a} →
      {z : MappingCone f // z ∈ Aimg f a} :=
  Classical.choose (exists_homotopyLift f ha0 ha1)

lemma Hlift_continuous (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] : Continuous (Hlift f ha0 ha1) :=
  (Classical.choose_spec (exists_homotopyLift f ha0 ha1)).1

lemma Hlift_apply_q (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] (t : unitInterval)
    (s : ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a :
      Set (ClosedBall (p + 1) ⊕ Y))) :
    Hlift f ha0 ha1 (t, ⟨Quot.mk (MappingConeRel f) s.1, s.2⟩) =
      gHom f ha0 ha1 (t, s) :=
  (Classical.choose_spec (exists_homotopyLift f ha0 ha1)).2 t s

lemma gHom_zero_apply_q (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y]
    (s : ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a :
      Set (ClosedBall (p + 1) ⊕ Y))) :
    gHom f ha0 ha1 (0, s) =
      (⟨Quot.mk (MappingConeRel f) s.1, s.2⟩ :
        {z : MappingCone f // z ∈ Aimg f a}) := by
  rcases s with ⟨a1, hs⟩
  cases a1 with
  | inl x =>
      have hx : a ≤ ‖x.1‖ := (mem_preimage_Aimg_inl f ha0 ha1 x).mp hs
      rw [gHom_apply_inl]
      apply Subtype.ext
      rw [gL_val]
      change (mappingConeInl f) (scaledClosedBall p ha0 ha1 (0, ⟨x, hx⟩)) =
        Quot.mk (MappingConeRel f) (Sum.inl x)
      rw [scaledClosedBall_zero]
      rfl
  | inr y =>
      rw [gHom_apply_inr]
      apply Subtype.ext
      rw [gR_val]
      rfl

lemma gHom_one_apply_q (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y]
    (s : ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a :
      Set (ClosedBall (p + 1) ⊕ Y))) :
    gHom f ha0 ha1 (1, s) =
      inclAY f a (rho f ha0 ha1 ⟨Quot.mk (MappingConeRel f) s.1, s.2⟩) := by
  rcases s with ⟨a1, hs⟩
  cases a1 with
  | inl x =>
      have hx : a ≤ ‖x.1‖ := (mem_preimage_Aimg_inl f ha0 ha1 x).mp hs
      rw [gHom_apply_inl]
      apply Subtype.ext
      rw [gL_val]
      change (mappingConeInl f) (scaledClosedBall p ha0 ha1 (1, ⟨x, hx⟩)) =
        (rho f ha0 ha1 ⟨Quot.mk (MappingConeRel f) (Sum.inl x), hs⟩).1
      rw [scaledClosedBall_one]
      let s0 : ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a :
          Set (ClosedBall (p + 1) ⊕ Y)) := ⟨Sum.inl x, hs⟩
      have hr : rho f ha0 ha1 ⟨Quot.mk (MappingConeRel f) s0.1, s0.2⟩ =
          gS f ha0 ha1 s0 := rho_apply_q f ha0 ha1 s0
      change (mappingConeInl f) (sb p (radialSphere p ha0 ⟨x, hx⟩)) =
        (rho f ha0 ha1 ⟨Quot.mk (MappingConeRel f) s0.1, s0.2⟩).1
      rw [hr]
      have hg : (gS f ha0 ha1 ⟨Sum.inl x, hs⟩).1 =
          mappingConeInr f (f (radialSphere p ha0 ⟨x, hx⟩)) := by
        have hss : (⟨Sum.inl x, hs⟩ :
            ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a :
              Set (ClosedBall (p + 1) ⊕ Y))) =
            ⟨Sum.inl x, (mem_preimage_Aimg_inl f ha0 ha1 x).mpr hx⟩ := by
          apply Subtype.ext; rfl
        rw [hss, gS_eq_inl_value]
      rw [hg]
      -- boundary equality
      change (mappingConeInl f) (sb p (radialSphere p ha0 ⟨x, hx⟩)) =
        mappingConeInr f (f (radialSphere p ha0 ⟨x, hx⟩))
      exact inl_boundary_eq_inr f _
  | inr y =>
      rw [gHom_apply_inr]
      apply Subtype.ext
      rw [gR_val]
      change mappingConeInr f y =
        (rho f ha0 ha1 ⟨Quot.mk (MappingConeRel f) (Sum.inr y), hs⟩).1
      let s0 : ((Quot.mk (MappingConeRel f)) ⁻¹' Aimg f a :
          Set (ClosedBall (p + 1) ⊕ Y)) := ⟨Sum.inr y, hs⟩
      have hr : rho f ha0 ha1 ⟨Quot.mk (MappingConeRel f) s0.1, s0.2⟩ =
          gS f ha0 ha1 s0 := rho_apply_q f ha0 ha1 s0
      change mappingConeInr f y =
        (rho f ha0 ha1 ⟨Quot.mk (MappingConeRel f) s0.1, s0.2⟩).1
      rw [hr]
      have hg : (gS f ha0 ha1 s0).1 = mappingConeInr f y := by
        have hss : s0 = ⟨Sum.inr y, mem_preimage_Aimg_inr f ha0 ha1 y⟩ := by
          apply Subtype.ext; rfl
        rw [hss, gS_eq_inr_value]
      exact hg.symm

lemma Hlift_zero (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] (z : {z : MappingCone f // z ∈ Aimg f a}) :
    Hlift f ha0 ha1 (0, z) = z := by
  obtain ⟨s, hs⟩ := surjective_quot_preimage f (Aimg f a) z
  calc Hlift f ha0 ha1 (0, z)
      = Hlift f ha0 ha1 (0, ⟨Quot.mk (MappingConeRel f) s.1, s.2⟩) := by rw [← hs]
    _ = gHom f ha0 ha1 (0, s) := Hlift_apply_q f ha0 ha1 0 s
    _ = ⟨Quot.mk (MappingConeRel f) s.1, s.2⟩ := gHom_zero_apply_q f ha0 ha1 s
    _ = z := hs

lemma Hlift_one (f : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    [T2Space Y] [CompactSpace Y] (z : {z : MappingCone f // z ∈ Aimg f a}) :
    Hlift f ha0 ha1 (1, z) = inclAY f a (rho f ha0 ha1 z) := by
  obtain ⟨s, hs⟩ := surjective_quot_preimage f (Aimg f a) z
  calc Hlift f ha0 ha1 (1, z)
      = Hlift f ha0 ha1 (1, ⟨Quot.mk (MappingConeRel f) s.1, s.2⟩) := by rw [← hs]
    _ = gHom f ha0 ha1 (1, s) := Hlift_apply_q f ha0 ha1 1 s
    _ = inclAY f a (rho f ha0 ha1 ⟨Quot.mk (MappingConeRel f) s.1, s.2⟩) :=
        gHom_one_apply_q f ha0 ha1 s
    _ = inclAY f a (rho f ha0 ha1 z) := by rw [← hs]

noncomputable def homotopy_id_inclRho (f : C(Sphere p, Y)) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) [T2Space Y] [CompactSpace Y] :
    ContinuousMap.Homotopy
      (ContinuousMap.id {z : MappingCone f // z ∈ Aimg f a})
      ((inclAY f a).comp ⟨rho f ha0 ha1, rho_continuous f ha0 ha1⟩) where
  toContinuousMap := ⟨Hlift f ha0 ha1, Hlift_continuous f ha0 ha1⟩
  map_zero_left := Hlift_zero f ha0 ha1
  map_one_left := Hlift_one f ha0 ha1

noncomputable def homotopyEquiv_A_Yset (f : C(Sphere p, Y)) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) [T2Space Y] [CompactSpace Y] :
    ContinuousMap.HomotopyEquiv
      {z : MappingCone f // z ∈ Aimg f a}
      {z : MappingCone f // z ∈ Yset f} where
  toFun := ⟨rho f ha0 ha1, rho_continuous f ha0 ha1⟩
  invFun := inclAY f a
  left_inv := ⟨(homotopy_id_inclRho f ha0 ha1).symm⟩
  right_inv := by
    have heq : (⟨rho f ha0 ha1, rho_continuous f ha0 ha1⟩ :
        C({z : MappingCone f // z ∈ Aimg f a},
          {z : MappingCone f // z ∈ Yset f})).comp (inclAY f a) =
        ContinuousMap.id _ := rho_comp_incl_continuousMap f ha0 ha1
    rw [heq]
