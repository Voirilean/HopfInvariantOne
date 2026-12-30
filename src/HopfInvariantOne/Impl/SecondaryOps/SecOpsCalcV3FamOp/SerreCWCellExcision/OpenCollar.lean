import HopfInvariantOne.Impl.Cohomology.TwoCell.Topology
import HopfInvariantOne.Impl.Cohomology.TwoCell.Maps
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.PathHomotopy
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.FiveLemma

/-!
# Open collar deformation retraction, excision containment, and ball rescaling

Constructs the open collar `Uimg g a` around `AX = Set.range (mappingConeInr g)` in
`MappingCone g` for an arbitrary base space `Y` (without `[T2Space Y]` or `[CompactSpace Y]`),
proves:
1. `Uimg g a` is open and `closure (ballImg g b)ᶜ ⊆ interior (Uimg g a)` for `0 < a < b < 1`.
2. `AX ↪ Uimg g a` is a homotopy equivalence via a radial strong deformation retraction `H`.
3. `π⁻¹ AX ↪ π⁻¹ (Uimg g a)` is a homotopy equivalence on `PullbackPath b₀ f'` via lifting `H`.
4. `ClosedBall (p + 1) ≃ₜ DbSet p b` via rescaling `x ↦ b • x`.
5. `closedBallBoundary p ↪ {x | r < ‖x.1‖}` and its product with `F` are homotopy equivalences.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellStepAux
open HopfInvariantOne.Impl.Cohomology.TwoCell

/-- Open collar around `Set.range (mappingConeInr g)` in `MappingCone g`. -/
def Uimg {p : ℕ} {Y : Type} [TopologicalSpace Y] (g : C(Sphere p, Y)) (a : ℝ) :
    Set (MappingCone g) :=
  Set.range (mappingConeInr g) ∪
    { z | ∃ x : ClosedBall (p + 1), a < ‖x.1‖ ∧ mappingConeInl g x = z }

/-- Open outer annulus inside `ClosedBall (p + 1)`. -/
abbrev OD (p : ℕ) (a : ℝ) : Type :=
  { x : ClosedBall (p + 1) // a < ‖x.1‖ }

lemma subset_Uimg_AX {p : ℕ} {Y : Type} [TopologicalSpace Y] (g : C(Sphere p, Y)) (a : ℝ) :
    Set.range (mappingConeInr g) ⊆ Uimg g a :=
  Set.subset_union_left

lemma mem_Uimg_iff_of_inl {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (g : C(Sphere p, Y)) {a : ℝ} (ha1 : a < 1) (x : ClosedBall (p + 1)) :
    mappingConeInl g x ∈ Uimg g a ↔ a < ‖x.1‖ := by
  constructor
  · rintro (⟨y, hy⟩ | ⟨x', hx', hxx'⟩)
    · have hcone : ConeEq g (Sum.inr y) (Sum.inl x) :=
        (eqvGen_iff_coneEq g _ _).mp (Quot.eqvGen_exact hy)
      rcases hcone with ⟨s, rfl, _⟩
      rw [norm_sb_eq_one p s]
      exact ha1
    · have hcone : ConeEq g (Sum.inl x') (Sum.inl x) :=
        (eqvGen_iff_coneEq g _ _).mp (Quot.eqvGen_exact hxx')
      rcases hcone with rfl | ⟨s, s', _, rfl, _⟩
      · exact hx'
      · rw [norm_sb_eq_one p s']
        exact ha1
  · intro hx
    exact Or.inr ⟨x, hx, rfl⟩

lemma preimage_Uimg {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (g : C(Sphere p, Y)) {a : ℝ} (ha1 : a < 1) :
    (Quot.mk (MappingConeRel g)) ⁻¹' Uimg g a =
      Sum.inl '' { x : ClosedBall (p + 1) | a < ‖x.1‖ } ∪ Sum.inr '' Set.univ := by
  ext u
  cases u with
  | inl x =>
      change mappingConeInl g x ∈ Uimg g a ↔ _
      rw [mem_Uimg_iff_of_inl g ha1 x]
      simp
  | inr y =>
      change mappingConeInr g y ∈ Uimg g a ↔ _
      simp [Uimg]

lemma isOpen_Uimg {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (g : C(Sphere p, Y)) {a : ℝ} (ha1 : a < 1) :
    IsOpen (Uimg g a) := by
  rw [(isQuotientMap_quot_mk (r := MappingConeRel g)).isOpen_preimage.symm]
  rw [preimage_Uimg g ha1, isOpen_sum_iff]
  constructor
  · have h : Sum.inl ⁻¹' (Sum.inl '' { x : ClosedBall (p + 1) | a < ‖x.1‖ } ∪
        (Sum.inr '' Set.univ : Set (ClosedBall (p + 1) ⊕ Y))) =
        { x : ClosedBall (p + 1) | a < ‖x.1‖ } := by
      ext x; simp
    rw [h]
    exact isOpen_lt continuous_const continuous_norm_closedBall
  · have h : Sum.inr ⁻¹' (Sum.inl '' { x : ClosedBall (p + 1) | a < ‖x.1‖ } ∪
        (Sum.inr '' Set.univ : Set (ClosedBall (p + 1) ⊕ Y))) = Set.univ := by
      ext y; simp
    rw [h]
    exact isOpen_univ

/-- Excision containment `closure (ballImg g b)ᶜ ⊆ interior (Uimg g a)` for arbitrary `Y`. -/
lemma closure_compl_ballImg_subset_interior_Uimg {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (g : C(Sphere p, Y)) {a b : ℝ} (hab : a < b) (hb1 : b < 1) :
    closure (ballImg g b)ᶜ ⊆ interior (Uimg g a) := by
  have ha1 : a < 1 := lt_trans hab hb1
  rw [(isOpen_Uimg g ha1).interior_eq]
  let W : Set (MappingCone g) :=
    { z | ∃ x : ClosedBall (p + 1), ‖x.1‖ < b ∧ mappingConeInl g x = z }
  have hW_pre : (Quot.mk (MappingConeRel g)) ⁻¹' W =
      Sum.inl '' { x : ClosedBall (p + 1) | ‖x.1‖ < b } := by
    ext u
    cases u with
    | inl x =>
        change (∃ x' : ClosedBall (p + 1), ‖x'.1‖ < b ∧ mappingConeInl g x' = mappingConeInl g x) ↔ _
        constructor
        · rintro ⟨x', hx', hxx'⟩
          have hcone : ConeEq g (Sum.inl x') (Sum.inl x) :=
            (eqvGen_iff_coneEq g _ _).mp (Quot.eqvGen_exact hxx')
          rcases hcone with rfl | ⟨s, _, hs, _, _⟩
          · exact ⟨x', hx', rfl⟩
          · exfalso
            rw [hs, norm_sb_eq_one p s] at hx'
            linarith
        · rintro ⟨x', hx', hEq⟩
          have hxeq : x' = x := Sum.inl.inj hEq
          subst hxeq
          exact ⟨x', hx', rfl⟩
    | inr y =>
        change (∃ x' : ClosedBall (p + 1), ‖x'.1‖ < b ∧ mappingConeInl g x' = mappingConeInr g y) ↔ _
        constructor
        · rintro ⟨x', hx', hxy⟩
          have hcone : ConeEq g (Sum.inl x') (Sum.inr y) :=
            (eqvGen_iff_coneEq g _ _).mp (Quot.eqvGen_exact hxy)
          rcases hcone with ⟨s, hs, _⟩
          rw [hs, norm_sb_eq_one p s] at hx'
          linarith
        · rintro ⟨_, _, hEq⟩
          exact nomatch hEq
  have hW_open : IsOpen W := by
    rw [(isQuotientMap_quot_mk (r := MappingConeRel g)).isOpen_preimage.symm, hW_pre, isOpen_sum_iff]
    constructor
    · have h : Sum.inl ⁻¹' (Sum.inl '' { x : ClosedBall (p + 1) | ‖x.1‖ < b } :
          Set (ClosedBall (p + 1) ⊕ Y)) = { x : ClosedBall (p + 1) | ‖x.1‖ < b } := by
        ext x; simp
      rw [h]
      exact isOpen_lt continuous_norm_closedBall continuous_const
    · have h : Sum.inr ⁻¹' (Sum.inl '' { x : ClosedBall (p + 1) | ‖x.1‖ < b } :
          Set (ClosedBall (p + 1) ⊕ Y)) = ∅ := by
        ext y; simp
      rw [h]
      exact isOpen_empty
  have hW_sub : W ⊆ ballImg g b := by
    rintro z ⟨x, hx, rfl⟩
    exact ⟨x, le_of_lt hx, rfl⟩
  have hcl : closure (ballImg g b)ᶜ ⊆ Wᶜ :=
    closure_minimal (Set.compl_subset_compl.mpr hW_sub) hW_open.isClosed_compl
  refine hcl.trans ?_
  intro z hz
  obtain ⟨u, rfl⟩ := Quot.exists_rep z
  cases u with
  | inr y => exact Or.inl ⟨y, rfl⟩
  | inl x =>
      have hge : b ≤ ‖x.1‖ := by
        by_contra hlt
        exact hz ⟨x, lt_of_not_ge hlt, rfl⟩
      exact Or.inr ⟨x, lt_of_lt_of_le hab hge, rfl⟩

/-- Direct homeomorphism `q⁻¹(Uimg g a) ≃ₜ OD p a ⊕ Y` for arbitrary `Y`. -/
noncomputable def homeomorph_preimage_Uimg_sum {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (g : C(Sphere p, Y)) {a : ℝ} (ha1 : a < 1) :
    ((Quot.mk (MappingConeRel g)) ⁻¹' Uimg g a : Set (ClosedBall (p + 1) ⊕ Y)) ≃ₜ
      (OD p a ⊕ Y) where
  toFun s :=
    match h : s.1 with
    | Sum.inl x =>
        Sum.inl ⟨x, (mem_Uimg_iff_of_inl g ha1 x).mp (by simpa [h] using s.2)⟩
    | Sum.inr y => Sum.inr y
  invFun :=
    Sum.elim
      (fun x : OD p a => ⟨Sum.inl x.1, (mem_Uimg_iff_of_inl g ha1 x.1).mpr x.2⟩)
      (fun y : Y => ⟨Sum.inr y, Or.inl ⟨y, rfl⟩⟩)
  left_inv s := by
    rcases s with ⟨u, hu⟩
    cases u <;> rfl
  right_inv z := by
    cases z <;> rfl
  continuous_toFun := by
    rw [continuous_def]
    intro U hU
    rcases isOpen_sum_iff.mp hU with ⟨hUD, hUY⟩
    obtain ⟨V, hVopen, hVD⟩ := isOpen_induced_iff.mp hUD
    have hW : IsOpen (Sum.inl '' V ∪ Sum.inr '' (Sum.inr ⁻¹' U) :
        Set (ClosedBall (p + 1) ⊕ Y)) := by
      rw [isOpen_sum_iff]
      constructor
      · have h : Sum.inl ⁻¹' (Sum.inl '' V ∪ Sum.inr '' (Sum.inr ⁻¹' U) :
            Set (ClosedBall (p + 1) ⊕ Y)) = V := by ext x; simp
        rw [h]; exact hVopen
      · have h : Sum.inr ⁻¹' (Sum.inl '' V ∪ Sum.inr '' (Sum.inr ⁻¹' U) :
            Set (ClosedBall (p + 1) ⊕ Y)) = Sum.inr ⁻¹' U := by ext y; simp
        rw [h]; exact hUY
    have hpre : (fun s : ((Quot.mk (MappingConeRel g)) ⁻¹' Uimg g a :
          Set (ClosedBall (p + 1) ⊕ Y)) =>
        match h : s.1 with
        | Sum.inl x => Sum.inl ⟨x, (mem_Uimg_iff_of_inl g ha1 x).mp (by simpa [h] using s.2)⟩
        | Sum.inr y => Sum.inr y) ⁻¹' U =
        Subtype.val ⁻¹' (Sum.inl '' V ∪ Sum.inr '' (Sum.inr ⁻¹' U)) := by
      ext ⟨u, hu⟩
      cases u with
      | inl x =>
          have hx : a < ‖x.1‖ := (mem_Uimg_iff_of_inl g ha1 x).mp hu
          have h1 : (⟨x, hx⟩ : OD p a) ∈ Sum.inl ⁻¹' U ↔ x ∈ V := by
            have := Set.ext_iff.mp hVD ⟨x, hx⟩
            simpa using this.symm
          simpa [Set.mem_preimage] using h1
      | inr y =>
          simp
    rw [hpre]
    exact hW.preimage continuous_subtype_val
  continuous_invFun := by
    refine continuous_sumElim ?_ ?_
    · exact Continuous.subtype_mk (continuous_inl.comp continuous_subtype_val) _
    · exact Continuous.subtype_mk continuous_inr _

/-- Radial homotopy on `OD p a` pushing `x` to the boundary sphere `S^p`. -/
noncomputable def openScaledBall (p : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    C(unitInterval × OD p a, ClosedBall (p + 1)) where
  toFun pt := scaledClosedBall p ha0 (le_of_lt ha1) (pt.1, (⟨pt.2.1, le_of_lt pt.2.2⟩ : SD p a))
  continuous_toFun := by
    have htoSD : Continuous (fun pt : unitInterval × OD p a => (⟨pt.2.1, le_of_lt pt.2.2⟩ : SD p a)) := by
      rw [continuous_induced_rng]
      exact (continuous_subtype_val (p := fun x : ClosedBall (p + 1) => a < ‖x.1‖)).comp continuous_snd
    exact (scaledClosedBall p ha0 (le_of_lt ha1)).continuous.comp (continuous_fst.prod_mk htoSD)

lemma openScaledBall_apply (p : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : unitInterval) (x : OD p a) :
    openScaledBall p ha0 ha1 (t, x) =
      scaledClosedBall p ha0 (le_of_lt ha1) (t, ⟨x.1, le_of_lt x.2⟩) := rfl

lemma openScaledBall_norm_gt (p : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : unitInterval) (x : OD p a) :
    a < ‖(openScaledBall p ha0 ha1 (t, x)).1‖ := by
  rw [openScaledBall_apply, scaled_norm_eq p ha0 (le_of_lt ha1)]
  have hrpos : 0 < ‖x.1.1‖ := lt_trans ha0 x.2
  rw [scaleCoeff_mul t (ne_of_gt hrpos)]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  by_cases ht : (t : ℝ) = 0
  · simp [ht, x.2]
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt (sub_pos.mpr x.2)),
      mul_pos htpos (sub_pos.mpr ha1)]

/-- Curried radial deformation retraction `Uimg g a → C(unitInterval, Uimg g a)` together
with its explicit formulas on `inl` and `inr`, built via the quotient map
`q⁻¹(Uimg g a) → Uimg g a` and compact-open continuity. -/
private noncomputable def openCollarPathData {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (g : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    { f : C(Uimg g a, C(unitInterval, Uimg g a)) //
      (∀ (t : unitInterval) (x : ClosedBall (p + 1)) (hx : a < ‖x.1‖),
        (f ⟨mappingConeInl g x, (mem_Uimg_iff_of_inl g ha1 x).mpr hx⟩ t).1 =
          mappingConeInl g (openScaledBall p ha0 ha1 (t, ⟨x, hx⟩))) ∧
      (∀ (t : unitInterval) (y : Y),
        (f ⟨mappingConeInr g y, Or.inl ⟨y, rfl⟩⟩ t).1 = mappingConeInr g y) } := by
  let S := ((Quot.mk (MappingConeRel g)) ⁻¹' Uimg g a : Set (ClosedBall (p + 1) ⊕ Y))
  let qU : S → Uimg g a := fun s => ⟨Quot.mk (MappingConeRel g) s.1, s.2⟩
  have hqU : Topology.IsQuotientMap qU :=
    (isQuotientMap_quot_mk (r := MappingConeRel g)).restrictPreimage_isOpen (isOpen_Uimg g ha1)
  let fL : C(OD p a × unitInterval, Uimg g a) :=
    ⟨fun pt => ⟨mappingConeInl g (openScaledBall p ha0 ha1 (pt.2, pt.1)),
        (mem_Uimg_iff_of_inl g ha1 _).mpr (openScaledBall_norm_gt p ha0 ha1 pt.2 pt.1)⟩,
      Continuous.subtype_mk
        ((mappingConeInl g).continuous.comp
          ((openScaledBall p ha0 ha1).continuous.comp (continuous_snd.prod_mk continuous_fst))) _⟩
  let fR : C(Y × unitInterval, Uimg g a) :=
    ⟨fun pt => ⟨mappingConeInr g pt.1, Or.inl ⟨pt.1, rfl⟩⟩,
      Continuous.subtype_mk ((mappingConeInr g).continuous.comp continuous_fst) _⟩
  let e : (S × unitInterval) ≃ₜ ((OD p a × unitInterval) ⊕ (Y × unitInterval)) :=
    (Homeomorph.prodCongr (homeomorph_preimage_Uimg_sum g ha1) (Homeomorph.refl unitInterval)).trans
      Homeomorph.sumProdDistrib
  let Fsum : C((OD p a × unitInterval) ⊕ (Y × unitInterval), Uimg g a) :=
    ⟨Sum.elim fL fR, continuous_sumElim fL.continuous fR.continuous⟩
  let Fpre : C(S × unitInterval, Uimg g a) := Fsum.comp ⟨e, e.continuous⟩
  let Fcurry : S → C(unitInterval, Uimg g a) := fun s =>
    ⟨fun t => Fpre (s, t), Fpre.continuous.comp (continuous_const.prod_mk continuous_id)⟩
  have hFcurry_cont : Continuous Fcurry :=
    ContinuousMap.continuous_of_continuous_uncurry _ Fpre.continuous
  have hrespect : ∀ s₁ s₂ : S, qU s₁ = qU s₂ → Fcurry s₁ = Fcurry s₂ := by
    rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hEq
    have hq : Quot.mk (MappingConeRel g) u₁ = Quot.mk (MappingConeRel g) u₂ :=
      congrArg Subtype.val hEq
    have hcone : ConeEq g u₁ u₂ := (eqvGen_iff_coneEq g _ _).mp (Quot.eqvGen_exact hq)
    ext t
    cases u₁ with
    | inl x₁ =>
        cases u₂ with
        | inl x₂ =>
            rcases hcone with rfl | ⟨s₁, s₂, rfl, rfl, hgs⟩
            · rfl
            · show mappingConeInl g (openScaledBall p ha0 ha1 (t, ⟨sb p s₁, _⟩)) =
                mappingConeInl g (openScaledBall p ha0 ha1 (t, ⟨sb p s₂, _⟩))
              rw [openScaledBall_apply, openScaledBall_apply,
                scaledClosedBall_boundary_any, scaledClosedBall_boundary_any]
              exact (Quot.sound (MappingConeRel.glue s₁)).trans
                ((congrArg (mappingConeInr g) hgs).trans
                  (Quot.sound (MappingConeRel.glue s₂)).symm)
        | inr y₂ =>
            rcases hcone with ⟨s₁, rfl, hgs⟩
            show mappingConeInl g (openScaledBall p ha0 ha1 (t, ⟨sb p s₁, _⟩)) =
              mappingConeInr g y₂
            rw [openScaledBall_apply, scaledClosedBall_boundary_any]
            exact (Quot.sound (MappingConeRel.glue s₁)).trans (congrArg (mappingConeInr g) hgs)
    | inr y₁ =>
        cases u₂ with
        | inl x₂ =>
            rcases hcone with ⟨s₂, rfl, hgs⟩
            show mappingConeInr g y₁ =
              mappingConeInl g (openScaledBall p ha0 ha1 (t, ⟨sb p s₂, _⟩))
            rw [openScaledBall_apply, scaledClosedBall_boundary_any]
            exact (congrArg (mappingConeInr g) hgs.symm).trans
              (Quot.sound (MappingConeRel.glue s₂)).symm
        | inr y₂ =>
            subst hcone; rfl
  let toFun : Uimg g a → C(unitInterval, Uimg g a) :=
    fun z => Fcurry (Classical.choose (hqU.surjective z))
  have hspec : ∀ s : S, toFun (qU s) = Fcurry s := fun s =>
    hrespect _ _ (Classical.choose_spec (hqU.surjective (qU s)))
  have hcont : Continuous toFun := by
    rw [hqU.continuous_iff]
    have hcomp : toFun ∘ qU = Fcurry := funext hspec
    rw [hcomp]
    exact hFcurry_cont
  refine ⟨⟨toFun, hcont⟩, ?_, ?_⟩
  · intro t x hx
    have hs : toFun (qU ⟨Sum.inl x, (mem_Uimg_iff_of_inl g ha1 x).mpr hx⟩) =
        Fcurry ⟨Sum.inl x, (mem_Uimg_iff_of_inl g ha1 x).mpr hx⟩ :=
      hspec ⟨Sum.inl x, (mem_Uimg_iff_of_inl g ha1 x).mpr hx⟩
    have hval := congrArg (fun φ : C(unitInterval, Uimg g a) => (φ t).1) hs
    exact hval
  · intro t y
    have hs : toFun (qU ⟨Sum.inr y, Or.inl ⟨y, rfl⟩⟩) =
        Fcurry ⟨Sum.inr y, Or.inl ⟨y, rfl⟩⟩ :=
      hspec ⟨Sum.inr y, Or.inl ⟨y, rfl⟩⟩
    have hval := congrArg (fun φ : C(unitInterval, Uimg g a) => (φ t).1) hs
    exact hval

/-- Radial deformation retraction `unitInterval × Uimg g a → Uimg g a` onto `AX`,
valid for arbitrary `Y` without T2 or compactness hypotheses. -/
noncomputable def openCollarHomotopy {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (g : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    C(unitInterval × Uimg g a, Uimg g a) where
  toFun tz := (openCollarPathData g ha0 ha1).1 tz.2 tz.1
  continuous_toFun :=
    continuous_eval.comp
      ((((openCollarPathData g ha0 ha1).1).continuous.comp continuous_snd).prod_mk continuous_fst)

private lemma openCollarHomotopy_inl {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (g : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : unitInterval) (x : ClosedBall (p + 1)) (hx : a < ‖x.1‖) :
    (openCollarHomotopy g ha0 ha1
      (t, ⟨mappingConeInl g x, (mem_Uimg_iff_of_inl g ha1 x).mpr hx⟩)).1 =
      mappingConeInl g (openScaledBall p ha0 ha1 (t, ⟨x, hx⟩)) :=
  (openCollarPathData g ha0 ha1).2.1 t x hx

private lemma openCollarHomotopy_inr {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (g : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : unitInterval) (y : Y) :
    (openCollarHomotopy g ha0 ha1 (t, ⟨mappingConeInr g y, Or.inl ⟨y, rfl⟩⟩)).1 =
      mappingConeInr g y :=
  (openCollarPathData g ha0 ha1).2.2 t y

lemma openCollarHomotopy_zero {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (g : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (z : Uimg g a) :
    openCollarHomotopy g ha0 ha1 (0, z) = z := by
  rcases z with ⟨zval, hz⟩
  obtain ⟨u, rfl⟩ := Quot.exists_rep zval
  apply Subtype.ext
  cases u with
  | inl x =>
      have hx : a < ‖x.1‖ := (mem_Uimg_iff_of_inl g ha1 x).mp hz
      change (openCollarHomotopy g ha0 ha1
        (0, ⟨mappingConeInl g x, (mem_Uimg_iff_of_inl g ha1 x).mpr hx⟩)).1 = mappingConeInl g x
      rw [openCollarHomotopy_inl g ha0 ha1 0 x hx, openScaledBall_apply, scaledClosedBall_zero]
  | inr y =>
      exact openCollarHomotopy_inr g ha0 ha1 0 y

lemma openCollarHomotopy_one_mem_AX {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (g : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (z : Uimg g a) :
    (openCollarHomotopy g ha0 ha1 (1, z)).1 ∈ Set.range (mappingConeInr g) := by
  rcases z with ⟨zval, hz⟩
  obtain ⟨u, rfl⟩ := Quot.exists_rep zval
  cases u with
  | inl x =>
      have hx : a < ‖x.1‖ := (mem_Uimg_iff_of_inl g ha1 x).mp hz
      change (openCollarHomotopy g ha0 ha1
        (1, ⟨mappingConeInl g x, (mem_Uimg_iff_of_inl g ha1 x).mpr hx⟩)).1 ∈
          Set.range (mappingConeInr g)
      rw [openCollarHomotopy_inl g ha0 ha1 1 x hx, openScaledBall_apply, scaledClosedBall_one]
      exact ⟨g (radialSphere p ha0 ⟨x, le_of_lt hx⟩), (Quot.sound (MappingConeRel.glue _)).symm⟩
  | inr y =>
      change (openCollarHomotopy g ha0 ha1 (1, ⟨mappingConeInr g y, Or.inl ⟨y, rfl⟩⟩)).1 ∈
        Set.range (mappingConeInr g)
      rw [openCollarHomotopy_inr g ha0 ha1 1 y]
      exact ⟨y, rfl⟩

lemma openCollarHomotopy_fix_AX {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (g : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : unitInterval) (z : Uimg g a) (hz : z.1 ∈ Set.range (mappingConeInr g)) :
    openCollarHomotopy g ha0 ha1 (t, z) = z := by
  rcases z with ⟨zval, hzu⟩
  rcases hz with ⟨y, rfl⟩
  apply Subtype.ext
  exact openCollarHomotopy_inr g ha0 ha1 t y

/-- Homotopy equivalence `AX ↪ Uimg g a` for arbitrary `Y`. -/
noncomputable def homotopyEquiv_AX_Uimg {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (g : C(Sphere p, Y)) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ContinuousMap.HomotopyEquiv (Set.range (mappingConeInr g)) (Uimg g a) := by
  let inv : C(Uimg g a, Set.range (mappingConeInr g)) :=
    ⟨fun z => ⟨(openCollarHomotopy g ha0 ha1 (1, z)).1,
        openCollarHomotopy_one_mem_AX g ha0 ha1 z⟩,
      Continuous.subtype_mk
        (continuous_subtype_val.comp
          ((openCollarHomotopy g ha0 ha1).continuous.comp
            (continuous_const.prod_mk continuous_id))) _⟩
  refine { toFun := restrictPairMap (ContinuousMap.id _) (subset_Uimg_AX g a),
           invFun := inv, left_inv := ?_, right_inv := ?_ }
  · have heq : inv.comp (restrictPairMap (ContinuousMap.id _) (subset_Uimg_AX g a)) =
        ContinuousMap.id _ := by
      apply ContinuousMap.ext; intro z; apply Subtype.ext
      exact congrArg (Subtype.val : Uimg g a → MappingCone g)
        (openCollarHomotopy_fix_AX g ha0 ha1 1 ⟨z.1, subset_Uimg_AX g a z.2⟩ z.2)
    rw [heq]
  · refine ⟨{
      toContinuousMap :=
        ⟨fun pt => openCollarHomotopy g ha0 ha1 (unitInterval.symm pt.1, pt.2),
          (openCollarHomotopy g ha0 ha1).continuous.comp
            ((unitInterval.continuous_symm.comp continuous_fst).prod_mk continuous_snd)⟩
      map_zero_left := fun z => by
        apply Subtype.ext
        change (openCollarHomotopy g ha0 ha1 (unitInterval.symm 0, z)).1 = _
        simp; rfl
      map_one_left := fun z => by
        change openCollarHomotopy g ha0 ha1 (unitInterval.symm 1, z) = z
        simp [openCollarHomotopy_zero] }⟩

/-- Lifted homotopy equivalence `π⁻¹ AX ↪ π⁻¹ (Uimg g a)` on `PullbackPath b₀ f'`. -/
noncomputable def homotopyEquiv_pullbackAX_pullbackUimg
    {B : Type} [TopologicalSpace B] (b₀ : B)
    {p : ℕ} {Y : Type} [TopologicalSpace Y]
    (g : C(Sphere p, Y)) (f' : C(MappingCone g, B))
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    let π := pullbackProj b₀ f'
    let AX := Set.range (mappingConeInr g)
    ContinuousMap.HomotopyEquiv (π ⁻¹' AX) (π ⁻¹' Uimg g a) := by
  intro π AX
  let H := openCollarHomotopy g ha0 ha1
  let hsub : π ⁻¹' AX ⊆ π ⁻¹' Uimg g a := Set.preimage_mono (subset_Uimg_AX g a)
  let iE : C(π ⁻¹' AX, π ⁻¹' Uimg g a) := restrictPairMap (ContinuousMap.id _) hsub
  let basePath : Uimg g a → C(unitInterval, B) := fun z =>
    ⟨fun s => f' (H (s, z)).1,
      f'.continuous.comp (continuous_subtype_val.comp
        (H.continuous.comp (continuous_id.prod_mk continuous_const)))⟩
  have hbasePath_cont : Continuous basePath := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact f'.continuous.comp (continuous_subtype_val.comp
      (H.continuous.comp (continuous_snd.prod_mk continuous_fst)))
  have hbasePath_zero : ∀ z : Uimg g a, basePath z 0 = f' z.1 := fun z => by
    change f' (H (0, z)).1 = f' z.1
    rw [openCollarHomotopy_zero]
  have hbasePath_one : ∀ z : Uimg g a, basePath z 1 = f' (H (1, z)).1 := fun _ => rfl
  let rE : C(π ⁻¹' Uimg g a, π ⁻¹' AX) :=
    ⟨fun e =>
      let z : Uimg g a := ⟨e.1.1.1, e.2⟩
      let γ : PathSpace B b₀ := e.1.1.2
      let hjoin : γ.1 1 = basePath z 0 := e.1.2.symm.trans (hbasePath_zero z).symm
      let γ' : PathSpace B b₀ := ⟨pathConcatFun γ.1 (basePath z) hjoin, by
        rw [pathConcatFun_zero]; exact γ.2⟩
      ⟨⟨((H (1, z)).1, γ'), by
        change f' (H (1, z)).1 = pathConcatFun γ.1 (basePath z) hjoin 1
        rw [pathConcatFun_one, hbasePath_one]⟩,
        openCollarHomotopy_one_mem_AX g ha0 ha1 z⟩, by
      have hz_cont : Continuous (fun e : π ⁻¹' Uimg g a => (⟨e.1.1.1, e.2⟩ : Uimg g a)) :=
        Continuous.subtype_mk (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _
      have hγ_cont : Continuous (fun e : π ⁻¹' Uimg g a => e.1.1.2.1) :=
        continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      have hcat_cont := continuous_pathConcatFun
        (fun e : π ⁻¹' Uimg g a => e.1.1.2.1)
        (fun e : π ⁻¹' Uimg g a => basePath ⟨e.1.1.1, e.2⟩)
        hγ_cont (hbasePath_cont.comp hz_cont)
        (fun e => e.1.2.symm.trans (hbasePath_zero ⟨e.1.1.1, e.2⟩).symm)
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prod_mk hz_cont))).prod_mk
        (Continuous.subtype_mk hcat_cont _)⟩
  refine { toFun := iE, invFun := rE, left_inv := ?_, right_inv := ?_ }
  · refine ⟨{
      toContinuousMap :=
        ⟨fun pe =>
          let γ : PathSpace B b₀ := pe.2.1.1.2
          let γ' : PathSpace B b₀ := ⟨pathReparam (unitInterval.symm pe.1) γ.1, by
            rw [pathReparam_zero_val]; exact γ.2⟩
          ⟨⟨(pe.2.1.1.1, γ'), by
            change f' pe.2.1.1.1 = pathReparam (unitInterval.symm pe.1) γ.1 1
            rw [pathReparam_one_val]; exact pe.2.1.2⟩, pe.2.2⟩, by
          have hγ_cont : Continuous (fun pe : unitInterval × (π ⁻¹' AX) => pe.2.1.1.2.1) :=
            continuous_subtype_val.comp (continuous_snd.comp
              (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
          have hrep := continuous_pathReparam
            (fun pe : unitInterval × (π ⁻¹' AX) => unitInterval.symm pe.1)
            (fun pe : unitInterval × (π ⁻¹' AX) => pe.2.1.1.2.1)
            (unitInterval.continuous_symm.comp continuous_fst) hγ_cont
          exact Continuous.subtype_mk (Continuous.subtype_mk
            ((continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).prod_mk
              (Continuous.subtype_mk hrep _)) _) _⟩
      map_zero_left := fun e => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · change e.1.1.1 = (H (1, ⟨e.1.1.1, hsub e.2⟩)).1
          exact (congrArg Subtype.val (openCollarHomotopy_fix_AX g ha0 ha1 1 ⟨e.1.1.1, hsub e.2⟩ e.2)).symm
        · apply Subtype.ext
          have hbp : basePath ⟨e.1.1.1, hsub e.2⟩ = ContinuousMap.const unitInterval (e.1.1.2.1 1) := by
            ext s
            change f' (H (s, ⟨e.1.1.1, hsub e.2⟩)).1 = e.1.1.2.1 1
            rw [congrArg Subtype.val (openCollarHomotopy_fix_AX g ha0 ha1 s ⟨e.1.1.1, hsub e.2⟩ e.2)]
            exact e.1.2
          ext u
          change (pathReparam (unitInterval.symm 0) e.1.1.2.1) u =
            (if (u : ℝ) ≤ 1 / 2 then e.1.1.2.1 (leftHalfCoord u) else basePath ⟨e.1.1.1, hsub e.2⟩ (rightHalfCoord u))
          simp only [unitInterval.symm_zero, pathReparam_at_one, hbp]
          rfl
      map_one_left := fun e => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · rfl
        · apply Subtype.ext
          change pathReparam (unitInterval.symm 1) e.1.1.2.1 = e.1.1.2.1
          simp [pathReparam_at_zero] }⟩
  · let midMap : C(π ⁻¹' Uimg g a, π ⁻¹' Uimg g a) :=
      ⟨fun e =>
        let γ : PathSpace B b₀ := e.1.1.2
        let γ' : PathSpace B b₀ := ⟨pathConcatFun γ.1 (ContinuousMap.const unitInterval (γ.1 1)) rfl, by
          rw [pathConcatFun_zero]; exact γ.2⟩
        ⟨⟨(e.1.1.1, γ'), by
          change f' e.1.1.1 = pathConcatFun γ.1 (ContinuousMap.const unitInterval (γ.1 1)) rfl 1
          rw [pathConcatFun_one]; exact e.1.2⟩, e.2⟩, by
        have hγ_cont : Continuous (fun e : π ⁻¹' Uimg g a => e.1.1.2.1) :=
          continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
        have hconst_cont : Continuous (fun e : π ⁻¹' Uimg g a => ContinuousMap.const unitInterval (e.1.1.2.1 1)) := by
          refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
          exact (ContinuousEvalConst.continuous_eval_const (1 : unitInterval)).comp (hγ_cont.comp continuous_fst)
        have hcat := continuous_pathConcatFun _ _ hγ_cont hconst_cont (fun _ => rfl)
        exact Continuous.subtype_mk (Continuous.subtype_mk
          ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prod_mk
            (Continuous.subtype_mk hcat _)) _) _⟩
    have h1 : ContinuousMap.Homotopic (iE.comp rE) midMap := by
      refine ⟨{
        toContinuousMap :=
          ⟨fun pe =>
            let t := unitInterval.symm pe.1
            let z : Uimg g a := ⟨pe.2.1.1.1, pe.2.2⟩
            let γ : PathSpace B b₀ := pe.2.1.1.2
            let α := pathTrunc t (basePath z)
            let hjoin : γ.1 1 = α 0 := by
              rw [pathTrunc_zero_val, hbasePath_zero]; exact pe.2.1.2.symm
            let γ' : PathSpace B b₀ := ⟨pathConcatFun γ.1 α hjoin, by
              rw [pathConcatFun_zero]; exact γ.2⟩
            ⟨⟨((H (t, z)).1, γ'), by
              change f' (H (t, z)).1 = pathConcatFun γ.1 α hjoin 1
              rw [pathConcatFun_one, pathTrunc_one_val]; rfl⟩, (H (t, z)).2⟩, by
            have ht_cont : Continuous (fun pe : unitInterval × (π ⁻¹' Uimg g a) => unitInterval.symm pe.1) :=
              unitInterval.continuous_symm.comp continuous_fst
            have hz_cont : Continuous (fun pe : unitInterval × (π ⁻¹' Uimg g a) => (⟨pe.2.1.1.1, pe.2.2⟩ : Uimg g a)) :=
              Continuous.subtype_mk (continuous_fst.comp (continuous_subtype_val.comp
                (continuous_subtype_val.comp continuous_snd))) _
            have hγ_cont : Continuous (fun pe : unitInterval × (π ⁻¹' Uimg g a) => pe.2.1.1.2.1) :=
              continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp
                (continuous_subtype_val.comp continuous_snd)))
            have hα_cont := continuous_pathTrunc _ _ ht_cont (hbasePath_cont.comp hz_cont)
            have hcat := continuous_pathConcatFun _ _ hγ_cont hα_cont (fun pe => by
              rw [pathTrunc_zero_val]
              dsimp only [Function.comp_apply]
              rw [hbasePath_zero]
              exact pe.2.1.2.symm)
            exact Continuous.subtype_mk (Continuous.subtype_mk
              ((continuous_subtype_val.comp (H.continuous.comp (ht_cont.prod_mk hz_cont))).prod_mk
                (Continuous.subtype_mk hcat _)) _) _⟩
        map_zero_left := fun e => by
          apply Subtype.ext; apply Subtype.ext; apply Prod.ext
          · simp; rfl
          · apply Subtype.ext; ext u
            change (if (u : ℝ) ≤ 1 / 2 then e.1.1.2.1 (leftHalfCoord u)
              else pathTrunc (unitInterval.symm 0) (basePath ⟨e.1.1.1, e.2⟩) (rightHalfCoord u)) =
              (if (u : ℝ) ≤ 1 / 2 then e.1.1.2.1 (leftHalfCoord u)
              else basePath ⟨e.1.1.1, e.2⟩ (rightHalfCoord u))
            simp [pathTrunc_at_one]
        map_one_left := fun e => by
          apply Subtype.ext; apply Subtype.ext; apply Prod.ext
          · change (H (unitInterval.symm 1, ⟨e.1.1.1, e.2⟩)).1 = e.1.1.1
            simp only [unitInterval.symm_one]
            exact congrArg Subtype.val (openCollarHomotopy_zero g ha0 ha1 ⟨e.1.1.1, e.2⟩)
          · apply Subtype.ext; ext u
            change (if (u : ℝ) ≤ 1 / 2 then e.1.1.2.1 (leftHalfCoord u)
              else pathTrunc (unitInterval.symm 1) (basePath ⟨e.1.1.1, e.2⟩) (rightHalfCoord u)) =
              (if (u : ℝ) ≤ 1 / 2 then e.1.1.2.1 (leftHalfCoord u) else e.1.1.2.1 1)
            simp only [unitInterval.symm_one, pathTrunc_at_zero, ContinuousMap.const_apply, hbasePath_zero]
            rw [e.1.2]; rfl }⟩
    have h2 : ContinuousMap.Homotopic midMap (ContinuousMap.id _) := by
      refine ⟨{
        toContinuousMap :=
          ⟨fun pe =>
            let γ : PathSpace B b₀ := pe.2.1.1.2
            let γ' : PathSpace B b₀ := ⟨pathReparam (unitInterval.symm pe.1) γ.1, by
              rw [pathReparam_zero_val]; exact γ.2⟩
            ⟨⟨(pe.2.1.1.1, γ'), by
              change f' pe.2.1.1.1 = pathReparam (unitInterval.symm pe.1) γ.1 1
              rw [pathReparam_one_val]; exact pe.2.1.2⟩, pe.2.2⟩, by
            have hγ_cont : Continuous (fun pe : unitInterval × (π ⁻¹' Uimg g a) => pe.2.1.1.2.1) :=
              continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp
                (continuous_subtype_val.comp continuous_snd)))
            have hrep := continuous_pathReparam
              (fun pe : unitInterval × (π ⁻¹' Uimg g a) => unitInterval.symm pe.1)
              (fun pe : unitInterval × (π ⁻¹' Uimg g a) => pe.2.1.1.2.1)
              (unitInterval.continuous_symm.comp continuous_fst) hγ_cont
            exact Continuous.subtype_mk (Continuous.subtype_mk
              ((continuous_fst.comp (continuous_subtype_val.comp
                (continuous_subtype_val.comp continuous_snd))).prod_mk
                (Continuous.subtype_mk hrep _)) _) _⟩
        map_zero_left := fun e => by
          apply Subtype.ext; apply Subtype.ext; apply Prod.ext
          · rfl
          · apply Subtype.ext
            simp [pathReparam_at_one]; rfl
        map_one_left := fun e => by
          apply Subtype.ext; apply Subtype.ext; apply Prod.ext
          · rfl
          · apply Subtype.ext
            simp [pathReparam_at_zero] }⟩
    exact h1.trans h2

/-- Rescaling homeomorphism `ClosedBall (p + 1) ≃ₜ DbSet p b` sending `x ↦ b • x`. -/
noncomputable def scaleBallHomeo (p : ℕ) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ClosedBall (p + 1) ≃ₜ DbSet p b where
  toFun x :=
    ⟨⟨b • x.1, by
        have hx : ‖x.1‖ ≤ 1 := norm_le_one_closedBall x
        have hle : ‖b • x.1‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb0]
          nlinarith [norm_nonneg x.1]
        simpa [Metric.mem_closedBall, dist_eq_norm] using hle⟩, by
      change ‖b • x.1‖ ≤ b
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb0]
      have hx : ‖x.1‖ ≤ 1 := norm_le_one_closedBall x
      nlinarith⟩
  invFun y :=
    ⟨b⁻¹ • y.1.1, by
      have hy : ‖y.1.1‖ ≤ b := y.2
      have hle : ‖b⁻¹ • y.1.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb0)]
        have : b⁻¹ * ‖y.1.1‖ ≤ b⁻¹ * b :=
          mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hb0.le)
        rwa [inv_mul_cancel₀ (ne_of_gt hb0)] at this
      simpa [Metric.mem_closedBall, dist_eq_norm] using hle⟩
  left_inv x := by
    apply Subtype.ext
    change b⁻¹ • (b • x.1) = x.1
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hb0), one_smul]
  right_inv y := by
    apply Subtype.ext; apply Subtype.ext
    change b • (b⁻¹ • y.1.1) = y.1.1
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hb0), one_smul]
  continuous_toFun :=
    Continuous.subtype_mk
      (Continuous.subtype_mk
        (continuous_const.smul (continuous_subtype_val : Continuous (fun x : ClosedBall (p + 1) => x.1)))
        (fun x => by
          have hx : ‖x.1‖ ≤ 1 := norm_le_one_closedBall x
          have hle : ‖b • x.1‖ ≤ 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb0]; nlinarith [norm_nonneg x.1]
          simpa [Metric.mem_closedBall, dist_eq_norm] using hle))
      (fun x => by
        change ‖b • x.1‖ ≤ b
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb0]
        nlinarith [norm_le_one_closedBall x])
  continuous_invFun :=
    Continuous.subtype_mk
      (continuous_const.smul
        ((continuous_subtype_val : Continuous (fun x : ClosedBall (p + 1) => x.1)).comp
          (continuous_subtype_val : Continuous (fun y : DbSet p b => y.1))))
      (fun y => by
        have hy : ‖y.1.1‖ ≤ b := y.2
        have hle : ‖b⁻¹ • y.1.1‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb0)]
          have : b⁻¹ * ‖y.1.1‖ ≤ b⁻¹ * b := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hb0.le)
          rwa [inv_mul_cancel₀ (ne_of_gt hb0)] at this
        simpa [Metric.mem_closedBall, dist_eq_norm] using hle)

/-- Homotopy equivalence `closedBallBoundary p × F ↪ {x | r < ‖x.1‖} × F`. -/
noncomputable def homotopyEquiv_bdryProd_openAnnProd (p : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (F : Type) [TopologicalSpace F] :
    let V : Set (ClosedBall (p + 1)) := { x | r < ‖x.1‖ }
    let pr₁ : C(ClosedBall (p + 1) × F, ClosedBall (p + 1)) := ContinuousMap.fst
    ContinuousMap.HomotopyEquiv
      (pr₁ ⁻¹' closedBallBoundary p) (pr₁ ⁻¹' V) := by
  intro V pr₁
  have hsub : closedBallBoundary p ⊆ V := by
    rintro x ⟨s, rfl⟩
    change r < ‖(sb p s).1‖
    rw [norm_sb_eq_one p s]
    exact hr1
  let hsubProd : pr₁ ⁻¹' closedBallBoundary p ⊆ pr₁ ⁻¹' V := Set.preimage_mono hsub
  let iF : C(pr₁ ⁻¹' closedBallBoundary p, pr₁ ⁻¹' V) :=
    restrictPairMap (ContinuousMap.id _) hsubProd
  let rF : C(pr₁ ⁻¹' V, pr₁ ⁻¹' closedBallBoundary p) :=
    ⟨fun xf =>
      let x : OD p r := ⟨xf.1.1, xf.2⟩
      ⟨(openScaledBall p hr0 hr1 (1, x), xf.1.2), by
        change openScaledBall p hr0 hr1 (1, x) ∈ Set.range (sphereToClosedBall p)
        rw [openScaledBall_apply, scaledClosedBall_one]
        exact ⟨radialSphere p hr0 ⟨x.1, le_of_lt x.2⟩, rfl⟩⟩, by
      have hx_cont : Continuous (fun xf : pr₁ ⁻¹' V => (⟨xf.1.1, xf.2⟩ : OD p r)) :=
        Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
      exact Continuous.subtype_mk
        (((openScaledBall p hr0 hr1).continuous.comp (continuous_const.prod_mk hx_cont)).prod_mk
          (continuous_snd.comp continuous_subtype_val)) _⟩
  refine { toFun := iF, invFun := rF, left_inv := ?_, right_inv := ?_ }
  · have heq : rF.comp iF = ContinuousMap.id _ := by
      apply ContinuousMap.ext; intro xf
      rcases xf with ⟨⟨x, y⟩, hxy⟩
      apply Subtype.ext; apply Prod.ext
      · rcases hxy with ⟨s, hs⟩
        have hs' : sb p s = x := hs
        subst hs'
        change openScaledBall p hr0 hr1 (1, ⟨sb p s, _⟩) = sb p s
        rw [openScaledBall_apply, scaledClosedBall_boundary_any]
      · rfl
    rw [heq]
  · refine ⟨{
      toContinuousMap :=
        ⟨fun pxf =>
          let t := unitInterval.symm pxf.1
          let x : OD p r := ⟨pxf.2.1.1, pxf.2.2⟩
          ⟨(openScaledBall p hr0 hr1 (t, x), pxf.2.1.2),
            openScaledBall_norm_gt p hr0 hr1 t x⟩, by
          have ht_cont : Continuous (fun pxf : unitInterval × (pr₁ ⁻¹' V) => unitInterval.symm pxf.1) :=
            unitInterval.continuous_symm.comp continuous_fst
          have hx_cont : Continuous (fun pxf : unitInterval × (pr₁ ⁻¹' V) => (⟨pxf.2.1.1, pxf.2.2⟩ : OD p r)) :=
            Continuous.subtype_mk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)) _
          exact Continuous.subtype_mk
            (((openScaledBall p hr0 hr1).continuous.comp (ht_cont.prod_mk hx_cont)).prod_mk
              (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
            (fun pxf => openScaledBall_norm_gt p hr0 hr1 (unitInterval.symm pxf.1) ⟨pxf.2.1.1, pxf.2.2⟩)⟩
      map_zero_left := fun xf => by
        apply Subtype.ext; apply Prod.ext
        · simp; rfl
        · rfl
      map_one_left := fun xf => by
        apply Subtype.ext; apply Prod.ext
        · change openScaledBall p hr0 hr1 (unitInterval.symm 1, ⟨xf.1.1, xf.2⟩) = xf.1.1
          rw [unitInterval.symm_one, openScaledBall_apply, scaledClosedBall_zero]
        · rfl }⟩

/-- Homotopy equivalence `closedBallBoundary p ↪ {x | r < ‖x.1‖}` on the base ball. -/
noncomputable def homotopyEquiv_bdry_openAnn (p : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let V : Set (ClosedBall (p + 1)) := { x | r < ‖x.1‖ }
    ContinuousMap.HomotopyEquiv (closedBallBoundary p) V := by
  intro V
  have hsub : closedBallBoundary p ⊆ V := by
    rintro x ⟨s, rfl⟩
    change r < ‖(sb p s).1‖
    rw [norm_sb_eq_one p s]
    exact hr1
  let iB : C(closedBallBoundary p, V) := restrictPairMap (ContinuousMap.id _) hsub
  have hrB_mem : ∀ x : V, openScaledBall p hr0 hr1 (1, x) ∈ closedBallBoundary p := fun x => by
    change openScaledBall p hr0 hr1 (1, x) ∈ Set.range (sphereToClosedBall p)
    rw [openScaledBall_apply, scaledClosedBall_one]
    exact ⟨radialSphere p hr0 ⟨x.1, le_of_lt x.2⟩, rfl⟩
  let rB : C(V, closedBallBoundary p) :=
    ⟨fun x => ⟨openScaledBall p hr0 hr1 (1, x), hrB_mem x⟩,
      Continuous.subtype_mk
        ((openScaledBall p hr0 hr1).continuous.comp (continuous_const.prod_mk continuous_id))
        hrB_mem⟩
  refine { toFun := iB, invFun := rB, left_inv := ?_, right_inv := ?_ }
  · have heq : rB.comp iB = ContinuousMap.id _ := by
      apply ContinuousMap.ext; intro x
      rcases x with ⟨xval, hx⟩
      apply Subtype.ext
      rcases hx with ⟨s, hs⟩
      have hs' : sb p s = xval := hs
      subst hs'
      change openScaledBall p hr0 hr1 (1, ⟨sb p s, _⟩) = sb p s
      rw [openScaledBall_apply, scaledClosedBall_boundary_any]
    rw [heq]
  · refine ⟨{
      toContinuousMap :=
        ⟨fun px =>
          ⟨openScaledBall p hr0 hr1 (unitInterval.symm px.1, px.2),
            openScaledBall_norm_gt p hr0 hr1 (unitInterval.symm px.1) px.2⟩,
          Continuous.subtype_mk
            ((openScaledBall p hr0 hr1).continuous.comp
              ((unitInterval.continuous_symm.comp continuous_fst).prod_mk continuous_snd)) _⟩
      map_zero_left := fun x => by
        apply Subtype.ext; simp; rfl
      map_one_left := fun x => by
        apply Subtype.ext
        change openScaledBall p hr0 hr1 (unitInterval.symm 1, x) = x.1
        rw [unitInterval.symm_one, openScaledBall_apply, scaledClosedBall_zero] }⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision
