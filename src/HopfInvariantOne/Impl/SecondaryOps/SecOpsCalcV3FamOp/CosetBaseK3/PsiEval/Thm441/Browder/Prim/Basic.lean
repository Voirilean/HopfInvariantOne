import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Prim.Homotopy
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Basic

/-!
# Primitivity of Cohomology Suspension Classes on `ΩY` (Adams Addendum §4.4)

Proves `LoopSuspPrimitive`: for any pointed space `(Y, y₀)`, `n ≥ 1`, and
`w ∈ H^{n+1}(Y; ℤ₂)`, the cohomology suspension class
`x = σ⁻¹(ev*(w)) ∈ H^n(Ω(Y, y₀); ℤ₂)` satisfies `μ*(x) = π₁*(x) + π₂*(x)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Prim.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.SphereCoho
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Prim

/-! ### Relative Cohomology and Triple Exactness Helpers -/

private lemma zmod2_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    v + v = 0 := by
  have h : (2 : ZMod 2) • v = 0 := by simp [CharTwo.two_eq_zero]
  simpa [two_smul] using h

private lemma relCohomologyMap_congr_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : C(X, Y)} (hfg : f = g)
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (n : ℕ) :
    relCohomologyMap f hf n = relCohomologyMap g hg n := by
  subst hfg; rfl

private lemma relCohomologyMap_eq_zero_of_set_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A₁ A₂ : Set X} (hA : A₁ = A₂) {B : Set Y} (f : C(X, Y))
    (hf₁ : Set.MapsTo f A₁ B) (hf₂ : Set.MapsTo f A₂ B) (n : ℕ)
    (u : RelSingCohomology Y B n)
    (h : relCohomologyMap f hf₂ n u = 0) :
    relCohomologyMap f hf₁ n u = 0 := by
  subst hA; exact h

private lemma relToAbsMap_relCohomologyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (g : C(X, Y)) (hg : Set.MapsTo g A B) (n : ℕ)
    (z : RelSingCohomology Y B (n + 1)) :
    relToAbsMap X A (n + 1) (relCohomologyMap g hg (n + 1) z) =
      cohomologyMap g (n + 1) (relToAbsMap Y B (n + 1) z) := by
  induction z using Submodule.Quotient.induction_on with
  | _ φ => rfl

private lemma relCohomologyMap_const_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) {B : Set Y} {y₀ : Y} (hy₀ : y₀ ∈ B) (n : ℕ)
    (z : RelSingCohomology Y B (n + 1)) :
    relCohomologyMap (A := A) (B := B)
      (ContinuousMap.const X y₀) (fun _ _ => hy₀) (n + 1) z = 0 := by
  induction z using Submodule.Quotient.induction_on with
  | _ φ =>
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨0, ?_⟩
      rw [map_zero]
      apply Subtype.ext; apply Subtype.ext; ext σ
      symm
      apply φ.1.2
      rintro _ ⟨t, rfl⟩
      exact hy₀

private lemma exists_relLift_singleton {Y : Type} [TopologicalSpace Y] (y₀ : Y) (n : ℕ)
    (w : SingCohomology Y (n + 1)) :
    ∃ w_rel : RelSingCohomology Y ({y₀} : Set Y) (n + 1),
      relToAbsMap Y ({y₀} : Set Y) (n + 1) w_rel = w := by
  obtain ⟨_, hles⟩ := long_exact_sequence_pair
  have hker := (hles Y ({y₀} : Set Y)).2 (n + 1)
  have hsub : Subsingleton (SingCohomology (↑({y₀} : Set Y)) (n + 1)) := by
    have e : (↑({y₀} : Set Y)) ≃ₜ PUnit.{1} :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => ⟨y₀, Set.mem_singleton y₀⟩
        left_inv := fun x => Subtype.ext (Set.mem_singleton_iff.mp x.2).symm
        right_inv := fun _ => rfl
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
    have hcomp :
        (cohomologyMap (e : C(↑({y₀} : Set Y), PUnit.{1})) (n + 1)).comp
          (cohomologyMap (e.symm : C(PUnit.{1}, ↑({y₀} : Set Y))) (n + 1)) = LinearMap.id := by
      rw [← cohomologyMap_comp]
      have hid : (e.symm : C(PUnit.{1}, ↑({y₀} : Set Y))).comp
          (e : C(↑({y₀} : Set Y), PUnit.{1})) = ContinuousMap.id _ := by
        ext x; exact congrArg Subtype.val (e.left_inv x)
      rw [hid, cohomologyMap_id]
    haveI := subsingleton_singCohomology_punit_succ n
    refine ⟨fun a b => ?_⟩
    have ha : cohomologyMap (e.symm : C(PUnit.{1}, ↑({y₀} : Set Y))) (n + 1) a =
        cohomologyMap (e.symm : C(PUnit.{1}, ↑({y₀} : Set Y))) (n + 1) b := Subsingleton.elim _ _
    have := congrArg (cohomologyMap (e : C(↑({y₀} : Set Y), PUnit.{1})) (n + 1)) ha
    have h1 := LinearMap.congr_fun hcomp a
    have h2 := LinearMap.congr_fun hcomp b
    simpa [LinearMap.comp_apply] using h1.symm.trans (this.trans h2)
  have hw_ker : w ∈ LinearMap.ker (cohomologyMap (subtypeIncl ({y₀} : Set Y)) (n + 1)) := by
    rw [LinearMap.mem_ker]
    exact Subsingleton.elim _ _
  rw [← hker.1] at hw_ker
  exact hw_ker

private lemma rel_triple_exact {Z : Type} [TopologicalSpace Z] {M A : Set Z}
    (hMA : M ⊆ A) (n : ℕ) (z : RelSingCohomology Z M (n + 1))
    (hz : relCohomologyMap (X := ↑A) (Y := Z)
      (A := { x : ↑A | (x : Z) ∈ M }) (B := M)
      (subtypeIncl A) (fun _ hx => hx) (n + 1) z = 0) :
    ∃ u : RelSingCohomology Z A (n + 1),
      relCohomologyMap (ContinuousMap.id Z) hMA (n + 1) u = z := by
  induction z using Submodule.Quotient.induction_on with
  | _ φ =>
      change Submodule.Quotient.mk _ = 0 at hz
      rw [Submodule.Quotient.mk_eq_zero] at hz
      rcases hz with ⟨β, hβ⟩
      let β_ext : RelSingCochain Z M n :=
        ⟨fun σ =>
          open Classical in
          if hσ : Set.range σ ⊆ A then
            β.1 ⟨fun t => ⟨σ t, hσ ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩
          else 0,
        by
          open Classical in
          intro σ hσM
          have hσA : Set.range σ ⊆ A := hσM.trans hMA
          dsimp only
          rw [dif_pos hσA]
          apply β.2
          rintro _ ⟨t, rfl⟩
          exact hσM ⟨t, rfl⟩⟩
      let φ' : RelSingCochain Z M (n + 1) := φ.1 + relCoboundary Z M n β_ext
      have hφ'_vanish : ∀ σ : SingSimplex Z (n + 1), Set.range σ ⊆ A → φ'.1 σ = 0 := by
        open Classical in
        intro σ hσA
        let σ_lift : SingSimplex (↑A) (n + 1) :=
          ⟨fun t => ⟨σ t, hσA ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩
        have hface : ∀ i : Fin (n + 2),
            β_ext.1 (σ.comp (faceMap i)) = β.1 (σ_lift.comp (faceMap i)) := by
          intro i
          have hiA : Set.range (σ.comp (faceMap i)) ⊆ A := by
            rintro _ ⟨t, rfl⟩; exact hσA ⟨faceMap i t, rfl⟩
          change (if h : Set.range (σ.comp (faceMap i)) ⊆ A then _ else 0) = _
          rw [dif_pos hiA]
          congr 1
        have hcob : (relCoboundary Z M n β_ext).1 σ = φ.1.1 σ := by
          change ∑ i : Fin (n + 2), β_ext.1 (σ.comp (faceMap i)) = φ.1.1 σ
          simp_rw [hface]
          exact congrFun (congrArg (fun x => x.1.1) hβ) σ_lift
        change φ.1.1 σ + (relCoboundary Z M n β_ext).1 σ = 0
        rw [hcob]
        exact CharTwo.add_self_eq_zero _
      let u_coc : LinearMap.ker (relCoboundary Z A (n + 1)) :=
        ⟨⟨φ'.1, hφ'_vanish⟩, by
          apply Subtype.ext; ext σ
          have h1 : coboundary Z (n + 1) φ.1.1 = 0 := congrArg Subtype.val φ.2
          have h2 : coboundary Z (n + 1) (coboundary Z n β_ext.1) = 0 :=
            LinearMap.congr_fun (coboundary_comp_coboundary Z n) β_ext.1
          change coboundary Z (n + 1) (φ.1.1 + coboundary Z n β_ext.1) σ = 0
          rw [map_add, h1, h2, add_zero]; rfl⟩
      refine ⟨Submodule.Quotient.mk u_coc, ?_⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk φ
      rw [Submodule.Quotient.eq]
      refine ⟨β_ext, ?_⟩
      apply Subtype.ext; apply Subtype.ext; ext σ
      change (relCoboundary Z M n β_ext).1 σ = (φ.1.1 σ + (relCoboundary Z M n β_ext).1 σ) - φ.1.1 σ
      rw [add_sub_cancel_left]

/-! ### Main Theorem -/

theorem loopSuspPrimitive : LoopSuspPrimitive := by
  intro S σ _ hσ Y _ y₀ n hn w
  dsimp only
  apply (σ.susp n hn).injective
  rw [map_add, hσ.natural, hσ.natural, hσ.natural, (σ.susp n hn).apply_symm_apply]
  rw [← LinearMap.comp_apply, ← cohomologyMap_comp,
      ← LinearMap.comp_apply, ← cohomologyMap_comp,
      ← LinearMap.comp_apply, ← cohomologyMap_comp]
  rw [homotopy_invariance (htpyPrime Y y₀) (n + 1),
      homotopy_invariance (htpyOne Y y₀) (n + 1),
      homotopy_invariance (htpyTwo Y y₀) (n + 1)]
  obtain ⟨w_rel, hw_rel⟩ := exists_relLift_singleton y₀ n w
  let X := LoopSpace Y y₀ × LoopSpace Y y₀
  let Z := Suspension X
  let U_top : Set Z := { z | (2 / 3 : ℝ) < (suspHeight z : ℝ) }
  let A_bot : Set Z := U_topᶜ
  let A_top : Set Z := { z | (1 / 3 : ℝ) ≤ (suspHeight z : ℝ) }
  let M : Set Z := A_bot ∩ A_top
  have hfOne_maps : Set.MapsTo (fOne Y y₀) A_top ({y₀} : Set Y) := by
    intro z hz
    induction z using Quot.ind with
    | _ q =>
        have hq : (1 / 3 : ℝ) ≤ (q.2 : ℝ) := hz
        change q.1.1.1 (alpha1 q.2) = y₀
        rw [alpha1_eq_one hq, q.1.1.2.2]
  have hfTwo_maps : Set.MapsTo (fTwo Y y₀) A_bot ({y₀} : Set Y) := by
    intro z hz
    induction z using Quot.ind with
    | _ q =>
        have hq : (q.2 : ℝ) ≤ 2 / 3 := not_lt.mp hz
        change q.1.2.1 (alpha2 q.2) = y₀
        rw [alpha2_eq_zero hq, q.1.2.2.1]
  have hfPrime_maps : Set.MapsTo (fPrime Y y₀) M ({y₀} : Set Y) := by
    intro z hz
    induction z using Quot.ind with
    | _ q =>
        have hq1 : (q.2 : ℝ) ≤ 2 / 3 := not_lt.mp hz.1
        have hq2 : (1 / 3 : ℝ) ≤ (q.2 : ℝ) := hz.2
        change (if (q.2 : ℝ) ≤ 1 / 2 then q.1.1.1 (alpha1 q.2) else q.1.2.1 (alpha2 q.2)) = y₀
        by_cases hle : (q.2 : ℝ) ≤ 1 / 2
        · rw [if_pos hle, alpha1_eq_one hq2, q.1.1.2.2]
        · rw [if_neg hle, alpha2_eq_zero hq1, q.1.2.2.1]
  let j₁ := relCohomologyMap (ContinuousMap.id Z) (Set.inter_subset_right : M ⊆ A_top) (n + 1)
  let j₂ := relCohomologyMap (ContinuousMap.id Z) (Set.inter_subset_left : M ⊆ A_bot) (n + 1)
  let Δ : RelSingCohomology Z M (n + 1) :=
    relCohomologyMap (fPrime Y y₀) hfPrime_maps (n + 1) w_rel +
      j₁ (relCohomologyMap (fOne Y y₀) hfOne_maps (n + 1) w_rel) +
      j₂ (relCohomologyMap (fTwo Y y₀) hfTwo_maps (n + 1) w_rel)
  have h_top_zero :
      relCohomologyMap (X := ↑A_top) (Y := Z)
        (A := { x : ↑A_top | (x : Z) ∈ M }) (B := M)
        (subtypeIncl A_top) (fun _ hx => hx) (n + 1) Δ = 0 := by
    simp only [Δ, map_add, j₁, j₂]
    rw [← LinearMap.comp_apply, ← relCohomologyMap_comp,
        ← LinearMap.comp_apply, ← relCohomologyMap_comp,
        ← LinearMap.comp_apply, ← relCohomologyMap_comp,
        ← LinearMap.comp_apply, ← relCohomologyMap_comp,
        ← LinearMap.comp_apply, ← relCohomologyMap_comp]
    have heq_f2 : (fPrime Y y₀).comp (subtypeIncl A_top) =
        (fTwo Y y₀).comp ((ContinuousMap.id Z).comp (subtypeIncl A_top)) := by
      ext z
      rcases z with ⟨z, hz⟩
      induction z using Quot.ind with
      | _ q =>
          have hq : (1 / 3 : ℝ) ≤ (q.2 : ℝ) := hz
          change (if (q.2 : ℝ) ≤ 1 / 2 then q.1.1.1 (alpha1 q.2) else q.1.2.1 (alpha2 q.2)) =
            q.1.2.1 (alpha2 q.2)
          by_cases hle : (q.2 : ℝ) ≤ 1 / 2
          · rw [if_pos hle, alpha1_eq_one hq, alpha2_eq_zero (by linarith), q.1.1.2.2, q.1.2.2.1]
          · rw [if_neg hle]
    have heq_f1 : (fOne Y y₀).comp ((ContinuousMap.id Z).comp (subtypeIncl A_top)) =
        ContinuousMap.const (↑A_top) y₀ := by
      ext z; exact hfOne_maps z.2
    have hterm1 :
        relCohomologyMap (A := { x : ↑A_top | (x : Z) ∈ M }) (B := ({y₀} : Set Y))
          ((fOne Y y₀).comp ((ContinuousMap.id Z).comp (subtypeIncl A_top)))
          (fun _ hx => hfOne_maps (Set.inter_subset_right hx)) (n + 1) w_rel = 0 := by
      rw [relCohomologyMap_congr_map heq_f1 _ (fun _ _ => Set.mem_singleton y₀)]
      exact relCohomologyMap_const_eq_zero { x : ↑A_top | (x : Z) ∈ M }
        (Set.mem_singleton y₀) n w_rel
    have hterm2 :
        relCohomologyMap (A := { x : ↑A_top | (x : Z) ∈ M }) (B := ({y₀} : Set Y))
          ((fPrime Y y₀).comp (subtypeIncl A_top))
          (fun _ hx => hfPrime_maps hx) (n + 1) w_rel =
        relCohomologyMap (A := { x : ↑A_top | (x : Z) ∈ M }) (B := ({y₀} : Set Y))
          ((fTwo Y y₀).comp ((ContinuousMap.id Z).comp (subtypeIncl A_top)))
          (fun _ hx => hfTwo_maps (Set.inter_subset_left hx)) (n + 1) w_rel := by
      rw [relCohomologyMap_congr_map heq_f2]
    rw [hterm1, add_zero, hterm2]
    exact zmod2_add_self _
  obtain ⟨u, hu⟩ := rel_triple_exact (Set.inter_subset_right : M ⊆ A_top) n Δ h_top_zero
  have h_bot_zero :
      relCohomologyMap (X := ↑A_bot) (Y := Z)
        (A := { x : ↑A_bot | (x : Z) ∈ M }) (B := M)
        (subtypeIncl A_bot) (fun _ hx => hx) (n + 1) Δ = 0 := by
    simp only [Δ, map_add, j₁, j₂]
    rw [← LinearMap.comp_apply, ← relCohomologyMap_comp,
        ← LinearMap.comp_apply, ← relCohomologyMap_comp,
        ← LinearMap.comp_apply, ← relCohomologyMap_comp,
        ← LinearMap.comp_apply, ← relCohomologyMap_comp,
        ← LinearMap.comp_apply, ← relCohomologyMap_comp]
    have heq_f1 : (fPrime Y y₀).comp (subtypeIncl A_bot) =
        (fOne Y y₀).comp ((ContinuousMap.id Z).comp (subtypeIncl A_bot)) := by
      ext z
      rcases z with ⟨z, hz⟩
      induction z using Quot.ind with
      | _ q =>
          have hq : (q.2 : ℝ) ≤ 2 / 3 := not_lt.mp hz
          change (if (q.2 : ℝ) ≤ 1 / 2 then q.1.1.1 (alpha1 q.2) else q.1.2.1 (alpha2 q.2)) =
            q.1.1.1 (alpha1 q.2)
          by_cases hle : (q.2 : ℝ) ≤ 1 / 2
          · rw [if_pos hle]
          · rw [if_neg hle, alpha2_eq_zero hq, alpha1_eq_one (by linarith), q.1.2.2.1, q.1.1.2.2]
    have heq_f2 : (fTwo Y y₀).comp ((ContinuousMap.id Z).comp (subtypeIncl A_bot)) =
        ContinuousMap.const (↑A_bot) y₀ := by
      ext z; exact hfTwo_maps z.2
    have hterm2 :
        relCohomologyMap (A := { x : ↑A_bot | (x : Z) ∈ M }) (B := ({y₀} : Set Y))
          ((fTwo Y y₀).comp ((ContinuousMap.id Z).comp (subtypeIncl A_bot)))
          (fun _ hx => hfTwo_maps (Set.inter_subset_left hx)) (n + 1) w_rel = 0 := by
      rw [relCohomologyMap_congr_map heq_f2 _ (fun _ _ => Set.mem_singleton y₀)]
      exact relCohomologyMap_const_eq_zero { x : ↑A_bot | (x : Z) ∈ M }
        (Set.mem_singleton y₀) n w_rel
    have hterm1 :
        relCohomologyMap (A := { x : ↑A_bot | (x : Z) ∈ M }) (B := ({y₀} : Set Y))
          ((fPrime Y y₀).comp (subtypeIncl A_bot))
          (fun _ hx => hfPrime_maps hx) (n + 1) w_rel =
        relCohomologyMap (A := { x : ↑A_bot | (x : Z) ∈ M }) (B := ({y₀} : Set Y))
          ((fOne Y y₀).comp ((ContinuousMap.id Z).comp (subtypeIncl A_bot)))
          (fun _ hx => hfOne_maps (Set.inter_subset_right hx)) (n + 1) w_rel := by
      rw [relCohomologyMap_congr_map heq_f1]
    rw [hterm2, add_zero, hterm1]
    exact zmod2_add_self _
  have hUA : closure U_top ⊆ interior A_top := by
    have hcl : closure U_top ⊆ { z : Z | (2 / 3 : ℝ) ≤ (suspHeight z : ℝ) } := by
      refine closure_minimal
        (fun z (hz : (2 / 3 : ℝ) < (suspHeight z : ℝ)) =>
          (le_of_lt hz : (2 / 3 : ℝ) ≤ (suspHeight z : ℝ))) ?_
      exact isClosed_Ici.preimage (continuous_subtype_val.comp suspHeight.continuous)
    have hint : { z : Z | (1 / 3 : ℝ) < (suspHeight z : ℝ) } ⊆ interior A_top := by
      refine interior_maximal
        (fun z (hz : (1 / 3 : ℝ) < (suspHeight z : ℝ)) =>
          (le_of_lt hz : (1 / 3 : ℝ) ≤ (suspHeight z : ℝ))) ?_
      exact isOpen_Ioi.preimage (continuous_subtype_val.comp suspHeight.continuous)
    intro z hz
    have h1 : (2 / 3 : ℝ) ≤ (suspHeight z : ℝ) := hcl hz
    exact hint (by linarith : (1 / 3 : ℝ) < (suspHeight z : ℝ))
  have hexc := (excision U_top A_top hUA (n + 1)).1
  have hu_zero : u = 0 := by
    apply hexc
    rw [map_zero]
    have hA_eq : ({ x : ↑(U_topᶜ : Set Z) | (x : Z) ∈ A_top } : Set ↑(U_topᶜ : Set Z)) =
        { x : ↑(U_topᶜ : Set Z) | (x : Z) ∈ M } := by
      ext x
      constructor
      · intro hx; exact ⟨x.2, hx⟩
      · intro hx; exact hx.2
    have h_bot_u :
        relCohomologyMap (X := ↑(U_topᶜ : Set Z)) (Y := Z)
          (A := { x : ↑(U_topᶜ : Set Z) | (x : Z) ∈ M }) (B := A_top)
          (subtypeIncl (U_topᶜ : Set Z)) (fun _ hx => hx.2) (n + 1) u = 0 := by
      rw [← hu] at h_bot_zero
      change (relCohomologyMap (subtypeIncl A_bot) (fun _ hx => hx) (n + 1)).comp
        (relCohomologyMap (ContinuousMap.id Z) (Set.inter_subset_right : M ⊆ A_top) (n + 1)) u = 0
        at h_bot_zero
      rw [← relCohomologyMap_comp] at h_bot_zero
      rwa [relCohomologyMap_congr_map (ContinuousMap.id_comp (subtypeIncl A_bot)) _ (fun _ hx => hx.2)]
        at h_bot_zero
    exact relCohomologyMap_eq_zero_of_set_eq hA_eq (subtypeIncl (U_topᶜ : Set Z))
      (fun _ hx => hx) (fun _ hx => hx.2) (n + 1) u h_bot_u
  have hΔ_zero : Δ = 0 := by rw [← hu, hu_zero, map_zero]
  have habs := congrArg (relToAbsMap Z M (n + 1)) hΔ_zero
  simp only [Δ, map_add, map_zero, j₁, j₂] at habs
  rw [relToAbsMap_relCohomologyMap, relToAbsMap_relCohomologyMap, relToAbsMap_relCohomologyMap,
      relToAbsMap_relCohomologyMap, relToAbsMap_relCohomologyMap,
      cohomologyMap_id, LinearMap.id_apply, LinearMap.id_apply, hw_rel] at habs
  have hadd := congrArg (· + (cohomologyMap (fOne Y y₀) (n + 1) w +
      cohomologyMap (fTwo Y y₀) (n + 1) w)) habs
  simp only [zero_add] at hadd
  calc cohomologyMap (fPrime Y y₀) (n + 1) w
      = cohomologyMap (fPrime Y y₀) (n + 1) w +
          ((cohomologyMap (fOne Y y₀) (n + 1) w + cohomologyMap (fTwo Y y₀) (n + 1) w) +
           (cohomologyMap (fOne Y y₀) (n + 1) w + cohomologyMap (fTwo Y y₀) (n + 1) w)) := by
          rw [zmod2_add_self, add_zero]
    _ = (cohomologyMap (fPrime Y y₀) (n + 1) w + cohomologyMap (fOne Y y₀) (n + 1) w +
          cohomologyMap (fTwo Y y₀) (n + 1) w) +
          (cohomologyMap (fOne Y y₀) (n + 1) w + cohomologyMap (fTwo Y y₀) (n + 1) w) := by abel
    _ = cohomologyMap (fOne Y y₀) (n + 1) w + cohomologyMap (fTwo Y y₀) (n + 1) w := hadd

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Prim.Basic
