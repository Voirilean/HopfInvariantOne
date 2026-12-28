import HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Model
import HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.FinAdditive
import HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.AsymDiskCup
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.OpenTriad.Main
import HopfInvariantOne.Impl.Cohomology.CupStruct.Main
import HopfInvariantOne.Specs.ProjectiveSpaces
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Inductive cup-product step on finite complex projective spaces `ℂP^n`

Proves `cpn_cupPowEven_ne_zero`: for every `m : ℕ` and every `y ∈ H²(ℂP^{m+2}; ℤ₂)`, if
`i*(y) ≠ 0` and `(i*(y))^{m+1} ≠ 0` on `ℂP^{m+1}` (where `i : ℂP^{m+1} ↪ ℂP^{m+2}`), then
`y^{m+2} ≠ 0` in `H^{2m+4}(ℂP^{m+2}; ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.CupStep

open scoped BigOperators
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CupSquareFromSlicesAux
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.Model
open HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.FinAdditive
open HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.AsymDiskCup

/-! ### Cochain injectivity for nested pairs `(X, A) ↪ (X, B)` -/

/-- If `A ⊆ B ⊆ X` and the inclusion `A ↪ B` induces an injective map on `H^{n+1}`,
then `(X, A) ↪ (X, B)` induces an injective map `H^{n+2}(X, B) → H^{n+2}(X, A)`. -/
lemma relCohomologyMap_id_injective {X : Type} [TopologicalSpace X] {A B : Set X}
    (hAB : A ⊆ B) (n : ℕ)
    (hinj : Function.Injective
      (cohomologyMap (⟨fun x : A => ⟨x.1, hAB x.2⟩,
        continuous_subtype_val.subtype_mk _⟩ : C(A, B)) (n + 1))) :
    Function.Injective
      (relCohomologyMap (ContinuousMap.id X) (fun _ hx => hAB hx) (n + 2)) := by
  classical
  let iB : C(B, X) := subtypeIncl B
  let iAB : C(A, B) := ⟨fun x => ⟨x.1, hAB x.2⟩, continuous_subtype_val.subtype_mk _⟩
  rw [injective_iff_map_eq_zero]
  intro c hc
  induction c using Submodule.Quotient.induction_on with
  | _ φ =>
    change Submodule.Quotient.mk _ = (0 : RelSingCohomology X A (n + 2)) at hc
    rw [Submodule.Quotient.mk_eq_zero] at hc
    rcases hc with ⟨ψ, hψ⟩
    have hψ_val : coboundary X (n + 1) ψ.1 = φ.1.1 :=
      congrArg (fun z : LinearMap.ker (relCoboundary X A (n + 2)) => z.1.1) hψ
    let ψB : SingCochain B (n + 1) := cochainPullback iB (n + 1) ψ.1
    have hψB_coc : coboundary B (n + 1) ψB = 0 := by
      rw [coboundary_pullback, hψ_val]
      ext τ
      exact φ.1.2 (iB.comp τ) (by rintro _ ⟨t, rfl⟩; exact (τ t).2)
    let cB : SingCohomology B (n + 1) :=
      Submodule.Quotient.mk ⟨ψB, LinearMap.mem_ker.mpr hψB_coc⟩
    have hcB_zero : cohomologyMap iAB (n + 1) cB = 0 := by
      change Submodule.Quotient.mk _ = (0 : SingCohomology A (n + 1))
      have hpull_zero : cochainPullback iAB (n + 1) ψB = 0 := by
        ext τ
        change ψ.1 (iB.comp (iAB.comp τ)) = 0
        exact ψ.2 (iB.comp (iAB.comp τ)) (by rintro _ ⟨t, rfl⟩; exact (τ t).2)
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨0, Subtype.ext (by simp [hpull_zero])⟩
    have hcB0 : cB = 0 := hinj (by rw [hcB_zero, map_zero])
    rw [Submodule.Quotient.mk_eq_zero] at hcB0
    rcases hcB0 with ⟨η, hη⟩
    have hη_val : coboundary B n η = ψB := congrArg Subtype.val hη
    let ηX : SingCochain X n := fun σ =>
      if h : Set.range σ ⊆ B then
        η ⟨fun t => ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩
      else 0
    have hηX_pull : cochainPullback iB n ηX = η := by
      ext τ
      have hsub : Set.range (iB.comp τ) ⊆ B := by rintro _ ⟨t, rfl⟩; exact (τ t).2
      change dite (Set.range (iB.comp τ) ⊆ B) _ _ = η τ
      rw [dif_pos hsub]
      congr 1
    let ψ' : RelSingCochain X B (n + 1) :=
      ⟨ψ.1 + coboundary X n ηX, by
        intro σ hσ
        let τ : SingSimplex B (n + 1) := ⟨fun t => ⟨σ t, hσ ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩
        have hσeq : σ = iB.comp τ := by ext t; rfl
        rw [hσeq]
        change ψ.1 (iB.comp τ) + (coboundary X n ηX) (iB.comp τ) = 0
        have h1 : (coboundary X n ηX) (iB.comp τ) = (cochainPullback iB (n + 1) (coboundary X n ηX)) τ := rfl
        rw [h1, ← coboundary_pullback, hηX_pull, hη_val]
        change ψB τ + ψB τ = 0
        exact CharTwo.add_self_eq_zero (ψB τ)⟩
    change Submodule.Quotient.mk φ = (0 : RelSingCohomology X B (n + 2))
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨ψ', ?_⟩
    apply Subtype.ext; apply Subtype.ext
    change coboundary X (n + 1) (ψ.1 + coboundary X n ηX) = φ.1.1
    rw [map_add, hψ_val]
    have hdd : coboundary X (n + 1) (coboundary X n ηX) = 0 :=
      LinearMap.congr_fun (coboundary_comp_coboundary X n) ηX
    rw [hdd, add_zero]

/-! ### Uniform support-open sets `cpSupportOpen e ⊆ CPn k` and deformation retraction onto `CPn r` -/

private noncomputable def supportSum {k r : ℕ} (e : Fin (r + 1) ↪ Fin (k + 1))
    (z : UnitSphereC k) : ℝ :=
  ∑ j : Fin (r + 1), ‖z.1 (e j)‖ ^ 2

private lemma supportSum_le_one {k r : ℕ} (e : Fin (r + 1) ↪ Fin (k + 1)) (z : UnitSphereC k) :
    supportSum e z ≤ 1 := by
  calc supportSum e z
      = ∑ i ∈ Finset.univ.map e, ‖z.1 i‖ ^ 2 := by simp [supportSum, Finset.sum_map]
    _ ≤ ∑ i : Fin (k + 1), ‖z.1 i‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    _ = 1 := z.2

private lemma supportSum_comp_eq {k r : ℕ} (e : Fin (r + 1) ↪ Fin (k + 1))
    {z w : UnitSphereC k} (h : (cpSetoid k).r z w) :
    supportSum e z = supportSum e w := by
  rcases h with ⟨u, hu, hzw⟩
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hzw (e j), norm_mul, hu, one_mul]

private noncomputable def cpSupportSumFun {k r : ℕ} (e : Fin (r + 1) ↪ Fin (k + 1))
    (x : CPn k) : ℝ :=
  Quotient.liftOn x (supportSum e) (fun _ _ h => supportSum_comp_eq e h)

private lemma continuous_cpSupportSumFun {k r : ℕ} (e : Fin (r + 1) ↪ Fin (k + 1)) :
    Continuous (cpSupportSumFun e) :=
  continuous_quot_lift _ (continuous_finset_sum _ fun j _ =>
    (continuous_norm.comp ((continuous_apply (e j)).comp continuous_subtype_val)).pow 2)

/-- Open subset `{ [z] ∈ CPn k | 0 < ∑ j, ‖z (e j)‖² }`. -/
def cpSupportOpen {k r : ℕ} (e : Fin (r + 1) ↪ Fin (k + 1)) : Set (CPn k) :=
  { x | 0 < cpSupportSumFun e x }

lemma isOpen_cpSupportOpen {k r : ℕ} (e : Fin (r + 1) ↪ Fin (k + 1)) :
    IsOpen (cpSupportOpen e) :=
  isOpen_lt continuous_const (continuous_cpSupportSumFun e)

private noncomputable def cpSupportEmbedVec {k r : ℕ} (e : Fin (r + 1) ↪ Fin (k + 1))
    (z : UnitSphereC r) : UnitSphereC k :=
  ⟨fun i => if h : ∃ j, e j = i then z.1 (Classical.choose h) else 0, by
    have hsum : ∑ i : Fin (k + 1),
        ‖if h : ∃ j, e j = i then z.1 (Classical.choose h) else 0‖ ^ 2 =
        ∑ i ∈ Finset.univ.map e,
          ‖if h : ∃ j, e j = i then z.1 (Classical.choose h) else 0‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have hnot : ¬ ∃ j, e j = i := by
        rintro ⟨j, rfl⟩; exact hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      simp [hnot]
    rw [hsum, Finset.sum_map]
    have hterm : ∀ j : Fin (r + 1),
        ‖if h : ∃ j', e j' = e j then z.1 (Classical.choose h) else 0‖ ^ 2 = ‖z.1 j‖ ^ 2 := by
      intro j
      have hex : ∃ j', e j' = e j := ⟨j, rfl⟩
      rw [dif_pos hex, e.injective (Classical.choose_spec hex)]
    simp_rw [hterm]; exact z.2⟩

private lemma cpSupportEmbedVec_apply {k r : ℕ} (e : Fin (r + 1) ↪ Fin (k + 1))
    (z : UnitSphereC r) (j : Fin (r + 1)) :
    (cpSupportEmbedVec e z).1 (e j) = z.1 j := by
  have hex : ∃ j', e j' = e j := ⟨j, rfl⟩
  change (if h : ∃ j', e j' = e j then z.1 (Classical.choose h) else 0) = z.1 j
  rw [dif_pos hex, e.injective (Classical.choose_spec hex)]

private lemma supportSum_cpSupportEmbedVec {k r : ℕ} (e : Fin (r + 1) ↪ Fin (k + 1))
    (z : UnitSphereC r) :
    supportSum e (cpSupportEmbedVec e z) = 1 := by
  simp only [supportSum, cpSupportEmbedVec_apply]; exact z.2

private noncomputable def cpSupportIncl {k r : ℕ} (e : Fin (r + 1) ↪ Fin (k + 1)) :
    C(CPn r, cpSupportOpen e) where
  toFun x :=
    Quotient.liftOn x
      (fun z => ⟨Quotient.mk (cpSetoid k) (cpSupportEmbedVec e z), by
        change 0 < supportSum e (cpSupportEmbedVec e z)
        rw [supportSum_cpSupportEmbedVec]; norm_num⟩)
      (by
        intro z w ⟨u, hu, hzw⟩
        apply Subtype.ext
        refine @Quotient.sound _ (cpSetoid k) _ _ ⟨u, hu, fun i => ?_⟩
        change (if h : ∃ j, e j = i then w.1 (Classical.choose h) else 0) =
          u * (if h : ∃ j, e j = i then z.1 (Classical.choose h) else 0)
        by_cases h : ∃ j, e j = i
        · rw [dif_pos h, dif_pos h, hzw]
        · rw [dif_neg h, dif_neg h, mul_zero])
  continuous_toFun := by
    apply continuous_quot_lift
    apply Continuous.subtype_mk
    apply continuous_quot_mk.comp
    apply Continuous.subtype_mk
    apply continuous_pi; intro i
    by_cases h : ∃ j, e j = i
    · simp only [cpSupportEmbedVec, dif_pos h]
      exact (continuous_apply _).comp continuous_subtype_val
    · simp only [cpSupportEmbedVec, dif_neg h]
      exact continuous_const

private noncomputable def cpSupportRetract {k r : ℕ} (e : Fin (r + 1) ↪ Fin (k + 1)) :
    C(cpSupportOpen e, CPn r) where
  toFun x :=
    Quotient.liftOn x.1
      (fun z =>
        if hS : 0 < supportSum e z then
          Quotient.mk (cpSetoid r)
            ⟨fun j => z.1 (e j) / (Real.sqrt (supportSum e z) : ℂ), by
              have hsq : (Real.sqrt (supportSum e z)) ^ 2 = supportSum e z :=
                Real.sq_sqrt (le_of_lt hS)
              have hterm : ∀ j : Fin (r + 1),
                  ‖z.1 (e j) / (Real.sqrt (supportSum e z) : ℂ)‖ ^ 2 =
                  ‖z.1 (e j)‖ ^ 2 / supportSum e z := by
                intro j
                rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
                  div_pow, hsq]
              simp_rw [hterm, ← Finset.sum_div]
              exact div_self (ne_of_gt hS)⟩
        else Quotient.mk (cpSetoid r)
          ⟨fun j => if j = 0 then 1 else 0, by
            rw [Finset.sum_eq_single (0 : Fin (r + 1))]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ 0) h⟩)
      (by
        intro z w h
        have hSe : supportSum e z = supportSum e w := supportSum_comp_eq e h
        rcases h with ⟨u, hu, hzw⟩
        dsimp only
        by_cases hS : 0 < supportSum e z
        · have hSw : 0 < supportSum e w := by linarith
          rw [dif_pos hS, dif_pos hSw]
          refine @Quotient.sound _ (cpSetoid r) _ _ ⟨u, hu, fun j => ?_⟩
          change w.1 (e j) / (Real.sqrt (supportSum e w) : ℂ) =
            u * (z.1 (e j) / (Real.sqrt (supportSum e z) : ℂ))
          rw [← hSe, hzw (e j)]; ring
        · have hSw : ¬ 0 < supportSum e w := by linarith
          rw [dif_neg hS, dif_neg hSw])
  continuous_toFun := by
    let A0 := { z : UnitSphereC k // 0 < supportSum e z }
    let qA : A0 → cpSupportOpen e := fun z => ⟨Quotient.mk (cpSetoid k) z.1, z.2⟩
    have hqA_open : IsOpenMap qA := by
      intro U hU
      rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
      have himg : qA '' (Subtype.val ⁻¹' V) =
          Subtype.val ⁻¹' (cpQuot k '' (V ∩ (cpQuot k ⁻¹' cpSupportOpen e))) := by
        ext ⟨y, hy⟩
        simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
        constructor
        · rintro ⟨⟨z, hz⟩, hzV, hzy⟩; exact ⟨z, ⟨hzV, hz⟩, congrArg Subtype.val hzy⟩
        · rintro ⟨z, ⟨hzV, hz⟩, hzy⟩; exact ⟨⟨z, hz⟩, hzV, Subtype.ext hzy⟩
      rw [himg]
      exact ((cpQuot_isOpenMap k) _ (hV.inter ((isOpen_cpSupportOpen e).preimage (cpQuot k).continuous))).preimage
        continuous_subtype_val
    have hqA_cont : Continuous qA :=
      ((cpQuot k).continuous.comp continuous_subtype_val).subtype_mk _
    have hqA_surj : Function.Surjective qA := by
      rintro ⟨x, hx⟩
      induction x using Quotient.inductionOn with
      | _ z => exact ⟨⟨z, hx⟩, rfl⟩
    have hq : Topology.IsQuotientMap qA := hqA_open.isQuotientMap hqA_cont hqA_surj
    rw [hq.continuous_iff]
    let fA0 : A0 → CPn r := fun z =>
      Quotient.mk (cpSetoid r)
        ⟨fun j => z.1.1 (e j) / (Real.sqrt (supportSum e z.1) : ℂ), by
          have hsq : (Real.sqrt (supportSum e z.1)) ^ 2 = supportSum e z.1 :=
            Real.sq_sqrt (le_of_lt z.2)
          have hterm : ∀ j : Fin (r + 1),
              ‖z.1.1 (e j) / (Real.sqrt (supportSum e z.1) : ℂ)‖ ^ 2 =
              ‖z.1.1 (e j)‖ ^ 2 / supportSum e z.1 := by
            intro j
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, hsq]
          simp_rw [hterm, ← Finset.sum_div]
          exact div_self (ne_of_gt z.2)⟩
    have hfA0 : Continuous fA0 := by
      apply continuous_quot_mk.comp
      apply Continuous.subtype_mk
      apply continuous_pi; intro j
      have hScont : Continuous (fun z : A0 => supportSum e z.1) :=
        continuous_finset_sum _ fun j' _ =>
          (continuous_norm.comp ((continuous_apply (e j')).comp
            (continuous_subtype_val.comp continuous_subtype_val))).pow 2
      exact ((continuous_apply (e j)).comp (continuous_subtype_val.comp continuous_subtype_val)).div
        (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hScont))
        (fun z => Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr z.2)))
    exact hfA0.congr fun z => by
      dsimp only [fA0, Function.comp_apply, qA]
      simp only [Quotient.liftOn_mk, dif_pos z.2]

private lemma cpSupportOpen_homotopy_exists {k r : ℕ} (e : Fin (r + 1) ↪ Fin (k + 1)) :
    Nonempty (ContinuousMap.Homotopy ((cpSupportIncl e).comp (cpSupportRetract e))
      (ContinuousMap.id (cpSupportOpen e))) := by
  let D (t : unitInterval) (z : UnitSphereC k) : ℝ :=
    supportSum e z + (t : ℝ) ^ 2 * (1 - supportSum e z)
  have hD_pos : ∀ (t : unitInterval) (z : UnitSphereC k), 0 < supportSum e z → 0 < D t z := by
    intro t z hS
    have h1 : 0 ≤ 1 - supportSum e z := by linarith [supportSum_le_one e z]
    have h2 : 0 ≤ (t : ℝ) ^ 2 * (1 - supportSum e z) := by positivity
    change 0 < supportSum e z + (t : ℝ) ^ 2 * (1 - supportSum e z)
    linarith
  let scaleZ (t : unitInterval) (z : UnitSphereC k) (hpos : 0 < D t z) : UnitSphereC k :=
    ⟨fun i => (if i ∈ Finset.univ.map e then z.1 i else ((t : ℝ) : ℂ) * z.1 i) / (Real.sqrt (D t z) : ℂ), by
      have hsq : (Real.sqrt (D t z)) ^ 2 = D t z := Real.sq_sqrt (le_of_lt hpos)
      rw [← Finset.sum_add_sum_compl (Finset.univ.map e)]
      have h1 : ∑ i ∈ Finset.univ.map e,
          ‖(if i ∈ Finset.univ.map e then z.1 i else ((t : ℝ) : ℂ) * z.1 i) / (Real.sqrt (D t z) : ℂ)‖ ^ 2 =
          supportSum e z / D t z := by
        have h' : supportSum e z = ∑ i ∈ Finset.univ.map e, ‖z.1 i‖ ^ 2 := by
          simp [supportSum, Finset.sum_map]
        rw [h', Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_pos hi, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, hsq]
      have h2 : ∑ i ∈ (Finset.univ.map e)ᶜ,
          ‖(if i ∈ Finset.univ.map e then z.1 i else ((t : ℝ) : ℂ) * z.1 i) / (Real.sqrt (D t z) : ℂ)‖ ^ 2 =
          ((t : ℝ) ^ 2 * (1 - supportSum e z)) / D t z := by
        have hcompl : ∑ i ∈ (Finset.univ.map e)ᶜ, ‖z.1 i‖ ^ 2 = 1 - supportSum e z := by
          have htot := Finset.sum_add_sum_compl (Finset.univ.map e) (fun i => ‖z.1 i‖ ^ 2)
          have h' : ∑ i ∈ Finset.univ.map e, ‖z.1 i‖ ^ 2 = supportSum e z := by
            simp [supportSum, Finset.sum_map]
          linarith [z.2]
        rw [← hcompl, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hnot : i ∉ Finset.univ.map e := Finset.mem_compl.mp hi
        rw [if_neg hnot, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg t.2.1, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, hsq]
      rw [h1, h2, ← add_div]
      exact div_self (ne_of_gt hpos)⟩
  have hscaleZ_pos : ∀ (t : unitInterval) (z : UnitSphereC k) (hS : 0 < supportSum e z),
      0 < supportSum e (scaleZ t z (hD_pos t z hS)) := by
    intro t z hS
    have hpos := hD_pos t z hS
    have hsq : (Real.sqrt (D t z)) ^ 2 = D t z := Real.sq_sqrt (le_of_lt hpos)
    have hterm : ∀ j : Fin (r + 1),
        ‖(scaleZ t z hpos).1 (e j)‖ ^ 2 = ‖z.1 (e j)‖ ^ 2 / D t z := by
      intro j
      have hmem : e j ∈ Finset.univ.map e := Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
      change ‖(if e j ∈ Finset.univ.map e then z.1 (e j) else _) / (Real.sqrt (D t z) : ℂ)‖ ^ 2 = _
      rw [if_pos hmem, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, hsq]
    change 0 < ∑ j : Fin (r + 1), ‖(scaleZ t z hpos).1 (e j)‖ ^ 2
    simp_rw [hterm, ← Finset.sum_div]
    exact div_pos hS hpos
  refine ⟨
    { toFun := fun tx =>
        Quotient.liftOn tx.2.1 (fun z =>
          if hS : 0 < supportSum e z then
            ⟨Quotient.mk (cpSetoid k) (scaleZ tx.1 z (hD_pos tx.1 z hS)), hscaleZ_pos tx.1 z hS⟩
          else tx.2)
          (by
            intro z w h
            have hSe : supportSum e z = supportSum e w := supportSum_comp_eq e h
            have hDe : D tx.1 z = D tx.1 w := by simp only [D, hSe]
            rcases h with ⟨u, hu, hzw⟩
            dsimp only
            by_cases hS : 0 < supportSum e z
            · have hSw : 0 < supportSum e w := by linarith
              rw [dif_pos hS, dif_pos hSw]
              apply Subtype.ext
              refine @Quotient.sound _ (cpSetoid k) _ _ ⟨u, hu, fun i => ?_⟩
              change (if i ∈ Finset.univ.map e then w.1 i else ((tx.1 : ℝ) : ℂ) * w.1 i) / (Real.sqrt (D tx.1 w) : ℂ) =
                u * ((if i ∈ Finset.univ.map e then z.1 i else ((tx.1 : ℝ) : ℂ) * z.1 i) / (Real.sqrt (D tx.1 z) : ℂ))
              rw [← hDe, hzw i]; split_ifs <;> ring
            · have hSw : ¬ 0 < supportSum e w := by linarith
              rw [dif_neg hS, dif_neg hSw])
      continuous_toFun := by
        let A0 := { z : UnitSphereC k // 0 < supportSum e z }
        let qA : A0 → cpSupportOpen e := fun z => ⟨Quotient.mk (cpSetoid k) z.1, z.2⟩
        have hqA_open : IsOpenMap qA := by
          intro U hU
          rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
          have himg : qA '' (Subtype.val ⁻¹' V) =
              Subtype.val ⁻¹' (cpQuot k '' (V ∩ (cpQuot k ⁻¹' cpSupportOpen e))) := by
            ext ⟨y, hy⟩
            simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
            constructor
            · rintro ⟨⟨z, hz⟩, hzV, hzy⟩; exact ⟨z, ⟨hzV, hz⟩, congrArg Subtype.val hzy⟩
            · rintro ⟨z, ⟨hzV, hz⟩, hzy⟩; exact ⟨⟨z, hz⟩, hzV, Subtype.ext hzy⟩
          rw [himg]
          exact ((cpQuot_isOpenMap k) _ (hV.inter ((isOpen_cpSupportOpen e).preimage (cpQuot k).continuous))).preimage
            continuous_subtype_val
        have hqA_cont : Continuous qA :=
          ((cpQuot k).continuous.comp continuous_subtype_val).subtype_mk _
        have hqA_surj : Function.Surjective qA := by
          rintro ⟨x, hx⟩
          induction x using Quotient.inductionOn with
          | _ z => exact ⟨⟨z, hx⟩, rfl⟩
        have hprod : Topology.IsQuotientMap (Prod.map (id : unitInterval → unitInterval) qA) :=
          (IsOpenMap.id.prodMap hqA_open).isQuotientMap (continuous_id.prodMap hqA_cont)
            (Function.surjective_id.prodMap hqA_surj)
        rw [hprod.continuous_iff]
        let fH : unitInterval × A0 → cpSupportOpen e := fun tz =>
          ⟨Quotient.mk (cpSetoid k) (scaleZ tz.1 tz.2.1 (hD_pos tz.1 tz.2.1 tz.2.2)),
            hscaleZ_pos tz.1 tz.2.1 tz.2.2⟩
        have hfH : Continuous fH := by
          apply Continuous.subtype_mk
          apply continuous_quot_mk.comp
          apply Continuous.subtype_mk
          apply continuous_pi; intro i
          have hScont : Continuous (fun tz : unitInterval × A0 => supportSum e tz.2.1) :=
            continuous_finset_sum _ fun j _ =>
              (continuous_norm.comp ((continuous_apply (e j)).comp
                (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).pow 2
          have hDcont : Continuous (fun tz : unitInterval × A0 => D tz.1 tz.2.1) :=
            hScont.add (((continuous_subtype_val.comp continuous_fst).pow 2).mul (continuous_const.sub hScont))
          have hnum : Continuous (fun tz : unitInterval × A0 =>
              if i ∈ Finset.univ.map e then tz.2.1.1 i else ((tz.1 : ℝ) : ℂ) * tz.2.1.1 i) := by
            by_cases hi : i ∈ Finset.univ.map e
            · simp only [if_pos hi]
              exact (continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
            · simp only [if_neg hi]
              exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
                ((continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
          exact hnum.div (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hDcont))
            (fun tz => Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hD_pos tz.1 tz.2.1 tz.2.2))))
        exact hfH.congr fun ⟨t, z⟩ => by
          dsimp only [fH, Function.comp_apply, Prod.map, id_eq, qA]
          simp only [Quotient.liftOn_mk, dif_pos z.2]
      map_zero_left := fun x => by
        rcases x with ⟨x, hx⟩
        induction x using Quotient.inductionOn with
        | _ z =>
          have hS : 0 < supportSum e z := hx
          apply Subtype.ext
          dsimp only [cpSupportIncl, cpSupportRetract, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
          simp only [Quotient.liftOn_mk, dif_pos hS]
          congr 1; apply Subtype.ext; funext i
          have hD0 : D 0 z = supportSum e z := by simp [D]
          change (if i ∈ Finset.univ.map e then z.1 i else ((0 : ℝ) : ℂ) * z.1 i) / (Real.sqrt (D 0 z) : ℂ) =
            if h : ∃ j, e j = i then z.1 (e (Classical.choose h)) / (Real.sqrt (supportSum e z) : ℂ) else 0
          rw [hD0]
          by_cases h : ∃ j, e j = i
          · have hmem : i ∈ Finset.univ.map e := by
              rcases h with ⟨j, rfl⟩; exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
            rw [if_pos hmem, dif_pos h, Classical.choose_spec h]
          · have hnot : i ∉ Finset.univ.map e := by
              intro hmem; rcases Finset.mem_map.mp hmem with ⟨j, _, rfl⟩; exact h ⟨j, rfl⟩
            rw [if_neg hnot, dif_neg h]; simp
      map_one_left := fun x => by
        rcases x with ⟨x, hx⟩
        induction x using Quotient.inductionOn with
        | _ z =>
          have hS : 0 < supportSum e z := hx
          apply Subtype.ext
          dsimp only [ContinuousMap.id_apply]
          simp only [Quotient.liftOn_mk, dif_pos hS]
          congr 1; apply Subtype.ext; funext i
          have hD1 : D 1 z = 1 := by simp [D]
          change (if i ∈ Finset.univ.map e then z.1 i else ((1 : ℝ) : ℂ) * z.1 i) / (Real.sqrt (D 1 z) : ℂ) = z.1 i
          rw [hD1, Real.sqrt_one]; split_ifs <;> simp }⟩

/-- `cpSupportOpen e` deformation retracts onto `CPn r`. -/
noncomputable def cpSupportOpenCohomologyEquiv {k r : ℕ} (e : Fin (r + 1) ↪ Fin (k + 1)) (deg : ℕ) :
    SingCohomology (cpSupportOpen e) deg ≃ₗ[ZMod 2] SingCohomology (CPn r) deg := by
  have hcomp_id : (cpSupportRetract e).comp (cpSupportIncl e) = ContinuousMap.id (CPn r) := by
    refine ContinuousMap.ext fun x => ?_
    induction x using Quotient.inductionOn with
    | _ z =>
      dsimp only [cpSupportRetract, cpSupportIncl, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        ContinuousMap.id_apply]
      simp only [Quotient.liftOn_mk]
      have hS1 : supportSum e (cpSupportEmbedVec e z) = 1 := supportSum_cpSupportEmbedVec e z
      have hSpos : 0 < supportSum e (cpSupportEmbedVec e z) := by linarith
      rw [dif_pos hSpos]
      congr 1; apply Subtype.ext; funext j
      dsimp only
      rw [cpSupportEmbedVec_apply, hS1, Real.sqrt_one]; simp
  have hgf : ContinuousMap.Homotopy ((cpSupportRetract e).comp (cpSupportIncl e)) (ContinuousMap.id (CPn r)) := by
    rw [hcomp_id]; exact ContinuousMap.Homotopy.refl _
  exact cohomologyEquivOfHomotopy (cpSupportIncl e) (cpSupportRetract e)
    (Classical.choice (cpSupportOpen_homotopy_exists e)) hgf deg

/-! ### The cap chart on `CPn (m + 1)` induces an injective map on top relative cohomology -/

/-- The closed cap chart `ClosedBall (2 * m + 2) → CPn (m + 1)` landing in `(cpExciseOpen m)ᶜ`. -/
noncomputable def cpCapChart (m : ℕ) : C(ClosedBall (2 * m + 2), CPn (m + 1)) :=
  (subtypeIncl (cpExciseOpen m)ᶜ).comp ((capHomeoClosedBall m).symm : C(_, _))

private def ballBdry (d : ℕ) : Set (ClosedBall d) :=
  { y | y.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 }

lemma cpCapChart_maps_bdry (m : ℕ) :
    Set.MapsTo (cpCapChart m) (ballBdry (2 * m + 2)) (cpCollar m) := by
  intro y hy
  have hnorm : ‖y.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp hy
  have h1 : (1 / 3 : ℝ) < ‖((capHomeoClosedBall m) ((capHomeoClosedBall m).symm y)).1‖ ^ 2 := by
    rw [(capHomeoClosedBall m).apply_symm_apply, hnorm]; norm_num
  exact (capHomeoClosedBall_mem_collar_iff m ((capHomeoClosedBall m).symm y)).mp h1

private lemma ballBdry_incl_ann_injective (m : ℕ) :
    let Ann : Set (ClosedBall (2 * m + 2)) := { y | (1 / 3 : ℝ) < ‖y.1‖ ^ 2 }
    have hsub : ballBdry (2 * m + 2) ⊆ Ann := fun y hy => by
      have hnorm : ‖y.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp hy
      change (1 / 3 : ℝ) < ‖y.1‖ ^ 2; rw [hnorm]; norm_num
    Function.Injective
      (relCohomologyMap (ContinuousMap.id (ClosedBall (2 * m + 2))) (fun _ hx => hsub hx) (2 * m + 2)) := by
  intro Ann hsub
  let iAB : C(ballBdry (2 * m + 2), Ann) :=
    ⟨fun x => ⟨x.1, hsub x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let rBA : C(Ann, ballBdry (2 * m + 2)) :=
    { toFun := fun y =>
        ⟨⟨(‖y.1.1‖⁻¹) • y.1.1, by
            have hpos : 0 < ‖y.1.1‖ := by
              have h : (1 / 3 : ℝ) < ‖y.1.1‖ ^ 2 := y.2
              nlinarith [norm_nonneg y.1.1]
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos)), inv_mul_cancel₀ (ne_of_gt hpos)]⟩,
          by
            have hpos : 0 < ‖y.1.1‖ := by
              have h : (1 / 3 : ℝ) < ‖y.1.1‖ ^ 2 := y.2
              nlinarith [norm_nonneg y.1.1]
            change (‖y.1.1‖⁻¹) • y.1.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1
            rw [Metric.mem_sphere, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos)), inv_mul_cancel₀ (ne_of_gt hpos)]⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        refine Continuous.smul ?_ (continuous_subtype_val.comp continuous_subtype_val)
        refine Continuous.inv₀ (continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)) ?_
        intro y
        have h : (1 / 3 : ℝ) < ‖y.1.1‖ ^ 2 := y.2
        nlinarith [norm_nonneg y.1.1] }
  have hcomp_id : rBA.comp iAB = ContinuousMap.id (ballBdry (2 * m + 2)) := by
    ext x
    have hx : ‖x.1.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
    change ((‖x.1.1‖⁻¹) • x.1.1) _ = x.1.1 _
    rw [hx, inv_one, one_smul]
  have hgf : ContinuousMap.Homotopy (rBA.comp iAB) (ContinuousMap.id (ballBdry (2 * m + 2))) := by
    rw [hcomp_id]; exact ContinuousMap.Homotopy.refl _
  have hfg : ContinuousMap.Homotopy (iAB.comp rBA) (ContinuousMap.id Ann) :=
    { toFun := fun ty =>
        let s : ℝ := (1 - (ty.1 : ℝ)) * ‖ty.2.1.1‖⁻¹ + (ty.1 : ℝ)
        ⟨⟨s • ty.2.1.1, by
            have hpos : 0 < ‖ty.2.1.1‖ := by
              have h : (1 / 3 : ℝ) < ‖ty.2.1.1‖ ^ 2 := ty.2.2
              nlinarith [norm_nonneg ty.2.1.1]
            have hle1 : ‖ty.2.1.1‖ ≤ 1 := by
              rw [← dist_zero_right]; exact Metric.mem_closedBall.mp ty.2.1.2
            have hs_nn : 0 ≤ s := by
              have h1 : 0 ≤ 1 - (ty.1 : ℝ) := sub_nonneg.mpr ty.1.2.2
              have h2 : 0 ≤ ‖ty.2.1.1‖⁻¹ := inv_nonneg.mpr (le_of_lt hpos)
              have h3 : 0 ≤ (ty.1 : ℝ) := ty.1.2.1
              positivity
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_nn]
            have hmul : s * ‖ty.2.1.1‖ = (1 - (ty.1 : ℝ)) + (ty.1 : ℝ) * ‖ty.2.1.1‖ := by
              dsimp only [s]; rw [add_mul, mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one]
            rw [hmul]; nlinarith [ty.1.2.1, ty.1.2.2]⟩,
          by
            have hpos : 0 < ‖ty.2.1.1‖ := by
              have h : (1 / 3 : ℝ) < ‖ty.2.1.1‖ ^ 2 := ty.2.2
              nlinarith [norm_nonneg ty.2.1.1]
            have hle1 : ‖ty.2.1.1‖ ≤ 1 := by
              rw [← dist_zero_right]; exact Metric.mem_closedBall.mp ty.2.1.2
            have hs_ge1 : 1 ≤ s := by
              have hinv : 1 ≤ ‖ty.2.1.1‖⁻¹ := (one_le_inv₀ hpos).mpr hle1
              have h1 : 0 ≤ 1 - (ty.1 : ℝ) := sub_nonneg.mpr ty.1.2.2
              dsimp only [s]; nlinarith
            change (1 / 3 : ℝ) < ‖s • ty.2.1.1‖ ^ 2
            rw [norm_smul, Real.norm_of_nonneg (by linarith), mul_pow]
            have hAnn : (1 / 3 : ℝ) < ‖ty.2.1.1‖ ^ 2 := ty.2.2
            have hs2 : 1 ≤ s ^ 2 := by nlinarith
            have hmul_le : ‖ty.2.1.1‖ ^ 2 ≤ s ^ 2 * ‖ty.2.1.1‖ ^ 2 :=
              le_mul_of_one_le_left (sq_nonneg _) hs2
            exact lt_of_lt_of_le hAnn hmul_le⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        refine Continuous.smul ?_ (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
        refine ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul ?_).add
          (continuous_subtype_val.comp continuous_fst)
        refine Continuous.inv₀ (continuous_norm.comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))) ?_
        intro ty
        have h : (1 / 3 : ℝ) < ‖ty.2.1.1‖ ^ 2 := ty.2.2
        nlinarith [norm_nonneg ty.2.1.1]
      map_zero_left := fun y => by
        apply Subtype.ext; apply Subtype.ext; simp [iAB, rBA]
      map_one_left := fun y => by
        apply Subtype.ext; apply Subtype.ext; simp }
  have hinj_ann : Function.Injective (cohomologyMap iAB (2 * m + 1)) :=
    (cohomologyEquivOfHomotopy iAB rBA hfg hgf (2 * m + 1)).injective
  exact relCohomologyMap_id_injective hsub (2 * m) hinj_ann

/-- `cpCapChart m` induces an injective map
`H^{2m+2}(CPn (m + 1), cpCollar m) → H^{2m+2}(ClosedBall (2m+2), ∂ClosedBall (2m+2))`. -/
lemma cpCapChart_relCohomology_injective (m : ℕ) :
    Function.Injective
      (relCohomologyMap (cpCapChart m) (cpCapChart_maps_bdry m) (2 * m + 2)) := by
  let Ann : Set (ClosedBall (2 * m + 2)) := { y | (1 / 3 : ℝ) < ‖y.1‖ ^ 2 }
  have hsub : ballBdry (2 * m + 2) ⊆ Ann := fun y hy => by
    have hnorm : ‖y.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp hy
    change (1 / 3 : ℝ) < ‖y.1‖ ^ 2; rw [hnorm]; norm_num
  let eBall := relCohomologyEquivOfHomeomorph
    (A := { x : ((cpExciseOpen m)ᶜ : Set (CPn (m + 1))) | x.1 ∈ cpCollar m }) (B := Ann)
    (capHomeoClosedBall m) (capHomeoClosedBall_mem_collar_iff m) (2 * m + 2)
  have hfac : relCohomologyMap (cpCapChart m) (cpCapChart_maps_bdry m) (2 * m + 2) =
      (relCohomologyMap (ContinuousMap.id (ClosedBall (2 * m + 2))) (fun _ hx => hsub hx) (2 * m + 2)).comp
        (eBall.symm.toLinearMap.comp
          (relCohomologyMap (subtypeIncl (cpExciseOpen m)ᶜ) (fun _ hx => hx) (2 * m + 2))) := by
    apply LinearMap.ext; intro c
    induction c using Submodule.Quotient.induction_on with
    | _ φ => rfl
  rw [hfac]
  have h3 : Function.Injective (relCohomologyMap (subtypeIncl (cpExciseOpen m)ᶜ) (fun _ hx => hx) (2 * m + 2)) :=
    (HopfInvariantOne.Impl.Cohomology.Excision.bundle.excision
      (cpExciseOpen m) (cpCollar m) (closure_cpExciseOpen_subset_interior_cpCollar m) (2 * m + 2)).1
  exact (ballBdry_incl_ann_injective m).comp (eBall.symm.injective.comp h3)

/-! ### Last `CPn 1 ↪ CPn (m + 2)` and its homotopy to `cpInclLe` -/

/-- Inclusion `CPn 1 → CPn (m + 2)` sending `[z_0 : z_1]` to `[0 : … : 0 : z_1 : z_0]`. -/
noncomputable def lastCP1Incl (m : ℕ) : C(CPn 1, CPn (m + 2)) where
  toFun x :=
    Quotient.liftOn x
      (fun z =>
        Quotient.mk (cpSetoid (m + 2))
          ⟨fun i =>
              if i = Fin.last (m + 2) then z.1 0
              else if i = (Fin.last (m + 1)).castSucc then z.1 1
              else 0, by
            rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
            have hne1 : (Fin.last (m + 1)).castSucc ≠ Fin.last (m + 2) := (Fin.castSucc_lt_last _).ne
            have hinit : ∑ j : Fin (m + 1),
                ‖if j.castSucc.castSucc = Fin.last (m + 2) then z.1 0
                 else if j.castSucc.castSucc = (Fin.last (m + 1)).castSucc then z.1 1 else 0‖ ^ 2 = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              have h1 : j.castSucc.castSucc ≠ Fin.last (m + 2) := (Fin.castSucc_lt_last _).ne
              have h2 : j.castSucc.castSucc ≠ (Fin.last (m + 1)).castSucc := by
                intro heq
                have hval := congrArg Fin.val heq
                simp only [Fin.coe_castSucc, Fin.val_last] at hval
                omega
              rw [if_neg h1, if_neg h2]; simp
            dsimp only
            rw [hinit, zero_add, if_neg hne1, if_pos rfl, if_pos rfl]
            have hz := z.2
            rw [Fin.sum_univ_two] at hz
            linarith⟩)
      (by
        intro z w ⟨u, hu, hzw⟩
        refine @Quotient.sound _ (cpSetoid (m + 2)) _ _ ⟨u, hu, fun i => ?_⟩
        dsimp only
        split_ifs
        · exact hzw 0
        · exact hzw 1
        · simp)
  continuous_toFun := by
    apply continuous_quot_lift
    apply continuous_quot_mk.comp
    apply Continuous.subtype_mk
    apply continuous_pi; intro i
    split_ifs
    · exact (continuous_apply 0).comp continuous_subtype_val
    · exact (continuous_apply 1).comp continuous_subtype_val
    · exact continuous_const

/-- `lastCP1Incl m` is homotopic to `cpInclLe (by omega : 1 ≤ m + 2)`. -/
lemma lastCP1Incl_cohomologyMap_eq (m : ℕ) (deg : ℕ) :
    cohomologyMap (lastCP1Incl m) deg =
      cohomologyMap (cpInclLe (by omega : 1 ≤ m + 2)) deg := by
  have hhom : Nonempty (ContinuousMap.Homotopy (cpInclLe (by omega : 1 ≤ m + 2)) (lastCP1Incl m)) := by
    cases m with
    | zero =>
      refine ⟨
        { toFun := fun tx =>
            Quotient.liftOn tx.2
              (fun z =>
                let θ : ℝ := (tx.1 : ℝ) * (Real.pi / 2)
                Quotient.mk (cpSetoid 2)
                  ⟨fun i =>
                      if i = 0 then (Real.cos θ : ℂ) * z.1 0
                      else if i = 1 then z.1 1
                      else (Real.sin θ : ℂ) * z.1 0, by
                    rw [Fin.sum_univ_three]
                    change ‖(Real.cos θ : ℂ) * z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 + ‖(Real.sin θ : ℂ) * z.1 0‖ ^ 2 = 1
                    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
                    have hcs := Real.cos_sq_add_sin_sq θ
                    have hz := z.2
                    rw [Fin.sum_univ_two] at hz
                    nlinarith⟩)
              (by
                intro z w ⟨u, hu, hzw⟩
                refine @Quotient.sound _ (cpSetoid 2) _ _ ⟨u, hu, fun i => ?_⟩
                dsimp only
                split_ifs
                · rw [hzw 0]; ring
                · exact hzw 1
                · rw [hzw 0]; ring)
          continuous_toFun := by
            have hprod : Topology.IsQuotientMap (Prod.map (id : unitInterval → unitInterval) (cpQuot 1)) :=
              (IsOpenMap.id.prodMap (cpQuot_isOpenMap 1)).isQuotientMap
                (continuous_id.prodMap (cpQuot 1).continuous)
                (Function.surjective_id.prodMap Quotient.exists_rep)
            rw [hprod.continuous_iff]
            apply continuous_quot_mk.comp
            apply Continuous.subtype_mk
            apply continuous_pi; intro i
            have hθ : Continuous (fun tz : unitInterval × UnitSphereC 1 => (tz.1 : ℝ) * (Real.pi / 2)) :=
              (continuous_subtype_val.comp continuous_fst).mul continuous_const
            split_ifs
            · exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp hθ)).mul
                ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd))
            · exact (continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)
            · exact (Complex.continuous_ofReal.comp (Real.continuous_sin.comp hθ)).mul
                ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd))
          map_zero_left := fun x => by
            induction x using Quotient.inductionOn with
            | _ z =>
              dsimp only [cpInclLe, ContinuousMap.coe_mk]
              simp only [Quotient.liftOn_mk]
              congr 1; apply Subtype.ext; funext i
              fin_cases i
              · simp [unitSphereCInclLe]
              · simp [unitSphereCInclLe]
              · simp [unitSphereCInclLe]
          map_one_left := fun x => by
            induction x using Quotient.inductionOn with
            | _ z =>
              dsimp only [lastCP1Incl, ContinuousMap.coe_mk]
              simp only [Quotient.liftOn_mk]
              congr 1; apply Subtype.ext; funext i
              fin_cases i
              · simp
              · simp [Fin.last]
              · simp [Fin.last] }⟩
    | succ m' =>
      let k := m' + 3
      let i0 : Fin (k + 1) := ⟨0, by omega⟩
      let i1 : Fin (k + 1) := ⟨1, by omega⟩
      let i2 : Fin (k + 1) := (Fin.last (m' + 2)).castSucc
      let i3 : Fin (k + 1) := Fin.last (m' + 3)
      have hne03 : i0 ≠ i3 := by intro h; have := congrArg Fin.val h; simp [i0, i3] at this
      have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      have hne02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
      have hne31 : i3 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i3, i1] at this
      have hne32 : i3 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i3, i2] at this
      have hne12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
      refine ⟨
        { toFun := fun tx =>
            Quotient.liftOn tx.2
              (fun z =>
                let θ : ℝ := (tx.1 : ℝ) * (Real.pi / 2)
                Quotient.mk (cpSetoid (m' + 3))
                  ⟨fun i =>
                      if i = i0 then (Real.cos θ : ℂ) * z.1 0
                      else if i = i3 then (Real.sin θ : ℂ) * z.1 0
                      else if i = i1 then (Real.cos θ : ℂ) * z.1 1
                      else if i = i2 then (Real.sin θ : ℂ) * z.1 1
                      else 0, by
                    let S : Finset (Fin (k + 1)) := {i0, i3, i1, i2}
                    have hsum : ∑ i : Fin (k + 1),
                        ‖if i = i0 then (Real.cos θ : ℂ) * z.1 0
                         else if i = i3 then (Real.sin θ : ℂ) * z.1 0
                         else if i = i1 then (Real.cos θ : ℂ) * z.1 1
                         else if i = i2 then (Real.sin θ : ℂ) * z.1 1
                         else 0‖ ^ 2 =
                        ∑ i ∈ S,
                        ‖if i = i0 then (Real.cos θ : ℂ) * z.1 0
                         else if i = i3 then (Real.sin θ : ℂ) * z.1 0
                         else if i = i1 then (Real.cos θ : ℂ) * z.1 1
                         else if i = i2 then (Real.sin θ : ℂ) * z.1 1
                         else 0‖ ^ 2 := by
                      symm
                      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
                      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                      rw [if_neg hi.1, if_neg hi.2.1, if_neg hi.2.2.1, if_neg hi.2.2.2]; simp
                    rw [hsum]
                    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
                      hne03, hne01, hne02, hne31, hne32, hne12,
                      hne03.symm, hne01.symm, hne02.symm, hne31.symm, hne32.symm, hne12.symm,
                      or_self, not_false_eq_true, Finset.sum_singleton, if_true, if_false]
                    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
                    have hcs := Real.cos_sq_add_sin_sq θ
                    have hz := z.2
                    rw [Fin.sum_univ_two] at hz
                    nlinarith⟩)
              (by
                intro z w ⟨u, hu, hzw⟩
                refine @Quotient.sound _ (cpSetoid (m' + 3)) _ _ ⟨u, hu, fun i => ?_⟩
                dsimp only
                split_ifs
                · rw [hzw 0]; ring
                · rw [hzw 0]; ring
                · rw [hzw 1]; ring
                · rw [hzw 1]; ring
                · simp)
          continuous_toFun := by
            have hprod : Topology.IsQuotientMap (Prod.map (id : unitInterval → unitInterval) (cpQuot 1)) :=
              (IsOpenMap.id.prodMap (cpQuot_isOpenMap 1)).isQuotientMap
                (continuous_id.prodMap (cpQuot 1).continuous)
                (Function.surjective_id.prodMap Quotient.exists_rep)
            rw [hprod.continuous_iff]
            apply continuous_quot_mk.comp
            apply Continuous.subtype_mk
            apply continuous_pi; intro i
            have hθ : Continuous (fun tz : unitInterval × UnitSphereC 1 => (tz.1 : ℝ) * (Real.pi / 2)) :=
              (continuous_subtype_val.comp continuous_fst).mul continuous_const
            split_ifs
            · exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp hθ)).mul
                ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd))
            · exact (Complex.continuous_ofReal.comp (Real.continuous_sin.comp hθ)).mul
                ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd))
            · exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp hθ)).mul
                ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd))
            · exact (Complex.continuous_ofReal.comp (Real.continuous_sin.comp hθ)).mul
                ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd))
            · exact continuous_const
          map_zero_left := fun x => by
            induction x using Quotient.inductionOn with
            | _ z =>
              dsimp only [cpInclLe, ContinuousMap.coe_mk]
              simp only [Quotient.liftOn_mk]
              congr 1; apply Subtype.ext; funext i
              change (if i = i0 then _ else if i = i3 then _ else if i = i1 then _ else if i = i2 then _ else 0) =
                if hi : i.1 < 2 then z.1 ⟨i.1, hi⟩ else 0
              by_cases h0 : i = i0
              · subst h0; simp [i0]
              · by_cases h3 : i = i3
                · subst h3; have hn : ¬ i3.1 < 2 := by simp [i3]
                  rw [if_neg h0, if_pos rfl, dif_neg hn]; simp
                · by_cases h1 : i = i1
                  · subst h1
                    rw [if_neg h0, if_neg h3, if_pos rfl, dif_pos (by simp [i1])]
                    simp [i1]
                  · by_cases h2 : i = i2
                    · subst h2; have hn : ¬ i2.1 < 2 := by simp [i2]
                      rw [if_neg h0, if_neg h3, if_neg h1, if_pos rfl, dif_neg hn]; simp
                    · have hn : ¬ i.1 < 2 := by
                        intro hlt
                        have : i.1 = 0 ∨ i.1 = 1 := by omega
                        rcases this with h | h
                        · exact h0 (Fin.ext h)
                        · exact h1 (Fin.ext h)
                      rw [if_neg h0, if_neg h3, if_neg h1, if_neg h2, dif_neg hn]
          map_one_left := fun x => by
            induction x using Quotient.inductionOn with
            | _ z =>
              dsimp only [lastCP1Incl, ContinuousMap.coe_mk]
              simp only [Quotient.liftOn_mk]
              congr 1; apply Subtype.ext; funext i
              change (if i = i0 then _ else if i = i3 then _ else if i = i1 then _ else if i = i2 then _ else 0) =
                if i = i3 then z.1 0 else if i = i2 then z.1 1 else 0
              by_cases h0 : i = i0
              · subst h0; simp [hne03, hne02]
              · by_cases h3 : i = i3
                · subst h3; simp [h0]
                · by_cases h1 : i = i1
                  · subst h1; simp [h0, h3, hne12]
                  · by_cases h2 : i = i2
                    · subst h2; simp [h0, h3, h1]
                    · rw [if_neg h0, if_neg h3, if_neg h1, if_neg h2, if_neg h3, if_neg h2] }⟩
  exact (HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle.homotopy_invariance
    (Classical.choice hhom) deg).symm

/-! ### Unit-norm polydisk chart `Φ : ClosedBall 2 × ClosedBall (2 * m + 2) → CPn (m + 2)` -/

private lemma eucToC_norm_sq_sum (m : ℕ) (y : EuclideanSpace ℝ (Fin (2 * m + 2))) :
    ∑ j : Fin (m + 1), ‖eucToC m y j‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [← Equiv.sum_comp (cIdxEquiv m) (fun i => ‖y i‖ ^ 2), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [eucToC, Real.norm_eq_abs, sq_abs]
  ring

private lemma continuous_eucToC_coord (m : ℕ) (j : Fin (m + 1)) :
    Continuous (fun y : EuclideanSpace ℝ (Fin (2 * m + 2)) => eucToC m y j) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin (2 * m + 2)) => eucToC m y j) =
      fun y => (y (cIdxEquiv m (j, 0)) : ℂ) + (y (cIdxEquiv m (j, 1)) : ℂ) * Complex.I := by
    funext y; apply Complex.ext <;> simp [eucToC]
  rw [heq]
  exact (Complex.continuous_ofReal.comp (continuous_apply _)).add
    ((Complex.continuous_ofReal.comp (continuous_apply _)).mul continuous_const)

private noncomputable def polydiskVec (m : ℕ)
    (p : ClosedBall 2 × ClosedBall (2 * m + 2)) : Fin (m + 3) → ℂ :=
  let c : ℝ := Real.sqrt (3 / 4)
  let r : ℝ := Real.sqrt (1 - (3 / 4) * ‖p.1.1‖ ^ 2)
  let r' : ℝ := Real.sqrt (1 - (3 / 4) * ‖p.2.1‖ ^ 2)
  Fin.snoc (α := fun _ => ℂ)
    (Fin.snoc (α := fun _ => ℂ)
      (fun j : Fin (m + 1) => ((r * c : ℝ) : ℂ) * eucToC m p.2.1 j)
      ((r * r' : ℝ) : ℂ))
    ((c : ℂ) * eucToC 0 p.1.1 0)

private lemma polydiskVec_norm_sq (m : ℕ) (p : ClosedBall 2 × ClosedBall (2 * m + 2)) :
    ∑ i : Fin (m + 3), ‖polydiskVec m p i‖ ^ 2 = 1 := by
  let c : ℝ := Real.sqrt (3 / 4)
  let r : ℝ := Real.sqrt (1 - (3 / 4) * ‖p.1.1‖ ^ 2)
  let r' : ℝ := Real.sqrt (1 - (3 / 4) * ‖p.2.1‖ ^ 2)
  have hp1 : ‖p.1.1‖ ^ 2 ≤ 1 := by
    have h : ‖p.1.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp p.1.2
    nlinarith [norm_nonneg p.1.1]
  have hp2 : ‖p.2.1‖ ^ 2 ≤ 1 := by
    have h : ‖p.2.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp p.2.2
    nlinarith [norm_nonneg p.2.1]
  have hc_sq : c ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  have hr_sq : r ^ 2 = 1 - (3 / 4) * ‖p.1.1‖ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hr'_sq : r' ^ 2 = 1 - (3 / 4) * ‖p.2.1‖ ^ 2 := Real.sq_sqrt (by nlinarith)
  dsimp only [polydiskVec]
  rw [Fin.sum_univ_castSucc, Fin.snoc_last]
  simp_rw [Fin.snoc_castSucc]
  rw [Fin.sum_univ_castSucc, Fin.snoc_last]
  simp_rw [Fin.snoc_castSucc]
  have h1 : ∑ j : Fin (m + 1), ‖((r * c : ℝ) : ℂ) * eucToC m p.2.1 j‖ ^ 2 =
      r ^ 2 * ((3 / 4) * ‖p.2.1‖ ^ 2) := by
    have hterm : ∀ j : Fin (m + 1),
        ‖((r * c : ℝ) : ℂ) * eucToC m p.2.1 j‖ ^ 2 = (r ^ 2 * c ^ 2) * ‖eucToC m p.2.1 j‖ ^ 2 := by
      intro j
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
    simp_rw [hterm, ← Finset.mul_sum, eucToC_norm_sq_sum, hc_sq]; ring
  have h2 : ‖((r * r' : ℝ) : ℂ)‖ ^ 2 = r ^ 2 * r' ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  have h3 : ‖(c : ℂ) * eucToC 0 p.1.1 0‖ ^ 2 = (3 / 4) * ‖p.1.1‖ ^ 2 := by
    have h0 : ‖eucToC 0 p.1.1 0‖ ^ 2 = ‖p.1.1‖ ^ 2 := by
      have := eucToC_norm_sq_sum 0 p.1.1
      simpa using this
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hc_sq, h0]
  change (∑ j : Fin (m + 1), ‖((r * c : ℝ) : ℂ) * eucToC m p.2.1 j‖ ^ 2) +
      ‖((r * r' : ℝ) : ℂ)‖ ^ 2 + ‖(c : ℂ) * eucToC 0 p.1.1 0‖ ^ 2 = 1
  rw [h1, h2, h3, hr'_sq, hr_sq]; ring

private noncomputable def polydiskChart (m : ℕ) :
    C(ClosedBall 2 × ClosedBall (2 * m + 2), CPn (m + 2)) where
  toFun p := Quotient.mk (cpSetoid (m + 2)) ⟨polydiskVec m p, polydiskVec_norm_sq m p⟩
  continuous_toFun := by
    apply continuous_quot_mk.comp
    apply Continuous.subtype_mk
    apply continuous_pi; intro i
    have hr : Continuous (fun p : ClosedBall 2 × ClosedBall (2 * m + 2) =>
        Real.sqrt (1 - (3 / 4) * ‖p.1.1‖ ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul
        ((continuous_norm.comp (continuous_subtype_val.comp continuous_fst)).pow 2)))
    have hr' : Continuous (fun p : ClosedBall 2 × ClosedBall (2 * m + 2) =>
        Real.sqrt (1 - (3 / 4) * ‖p.2.1‖ ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul
        ((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).pow 2)))
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [polydiskVec, Fin.snoc_last]
      exact continuous_const.mul
        ((continuous_eucToC_coord 0 0).comp (continuous_subtype_val.comp continuous_fst))
    · simp only [polydiskVec, Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun j => ?_) i'
      · simp only [Fin.snoc_last]
        exact Complex.continuous_ofReal.comp (hr.mul hr')
      · simp only [Fin.snoc_castSucc]
        exact (Complex.continuous_ofReal.comp (hr.mul continuous_const)).mul
          ((continuous_eucToC_coord m j).comp (continuous_subtype_val.comp continuous_snd))

/-! ### Main inductive cup-product theorem -/

private lemma cpInclLe_cohomologyMap_bijective_deg2 :
    ∀ (k : ℕ) (hk : 1 ≤ k), Function.Bijective (cohomologyMap (cpInclLe hk) 2) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have hid : cpInclLe hk = ContinuousMap.id (CPn 1) := by
        apply ContinuousMap.ext; intro x
        induction x using Quotient.inductionOn with
        | _ z =>
          change Quotient.mk (cpSetoid 1) (unitSphereCInclLe hk z) = Quotient.mk (cpSetoid 1) z
          congr 1; apply Subtype.ext; funext i
          change (if hi : i.1 < 2 then z.1 ⟨i.1, hi⟩ else 0) = z.1 i
          rw [dif_pos i.isLt]
      rw [hid, cohomologyMap_id]; exact Function.bijective_id
    · have hk1 : 1 ≤ k := by omega
      have hfac : cpInclLe hk = (cpIncl k).comp (cpInclLe hk1) := by
        apply ContinuousMap.ext; intro x
        induction x using Quotient.inductionOn with
        | _ z =>
          change Quotient.mk (cpSetoid (k + 1)) (unitSphereCInclLe hk z) =
            Quotient.mk (cpSetoid (k + 1)) (unitSphereCInclLe (Nat.le_succ k) (unitSphereCInclLe hk1 z))
          congr 1; apply Subtype.ext; funext i
          change (if hi : i.1 < 2 then z.1 ⟨i.1, hi⟩ else 0) =
            if hi' : i.1 < k + 1 then (if hi'' : i.1 < 2 then z.1 ⟨i.1, hi''⟩ else 0) else 0
          by_cases hi : i.1 < 2
          · have hi' : i.1 < k + 1 := by omega
            simp only [dif_pos hi, dif_pos hi']
          · rw [dif_neg hi]; split_ifs <;> simp [hi]
      rw [hfac, cohomologyMap_comp]
      exact (ih hk1).comp (cpIncl_cohomologyMap_bijective k 2 (by omega))

private def eU_emb (m : ℕ) : Fin 1 ↪ Fin (m + 3) :=
  ⟨fun _ => Fin.last (m + 2), fun a b _ => Subsingleton.elim a b⟩

private def eV_emb (m : ℕ) : Fin (m + 1) ↪ Fin (m + 3) :=
  ⟨fun j => j.castSucc.castSucc, fun _ _ h => Fin.castSucc_injective _ (Fin.castSucc_injective _ h)⟩

private def eUV_emb (m : ℕ) : Fin (m + 2) ↪ Fin (m + 3) :=
  ⟨fun j => if h : j.1 < m + 1 then ⟨j.1, by omega⟩ else Fin.last (m + 2), by
    intro a b hab
    apply Fin.ext
    by_cases ha : a.1 < m + 1 <;> by_cases hb : b.1 < m + 1
    · simp only [dif_pos ha, dif_pos hb] at hab; exact Fin.mk.inj hab
    · simp only [dif_pos ha, dif_neg hb] at hab
      have := congrArg Fin.val hab; simp [Fin.last] at this; omega
    · simp only [dif_neg ha, dif_pos hb] at hab
      have := congrArg Fin.val hab; simp [Fin.last] at this; omega
    · omega⟩

private lemma polydiskChart_maps_U (m : ℕ) :
    Set.MapsTo (polydiskChart m) (asymDiskProdLeftBdry 2 (2 * m + 2)) (cpSupportOpen (eU_emb m)) := by
  intro p hp
  have hnorm : ‖p.1.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp hp
  have h0 : ‖eucToC 0 p.1.1 0‖ ^ 2 = 1 := by
    have h1 := eucToC_norm_sq_sum 0 p.1.1
    rw [Fin.sum_univ_one, hnorm] at h1; linarith
  change 0 < supportSum (eU_emb m) ⟨polydiskVec m p, polydiskVec_norm_sq m p⟩
  simp only [supportSum, Fin.sum_univ_one, eU_emb, Function.Embedding.coeFn_mk, polydiskVec,
    Fin.snoc_last]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (by norm_num), h0]
  norm_num

private lemma polydiskChart_maps_V (m : ℕ) :
    Set.MapsTo (polydiskChart m) (asymDiskProdRightBdry 2 (2 * m + 2)) (cpSupportOpen (eV_emb m)) := by
  intro p hp
  have hnorm2 : ‖p.2.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp hp
  have hp1 : ‖p.1.1‖ ^ 2 ≤ 1 := by
    have h : ‖p.1.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp p.1.2
    nlinarith [norm_nonneg p.1.1]
  have hr_sq : (Real.sqrt (1 - (3 / 4) * ‖p.1.1‖ ^ 2)) ^ 2 = 1 - (3 / 4) * ‖p.1.1‖ ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  have hc_sq : (Real.sqrt (3 / 4)) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  change 0 < supportSum (eV_emb m) ⟨polydiskVec m p, polydiskVec_norm_sq m p⟩
  simp only [supportSum, eV_emb, Function.Embedding.coeFn_mk, polydiskVec, Fin.snoc_castSucc]
  have hterm : ∀ j : Fin (m + 1),
      ‖((Real.sqrt (1 - (3 / 4) * ‖p.1.1‖ ^ 2) * Real.sqrt (3 / 4) : ℝ) : ℂ) * eucToC m p.2.1 j‖ ^ 2 =
      ((1 - (3 / 4) * ‖p.1.1‖ ^ 2) * (3 / 4)) * ‖eucToC m p.2.1 j‖ ^ 2 := by
    intro j
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, hr_sq, hc_sq]
  simp_rw [hterm, ← Finset.mul_sum, eucToC_norm_sq_sum, hnorm2]
  nlinarith

private lemma polydiskChart_comp_leftSlice (m : ℕ) :
    (polydiskChart m).comp
      (ContinuousMap.prodMk (ContinuousMap.id (ClosedBall 2))
        (ContinuousMap.const _ ⟨0, by simp [Metric.mem_closedBall]⟩)) =
    (lastCP1Incl m).comp (cpCapChart 0) := by
  apply ContinuousMap.ext; intro w
  change Quotient.mk (cpSetoid (m + 2))
      ⟨polydiskVec m (w, ⟨0, _⟩), _⟩ =
    lastCP1Incl m ((capHomeoClosedBall 0).symm w).1
  have hcap : ((capHomeoClosedBall 0).symm w).1 =
      Quotient.mk (cpSetoid 1)
        ⟨Fin.snoc (α := fun _ => ℂ)
          (fun i : Fin 1 => ((Real.sqrt (3 / 4) : ℝ) : ℂ) * eucToC 0 w.1 i)
          ((Real.sqrt (1 - (3 / 4) * ‖w.1‖ ^ 2) : ℝ) : ℂ), _⟩ := rfl
  rw [hcap]
  dsimp only [lastCP1Incl, ContinuousMap.coe_mk]
  simp only [Quotient.liftOn_mk]
  congr 1; apply Subtype.ext; funext i
  dsimp only [polydiskVec]
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · simp only [Fin.snoc_last, if_pos rfl]
    change ((Real.sqrt (3 / 4) : ℝ) : ℂ) * eucToC 0 w.1 0 =
      Fin.snoc (α := fun _ => ℂ) (fun i : Fin 1 => ((Real.sqrt (3 / 4) : ℝ) : ℂ) * eucToC 0 w.1 i) _ 0
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc]
  · simp only [Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last i').ne]
    refine Fin.lastCases ?_ (fun j => ?_) i'
    · simp only [Fin.snoc_last, ite_true]
      have h0 : ‖(0 : EuclideanSpace ℝ (Fin (2 * m + 2)))‖ = 0 := norm_zero
      change ((Real.sqrt (1 - (3 / 4) * ‖w.1‖ ^ 2) * Real.sqrt (1 - (3 / 4) * ‖(0 : EuclideanSpace ℝ (Fin (2 * m + 2)))‖ ^ 2) : ℝ) : ℂ) =
        Fin.snoc (α := fun _ => ℂ) _ ((Real.sqrt (1 - (3 / 4) * ‖w.1‖ ^ 2) : ℝ) : ℂ) 1
      rw [h0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, Real.sqrt_one, mul_one,
        show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
      have hne : j.castSucc.castSucc ≠ (Fin.last (m + 1)).castSucc := by
        intro h; have := congrArg Fin.val h; simp only [Fin.coe_castSucc, Fin.val_last] at this; omega
      rw [if_neg hne]
      have heuc0 : eucToC m 0 j = 0 := by simp [eucToC, Complex.ext_iff]
      change ((_ : ℝ) : ℂ) * eucToC m 0 j = 0
      rw [heuc0, mul_zero]

private lemma polydiskChart_comp_rightSlice (m : ℕ) :
    (polydiskChart m).comp
      (ContinuousMap.prodMk (ContinuousMap.const _ ⟨0, by simp [Metric.mem_closedBall]⟩)
        (ContinuousMap.id (ClosedBall (2 * m + 2)))) =
    (cpIncl (m + 1)).comp (cpCapChart m) := by
  apply ContinuousMap.ext; intro w'
  change Quotient.mk (cpSetoid (m + 2))
      ⟨polydiskVec m (⟨0, _⟩, w'), _⟩ =
    cpIncl (m + 1) ((capHomeoClosedBall m).symm w').1
  have hcap : ((capHomeoClosedBall m).symm w').1 =
      Quotient.mk (cpSetoid (m + 1))
        ⟨Fin.snoc (α := fun _ => ℂ)
          (fun i : Fin (m + 1) => ((Real.sqrt (3 / 4) : ℝ) : ℂ) * eucToC m w'.1 i)
          ((Real.sqrt (1 - (3 / 4) * ‖w'.1‖ ^ 2) : ℝ) : ℂ), _⟩ := rfl
  rw [hcap]
  change Quotient.mk (cpSetoid (m + 2)) ⟨polydiskVec m (⟨0, _⟩, w'), _⟩ =
    Quotient.mk (cpSetoid (m + 2)) (unitSphereCInclLe (Nat.le_succ (m + 1)) _)
  congr 1; apply Subtype.ext; funext i
  dsimp only [polydiskVec]
  have h0 : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ = 0 := norm_zero
  have heuc0 : eucToC 0 0 0 = 0 := by simp [eucToC, Complex.ext_iff]
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · simp only [Fin.snoc_last]
    change ((Real.sqrt (3 / 4) : ℝ) : ℂ) * eucToC 0 0 0 =
      if hi : (Fin.last (m + 2)).1 < m + 2 then _ else 0
    rw [heuc0, mul_zero, dif_neg (by simp [Fin.last])]
  · simp only [Fin.snoc_castSucc, unitSphereCInclLe, ContinuousMap.coe_mk]
    have hlt : i'.castSucc.1 < m + 1 + 1 := i'.isLt
    rw [dif_pos hlt]
    have hi' : (⟨i'.castSucc.1, hlt⟩ : Fin (m + 2)) = i' := Fin.ext rfl
    rw [hi']
    refine Fin.lastCases ?_ (fun j => ?_) i'
    · simp only [Fin.snoc_last]
      change ((Real.sqrt (1 - (3 / 4) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) *
          Real.sqrt (1 - (3 / 4) * ‖w'.1‖ ^ 2) : ℝ) : ℂ) = _
      rw [h0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, Real.sqrt_one, one_mul]
    · simp only [Fin.snoc_castSucc]
      change ((Real.sqrt (1 - (3 / 4) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) *
          Real.sqrt (3 / 4) : ℝ) : ℂ) * eucToC m w'.1 j = _
      rw [h0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, Real.sqrt_one, one_mul]

private lemma cpSupportOpen_eU_union_eV (m : ℕ) :
    cpSupportOpen (eU_emb m) ∪ cpSupportOpen (eV_emb m) = cpSupportOpen (eUV_emb m) := by
  ext x
  induction x using Quotient.inductionOn with
  | _ z =>
    change (0 < supportSum (eU_emb m) z ∨ 0 < supportSum (eV_emb m) z) ↔
      0 < supportSum (eUV_emb m) z
    have hsum : supportSum (eUV_emb m) z = supportSum (eV_emb m) z + supportSum (eU_emb m) z := by
      unfold supportSum
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_one]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hj : j.castSucc.1 < m + 1 := j.isLt
        dsimp only [eUV_emb, eV_emb, Function.Embedding.coeFn_mk]
        rw [dif_pos hj]
        rfl
      · have hn : ¬ (Fin.last (m + 1)).1 < m + 1 := by simp [Fin.last]
        dsimp only [eUV_emb, eU_emb, Function.Embedding.coeFn_mk]
        rw [dif_neg hn]
    rw [hsum]
    have h1 : 0 ≤ supportSum (eU_emb m) z := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ supportSum (eV_emb m) z := Finset.sum_nonneg fun _ _ => sq_nonneg _
    constructor
    · rintro (h | h) <;> linarith
    · intro h
      by_cases h1' : 0 < supportSum (eU_emb m) z
      · exact Or.inl h1'
      · exact Or.inr (by linarith)

private lemma polydiskChart_pullback_left_ne_zero (m : ℕ)
    (y : SingCohomology (CPn (m + 2)) 2)
    (hy : cohomologyMap (cpIncl (m + 1)) 2 y ≠ 0)
    (α : RelSingCohomology (CPn (m + 2)) (cpSupportOpen (eU_emb m)) 2)
    (hα : relToAbsMap (CPn (m + 2)) (cpSupportOpen (eU_emb m)) 2 α = y) :
    relCohomologyMap (polydiskChart m) (polydiskChart_maps_U m) 2 α ≠ 0 := by
  let U : Set (CPn (m + 2)) := cpSupportOpen (eU_emb m)
  have hΦU : Set.MapsTo (polydiskChart m) (asymDiskProdLeftBdry 2 (2 * m + 2)) U :=
    polydiskChart_maps_U m
  let ιL : C(ClosedBall 2, ClosedBall 2 × ClosedBall (2 * m + 2)) :=
    ContinuousMap.prodMk (ContinuousMap.id _) (ContinuousMap.const _ ⟨0, by simp [Metric.mem_closedBall]⟩)
  have hΦL : (polydiskChart m).comp ιL = (lastCP1Incl m).comp (cpCapChart 0) :=
    polydiskChart_comp_leftSlice m
  intro hzero
  have hιL_maps : Set.MapsTo ιL (ballBdry 2) (asymDiskProdLeftBdry 2 (2 * m + 2)) :=
    fun _ hx => hx
  have hpull0 : relCohomologyMap ((polydiskChart m).comp ιL)
      (fun x hx => hΦU (hιL_maps hx)) 2 α = 0 := by
    have hcomp : relCohomologyMap ((polydiskChart m).comp ιL) (fun x hx => hΦU (hιL_maps hx)) 2 α =
        relCohomologyMap ιL hιL_maps 2 (relCohomologyMap (polydiskChart m) hΦU 2 α) := by
      induction α using Submodule.Quotient.induction_on with | _ φ => rfl
    rw [hcomp, hzero, map_zero]
  have hlast_maps : Set.MapsTo (lastCP1Incl m) (cpCollar 0) U := by
    intro x hx
    induction x using Quotient.inductionOn with
    | _ z =>
      have hz1 : ‖z.1 1‖ ^ 2 < 3 / 4 := hx
      have hsum := z.2
      rw [Fin.sum_univ_two] at hsum
      change 0 < supportSum (eU_emb m) _
      simp only [supportSum, Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add,
        eU_emb, Function.Embedding.coeFn_mk, lastCP1Incl, ContinuousMap.coe_mk,
        Quotient.liftOn_mk, ite_true]
      linarith
  have hpull0' : relCohomologyMap (cpCapChart 0) (cpCapChart_maps_bdry 0) 2
      (relCohomologyMap (lastCP1Incl m) hlast_maps 2 α) = 0 := by
    have heq : relCohomologyMap ((polydiskChart m).comp ιL) (fun x hx => hΦU (hιL_maps hx)) 2 α =
        relCohomologyMap (cpCapChart 0) (cpCapChart_maps_bdry 0) 2
          (relCohomologyMap (lastCP1Incl m) hlast_maps 2 α) := by
      induction α using Submodule.Quotient.induction_on with
      | _ φ =>
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        congr 1; apply Subtype.ext; apply Subtype.ext; ext σ
        change φ.1.1 (((polydiskChart m).comp ιL).comp σ) = φ.1.1 (((lastCP1Incl m).comp (cpCapChart 0)).comp σ)
        rw [hΦL]
    rw [← heq]; exact hpull0
  have hlastα_zero : relCohomologyMap (lastCP1Incl m) hlast_maps 2 α = 0 :=
    cpCapChart_relCohomology_injective 0 (by rw [hpull0', map_zero])
  have hnat_abs : relToAbsMap (CPn 1) (cpCollar 0) 2 (relCohomologyMap (lastCP1Incl m) hlast_maps 2 α) =
      cohomologyMap (lastCP1Incl m) 2 (relToAbsMap (CPn (m + 2)) U 2 α) := by
    induction α using Submodule.Quotient.induction_on with | _ φ => rfl
  rw [hlastα_zero, map_zero, hα] at hnat_abs
  rw [lastCP1Incl_cohomologyMap_eq m 2] at hnat_abs
  have hfac1 : cpInclLe (by omega : 1 ≤ m + 2) = (cpIncl (m + 1)).comp (cpInclLe (by omega : 1 ≤ m + 1)) := by
    apply ContinuousMap.ext; intro x
    induction x using Quotient.inductionOn with
    | _ z =>
      change Quotient.mk (cpSetoid (m + 2)) (unitSphereCInclLe _ z) =
        Quotient.mk (cpSetoid (m + 2)) (unitSphereCInclLe (Nat.le_succ (m + 1)) (unitSphereCInclLe _ z))
      congr 1; apply Subtype.ext; funext i
      change (if hi : i.1 < 2 then z.1 ⟨i.1, hi⟩ else 0) =
        if hi' : i.1 < m + 2 then (if hi'' : i.1 < 2 then z.1 ⟨i.1, hi''⟩ else 0) else 0
      by_cases hi : i.1 < 2
      · have hi' : i.1 < m + 2 := by omega
        simp only [dif_pos hi, dif_pos hi']
      · rw [dif_neg hi]; split_ifs <;> simp [hi]
  rw [hfac1, cohomologyMap_comp] at hnat_abs
  have hbij := cpInclLe_cohomologyMap_bijective_deg2 (m + 1) (by omega)
  have hy0 : cohomologyMap (cpIncl (m + 1)) 2 y = 0 :=
    hbij.1 (by rw [LinearMap.comp_apply] at hnat_abs; rw [← hnat_abs, map_zero])
  exact hy hy0

private lemma polydiskChart_pullback_right_ne_zero (m : ℕ)
    (y : SingCohomology (CPn (m + 2)) 2)
    (hyn : cupPowEven (cohomologyMap (cpIncl (m + 1)) 2 y) (m + 1) ≠ 0)
    (β : RelSingCohomology (CPn (m + 2)) (cpSupportOpen (eV_emb m)) (2 * m + 2))
    (hβ : relToAbsMap (CPn (m + 2)) (cpSupportOpen (eV_emb m)) (2 * m + 2) β =
      cohomologyCast (by omega : 2 * (m + 1) = 2 * m + 2) (cupPowEven y (m + 1))) :
    relCohomologyMap (polydiskChart m) (polydiskChart_maps_V m) (2 * m + 2) β ≠ 0 := by
  let V : Set (CPn (m + 2)) := cpSupportOpen (eV_emb m)
  have hΦV : Set.MapsTo (polydiskChart m) (asymDiskProdRightBdry 2 (2 * m + 2)) V :=
    polydiskChart_maps_V m
  let ιR : C(ClosedBall (2 * m + 2), ClosedBall 2 × ClosedBall (2 * m + 2)) :=
    ContinuousMap.prodMk (ContinuousMap.const _ ⟨0, by simp [Metric.mem_closedBall]⟩) (ContinuousMap.id _)
  have hΦR : (polydiskChart m).comp ιR = (cpIncl (m + 1)).comp (cpCapChart m) :=
    polydiskChart_comp_rightSlice m
  intro hzero
  have hιR_maps : Set.MapsTo ιR (ballBdry (2 * m + 2)) (asymDiskProdRightBdry 2 (2 * m + 2)) :=
    fun _ hx => hx
  have hpull0 : relCohomologyMap ((polydiskChart m).comp ιR)
      (fun x hx => hΦV (hιR_maps hx)) (2 * m + 2) β = 0 := by
    have hcomp : relCohomologyMap ((polydiskChart m).comp ιR) (fun x hx => hΦV (hιR_maps hx)) (2 * m + 2) β =
        relCohomologyMap ιR hιR_maps (2 * m + 2) (relCohomologyMap (polydiskChart m) hΦV (2 * m + 2) β) := by
      induction β using Submodule.Quotient.induction_on with | _ φ => rfl
    rw [hcomp, hzero, map_zero]
  have hincl_maps : Set.MapsTo (cpIncl (m + 1)) (cpCollar m) V := by
    intro x hx
    induction x using Quotient.inductionOn with
    | _ z =>
      have hzl : ‖z.1 (Fin.last (m + 1))‖ ^ 2 < 3 / 4 := hx
      have hsum := z.2
      rw [Fin.sum_univ_castSucc] at hsum
      change 0 < supportSum (eV_emb m) (unitSphereCInclLe (Nat.le_succ (m + 1)) z)
      simp only [supportSum, eV_emb, Function.Embedding.coeFn_mk]
      have hterm : ∀ j : Fin (m + 1),
          (unitSphereCInclLe (Nat.le_succ (m + 1)) z).1 j.castSucc.castSucc = z.1 j.castSucc := by
        intro j
        change (if hi : j.1 < m + 2 then z.1 ⟨j.1, hi⟩ else 0) = z.1 j.castSucc
        rw [dif_pos (by omega)]; rfl
      simp_rw [hterm]
      linarith
  have hpull0' : relCohomologyMap (cpCapChart m) (cpCapChart_maps_bdry m) (2 * m + 2)
      (relCohomologyMap (cpIncl (m + 1)) hincl_maps (2 * m + 2) β) = 0 := by
    have heq : relCohomologyMap ((polydiskChart m).comp ιR) (fun x hx => hΦV (hιR_maps hx)) (2 * m + 2) β =
        relCohomologyMap (cpCapChart m) (cpCapChart_maps_bdry m) (2 * m + 2)
          (relCohomologyMap (cpIncl (m + 1)) hincl_maps (2 * m + 2) β) := by
      induction β using Submodule.Quotient.induction_on with
      | _ φ =>
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        congr 1; apply Subtype.ext; apply Subtype.ext; ext σ
        change φ.1.1 (((polydiskChart m).comp ιR).comp σ) = φ.1.1 (((cpIncl (m + 1)).comp (cpCapChart m)).comp σ)
        rw [hΦR]
    rw [← heq]; exact hpull0
  have hinclβ_zero : relCohomologyMap (cpIncl (m + 1)) hincl_maps (2 * m + 2) β = 0 :=
    cpCapChart_relCohomology_injective m (by rw [hpull0', map_zero])
  have hnat_abs : relToAbsMap (CPn (m + 1)) (cpCollar m) (2 * m + 2)
      (relCohomologyMap (cpIncl (m + 1)) hincl_maps (2 * m + 2) β) =
      cohomologyMap (cpIncl (m + 1)) (2 * m + 2) (relToAbsMap (CPn (m + 2)) V (2 * m + 2) β) := by
    induction β using Submodule.Quotient.induction_on with | _ φ => rfl
  rw [hinclβ_zero, map_zero, hβ] at hnat_abs
  have hcast_fn : ∀ {a b : ℕ} (hab : a = b) (c : SingCohomology (CPn (m + 2)) a),
      cohomologyMap (cpIncl (m + 1)) b (cohomologyCast hab c) =
        cohomologyCast hab (cohomologyMap (cpIncl (m + 1)) a c) := by
    intro a b hab c; subst hab; rfl
  have hcup_nat : ∀ t : ℕ,
      cohomologyMap (cpIncl (m + 1)) (2 * t) (cupPowEven y t) =
        cupPowEven (cohomologyMap (cpIncl (m + 1)) 2 y) t := by
    intro t
    induction t with
    | zero =>
      change cohomologyMap (cpIncl (m + 1)) 0 (cohomologyOne (CPn (m + 2))) = cohomologyOne (CPn (m + 1))
      apply Subtype.ext; ext σ; rfl
    | succ t iht =>
      dsimp only [cupPowEven]
      rw [hcast_fn, HopfInvariantOne.Impl.Cohomology.CupStruct.bundle.natural, iht]
  rw [hcast_fn, hcup_nat (m + 1)] at hnat_abs
  have h0 : cupPowEven (cohomologyMap (cpIncl (m + 1)) 2 y) (m + 1) = 0 := by
    have h := congrArg (cohomologyCast (by omega : 2 * m + 2 = 2 * (m + 1))) hnat_abs
    simpa using h.symm
  exact hyn h0

private lemma cup_ne_zero_of_rel_lifts
    {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (p q : ℕ)
    (α : RelSingCohomology X U (p + 1)) (β : RelSingCohomology X V (q + 1))
    (hUV_inj : Function.Injective (relToAbsMap X (U ∪ V) ((p + 1) + (q + 1))))
    (hsum_ne : relCupToSumSucc p q α β ≠ 0) :
    cupProduct (p + 1) (q + 1) (relToAbsMap X U (p + 1) α) (relToAbsMap X V (q + 1) β) ≠ 0 := by
  have htriad :=
    HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.OpenTriad.openTriadSmall.bijective_relSumToRel
      X U V hU hV ((p + 1) + (q + 1))
  rcases htriad.2 (relCupToSumSucc p q α β) with ⟨γ, hγ⟩
  have hγ_ne : γ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hγ; exact hsum_ne hγ.symm
  have habs_ne : relToAbsMap X (U ∪ V) ((p + 1) + (q + 1)) γ ≠ 0 :=
    fun h0 => hγ_ne (hUV_inj (by rw [h0, map_zero]))
  have heq : relToAbsMap X (U ∪ V) ((p + 1) + (q + 1)) γ =
      cupProduct (p + 1) (q + 1) (relToAbsMap X U (p + 1) α) (relToAbsMap X V (q + 1) β) := by
    have h1 := relSumToAbsMap_comp_relSumToRelMap X U V ((p + 1) + (q + 1)) γ
    rw [hγ, relSumToAbsMap_relCupToSumSucc] at h1
    exact h1.symm
  rw [← heq]
  exact habs_ne

private lemma cupPowEven_succ_eq_cast {X : Type} [TopologicalSpace X]
    (y : SingCohomology X 2) (m : ℕ) :
    cupProduct 2 (2 * m + 2) y
        (cohomologyCast (by omega : 2 * (m + 1) = 2 * m + 2) (cupPowEven y (m + 1))) =
      cohomologyCast (by omega : 2 * (m + 2) = 2 + (2 * m + 2)) (cupPowEven y (m + 2)) := by
  have haux : ∀ {a b : ℕ} (hab : a = b) (c : SingCohomology X a),
      cupProduct 2 b y (cohomologyCast hab c) =
        cohomologyCast (by omega : 2 + a = 2 + b) (cupProduct 2 a y c) := by
    intro a b hab c; subst hab; rfl
  have hcc : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (z : SingCohomology X a),
      cohomologyCast h2 (cohomologyCast h1 z) = cohomologyCast (h1.trans h2) z := by
    intro a b c h1 h2 z; subst h1; subst h2; rfl
  change cupProduct 2 (2 * m + 2) y
      (cohomologyCast (by omega : 2 * (m + 1) = 2 * m + 2) (cupPowEven y (m + 1))) =
    cohomologyCast (by omega : 2 * (m + 2) = 2 + (2 * m + 2))
      (cohomologyCast (by omega : 2 + 2 * (m + 1) = 2 * (m + 2))
        (cupProduct 2 (2 * (m + 1)) y (cupPowEven y (m + 1))))
  rw [haux (by omega : 2 * (m + 1) = 2 * m + 2) (cupPowEven y (m + 1)), hcc]

private lemma cpn_rel_lifts_and_inj (m : ℕ) (y : SingCohomology (CPn (m + 2)) 2) :
    (∃ α : RelSingCohomology (CPn (m + 2)) (cpSupportOpen (eU_emb m)) 2,
      relToAbsMap (CPn (m + 2)) (cpSupportOpen (eU_emb m)) 2 α = y) ∧
    (∃ β : RelSingCohomology (CPn (m + 2)) (cpSupportOpen (eV_emb m)) (2 * m + 2),
      relToAbsMap (CPn (m + 2)) (cpSupportOpen (eV_emb m)) (2 * m + 2) β =
        cohomologyCast (by omega : 2 * (m + 1) = 2 * m + 2) (cupPowEven y (m + 1))) ∧
    Function.Injective
      (relToAbsMap (CPn (m + 2)) (cpSupportOpen (eU_emb m) ∪ cpSupportOpen (eV_emb m))
        (2 + (2 * m + 2))) := by
  let U : Set (CPn (m + 2)) := cpSupportOpen (eU_emb m)
  let V : Set (CPn (m + 2)) := cpSupportOpen (eV_emb m)
  have hUV_eq : U ∪ V = cpSupportOpen (eUV_emb m) := cpSupportOpen_eU_union_eV m
  rcases HopfInvariantOne.Impl.Cohomology.PairLES.bundle.long_exact_sequence_pair with ⟨δ, hδ⟩
  refine ⟨?_, ?_, ?_⟩
  · haveI : Subsingleton (SingCohomology U 2) := by
      haveI := cpn_high_subsingleton 0 2 (by omega)
      exact (cpSupportOpenCohomologyEquiv (eU_emb m) 2).toEquiv.subsingleton
    have hmem : y ∈ LinearMap.ker (cohomologyMap (subtypeIncl U) 2) := by
      rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
    rw [← (hδ (CPn (m + 2)) U).2 2 |>.1] at hmem
    exact hmem
  · haveI : Subsingleton (SingCohomology V (2 * m + 2)) := by
      haveI := cpn_high_subsingleton m (2 * m + 2) (by omega)
      exact (cpSupportOpenCohomologyEquiv (eV_emb m) (2 * m + 2)).toEquiv.subsingleton
    have hmem : cohomologyCast (by omega : 2 * (m + 1) = 2 * m + 2) (cupPowEven y (m + 1)) ∈
        LinearMap.ker (cohomologyMap (subtypeIncl V) (2 * m + 2)) := by
      rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
    rw [← (hδ (CPn (m + 2)) V).2 (2 * m + 2) |>.1] at hmem
    exact hmem
  · haveI : Subsingleton (SingCohomology (U ∪ V : Set (CPn (m + 2))) (2 + (2 * m + 1))) := by
      rw [hUV_eq]
      haveI : Subsingleton (SingCohomology (CPn (m + 1)) (2 + (2 * m + 1))) :=
        cpn_high_subsingleton (m + 1) (2 + (2 * m + 1)) (by omega)
      exact (cpSupportOpenCohomologyEquiv (eUV_emb m) (2 + (2 * m + 1))).toEquiv.subsingleton
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hmem : z ∈ LinearMap.ker (relToAbsMap (CPn (m + 2)) (U ∪ V) (2 + (2 * m + 1) + 1)) := hz
    rw [← (hδ (CPn (m + 2)) (U ∪ V)).2 (2 + (2 * m + 1)) |>.2.2] at hmem
    rcases hmem with ⟨w, rfl⟩
    rw [Subsingleton.elim w 0, map_zero]

private lemma asymDiskProdCup_cast {p q a b : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ha : p + 1 = a) (hb : q + 1 = b)
    (α : RelSingCohomology (ClosedBall a × ClosedBall b) (asymDiskProdLeftBdry a b) (p + 1))
    (β : RelSingCohomology (ClosedBall a × ClosedBall b) (asymDiskProdRightBdry a b) (q + 1))
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    relCupToSumSucc p q α β ≠ 0 := by
  subst ha; subst hb
  exact asymDiskProdCup p q hp hq α β hα hβ

private lemma relCupToSumSucc_ne_zero_of_pullback
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} {U V : Set Y} (f : C(X, Y))
    (hfA : Set.MapsTo f A U) (hfB : Set.MapsTo f B V)
    (p q : ℕ) (α : RelSingCohomology Y U (p + 1)) (β : RelSingCohomology Y V (q + 1))
    (hprod : relCupToSumSucc p q
      (relCohomologyMap f hfA (p + 1) α)
      (relCohomologyMap f hfB (q + 1) β) ≠ 0) :
    relCupToSumSucc p q α β ≠ 0 := by
  intro h0
  have hnat := relSumCohomologyMap_relCupToSumSucc f hfA hfB p q α β
  rw [h0, map_zero] at hnat
  exact hprod hnat.symm

private lemma relCupToSumSucc_ne_zero_of_asymDisk
    {Y : Type} [TopologicalSpace Y] {U V : Set Y}
    (p q a b : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (ha : p + 1 = a) (hb : q + 1 = b)
    (f : C(ClosedBall a × ClosedBall b, Y))
    (hfU : Set.MapsTo f (asymDiskProdLeftBdry a b) U)
    (hfV : Set.MapsTo f (asymDiskProdRightBdry a b) V)
    (α : RelSingCohomology Y U a) (β : RelSingCohomology Y V b)
    (hα : relCohomologyMap f hfU a α ≠ 0)
    (hβ : relCohomologyMap f hfV b β ≠ 0) :
    relCupToSumSucc p q (ha.symm ▸ α) (hb.symm ▸ β) ≠ 0 := by
  subst ha; subst hb
  exact relCupToSumSucc_ne_zero_of_pullback f hfU hfV p q α β
    (asymDiskProdCup p q hp hq _ _ hα hβ)

/-- Inductive cup-product step: if `y ∈ H²(ℂP^{m+2}; ℤ₂)` restricts to a nonzero class on
`ℂP^{m+1}` whose `(m+1)`-st power is nonzero, then `y^{m+2} ≠ 0` in `H^{2m+4}(ℂP^{m+2}; ℤ₂)`. -/
theorem cpn_cupPowEven_ne_zero (m : ℕ)
    (y : SingCohomology (CPn (m + 2)) 2)
    (hy : cohomologyMap (cpIncl (m + 1)) 2 y ≠ 0)
    (hyn : cupPowEven (cohomologyMap (cpIncl (m + 1)) 2 y) (m + 1) ≠ 0) :
    cupPowEven y (m + 2) ≠ 0 := by
  rcases cpn_rel_lifts_and_inj m y with ⟨⟨α, hα⟩, ⟨β, hβ⟩, hUV_inj⟩
  have hΦα_ne : relCohomologyMap (polydiskChart m) (polydiskChart_maps_U m) 2 α ≠ 0 :=
    polydiskChart_pullback_left_ne_zero m y hy α hα
  have hΦβ_ne : relCohomologyMap (polydiskChart m) (polydiskChart_maps_V m) (2 * m + 2) β ≠ 0 :=
    polydiskChart_pullback_right_ne_zero m y hyn β hβ
  have hsum_ne : relCupToSumSucc 1 (2 * m + 1) α β ≠ 0 :=
    relCupToSumSucc_ne_zero_of_asymDisk 1 (2 * m + 1) 2 (2 * m + 2)
      (le_refl 1) (by omega) (by omega) (by omega)
      (polydiskChart m) (polydiskChart_maps_U m) (polydiskChart_maps_V m)
      α β hΦα_ne hΦβ_ne
  have hcup_ne := cup_ne_zero_of_rel_lifts
    (isOpen_cpSupportOpen (eU_emb m)) (isOpen_cpSupportOpen (eV_emb m))
    1 (2 * m + 1) α β hUV_inj hsum_ne
  rw [hα, hβ, cupPowEven_succ_eq_cast y m] at hcup_ne
  intro hzero
  rw [hzero, map_zero] at hcup_ne
  exact hcup_ne rfl

end HopfInvariantOne.Impl.ProjectiveSpaces.CPInf.CupStep
