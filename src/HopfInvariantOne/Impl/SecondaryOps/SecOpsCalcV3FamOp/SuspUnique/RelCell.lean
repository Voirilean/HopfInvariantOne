import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.RelCellRetract
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.SimplexEval
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.DisjointUnion

/-!
# Relative Cohomology of Adjacent Skeleta `(Skel D (k + 1), skelSub D k)`

Combines `RelCellGeom`, `RelCellRetract`, `DisjointUnion`, `SimplexRelCohom`, and `SimplexEval`
to prove:
1. `relCohomology_skel_subsingleton`: `H^q(Skel D (k + 1), skelSub D k; ℤ₂) = 0` for `q ≠ k + 1`.
2. `relSkelEval_bijective`: evaluation on `(k + 1)`-cells
   `H^{k+1}(Skel D (k + 1), skelSub D k; ℤ₂) →ₗ[ZMod 2] DeltaCochain D (k + 1)` is bijective.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.TwoCell
open scoped Classical

private lemma eq_of_bijective_finrank_one_zmod2 {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    (_hV : Module.finrank (ZMod 2) V = 1) (hW : Module.finrank (ZMod 2) W = 1)
    {f g : V →ₗ[ZMod 2] W} (hf : Function.Bijective f) (hg : Function.Bijective g) :
    f = g := by
  ext v
  by_cases hv : v = 0
  · subst hv; simp
  · have hfv : f v ≠ 0 := fun h => hv (hf.1 (h.trans (map_zero f).symm))
    have hgv : g v ≠ 0 := fun h => hv (hg.1 (h.trans (map_zero g).symm))
    haveI : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_eq_succ hW
    let b : Basis (Fin 1) (ZMod 2) W := Module.finBasisOfFinrankEq (ZMod 2) W hW
    have huniq : ∀ w : W, w ≠ 0 → w = b 0 := by
      intro w hw
      have hrepr : w = (b.repr w 0) • b 0 := by
        simpa [Fin.sum_univ_one] using (b.sum_repr w).symm
      have hc : b.repr w 0 ≠ 0 := fun h => hw (by rw [hrepr, h, zero_smul])
      have hc1 : b.repr w 0 = 1 := by
        generalize hval : b.repr w 0 = r
        fin_cases r
        · exact absurd hval hc
        · rfl
      rw [hrepr, hc1, one_smul]
    rw [huniq (f v) hfv, huniq (g v) hgv]

private lemma minCoord_innerSimplexMap (d : ℕ) (c : NNReal)
    (hc : ((d + 1 : ℕ) : NNReal) * c < 1) (t : StdSimplex d) :
    minCoord (innerSimplexHomeomorph d c hc t).1 =
      c + (1 - ((d + 1 : ℕ) : NNReal) * c) * minCoord t := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_eq_minCoord t
    calc minCoord (innerSimplexHomeomorph d c hc t).1
        ≤ (innerSimplexHomeomorph d c hc t).1.1 i := minCoord_le _ i
      _ = c + (1 - ((d + 1 : ℕ) : NNReal) * c) * t.1 i := rfl
      _ = c + (1 - ((d + 1 : ℕ) : NNReal) * c) * minCoord t := by rw [hi]
  · rw [le_minCoord_iff]
    intro i
    change c + (1 - ((d + 1 : ℕ) : NNReal) * c) * minCoord t ≤
      c + (1 - ((d + 1 : ℕ) : NNReal) * c) * t.1 i
    exact add_le_add_left (mul_le_mul_left' (minCoord_le t i) _) c

private lemma collar_scale_iff (k : ℕ) (m : NNReal) :
    ((3 * (k + 2) : ℕ) : NNReal)⁻¹ +
        (1 - ((k + 2 : ℕ) : NNReal) * ((3 * (k + 2) : ℕ) : NNReal)⁻¹) * m ≤
      ((2 * (k + 2) : ℕ) : NNReal)⁻¹ ↔
    m ≤ ((4 * (k + 2) : ℕ) : NNReal)⁻¹ := by
  have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hlt : ((k + 2 : ℕ) : NNReal) * ((3 * (k + 2) : ℕ) : NNReal)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast
    rw [mul_inv_le_iff₀ (by positivity : (0 : ℝ) < 3 * ((k : ℝ) + 2))]
    linarith
  rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hlt, NNReal.coe_one,
    NNReal.coe_inv, NNReal.coe_natCast]
  push_cast
  have h1 : ((k : ℝ) + 2) * (3 * ((k : ℝ) + 2))⁻¹ = 1 / 3 := by field_simp; ring
  rw [h1]
  constructor <;> intro h
  · have h' : (2 / 3 : ℝ) * (m : ℝ) ≤ (2 * ((k : ℝ) + 2))⁻¹ - (3 * ((k : ℝ) + 2))⁻¹ := by linarith
    have hdiff : (2 * ((k : ℝ) + 2))⁻¹ - (3 * ((k : ℝ) + 2))⁻¹ = (6 * ((k : ℝ) + 2))⁻¹ := by
      field_simp; ring
    rw [hdiff] at h'
    have hmul : (m : ℝ) ≤ (3 / 2 : ℝ) * (6 * ((k : ℝ) + 2))⁻¹ := by linarith
    have hrhs : (3 / 2 : ℝ) * (6 * ((k : ℝ) + 2))⁻¹ = (4 * ((k : ℝ) + 2))⁻¹ := by field_simp; ring
    rwa [hrhs] at hmul
  · have hmul : (2 / 3 : ℝ) * (m : ℝ) ≤ (2 / 3 : ℝ) * (4 * ((k : ℝ) + 2))⁻¹ := by linarith
    have heq : (3 * ((k : ℝ) + 2))⁻¹ + (2 / 3 : ℝ) * (4 * ((k : ℝ) + 2))⁻¹ = (2 * ((k : ℝ) + 2))⁻¹ := by
      field_simp; ring
    linarith

lemma skelLift_bdry_mem_sub (D : DeltaSet) (k : ℕ) (σ : D.simplex (k + 1))
    {t : StdSimplex (k + 1)} (hb : t ∈ bdrySimplex (k + 1)) :
    skelLift D (k + 1) le_rfl σ t ∈ skelSub D k := by
  rcases hb with ⟨i, hi⟩
  have hsub : simplexSupport t ⊆ Finset.univ.erase i := fun j hj =>
    Finset.mem_erase.mpr ⟨fun hji => (Finset.mem_filter.mp hj).2 (hji ▸ hi), Finset.mem_univ j⟩
  have hcard : (simplexSupport t).card ≤ k + 1 := by
    calc (simplexSupport t).card ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
      _ = k + 1 := by simp [Finset.card_erase_of_mem]
  change dimOf D (deltaSetLift D (k + 1) σ t) ≤ k
  rw [dimOf_lift]; omega

private lemma relCohomologyMap_homeo_bijective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : X ≃ₜ Y) (hAB : ∀ x, e x ∈ B ↔ x ∈ A) (q : ℕ) :
    Function.Bijective
      (relCohomologyMap (A := A) (B := B) (e : C(X, Y)) (fun x hx => (hAB x).mpr hx) q) := by
  let ef : C(X, Y) := ⟨e, e.continuous⟩
  let eb : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  have hf : Set.MapsTo ef A B := fun x hx => (hAB x).mpr hx
  have hb : Set.MapsTo eb B A := fun y hy => (hAB (e.symm y)).mp (by simpa using hy)
  have hl : relCohomologyMap (A := A) (B := A) (eb.comp ef) (fun x hx => hb (hf hx)) q = LinearMap.id := by
    have heq : eb.comp ef = ContinuousMap.id X := ContinuousMap.ext fun x => e.left_inv x
    simpa [heq] using relCohomologyMap_id X A q
  have hr : relCohomologyMap (A := B) (B := B) (ef.comp eb) (fun y hy => hf (hb hy)) q = LinearMap.id := by
    have heq : ef.comp eb = ContinuousMap.id Y := ContinuousMap.ext fun y => e.right_inv y
    simpa [heq] using relCohomologyMap_id Y B q
  rw [relCohomologyMap_comp] at hl hr
  refine ⟨fun x₁ x₂ hx => ?_, fun y => ⟨relCohomologyMap eb hb q y, LinearMap.congr_fun hl y⟩⟩
  calc x₁ = relCohomologyMap eb hb q (relCohomologyMap ef hf q x₁) := (LinearMap.congr_fun hr x₁).symm
    _ = relCohomologyMap eb hb q (relCohomologyMap ef hf q x₂) := congrArg _ hx
    _ = x₂ := LinearMap.congr_fun hr x₂

/-- Evaluation of relative `(k + 1)`-cohomology classes of `(Skel D (k + 1), skelSub D k)`
on the `(k + 1)`-simplices of `D`. -/
noncomputable def relSkelEval (D : DeltaSet) (k : ℕ) :
    RelSingCohomology (Skel D (k + 1)) (skelSub D k) (k + 1) →ₗ[ZMod 2] DeltaCochain D (k + 1) where
  toFun x σ :=
    relEvalSimplex (k + 1)
      (relCohomologyMap (A := bdrySimplex (k + 1)) (B := skelSub D k)
        (skelLift D (k + 1) le_rfl σ) (fun _ hb => skelLift_bdry_mem_sub D k σ hb) (k + 1) x)
  map_add' x y := by funext σ; simp
  map_smul' r x := by funext σ; simp

/-- Relative cohomology `H^q(Skel D (k + 1), skelSub D k; ℤ₂)` vanishes for `q ≠ k + 1`. -/
theorem relCohomology_skel_subsingleton (D : DeltaSet) (k q : ℕ) (hq : q ≠ k + 1) :
    Subsingleton (RelSingCohomology (Skel D (k + 1)) (skelSub D k) q) := by
  set c_rad : NNReal := ((2 * (k + 2) : ℕ) : NNReal)⁻¹
  set c_exc : NNReal := ((3 * (k + 2) : ℕ) : NNReal)⁻¹
  set c' : NNReal := ((4 * (k + 2) : ℕ) : NNReal)⁻¹
  have hc_exc_pos : (0 : NNReal) < c_exc := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hc_lt_rad : c_exc < c_rad :=
    inv_strictAnti₀ (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : 2 * (k + 2) < 3 * (k + 2)))
  have hc_rad_lt : ((k + 2 : ℕ) : NNReal) * c_rad < 1 := by
    rw [← NNReal.coe_lt_coe]; dsimp only [c_rad]; push_cast
    rw [mul_inv_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 2))]; linarith
  have hc_exc_lt : ((k + 2 : ℕ) : NNReal) * c_exc < 1 := by
    rw [← NNReal.coe_lt_coe]; dsimp only [c_exc]; push_cast
    rw [mul_inv_lt_iff₀ (by positivity : (0 : ℝ) < 3 * ((k : ℝ) + 2))]; linarith
  have hc'_lt : ((k + 2 : ℕ) : NNReal) * c' < 1 := by
    rw [← NNReal.coe_lt_coe]; dsimp only [c']; push_cast
    rw [mul_inv_lt_iff₀ (by positivity : (0 : ℝ) < 4 * ((k : ℝ) + 2))]; linarith
  let U := skelOpenCollar D k c_exc
  let A := skelCollar D k c_rad
  let A_sub : Set ↑(Uᶜ : Set (Skel D (k + 1))) := {x | (x : Skel D (k + 1)) ∈ A}
  let e := skelCellHomeo D k hc_exc_pos hc_exc_lt
  have hAB : ∀ p, e p ∈ A_sub ↔ p ∈ (Set.univ : Set (DiscreteIdx (D.simplex (k + 1)))) ×ˢ simplexCollar (k + 1) c' := by
    intro p
    simp only [Set.mem_prod, Set.mem_univ, true_and]
    change skelMinCoord D k (skelLift D (k + 1) le_rfl p.1.val
      (innerSimplexHomeomorph (k + 1) c_exc hc_exc_lt p.2).1) ≤ c_rad ↔ minCoord p.2 ≤ c'
    rw [skelMinCoord_lift_top, minCoord_innerSimplexMap]
    exact collar_scale_iff k (minCoord p.2)
  have h1 := relCohomology_skelCollar_bijective D k hc_rad_lt q
  have h2 := excision U A (closure_skelOpenCollar_subset_interior_skelCollar D k hc_lt_rad) q
  have h3 := relCohomologyMap_homeo_bijective e hAB q
  have h4 := relCohomologySigmaMap_bijective (I := D.simplex (k + 1)) (simplexCollar (k + 1) c') q
  have h5 : Function.Bijective (fun f : D.simplex (k + 1) →
      RelSingCohomology (StdSimplex (k + 1)) (simplexCollar (k + 1) c') q =>
      fun σ => relCohomologyMap (A := bdrySimplex (k + 1)) (B := simplexCollar (k + 1) c')
        (ContinuousMap.id (StdSimplex (k + 1)))
        (fun t hb => by change minCoord t ≤ c'; rw [(minCoord_eq_zero_iff t).mpr hb]; exact zero_le c') q (f σ)) := by
    have hb := relCohomology_collar_bijective (k + 1) c' hc'_lt q
    exact ⟨fun f g hfg => funext fun σ => hb.1 (congrFun hfg σ),
      fun g => ⟨fun σ => (hb.2 (g σ)).choose, funext fun σ => (hb.2 (g σ)).choose_spec⟩⟩
  have hsub_simplex : Subsingleton (RelSingCohomology (StdSimplex (k + 1)) (bdrySimplex (k + 1)) q) :=
    (relCohomology_simplex (k + 1) q).2 hq
  haveI : Subsingleton (D.simplex (k + 1) →
      RelSingCohomology (StdSimplex (k + 1)) (bdrySimplex (k + 1)) q) := inferInstance
  have hbij := h5.comp (h4.comp (h3.comp h2))
  haveI : Subsingleton (RelSingCohomology (Skel D (k + 1)) A q) :=
    ⟨fun x y => hbij.1 (Subsingleton.elim _ _)⟩
  exact ⟨fun x y => by
    obtain ⟨x', rfl⟩ := h1.2 x
    obtain ⟨y', rfl⟩ := h1.2 y
    rw [Subsingleton.elim x' y']⟩

/-- Evaluation `relSkelEval D k : H^{k+1}(Skel D (k + 1), skelSub D k; ℤ₂) → DeltaCochain D (k + 1)`
is bijective. -/
theorem relSkelEval_bijective (D : DeltaSet) (k : ℕ) :
    Function.Bijective (relSkelEval D k) := by
  set c_rad : NNReal := ((2 * (k + 2) : ℕ) : NNReal)⁻¹
  set c_exc : NNReal := ((3 * (k + 2) : ℕ) : NNReal)⁻¹
  set c' : NNReal := ((4 * (k + 2) : ℕ) : NNReal)⁻¹
  have hc_exc_pos : (0 : NNReal) < c_exc := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hc_lt_rad : c_exc < c_rad :=
    inv_strictAnti₀ (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : 2 * (k + 2) < 3 * (k + 2)))
  have hc_rad_lt : ((k + 2 : ℕ) : NNReal) * c_rad < 1 := by
    rw [← NNReal.coe_lt_coe]; dsimp only [c_rad]; push_cast
    rw [mul_inv_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 2))]; linarith
  have hc_exc_lt : ((k + 2 : ℕ) : NNReal) * c_exc < 1 := by
    rw [← NNReal.coe_lt_coe]; dsimp only [c_exc]; push_cast
    rw [mul_inv_lt_iff₀ (by positivity : (0 : ℝ) < 3 * ((k : ℝ) + 2))]; linarith
  have hc'_lt : ((k + 2 : ℕ) : NNReal) * c' < 1 := by
    rw [← NNReal.coe_lt_coe]; dsimp only [c']; push_cast
    rw [mul_inv_lt_iff₀ (by positivity : (0 : ℝ) < 4 * ((k : ℝ) + 2))]; linarith
  let U := skelOpenCollar D k c_exc
  let A := skelCollar D k c_rad
  let A_sub : Set ↑(Uᶜ : Set (Skel D (k + 1))) := {x | (x : Skel D (k + 1)) ∈ A}
  let e := skelCellHomeo D k hc_exc_pos hc_exc_lt
  have hAB : ∀ p, e p ∈ A_sub ↔ p ∈ (Set.univ : Set (DiscreteIdx (D.simplex (k + 1)))) ×ˢ simplexCollar (k + 1) c' := by
    intro p
    simp only [Set.mem_prod, Set.mem_univ, true_and]
    change skelMinCoord D k (skelLift D (k + 1) le_rfl p.1.val
      (innerSimplexHomeomorph (k + 1) c_exc hc_exc_lt p.2).1) ≤ c_rad ↔ minCoord p.2 ≤ c'
    rw [skelMinCoord_lift_top, minCoord_innerSimplexMap]
    exact collar_scale_iff k (minCoord p.2)
  have h1 := relCohomology_skelCollar_bijective D k hc_rad_lt (k + 1)
  have h2 := excision U A (closure_skelOpenCollar_subset_interior_skelCollar D k hc_lt_rad) (k + 1)
  have h3 := relCohomologyMap_homeo_bijective e hAB (k + 1)
  have h4 := relCohomologySigmaMap_bijective (I := D.simplex (k + 1)) (simplexCollar (k + 1) c') (k + 1)
  have hbdry_c' : Set.MapsTo (ContinuousMap.id (StdSimplex (k + 1))) (bdrySimplex (k + 1)) (simplexCollar (k + 1) c') :=
    fun t hb => by change minCoord t ≤ c'; rw [(minCoord_eq_zero_iff t).mpr hb]; exact zero_le c'
  have hbdry_rad : Set.MapsTo (ContinuousMap.id (StdSimplex (k + 1))) (bdrySimplex (k + 1)) (simplexCollar (k + 1) c_rad) :=
    fun t hb => by change minCoord t ≤ c_rad; rw [(minCoord_eq_zero_iff t).mpr hb]; exact zero_le c_rad
  have h5_pt := relCohomology_collar_bijective (k + 1) c' hc'_lt (k + 1)
  have h5 : Function.Bijective (fun f : D.simplex (k + 1) →
      RelSingCohomology (StdSimplex (k + 1)) (simplexCollar (k + 1) c') (k + 1) =>
      fun σ => relEvalSimplex (k + 1)
        (relCohomologyMap (ContinuousMap.id (StdSimplex (k + 1))) hbdry_c' (k + 1) (f σ))) := by
    have hcomp := (relEvalSimplex_bijective (k + 1)).comp h5_pt
    exact ⟨fun f g hfg => funext fun σ => hcomp.1 (congrFun hfg σ),
      fun g => ⟨fun σ => (hcomp.2 (g σ)).choose, funext fun σ => (hcomp.2 (g σ)).choose_spec⟩⟩
  -- Compare innerSimplexMap vs id on H^{k+1}(Δ^{k+1}, collar c_rad) → H^{k+1}(Δ^{k+1}, bdry) via GL₁(ℤ₂) = {1}
  let ι_inner : C(StdSimplex (k + 1), StdSimplex (k + 1)) :=
    (subtypeIncl (innerSimplex (k + 1) c_exc)).comp (innerSimplexHomeomorph (k + 1) c_exc hc_exc_lt : C(_, _))
  have hinner_maps : Set.MapsTo ι_inner (bdrySimplex (k + 1)) (simplexCollar (k + 1) c_rad) := by
    intro t hb
    change minCoord (innerSimplexHomeomorph (k + 1) c_exc hc_exc_lt t).1 ≤ c_rad
    rw [minCoord_innerSimplexMap, collar_scale_iff]
    exact hbdry_c' hb
  have hinner_bij : Function.Bijective
      (relCohomologyMap (A := bdrySimplex (k + 1)) (B := simplexCollar (k + 1) c_rad) ι_inner hinner_maps (k + 1)) := by
    let U₀ : Set (StdSimplex (k + 1)) := {t | minCoord t < c_exc}
    have hUA₀ : closure U₀ ⊆ interior (simplexCollar (k + 1) c_rad) := by
      have hU_sub : U₀ ⊆ simplexCollar (k + 1) c_exc := fun _ ht => show minCoord _ ≤ c_exc from le_of_lt ht
      have hC_sub : simplexCollar (k + 1) c_exc ⊆ {t | minCoord t < c_rad} :=
        fun _ ht => lt_of_le_of_lt ht hc_lt_rad
      have hO_sub : {t : StdSimplex (k + 1) | minCoord t < c_rad} ⊆ simplexCollar (k + 1) c_rad :=
        fun _ ht => show minCoord _ ≤ c_rad from le_of_lt ht
      exact (closure_minimal hU_sub (isClosed_le (continuous_minCoord (k + 1)) continuous_const)).trans
        (hC_sub.trans (interior_maximal hO_sub (isOpen_lt (continuous_minCoord (k + 1)) continuous_const)))
    have hexc₀ := excision U₀ (simplexCollar (k + 1) c_rad) hUA₀ (k + 1)
    let e₀ : StdSimplex (k + 1) ≃ₜ ↑(U₀ᶜ : Set (StdSimplex (k + 1))) :=
      (innerSimplexHomeomorph (k + 1) c_exc hc_exc_lt).trans
        { toFun := fun u => ⟨u.1, show ¬ minCoord u.1 < c_exc from not_lt.mpr u.2⟩
          invFun := fun u => ⟨u.1, show c_exc ≤ minCoord u.1 from not_lt.mp u.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := continuous_subtype_val.subtype_mk _
          continuous_invFun := continuous_subtype_val.subtype_mk _ }
    have hAB₀ : ∀ t, e₀ t ∈ ({x : ↑(U₀ᶜ : Set (StdSimplex (k + 1))) | (x : StdSimplex (k + 1)) ∈ simplexCollar (k + 1) c_rad}) ↔
        t ∈ simplexCollar (k + 1) c' := by
      intro t
      change minCoord (innerSimplexHomeomorph (k + 1) c_exc hc_exc_lt t).1 ≤ c_rad ↔ minCoord t ≤ c'
      rw [minCoord_innerSimplexMap]
      exact collar_scale_iff k (minCoord t)
    have he₀_bij := relCohomologyMap_homeo_bijective e₀ hAB₀ (k + 1)
    have hfactor : relCohomologyMap (A := bdrySimplex (k + 1)) (B := simplexCollar (k + 1) c_rad)
          ι_inner hinner_maps (k + 1) =
        (relCohomologyMap (ContinuousMap.id (StdSimplex (k + 1))) hbdry_c' (k + 1)).comp
          ((relCohomologyMap (e₀ : C(_, _)) (fun t ht => (hAB₀ t).mpr ht) (k + 1)).comp
            (relCohomologyMap (subtypeIncl (U₀ᶜ : Set (StdSimplex (k + 1)))) (fun _ hx => hx) (k + 1))) := by
      rw [← relCohomologyMap_comp, ← relCohomologyMap_comp]; congr 1
    rw [hfactor]
    exact h5_pt.comp (he₀_bij.comp hexc₀)
  have hid_bij := relCohomology_collar_bijective (k + 1) c_rad hc_rad_lt (k + 1)
  have hfin_bdry : Module.finrank (ZMod 2)
      (RelSingCohomology (StdSimplex (k + 1)) (bdrySimplex (k + 1)) (k + 1)) = 1 :=
    (relCohomology_simplex (k + 1) (k + 1)).1 rfl
  have hfin_collar : Module.finrank (ZMod 2)
      (RelSingCohomology (StdSimplex (k + 1)) (simplexCollar (k + 1) c_rad) (k + 1)) = 1 := by
    rw [(LinearEquiv.ofBijective _ hid_bij).finrank_eq, hfin_bdry]
  have hinner_eq_id :
      relCohomologyMap (A := bdrySimplex (k + 1)) (B := simplexCollar (k + 1) c_rad) ι_inner hinner_maps (k + 1) =
      relCohomologyMap (A := bdrySimplex (k + 1)) (B := simplexCollar (k + 1) c_rad)
        (ContinuousMap.id (StdSimplex (k + 1))) hbdry_rad (k + 1) :=
    eq_of_bijective_finrank_one_zmod2 hfin_collar hfin_bdry hinner_bij hid_bij
  -- Now relSkelEval D k ∘ h1 = h5 ∘ h4 ∘ h3 ∘ h2
  have hcomp_eq : ∀ x : RelSingCohomology (Skel D (k + 1)) A (k + 1),
      relSkelEval D k (relCohomologyMap (ContinuousMap.id (Skel D (k + 1)))
        (skelSub_subset_skelCollar D k c_rad) (k + 1) x) =
      fun σ => relEvalSimplex (k + 1)
        (relCohomologyMap (ContinuousMap.id (StdSimplex (k + 1))) hbdry_c' (k + 1)
          (relCohomologySigmaMap (simplexCollar (k + 1) c') (k + 1)
            (relCohomologyMap (e : C(_, _)) (fun p hp => (hAB p).mpr hp) (k + 1)
              (relCohomologyMap (subtypeIncl (Uᶜ : Set (Skel D (k + 1)))) (fun _ hx => hx) (k + 1) x)) σ)) := by
    intro x; funext σ
    change relEvalSimplex (k + 1)
        (relCohomologyMap (skelLift D (k + 1) le_rfl σ) (fun _ hb => skelLift_bdry_mem_sub D k σ hb) (k + 1)
          (relCohomologyMap (ContinuousMap.id (Skel D (k + 1))) (skelSub_subset_skelCollar D k c_rad) (k + 1) x)) =
      relEvalSimplex (k + 1)
        (relCohomologyMap (ContinuousMap.id (StdSimplex (k + 1))) hbdry_c' (k + 1)
          (relCohomologySigmaMap (simplexCollar (k + 1) c') (k + 1)
            (relCohomologyMap (e : C(_, _)) (fun p hp => (hAB p).mpr hp) (k + 1)
              (relCohomologyMap (subtypeIncl (Uᶜ : Set (Skel D (k + 1)))) (fun _ hx => hx) (k + 1) x)) σ))
    congr 1
    have hlift_collar : Set.MapsTo (skelLift D (k + 1) le_rfl σ) (simplexCollar (k + 1) c_rad) A := by
      intro t ht; change skelMinCoord D k _ ≤ c_rad; rw [skelMinCoord_lift_top]; exact ht
    have hL : relCohomologyMap (skelLift D (k + 1) le_rfl σ) (fun _ hb => skelLift_bdry_mem_sub D k σ hb) (k + 1)
        (relCohomologyMap (ContinuousMap.id (Skel D (k + 1))) (skelSub_subset_skelCollar D k c_rad) (k + 1) x) =
        relCohomologyMap (ContinuousMap.id (StdSimplex (k + 1))) hbdry_rad (k + 1)
          (relCohomologyMap (skelLift D (k + 1) le_rfl σ) hlift_collar (k + 1) x) := by
      have h1' := LinearMap.congr_fun
        (relCohomologyMap_comp (skelLift D (k + 1) le_rfl σ) (ContinuousMap.id (Skel D (k + 1)))
          (fun _ hb => skelLift_bdry_mem_sub D k σ hb) (skelSub_subset_skelCollar D k c_rad) (k + 1)) x
      have h2' := LinearMap.congr_fun
        (relCohomologyMap_comp (ContinuousMap.id (StdSimplex (k + 1))) (skelLift D (k + 1) le_rfl σ)
          hbdry_rad hlift_collar (k + 1)) x
      exact h1'.symm.trans (by convert h2' using 2)
    have hR : relCohomologyMap (ContinuousMap.id (StdSimplex (k + 1))) hbdry_c' (k + 1)
        (relCohomologySigmaMap (simplexCollar (k + 1) c') (k + 1)
          (relCohomologyMap (e : C(_, _)) (fun p hp => (hAB p).mpr hp) (k + 1)
            (relCohomologyMap (subtypeIncl (Uᶜ : Set (Skel D (k + 1)))) (fun _ hx => hx) (k + 1) x)) σ) =
        relCohomologyMap ι_inner hinner_maps (k + 1)
          (relCohomologyMap (skelLift D (k + 1) le_rfl σ) hlift_collar (k + 1) x) := by
      let f_inc : C(StdSimplex (k + 1), DiscreteIdx (D.simplex (k + 1)) × StdSimplex (k + 1)) :=
        ⟨fun t => (⟨σ⟩, t), continuous_const.prod_mk continuous_id⟩
      have hf_inc : Set.MapsTo f_inc (simplexCollar (k + 1) c')
          ((Set.univ : Set (DiscreteIdx (D.simplex (k + 1)))) ×ˢ simplexCollar (k + 1) c') :=
        fun _ ht => ⟨trivial, ht⟩
      let eMap : C(DiscreteIdx (D.simplex (k + 1)) × StdSimplex (k + 1), ↑(Uᶜ : Set (Skel D (k + 1)))) := e
      have h_e : Set.MapsTo eMap
          ((Set.univ : Set (DiscreteIdx (D.simplex (k + 1)))) ×ˢ simplexCollar (k + 1) c') A_sub :=
        fun p hp => (hAB p).mpr hp
      have h_u : Set.MapsTo (subtypeIncl (Uᶜ : Set (Skel D (k + 1)))) A_sub A := fun _ hx => hx
      have hR1 := LinearMap.congr_fun
        (relCohomologyMap_comp f_inc eMap hf_inc h_e (k + 1))
        (relCohomologyMap (subtypeIncl (Uᶜ : Set (Skel D (k + 1)))) h_u (k + 1) x)
      have hR2 := LinearMap.congr_fun
        (relCohomologyMap_comp (eMap.comp f_inc) (subtypeIncl (Uᶜ : Set (Skel D (k + 1))))
          (fun t ht => h_e (hf_inc ht)) h_u (k + 1)) x
      have hR3 := LinearMap.congr_fun
        (relCohomologyMap_comp (ContinuousMap.id (StdSimplex (k + 1)))
          ((subtypeIncl (Uᶜ : Set (Skel D (k + 1)))).comp (eMap.comp f_inc))
          hbdry_c' (fun t ht => h_u (h_e (hf_inc ht))) (k + 1)) x
      have hR4 := LinearMap.congr_fun
        (relCohomologyMap_comp ι_inner (skelLift D (k + 1) le_rfl σ)
          hinner_maps hlift_collar (k + 1)) x
      calc relCohomologyMap (ContinuousMap.id (StdSimplex (k + 1))) hbdry_c' (k + 1)
            (relCohomologyMap f_inc hf_inc (k + 1)
              (relCohomologyMap eMap h_e (k + 1)
                (relCohomologyMap (subtypeIncl (Uᶜ : Set (Skel D (k + 1)))) h_u (k + 1) x)))
          = relCohomologyMap (ContinuousMap.id (StdSimplex (k + 1))) hbdry_c' (k + 1)
              (relCohomologyMap (eMap.comp f_inc) (fun t ht => h_e (hf_inc ht)) (k + 1)
                (relCohomologyMap (subtypeIncl (Uᶜ : Set (Skel D (k + 1)))) h_u (k + 1) x)) := by
            congr 1; exact hR1.symm
        _ = relCohomologyMap (ContinuousMap.id (StdSimplex (k + 1))) hbdry_c' (k + 1)
              (relCohomologyMap ((subtypeIncl (Uᶜ : Set (Skel D (k + 1)))).comp (eMap.comp f_inc))
                (fun t ht => h_u (h_e (hf_inc ht))) (k + 1) x) := by
            congr 1; exact hR2.symm
        _ = relCohomologyMap (((subtypeIncl (Uᶜ : Set (Skel D (k + 1)))).comp (eMap.comp f_inc)).comp
              (ContinuousMap.id (StdSimplex (k + 1)))) (fun t ht => h_u (h_e (hf_inc (hbdry_c' ht)))) (k + 1) x :=
            hR3.symm
        _ = relCohomologyMap ((skelLift D (k + 1) le_rfl σ).comp ι_inner)
              (fun t ht => hlift_collar (hinner_maps ht)) (k + 1) x := by congr 2
        _ = relCohomologyMap ι_inner hinner_maps (k + 1)
              (relCohomologyMap (skelLift D (k + 1) le_rfl σ) hlift_collar (k + 1) x) := hR4
    rw [hL, hR, hinner_eq_id]
  have hRHS_bij := h5.comp (h4.comp (h3.comp h2))
  refine ⟨fun x₁ x₂ hx => ?_, fun y => ?_⟩
  · obtain ⟨a₁, rfl⟩ := h1.2 x₁
    obtain ⟨a₂, rfl⟩ := h1.2 x₂
    have ha : a₁ = a₂ := hRHS_bij.1 (by
      dsimp only [Function.comp_apply]
      exact (hcomp_eq a₁).symm.trans (hx.trans (hcomp_eq a₂)))
    rw [ha]
  · obtain ⟨a, ha⟩ := hRHS_bij.2 y
    exact ⟨relCohomologyMap (ContinuousMap.id (Skel D (k + 1)))
      (skelSub_subset_skelCollar D k c_rad) (k + 1) a, by
        rw [hcomp_eq a]
        exact ha⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique
