import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.DeltaReal
import HopfInvariantOne.Impl.Cohomology.Excision.Defs
import Mathlib.Topology.Connected.PathConnected

/-!
# Relative Singular Cohomology of Disjoint Unions

Proves that `StdSimplex q` is path-connected, hence every singular simplex into
`DiscreteIdx I × Y` has constant first coordinate. Consequently,
`RelSingCohomology (DiscreteIdx I × Y) (Set.univ ×ˢ B) q ≃ₗ[ZMod 2] (I → RelSingCohomology Y B q)`,
with the `i`-th projection equal to pullback along `y ↦ (⟨i⟩, y)`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.Cohomology.Excision (barycenter)
open scoped Classical

/-- Straight-line path in `StdSimplex q` from `x` to `y`. -/
noncomputable def stdSimplexPath {q : ℕ} (x y : StdSimplex q) : Path x y where
  toFun s :=
    ⟨fun i => Real.toNNReal (1 - (s : ℝ)) * x.1 i + Real.toNNReal (s : ℝ) * y.1 i, by
      change ∑ i : Fin (q + 1), _ = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hx : ∑ i : Fin (q + 1), x.1 i = 1 := x.2
      have hy : ∑ i : Fin (q + 1), y.1 i = 1 := y.2
      rw [hx, hy, mul_one, mul_one]
      apply NNReal.eq
      simp [Real.coe_toNNReal, sub_nonneg.mpr s.2.2, s.2.1]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h1 : Continuous (fun s : unitInterval => Real.toNNReal (1 - (s : ℝ))) :=
      continuous_real_toNNReal.comp (continuous_const.sub continuous_subtype_val)
    have h2 : Continuous (fun s : unitInterval => Real.toNNReal (s : ℝ)) :=
      continuous_real_toNNReal.comp continuous_subtype_val
    exact (h1.mul continuous_const).add (h2.mul continuous_const)
  source' := by apply Subtype.ext; funext i; apply NNReal.eq; simp
  target' := by apply Subtype.ext; funext i; apply NNReal.eq; simp

instance (q : ℕ) : PathConnectedSpace (StdSimplex q) where
  nonempty := ⟨barycenter q⟩
  joined x y := ⟨stdSimplexPath x y⟩

/-- Every continuous map from `StdSimplex q` to a discrete type `DiscreteIdx I` is constant. -/
lemma continuous_stdSimplex_discrete_const {q : ℕ} {I : Type}
    (f : C(StdSimplex q, DiscreteIdx I)) (t : StdSimplex q) :
    f t = f (barycenter q) := by
  have hpre : IsClopen (f ⁻¹' {f (barycenter q)}) :=
    (isClopen_discrete {f (barycenter q)}).preimage f.continuous
  have hne : (f ⁻¹' {f (barycenter q)}).Nonempty := ⟨barycenter q, rfl⟩
  have huniv : f ⁻¹' {f (barycenter q)} = Set.univ :=
    isClopen_iff.mp hpre |>.resolve_left hne.ne_empty
  have hmem : t ∈ f ⁻¹' {f (barycenter q)} := huniv ▸ Set.mem_univ t
  exact Set.mem_singleton_iff.mp hmem

/-- Component inclusion `Y → DiscreteIdx I × Y` at index `i`. -/
def sigmaSliceIncl {I Y : Type} [TopologicalSpace Y] (i : I) :
    C(Y, DiscreteIdx I × Y) :=
  ContinuousMap.prodMk (ContinuousMap.const Y (DiscreteIdx.mk i)) (ContinuousMap.id Y)

lemma sigmaSliceIncl_mapsTo {I Y : Type} [TopologicalSpace Y] (B : Set Y) (i : I) :
    Set.MapsTo (sigmaSliceIncl (I := I) (Y := Y) i) B (Set.univ ×ˢ B) :=
  fun _ hy => ⟨Set.mem_univ _, hy⟩

lemma singSimplex_sigma_eq_slice {I Y : Type} [TopologicalSpace Y] {q : ℕ}
    (σ : SingSimplex (DiscreteIdx I × Y) q) :
    σ = (sigmaSliceIncl (σ (barycenter q)).1.val).comp (ContinuousMap.snd.comp σ) := by
  ext t
  · exact continuous_stdSimplex_discrete_const (ContinuousMap.fst.comp σ) t
  · rfl

/-- Relative cochain isomorphism `C^q(I × Y, I × B) ≃ₗ (I → C^q(Y, B))`. -/
noncomputable def relCochainSigmaEquiv {I Y : Type} [TopologicalSpace Y] (B : Set Y) (q : ℕ) :
    RelSingCochain (DiscreteIdx I × Y) (Set.univ ×ˢ B) q ≃ₗ[ZMod 2]
      (I → RelSingCochain Y B q) where
  toFun φ i :=
    ⟨fun τ => φ.1 ((sigmaSliceIncl i).comp τ), fun τ hτ =>
      φ.2 ((sigmaSliceIncl i).comp τ) (by
        rintro _ ⟨t, rfl⟩
        exact ⟨Set.mem_univ _, hτ ⟨t, rfl⟩⟩)⟩
  invFun ψ :=
    ⟨fun σ => (ψ (σ (barycenter q)).1.val).1 (ContinuousMap.snd.comp σ), fun σ hσ =>
      (ψ (σ (barycenter q)).1.val).2 (ContinuousMap.snd.comp σ) (by
        rintro _ ⟨t, rfl⟩
        exact (hσ ⟨t, rfl⟩).2)⟩
  left_inv φ := by
    apply Subtype.ext; ext σ
    conv_rhs => rw [singSimplex_sigma_eq_slice σ]
  right_inv ψ := by
    ext i τ
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma relCochainSigmaEquiv_coboundary {I Y : Type} [TopologicalSpace Y] (B : Set Y) (q : ℕ)
    (φ : RelSingCochain (DiscreteIdx I × Y) (Set.univ ×ˢ B) q) (i : I) :
    relCochainSigmaEquiv B (q + 1) (relCoboundary (DiscreteIdx I × Y) (Set.univ ×ˢ B) q φ) i =
      relCoboundary Y B q (relCochainSigmaEquiv B q φ i) := by
  apply Subtype.ext; ext τ
  change ∑ j : Fin (q + 2), φ.1 (((sigmaSliceIncl i).comp τ).comp (faceMap j)) =
    ∑ j : Fin (q + 2), φ.1 ((sigmaSliceIncl i).comp (τ.comp (faceMap j)))
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [ContinuousMap.comp_assoc]

lemma relCochainSigmaEquiv_symm_coboundary {I Y : Type} [TopologicalSpace Y] (B : Set Y) (q : ℕ)
    (ψ : I → RelSingCochain Y B q) :
    relCoboundary (DiscreteIdx I × Y) (Set.univ ×ˢ B) q ((relCochainSigmaEquiv B q).symm ψ) =
      (relCochainSigmaEquiv B (q + 1)).symm (fun i => relCoboundary Y B q (ψ i)) := by
  apply (relCochainSigmaEquiv B (q + 1)).injective
  ext i τ
  rw [relCochainSigmaEquiv_coboundary, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Relative cohomology isomorphism for disjoint unions:
`H^q(I × Y, I × B; ℤ₂) ≃ₗ (I → H^q(Y, B; ℤ₂))`, whose `i`-th component is pullback along
`sigmaSliceIncl i`. -/
noncomputable def relCohomologySigmaMap {I Y : Type} [TopologicalSpace Y] (B : Set Y) (q : ℕ) :
    RelSingCohomology (DiscreteIdx I × Y) (Set.univ ×ˢ B) q →ₗ[ZMod 2]
      (I → RelSingCohomology Y B q) where
  toFun x i := relCohomologyMap (sigmaSliceIncl i) (sigmaSliceIncl_mapsTo B i) q x
  map_add' x y := by ext i; exact map_add _ x y
  map_smul' r x := by ext i; exact map_smul _ r x

theorem relCohomologySigmaMap_bijective {I Y : Type} [TopologicalSpace Y] (B : Set Y) (q : ℕ) :
    Function.Bijective (relCohomologySigmaMap (I := I) (Y := Y) B q) := by
  cases q with
  | zero =>
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply (relCochainSigmaEquiv B 0).injective
      ext i τ
      have hi := congrFun hxy i
      exact congrFun (congrArg Subtype.val (congrArg Subtype.val hi)) τ
    · intro f
      let c : RelSingCochain (DiscreteIdx I × Y) (Set.univ ×ˢ B) 0 :=
        (relCochainSigmaEquiv B 0).symm (fun i => (f i).1)
      have hc : relCoboundary (DiscreteIdx I × Y) (Set.univ ×ˢ B) 0 c = 0 := by
        rw [relCochainSigmaEquiv_symm_coboundary]
        have h0 : (fun i => relCoboundary Y B 0 (f i).1) = 0 := funext fun i => (f i).2
        rw [h0, map_zero]
      refine ⟨⟨c, hc⟩, ?_⟩
      ext i
      apply Subtype.ext; apply Subtype.ext
      funext τ
      change (relCochainSigmaEquiv B 0 ((relCochainSigmaEquiv B 0).symm (fun j => (f j).1)) i).1 τ =
        (f i).1.1 τ
      rw [LinearEquiv.apply_symm_apply]
  | succ q' =>
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      induction x using Submodule.Quotient.induction_on with
      | H φ =>
        have hi : ∀ i : I, ∃ ψ : RelSingCochain Y B q',
            relCoboundary Y B q' ψ = relCochainSigmaEquiv B (q' + 1) φ.1 i := by
          intro i
          have h0 : relCohomologySigmaMap B (q' + 1) (Submodule.Quotient.mk φ) i = 0 :=
            congrFun hx i
          change Submodule.Quotient.mk _ = 0 at h0
          rw [Submodule.Quotient.mk_eq_zero] at h0
          rcases h0 with ⟨ψ, hψ⟩
          exact ⟨ψ, congrArg Subtype.val hψ⟩
        let ψ_fam : I → RelSingCochain Y B q' := fun i => Classical.choose (hi i)
        change Submodule.Quotient.mk φ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨(relCochainSigmaEquiv B q').symm ψ_fam, ?_⟩
        apply Subtype.ext
        change relCoboundary (DiscreteIdx I × Y) (Set.univ ×ˢ B) q'
            ((relCochainSigmaEquiv B q').symm ψ_fam) = φ.1
        rw [relCochainSigmaEquiv_symm_coboundary]
        have hfam : (fun i => relCoboundary Y B q' (ψ_fam i)) =
            relCochainSigmaEquiv B (q' + 1) φ.1 :=
          funext fun i => Classical.choose_spec (hi i)
        rw [hfam, LinearEquiv.symm_apply_apply]
    · intro f
      have hrep : ∀ i : I, ∃ c : LinearMap.ker (relCoboundary Y B (q' + 1)),
          Submodule.Quotient.mk c = f i := fun i =>
        Submodule.Quotient.mk_surjective _ (f i)
      let c_fam : I → LinearMap.ker (relCoboundary Y B (q' + 1)) :=
        fun i => Classical.choose (hrep i)
      let c : RelSingCochain (DiscreteIdx I × Y) (Set.univ ×ˢ B) (q' + 1) :=
        (relCochainSigmaEquiv B (q' + 1)).symm (fun i => (c_fam i).1)
      have hc : relCoboundary (DiscreteIdx I × Y) (Set.univ ×ˢ B) (q' + 1) c = 0 := by
        rw [relCochainSigmaEquiv_symm_coboundary]
        have h0 : (fun i => relCoboundary Y B (q' + 1) (c_fam i).1) = 0 :=
          funext fun i => (c_fam i).2
        rw [h0, map_zero]
      refine ⟨Submodule.Quotient.mk ⟨c, hc⟩, ?_⟩
      ext i
      rw [← Classical.choose_spec (hrep i)]
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk (c_fam i)
      congr 1

/-- Linear equivalence `H^q(I × Y, I × B; ℤ₂) ≃ₗ (I → H^q(Y, B; ℤ₂))`. -/
noncomputable def relCohomologySigmaEquiv {I Y : Type} [TopologicalSpace Y] (B : Set Y) (q : ℕ) :
    RelSingCohomology (DiscreteIdx I × Y) (Set.univ ×ˢ B) q ≃ₗ[ZMod 2]
      (I → RelSingCohomology Y B q) :=
  LinearEquiv.ofBijective (relCohomologySigmaMap B q) (relCohomologySigmaMap_bijective B q)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique
