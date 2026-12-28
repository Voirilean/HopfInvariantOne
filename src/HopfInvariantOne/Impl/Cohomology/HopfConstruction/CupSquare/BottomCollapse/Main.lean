import HopfInvariantOne.Specs.HopfCupSquareAux
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Bottom-Cell Collapse Isomorphism on `H^{2n}(M_f; ℤ₂)` (Card `M3H3A`)

For `n ≥ 2` and any continuous attaching map `f : S^{2n-1} → S^n`, the canonical
inclusion `mappingConeInr f : S^n → MappingCone f` is a closed embedding onto
`bottomCell f`, so `bottomCell f ≃ₜ S^n`. From `SphereCohomologyBundle` we obtain
`H^{2n}(bottomCell f; ℤ₂) = 0` and `H^{2n-1}(bottomCell f; ℤ₂) = 0`, and the long
exact sequence of the pair `(MappingCone f, bottomCell f)` (`PairExactnessBundle`)
immediately implies that `relToAbsMap (MappingCone f) (bottomCell f) (n + n)` is
bijective.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.BottomCollapse

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.HopfCupSquareAux

/-! ### Functoriality of `cohomologyMap` and homeomorphism invariance -/

private lemma cohomologyMap_id {X : Type*} [TopologicalSpace X] (k : ℕ)
    (x : SingCohomology X k) :
    cohomologyMap (ContinuousMap.id X) k x = x := by
  cases k with
  | zero =>
      apply Subtype.ext; ext σ; rfl
  | succ k =>
      induction x using Submodule.Quotient.induction_on with
      | _ φ =>
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
          congr 1

private lemma cohomologyMap_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (k : ℕ) (x : SingCohomology Z k) :
    cohomologyMap (g.comp f) k x = cohomologyMap f k (cohomologyMap g k x) := by
  cases k with
  | zero =>
      apply Subtype.ext; ext σ; rfl
  | succ k =>
      induction x using Submodule.Quotient.induction_on with
      | _ φ =>
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
          congr 1

private lemma subsingleton_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (k : ℕ) [Subsingleton (SingCohomology X k)] :
    Subsingleton (SingCohomology Y k) := by
  refine ⟨fun a b => ?_⟩
  have ha : cohomologyMap (e : C(X, Y)) k a = cohomologyMap (e : C(X, Y)) k b :=
    Subsingleton.elim _ _
  have h1 := congrArg (cohomologyMap (e.symm : C(Y, X)) k) ha
  rw [← cohomologyMap_comp, ← cohomologyMap_comp] at h1
  have hcomp : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y := by
    ext y; exact e.apply_symm_apply y
  rw [hcomp, cohomologyMap_id, cohomologyMap_id] at h1
  exact h1

/-! ### Identifying `bottomCell f` with `Sphere n` via closed embedding -/

private def coneEquivRel {p : ℕ} {Y : Type*} [TopologicalSpace Y] (f : C(Sphere p, Y)) :
    ClosedBall (p + 1) ⊕ Y → ClosedBall (p + 1) ⊕ Y → Prop
  | Sum.inr y₁, Sum.inr y₂ => y₁ = y₂
  | Sum.inl x, Sum.inr y => ∃ s : Sphere p, sphereToClosedBall p s = x ∧ f s = y
  | Sum.inr y, Sum.inl x => ∃ s : Sphere p, sphereToClosedBall p s = x ∧ f s = y
  | Sum.inl x₁, Sum.inl x₂ =>
      x₁ = x₂ ∨ ∃ s₁ s₂ : Sphere p,
        sphereToClosedBall p s₁ = x₁ ∧ sphereToClosedBall p s₂ = x₂ ∧ f s₁ = f s₂

private lemma sphereToClosedBall_injective (p : ℕ) :
    Function.Injective (sphereToClosedBall p) := by
  intro s₁ s₂ h
  exact Subtype.ext (congrArg (fun x : ClosedBall (p + 1) => x.1) h)

private lemma coneEquivRel_equivalence {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) : Equivalence (coneEquivRel f) where
  refl a := by
    cases a with
    | inl x => exact Or.inl rfl
    | inr y => rfl
  symm := by
    intro a b h
    cases a <;> cases b
    · rcases h with rfl | ⟨s₁, s₂, h₁, h₂, hf⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨s₂, s₁, h₂, h₁, hf.symm⟩
    · exact h
    · exact h
    · exact h.symm
  trans := by
    intro a b c hab hbc
    cases a <;> cases b <;> cases c
    · rcases hab with rfl | ⟨s₁, s₂, h₁, h₂, hf₁₂⟩
      · exact hbc
      · rcases hbc with rfl | ⟨s₂', s₃, h₂', h₃, hf₂₃⟩
        · exact Or.inr ⟨s₁, s₂, h₁, h₂, hf₁₂⟩
        · have hs : s₂ = s₂' := sphereToClosedBall_injective p (h₂.trans h₂'.symm)
          exact Or.inr ⟨s₁, s₃, h₁, h₃, hf₁₂.trans (hs ▸ hf₂₃)⟩
    · rcases hab with rfl | ⟨s₁, s₂, h₁, h₂, hf₁₂⟩
      · exact hbc
      · rcases hbc with ⟨s₂', h₂', hf₂'⟩
        have hs : s₂ = s₂' := sphereToClosedBall_injective p (h₂.trans h₂'.symm)
        exact ⟨s₁, h₁, hf₁₂.trans (hs ▸ hf₂')⟩
    · rcases hab with ⟨s₁, h₁, hf₁⟩
      rcases hbc with ⟨s₂, h₂, hf₂⟩
      exact Or.inr ⟨s₁, s₂, h₁, h₂, hf₁.trans hf₂.symm⟩
    · rcases hab with ⟨s₁, h₁, hf₁⟩
      rw [← hbc]
      exact ⟨s₁, h₁, hf₁⟩
    · rcases hab with ⟨s₁, h₁, hf₁⟩
      rcases hbc with rfl | ⟨s₁', s₂, h₁', h₂, hf₁₂⟩
      · exact ⟨s₁, h₁, hf₁⟩
      · have hs : s₁ = s₁' := sphereToClosedBall_injective p (h₁.trans h₁'.symm)
        exact ⟨s₂, h₂, (hf₁.symm.trans (hs ▸ hf₁₂)).symm⟩
    · rcases hab with ⟨s₁, h₁, hf₁⟩
      rcases hbc with ⟨s₂, h₂, hf₂⟩
      have hs : s₁ = s₂ := sphereToClosedBall_injective p (h₁.trans h₂.symm)
      exact hf₁.symm.trans (hs ▸ hf₂)
    · rw [hab]; exact hbc
    · exact hab.trans hbc

private lemma quot_mk_eq_iff_coneEquivRel {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) (a b : ClosedBall (p + 1) ⊕ Y) :
    Quot.mk (MappingConeRel f) a = Quot.mk (MappingConeRel f) b ↔ coneEquivRel f a b := by
  constructor
  · intro h
    let S : Setoid (ClosedBall (p + 1) ⊕ Y) := ⟨coneEquivRel f, coneEquivRel_equivalence f⟩
    let q : MappingCone f → Quotient S := Quot.lift (Quotient.mk S) (by
      intro x y hrel
      cases hrel with
      | glue s => exact Quotient.sound ⟨s, rfl, rfl⟩)
    have hq : Quotient.mk S a = Quotient.mk S b := congrArg q h
    exact Quotient.exact hq
  · intro h
    cases a <;> cases b
    · rcases h with rfl | ⟨s₁, s₂, h₁, h₂, hf⟩
      · rfl
      · rw [← h₁, ← h₂]
        exact (Quot.sound (MappingConeRel.glue s₁)).trans
          (hf ▸ (Quot.sound (MappingConeRel.glue s₂)).symm)
    · rcases h with ⟨s, hs, hf⟩
      rw [← hs, ← hf]
      exact Quot.sound (MappingConeRel.glue s)
    · rcases h with ⟨s, hs, hf⟩
      rw [← hs, ← hf]
      exact (Quot.sound (MappingConeRel.glue s)).symm
    · rw [h]

private lemma mappingConeInr_injective {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) : Function.Injective (mappingConeInr f) := by
  intro y₁ y₂ h
  exact (quot_mk_eq_iff_coneEquivRel f (Sum.inr y₁) (Sum.inr y₂)).mp h

private lemma isClosed_image_mappingConeInr {p : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : C(Sphere p, Y)) {K : Set Y} (hK : IsClosed K) :
    IsClosed (mappingConeInr f '' K) := by
  rw [← isOpen_compl_iff]
  change IsOpen (Quot.mk (MappingConeRel f) ⁻¹' (mappingConeInr f '' K)ᶜ)
  rw [Set.preimage_compl, isOpen_compl_iff]
  rw [isClosed_sum_iff]
  constructor
  · have hpre : Sum.inl ⁻¹' (Quot.mk (MappingConeRel f) ⁻¹' (mappingConeInr f '' K)) =
        (sphereToClosedBall p) '' (f ⁻¹' K) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, mappingConeInr, ContinuousMap.coe_mk]
      constructor
      · rintro ⟨y, hyK, hyx⟩
        have hrel := (quot_mk_eq_iff_coneEquivRel f (Sum.inr y) (Sum.inl x)).mp hyx
        rcases hrel with ⟨s, hs, hfs⟩
        exact ⟨s, hfs.symm ▸ hyK, hs⟩
      · rintro ⟨s, hsK, rfl⟩
        exact ⟨f s, hsK, (Quot.sound (MappingConeRel.glue s)).symm⟩
    rw [hpre]
    have hcomp : CompactSpace (Sphere p) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1)
    have hKpre : IsCompact (f ⁻¹' K) := (hK.preimage f.continuous).isCompact
    exact (hKpre.image (sphereToClosedBall p).continuous).isClosed
  · have hpre : Sum.inr ⁻¹' (Quot.mk (MappingConeRel f) ⁻¹' (mappingConeInr f '' K)) = K := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨y', hy', h⟩
        have hyy' : y' = y := mappingConeInr_injective f h
        exact hyy' ▸ hy'
      · intro hy
        exact ⟨y, hy, rfl⟩
    rw [hpre]
    exact hK

private noncomputable def bottomCellHomeomorph {n : ℕ}
    (f : C(Sphere (2 * n - 1), Sphere n)) :
    Sphere n ≃ₜ bottomCell f := by
  let e : Sphere n ≃ bottomCell f :=
    Equiv.ofBijective (fun y => ⟨mappingConeInr f y, ⟨y, rfl⟩⟩)
      ⟨fun y₁ y₂ h => mappingConeInr_injective f (congrArg Subtype.val h),
       fun ⟨_, y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩
  refine
    { toEquiv := e
      continuous_toFun := (mappingConeInr f).continuous.subtype_mk _
      continuous_invFun := ?_ }
  rw [continuous_iff_isClosed]
  intro K hK
  have hpre : e.symm ⁻¹' K = Subtype.val ⁻¹' (mappingConeInr f '' K) := by
    ext ⟨z, y, rfl⟩
    simp only [Set.mem_preimage, Set.mem_image]
    have hsymm : e.symm ⟨mappingConeInr f y, ⟨y, rfl⟩⟩ = y := e.symm_apply_apply y
    rw [hsymm]
    constructor
    · intro hy; exact ⟨y, hy, rfl⟩
    · rintro ⟨y', hy', h⟩
      exact (mappingConeInr_injective f h) ▸ hy'
  change IsClosed (e.symm ⁻¹' K)
  rw [hpre]
  exact (isClosed_image_mappingConeInr f hK).preimage continuous_subtype_val

/-! ### Main theorem (`BottomCollapseBundle`) -/

private lemma bijective_relToAbs_of_subsingleton {X : Type} [TopologicalSpace X]
    (A : Set X) (k : ℕ) (hLES : PairExactnessBundle)
    [Subsingleton (SingCohomology A k)] [Subsingleton (SingCohomology A (k + 1))] :
    Function.Bijective (relToAbsMap X A (k + 1)) := by
  rcases hLES.long_exact_sequence_pair with ⟨δ, hδ⟩
  have hpair := hδ X A
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [← (hpair.2 k).2.2] at hx
    rcases hx with ⟨a, rfl⟩
    rw [Subsingleton.elim a 0, map_zero]
  · rw [← LinearMap.range_eq_top, Submodule.eq_top_iff']
    intro y
    rw [(hpair.2 (k + 1)).1, LinearMap.mem_ker]
    exact Subsingleton.elim _ 0

/-- Main deliverable for `M3H3A`: collapsing the bottom cell induces an isomorphism
on `H^{2n}(M_f; ℤ₂)` for every `n ≥ 2` and `f : S^{2n-1} → S^n`. -/
theorem bundle : BottomCollapseBundle where
  bijective_relToAbs _hHI hLES _hEXC hSPH _hCELL n hn f := by
    have hsucc : (n + n - 1) + 1 = n + n := by omega
    have htop_sph : Subsingleton (SingCohomology (Sphere n) ((n + n - 1) + 1)) :=
      (hSPH.sphere n (by omega) ((n + n - 1) + 1)).2 (by omega) (by omega)
    have hprev_sph : Subsingleton (SingCohomology (Sphere n) (n + n - 1)) :=
      (hSPH.sphere n (by omega) (n + n - 1)).2 (by omega) (by omega)
    let e := bottomCellHomeomorph f
    haveI : Subsingleton (SingCohomology (bottomCell f) ((n + n - 1) + 1)) :=
      @subsingleton_of_homeomorph _ _ _ _ e ((n + n - 1) + 1) htop_sph
    haveI : Subsingleton (SingCohomology (bottomCell f) (n + n - 1)) :=
      @subsingleton_of_homeomorph _ _ _ _ e (n + n - 1) hprev_sph
    rw [← hsucc]
    exact bijective_relToAbs_of_subsingleton (bottomCell f) (n + n - 1) hLES

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.BottomCollapse
