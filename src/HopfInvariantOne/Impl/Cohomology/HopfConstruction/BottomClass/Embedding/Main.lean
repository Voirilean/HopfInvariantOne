import HopfInvariantOne.Specs.BottomClassAux
import HopfInvariantOne.Specs.HopfInvariantOneGoal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Basic

/-!
# Closed Embedding of the Bottom Cell `S^n ↪ M_f`

Proves `HopfInvariantOne.Specs.BottomClassAux.BottomCellClosedEmbedding`: for every `n : ℕ`
and continuous attaching map `f : C(Sphere (2 * n - 1), Sphere n)`, the canonical bottom-cell
inclusion `mappingConeInr f : Sphere n → MappingCone f` is a closed topological embedding
(J. F. Adams, *On the non-existence of elements of Hopf invariant one*, Annals of Math. 72 (1960),
§1.1, p. 20, Theorem 1.1.1(d), CW-complex attachment `K = S^m ∪_f E^{m+n}`).

## Proof Strategy

1. Define an explicit equivalence relation `ConeEqv f` on `ClosedBall (p + 1) ⊕ Y` containing
   `MappingConeRel f`, using injectivity of `sphereToClosedBall p`.
2. Deduce via `Quot.eqvGen_exact` that two points in `MappingCone f` are equal only if they
   satisfy `ConeEqv f`. In particular, `mappingConeInr f` is injective.
3. For any closed subset `C ⊆ Y`, compute the preimage of `mappingConeInr f '' C` under
   `Quot.mk (MappingConeRel f)`:
   * on the `Y` summand it equals `C`, which is closed;
   * on the `ClosedBall (p + 1)` summand it equals `sphereToClosedBall p '' (f ⁻¹' C)`,
     which is compact (as the continuous image of a closed subset of the compact sphere
     `Sphere p`) and hence closed in the Hausdorff space `ClosedBall (p + 1)`.
   Thus `mappingConeInr f` is a closed map.
4. Every continuous, injective, closed map is a closed embedding.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Embedding

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.BottomClassAux

private lemma sphereToClosedBall_injective (p : ℕ) :
    Function.Injective (sphereToClosedBall p) := by
  intro s₁ s₂ h
  exact Subtype.ext (congrArg (fun x : ClosedBall (p + 1) => x.1) h)

private def ConeEqv {p : ℕ} {Y : Type*} [TopologicalSpace Y] (f : C(Sphere p, Y)) :
    ClosedBall (p + 1) ⊕ Y → ClosedBall (p + 1) ⊕ Y → Prop
  | Sum.inr y₁, Sum.inr y₂ => y₁ = y₂
  | Sum.inl x₁, Sum.inr y₂ => ∃ s : Sphere p, x₁ = sphereToClosedBall p s ∧ f s = y₂
  | Sum.inr y₁, Sum.inl x₂ => ∃ s : Sphere p, x₂ = sphereToClosedBall p s ∧ f s = y₁
  | Sum.inl x₁, Sum.inl x₂ =>
      x₁ = x₂ ∨
        ∃ s₁ s₂ : Sphere p,
          x₁ = sphereToClosedBall p s₁ ∧ x₂ = sphereToClosedBall p s₂ ∧ f s₁ = f s₂

private lemma coneEqv_refl {p : ℕ} {Y : Type*} [TopologicalSpace Y] (f : C(Sphere p, Y))
    (z : ClosedBall (p + 1) ⊕ Y) : ConeEqv f z z := by
  cases z with
  | inl x => exact Or.inl rfl
  | inr y => rfl

private lemma coneEqv_symm {p : ℕ} {Y : Type*} [TopologicalSpace Y] {f : C(Sphere p, Y)}
    {z₁ z₂ : ClosedBall (p + 1) ⊕ Y} (h : ConeEqv f z₁ z₂) : ConeEqv f z₂ z₁ := by
  cases z₁ with
  | inl x₁ =>
      cases z₂ with
      | inl x₂ =>
          rcases h with rfl | ⟨s₁, s₂, hx₁, hx₂, hf⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨s₂, s₁, hx₂, hx₁, hf.symm⟩
      | inr y₂ => exact h
  | inr y₁ =>
      cases z₂ with
      | inl x₂ => exact h
      | inr y₂ => exact h.symm

private lemma coneEqv_trans {p : ℕ} {Y : Type*} [TopologicalSpace Y] {f : C(Sphere p, Y)}
    {z₁ z₂ z₃ : ClosedBall (p + 1) ⊕ Y}
    (h₁₂ : ConeEqv f z₁ z₂) (h₂₃ : ConeEqv f z₂ z₃) : ConeEqv f z₁ z₃ := by
  cases z₁ with
  | inl x₁ =>
      cases z₂ with
      | inl x₂ =>
          cases z₃ with
          | inl x₃ =>
              rcases h₁₂ with rfl | ⟨s₁, s₂, hx₁, hx₂, hf₁₂⟩
              · exact h₂₃
              · rcases h₂₃ with rfl | ⟨s₂', s₃, hx₂', hx₃, hf₂₃⟩
                · exact Or.inr ⟨s₁, s₂, hx₁, hx₂, hf₁₂⟩
                · have hs : s₂ = s₂' := sphereToClosedBall_injective p (hx₂.symm.trans hx₂')
                  exact Or.inr ⟨s₁, s₃, hx₁, hx₃, hf₁₂.trans (hs ▸ hf₂₃)⟩
          | inr y₃ =>
              rcases h₁₂ with rfl | ⟨s₁, s₂, hx₁, hx₂, hf₁₂⟩
              · exact h₂₃
              · rcases h₂₃ with ⟨s₂', hx₂', hf₂₃⟩
                have hs : s₂ = s₂' := sphereToClosedBall_injective p (hx₂.symm.trans hx₂')
                exact ⟨s₁, hx₁, hf₁₂.trans (hs ▸ hf₂₃)⟩
      | inr y₂ =>
          cases z₃ with
          | inl x₃ =>
              rcases h₁₂ with ⟨s₁, hx₁, hf₁⟩
              rcases h₂₃ with ⟨s₃, hx₃, hf₃⟩
              exact Or.inr ⟨s₁, s₃, hx₁, hx₃, hf₁.trans hf₃.symm⟩
          | inr y₃ =>
              rcases h₁₂ with ⟨s₁, hx₁, hf₁⟩
              exact ⟨s₁, hx₁, hf₁.trans h₂₃⟩
  | inr y₁ =>
      cases z₂ with
      | inl x₂ =>
          cases z₃ with
          | inl x₃ =>
              rcases h₁₂ with ⟨s₁, hx₂, hf₁⟩
              rcases h₂₃ with rfl | ⟨s₂, s₃, hx₂', hx₃, hf₂₃⟩
              · exact ⟨s₁, hx₂, hf₁⟩
              · have hs : s₁ = s₂ := sphereToClosedBall_injective p (hx₂.symm.trans hx₂')
                exact ⟨s₃, hx₃, hf₂₃.symm.trans (hs ▸ hf₁)⟩
          | inr y₃ =>
              rcases h₁₂ with ⟨s₁, hx₂, hf₁⟩
              rcases h₂₃ with ⟨s₂, hx₂', hf₂⟩
              have hs : s₁ = s₂ := sphereToClosedBall_injective p (hx₂.symm.trans hx₂')
              exact hf₁.symm.trans (hs ▸ hf₂)
      | inr y₂ =>
          cases z₃ with
          | inl x₃ =>
              rcases h₂₃ with ⟨s₃, hx₃, hf₃⟩
              exact ⟨s₃, hx₃, hf₃.trans h₁₂.symm⟩
          | inr y₃ => exact h₁₂.trans h₂₃

private lemma coneEqv_of_rel {p : ℕ} {Y : Type*} [TopologicalSpace Y] {f : C(Sphere p, Y)}
    {z₁ z₂ : ClosedBall (p + 1) ⊕ Y} (h : MappingConeRel f z₁ z₂) : ConeEqv f z₁ z₂ := by
  cases h with
  | glue x => exact ⟨x, rfl, rfl⟩

private lemma coneEqv_of_quot_eq {p : ℕ} {Y : Type*} [TopologicalSpace Y] {f : C(Sphere p, Y)}
    {z₁ z₂ : ClosedBall (p + 1) ⊕ Y}
    (h : Quot.mk (MappingConeRel f) z₁ = Quot.mk (MappingConeRel f) z₂) :
    ConeEqv f z₁ z₂ := by
  have heqv : Relation.EqvGen (MappingConeRel f) z₁ z₂ := Quot.eqvGen_exact h
  clear h
  induction heqv with
  | rel _ _ hr => exact coneEqv_of_rel hr
  | refl z => exact coneEqv_refl f z
  | symm _ _ _ ih => exact coneEqv_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact coneEqv_trans ih₁ ih₂

lemma mappingConeInr_injective {p : ℕ} {Y : Type*} [TopologicalSpace Y] (f : C(Sphere p, Y)) :
    Function.Injective (mappingConeInr f) := by
  intro y₁ y₂ h
  exact coneEqv_of_quot_eq h

lemma mappingConeInr_isClosedMap {p : ℕ} {Y : Type*} [TopologicalSpace Y] (f : C(Sphere p, Y)) :
    IsClosedMap (mappingConeInr f) := by
  intro C hC
  rw [← isOpen_compl_iff]
  change IsOpen (Quot.mk (MappingConeRel f) ⁻¹' (mappingConeInr f '' C)ᶜ)
  rw [Set.preimage_compl, isOpen_compl_iff, isClosed_sum_iff]
  constructor
  · have hpre :
        Sum.inl ⁻¹' (Quot.mk (MappingConeRel f) ⁻¹' (mappingConeInr f '' C)) =
          sphereToClosedBall p '' (f ⁻¹' C) := by
      ext x
      constructor
      · rintro ⟨y, hyC, hyx⟩
        have hce : ConeEqv f (Sum.inr y) (Sum.inl x) := coneEqv_of_quot_eq hyx
        rcases hce with ⟨s, hxs, hfs⟩
        exact ⟨s, by rwa [Set.mem_preimage, hfs], hxs.symm⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨f s, hs, (Quot.sound (MappingConeRel.glue s)).symm⟩
    rw [hpre]
    haveI : CompactSpace (Sphere p) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1)
    exact ((hC.preimage f.continuous).isCompact.image (sphereToClosedBall p).continuous).isClosed
  · have hpre :
        Sum.inr ⁻¹' (Quot.mk (MappingConeRel f) ⁻¹' (mappingConeInr f '' C)) = C := by
      ext y
      constructor
      · rintro ⟨y', hy'C, hy'y⟩
        have heq : y' = y := mappingConeInr_injective f hy'y
        rwa [← heq]
      · intro hy
        exact ⟨y, hy, rfl⟩
    rw [hpre]
    exact hC

private lemma isClosedEmbedding_of_continuous_injective_isClosedMap
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X → Y} (hcont : Continuous g) (hinj : Function.Injective g) (hclosed : IsClosedMap g) :
    Topology.IsClosedEmbedding g := by
  refine ⟨⟨⟨?_⟩, hinj⟩, ?_⟩
  · refine TopologicalSpace.ext_isClosed fun s => ?_
    rw [isClosed_induced_iff]
    constructor
    · intro hs
      exact ⟨g '' s, hclosed s hs, Set.preimage_image_eq s hinj⟩
    · rintro ⟨t, ht, rfl⟩
      exact ht.preimage hcont
  · rw [← Set.image_univ]
    exact hclosed Set.univ isClosed_univ

/-- The canonical inclusion of the bottom cell `S^n ↪ M_f` is a closed embedding
(Adams 1960, §1.1, p. 20, Theorem 1.1.1(d) CW attachment). -/
theorem closedEmbedding (n : ℕ)
    (f : C(Sphere (2 * n - 1), Sphere n)) :
    BottomCellClosedEmbedding n f :=
  isClosedEmbedding_of_continuous_injective_isClosedMap
    (mappingConeInr f).continuous
    (mappingConeInr_injective f)
    (mappingConeInr_isClosedMap f)

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Embedding
