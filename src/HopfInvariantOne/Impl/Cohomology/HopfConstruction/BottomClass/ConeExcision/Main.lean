import HopfInvariantOne.Specs.BottomClassAux
import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Specs.SingularCohomology

/-!
# Excision on the Mapping Cone (`M3H2C4`)

Proves that the excision condition `closure (coneOpen n f) ⊆ interior (coneCollar n f)` holds
on the mapping cone `M_f = S^n ∪_f D^{2n}`, and deduces via `ExcisionBundle` (Eilenberg–Steenrod
ES 3; Hatcher, *Algebraic Topology*, Prop. 2.22; Adams 1960, §1.1, p. 21) that for every degree
`k : ℕ`, the relative mod 2 singular cohomology of `(MappingCone f, coneCollar n f)` is linearly
equivalent to that of the excised pair `(coneExcised n f, coneExcisedSub n f)`.

## Proof Strategy

1. Characterize equality in the quotient `MappingCone f = Quot (MappingConeRel f)` via the
   explicit equivalence relation `ConeEqv f` on `ClosedBall (p + 1) ⊕ Y` (as in
   `Impl/Cohomology/HopfConstruction/BottomClass/Embedding/Main.lean`).
2. For any subset `S ⊆ ClosedBall (coneDiskDim n)` containing the boundary sphere
   `Set.range (sphereToClosedBall (2 * n - 1))`, the lifted subset
   `liftSet n f S := (mappingConeInl f) '' S ∪ bottomSet n f` is saturated under `Quot.mk`, with
   preimage `S` on the disk summand and `Set.univ` on the base sphere summand. Hence
   `liftSet n f S` is open (resp. closed) in `MappingCone f` whenever `S` is open (resp. closed)
   in `ClosedBall (coneDiskDim n)`.
3. Choosing `diskClosedMid n = {x | 3/4 ≤ ‖x‖}` (closed) and
   `diskOpenCollar n = {x | 1/2 < ‖x‖}` (open) gives
   `closure (coneOpen n f) ⊆ liftSet n f (diskClosedMid n) ⊆ liftSet n f (diskOpenCollar n) ⊆ interior (coneCollar n f)`.
4. Apply `hEXC.excision` and wrap the resulting bijective linear map with `LinearEquiv.ofBijective`.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ConeExcision

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.BottomClassAux
open HopfInvariantOne.Specs.ConeRelAux

/-! ### Explicit equivalence relation on the mapping cone quotient -/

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
  | inl _ => exact Or.inl rfl
  | inr _ => rfl

private lemma coneEqv_symm {p : ℕ} {Y : Type*} [TopologicalSpace Y] {f : C(Sphere p, Y)}
    {z₁ z₂ : ClosedBall (p + 1) ⊕ Y} (h : ConeEqv f z₁ z₂) : ConeEqv f z₂ z₁ := by
  cases z₁ with
  | inl _ =>
      cases z₂ with
      | inl _ =>
          rcases h with rfl | ⟨s₁, s₂, hx₁, hx₂, hf⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨s₂, s₁, hx₂, hx₁, hf.symm⟩
      | inr _ => exact h
  | inr _ =>
      cases z₂ with
      | inl _ => exact h
      | inr _ => exact h.symm

private lemma coneEqv_trans {p : ℕ} {Y : Type*} [TopologicalSpace Y] {f : C(Sphere p, Y)}
    {z₁ z₂ z₃ : ClosedBall (p + 1) ⊕ Y}
    (h₁₂ : ConeEqv f z₁ z₂) (h₂₃ : ConeEqv f z₂ z₃) : ConeEqv f z₁ z₃ := by
  cases z₁ with
  | inl _ =>
      cases z₂ with
      | inl _ =>
          cases z₃ with
          | inl _ =>
              rcases h₁₂ with rfl | ⟨s₁, s₂, hx₁, hx₂, hf₁₂⟩
              · exact h₂₃
              · rcases h₂₃ with rfl | ⟨s₂', s₃, hx₂', hx₃, hf₂₃⟩
                · exact Or.inr ⟨s₁, s₂, hx₁, hx₂, hf₁₂⟩
                · have hs : s₂ = s₂' := sphereToClosedBall_injective p (hx₂.symm.trans hx₂')
                  exact Or.inr ⟨s₁, s₃, hx₁, hx₃, hf₁₂.trans (hs ▸ hf₂₃)⟩
          | inr _ =>
              rcases h₁₂ with rfl | ⟨s₁, s₂, hx₁, hx₂, hf₁₂⟩
              · exact h₂₃
              · rcases h₂₃ with ⟨s₂', hx₂', hf₂₃⟩
                have hs : s₂ = s₂' := sphereToClosedBall_injective p (hx₂.symm.trans hx₂')
                exact ⟨s₁, hx₁, hf₁₂.trans (hs ▸ hf₂₃)⟩
      | inr _ =>
          cases z₃ with
          | inl _ =>
              rcases h₁₂ with ⟨s₁, hx₁, hf₁⟩
              rcases h₂₃ with ⟨s₃, hx₃, hf₃⟩
              exact Or.inr ⟨s₁, s₃, hx₁, hx₃, hf₁.trans hf₃.symm⟩
          | inr _ =>
              rcases h₁₂ with ⟨s₁, hx₁, hf₁⟩
              exact ⟨s₁, hx₁, hf₁.trans h₂₃⟩
  | inr _ =>
      cases z₂ with
      | inl _ =>
          cases z₃ with
          | inl _ =>
              rcases h₁₂ with ⟨s₁, hx₂, hf₁⟩
              rcases h₂₃ with rfl | ⟨s₂, s₃, hx₂', hx₃, hf₂₃⟩
              · exact ⟨s₁, hx₂, hf₁⟩
              · have hs : s₁ = s₂ := sphereToClosedBall_injective p (hx₂.symm.trans hx₂')
                exact ⟨s₃, hx₃, hf₂₃.symm.trans (hs ▸ hf₁)⟩
          | inr _ =>
              rcases h₁₂ with ⟨s₁, hx₂, hf₁⟩
              rcases h₂₃ with ⟨s₂, hx₂', hf₂⟩
              have hs : s₁ = s₂ := sphereToClosedBall_injective p (hx₂.symm.trans hx₂')
              exact hf₁.symm.trans (hs ▸ hf₂)
      | inr _ =>
          cases z₃ with
          | inl _ =>
              rcases h₂₃ with ⟨s₃, hx₃, hf₃⟩
              exact ⟨s₃, hx₃, hf₃.trans h₁₂.symm⟩
          | inr _ => exact h₁₂.trans h₂₃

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

/-! ### Saturated sets in the mapping cone -/

private def liftSet (n : ℕ) (f : C(Sphere (2 * n - 1), Sphere n))
    (S : Set (ClosedBall (coneDiskDim n))) : Set (MappingCone f) :=
  (mappingConeInl f) '' S ∪ bottomSet n f

private lemma liftSet_mono (n : ℕ) (f : C(Sphere (2 * n - 1), Sphere n))
    {S₁ S₂ : Set (ClosedBall (coneDiskDim n))} (h : S₁ ⊆ S₂) :
    liftSet n f S₁ ⊆ liftSet n f S₂ :=
  Set.union_subset_union_left _ (Set.image_subset _ h)

private lemma preimage_liftSet_inl (n : ℕ) (f : C(Sphere (2 * n - 1), Sphere n))
    (S : Set (ClosedBall (coneDiskDim n)))
    (hS : ∀ s : Sphere (2 * n - 1), sphereToClosedBall (2 * n - 1) s ∈ S) :
    Sum.inl ⁻¹' (Quot.mk (MappingConeRel f) ⁻¹' liftSet n f S) = S := by
  ext x
  constructor
  · rintro (⟨x', hx'S, hx'x⟩ | ⟨y, hyx⟩)
    · have hce : ConeEqv f (Sum.inl x') (Sum.inl x) := coneEqv_of_quot_eq hx'x
      rcases hce with rfl | ⟨_, s₂, _, rfl, _⟩
      · exact hx'S
      · exact hS s₂
    · have hce : ConeEqv f (Sum.inr y) (Sum.inl x) := coneEqv_of_quot_eq hyx
      rcases hce with ⟨s, rfl, _⟩
      exact hS s
  · intro hx
    exact Or.inl ⟨x, hx, rfl⟩

private lemma preimage_liftSet_inr (n : ℕ) (f : C(Sphere (2 * n - 1), Sphere n))
    (S : Set (ClosedBall (coneDiskDim n))) :
    Sum.inr ⁻¹' (Quot.mk (MappingConeRel f) ⁻¹' liftSet n f S) = Set.univ := by
  ext y
  simp only [Set.mem_preimage, Set.mem_univ, iff_true]
  exact Or.inr ⟨y, rfl⟩

private lemma isOpen_liftSet (n : ℕ) (f : C(Sphere (2 * n - 1), Sphere n))
    (S : Set (ClosedBall (coneDiskDim n)))
    (hS_open : IsOpen S)
    (hS_sph : ∀ s : Sphere (2 * n - 1), sphereToClosedBall (2 * n - 1) s ∈ S) :
    IsOpen (liftSet n f S) := by
  change IsOpen (Quot.mk (MappingConeRel f) ⁻¹' liftSet n f S)
  rw [isOpen_sum_iff, preimage_liftSet_inl n f S hS_sph, preimage_liftSet_inr n f S]
  exact ⟨hS_open, isOpen_univ⟩

private lemma isClosed_liftSet (n : ℕ) (f : C(Sphere (2 * n - 1), Sphere n))
    (S : Set (ClosedBall (coneDiskDim n)))
    (hS_closed : IsClosed S)
    (hS_sph : ∀ s : Sphere (2 * n - 1), sphereToClosedBall (2 * n - 1) s ∈ S) :
    IsClosed (liftSet n f S) := by
  rw [← isOpen_compl_iff]
  change IsOpen (Quot.mk (MappingConeRel f) ⁻¹' (liftSet n f S)ᶜ)
  rw [Set.preimage_compl, isOpen_compl_iff, isClosed_sum_iff,
    preimage_liftSet_inl n f S hS_sph, preimage_liftSet_inr n f S]
  exact ⟨hS_closed, isClosed_univ⟩

/-! ### Excision condition and relative cohomology equivalence -/

private lemma norm_sphereToClosedBall (n : ℕ) (s : Sphere (2 * n - 1)) :
    ‖((sphereToClosedBall (2 * n - 1) s : ClosedBall (coneDiskDim n)) :
      EuclideanSpace ℝ (Fin (coneDiskDim n)))‖ = 1 := by
  have hs := s.2
  rw [Metric.mem_sphere, dist_zero_right] at hs
  exact hs

private def diskClosedMid (n : ℕ) : Set (ClosedBall (coneDiskDim n)) :=
  {x | (3 / 4 : ℝ) ≤ ‖(x : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖}

private def diskOpenCollar (n : ℕ) : Set (ClosedBall (coneDiskDim n)) :=
  {x | (1 / 2 : ℝ) < ‖(x : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖}

private lemma isClosed_diskClosedMid (n : ℕ) : IsClosed (diskClosedMid n) :=
  isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)

private lemma isOpen_diskOpenCollar (n : ℕ) : IsOpen (diskOpenCollar n) :=
  isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)

/-- The excisable open subset `coneOpen n f` of the mapping cone satisfies the Eilenberg–Steenrod
excision hypothesis `closure (coneOpen n f) ⊆ interior (coneCollar n f)`. -/
theorem closure_coneOpen_subset_interior_coneCollar
    (n : ℕ) (f : C(Sphere (2 * n - 1), Sphere n)) :
    closure (coneOpen n f) ⊆ interior (coneCollar n f) := by
  have hF_closed : IsClosed (liftSet n f (diskClosedMid n)) :=
    isClosed_liftSet n f (diskClosedMid n) (isClosed_diskClosedMid n) fun s => by
      change (3 / 4 : ℝ) ≤ _
      rw [norm_sphereToClosedBall]
      norm_num
  have hV_open : IsOpen (liftSet n f (diskOpenCollar n)) :=
    isOpen_liftSet n f (diskOpenCollar n) (isOpen_diskOpenCollar n) fun s => by
      change (1 / 2 : ℝ) < _
      rw [norm_sphereToClosedBall]
      norm_num
  have h1 : coneOpen n f ⊆ liftSet n f (diskClosedMid n) :=
    liftSet_mono n f fun x hx => by
      change (3 / 4 : ℝ) ≤ ‖(x : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖
      exact le_of_lt hx
  have h2 : liftSet n f (diskClosedMid n) ⊆ liftSet n f (diskOpenCollar n) :=
    liftSet_mono n f fun x hx => by
      change (1 / 2 : ℝ) < ‖(x : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖
      exact lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 3 / 4) hx
  have h3 : liftSet n f (diskOpenCollar n) ⊆ coneCollar n f :=
    liftSet_mono n f fun x hx => by
      change (1 / 2 : ℝ) ≤ ‖(x : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖
      exact le_of_lt hx
  exact (closure_minimal h1 hF_closed).trans (h2.trans (interior_maximal h3 hV_open))

/-- By excision (Eilenberg–Steenrod ES 3), excising `coneOpen n f` from the pair
`(MappingCone f, coneCollar n f)` induces a linear equivalence on mod 2 singular cohomology
in every degree `k : ℕ`. -/
theorem coneExcisionEquiv
    (hEXC : ExcisionBundle)
    (n : ℕ) (f : C(Sphere (2 * n - 1), Sphere n)) (k : ℕ) :
    Nonempty (RelSingCohomology (MappingCone f) (coneCollar n f) k ≃ₗ[ZMod 2]
      RelSingCohomology (coneExcised n f) (coneExcisedSub n f) k) :=
  ⟨LinearEquiv.ofBijective _
    (hEXC.excision (coneOpen n f) (coneCollar n f)
      (closure_coneOpen_subset_interior_coneCollar n f) k)⟩

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ConeExcision
