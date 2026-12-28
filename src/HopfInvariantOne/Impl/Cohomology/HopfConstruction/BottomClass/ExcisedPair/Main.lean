import HopfInvariantOne.Specs.BottomClassAux
import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Specs.SingularCohomology
import Mathlib.Topology.Homeomorph

/-!
# Excised Pair Identification for the Mapping Cone (`M3H2C5`)

Proves `excisedPairEquiv`: for every `n : ℕ`, continuous attaching map
`f : C(Sphere (2 * n - 1), Sphere n)`, and degree `k : ℕ`, the relative mod 2 singular
cohomology of the excised mapping-cone pair `(coneExcised n f, coneExcisedSub n f)` is
linearly equivalent to that of the disk collar pair `(ClosedBall (coneDiskDim n), diskCollar n)`
(Adams 1960, §1.1, p. 21; Eilenberg–Steenrod [15]; Hatcher, *Algebraic Topology*, Prop. 2.22).

## Proof Outline

1. Characterize equality in `MappingCone f` via the explicit equivalence relation `ConeEqv f`
   and `Quot.eqvGen_exact`. Points `x` with `‖x‖ ≤ 3/4` (i.e., `x ∈ (diskOpen n)ᶜ`) have norm
   strictly less than `1` and are therefore never identified with any other disk point or any
   point of the bottom cell `S^n`.
2. Show that the restriction of `mappingConeInl f` to `diskExcised n = ↥((diskOpen n)ᶜ)`
   yields a continuous, bijective, closed map — hence a homeomorphism
   `diskExcised n ≃ₜ coneExcised n f` — mapping `diskExcisedSub n` onto `coneExcisedSub n f`.
3. By functoriality of `relCohomologyMap`, this pair homeomorphism induces a `ℤ₂`-linear
   equivalence `H^k(coneExcised n f, coneExcisedSub n f) ≃ₗ H^k(diskExcised n, diskExcisedSub n)`.
4. Verify `closure (diskOpen n) ⊆ interior (diskCollar n)` in `ClosedBall (coneDiskDim n)` and
   apply `hEXC.excision` to obtain
   `H^k(diskExcised n, diskExcisedSub n) ≃ₗ H^k(ClosedBall (coneDiskDim n), diskCollar n)`.
5. Compose the two linear equivalences.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ExcisedPair

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.BottomClassAux
open HopfInvariantOne.Specs.ConeRelAux

/-! ### Explicit Quotient Equivalence Relation on `MappingCone f` -/

private lemma sphereToClosedBall_injective (p : ℕ) :
    Function.Injective (sphereToClosedBall p) := by
  intro s₁ s₂ h
  exact Subtype.ext (congrArg (fun x : ClosedBall (p + 1) => x.1) h)

private lemma norm_sphereToClosedBall {p : ℕ} (s : Sphere p) :
    ‖(sphereToClosedBall p s : EuclideanSpace ℝ (Fin (p + 1)))‖ = 1 := by
  have hs := s.2
  rw [Metric.mem_sphere, dist_zero_right] at hs
  exact hs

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
  | inl x₁ =>
      cases z₂ with
      | inl x₂ =>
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

/-! ### Non-Gluing of Interior Disk Points (`‖x‖ ≤ 3/4`) -/

private lemma ne_sphereToClosedBall_of_mem_compl_diskOpen {n : ℕ}
    {x : ClosedBall (coneDiskDim n)} (hx : x ∈ (diskOpen n)ᶜ)
    (s : Sphere (2 * n - 1)) : x ≠ sphereToClosedBall (2 * n - 1) s := by
  intro h
  have hle : ‖(x : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖ ≤ 3 / 4 := not_lt.mp hx
  have h1 : ‖(x : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖ = 1 := by
    rw [h]
    exact norm_sphereToClosedBall s
  linarith

private lemma mappingConeInl_eq_inl_of_mem_compl_diskOpen {n : ℕ}
    {f : C(Sphere (2 * n - 1), Sphere n)}
    {x x' : ClosedBall (coneDiskDim n)} (hx : x ∈ (diskOpen n)ᶜ)
    (h : mappingConeInl f x' = mappingConeInl f x) : x' = x := by
  have hce := coneEqv_of_quot_eq h
  rcases hce with rfl | ⟨_, s₂, _, hx₂, _⟩
  · rfl
  · exact absurd hx₂ (ne_sphereToClosedBall_of_mem_compl_diskOpen hx s₂)

private lemma mappingConeInl_ne_inr_of_mem_compl_diskOpen {n : ℕ}
    {f : C(Sphere (2 * n - 1), Sphere n)}
    {x : ClosedBall (coneDiskDim n)} (hx : x ∈ (diskOpen n)ᶜ)
    {y : Sphere n} : mappingConeInr f y ≠ mappingConeInl f x := by
  intro h
  have hce := coneEqv_of_quot_eq h
  rcases hce with ⟨s, hxs, _⟩
  exact ne_sphereToClosedBall_of_mem_compl_diskOpen hx s hxs

private lemma mappingConeInl_mem_compl_coneOpen {n : ℕ}
    {f : C(Sphere (2 * n - 1), Sphere n)}
    {x : ClosedBall (coneDiskDim n)} (hx : x ∈ (diskOpen n)ᶜ) :
    mappingConeInl f x ∈ (coneOpen n f)ᶜ := by
  rintro (⟨x', hx', hxx'⟩ | ⟨y, hyx⟩)
  · have heq : x' = x := mappingConeInl_eq_inl_of_mem_compl_diskOpen hx hxx'
    exact hx (heq ▸ hx')
  · exact mappingConeInl_ne_inr_of_mem_compl_diskOpen hx hyx

private lemma isClosed_mappingConeInl_image_of_subset {n : ℕ}
    {f : C(Sphere (2 * n - 1), Sphere n)}
    {C : Set (ClosedBall (coneDiskDim n))} (hC : IsClosed C) (hsub : C ⊆ (diskOpen n)ᶜ) :
    IsClosed (mappingConeInl f '' C) := by
  rw [← isOpen_compl_iff]
  change IsOpen (Quot.mk (MappingConeRel f) ⁻¹' (mappingConeInl f '' C)ᶜ)
  rw [Set.preimage_compl, isOpen_compl_iff, isClosed_sum_iff]
  constructor
  · have hpre :
        Sum.inl ⁻¹' (Quot.mk (MappingConeRel f) ⁻¹' (mappingConeInl f '' C)) = C := by
      ext x
      constructor
      · rintro ⟨x', hx'C, hxx'⟩
        have heq : x = x' :=
          mappingConeInl_eq_inl_of_mem_compl_diskOpen (hsub hx'C) hxx'.symm
        exact heq ▸ hx'C
      · intro hx
        exact ⟨x, hx, rfl⟩
    rw [hpre]
    exact hC
  · have hpre :
        Sum.inr ⁻¹' (Quot.mk (MappingConeRel f) ⁻¹' (mappingConeInl f '' C)) = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x', hx'C, hxy⟩
      exact mappingConeInl_ne_inr_of_mem_compl_diskOpen (hsub hx'C) hxy.symm
    rw [hpre]
    exact isClosed_empty

/-! ### Homeomorphism of Excised Pairs `(diskExcised n, diskExcisedSub n) ≃ₜ (coneExcised n f, coneExcisedSub n f)` -/

private noncomputable def excisedHomeo (n : ℕ)
    (f : C(Sphere (2 * n - 1), Sphere n)) :
    diskExcised n ≃ₜ coneExcised n f := by
  let toFun : diskExcised n → coneExcised n f :=
    fun x => ⟨mappingConeInl f x.1, mappingConeInl_mem_compl_coneOpen x.2⟩
  have hcont : Continuous toFun :=
    ((mappingConeInl f).continuous.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective toFun := by
    intro x₁ x₂ h
    have h1 : mappingConeInl f x₁.1 = mappingConeInl f x₂.1 := congrArg Subtype.val h
    exact Subtype.ext (mappingConeInl_eq_inl_of_mem_compl_diskOpen x₂.2 h1)
  have hsurj : Function.Surjective toFun := by
    rintro ⟨q, hq⟩
    obtain ⟨z, rfl⟩ := Quot.exists_rep q
    cases z with
    | inl x =>
        have hx : x ∈ (diskOpen n)ᶜ := fun hxopen => hq (Or.inl ⟨x, hxopen, rfl⟩)
        exact ⟨⟨x, hx⟩, rfl⟩
    | inr y =>
        exact absurd (Or.inr ⟨y, rfl⟩) hq
  have hclosed_compl : IsClosed ((diskOpen n)ᶜ : Set (ClosedBall (coneDiskDim n))) := by
    have hopen : IsOpen (diskOpen n) :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
    exact hopen.isClosed_compl
  have hclosed_map : IsClosedMap toFun := by
    intro s hs
    have hs' : IsClosed ((Subtype.val : diskExcised n → ClosedBall (coneDiskDim n)) '' s) :=
      hclosed_compl.isClosedMap_subtype_val s hs
    have hsub :
        ((Subtype.val : diskExcised n → ClosedBall (coneDiskDim n)) '' s) ⊆ (diskOpen n)ᶜ := by
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    have himg : IsClosed (mappingConeInl f '' ((Subtype.val : diskExcised n → _) '' s)) :=
      isClosed_mappingConeInl_image_of_subset hs' hsub
    have heq : toFun '' s =
        (Subtype.val : coneExcised n f → MappingCone f) ⁻¹'
          (mappingConeInl f '' ((Subtype.val : diskExcised n → _) '' s)) := by
      ext ⟨q, hq⟩
      constructor
      · rintro ⟨x, hxs, hx⟩
        exact ⟨x.1, ⟨x, hxs, rfl⟩, congrArg Subtype.val hx⟩
      · rintro ⟨_, ⟨x, hxs, rfl⟩, hxq⟩
        exact ⟨x, hxs, Subtype.ext hxq⟩
    rw [heq]
    exact himg.preimage continuous_subtype_val
  let e := Equiv.ofBijective toFun ⟨hinj, hsurj⟩
  exact
    { toEquiv := e
      continuous_toFun := hcont
      continuous_invFun := by
        rw [continuous_iff_isClosed]
        intro s hs
        have hpre : e.invFun ⁻¹' s = toFun '' s := by
          ext y
          constructor
          · intro hy
            exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
          · rintro ⟨x, hxs, rfl⟩
            change e.symm (e x) ∈ s
            rwa [e.symm_apply_apply]
        rw [hpre]
        exact hclosed_map s hs }

private lemma excisedHomeo_apply_val (n : ℕ)
    (f : C(Sphere (2 * n - 1), Sphere n)) (x : diskExcised n) :
    ((excisedHomeo n f x : coneExcised n f) : MappingCone f) = mappingConeInl f x.1 := rfl

private lemma excisedHomeo_mapsTo (n : ℕ)
    (f : C(Sphere (2 * n - 1), Sphere n)) :
    Set.MapsTo (excisedHomeo n f) (diskExcisedSub n) (coneExcisedSub n f) := by
  intro x hx
  change ((excisedHomeo n f x : coneExcised n f) : MappingCone f) ∈ coneCollar n f
  rw [excisedHomeo_apply_val]
  exact Or.inl ⟨x.1, hx, rfl⟩

private lemma excisedHomeo_symm_mapsTo (n : ℕ)
    (f : C(Sphere (2 * n - 1), Sphere n)) :
    Set.MapsTo (excisedHomeo n f).symm (coneExcisedSub n f) (diskExcisedSub n) := by
  intro y hy
  set x : diskExcised n := (excisedHomeo n f).symm y
  have hxy : mappingConeInl f x.1 = y.1 := by
    have h := congrArg (Subtype.val : coneExcised n f → MappingCone f)
      ((excisedHomeo n f).apply_symm_apply y)
    rwa [excisedHomeo_apply_val] at h
  have hycollar : mappingConeInl f x.1 ∈ coneCollar n f := by
    rw [hxy]
    exact hy
  rcases hycollar with ⟨x', hx'collar, hxx'⟩ | ⟨z, hzx⟩
  · have heq : x' = x.1 := mappingConeInl_eq_inl_of_mem_compl_diskOpen x.2 hxx'
    change x.1 ∈ diskCollar n
    exact heq ▸ hx'collar
  · exact absurd hzx (mappingConeInl_ne_inr_of_mem_compl_diskOpen x.2)

/-! ### Functoriality of `relCohomologyMap` -/

private lemma relCohomologyMap_id {X : Type} [TopologicalSpace X] (A : Set X) (k : ℕ) :
    relCohomologyMap (A := A) (B := A) (ContinuousMap.id X) (fun _ hx => hx) k = LinearMap.id := by
  cases k with
  | zero =>
      apply LinearMap.ext
      intro φ
      apply Subtype.ext
      apply Subtype.ext
      ext σ
      rfl
  | succ k =>
      apply LinearMap.ext
      intro x
      induction x using Submodule.Quotient.induction_on with
      | _ φ => rfl

private lemma relCohomologyMap_comp {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z}
    (g : C(Y, Z)) (hg : Set.MapsTo g B C)
    (f : C(X, Y)) (hf : Set.MapsTo f A B) (k : ℕ) :
    relCohomologyMap (g.comp f) (hg.comp hf) k =
      (relCohomologyMap f hf k).comp (relCohomologyMap g hg k) := by
  cases k with
  | zero =>
      apply LinearMap.ext
      intro φ
      apply Subtype.ext
      apply Subtype.ext
      ext σ
      rfl
  | succ k =>
      apply LinearMap.ext
      intro x
      induction x using Submodule.Quotient.induction_on with
      | _ φ => rfl

private lemma relCohomologyMap_eq_id {X : Type} [TopologicalSpace X] {A : Set X}
    {g : C(X, X)} (hg : Set.MapsTo g A A) (hid : g = ContinuousMap.id X) (k : ℕ) :
    relCohomologyMap g hg k = LinearMap.id := by
  subst hid
  exact relCohomologyMap_id A k

private noncomputable def relCohomologyEquivOfHomeo {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (e : X ≃ₜ Y) (hAB : Set.MapsTo e A B) (hBA : Set.MapsTo e.symm B A) (k : ℕ) :
    RelSingCohomology Y B k ≃ₗ[ZMod 2] RelSingCohomology X A k :=
  LinearEquiv.ofLinear
    (relCohomologyMap (e : C(X, Y)) hAB k)
    (relCohomologyMap (e.symm : C(Y, X)) hBA k)
    (by
      rw [← relCohomologyMap_comp]
      exact relCohomologyMap_eq_id _ (by ext x; exact e.symm_apply_apply x) k)
    (by
      rw [← relCohomologyMap_comp]
      exact relCohomologyMap_eq_id _ (by ext y; exact e.apply_symm_apply y) k)

/-! ### Disk-Side Excision and Main Equivalence (`M3H2C5`) -/

private lemma closure_diskOpen_subset_interior_diskCollar (n : ℕ) :
    closure (diskOpen n) ⊆ interior (diskCollar n) := by
  have hnorm : Continuous (fun x : ClosedBall (coneDiskDim n) =>
      ‖(x : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖) :=
    continuous_norm.comp continuous_subtype_val
  have hF_closed : IsClosed {x : ClosedBall (coneDiskDim n) |
      (3 / 4 : ℝ) ≤ ‖(x : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖} :=
    isClosed_le continuous_const hnorm
  have hV_open : IsOpen {x : ClosedBall (coneDiskDim n) |
      (1 / 2 : ℝ) < ‖(x : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖} :=
    isOpen_lt continuous_const hnorm
  have h1 : closure (diskOpen n) ⊆ {x : ClosedBall (coneDiskDim n) |
      (3 / 4 : ℝ) ≤ ‖(x : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖} :=
    closure_minimal
      (fun x (hx : (3 / 4 : ℝ) < ‖(x : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖) => le_of_lt hx)
      hF_closed
  have h2 : {x : ClosedBall (coneDiskDim n) |
      (3 / 4 : ℝ) ≤ ‖(x : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖} ⊆
      {x : ClosedBall (coneDiskDim n) |
        (1 / 2 : ℝ) < ‖(x : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖} := by
    intro x hx
    dsimp only [Set.mem_setOf_eq] at hx ⊢
    linarith
  have h3 : {x : ClosedBall (coneDiskDim n) |
      (1 / 2 : ℝ) < ‖(x : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖} ⊆
      interior (diskCollar n) :=
    interior_maximal
      (fun x (hx : (1 / 2 : ℝ) < ‖(x : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖) => le_of_lt hx)
      hV_open
  exact h1.trans (h2.trans h3)

/-- The characteristic map of the attached cell identifies the relative mod 2 singular
cohomology of the excised mapping-cone pair `(coneExcised n f, coneExcisedSub n f)`
with that of the disk collar pair `(ClosedBall (coneDiskDim n), diskCollar n)` in every
degree `k` (Hatcher, *Algebraic Topology*, Prop. 2.22; Eilenberg–Steenrod [15];
Adams 1960, §1.1, p. 21). -/
theorem excisedPairEquiv
    (hEXC : ExcisionBundle)
    (n : ℕ) (f : C(Sphere (2 * n - 1), Sphere n)) (k : ℕ) :
    Nonempty (RelSingCohomology (coneExcised n f) (coneExcisedSub n f) k ≃ₗ[ZMod 2]
      RelSingCohomology (ClosedBall (coneDiskDim n)) (diskCollar n) k) := by
  let e₁ : RelSingCohomology (coneExcised n f) (coneExcisedSub n f) k ≃ₗ[ZMod 2]
      RelSingCohomology (diskExcised n) (diskExcisedSub n) k :=
    relCohomologyEquivOfHomeo (excisedHomeo n f)
      (excisedHomeo_mapsTo n f) (excisedHomeo_symm_mapsTo n f) k
  have hbij := hEXC.excision (diskOpen n) (diskCollar n)
    (closure_diskOpen_subset_interior_diskCollar n) k
  let e₂ : RelSingCohomology (diskExcised n) (diskExcisedSub n) k ≃ₗ[ZMod 2]
      RelSingCohomology (ClosedBall (coneDiskDim n)) (diskCollar n) k :=
    (LinearEquiv.ofBijective _ hbij).symm
  exact ⟨e₁.trans e₂⟩

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ExcisedPair
