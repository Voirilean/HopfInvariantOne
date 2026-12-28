import HopfInvariantOne.Impl.Cohomology.PairLES.Main
import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.SingularCohomology

/-!
# Vanishing of `H^*(B, A; ℤ₂)` for a cohomology isomorphism `A ↪ B`

Let `A ⊆ B ⊆ X` be subspaces such that the inclusion `A ↪ B` induces bijections on mod 2
singular cohomology in every degree (`HopfInvariantOne.Specs.ConeRelAux.CohoInclBijective`).
Viewing `A` as the subspace `subOf A B = {x : ↥B | (x : X) ∈ A}` of `↥B`, the long exact
sequence of the pair `(↥B, subOf A B)` (Eilenberg–Steenrod property 2,
`HopfInvariantOne.Specs.CohomologyBundles.PairExactnessBundle`) together with the
bijectivity of `H^*(↥B) → H^*(subOf A B)` forces the relative groups
`H^n(↥B, subOf A B; ℤ₂)` to vanish in every degree: this is the "collar" step in the proof of
Hatcher, *Algebraic Topology*, Prop. 2.22.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.ConeRelAux

variable {X : Type} [TopologicalSpace X] {A B : Set X}

/-- The subspace of `↥B` consisting of the points of `A` (`A` viewed inside `↥B`). -/
def subOf (A B : Set X) : Set ↥B := {x : ↥B | (x : X) ∈ A}

omit [TopologicalSpace X] in
lemma mem_subOf {x : ↥B} : x ∈ subOf A B ↔ (x : X) ∈ A := Iff.rfl

/-- The canonical continuous re-indexing `↥A → ↥(subOf A B)`. -/
def subDown (hAB : A ⊆ B) : C(↥A, ↥(subOf A B)) where
  toFun x := ⟨⟨x.1, hAB x.2⟩, x.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ (fun x => x.2)
    exact continuous_subtype_val.subtype_mk (fun x => hAB x.2)

/-- The canonical continuous re-indexing `↥(subOf A B) → ↥A`. -/
def subUp (A B : Set X) : C(↥(subOf A B), ↥A) where
  toFun x := ⟨x.1.1, x.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ (fun x => x.2)
    exact continuous_subtype_val.comp continuous_subtype_val

lemma subtypeIncl_comp_subDown (hAB : A ⊆ B) :
    (subtypeIncl (subOf A B)).comp (subDown hAB) = subIncl hAB := by
  ext x
  rfl

lemma subDown_comp_subUp (hAB : A ⊆ B) :
    (subDown hAB).comp (subUp A B) = ContinuousMap.id ↥(subOf A B) := by
  ext x
  rfl

/-- The inclusion `subOf A B ↪ ↥B` induces bijections on mod 2 singular cohomology in every
degree, since it is conjugate to the inclusion `A ↪ B`. -/
lemma subtypeIncl_subOf_bijective (hCB : CohoInclBijective A B) (n : ℕ) :
    Function.Bijective (cohomologyMap (subtypeIncl (subOf A B)) n) := by
  obtain ⟨hAB, hbij⟩ := hCB
  have hcomp1 : ∀ z : SingCohomology ↥B n,
      cohomologyMap (subDown hAB) n (cohomologyMap (subtypeIncl (subOf A B)) n z)
        = cohomologyMap (subIncl hAB) n z := by
    intro z
    have h : (cohomologyMap (subDown hAB) n).comp (cohomologyMap (subtypeIncl (subOf A B)) n)
        = cohomologyMap ((subtypeIncl (subOf A B)).comp (subDown hAB)) n :=
      (cohomologyMap_comp _ _ n).symm
    have h2 := LinearMap.congr_fun h z
    simp only [LinearMap.comp_apply] at h2
    rw [h2, subtypeIncl_comp_subDown]
  have hcomp2 : ∀ z : SingCohomology ↥(subOf A B) n,
      cohomologyMap (subUp A B) n (cohomologyMap (subDown hAB) n z) = z := by
    intro z
    have h : (cohomologyMap (subUp A B) n).comp (cohomologyMap (subDown hAB) n)
        = cohomologyMap ((subDown hAB).comp (subUp A B)) n :=
      (cohomologyMap_comp _ _ n).symm
    have h2 := LinearMap.congr_fun h z
    simp only [LinearMap.comp_apply] at h2
    rw [h2, subDown_comp_subUp, cohomologyMap_id]
    rfl
  have hginj : Function.Injective (cohomologyMap (subDown hAB) n) := by
    intro a b hab
    have h1 := hcomp2 a
    rw [hab] at h1
    exact h1.symm.trans (hcomp2 b)
  constructor
  · intro x y hxy
    refine (hbij n).1 ?_
    rw [← hcomp1 x, ← hcomp1 y]
    exact congrArg (cohomologyMap (subDown hAB) n) hxy
  · intro z
    obtain ⟨w, hw⟩ := (hbij n).2 (cohomologyMap (subDown hAB) n z)
    refine ⟨w, ?_⟩
    exact hginj ((hcomp1 w).trans hw)

/-- If `A ↪ B` is a mod 2 cohomology isomorphism, then the relative cohomology of the pair
`(↥B, subOf A B)` vanishes in degree `n` (Hatcher, Prop. 2.22, collar step). -/
theorem relCohomology_subOf_eq (hCB : CohoInclBijective A B)
    (hLES : PairExactnessBundle) (n : ℕ)
    (a b : RelSingCohomology ↥B (subOf A B) n) : a = b := by
  obtain ⟨δ, hexact⟩ := hLES.long_exact_sequence_pair
  have hex := hexact ↥B (subOf A B)
  have hbij := subtypeIncl_subOf_bijective hCB
  have hker : ∀ m : ℕ,
      LinearMap.ker (cohomologyMap (subtypeIncl (subOf A B)) m) = ⊥ :=
    fun m => LinearMap.ker_eq_bot.2 (hbij m).1
  have hrange : ∀ m : ℕ,
      LinearMap.range (relToAbsMap ↥B (subOf A B) m) = ⊥ := by
    intro m
    rw [(hex.2 m).1, hker m]
  have hinj : ∀ m : ℕ, Function.Injective (relToAbsMap ↥B (subOf A B) m) := by
    intro m
    by_cases hm : m = 0
    · subst hm
      exact hex.1
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      have hδ0 : δ ↥B (subOf A B) m = 0 := by
        refine LinearMap.ker_eq_top.1 ?_
        rw [← ((hex.2 m).2).1]
        exact LinearMap.range_eq_top.2 (hbij m).2
      have hker2 : LinearMap.ker (relToAbsMap ↥B (subOf A B) (m + 1)) = ⊥ := by
        rw [← ((hex.2 m).2).2, hδ0]
        simp
      exact LinearMap.ker_eq_bot.1 hker2
  have ha : relToAbsMap ↥B (subOf A B) n a = 0 := by
    have hmem : relToAbsMap ↥B (subOf A B) n a
        ∈ LinearMap.range (relToAbsMap ↥B (subOf A B) n) := ⟨a, rfl⟩
    rw [hrange n] at hmem
    simpa using hmem
  have hb : relToAbsMap ↥B (subOf A B) n b = 0 := by
    have hmem : relToAbsMap ↥B (subOf A B) n b
        ∈ LinearMap.range (relToAbsMap ↥B (subOf A B) n) := ⟨b, rfl⟩
    rw [hrange n] at hmem
    simpa using hmem
  exact hinj n (by rw [ha, hb])

theorem relCohomology_subOf_subsingleton (hCB : CohoInclBijective A B)
    (hLES : PairExactnessBundle) (n : ℕ) :
    Subsingleton (RelSingCohomology ↥B (subOf A B) n) :=
  ⟨relCohomology_subOf_eq hCB hLES n⟩

/-- Degree zero form of the vanishing: a relative `0`-cocycle of `(↥B, subOf A B)` is zero. -/
theorem relCochain_eq_zero_of_subsingleton
    {c : RelSingCochain ↥B (subOf A B) 0}
    (hsub : ∀ a b : RelSingCohomology ↥B (subOf A B) 0, a = b)
    (hc : relCoboundary ↥B (subOf A B) 0 c = 0) : c = 0 :=
  congrArg Subtype.val (hsub ⟨c, hc⟩ 0)

/-- Positive degree form of the vanishing: a relative cocycle of `(↥B, subOf A B)` in degree
`m + 1` is a relative coboundary. -/
theorem relCochain_eq_relCoboundary_of_subsingleton {m : ℕ}
    (hsub : ∀ a b : RelSingCohomology ↥B (subOf A B) (m + 1), a = b)
    {c : RelSingCochain ↥B (subOf A B) (m + 1)}
    (hc : relCoboundary ↥B (subOf A B) (m + 1) c = 0) :
    ∃ γ : RelSingCochain ↥B (subOf A B) m, relCoboundary ↥B (subOf A B) m γ = c := by
  have h : (Submodule.Quotient.mk ⟨c, hc⟩ :
      RelSingCohomology ↥B (subOf A B) (m + 1)) = 0 := hsub _ _
  rw [Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨γ, hγ⟩ := h
  exact ⟨γ, congrArg Subtype.val hγ⟩

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken
